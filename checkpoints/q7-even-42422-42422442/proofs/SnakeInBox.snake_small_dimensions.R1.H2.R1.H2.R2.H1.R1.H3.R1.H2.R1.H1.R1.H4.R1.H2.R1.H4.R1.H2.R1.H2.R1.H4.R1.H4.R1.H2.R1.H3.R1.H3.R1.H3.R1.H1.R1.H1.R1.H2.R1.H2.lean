import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s32129 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195235) (lf 57349) (lf 57349)) (node (lf 7315365925) (lf 131954281152576) (lf 7315365925) (lf 7315365925)) (node (lf 121509793800333) (lf 7010609502809062080526) (lf 121509793800333) (lf 121509793800333)) (lf 1135039063399416036)) (node (node (lf 110512261177481) (lf 13423370312) (lf 110512261177481) (lf 110512261177481)) (node (lf 103915996881045) (lf 9371810767442782191646) (lf 103915996881045) (lf 103915996881045)) (node (lf 1080978823360086160) (lf 7010564480006927826982) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 9224480056519836713138)) (node (node (lf 114908697059465) (lf 954875284275494988) (lf 114908697059465) (lf 114908697059465)) (node (lf 35738356211743) (lf 105561169854522) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810635) (lf 134156257230956) (lf 1810635) (lf 1810635)) (lf 141304224719037)) (node (node (lf 158333969612816) (lf 98967321215016) (lf 158333969612816) (lf 158333969612816)) (node (lf 15503843527) (lf 6936741458422261956616) (lf 15503843527) (lf 15503843527)) (lf 16443547813) (lf 3260709))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 105015105904807) (lf 13691191372) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364644900102929432590) (lf 9002812830075578630164) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507192058063)) (node (node (lf 5167521805) (lf 16913031292) (lf 5167521805) (lf 5167521805)) (node (lf 135802505322675) (lf 7822230227550390878248) (lf 135802505322675) (lf 135802505322675)) (node (lf 9003002018649834406036) (lf 130853293113386) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 134705544077493)) (node (node (lf 1243022085866012676) (lf 131954482544752) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 140200686117047) (lf 8855365002464456196160) (lf 140200686117047) (lf 140200686117047)) (node (lf 8389402717) (lf 1153025970828460092) (lf 8389402717) (lf 8389402717)) (lf 14093884496544902398014)) (node (node (lf 8412526037914533249156) (lf 105564793733166) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114912455614661) (lf 81373255860236) (lf 114912455614661) (lf 114912455614661)) (lf 1908841) (lf 3359035))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (node (lf 32439284424723) (lf 16912449632) (lf 32439284424723) (lf 32439284424723)) (node (lf 53331750412365) (lf 107763145932836) (lf 53331750412365) (lf 53331750412365)) (lf 9372026984762097385646)) (node (node (lf 81605370723245044590043146) (lf 1080971124227833896) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 67624059232307) (lf 9371765740242601426990) (lf 67624059232307) (lf 67624059232307)) (node (lf 1777815) (lf 103366038880306) (lf 1777815) (lf 1777815)) (lf 1144050111280365750)) (node (node (lf 1302679) (lf 9664659472) (lf 1302679) (lf 1302679)) (node (lf 12953575613) (lf 14161182740) (lf 12953575613) (lf 12953575613)) (node (lf 106994141370981130044981282) (lf 8560226106682844512324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304359002353)) (node (node (lf 22542605918217) (lf 116560312827956) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443753096) (lf 104463000387596) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1080992019110461608) (lf 3342661))) (node (node (node (lf 40134926016521) (lf 13087522846) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538661720085) (lf 6715398556030482104350) (lf 33538661720085) (lf 33538661720085)) (node (lf 53331750363153) (lf 9002893903664964468772) (lf 53331750363153) (lf 53331750363153)) (lf 141303419363537)) (node (node (lf 7600770206283894702214) (lf 116561319460922) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4362575925) (lf 7379562419573154644020) (lf 4362575925) (lf 4362575925)) (node (lf 14564368585) (lf 129755123646526) (lf 14564368585) (lf 14564368585)) (lf 16980599019)) (node (node (lf 10671579283) (lf 92369580261406) (lf 10671579283) (lf 10671579283)) (node (lf 112713432342661) (lf 15973736558) (lf 112713432342661) (lf 112713432342661)) (lf 8929278100447367282850) (lf 3293449)) (node (node (lf 1400875) (lf 139650191573046) (lf 1400875) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 8707800028486463782924) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 9224444023324234301610) (lf 3359063)))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 1138821) (lf 1138821)) (node (lf 34637770743847) (lf 112163608428616) (lf 34637770743847) (lf 34637770743847)) (node (lf 8117504253868195217548) (lf 6567779561946705330196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1135039063399366860)) (node (node (lf 2885804043) (lf 13826023502) (lf 2885804043) (lf 2885804043)) (node (lf 1499191) (lf 9298113863140357341214) (lf 1499191) (lf 1499191)) (node (lf 1728707) (lf 9002857875967457067046) (lf 1728707) (lf 1728707)) (lf 68727597867061)) (node (node (lf 936828446616682632) (lf 1135019269370642508) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 69823350956063) (lf 1080973869248479290) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056415) (lf 7010609522600271380530) (lf 2056415) (lf 2056415)) (lf 139104664527069)) (node (node (lf 1351843) (lf 109962437656616) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 114358336749576) (lf 1646665) (lf 1646665)) (lf 7449927719) (lf 3326247))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 131404458746027) (lf 13825212494) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405666967695) (lf 1153055654958497812) (lf 131405666967695) (lf 131405666967695)) (lf 132507191861423)) (node (node (lf 112709673787525) (lf 918841536971112478) (lf 112709673787525) (lf 112709673787525)) (node (lf 12282405033) (lf 9371765736944066543656) (lf 12282405033) (lf 12282405033)) (node (lf 729159) (lf 7010609518202224869418) (lf 729159) (lf 729159)) (lf 1103514964915290292)) (node (node (lf 1243039680132456452) (lf 92368640737296) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 105015642808479) (lf 1144019866925072448) (lf 105015642808479) (lf 105015642808479)) (node (lf 14832804045) (lf 8560226102284798001212) (lf 14832804045) (lf 14832804045)) (lf 141304358985967)) (node (node (lf 30239724199943) (lf 116559910174766) (lf 30239724199943) (lf 30239724199943)) (node (lf 128106595147913) (lf 6936714439023520940044) (lf 128106595147913) (lf 128106595147913)) (lf 62129453998121) (lf 3350935))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (node (lf 819754100241744018) (lf 139654083887216) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 62127843434569) (lf 130852890460196) (lf 62127843434569) (lf 62127843434569)) (lf 62129856946257)) (node (node (lf 113809185431691) (lf 819754099167117364) (lf 113809185431691) (lf 113809185431691)) (node (lf 94905178124558541550665770) (lf 1144009971319914542) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827015) (lf 130853829984306) (lf 1827015) (lf 1827015)) (lf 13872496543863466164312)) (node (node (lf 12282159251) (lf 7379454313390888255504) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 936839987528859686) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 8781695128555888640080) (lf 1876163) (lf 1876163)) (lf 141304291885296)) (node (node (lf 1333122667058085924) (lf 138550545711156) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 15772262603) (lf 129751768203276) (lf 15772262603) (lf 15772262603)) (lf 1925227) (lf 3490121))) (node (node (node (lf 9740205152083120300036) (lf 13087653934) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11363716799950764785700) (lf 7600869293167915466782) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 132505178595533) (lf 1153051257985663012) (lf 132505178595533) (lf 132505178595533)) (lf 141303419314385)) (node (node (lf 9346855575561) (lf 1080971125838446656) (lf 9346855575561) (lf 9346855575561)) (node (lf 139101174472885) (lf 1080962874669400116) (lf 139101174472885) (lf 139101174472885)) (node (lf 761931) (lf 127556503011396) (lf 761931) (lf 761931)) (lf 2072701)) (node (node (lf 2080563215) (lf 10603675678) (lf 2080563215) (lf 2080563215)) (node (lf 117111747289221) (lf 855781791305809970) (lf 117111747289221) (lf 117111747289221)) (lf 7315693637) (lf 3178773)) (node (node (lf 95668988559498) (lf 13825065018) (lf 95668988559498) (lf 95668988559498)) (node (lf 114912724082885) (lf 1153051256375050252) (lf 114912724082885) (lf 114912724082885)) (lf 68727060930637) (lf 3490135)))) (node (node (node (node (lf 1138823) (lf 3342703) (lf 1138823) (lf 1138823)) (node (lf 61027123585067) (lf 131954818023496) (lf 61027123585067) (lf 61027123585067)) (node (lf 8707854109071898083468) (lf 93468420816916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856700463)) (node (node (lf 13624254603) (lf 1335392) (lf 13624254603) (lf 13624254603)) (node (lf 11437512784544503578646) (lf 6715398561528040243240) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 64327135043605) (lf 8560226090190170095654) (lf 64327135043605) (lf 64327135043605)) (lf 68727329169461)) (node (node (lf 1204243) (lf 1080980469741125716) (lf 1204243) (lf 1204243)) (node (lf 34638576082975) (lf 139646433230906) (lf 34638576082975) (lf 34638576082975)) (node (lf 1728667) (lf 9002857882564526833714) (lf 1728667) (lf 1728667)) (lf 9445872513900345131228)) (node (node (lf 1351717) (lf 11275075624) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 6936777487219280986120) (lf 44535120437257) (lf 44535120437257)) (lf 15638257863) (lf 3457327))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 131404458745999) (lf 139651802185806) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532684431) (lf 93469494558756) (lf 131405532684431) (lf 131405532684431)) (lf 140203773452495)) (node (node (lf 112159850864778) (lf 107212987891742) (lf 112159850864778) (lf 112159850864778)) (node (lf 12953493673) (lf 7822284270745919422504) (lf 12953493673) (lf 12953493673)) (node (lf 974919) (lf 1153024870108856362) (lf 974919) (lf 974919)) (lf 8523817079)) (node (node (lf 12147925125) (lf 9664151568) (lf 12147925125) (lf 12147925125)) (node (lf 864796144030826654) (lf 1080973869248675912) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 794719) (lf 1153049060572987452) (lf 794719) (lf 794719)) (lf 141304358887615)) (node (node (lf 96218610196615) (lf 138550143057966) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595131529) (lf 91268860657676) (lf 128106595131529) (lf 128106595131529)) (lf 132506789404873) (lf 3473729))) (node (node (node (lf 11208302727) (lf 13087408144) (lf 11208302727) (lf 11208302727)) (node (lf 1089971177395601554) (lf 6420223629252828135454) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843434513) (lf 9002812838871671652388) (lf 62127843434513) (lf 62127843434513)) (lf 1657386792662171728)) (node (node (lf 96217938927759) (lf 107214464286772) (lf 96217938927759) (lf 96217938927759)) (node (lf 94905178124557991190806554) (lf 9371810776238875213870) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2023575) (lf 107764756545596) (lf 2023575) (lf 2023575)) (lf 8523849851)) (node (node (lf 1237141) (lf 864770299735310352) (lf 1237141) (lf 1237141)) (node (lf 1613893) (lf 14161510460) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 1153051262549065832) (lf 1892547) (lf 1892547)) (lf 141304291786944)) (node (node (lf 11342766217) (lf 109963377180726) (lf 11342766217) (lf 11342766217)) (node (lf 8634004080183119200394) (lf 8707664920497642422284) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846266603) (lf 3440975))) (node (node (node (lf 13490004103) (lf 13087719478) (lf 13490004103) (lf 13490004103)) (node (lf 99517816152213) (lf 7084369466302363254814) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595473) (lf 7010528451209908797478) (lf 132505178595473) (lf 132505178595473)) (lf 1153054011731804368)) (node (node (lf 44531361898505) (lf 954873085252239432) (lf 44531361898505) (lf 44531361898505)) (node (lf 16913006781) (lf 7527136373262611120182) (lf 16913006781) (lf 16913006781)) (node (lf 1007699) (lf 129756331606096) (lf 1007699) (lf 1007699)) (lf 14020088513050138345532)) (node (node (lf 999903581552459926) (lf 113260301500446) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412670170696942895236) (lf 140753327874156) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906709733) (lf 3293461)) (node (node (lf 1053937981793255562) (lf 983098) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 112713566560397) (lf 93468018163726) (lf 112713566560397) (lf 112713566560397)) (lf 139104396091627) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 1204363) (lf 1204363)) (node (lf 61027123585039) (lf 113263388508236) (lf 61027123585039) (lf 61027123585039)) (node (lf 61028197556239) (lf 127553281785876) (lf 61028197556239) (lf 61028197556239)) (lf 110621361574202983892762670)) (node (node (lf 11476885643) (lf 16107724912) (lf 11476885643) (lf 11476885643)) (node (lf 12819292327) (lf 9371729708147047514152) (lf 12819292327) (lf 12819292327)) (node (lf 121510330671253) (lf 107763548586026) (lf 121510330671253) (lf 121510330671253)) (lf 134706483601589)) (node (node (lf 12013723795) (lf 1144030866671910996) (lf 12013723795) (lf 12013723795)) (node (lf 69823216672815) (lf 900825485033406528) (lf 69823216672815) (lf 69823216672815)) (node (lf 9224371956932425629850) (lf 1153025970157371442) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9335178535360133824700)) (node (node (lf 125906229469349) (lf 139649252048936) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135164195684672269221896) (lf 8560136001704948105224) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040911015) (lf 3359031))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 1071961176664260750) (lf 138552693194836) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8781650092566125265038) (lf 1153014974101405732) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 9372026984762366017742)) (node (node (lf 43433863553039) (lf 810740302842593320) (lf 43433863553039) (lf 43433863553039)) (node (lf 105565331554472) (lf 7822320299542938452008) (lf 105565331554472) (lf 105565331554472)) (node (lf 1777875) (lf 8707800044979138199594) (lf 1777875) (lf 1777875)) (lf 16577880247)) (node (node (lf 954862087049461892) (lf 113259361976336) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1144019320927797406) (lf 14966390792) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1827023) (lf 8560226103384309628990) (lf 1827023) (lf 1827023)) (lf 9445881521099733975230)) (node (node (lf 8486285992611741450374) (lf 105565196386356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7969930299079227113608) (lf 7674611223571009454092) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132506789388457) (lf 3178821))) (node (node (node (lf 11208417415) (lf 1080971122617221136) (lf 11208417415) (lf 11208417415)) (node (lf 64325524299827) (lf 756691605259616286) (lf 64325524299827) (lf 64325524299827)) (node (lf 62128917192781) (lf 8560136017098110894116) (lf 62128917192781) (lf 62128917192781)) (lf 141303419363565)) (node (node (lf 113810124955787) (lf 918841538581725238) (lf 113810124955787) (lf 113810124955787)) (node (lf 68723839311931) (lf 7600878312461798129716) (lf 68723839311931) (lf 68723839311931)) (node (lf 8120901717) (lf 130854501072956) (lf 8120901717) (lf 8120901717)) (lf 8523833403)) (node (node (lf 1777801) (lf 8855337954478412857360) (lf 1777801) (lf 1777801)) (node (lf 97926681115941660810297348) (lf 14161674320) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 1153055660998295662) (lf 1925283) (lf 1925283)) (lf 3318163)) (node (node (lf 15637749925) (lf 12214599734) (lf 15637749925) (lf 15637749925)) (node (lf 59928820162629) (lf 8560136003903971360780) (lf 59928820162629) (lf 59928820162629)) (lf 16040943819) (lf 3375445))) (node (node (node (lf 110510650499205) (lf 12886237248) (lf 110510650499205) (lf 110510650499205)) (node (lf 16443220149) (lf 86867861520414) (lf 16443220149) (lf 16443220149)) (node (lf 132505178546321) (lf 127554489745446) (lf 132505178546321) (lf 132505178546321)) (lf 16846332147)) (node (node (lf 5435957261) (lf 1135017070347386952) (lf 5435957261) (lf 5435957261)) (node (lf 35738356244527) (lf 9371810780636921724982) (lf 35738356244527) (lf 35738356244527)) (node (lf 1007643) (lf 130857453863016) (lf 1007643) (lf 1007643)) (lf 139105067245757)) (node (node (lf 4362330129) (lf 10604183582) (lf 4362330129) (lf 4362330129)) (node (lf 6912811079) (lf 78074452492296) (lf 6912811079) (lf 6912811079)) (lf 16443613413) (lf 3490079)) (node (node (lf 4093992973) (lf 112163071557696) (lf 4093992973) (lf 4093992973)) (node (lf 130306960662733) (lf 127552879132686) (lf 130306960662733) (lf 130306960662733)) (lf 132507057823949) (lf 3473761))))) (node (node (node (node (node (lf 90119) (lf 3309923) (lf 90119) (lf 90119)) (node (lf 7315169293) (lf 12885884992) (lf 7315169293) (lf 7315169293)) (node (lf 130305886822541) (lf 1153024868229808142) (lf 130305886822541) (lf 130305886822541)) (lf 1080994218402152652)) (node (node (lf 13490266249) (lf 13691543628) (lf 13490266249) (lf 13490266249)) (node (lf 134702859460773) (lf 8855337962174994251806) (lf 134702859460773) (lf 134702859460773)) (node (lf 1080978823225868432) (lf 1153019372282200102) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 2007157)) (node (node (lf 114908697043081) (lf 112163273048140) (lf 114908697043081) (lf 114908697043081)) (node (lf 69823350956087) (lf 1144019866924613690) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056413) (lf 17181802604) (lf 2056413) (lf 2056413)) (lf 141304224653533)) (node (node (lf 303139) (lf 100066832859176) (lf 303139) (lf 303139)) (node (lf 13893165191) (lf 7231889363602151653384) (lf 13893165191) (lf 13893165191)) (lf 15369543845) (lf 3309861))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218744414351) (lf 138552156323916) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644899552838074382) (lf 9002857866071852417044) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 132507192058031)) (node (node (lf 5167489029) (lf 17046986878) (lf 5167489029) (lf 5167489029)) (node (lf 135802505322663) (lf 8855247895680004816936) (lf 135802505322663) (lf 135802505322663)) (node (lf 9002984002601856041108) (lf 134151828045866) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1135041812513980628)) (node (node (lf 1243039678052057092) (lf 1135039060579942512) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 106115691307167) (lf 927847084408291392) (lf 106115691307167) (lf 106115691307167)) (node (lf 6241820749) (lf 7674728343549600366652) (lf 6241820749) (lf 6241820749)) (lf 14093884496544365527102)) (node (node (lf 1026919682161262724) (lf 109962840309806) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128106595147973) (lf 1153002877862707212) (lf 128106595147973) (lf 128106595147973)) (lf 66528037642343) (lf 3391803))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (node (lf 100617462112403) (lf 17046683744) (lf 100617462112403) (lf 100617462112403)) (node (lf 62127843434573) (lf 114360215797796) (lf 62127843434573) (lf 62127843434573)) (lf 9372022478413690945710)) (node (node (lf 81605370723245044590043142) (lf 1135014319756378152) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 34638576115755) (lf 864786790262194222) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728711) (lf 104465550524466) (lf 1728711) (lf 1728711)) (lf 13872496543863466164312)) (node (node (lf 1237127) (lf 138548129792016) (lf 1237127) (lf 1237127)) (node (lf 17248559295) (lf 14161313828) (lf 17248559295) (lf 17248559295)) (node (lf 1892581) (lf 1153035866970128452) (lf 1892581) (lf 1892581)) (lf 141304359002305)) (node (node (lf 57727112241189) (lf 12080382004) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 107761535320076) (lf 1663051) (lf 1663051)) (lf 1049465172316979368) (lf 3375433))) (node (node (node (lf 79791760605864921497911300) (lf 11275624488) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64325524299813) (lf 783713200473751582) (lf 64325524299813) (lf 64325524299813)) (node (lf 62127843385361) (lf 8560226089090658467876) (lf 62127843385361) (lf 62127843385361)) (lf 141303419347177)) (node (node (lf 7600842263877932630150) (lf 13087211578) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723839311925) (lf 8855337974269622157364) (lf 68723839311925) (lf 68723839311925)) (node (lf 1777877) (lf 130854635290686) (lf 1777877) (lf 1777877)) (lf 17114816755)) (node (node (lf 10671579275) (lf 95668115193886) (lf 10671579275) (lf 10671579275)) (node (lf 125908377215173) (lf 16376291444) (lf 125908377215173) (lf 125908377215173)) (lf 7315726437) (lf 3326217)) (node (node (lf 3959808043) (lf 12885426234) (lf 3959808043) (lf 3959808043)) (node (lf 100344827885064449117683724) (lf 1153035863212032012) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1941613) (lf 3408215)))) (node (node (node (node (lf 1204357) (lf 3211631) (lf 1204357) (lf 1204357)) (node (lf 25841409253391) (lf 113263120072776) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707800064226900869260) (lf 6936714443421567451156) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1957999)) (node (node (lf 9597722763) (lf 14228414548) (lf 9597722763) (lf 9597722763)) (node (lf 34638307680295) (lf 1144001175227203614) (lf 34638307680295) (lf 34638307680295)) (node (lf 1990867) (lf 1153024869840420902) (lf 1990867) (lf 1990867)) (lf 66528306045013)) (node (node (lf 114358941237388) (lf 1144026468625399884) (lf 114358941237388) (lf 114358941237388)) (node (lf 34638576148527) (lf 113256140750906) (lf 34638576148527) (lf 34638576148527)) (node (lf 1826971) (lf 7674692309255023198258) (lf 1826971) (lf 1826971)) (lf 139104664527037)) (node (node (lf 1368227) (lf 112161460944936) (lf 1368227) (lf 1368227)) (node (lf 44535120453701) (lf 127552476479496) (lf 44535120453701) (lf 44535120453701)) (lf 6912794663) (lf 3457321))) (node (node (node (lf 4630585349) (lf 3473785) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971407) (lf 131955220676686) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532717255) (lf 6272640672762163413028) (lf 131405532717255) (lf 131405532717255)) (lf 140203773485263)) (node (node (lf 79174300680324) (lf 954870333990141982) (lf 79174300680324) (lf 79174300680324)) (node (lf 1499317) (lf 864783491727310888) (lf 1499317) (lf 1499317)) (node (lf 974937) (lf 7674692304856976687146) (lf 974937) (lf 974937)) (lf 9298262528114529304756)) (node (node (lf 12147925139) (lf 95667175669776) (lf 12147925139) (lf 12147925139)) (node (lf 140200551833775) (lf 918844281589432392) (lf 140200551833775) (lf 140200551833775)) (node (lf 16980353237) (lf 8707800054874742849596) (lf 16980353237) (lf 16980353237)) (lf 141304358985919)) (node (node (lf 88859811084653856798556166) (lf 11677728814) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035269) (lf 7674584201973245181964) (lf 128107132035269) (lf 128107132035269)) (lf 66527500509225) (lf 3375425))) (node (node (node (lf 2617368583) (lf 3506559) (lf 2617368583) (lf 2617368583)) (node (lf 1089971177462849698) (lf 16912449656) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 44535523123217) (lf 134151425392676) (lf 44535523123217) (lf 44535523123217)) (lf 62129856913489)) (node (node (lf 87420906365063) (lf 98966985719860) (lf 87420906365063) (lf 87420906365063)) (node (lf 94905178124558541550665754) (lf 7379562416274619760686) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826967) (lf 134152364916786) (lf 1826967) (lf 1826967)) (lf 1693419988264484952)) (node (node (lf 10671546503) (lf 756683908678221840) (lf 10671546503) (lf 10671546503)) (node (lf 1614019) (lf 14161362986) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 1153049061915164752) (lf 1876131) (lf 1876131)) (lf 1157564759124345024)) (node (node (lf 1333122667058085896) (lf 139650057355316) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 13758980235) (lf 130851279847436) (lf 13758980235) (lf 13758980235)) (lf 7449976939) (lf 3375437))) (node (node (node (lf 9731907719) (lf 12080930868) (lf 9731907719) (lf 9731907719)) (node (lf 11363716799950764785684) (lf 810734800788160542) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 114912858316945) (lf 1153055656032239652) (lf 114912858316945) (lf 114912858316945)) (lf 1153054011731837160)) (node (node (lf 1140973581) (lf 1135014321366990912) (lf 1140973581) (lf 1140973581)) (node (lf 12886450356) (lf 864791188308705334) (lf 12886450356) (lf 12886450356)) (node (lf 1007709) (lf 129755526299716) (lf 1007709) (lf 1007709)) (lf 68727329366077)) (node (node (lf 86441664369572064459407374) (lf 105563719991326) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670172896167502018) (lf 140749434413106) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7315693605) (lf 3195157)) (node (node (lf 128654538793122) (lf 14227767354) (lf 128654538793122) (lf 128654538793122)) (node (lf 130306155323595) (lf 1153055654421626892) (lf 130306155323595) (lf 130306155323595)) (lf 8389533805) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (node (lf 61026049810447) (lf 13422755912) (lf 61026049810447) (lf 61026049810447)) (node (lf 1695823) (lf 1153014973027663892) (lf 1695823) (lf 1695823)) (lf 69826438094895)) (node (node (lf 10403045515) (lf 786499) (lf 10403045515) (lf 10403045515)) (node (lf 11437512784544503480342) (lf 783718698031890472) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762974726248130400632900) (lf 97867943788586) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 112434676543674628493180980)) (node (node (lf 3422724115) (lf 1080980471888609364) (lf 3422724115) (lf 3422724115)) (node (lf 69823216705583) (lf 7527172407557188288576) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056395) (lf 1153024870645727282) (lf 2056395) (lf 2056395)) (lf 9445872513900345131196)) (node (node (lf 3557105701) (lf 131952670539816) (lf 3557105701) (lf 3557105701)) (node (lf 57729259970569) (lf 7010609499510527197192) (lf 57729259970569) (lf 57729259970569)) (lf 15638257831) (lf 3506479))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 855780147877691534) (lf 14227865684) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8781650092566125297862) (lf 6936741473815424745508) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140203773452463)) (node (node (lf 112159649513604) (lf 1134996726899245086) (lf 112159649513604) (lf 112159649513604)) (node (lf 1581237) (lf 864783493874843688) (lf 1581237) (lf 1581237)) (node (lf 581655) (lf 1153025969620500522) (lf 581655) (lf 581655)) (lf 8121147447)) (node (node (lf 14295408773) (lf 105562780467216) (lf 14295408773) (lf 14295408773)) (node (lf 1144019871287656622) (lf 1080976068271931468) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 778319) (lf 1153051259596275772) (lf 778319) (lf 778319)) (lf 140204578824383)) (node (node (lf 127005338443943) (lf 139649654702126) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107668971721) (lf 93467883945996) (lf 128107668971721) (lf 128107668971721)) (lf 132506789404841) (lf 3506497))) (node (node (node (lf 13355786375) (lf 878288798419763216) (lf 13355786375) (lf 13355786375)) (node (lf 1482805) (lf 6641584558137745408030) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 1153019372147982372) (lf 53331750395977) (lf 53331750395977)) (lf 1657386792662138960)) (node (node (lf 113810124972175) (lf 1135014320561684532) (lf 113810124972175) (lf 113810124972175)) (node (lf 1548349) (lf 927837187193028654) (lf 1548349) (lf 1548349)) (node (lf 9076798002143725928598) (lf 114361826410556) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8389615675)) (node (node (lf 1237129) (lf 8855301925681393827856) (lf 1237129) (lf 1237129)) (node (lf 46734412161093) (lf 14966816828) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 1153052362060709992) (lf 1892515) (lf 1892515)) (lf 141304157569216)) (node (node (lf 15637749927) (lf 112162400469046) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 7010609501709550452748) (lf 1679437) (lf 1679437)) (lf 15906726091) (lf 3457359))) (node (node (node (lf 110512261111943) (lf 1335354) (lf 110512261111943) (lf 110512261111943)) (node (lf 134702322573477) (lf 819742000042917918) (lf 134702322573477) (lf 134702322573477)) (node (lf 132505178579145) (lf 1153014974235623462) (lf 132505178579145) (lf 132505178579145)) (lf 1153054011597586640)) (node (node (lf 5435957263) (lf 109964249792584) (lf 5435957263) (lf 5435957263)) (node (lf 16912982196) (lf 7822284278442500816950) (lf 16912982196) (lf 16912982196)) (node (lf 679963) (lf 130855843250256) (lf 679963) (lf 679963)) (lf 141304224768245)) (node (node (lf 999903581552459918) (lf 116558836432926) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8412670172895966150788) (lf 140753864745076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16443580645) (lf 3359007)) (node (node (lf 4093992997) (lf 16912449594) (lf 4093992997) (lf 4093992997)) (node (lf 130305886871693) (lf 6936741461720796839950) (lf 130305886871693) (lf 130305886871693)) (lf 132507057873101) (lf 3375457)))) (node (node (node (node (lf 1335435) (lf 3506545) (lf 1335435) (lf 1335435)) (node (lf 11142112669538808283150) (lf 116561923440716) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100949364644900102929465414) (lf 129752305074196) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203907735787)) (node (node (lf 13624500363) (lf 1335416) (lf 13624500363) (lf 13624500363)) (node (lf 16577454263) (lf 6715425583125804515368) (lf 16577454263) (lf 16577454263)) (node (lf 134704470204565) (lf 114360618450986) (lf 134704470204565) (lf 134704470204565)) (lf 139104664461525)) (node (node (lf 12013756563) (lf 131954482479200) (lf 12013756563) (lf 12013756563)) (node (lf 69823216672799) (lf 8855337980866691924032) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810525) (lf 1153049059901898802) (lf 1810525) (lf 1810525)) (lf 9445872510601273245884)) (node (node (lf 810740302977712260) (lf 98967723868206) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 99135754527523827993837576) (lf 1153024867827154952) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16577781927) (lf 3408183))) (node (node (node (lf 11074117765) (lf 3441021) (lf 11074117765) (lf 11074117765)) (node (lf 1071961176664227982) (lf 139652204838996) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092016033906830) (lf 97867541135396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9372026984762366017710)) (node (node (lf 43432789794827) (lf 864783498371137576) (lf 43432789794827) (lf 43432789794827)) (node (lf 34638710399019) (lf 900812290893873192) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827033) (lf 1153049059365027882) (lf 1827033) (lf 1827033)) (lf 17114783975)) (node (node (lf 1237015) (lf 116557896908816) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 14161117196) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 9003056047545201262654) (lf 2089183) (lf 2089183)) (lf 9445881521099197104318)) (node (node (lf 8486322021408760414342) (lf 109963242962996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560226109437932765320) (lf 8707628891700623392780) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 128108474212521) (lf 3195205))) (node (node (node (lf 13356032135) (lf 107212048367632) (lf 13356032135) (lf 13356032135)) (node (lf 29140480991253) (lf 8855193846986918133790) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395921) (lf 8707709969688055742500) (lf 53331750395921) (lf 53331750395921)) (lf 132507192107217)) (node (node (lf 96217938911367) (lf 954870335600754742) (lf 96217938911367) (lf 96217938911367)) (node (lf 4094124085) (lf 819754094670823476) (lf 4094124085) (lf 4094124085)) (node (lf 6510288969) (lf 134153036005436) (lf 6510288969) (lf 6510288969)) (lf 8255266875)) (node (node (lf 118757323341960) (lf 918813495263854608) (lf 118757323341960) (lf 118757323341960)) (node (lf 97926681115943859833552900) (lf 15571083368) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1990851) (lf 3514795)) (node (node (lf 128104447385737) (lf 131953610063926) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 8707709956493916209164) (lf 59928820162573) (lf 59928820162573)) (lf 16040943787) (lf 3391829))) (node (node (node (lf 13490004101) (lf 12885450816) (lf 13490004101) (lf 13490004101)) (node (lf 12148056213) (lf 1144001175226892318) (lf 12148056213) (lf 12148056213)) (node (lf 1080978823360118984) (lf 129753513033766) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16443662515)) (node (node (lf 5435957257) (lf 1144024269602144328) (lf 5435957257) (lf 5435957257)) (node (lf 35738356244511) (lf 1144014369366736950) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608356753915930) (lf 134155988795496) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 139105067180221)) (node (node (lf 6509813777) (lf 138549069316126) (lf 6509813777) (lf 6509813777)) (node (lf 13893181639) (lf 90169080578056) (lf 13893181639) (lf 13893181639)) (lf 15906676933) (lf 3522847)) (node (node (lf 7315365931) (lf 113262583201856) (lf 7315365931) (lf 7315365931)) (node (lf 121510062301325) (lf 129751902421006) (lf 121510062301325) (lf 121510062301325)) (lf 139104396091597) (lf 3490145))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7315365901) (lf 138551351017536) (lf 7315365901) (lf 7315365901)) (node (lf 130306960629901) (lf 8560226076996030562318) (lf 130306960629901) (lf 130306960629901)) (lf 1135039063399416012)) (node (node (lf 7379454313395251101828) (lf 13691805772) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 134702322458773) (lf 900806794946347038) (lf 134702322458773) (lf 134702322458773)) (node (lf 696403) (lf 7010609516003201613862) (lf 696403) (lf 696403)) (lf 66528306159701)) (node (node (lf 79724123619464) (lf 1080976073842098252) (lf 79724123619464) (lf 79724123619464)) (node (lf 35738356146207) (lf 927851479636181050) (lf 35738356146207) (lf 35738356146207)) (node (lf 1810587) (lf 17181818990) (lf 1810587) (lf 1810587)) (lf 141304224653501)) (node (node (lf 319523) (lf 11274764328) (lf 319523) (lf 319523)) (node (lf 15503777927) (lf 103363220307976) (lf 15503777927) (lf 15503777927)) (lf 7449944167) (lf 3162407))) (node (node (node (lf 1089541) (lf 3408249) (lf 1089541) (lf 1089541)) (node (lf 131403384971431) (lf 139651667968076) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912858300559) (lf 1153024868632461332) (lf 114912858300559) (lf 114912858300559)) (lf 140203907735759)) (node (node (lf 9887797105876965343236) (lf 17047249022) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 9076653868811560468630) (lf 810740299956912168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 17181261866) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1135041812513980596)) (node (node (lf 10182981059645083369476) (lf 138551552344184) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 140200686117039) (lf 954868680561950784) (lf 140200686117039) (lf 140200686117039)) (node (lf 8389369941) (lf 8560172059089269456956) (lf 8389369941) (lf 8389369941)) (lf 14093884494345342271550)) (node (node (lf 1368103) (lf 112161863598126) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 6272631652368769122316) (lf 110514274869385) (lf 110514274869385)) (lf 66528037642313) (lf 3440955))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 133602945179827) (lf 16107110512) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535523155985) (lf 127554355527716) (lf 44535523155985) (lf 44535523155985)) (lf 1974385)) (node (node (lf 87420906365067) (lf 918841538044854318) (lf 87420906365067) (lf 87420906365067)) (node (lf 67623924949035) (lf 95663954542638) (lf 67623924949035) (lf 67623924949035)) (node (lf 2023635) (lf 127555295051826) (lf 2023635) (lf 2023635)) (lf 1693419988264583272)) (node (node (lf 1499287) (lf 139647641436176) (lf 1499287) (lf 1499287)) (node (lf 17248559293) (lf 14966620196) (lf 17248559293) (lf 17248559293)) (node (lf 1925349) (lf 1153049061109858372) (lf 1925349) (lf 1925349)) (lf 141304358904001)) (node (node (lf 57727112241161) (lf 131953475846196) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302231115) (lf 114358605185036) (lf 5302231115) (lf 5302231115)) (lf 1080992019110232232) (lf 3424585))) (node (node (node (lf 9740205152082650513412) (lf 13087604776) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 64325524299797) (lf 7084333437505344225310) (lf 64325524299797) (lf 64325524299797)) (node (lf 62128917192721) (lf 8707800041680603316260) (lf 62128917192721) (lf 62128917192721)) (lf 132507057856721)) (node (node (lf 7600842271574514024582) (lf 927847087293972544) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8389140541) (lf 900818889574252596) (lf 8389140541) (lf 8389140541)) (node (lf 1777865) (lf 17181425726) (lf 1777865) (lf 1777865)) (lf 17114816747)) (node (node (lf 86871821664394) (lf 98966650126366) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111478853765) (lf 2097363) (lf 117111478853765) (lf 117111478853765)) (lf 7852597349) (lf 3195149)) (node (node (lf 90068884532267569981440010) (lf 13422362682) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344827939109294114947084) (lf 1153049057351761932) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129722712141) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 1335429) (lf 1335429)) (node (lf 61026049810471) (lf 116561655005256) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854109071898132620) (lf 9002749779680795328532) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69826572574799)) (node (node (lf 10403029131) (lf 14228676692) (lf 10403029131) (lf 10403029131)) (node (lf 11437260579116744491030) (lf 1080950780041494558) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1728659) (lf 9002866883166711824422) (lf 1728659) (lf 1728659)) (lf 66528306044981)) (node (node (lf 114358941237384) (lf 113262784675918) (lf 114358941237384) (lf 114358941237384)) (node (lf 34638576148511) (lf 1080977167783411770) (lf 34638576148511) (lf 34638576148511)) (node (lf 1728715) (lf 8707709977384637136946) (lf 1728715) (lf 1728715)) (lf 139104664395965)) (node (node (lf 1400995) (lf 113260972589096) (lf 1400995) (lf 1400995)) (node (lf 57729796874311) (lf 129751499767816) (lf 57729796874311) (lf 57729796874311)) (lf 16040927463) (lf 3309867))) (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (node (lf 105015105872015) (lf 13825409102) (lf 105015105872015) (lf 105015105872015)) (node (lf 113813078204559) (lf 91270471270436) (lf 113813078204559) (lf 113813078204559)) (lf 140203773485231)) (node (node (lf 918813498284261508) (lf 1080953531370700830) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1581239) (lf 1144006672785031208) (lf 1581239) (lf 1581239)) (node (lf 729111) (lf 8707709972986590625834) (lf 729111) (lf 729111)) (lf 1135041811574325428)) (node (node (lf 14295408787) (lf 98965710602256) (lf 14295408787) (lf 14295408787)) (node (lf 140200551833759) (lf 8855355999663247949896) (lf 140200551833759) (lf 140200551833759)) (node (lf 16980353229) (lf 8781587031169715273788) (lf 16980353229) (lf 16980353229)) (lf 141304358953199)) (node (node (lf 88859811120682653817520134) (lf 131953073193006) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107668906181) (lf 8707601870102859120652) (lf 128107668906181) (lf 128107668906181)) (lf 108807751488355205487820840) (lf 3408193))) (node (node (node (lf 4765048839) (lf 3539327) (lf 4765048839) (lf 4765048839)) (node (lf 8929043885775664726162) (lf 17046683768) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192783) (lf 17181212708) (lf 62128917192783) (lf 62128917192783)) (lf 62129722695761)) (node (node (lf 96216999387271) (lf 954870335466537012) (lf 96216999387271) (lf 96216999387271)) (node (lf 94905178124558541550600218) (lf 7822284274044454305838) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2023623) (lf 17181327410) (lf 2023623) (lf 2023623)) (lf 1693419988130267224)) (node (node (lf 12282224791) (lf 9297969740255699828752) (lf 12282224791) (lf 12282224791)) (node (lf 1630403) (lf 14966669354) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 1153051260938453072) (lf 1925351) (lf 1925351)) (lf 141304291885248)) (node (node (lf 11342766245) (lf 12214288438) (lf 11342766245) (lf 11342766245)) (node (lf 13893197963) (lf 134149814779916) (lf 13893197963) (lf 13893197963)) (lf 7449960491) (lf 3391821))) (node (node (node (lf 92918464454791) (lf 13087703092) (lf 92918464454791) (lf 92918464454791)) (node (lf 12148170917) (lf 8855247890182446678046) (lf 12148170917) (lf 12148170917)) (node (lf 132505178595529) (lf 93469628776486) (lf 132505178595529) (lf 132505178595529)) (lf 1085498367919587536)) (node (node (lf 44531361898509) (lf 918844288233209928) (lf 44531361898509) (lf 44531361898509)) (node (lf 138551351550132) (lf 100062001053750) (lf 138551351550132) (lf 138551351550132)) (node (lf 761883) (lf 17181474884) (lf 761883) (lf 761883)) (lf 14020088513050675347548)) (node (node (lf 105014032031887) (lf 109961766567966) (lf 105014032031887) (lf 105014032031887)) (node (lf 7822338331541218279556) (lf 140750105501756) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7852564549) (lf 3227925)) (node (node (lf 1053937981793255562) (lf 786490) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 114912724082829) (lf 90169483231246) (lf 114912724082829) (lf 114912724082829)) (lf 7584194637) (lf 3391835)))) (node (node (node (node (lf 1335431) (lf 3441009) (lf 1335431) (lf 1335431)) (node (lf 34637770711055) (lf 138551887888456) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028331806735) (lf 97866467393556) (lf 61028331806735) (lf 61028331806735)) (lf 110621361578709332567834670)) (node (node (lf 11476787339) (lf 1597536) (lf 11476787339) (lf 11476787339)) (node (lf 12819292339) (lf 7600842277067709333544) (lf 12819292339) (lf 12819292339)) (node (lf 102762089264516544363790356) (lf 103365502009386) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664576213)) (node (node (lf 10403094675) (lf 116561319755860) (lf 10403094675) (lf 10403094675)) (node (lf 69823216705567) (lf 7600959383852160712768) (lf 69823216705567) (lf 69823216705567)) (node (lf 1663131) (lf 8560145031993947045938) (lf 1663131) (lf 1663131)) (lf 9445872513900345000124)) (node (node (lf 88255274414891845003001860) (lf 11275272232) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874249) (lf 7231970428395444469768) (lf 57729796874249) (lf 57729796874249)) (lf 16577847527) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (node (lf 1071961176664260774) (lf 131955623329876) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8191291231262545068174) (lf 7674611236765148987428) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 131407143362735)) (node (node (lf 112159850864772) (lf 1135014319085289502) (lf 112159850864772) (lf 112159850864772)) (node (lf 1482921) (lf 8855301938875533361192) (lf 1482921) (lf 1482921)) (node (lf 974871) (lf 1153029268155433002) (lf 974871) (lf 974871)) (lf 8523800631)) (node (node (lf 14295670933) (lf 109960827043856) (lf 14295670933) (lf 14295670933)) (node (lf 1144019871287656606) (lf 954876377143345230) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1040479) (lf 1153052359107919932) (lf 1040479) (lf 1040479)) (lf 140204310388927)) (node (node (lf 6715398561535624495238) (lf 100067638165556) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128107668906121) (lf 6936741460621285212172) (lf 128107668906121) (lf 128107668906121)) (lf 128108608430249) (lf 3522881))) (node (node (node (lf 11208351879) (lf 878307490117713936) (lf 11208351879) (lf 11208351879)) (node (lf 33538661834789) (lf 6715371534432717832222) (lf 33538661834789) (lf 33538661834789)) (node (lf 62127843418185) (lf 7010609514903689986084) (lf 62127843418185) (lf 62127843418185)) (lf 1657386792527921232)) (node (node (lf 113811198713999) (lf 900819991971561526) (lf 113811198713999) (lf 113811198713999)) (node (lf 35738222026805) (lf 1080959575597514798) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510288981) (lf 127555966140476) (lf 6510288981) (lf 6510288981)) (lf 8523833459)) (node (node (lf 1220745) (lf 7527172381168909221904) (lf 1220745) (lf 1220745)) (node (lf 46734412128261) (lf 14966833214) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990891) (lf 1153055660595642472) (lf 1990891) (lf 1990891)) (lf 3162371)) (node (node (lf 128104447402121) (lf 113261912113206) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388921925) (lf 7231970430594467725324) (lf 44535388921925) (lf 44535388921925)) (lf 15906726059) (lf 3490127))) (node (node (node (lf 9731907717) (lf 1597498) (lf 9731907717) (lf 9731907717)) (node (lf 12685058213) (lf 9371765731446508404766) (lf 12685058213) (lf 12685058213)) (node (lf 114912724066449) (lf 103365233573926) (lf 114912724066449) (lf 114912724066449)) (lf 7852679219)) (node (node (lf 1140957193) (lf 1080973874818842696) (lf 1140957193) (lf 1140957193)) (node (lf 1564735) (lf 864791190456238134) (lf 1564735) (lf 1564735)) (node (lf 1007691) (lf 17181573200) (lf 1007691) (lf 1007691)) (lf 141304224768237)) (node (node (lf 999903581552427150) (lf 10603986974) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1630279) (lf 76974940848136) (lf 1630279) (lf 1630279)) (lf 15638241477) (lf 3408159)) (node (node (lf 2885984269) (lf 17046683706) (lf 2885984269) (lf 2885984269)) (node (lf 130306155323589) (lf 103363622961166) (lf 130306155323589) (lf 130306155323589)) (lf 139104127639757) (lf 3408225)))) (node (node (node (node (lf 1597579) (lf 3277173) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594852390) (lf 13690994764) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100948774286038799349235726) (lf 17181081620) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132507192090799)) (node (node (lf 7453250302387237781643) (lf 1597560) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282290327) (lf 7084360464600666636328) (lf 12282290327) (lf 12282290327)) (node (lf 9003002018649834406084) (lf 127554758180906) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139104664461493)) (node (node (lf 7748434236364146507923) (lf 13087211616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216607263) (lf 7822347334334842257472) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510321749) (lf 7674701321951836094524) (lf 6510321749) (lf 6510321749)) (lf 2089087)) (node (node (lf 1026919682362613922) (lf 100067235512366) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 99135754527527676485877768) (lf 8707745983091911983112) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15503777959) (lf 3424567))) (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (node (lf 1466419) (lf 16107044960) (lf 1466419) (lf 1466419)) (node (lf 1712209) (lf 103365099356196) (lf 1712209) (lf 1712209)) (lf 8855513644349823500462)) (node (node (lf 43433863667727) (lf 900827139132686376) (lf 43433863667727) (lf 43433863667727)) (node (lf 33539064487979) (lf 7084360467899201519662) (lf 33539064487979) (lf 33539064487979)) (node (lf 1777863) (lf 1153051258388316202) (lf 1777863) (lf 1777863)) (lf 17114783927)) (node (node (lf 3691241495) (lf 9664462864) (lf 3691241495) (lf 3691241495)) (node (lf 4362592317) (lf 14966423564) (lf 4362592317) (lf 4362592317)) (node (lf 1826975) (lf 1153049060707205182) (lf 1826975) (lf 1826975)) (lf 9445881518900173848766)) (node (node (lf 8486322024707295297670) (lf 112162266251316) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8560262138234951729288) (lf 97865930522636) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132506789159081) (lf 3260741))) (node (node (node (lf 7305658333200028598407) (lf 1135014318145765392) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64324987412517) (lf 756691606870229022) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843418129) (lf 9002857874867945439268) (lf 62127843418129) (lf 62127843418129)) (lf 141303419363561)) (node (node (lf 113810124955783) (lf 109964249595962) (lf 113810124955783) (lf 113810124955783)) (node (lf 68723570860085) (lf 8855256909476329340980) (lf 68723570860085) (lf 68723570860085)) (node (lf 8120967257) (lf 17181409340) (lf 8120967257) (lf 8120967257)) (lf 17114833147)) (node (node (lf 1269787) (lf 8855355968876922372112) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 15839420524) (lf 117111747322053) (lf 117111747322053)) (lf 1990819) (lf 3178761)) (node (node (lf 15637749897) (lf 12214796342) (lf 15637749897) (lf 15637749897)) (node (lf 59928551661581) (lf 1153024868095590412) (lf 59928551661581) (lf 59928551661581)) (lf 16846250155) (lf 3424597))) (node (node (node (lf 11342585993) (lf 13087801408) (lf 11342585993) (lf 11342585993)) (node (lf 16443154597) (lf 7379562407478526738462) (lf 16443154597) (lf 16443154597)) (node (lf 941365585509941392) (lf 17181229094) (lf 941365585509941392) (lf 941365585509941392)) (lf 16577880243)) (node (node (lf 79724190736521) (lf 927853686511222860) (lf 79724190736521) (lf 79724190736521)) (node (lf 69823350956091) (lf 900825483422728250) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827037) (lf 17181769832) (lf 1827037) (lf 1827037)) (lf 141304224719085)) (node (node (lf 6510092319) (lf 139648580960286) (lf 6510092319) (lf 6510092319)) (node (lf 15503794375) (lf 91268592222216) (lf 15503794375) (lf 15503794375)) (lf 15906676901) (lf 3244321)) (node (node (lf 7315218445) (lf 116561118134336) (lf 7315218445) (lf 7315218445)) (node (lf 130306155323533) (lf 17181032462) (lf 130306155323533) (lf 130306155323533)) (lf 139104127590605) (lf 3514795))))) (node (node (node (node (node (lf 1106053) (lf 3309929) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 139650862661696) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 90169885884436) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1135037413930598604)) (node (node (lf 1006739467) (lf 13825761358) (lf 1006739467) (lf 1006739467)) (node (lf 9002857884217955877012) (lf 954849990474891294) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1745107) (lf 7674692302657953431590) (lf 1745107) (lf 1745107)) (lf 68727597867093)) (node (node (lf 936828446616682632) (lf 112163273244748) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 69823350956079) (lf 109957605818426) (lf 69823350956079) (lf 69823350956079)) (node (lf 1827019) (lf 17181868148) (lf 1827019) (lf 1827019)) (lf 141304224522429)) (node (node (lf 352291) (lf 105564391079976) (lf 352291) (lf 352291)) (node (lf 8486430125394151096454) (lf 107761266884616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7047274535) (lf 3211559))) (node (node (node (lf 872488965) (lf 3424633) (lf 872488965) (lf 872488965)) (node (lf 105015105904783) (lf 116562057658446) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967751) (lf 8560145015501272629268) (lf 131405666967751) (lf 131405666967751)) (lf 140203907735727)) (node (node (lf 112709673787531) (lf 878307491057238046) (lf 112709673787531) (lf 112709673787531)) (node (lf 12953510069) (lf 819747495050919976) (lf 12953510069) (lf 12953510069)) (node (lf 729171) (lf 6936777505910978658346) (lf 729171) (lf 729171)) (lf 1135041812513849524)) (node (node (lf 10182981059645083369476) (lf 86871082516496) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 140200686117023) (lf 1080969471202164800) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389369933) (lf 1153029269363392572) (lf 8389369933) (lf 8389369933)) (lf 141304358985975)) (node (node (lf 30239724216359) (lf 113261375242286) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035271) (lf 90169349013516) (lf 128107132035271) (lf 128107132035271)) (lf 66528037642281) (lf 3506491))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1006706695) (lf 1006706695)) (node (lf 133602945163411) (lf 138554572243056) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750412361) (lf 129753378816036) (lf 53331750412361) (lf 53331750412361)) (lf 62129856946281)) (node (node (lf 96216999387275) (lf 954870335063883822) (lf 96216999387275) (lf 96216999387275)) (node (lf 94902964506261946789871642) (lf 1080959575597203502) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1728663) (lf 129754318340146) (lf 1728663) (lf 1728663)) (lf 1693419988264583256)) (node (node (lf 10671546515) (lf 6198817656675055681552) (lf 10671546515) (lf 10671546515)) (node (lf 140750441922748) (lf 14966636582) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990885) (lf 1153055658179723332) (lf 1990885) (lf 1990885)) (lf 141304224686273)) (node (node (lf 57727112224777) (lf 12080578612) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893214411) (lf 127552744914956) (lf 13893214411) (lf 13893214411)) (lf 1080992018976014504) (lf 3457353))) (node (node (node (lf 9740205152083120300038) (lf 11678277678) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 64324987297813) (lf 9371729702649489375262) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858317001) (lf 1153035864822644772) (lf 114912858317001) (lf 114912858317001)) (lf 141303419347153)) (node (node (lf 1187857) (lf 1080969474624847936) (lf 1187857) (lf 1187857)) (node (lf 8389107765) (lf 9298077846437966217268) (lf 8389107765) (lf 8389107765)) (node (lf 761939) (lf 114362363281476) (lf 761939) (lf 761939)) (lf 1144052860663513322)) (node (node (lf 1302559) (lf 100066161770526) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 2097375) (lf 125908377247941) (lf 125908377247941)) (lf 7047258181) (lf 3293455)) (node (node (lf 129204361715851) (lf 13690830906) (lf 129204361715851) (lf 129204361715851)) (node (lf 100344827939109294114897932) (lf 9003074034455920082956) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129722662989) (lf 3473751)))) (node (node (node (node (lf 1597573) (lf 3309935) (lf 1597573) (lf 1597573)) (node (lf 34637770743823) (lf 13422559304) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707854107422429315212) (lf 1153011674492731412) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69826572574767)) (node (node (lf 11476770955) (lf 786467) (lf 11476770955) (lf 11476770955)) (node (lf 11437512784544503578662) (lf 1134993975838441502) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1744981) (lf 1153025969352065062) (lf 1744981) (lf 1744981)) (lf 66528305913909)) (node (node (lf 114358941221000) (lf 116561319559252) (lf 114358941221000) (lf 114358941221000)) (node (lf 69823216705591) (lf 131948912312378) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056403) (lf 8781496953679609561138) (lf 2056403) (lf 2056403)) (lf 139104127525053)) (node (node (lf 1466531) (lf 116559507521576) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 17180983304) (lf 57729796874309) (lf 57729796874309)) (lf 16577798375) (lf 3359023))) (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 138552290541646) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532717199) (lf 7010510435711887654948) (lf 131405532717199) (lf 131405532717199)) (lf 131407411798191)) (node (node (lf 918813498284261508) (lf 1080971123556745246) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1499305) (lf 7379562412976084877352) (lf 1499305) (lf 1499305)) (node (lf 680007) (lf 9002857878166480322602) (lf 680007) (lf 680007)) (lf 2023543)) (node (node (lf 117110136283283) (lf 100065222246416) (lf 117110136283283) (lf 117110136283283)) (node (lf 140200551768223) (lf 954873078608461896) (lf 140200551768223) (lf 140200551768223)) (node (lf 138553297895628) (lf 1153035866433257532) (lf 138553297895628) (lf 138553297895628)) (lf 141304358953151)) (node (node (lf 100617059377319) (lf 11677925422) (lf 100617059377319) (lf 100617059377319)) (node (lf 119310502109321) (lf 1153011673955860492) (lf 119310502109321) (lf 119310502109321)) (lf 108807456308923179341512744) (lf 3440961))) (node (node (node (lf 9597689991) (lf 10939924496) (lf 9597689991) (lf 9597689991)) (node (lf 1089970077883973778) (lf 139654889193596) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 53331750412305) (lf 6936777502612443775012) (lf 53331750412305) (lf 53331750412305)) (lf 13577312605488510992464)) (node (node (lf 113809185431687) (lf 1080971125033140276) (lf 113809185431687) (lf 113809185431687)) (node (lf 94905178115550791936065562) (lf 864786792409727022) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1630359) (lf 104466221613116) (lf 1630359) (lf 1630359)) (lf 2056315)) (node (node (lf 12282159239) (lf 7379562399781945344016) (lf 12282159239) (lf 12282159239)) (node (lf 1663171) (lf 12617146428) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 1153052360450097232) (lf 1990887) (lf 1990887)) (lf 1157564759124345024)) (node (node (lf 92919941079177) (lf 105565330604086) (lf 92919941079177) (lf 92919941079177)) (node (lf 15772246155) (lf 17181016076) (lf 15772246155) (lf 15772246155)) (lf 16040960235) (lf 3359055))) (node (node (node (lf 11342520455) (lf 12215148598) (lf 11342520455) (lf 11342520455)) (node (lf 16443154611) (lf 819741997492781086) (lf 16443154611) (lf 16443154611)) (node (lf 114912858284177) (lf 6936741474914936373286) (lf 114912858284177) (lf 114912858284177)) (lf 1153054011731837136)) (node (node (lf 1140973577) (lf 927851487487967304) (lf 1140973577) (lf 1140973577)) (node (lf 138551351550132) (lf 1144014369366425654) (lf 138551351550132) (lf 138551351550132)) (node (lf 680011) (lf 127557308317776) (lf 680011) (lf 680011)) (lf 14020088513050675216444)) (node (node (lf 999886538786652302) (lf 112160789856286) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8412634141899923931268) (lf 140752455172156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7852564517) (lf 3277077)) (node (node (lf 128654337392778) (lf 16107044922) (lf 128654337392778) (lf 128654337392778)) (node (lf 130305886871749) (lf 6936723447322287325198) (lf 130305886871749) (lf 130305886871749)) (lf 8389501005) (lf 3490139)))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (node (lf 61026049777679) (lf 139651399532616) (lf 61026049777679) (lf 61026049777679)) (node (lf 43435743043599) (lf 103364025614356) (lf 43435743043599) (lf 43435743043599)) (lf 110620845065368920025317422)) (node (node (lf 13624270987) (lf 16107462768) (lf 13624270987) (lf 13624270987)) (node (lf 12282388647) (lf 783718700582027304) (lf 12282388647) (lf 12282388647)) (node (lf 102762974726248130400632852) (lf 104465013653546) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664576181)) (node (node (lf 12013707411) (lf 1135023667417153620) (lf 12013707411) (lf 12013707411)) (node (lf 34638307647519) (lf 7822320312737077985344) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056347) (lf 8781505960878864318514) (lf 2056347) (lf 2056347)) (lf 9445872513899808129212)) (node (node (lf 99517145063557) (lf 138549740404776) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135754527527676485877828) (lf 7674692286165279014920) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040911047) (lf 3424565))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (node (lf 1071952929991475342) (lf 14228062292) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8781650092566125297806) (lf 8707628904894762926116) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203773255855)) (node (node (lf 1171471) (lf 810740295393411107) (lf 1171471) (lf 1171471)) (node (lf 1581225) (lf 9371810772940340330536) (lf 1581225) (lf 1581225)) (node (lf 103367511432038938879508502) (lf 8560226092389193351210) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114783987)) (node (node (lf 117110136283269) (lf 112159850332176) (lf 117110136283269) (lf 117110136283269)) (node (lf 1144019871287591070) (lf 1080977167783559246) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 778271) (lf 1153055657642852412) (lf 778271) (lf 778271)) (lf 9445881521099734106334)) (node (node (lf 8486322024707362447522) (lf 12080070708) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8560262142083443769540) (lf 7231889365801174908940) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132506789388489) (lf 3547567))) (node (node (node (lf 13355835527) (lf 918841536031588368) (lf 13355835527) (lf 13355835527)) (node (lf 33538661834773) (lf 7379454321087469649950) (lf 33538661834773) (lf 33538661834773)) (node (lf 44535388905489) (lf 7674692301558441803812) (lf 44535388905489) (lf 44535388905489)) (lf 132507192107241)) (node (node (lf 96217938911371) (lf 900827140072210486) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362575931) (lf 819754092120686644) (lf 4362575931) (lf 4362575931)) (node (lf 5973385289) (lf 129754989428796) (lf 5973385289) (lf 5973385289)) (lf 8523833451)) (node (node (lf 1777813) (lf 900799096754339856) (lf 1777813) (lf 1777813)) (node (lf 97926681079912863791333380) (lf 14161576004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 1153055660864077932) (lf 1925315) (lf 1925315)) (lf 3293443)) (node (node (lf 11342749833) (lf 116560447045686) (lf 11342749833) (lf 11342749833)) (node (lf 59928551710789) (lf 7674692288364302270476) (lf 59928551710789) (lf 59928551710789)) (lf 16846282987) (lf 3539279))) (node (node (node (lf 92918464454789) (lf 12885426211) (lf 92918464454789) (lf 92918464454789)) (node (lf 12685058197) (lf 864777994169171998) (lf 12685058197) (lf 12685058197)) (node (lf 132505178579089) (lf 114360350015526) (lf 132505178579089) (lf 132505178579089)) (lf 16577896691)) (node (node (lf 44531361882121) (lf 109964249989192) (lf 44531361882121) (lf 44531361882121)) (node (lf 35738356244535) (lf 864791192066850870) (lf 35738356244535) (lf 35738356244535)) (node (lf 614427) (lf 129757942218856) (lf 614427) (lf 614427)) (lf 139105067245805)) (node (node (lf 8191210140077751713934) (lf 131951999451166) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5302198343) (lf 1152998479547695112) (lf 5302198343) (lf 5302198343)) (lf 15638241445) (lf 3440927)) (node (node (lf 7315218469) (lf 109964048269376) (lf 7315218469) (lf 7315218469)) (node (lf 114912724033677) (lf 114358739402766) (lf 114912724033677) (lf 114912724033677)) (lf 139104396091621) (lf 3440993)))) (node (node (node (node (lf 1335443) (lf 3309941) (lf 1335443) (lf 1335443)) (node (lf 11142328850567594852366) (lf 131955086458956) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100949364644900102929465358) (lf 6936777493816350752788) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203907735783)) (node (node (lf 1155085) (lf 16912769148) (lf 1155085) (lf 1155085)) (node (lf 16577388711) (lf 7379508369780556333096) (lf 16577388711) (lf 16577388711)) (node (lf 8117540287063797563540) (lf 129753781469226) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139104664330421)) (node (node (lf 1220629) (lf 138551552344160) (lf 1220629) (lf 1220629)) (node (lf 106115691372703) (lf 927847082797678656) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321741) (lf 9002866895261339729980) (lf 6510321741) (lf 6510321741)) (lf 14093884496544902529118)) (node (node (lf 1026913085091496068) (lf 11677417518) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 99135754527527676485861384) (lf 78074720927756) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 9076870068535266164902) (lf 3506487))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (node (lf 32439284441139) (lf 983136) (lf 32439284441139) (lf 32439284441139)) (node (lf 44535523156041) (lf 104464611000356) (lf 44535523156041) (lf 44535523156041)) (lf 9372026984762365821102)) (node (node (lf 81605370723237347941498886) (lf 918841537642201128) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33539064487963) (lf 819750793585803310) (lf 33539064487963) (lf 33539064487963)) (node (lf 2023641) (lf 1153055656434892842) (lf 2023641) (lf 2023641)) (lf 16577781943)) (node (node (lf 1237139) (lf 131951059927056) (lf 1237139) (lf 1237139)) (node (lf 175926223028284) (lf 14966439950) (lf 175926223028284) (lf 175926223028284)) (node (lf 12986944728738600517712) (lf 1153052359242137662) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 9408965512754617893054)) (node (node (lf 1384489) (lf 113261777895476) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769480) (lf 103363488743436) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1080992019110461640) (lf 3293509))) (node (node (node (lf 1122313) (lf 10940039198) (lf 1122313) (lf 1122313)) (node (lf 64324987412501) (lf 9371702681051725103134) (lf 64324987412501) (lf 64324987412501)) (node (lf 62128917192777) (lf 1153024869706203172) (lf 62128917192777) (lf 62128917192777)) (lf 132507192074449)) (node (node (lf 113811198828687) (lf 112163272884282) (lf 113811198828687) (lf 113811198828687)) (node (lf 8389107771) (lf 9371765743541136310324) (lf 8389107771) (lf 8389107771)) (node (lf 8120901705) (lf 114361960628286) (lf 8120901705) (lf 8120901705)) (lf 16980599027)) (node (node (lf 3959676955) (lf 1080943082923098128) (lf 3959676955) (lf 3959676955)) (node (lf 125907840344261) (lf 15839518828) (lf 125907840344261) (lf 125907840344261)) (lf 1597603) (lf 3211529)) (node (node (lf 1044928033423917192) (lf 138550679928886) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947140) (lf 1153029266142167052) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15772246187) (lf 3490133))) (node (node (node (lf 13490069641) (lf 13423108168) (lf 13490069641) (lf 13490069641)) (node (lf 16443154581) (lf 864777996316704798) (lf 16443154581) (lf 16443154581)) (node (lf 1080978823360118928) (lf 6936777503711955402790) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 16846315699)) (node (node (lf 114908697059469) (lf 954875282128011340) (lf 114908697059469) (lf 114908697059469)) (node (lf 35738356211759) (lf 105559559241786) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810643) (lf 130857722298476) (lf 1810643) (lf 1810643)) (lf 141304224719069)) (node (node (lf 6510092305) (lf 95668786282536) (lf 6510092305) (lf 6510092305)) (node (lf 13490512007) (lf 93467615510536) (lf 13490512007) (lf 13490512007)) (lf 16443547845) (lf 3178789)) (node (node (lf 4093943821) (lf 12885688384) (lf 4093943821) (lf 4093943821)) (node (lf 130306960629957) (lf 6936777490517815869454) (lf 130306960629957) (lf 130306960629957)) (lf 9298240007368016167116) (lf 3539297))))))
set_option maxRecDepth 524288 in
private def p32129 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b2c4118841908614d442087209d7b37c43654ebb8db214d418786b50e413ae60a0853d01a204340b7806b00ea05846c04eb78a76189439b873b099a1af419880d51c65388e29e837b08de388a75ac6b30d9539062718e409bcf14f41968de69d6714f431280d30e6e13347194eb18152008a24ac48509293abe1e283e4893b127470d83630c053ab61bb839c9d5719544138ea9905220523abc353072d001600287f10ead390634f8e408943121c29584a09d4f01fc752c47902193a8e0ad814505713a86272807f021e043404580b3007a00e474fc3b91d3b133c0ad4e9b8d961834746ce8d10551f7e3fe87de8f9f210c3e74e99806202aa74ac5350d623a520f8c18d03e13a5e18c8e849d2b183c32987251c02204a747c53b1d1d3a4e25684ab0525386e2438e1a8f0b121c3c24e918b56137c030837708960e72747c7410c4e1cea746c653102f206440b4c8d8a5a17ec3884c2f9902323412e8c2e9d1714b43884e8986c61272720c4870a563902743c52d0e2d3a160d382929d0711b46ba479190321e42740c5fb0a5a1c6273fc4871c8139be36388379cde20da73ece610d8d39ee09b812f004539e629587189cef0f1c28c4e758a2a103a739c12d004539c631387529cdf20e44124e6d8da61a24735c2dd0ddd39a635e8e478a761d0c7234e67890a1a1c24b4e658b4a194a731c4e31c3d382628284fd1c1139863ed88249cbf01d403580229cbb1a3c3634ded8d6237b272dc2911cb30b2c72bc79b0f4720e43d14e558da237ea729c031015d1e6642187989ca318b43db4e4f8d8e36e66dc87989c9b380441147e190861f8425b47b78d6e1aec2b044a189c612823dac7b70f69392e42487d390321f4a724c5fb08ee1032723c6dd0e71391634f852b0e29390e34486c69abf1acc6af4e41826a128271fc4df1c7b16943654e3b89b6117c29f4e3981a635da71bcd5b004538d636f87149c6711c421c4e3189620e72717c57703391dee3db877a9c5b145c38a4e2b85221e76414879c9bdf37bc4204e298dca1b8c2b04e2789161b8c3404e2584263362711c0d30869387e2438e1e9c430dd42694e1f8a52128270ec4870941386e1ae849c9c3311ac1e384089c2f121c24e47fb8ffa1fea70ac1170491384e29d832f0c4e1cf2708c62d0c661582707c6d305b21bba706c23f1a11382e30d861f0ac138260a681709c0f058c062816e9c0b1fec3fe87b29c071fcc700c843108137fe29685fb0e2d37f629a86b506061c826fdc5350d6a0c6c3904df9907220da3eec7dd0dde20a441d4df7847e0b2a6fac8290fb937b629a86d11bda1c8441b8839108937ce2c687368fab1f5441b47798ffa1de26f8c7fb0ffa20b26f7c8430f5537b636886ee9bd7058c0b847858a520d7424f475d811e0894320459d80c61e14418875c8b3716742cd84d29bd3176c31d4de78d7a1ce26dec18b0b3a36f26eac18b05720a7c269859d1ba9093e2aa85590236093a6eec18d1bb9379601c80b29bc7023c0554de18072356c0554ddf8ae617021d1c5750746170a6d0c18d1b4137762ea8da09bb71c2c2bc8606816b026428c40b18162002405a4dd98b1e19f4150872f0d81375e2bf86a49bab016c0dc4dd38a32356c1f880b28f7f1fc43df4dd18ae2180c6e7c54d0b8137360598dcb87e6101428c4dc986fa0efa6e3c37f0045371608b8dc3831e093a6e0c4e109a536fe2b885c09b7b016c0dd4dbb8b9e18023b2c8330ec936e642188228eab1d540024db7844601540f6854d037936d62be8600903f177428c469383121a4a1b9c34b08060dca38dc189007e0a040d1469384ea068a1ffc3ff07de1462208c2751b5d049e34981270822207a389c7130a061c6a6d9c34b06e536c602d84d2903b0d241ad86930f7a203440e4daf831200ec0cd4dad80aa06e26ccc1b5036e00446cc4dab8b02062413e819c9b1306246c44da98a821e1c41988008c1306243044da790621e126d2c1890086160c0d04da38b1a17026d0c08f03dd367e1a680570862165c1c34d9d8ba2174c28c4d9b8b9e18ea6ccc54d03d9365e1a580430b060dba3b8c7310ea11d661a580430b060dc2208c7590ee1102e2088501081536561e5840c9b270dfc27283be9b2306240218583033d363e01d80aa9b1b177c04d81ee9b1719ec1274d898b0219ec127800b03451826124824b0016151c0d146058c0a15143044d87830e012c10581aa8ee7210c3b94d598aea16fa546c57b0e212a0e5418d54950b01242c381aa9507355c3238d5894bb02540f8c5d503e1295e41388290f5d171e2e38a57150a169c5414a5b90561f1e40c87c68b8f171c52e85a514b5171e2d485ab151917162e385430b8935d629c8d74985706140c1818718550eb61128d8687470eb41d184d29b0f176c31e4d8584a215540f84d839ad205dc6c0c16300450f061be837f03790eee1e084bd077535fe39787509afb17642eb85189af71fd43edc8390fb535e60b1809c8fab20e43fa43e1878a0f823adc75b0fa935de29c837b078e119c21a4d7586f610e26b9c3c7080d19062ed81f08c7f19042a6863e9ae31af419b4d6f8d7e15826b6c09903dd35ae2c285cd0c2d35a60a3816102ed359e11781bc9acb15cc2df4d638bea17f42b04d6185ae27b26afc23f052109ae11f82d504d535760ad807d0571356e04680910a31) (ReplayFast.packedGroup 6 0x3f0e30787249f8302540114801812a20027dfc5710e253ef606f843a9b6b17546da4fbb8db20c4c3904fb98cf61aa27dbc08f03d93ed63148fb388d210da7d8c34f0a313ebe31284329f5b1a447354fab89a205da7a6c3131e993ea604a81ec9f4f00ec0d14fa58b6a16ec2b04fa38b9e1582735c6d31cd515062a087bf06ad3076676849118393e8670e8e170e2204cc7cfc57b06dd3e760b180d902dd3e6e05b816e9f330e1c2694eef9dde124a7cbc6d30fd53e563f4882c9f2704f472a86b50fca211a7c8c54f0d4919e633c86a49f1f17ec2fb836e9f1b022c0554f8b86f610ca7c4c06f0286056a7c3c5a70d993e1627a83e49f0719ac779c5f71de53e061e287ea9eff12fc268815a9efb17ec23b867286db00f41b64f7b8a2a10327bcc37715093c7e28e84d508a60d4c78f4f7786e215ec2064f7581ae036c011472380aa1c8a7b9c5ab1d6935ce2348d729ee3160c6d94f6f8fa61fe27b6c44115093dae1bd847e9ed30ee41a8849481c30dec0704f678b9e180a7b2c3510d06385a7b1c4cd08753d8619681709ebf17ec23984070a261c627aece7d092d3d6e01e836e9e7f3cfc4244f598836392c2114f57811602ba7aac4d102e13cd62368f349ea7144c2074f518d7a0cb439f4f498d623d227a7ced70a313d36307871e9e9712d43634f498c1a108a7a3c0370062102a7a2c03901553d0e6b183c9080d091635c82450d013d0627a84229e7f1f4c0ca4f3d8da23cee35884229e2312141df83bb06ea0d443f187db092505260a48f109e731b6479bc6b10e4110be6be842f07a13cd61bd84349e670f2c2044f3186ee1072797c5790c013cb604085bd021e04341dd803d1e57022c0594f29807a02ca6bdcd7b09253c9e37d85189e4b1fc43654f2382e6134428b873e9e431e646af4ee98a3a1a3c7744f1f892a1f6c78ec7f50a7d3c6e3ad881a9e33051c0114f178d621b443904f158a2a10ea789c33302e93c46121811c9e1f15fc1b74f0d9cc2124a785c3c708651ab61bb841e8d4f1ab42a386a69e130f1420e4ee98a7e35ec24b4ee5828e047275bcd7d0c793ace1948eb285830b043f54005800a1502759c1af04753a5e04780b28ed31d543b44e338bb607ba6dbc0430b06068a6ccc6dd0e7136162d286cc9b071b7439b4d679dea1cda542c3c50835210e70b883980820dba419c3c7086920c630783190e491f2e1bd83b6806700cc01b849e829f053c02984d287bf0f7c20d87cf0f951276243849c9053148477248279d663ada40ec56d1039208629e8d829033139477448118d6a3a5a406c18f1b09202629c8e32900706346cc4801831a36da3fec1c515091c8e0c58d66835706140d541e5830e07921abc34906ad0d661a4835886b70d241ad441d8a66107224bc485092d124e24284928a7f14c429f47218a6a1c820b5c53702d51c7e29a8722884714d438f44218a66108a20fc5330841106e299841a832b14cc20f41838306065227dc7fd09f51fa63fe87e88f931ff43e4476d90421db23f6c8330fd91eee41987ba8ed720cc3b5478b90321e2a3f2c8290fc91fc641488268f2f20a43cb47e790721f9a3e6c8390f991e5641c87948fd7210c3f547a190861e823c7c8430f1d1ea63d488108fdf1ea440447c18f521f023b3c7f10ecd1d863f887608edf20343b7475590621d522a0c8030a811fb6400854089f71fbc27d47eb8fd613ea3f3c7ed09f512de3f384b68fcb1f9425b47e98fd212da3f1c7e3096d06b60c281ac9c7714c471d4f078032370a70dc4e10a52386a782c14102e11c9629a87249d1314ac7444df38a7637ca764c4e51d913a3e36e8e8e9bd714f46f54e15831e38526d6c18b1b591d760c6875c94bb063452e4d8b831e362a6c4c2731b110f060c583c0875b16641d64641831a19020d1c189034506860c481a086d70d2c1b5437186960dc2340c48b0d0135b60c68d6c823b123408e419d831206720cfc189033d066e0c4819a8377062c0dd41bd831606f20f4c18d03d106e60c581b8836f062c0db41b5831606d2252c4870949127e243849e8947121c25143d1869e0f421b6c34b06d90dbe1a5836e886b14e421a4387869a0e1a0f5c18d03d507be0c681ee83db06340f644378a7210da219c539086510e629c8438887714e421d473f8a761cfa39bc53b0e6d1cee29d873a84a3063c128424d831e0932124c18f0491092e0c7824a82eb14f40ba416f8a7a05ba0b8c53d02e11ce629d87388e7b14ec39e4e69864239a2713c6b71c4d36360c68d8c9ad314f46b44f03827e056a0bbc53d02ed3c061be84d29dff0dec23783be9dfb381c01141738a7a05ca77dce4d0d8d3be62a785c09def148436886b11dc93a26243869b1d1137ce35d8df29deb1a6c34a8e0a9de717c43db4ef18b1e170a754c53906f6134a703c53d1c0d2d8e2488b628f8b3aa43e24eef9cc21b22776c0c50196008a775c3bb077215cc2c885c09dd311e403f815b099e0efa772c4dd1dc93b9e35986c69dcb39bc3774ee3904a1b0a770c4471d59295e52b833e9dbf117c3294e2f831238ba76ec7b5067d3b6e6f7833e9db3137c2d586ca9daf1b8436f85609dab11ac2034ed38a0a145c38c4ed18f5e3b3e41487c49d9b17dc2f885609d9711e47504ec9828201fc0ad4ec78dba0cbc7474ec582b63b0e13b82ea9d831a5c34e8e0a9d7f)) (q (ReplayFast.packedGroup 6 0xc8c81350f18c261c7a480c377088e107247fc90111fe008a877c67b049943b601880fd1ead18863108381086535e606c8d789e9f14b47a750eb89b6111c29f50e9822a024c01150e789b64396290853e9e9b1b647a650e3829a0c7c0ba46c98d6616ac36450e19092212c3e987fb083612a429f50df89c601d4099815aa1bb136c22f8840a1b72efc61e820319ad43662ea90d78afa180a55dc5a70b4a2aea86ac03b0165434e44c85a51101434640b87f8a19f14ac2968db2a19b0e242df50cb8af615fc38950b59422169c4c44f1d88a63c72551c9930b4a262254fcaa30b4a2a7a5bed0b5038e070c5be50b5a16a2dea864cc4d03fe2f3a863cc4b03fe2f327dbc58104fa1aa2656ccd518b731140f98c9c986f176c7db4bdb99aa2f1c0ff8c44977714b42fe871697732ee462b81f517ad2ee60fc81f317552ed66558bb903fe30d25d4c11704a12b665dd8ad9176a07dc5d44ad983fa2b625ddcbdb18b607d46564bad975a07e40ff8c36975b2eec0f98baca18b137422c8fe0a187070c61e50c1803a003c05950bd923a169447950b3992e30fc0f98ccea15730fc6708201199d41ee01a8e478afa067a614c1c3187d24364868c2911ea11644764c2988be114c482490d923623cc224890c95bb08940db4adb8b02067256cc2031865294e5298743068d2a6e00680aa951b176c6d04a698a561a6c5468e1694a70adc52990b320f6391c17487430dba1cec30586af098a39a429d90ab14d2176c0f790bf14da002400c86270c6e14ac38681391536313412d825d18512a6e54d8adb15ba430456c4a699c8e0ba415b8e690e8642ac529907b136a29a455390b783263132536cd8d0bb629ae6b6851894d333941618ca494a70adc85e90b320f6391c17487430dba1cec30586bb0d5e134473490b70c4e18dc3168ce5051626dc18682c32186294c5348a6d14d643062d3844d2181430e6f5817503de1c8c63950c189ba3a343654fdf9fbe1b2a85bc1b7216d31ee63d81f7185942fe2ed81eaa17b41ec1748e470e860adc855823f189a064c4c250bb926242e60bd8968a16f33941458c7ca16b071461650b39cd20ba483d90b193ba27c411f89c6a0f739a4174874320f63332850c15f1abe0c3485050af9926331c0fb8c3aa15b006409c50ab89a212fc0cd8035007e056a854cd5b20be02aa853cbbd03ea30ea852c57d0339428e01c8138a1431e6c3d182c68e471664391458f8b1e1b0284fc52b0bee1a6c388509d8b7a3f3a84dc51f0a7d426628f84590a7d425e28f84530a7d13be27787e4a12b037406c8022a12700f47ab50918ce610a4335508f831606240ef508d807e12927ebc5051fae128a845c5a1208d422601f8043093d421e2a2863ca10b01dc0ef803b021d420e1ae9008a0bb1c5c82e8714a10311cc2fd867295cf17ac2f68ae6a0ff19ec83ec5790d4941ee125867f0cfa1ce283cc4790b7a0efa83bc1b30b3d41d623c8d96a0e71b443638e4d084541c676b8678a0df189c39e873b097e1aec281849f1c3a15fc714506d8b3606f20a5c4cf029610d4835c3cd004541a621c8437099e14540bb478589c21e12833c5d307a1419627083bea0c715342df50618e8a0c9c1a3505f807200f424f505ba072416a82ec6dd1de6359a0d8c1b10465416e7769059a07205d40b9814b1b0134fe3098d3ea0af1edc39e5055818e0334011406d80ee01b4011505380763f9a828c08b01c5394639c8e510e75413e6db81de9f0b1bb40508f84a09b02040864f1d86a614741f087cd1e39412e36c8840a093144c20350478982133c1de504588ea0eea821c4070a263232820c383019e10d281fc5550d5140f616d8d0aa0130204804503b8d622dca7e9c13d1fa540e60b0814702e140de23c810e9dcb0584772503582be0b743698e58a0670c3409e8d5f02be1e7c3bc816aa06316bc817c0630ec2201a796c4791e5940b60b08518a0570f140ca50298a261cea78cc14b1e31409e06881729cb308fc1868e591abd3f463598fd0a0371b7480d50258d661ac44f05023864603440ba4f959f2a1b2a810c3270e71407e1918174a03b189c335501b8e2a0d0472350198da617a43784d5f827a357a80bc5550c0540561e885189abf0c346af50138a4239ba808c30b03c632ca807c22b03d140362f786f0a0170f143e78194a01316f423c83ba9cdf1a247375007a00e402464a81ff176540260f981f5177d401e61e8ba703f230c2802c1f303ee335a801c54f0d51400666d8bcd03f2328a7ffc03f1ffb16040d14a619ffa298418e831314dd29865308315157d3ff67fd830f0636298a7fdc31706160c6453d4ff9808236ca7fbc0d502193fd672686ca8767380c29f43a787660e9c2694ff38b22163c2694fef9fde10d27f8c51d092d3fbe11884329fdb398424b4fbf8ae63efa7f5c1f319493fa635a8841908214fa7f3c57d03453f9629e853b06712dce28e8f5c96e3136434785231eb91bae5b886eb16e53f8e1a984949df71a24390c6d11df61c827f0c6c71fbf37c429f4fdd8d621acc57d4fdb801207b27ecc4d90d0e14947ae4fd7898205c2737ce6f1cd93f5635a8e2a9fa71acc75d830f047e38ae71588469fa33bec75d4fcf86f611b41df4fcd8c4e1cf26b9c5fb1ae53f2e313873a908321043f94fc98a5a17ec2034fc79ede107a7e2c6870d8d) (ReplayFast.packedGroup 6 0x16ac55151b38a76121c29586dd1ab546c6430817d11293c0e271812d1e05443e21f845314513c36448817d10bd34ee26c8f0c9a2b44348874c279a2a309c12f8d3aa35f07641d58044a35b12e4263815aa357312c68081f7194546a65e684911741469e67581fd193146962a2854d0b85468e09f811ca3433344620820119d5467e0a1805ca33b11c47fb519ba14a06742c087108c3b363411c86290c3a0f428b4ccd119b6124460b4e9d897a3a725dcc07f22d22ee253ac2fb14e946661df83b90aea36ca8cbc04f006202128cac6dd0c4e464e3a08736a32313940ad80830571463e26c8e5ca31b45cc36c82d5047e462e42287a30595462624285230fcd3a6e445888d004505a6438886f004501a63588e9a80cf1ac43e7816922f50006033800100d11b1636284ab0d99422e3148f8a9f0f208c70091729c971c94725902a9d1b1a3c26c85a71d1a3e1a786cf0d0d993e5e0af8f969c9f1acc7278d5e916b136434384930d9a0d4484548b3916622d40115187828601c40ad4e7d89be148c1a9868f1cf9461635886d90c1a3d620b4c1690839460e17e82f713c146060a6832902e945fe06a86370871413623c904ca2fb0b5c19f517b8a6a38043f084f189e23cda8bcc51502dd3f8e2918fe294eb0bdc17e8a74a0e71ac4839503b89ba40ea850c23f214139660af8e58a0371d0c80d4e3d89b638f27afc52d1ebd3ba626e8ee89b0b136c6c251078606441a6d1c5731b4520c635a8830a2ef051c0b751498a3a4522164c57f059145d63688dfc95bb166456e4d79879a35e286ac08f21a93d860a68f609fff0a147ff4e8989c23a228b9c6d905fa3cda835c439086e0e0c83551719c76117c3fc88170ca945be35d86b71c52382c39d4dc1890e37028b6c6871cfb39f4249516b888e0ddc20d442f8a32025c217405380a60e941c343df878a0f7a8b3c3c51201406616c9018a2bf10ec23d48d386960d342a8854909c2457a466d167119a1a1c46951698aa215242e191570b81459e3478689122d1f7634887dca2cb135429286870fbb1f7424b5163908a45866fc86eca2bf0edc1dc80810b8135563438d54a29f11d48a7515d8696156c2a484e3093e385c09a86a4a2b7020c5dc51598d62412a31dc63b0875455628b871698c322548a9915500fe31843a387431132227444088a50d62117c26e8e3f104620b470087fb0a7e13ac6fd82ad10e131868a9915500fa1524159855100fe170c8ad8c6122b2156c2a486a9113a21b4446868f1aa931862ad8549056645548a9807d0aa201fc2e18865001e06848ad86a906963df444e888110da2234442868f03260d4c630515b869614ac2718155093d455615b9154a18b147c8625159a1a6227285ed0bd123545568a9800f0aa2152400b886522aa0acc0d091570b86246415681baa2af11e48a7515590ca003c2a88549002e170415681bb0566068448c4bb986960d3427283bc976b2ee45da5153912a05ec4285151801e007405580b3121711dc7e4419183222b641008bac91fb14ec244834d11df1af448548ed91da110422988ee91db23f422388ec9f930d2c1a78fc8a29f0d2c1a6914d80fe13941dc4b7d88e22df263cc34b069e14b42fd840e96fb0d3c1a68fae92332df45c58c45038231e2485c14509a523ee48588fb06a624628a5c0c9079a10d28a4c4d50a7d0b2624d8370858f0b2427c82c6a01f16342eb85609c0702548074b618a7e380c38f4b3f969a2d841098b3e968b2d4c5a281f31699451600880aaa22b0acc3754b5f96a62d141008b5e86e700f42bd83728dd71bac7fdd13316a62d140f98201169a37745af4b558c4618742b04ac187ea365a375c2b516aa14ec13e8ac1033e15f488a8a050e9a1baa560c27b006a132c25d815a94c314ec29e8a61158245147fd831115dd451e003800901c9451629d853d15823fec5308a748ffb023c0f84185830a1ff28a1c103015545060c681ef0aae008a89fc00d0165445688a8b52a27b00ec723513b8a8a067a88ac50909fa2d7c38c8201222944e604781e8a26f15dc885c03b033d2d5619d8b550556442a5aacb55067614ec29e82ab066944d62c981b6a2672cf45a281ff16a53c7626f8f1ca26315dc0ed911b806a067a0eac1d5223544be03187610f0544b62a68602a25709f438a512982f627fa893c59316b544964eb89eb061e28ea891c59903752d6e3318dbe96732d1459c81c716b544862c981baa23f06ec11b510b8a7614f4885911f220e440e8818a80a23f442c29d853d14e22be488ec31515d5446e2c9911980a206ea88bc599036d445613e8b44a1f301540da4b03863a2c0a5a3cb47167207045a24ac18a7614f45308a6721f22b02889c05103712dbe02881b494bf164c0dc46eb8dd62dba52acb4516b6070c5a342c18582297c18b8aa885830c7418c8a54857f0afc160511189b62c5a887c97502fe249a886c17902fa24f2885c53d221629be184830305fa29ba885c53b0a7a442c57782fb14e9442e29d853d05ee0c0453d510982fa2642883c31b061e29da882c04921e9440e1868b02a20316640dc50ff8a761d422c2c5850b5d43f607380aca1f70cec3a850f9861a2b2287bc30f062a295287ac5890355298629d853d14c143ce2d787ef8fde1e22147c5991b590a3614784b505191f0604a822303d91d8e3e08762a04f))) (q (q (ReplayFast.packedGroup 6 0x493e2ea8d6ca44b1acc942521b85be1bc288ec47506ba1022806c07702093c268f687f28d433c2424a45e58b4e47d43508377249e1a142f24abb809e008a45ad11d034b44340d2925f108a1f6c0be8abb116a04d490d48b5a4be211c3f888451bf21f6c15a8991055627647b98a0f09ca01fc0ad900d143a1e14519852511694036368900c8d43137c91241a5a55205f44ec8a43034a28cc26c85250d0e3b9c4128df91c1e27b20d2c17d2556287409e83010d66059c78691b115760ad427181350f0a264470f8a0f0d421a647b988230f320a4c0d389ab1c2227b416c86d303494aae180817d25560cfc956c2d913d94aae0be8abb02ce345415a89910a4e04f418087ab0f5a1ebc3b98df90fe23dcc50789ed02be40640b58a3d016e3a9a7b9c4df1ee506960af813d0ee61e643d0816b05260b3405b81a503c208da954c2ab15754a9e01481829eef3ddc204513b8076023c89d81eca54b11ac8a5521b823e486c51952a38d0e383a950c47708154a7e2a480229ce31af41958e70a53b0f1c235840c9a770d4469d4fc589b23f121b2c01302c90116040810e80670d94019905f211201127bcc43f1ef14a6e708925ca437149490d527b8b561b12822c35d00fe411255dd27b02fa2aec52052978892194a55dcabb02fa4a5a94cc4c30a314a5e4f6927fa06a276255dc17d157649fa94aca570d8949fe1718a3313da149417d927d1cd92aee55d82e30d1249fc94a910d08ee0abc0be89ed13220bec52b86c50b4216ac507835d252301fc1dd4abb85c61a2419d875315761a9c9484abba4fe0cec94a82e302fa28f488684e3055e2aec70d835d00fe11d47754abb8ea6171455d82ef1a614a560be8a1ca4cb499441d52938a4a383a948c2ef1a6d4a3e1e39200a51b022c08752898d4e144c281867906ce4a22945c5130a06386c1ae8679251315e420352878a424a1626e8fe0a507189c92e52818d1e1b1278dc6531e36107a93fd27b02fa27b452082fb05b21b4c29391c724fb3b7441f4dd7893e375c70e527b82fa270a6bac4790c4a35d41bd80c9019e0ee41b280229e9712b47a5511d82fa290280bc5a509be1fc436684b11c7d3c261a883ba9da3047c8c8480b88823c2230cc31b2239179e76883968bcb17942f3880b0c312cde26c852309252b560a1901695a72b54312862715a52b5659b863715a949e65e78b8f01d22ff2780c6bf1e010dae2bd836aa4ef1d0441352758dba1d048ca83310e7149ce17d917ca4e3295c75a519986f611bc8cc526fa2e637be6f7917ca01b149c172900ca4db149c707526b8d3a1a5c2b052698bc63aaa933cdf30b7d3bbe26c8eee8eaf11543ab52658fe2498e2d386c4a4c3177c1e8525f86123c5a7a5c7f11e95371e1a68dc69ecb182c54247658eca1d7a366c7f11d9e1b347b28396a4bb1af4195873ea4b71af439b52598b7a19b292bc5710b7d479e29391e68b3b0614024859ca4ab1a1c37752538d3a1a5c7084e718e7239c439f52518d363872927c5a508aa194a926c32b1d1d470e22180bd2385492e04083bea403189490052498aba1a92562c30505f62b12923c311159d491601d92029f23150c7c852438a92156c35252418b3606ea8dcc5510ab61b048dc523f8a9215442df523d9fe616fa31dc551069a155c1a7863aa4770ef433283b8a473152c2a985c0a46f13647ae43d78a6e057c36983d6a06f01fc81b4f7180863dc291ac5a719f948ce865836aa4631ac436c83151d7d373e2a28dcea45f09ec916c03f034148ae2378ff6a453089c52e5227807e3f9a912c4551d553fd63588f370b4e3fd2911c1b5036e01642cd52218bda02845e4521f813607b280bc37f1b812c462a3901695f7363428c43e78baa07ba1f1c3e309d20f9a576caed062a0c3457d4aed96220c6c57651fd8e8647f290ec6450b4e2a7a90dc4d91ccd10962128518a3b714646be91daa2c71b448b152198a8a15543514db3807a36ca8b1d1631e2d485e25d8518a42b14ec6c6808f0a321b940f75213835e08ca908c67b23c1483e2bc857b09493e5e29b8f96965f136426f8b2ea41b0f14220861321c21c92905c37f077d48262ea81eaa40f110484d5205811e02ba901c58103413bee3588efaa40311c421b51ff870610ea8fec6dd0e2d47ee31491f981aa10da8fbc53906f637028fac5ab0a460d4c69d51f3812a08ea8f8c1e3194947be26e851f0d1e35ea8eed1dd1069185e4058616a3db1e8416651eb862621028f3c6d323cd47a63438d7aa3cf0b7c806508b88da422a8f2c45b10813dae1de8f6b0775478e368884087af37e43ed852709b21a1c24983d7231135ee22983531af614fa8f0c5810d49477e21b843b06f6120a8eece011e2d476e31b83d087af0f5c3764f859bf21f3429385ef1f09476622d909aa07f151481f495988a625628ebc68f092d47562d083bea3a70c9452951d185b6473e0f182cca39b1c6424ec4e10939472e2c08718a3930c548254aef8066056a3d8c2f90c220cfc32988170f6125262d285a7129129d618082fb15dd29be5378a7514f5471e17186890ddd471630891c31e3619428e1c61120553aae75586ca8bcf179c2f287eca38316cc2dc8e28a37f311c8028c9ea37b1acc3588af8a37707bc2a281a2a3730d3424484d2a36f17b432851b5a21e110450550b590a205fc44a4aa3a16a) (ReplayFast.packedGroup 6 0x208c415837506ee0de43cc881714524ae42f289ab143a11ac8bf4497807e066a210c17d06c600142d583890e8210844e1858b092e33f22c5c52b0a5a28cc50e868f23e9125e3a086dd1be6170c2fb85730e2110861b186dd0e82209c0be80050b56137c0b38e4123623c344f68a3305f6108469e82ab066249d43138f82884328a41bb87410dba0e246f985c30ae6323450e9273221e0d4c2f34245848a358c38c441780fe16f484784e500fe413481b90790116371a066c07f08f23a9408780c7019a3ac47504355a33203246bb403389ca04cc0194291831e062c152400586c614dc7f6807f09ca05f44f6815f05f6001452186b10db245cc4228847109621343f887790f6a0a444ec813d231a05ac4e18e411466121426c87e50d960dd42d08eff077e28a423a841723122872148c2ab13860b5419f40059fda05f44f6836302ce46c4786842113b2125c5198e4f1386001450e84750a5a35844f6842113b2125c5198e4f1386136435982fb09ca01fc1b18291099e0efc19f85a11e4a1eba148c6dd09ca01fc0ad82b504fe09dc4c887150e8228f4120c5a724e100166b0800481770afc148400582ce46c478684971466136421089d90d6627b417d8363000a134493a8a3d067e1ebc3f886cb0b4e0ad488440059466148c1e984d9090a1acc09e8893111e0bec0af84e500fe14dc0ad811f02623d748cc86850d1628a41e2833f0f561eb43b987990fc21fac3ed816b05220a4c2c5804d0db6125405d824106aa001224bc42113b227b417d83631c82270c16a8d5f0f321eac19f442186c61b744f682fb02be051415782ab0d7a26444e182d50842287424b8a330d1e39e451e874105d637fa24bc6dd0a7613942438e891c36411434a8ff30b82382c8c9442180fe13940a2815b023e0aac4e182af1322108451984d90d1e2dc429184971cf212d43ec8a3d0ee611e43ba816a88431af40a286dd0a76139403f84871e06437c6e08ea906ea371c51491b3078a0cfc3d587cf1eca107421084430c16464c51e4f65816e02f408389ab087a3d9492e511d820a043c05b843d0839393e26c868f1c9d40d623c927524960ae253ac30914e93fb60be8a0e9ddf1d0431385fb08ee19ba74fc2e1138539e62d392949ccf169c3294e6186f645fa6c2c695253535d634f8e7884f3323413c8dfe916b1d0436e8c8c8eeb02dc08643d581aa18a4404438b8b4e3fb43624363916a28141ea86870a4a22d492f836314020e2c4fb8e3b07af1fdc3f88d8487171a1c03f838b1d3e273a1c5c4e509b21a1c2928145055e056c4c3811f24c63984733436386c6497c1ea88b51aea27dc1c589b907ae273c3ba85ab055e261a3bac77513c50e2e34385250a6e0aac4e7813d0d660e2c2d58df5856a261a1c5c4d9090a1b0c7778823105a1f843fd838b0a7d1dd626c86870a4a37d43ba88250fea1b0c87589fb078e12d473586b12402281a735c15f016e03540b58311134137d636985251bf20b7c3774d75a4be22d41ea84d90d0e149403f84e51cd6273c0a282ab02b626e408f8e671bea20ec6ba4e6b8d0e3a7a1eac8b513fa0d8c88e83d5116a497c50084dd0a4239ac3fb87f1206a273c3598e3d13ed447623a911ca06b0aac15789b9130e1a249314e6b8a7e38ec21e911d13ed0f561b18477223a39ac45a925f139e27dc1ea89b9206a278a1eac9cf0d66148426e82b5255e261c411882d0f3238043fd92b907aa43ac4d089fb01aa4a3a88ec785026604d470d9045223a15cc9244e6b828a437c15782ab06c611dc45a925f10f226e44c385210d1244744fb927b1cd6209288ec4e30a52121c3c2835d00fe4a2c09683b90992371c6ad83cb223934ee74e8d3b077147a650085a7130d0f564e78e55140d0e661bb843f07310d8e92f8363116a0f544fc89fd23d2273c343807f1d3f1acc74f43d586c622d44fc88b5055626e44fe83d513c547a629084dd13fa47a44fb436386c6497a95bc05503750d8e95b88b509ba14844fc89b90d120d8c50084590a7e1fd4735cdf91aeb39ac4f143638d12138c43e88790a4213741b189cf0d663b9c942882308a6110470089f713f6395403f8d75140d0d8e43e88790a4213740a290df06c620b43fd853f087a114c22089f713f63a9c03f837b2296033c24ccf0300450d8e27182af130e051486f868910fa21e424386c50d8e49ec2d086b113ee281c23c807f103214ec1df83bb1e060df46e38363093238a46ad9036a56f4adc45a925f13f2280426e8521056a0aac75ec459130e273c29f85a70d663af295cc13d062e3a1295bc8b524be27e443c887d09ba148427182ab255e273c411882d1c021fec72a853f140e114c22089f713f601fc6bacf031ae94ad62bd85791c2d4ace3448ee6a5633dcc55b4f6d9eda27ea957c2b5055604d44c389cf1d6a3dcc2d0881913ed4aae05e8f1b8c223c6a925c4cd097e16f492552a98f0a09fc70d525f916a27fa419c46b10652b461888ad09fb3035421a4f978b4a16ac55a4b0d8b56261a584c54d0c012c16582845f088e2c32582cb05089a2c2274fc4e50a4213747ec916d250a047c1a8843d1d3d0f5e24286890a42137429b83d687ab1214344852109ba0f5259bc8470fe21b0a3efc07d021d0f5e359813d1dce4a148b6882307161f821eace6d07ae20d441e87f51f2e1f7c29f83d5166d)) (q (ReplayFast.packedGroup 6 0xd7e2268b14819b01341b184771f92105c55e807f09ca033415c9009209a16f483c87df211e0d841af83f11032130c264837d06fe43a47a7431789ca14dc4dc89cf13fa27fc347813d0d66136428e8f5d1e22047c2d08d3a819b2af4272807f1d4a0d8c026841708ee3f2400285371b72273c43c84d9027a03344d083170c2e281c2788df48c2f1b743a08278882f0394026800506c6051455e807f09ca0aac0ad811f09f2105c4ff44f985d634f2072c04d000a0d8c27180e5157a01fc8a784751c360d747758879120503961b18e41009a039455e908305710396002804d06c614b423b85fb028a437c2718abd00fe0d7478183b9080e0f2c43c8dc6809b013400289fe80cf131c0a18e36809b00144fc881100ce013400291ef13f9019e00289f901ca138c1b1852b009a0014229851f1022209c8de84dd0a7e1fdc3f887f31c021e643b98a07139e21ec43b831b1bf604f47738725052613e427a86d70daa405c346858902d6019c3f682170c2d209e26e851f009a114c29f800506c603943fb86dd0fe2138c295838909ba273c3598ee71c7a1a0c50087411f412046002881113711e7676f89ce81cb00144fc851f000a01341b182af01ca281c358845309ba14fc3fb87f1161a1b2a072c52b09c60514243853b0d7a23f426983750f3a27e426e84530a3e14fc07287f68f3b1b74271852b071216942d588bb156a1d046b38fa081cb138c366404d800a27fc3ce8005157a27e428f81671022013456680e5000a46f426e8a0108b214fc3fb87f1155d0396272807f08f20ae4804904d0b7a42743ef808b1032364c1b98ff901ca19b42c1822f03bd105e4fe8a0713721a3c81d404d800a27e40028acd1022105c41381bf0a3e46f426e8a0108b214fc3f987f70f3238043f88a07139e26e443d8877027a0c6c4188dfb1dce45ec14987250dae1b54346804d21ea16246d4482790222b34413841786c614ac019807f1e06105c15c4acd800a27e41578005159a147c26e8a0723d2280435884591fbd2b3603f84e5000a281c56689e295c3147c9064acd8d62147c26e91c91cd648c255ec00513ed1e7600289ff000a1e7403f89f68f3b1e7455e438b89ba1474347838a957b00144fc4aaf9372463c4fe479d90222af43ce82af0a3e137440880051402273c4dc84590a7e1fcc3cc8d5f13c51e76408879d157a209e002851f09ba3af4500479d90222af428f80050f3a209c4088005140211642728ea3023e00145578ee913712abe00289fc904f13745708aaf16362c5c413868f0a7e37c4931479d828a138c408853b0d7a121c2698375157a0d8c36e800513ee3aa428f84dd140227ec22c853f0fe61f3c3ce91c313412af6002836302ce2af4157903513ed2af655e828905712af61b184dd000a3d9456689cf06c61d0426e86dd000a1af4926873716d6182c57984e51d46047c58e851f09ba1104774853f157a1fcc05e900a963b00144fd4af38a3e2b2c7b68b14959b1d0428f86dd15e61af4926873716d62b343058b1d1edb02f4220902b1ede14fa7b2c363000a059c4e78f0309c614ac24387410dba14ec35e88fd0e6e1ce45b5861b052a3d0c00d816520293d0e36e8741213e3bd47138e0a9023001440889fe9e1f1b6425a4dc19d7e1acc09e84df000a14dc2d58f7310463e543cc837725722c7c8ce8ace9023370426f8005056a20444fc845321361fdc3f88edf9ee6261a408c2ab139d13c6408879909e2208c1ba91d51d693b062d38eb49d7f0ad45594ea5827e04ac0ad4df38c1a27ea6e0c0051b8228041b18db909b227e44ff845921361fdc3f88df3056a47a26f9c0050556273c35984d90d9537061b180051b7213646e08a070d6237ca735c5a108823f3c4fd4df39b7214dc4fb82ab13f227fc4f189cf0a46057c36c91c9027a3aec2208845109627ec8c487791cd60f0c79a4dc186c600140b38e411b8212fc26689f700fe11e41df83b91efe16dc7fc4dc1855649d26dcce4113f934f636e87411bfd2ea636e8741116a3b0439b4b71813e44725b5c6dd24ed2c866ad80b296271b743a0909f111d240e29684750102386c1ae8695077616d47a18fa49127387425284e11b2d223e8b78738904f117c22c8b12859b1e8c16647a9888e2c823ced25d0c1618dc7b6478989c63e2424f836900451b6e014856b0305045e08b803f02710de61a98902800b0de400286db02fa28f415a89c3055e27643598e3f10461e646af89ec8593010416447758d6638fa278c6b10f3e1e743f4884709e11b6e0be83790db61dd415a89ed138627647e98a428eeb1b6c0be837900fa0d8c00284df0a6e059c36e874124ea209c35786b71efe2ea415a89ed13862764514813d1abe08fc1bb879f16d61fa236dc2af06f11a2e115866c8bcf1ea43c445e58b4a3b7a2c5c49f1e1e38721bcc3792211019e26f837700cd0de61bc80050b56137c0be8a43246227b225ac6b11d7d10863598eb51b724ae21bcc17d06c614ec00285ab09be059c21091b11e1a27b451e815f05f60de44e182d50b1639e419f86830d1e1eac3d78a330ee61e643f88ecf090e138c6af8e3f1c2e387480b89d90d5e12d42588351008204b421e8449028a134c0b5839b14520e0c05b805f004646cc083437986c6224c4478a3d0e3a16ac26f85371c8228cc24282ab13b204f43598eb51f2a) (q (ReplayFast.packedGroup 6 0x2b7a116c9c7055a050419381710a2e294c4e489c3136a148415b89811eca27143a287ed045a3c444cd4f6589ba3b0441687fb0a7e1194226892d01a626fa6f8c4dd0b4a38ec6f886c29ec720ec3f88fc49ebb062494f81a09e4f00d4792c57703413c460d3830b191d3bd63d182c695c702540f4422d855a2b8c15b822c9dd7123424381389aa71c3c793422d80aa1c8c0a0853d037606d42c99023045a037c338866b02e20d1c288859b09ca11f42fd82f295c701541568723028214f477a9023045a037c0b88511056e06ec2c9859b09ca120454f8d531dd6271254fd21d153e16ac5714ef580aa0ab415b81b49dd733f43258cf495df138c0998aee9dbf19ec1254ebf8152043a75ec1411c0e05bc08681611cbd05ae0af813d061a05aa73fc6dd0e82379a142c2852459018e023802701d2018a6d4c5630b0e0e5432685ae8f0f159c0c283570f761e1a6d1cda91b4539de0f591f303dd39ae2718e7e9cc30c3c25a4e498bba07ba71bc23f2079370616d823f0326313a593c7cf1c022c9a6dcc27d240536a66d48bc903fe436a6d4c20104062efa6d1cc47174e081486d4d938b363e623b4c5dd03d5048e3b481228f97119c3e54d6f8a66147c7c04d67860e3f0a69dc33b00092dce35992b8965f1af439f4b27883e06542588f40964b133c0b74b1f8c521a32279c4f302d52c760a0817496370e4c1ab4b1981ce1b5c58c8463164d2c5e26e9012962b38a494d4a758a420e72537ca7514dd1b2626f86c88fdb0c943f64b0d89aa3fc21ebc4d507ad2bd626e8b2e95e7135c7f14acf81fa465a566c4e5230d2af632e8da2956b05848bb45df8bbe487a559c4df1e492ac62288652955f121c8544a9d8a563e820a5c1470295254e26c8b72929f14d47c945278a4e406247ecf630e7923961e485e0917719a4331840a90f717e433947dd8a4213543ee46ab8af21aaa43bc34f0696103a413c48d0916093240cc4c3086920461c0843489e30f1c8ff435f86be13c458d435f88be0d7a3f6c7451f95132626e84c88fbf11bc73047bd8a4239b23d4c3cb0139091612286970ac21a74122479d89123ec23c4c1f919490e6e312839a8daf1b5c4a7846516351dce36e87410e6e189430f853b090e138c77a84d3002a0e1a327c5a50c9d1b5e230845f12a51b562fd8473080d1b3631287528d1b03542bfc46b09f30f1c21b44e78d1e3b9a264c51d23ad124e3b787bc87af1474249439f878e4a6421d439d8da617ac90d439b878e3eca1c5c5391ced0da61b4849e86ff0f1c7da436380c20e721aac3c708ce3e2a09dc3c708d23eba066c4711f5d01362d883ba800b00144ff8355071604ec03e837f019a0e241b1804d000a0e6c500845f13721a344c3439b80ea14b423b85fb082e102c28983710afe0bac38c438b827601f41bf82b9027605541b18005009a033409d807d09c6121c02f84df0a5a387c24f868306960d441eb8355082e3e5c362839b10560dd43e3839f087a117c278840d11ce14e42fa838a882f14b47244355827601f41bf80cd07120134002810306aa17147cb84c887af0d441eb8b0d0737137c3628a5b07350f5e1e483c70a0e0d2c243837506ee23941c54355827601f41aa413b800a27fc09d84f9082e0dfc06680051402117c4fe89cf137214743479224827713e41eb841706fe03341b1804d0a5a001429b84e31e0604ec09986d710fa21e4273846b078e410401180a70da9139e26f8537139e28044fd813d0d6616941bb86cd1f2a1fdc2738e3a8daf117c50046d58192041a09dcf0309c614b474e8d5d1c3e127c09d868306961b5443c86d7254a1e2236bc4df139e28044fd86b30b4a0ddc7f084e71f291b56271849f069610f422f84f111ce452c3c444f9855e0f5e1bf83d7057113c622f87a887af0134278846b087a105c1bf80cd06c614b400284f907ae26e4346c9fd0c2f1a3c8a48df124f50f5e55a8ab107ae2a7227ccf9709c628044fd901706ee1f443fb92ab1c762684274916b0c1618340728a0689e30014066841706fe01347cb84f087af1a3c1eb914889e30e242e2810f099302a44c38a011372066c22f819318c5105e1aa8005009a11dc08680b706fe0abc4e789b92066278a1c5c14509c60d9c26986b91add0d561b1804d06fe033426f800509f2261c1aa8a0686ff033426f804d000a0d8c29b8e4105560e2c03e837f15ea2c94559813d0d6612142d58eb51f2a208c1ba83770f322c7c95c846b078e3f64567438b85560d8c720800506fe2bd4592848507162c9c75f80cd0b4a1acc09e84df009a001429b8ec11f2a208c1bb8799163e4ae42358ff7159d0e2e002836306fe3904592848505562bd46e080cc86ff0dfc15583631c82033400289fd1402147471d87f70fe20ad43ce437f800a0d8c0268617140e033426f82b5130e0d562d5923113c50c5e2d29170859b0b3442240e58dba4972066c0cd06aa013455e847500fe03940028316819b00144ff8abd00fe13940a2815b023e0abc1aa80cd01ca00144dc8a0113fa0e2c4c34355957a01fc27282ab06c6013423a80cd01ca001429b8db91402273c4ff851d027a0d5408f82b50d6613642428a01130e47a47608f95104a0dd43ed8f6886ab136443c89ff00fe139415589cf1d4a11d48a782b5230e3a744c383b91d820d8441680230ff60d548a4844d13f5) (ReplayFast.packedGroup 6 0x12de25b8323133d12de19189ab191e0c7c191832705661f0c3a384b713651f0e17a82b713661b6425b89af125625fc26e8f37096a212c2d085ab0ff6268c84091d9134912de4ce8ebb108a37e44d789b10f7a266a1ccc533087e0ddc242852306a61f8c3f084b70f9a1f0c3e98398a04f15f4303500f936626b44bf86d91fe9323e1598323133e0c7c191899d191e393619189ae991f323c191899a991f0c8c19389b3191e136475d8e4d09cd323e19188670646267c29e8141064e0c7c17a8323191e0acc4d484e323720adc4d989af133625fc36c84dd1df612d44d885a70b5626b44d1900f1d95323e19189aa981b14f406890272046323c288816309821344606854d0b3207bc11c4c8f81a2409c119823b02c638ca641c5a7246131ce0d3830b190631cc64782bd0682322a918c44d1ed148b6296838a9f8f43ac1bb8fc6964f11343068b26a01f17ec296874706821c5c23b85fb0a5a144c36f84070ce619bc2ba900ea44b05bc28a8e22a43f21243e98f78a43b169425a437f81be0dfa90dc515080d483e00481a29ce30cb40a681710a2e39c2906cf7103bd480e09a84a292a71a3c3598952a3ff0cbc8fac0d1163947ce3418e6a96e305040b8816f01a20cca1ccc39900be2dc28f6d0891ff947a635487109b2736c46c9502d891a40b26b9c52d1ae5476e0f091ec85070a0c56d4b1b80562c6a43dc5b710f5475e63a8bf5041632528eac51702e132060d38c809eab0fd47cf4e13864e1fb470985171ea91aee0db91170d76360a810c17502e6134428b9020a39f138c29e8141203e2bbc8dc8f7499030c2c64050f3803a00840b2879ca0bb11b47c54e0d95b642340cd4dd385ee38326c3c52b0dba41723aac5710cae18022b4c4350c85079601e8dd2817f02241098415017e07921adc5870b5e1fbc6c34187830e02240238754824b12442b4811306b617bc092480789c6385a3b0c587072600ac2b48787030a17b48794065900e1d8403245ad8b0e16b28e1c92d0d12250a33ac5550c0d049e248802f022619d412f8126a37b0b5c8e7508d808642328cccf610a2e3d428cbc0d12301464e78c84d296e30ddc1e28b7107c1463e36c871e964f2c9c8a4518d8db23fa276ecedd0ffd462e26e8447205224043e787d30fe6212429f84eb1e6d40a626e86b109ea13a442047218d0e1ac43904f41a1d6184c3f987cf1c023d048b548fda05223f28c4c52b0a310e7e296839ea03f050480f4fc98282381c7e48e5e95c30c1c57047d18a3e11043e851878a2a141423a836101521022142c58105092c6e2b38b1a8b5b06ac3f785aca2ff1ac4392517b8b561ac47b451778a520d74203516f9a6a32c41068c8aa2530cbc06f873f0a26145c21d84cf02ed396e3588e5a9bdb14943438dec9e971ba40d24f219eea089c81c4f1b80aa088c0da4e5b8d1e48da535cd8d0baa29aa034c45100d12a3e04680ac9513122c6e14a5b94b63a42468c14102dd1e9605c8f1a895b1b4c34482e3047e1acc3d284ed238e39bc41a84ad1e411e9635982cb1cb63d2c3d248af924622bc0d28920919b23344684a8795122a3c3488a8695131a243478a8881d703bc0758b7491df14ec477511d83fa30c2584c5431611443e90c8f2e8adf15bc95348d1922a23443488924a213062c0c68236957f2de407a8b9e85170b0c104828b157d43d60a281410661019e09f8066a1b714ec39491daa1531ac48c7442582da1092802cc3d200a3252850c0d321c5427e0b1816ea13b01ac03f81531f31420e0e991209bab488c14e8dd49e7f184c05c8f3f084541463e78e01150a12c4211504d8d6237c2822c323068d1f5626d845323ce1f5484d503d8b56111c7b4503b8db20c3c11f918b1d751f9636982df239d1f5e1a0834519c91f4630983c521c243c23bdcde70a2e3d82279c5370fa21f5c3f2877b09e540d602d81b8a057069c3d5879905192c9e59387f2a0330bf480acdef1d75404e6998c5f03ee32c2805c2db21413fe63db8d829f573eac39f4f0f8bf215826d9c14d02e135be1898f0e9a2b110484d8d6f0fe5344659786bd051e0a922a0c3490a810bb636e82ec98bb483c2528e1d080613847ad4c518446164c6d6409d879e178428b809c989f15d41b84c2389820a746064c218aea36ca60fc593181b36f40dd805909a52eb61d88fd8974b2e94886912912652e9668a896a84c30044004808484ab2eb41308ba504c609546104c0b925a30264e1817b12c92eb65d68c0918ba097c6274c0984ae09946284bad9812302c12c8c0c974b098460f825d18450986133826104b6344256ccad9175a08140fd8ba49fe30a7c0ea478d853e0e8a05fc0bf0ece1e327f1c009033d3f860a68b2f1fbf145c0bb4fd98aea170a7e9c4e51b8e008c03883b89f9f0c9c5294ebd81a611c475e4fcb809e41427e4c1011f8b05840b74fc38286032c0b7449380fe1394294835d0f0a11d401983b9025a371c0538f3286b7044c2488675024d0496092849306b52076248867510393ed608981209f67070463e4fb197360e4c6934fa1802600640714acd800e004c09c8acc8233092470a811902b53e5e08a81649f2b147428f8a1a9f2711642268a189f07147c7b44b178d662c5a7c0c5c112313db643a8871061a21827b4c4dd1fbd3d9634492868ec7159c1c980010ec60d5a788c6b10d66))))) (q (q (q (ReplayFast.packedGroup 6 0x8bc1474af5849e35f2536c25b04be31aa1b4c52906d1247e60e8d06923b09d4480491b989a340c1018bce922731dc62181c319dd243e0688ae281b7063481c8905228207a400b80db20b1243629682f2921715542a282530d5124160c68009003a025482c4901833a066c2a2800903dd23fe35a90dc91fb131c28c48fba34a19aa478c8f1012a07bc2ea85550a8a0d0481c8ae301b6450472481411e0a14145778345056647a417948f589ca01ec0ad48f381ea2f12478c3410a7a05cc28285110a2e058c536823b03d1236e5f18d4d0406319a46cc5471df1235e31b9128919f0cbc31b80df11fa44a43938faa918f18dc0a0832f01be44a40bb88c5899a3c5242ac6dd0e821cea0d2c005034a2152460c6830d0e3c9c49d48bf86961a0c344868710da3c9c44648bd800a2e92444c68720e506860d0887490cb184c18387248963381484c44ab8882147c25584b10a7e3dbc542442380be1684756431f8a3e0f14870905108461fcc255853e854f196c32c8cf484d705f443e41a1913a2254444826b0342226418f88a1089a1374290853f0fea37e43de886d0fee1fc40078021003a005c15381691d821e761588864854f2254444826b0342226418f88a1089a1374290853f0fea37e43de82a710d90c7e22684dd0f3a1fcc29f91490a3613ac2748c61111a14cc43088a50a7a18347a4918510920ddc3e98881032a138405b814102ea0c7c8dc479d9c021e74452885b9f9e318443045338a7614ca3cec6d91e9114ce7e7924a89e7454463c44ef8d621e720d0c26b111206848ab889509ba22041bb844709de229435884f310d214cc8e488610eef050481145338a3e148494544f38d621b643ce861309d23d62277d157110213740078021003a005c15681690d6613bc0a08fcf064e22840ba8521056639bc11644ef801e008400e801702d215444308f6d09de02dc05e88690c4e0c9411d82b7037513be09e83770a6605ac279877709de24023cec4dd0db247aa0d0c1a115b11e563589284834309ac3ca81410a7a003c2a88549002e0adc15982ad034246e40dd84e502b2170c3ce4795803a005c3a287948fd70c9c782479d923221923cac3271c26038c8104639834e31b21cecf63254509ae135887d073a455c85a439d913a09ac444800f0042007400b8379112a2264226839d02d20abc5dc439d8d660d2c1a684e500fe453c1de88850b423e0a1bcd0b510f90b160bf885a84d7227443e890b073a0b14295834b09c6390424f8e17023e1a0c13590d30d8909ae0078021003a005c41188251c021e548b988a510da49cc1358168858b242c162890d08f6227491f834b06f223d448d8913120a0d4c8f78d41119e16ac15a88c086f3242c162890d08f621f41ce889d15ea48fc44486390dba1e74305861111020d2c2d28d4106f222f484c83530fee231c3f8925d0fd6236a45ec00f0042007400b88ff118a452492e87f711b21fc43f5c6b31c791e763ce890d08f62bd491f88890696003c010801d002e1fac2d28d411a921cc469c82f706f222f447f88d922921fe440b82af1cce22fa45ed0991ede3de21bcc379121d1fae3ce890d08f623cc47891490ff2205c73388bd19e61cc466f82f7055e235a3cec90d08f633d231cc90d08f622241a585570aa218e43a88d4f1a86183447d42c5911a2204242887d12160e7444e8af5247e222444a851d088e14fc3f987f9102e23b448e88990a7a38048b988890a5a14cc1a5834f0aae156c010801d0b4a247c207840701fe22940f786dd24be1e747328c9d17f209440ae8419198a0b143f5491f8bc645c248ec52d0696003c1a7801d09024922476d1b110f90e7644e855b0a9221f44858753073a1a8c91f88ed217a247c6aa890e91db2284444887d12161d4c1ce88ed089a2bd40078021003a005c290853f0fea37e470788f78d0e3a6a476c8f51242246c4918913088e452434392030fe90e76444834b073a23d4490891b1246111c369852121ce1fd46fc8e0f238e1a0c79388ce873b2224476891d11ee249422690e70a421fd46fc839c91db48fc8ae8529112a434c476847b1a95459e0a091b89ccb11247324fe181a22342485c881112a242c444887d113a46c426d92070fe638048b988a50f9e3de43059167016e1fdc3f887f51bf2003c2ab8021003a154400b8fe102d23b9c94788a11d8e07b49318868a51f1a0c1a5800f0042007400b87bd0d0e21b47938e9a9217222443e8895121642d2429c17d02fe214a485c447110a242c23b82f111420b64669528b910a242c450527785f246f293ac52922b949ce244834d09c623ba931c1bd08394936271852b093d107621f83c506ee3de4926841c916305f4458525f8aae15448cb863d2331493610b821318d9492e36e90f29fc30cb47f04ee38dde37e4771524981561022558c5a5156148de196814d02e9454e1968de7029a3f7a6bdc4d51af5332666c82bd19912b668a988608323064456c5089a11230fa38fc2fd0e3d48c60bf893a8e3f1b64306871ea40737e494951d989c6127a793c4e32405076e0ed8f26a2ab143c28484d29dc3136c7705089978207d464b50818baa1f02807c50522a939368448f24991f14ac70b4281807e0a040cd47e383ae36e225bce4d096e0c8c19382f51356267c26e82b7201d1f867b186ec8f87268c4d283531351) (ReplayFast.packedGroup 6 0x166c8894a5189ba3b9a4a3ca51128d296652c8a9115260c3c54c4a5994b20c4c1858aa894b32a9c18c8aac928f251c5c98a5894a324a40bd899085830b045288a90980726440be898697ff26044c28983162e265a5c9c17b12c12e462728efe806f145428280a908d6034c2048037020d2e061e38ed496e70c0c7f44b69896e3c1253acc47193e07d45e448358b4a118c32947e9938e0b544f847dfa3a607aa3d3cd6d15f51de66ad8de48e3714ac92846ed812a038a372c543225916760e2820d004e167227dc52d081110862be871a8833088c082432197262e041618b9085a31b8c3728e1120ad0b3e3d082ce82d705047e18efc80b70b44367805b02d626dc4f68521064227bc4f8868909ba10844e686b31dce106494288250c9a458220cc9f109ba1a2429086b305ce3b8a190c9f106420ab44e6432189ba1a243a285210d9e1acc77392871052209421e82d31bf21bb42f183470e6619ba0b5c05b05a21b8c28b86cf0642108412587eb0fbe1fa40b5896713ba276c0af87bd106a1e8420c899d0622474220cc7450dba0c94179834682d7148429882dd0a261b3c11f8b1712f229140af830d059605ec3d389410ef205ac05b9201145a02f44d783250c4e345c5b4841909f51f7e28b805b0fd6108419082d10d9e0b743f487df047e2c5c4bc815f061a0b2c3d0883514e91f7e3f482b70fbd1fa651f927f12e91f7e4ee89830f3f1a2493287bc88430ab402d432180b61e6c02d89c705a210844e282b71302145c3f589650642266c5b98e570f3d0c8602d886b10da270c16886b30e8a1b943678503064a189c7e69057068e12fc19082d313821a1c414479f92ca0c340af87e48843016c15b89c305a2271c26e852100b62604210899b0f3e26ec71d87f70fe23b043cd479f8b4e270c16885210a2e016c3f582ad136a1acc7b48c0b089a1f7c4df4421938e26042d389c309ba145c02d87eb12ca0ab421089b48f370ab44da405b80b6145c16889e31372280c4ff8b17139e3d8429bc8bd12d50c8695a8c0285a31b744f9805b140a2ffc37185170d9e1fac4bd853705ea0c8439983250496277c4d88a4b047e057c8198d5f1cb21e6c16987a305a2084c664453780b61b7450285370a2e1fac4bd8bff0d9e0ab452589f313be396416983468a6f1b7428b805b140a1fac4bd8bff0dc6143c281853b0e4e292c52084dd055a292c29b89f30496277c09e830d047e393c3598d5f16d228e43cf84e31bae054471087e8980719ac2bac5750ae6385a5ffc6dd1391016e36e805b17fe2722543ca8713852ffe36e833b05de016c7b18bff0e5633725ffc05b13863eb4543c17d12c901662cd80588603081c5ff405b98060b8c36e833b05de0c0402d86890a2e1b8c37286dd0a063c140a0872b065e05bc69b8fa90d4e1a948f08cb109c64ad462f81f71a65016e36e833b05de300c02d83010dc6145c7b0824b05c642c47c1430198062a1c1808968950f016c6018a87147e32267a58974950f0b8c0be897924fa1ef23cbc96902fa27b2134ce5f02b5016e601805b04d20c067a589f084d30c0402d85171ec225a202dc51706023d8460182e30dba0cec17786e30a060bec02d823d1b8a375c3538a87055e0a5c644897312f22584662883b0f2e1fc413481c30d89375e2718dd680b70bec28b83011ec2300c171833b00b61a244bc405b8dba0bbc66d82f5028a1af415282910dba0bbc371850f0a061a9c92186a523c215e42718dd715de04b4477805b004633041618c95011e368a180c2f518060b8c36e833b05de1b8c28b824b060240846e98f0512cd4086810830112d1408617a8fad8a2e3c12180c30105f627327d5cc75042e33626eac2af1ba92ffe10b820d17fe3ea46534c038dba3db419d82ef0dc627cc601824b13be0bdc11f8f839a121cac6894d358f421eaa601c6dd1f063db436e89f313620be419d82ef18061cac4d882f9199d300e3728d2105321ccc6458d3522de085c0f6809518053e0e19586dd0a2e3e0c4a181791b6625ea7cfc1c519a93e0e4f98f6d06760bbc7c1897b05f6333a7c1c14d01a205da7b6c2d513e53d8e16c89b6951312345444f59844e2b8a7a4c22315c5294654c831b14a13cf60cf800907cd12260c6848b091217542be85609e4b00443204f15839e444a77cc1d91c5d39be0ec8f249ccb00d40eb819a9c273c3443c478787261e1a702c5cf0c7936c601c8eea957700c4244848d01162aea6d6c4b9242d2cb65968dad176607ec5df4dad840a07f464a4b2d9792327c0fc8cd6965711842328b2c88bb2cac22e845912ad2cae4aa8465165535f629c84c3085a1462198c33124b60cda6bdc5730d5135c66b883309a8346a45e143b38a4213741d98f3c86b30e4c1ac4c2389a2308a3c3c02b0f0d1d8e0158762903b097c40e4ba989e62ea2479c5251a8115b607d88f2824f15b40934d558a3e35ea3aac5cf0ea918ee31d81a08fc700d43f14d4d813649825becb7d03411f061118dad0a9a1f02122c52d0489352e29591cc9a93110c8e24d4383ba46ba6a0c4d922d92a762718a9c89cf136427346d58a5a1b52662c5251f5931e604090788c330c2430c41bd8ca643448a440599fca06f402c8db098d7050486f905a98cf0d040ba4c1d80623e325fcc031011e450a5dcc03f04f6066a147c03d06e6100c8328f9e845f)) (q (ReplayFast.packedGroup 6 0x170c30e8417020a08c47d48b2c8c3b1cd4304c6770d81170e3a382810e260acc2c8852b207e0adc9228da1200916463a382b305020d1c156828b0ce611c40d083390cd61c4c15b871723fa143c28486df0dc2190c3608231082e04149228747051619ac14083470ce611c438b86e105660ab40d0833923fa190c1149004882f056484e43398e8e19ac38985430a9e154c311861f0d5214ac271871706720504838428b8e8e0a0438982c1056e0d1c20b82b31f7e3bc42e190030b2214ac2718e4d0e2e45540a881530b16127c01e828a85830adc20b874708ee3df42fd909110f50a0620b8747050211dc7be85fb212217ec3a382b710f50a2e0828f5914e90a063a382b305160ab470a82b705020d04529815502ae0544160879b0c1240cc8a180391bca36c48518f2b011e14ac8578c3f21e618748908575168e37c230ec66b2246197a304c1051dc629d2160c28b082e1d1c15985f11bb61bec9138a9d1a6e07bc6f282ad1c2a393c3cd428b855a0a2c2fd85f11bb61d1c15982c1169a0adc15990a50f36182487982b70c3a30541338cca8c3b429430e4609832630ec63d8c4a85830a2c2f885fb1bb61d1c15b82b3214a1e6c160834114a61824386c1930c3b303c5368c528c130adc304877721e6330c4c290f7133118260f58a5921110b0614586fb056e1d1c15990a50e1e17c42fd8ddb0f362ab412480130496153c0dd83410cfa406c5e8818f082e17dc2e1908917620564005905b023604fc00c882716ce3134269909d1aa6064c6be861d05810a2e15b874705660a2c33582ad0c12176c56e8901155a1e6c391819314aa30ec8068c4b0df21c345a187a68e4743cc6664609855a1d1c145866b1fb211dc15b82b30682294c3048daf01fe040c8a19123187e197e1198c8c8c131d1c159828b0cd60ab41a08a53056e1ba432f81050e461e6c53a8db715b6066c3049011004a081c3b08bb31946469c6498c9f18220f7440e465f80ea066c53a428b855a1d1c15b8fd90cbe105c1458a61068246947718e7703aa0412530c2b7234a3682145c74705660adc717841720861e6c7ec865f08e2068423b8a75215e414481980ff02063a748d68341187e08e453091350516467c603825f23561be438685731ab6170c011900309c6417a821caad1dbe2d3453a4fd9856e105c3a382b30ce6424485a8e2f0b86151c2b982ad0496429a43dc52d0b863f642b99042882f1d1c15982ad09ca11e403f90371d963df42fd887b023216f420b8fa7216e3b2c2fd84790e8e0acc6ff90570a2645da85bc79b215e42dc879c985047e260a853c79b215e40348d54e4f9c9e429c87981f5189943ce626825d1799429e626825d1945393e8538c9298f7097c603428b84b630441458c7a991b246452c4be7a1f22dbc0824b4d969a092a5e8c1a120f214e406990f29763043c48c865b046a29625a6c2490dbe00640058c8d01651d86727916d17a22dd45d88bc3178e2d343b04bd197ce097c5e8516d83fa331c12f8d00a2c30ac40cf515d9fce3ff43895151a27a0ac48295143800e004405950318092161c818513f970a07cc5bf50718dee41c433585970b2a4552896c4bd097e167a83cc34f20f144a664e8bc703f2335288eccd1178607e464c511396aa08d27f5ccdd1fd63132870c34d069e10cc0d05005a00a438462381fb186143868028201237d40860ec913695db0d341a781a108e24322545c08f1bba29e6724871694e72bb45398a79061e2a2a546c08f2041105e3a384770bf636343378a8d082d43262198e030c52177c21a50bd812a042a85ac66f1c062a3408550ada4121da438b50918cde16343394c6d8a561b7c34a87148b9b31d40f98c6c817f012c2e680bea0f30d347c181a0a0cb432466e50578e8e37fc7be85fb0dbe3efc354871296ab18a40d08b54a0a3006c89f4b4d96ea2ec40e28bc68c43144c3108ed6967b2d4c59e81f9169940ce00c800b0165408601880b29be3043448c84791be140468528e2f033a19ac84885430a8a190a35cc4872311091e2ae86b9048e008a806c25d04be303a123c2470d013fa66d7819b1f9b00d40824ee3812a380c1f38ee303dd3e0e23884349dab003400f81388f373e0c76a879b05d2259418a87d69f0732cc7c14fbb8026001c09c4fad8d7618e27c1c2e913953c1e7ba90589dff465c60680d120193bf62718e5887c711541a983e29dc719bc3358479234932ce1a08a528f370d043cd4adf83d22b8c56bc09902dd1e6e174886b0f350b3636c81e306260b347dd479b85d2270c56b814102ea3f3c76a82e913961e6c1448ebb10961fec56f899b2046037c496844f137d2b7e8a4899b028205c42829039239e27023cdc2e90f352b5e0a082e91daa3f3c6f5820703d2078c1a282ad1966404456b8ade9dab0ba44db4e598a5636dc8f68c8e9caf14ac2524e4f974207f460d4e2183d607a42a2920e9c2f47b470b4d5f989a32940fa8bce94eb29d45d3cba7040644725d3cba703ee2eca56bc31306322b5a61fcd5f187d3736005811b1b9937c67f985c29baf006400580aa9abf33840fb8c969a6f00248564d178a8a151c78381ee998b16047d340b5816a07a25c9c03503352ab612582490aaa00640f74aa989fa14243884aa783ee306a54cc6b31be117062bb85c09527466411781748dc71b8c33b873e9523) (ReplayFast.packedGroup 6 0x131c6114da9838a36a25b5c28116d52d561a68b54983b03f460e49fd84e648421b4c2c113f90696271836880cb1ba40d2402d805a0192033c4cb00cd109629c8424981b465c6064f21831a3c821cfc539073d12b617b84ac85a30cbc168412f865e189c837812f1ed915d62ba85be911f0514194888ea16b17ec239909122ed429e77282689b2b11dc6ca50a189c604d4735826904de3b9284ec5610d360d9c403509187961e141ae8473025a3f4a798c3c51e6109a60a08e0704d12d562a4855b16a94226197862701a23db26c3ce290e7d04de3a08d86825f04dc0978f74a0e30d341a78bb09bab3754152506982823572728c6dd0a561c6c6c28e1c85a30b447285055a0aa4602472c1a108e24382421c5e111ca14044218e1c9e6310fc798436982660da282bc611252d415609681331ee9410e2268cf4a06b452c3d3501b8c26487c8784ae18c2612ac5705011825a468a806c435034119462f48650a007062c0c682329ff336743004ff5834241521e0c07d18f240242de83c09fc73f143d34fbd8c1620225aacb55069e3ef40d04e198a5a38622cdc4d30b3640d27efc0df09f136ce1948db29d0718947414fd98a5a1b745dd87170e2a17d49298ff89f571e841634fa99fc607b27ccc32f118e40e40d08f069f071c143a94b478d7a0cb439ec73d168e1cfa712cbf51c4a32527becfab17e93db639e873b09a23f7a7b1c32f04713d862638d5a9ebb00c413080ac95af19047018ad69e1f004c09f8f9887830f049064ef18a9e3bc2708c63703423842563c2f7158d2c3e197888e958f0bfc5634b0b8a2205ba583c50502dd2c165828b0f160a2c1c582844916153bc62aa863c8aff034c2bf483381a620ca749c61122d5194622c865081bb3e7406e80229b6311c406990689ae3069c7498ec09acf1ac46b34c7b865a05d202ec0cb00b92d1e36e875284eb077c13a912a8f4b0ddc3d242c1968e25cc4f582c1143628dc63d8d7114723f3c1568281146628ec89290251276147c26e86d923c935c651b89eb055a275c6d88a32968f35c45198c7b05022d1a63dca3514660b0450d84590a3e28dc26e853f0fee1fc41568c7b13ad35c66b88ef1127535c67878a3314720b0450d8a371d96283422990e70fee1fc41568d709e1f28e41608a1b146a28dc15682b313ae27043598689218a28ca778c17b14653a562d38e949dc74a340864ebf88e247ea758c2b300b5398626f84b49c9f169c1454e4d80fe48aa6b8c9d7056e35c269ad1df08fd18862348d7321961882633c6d109692d363258cd48fcb169473042c187a628cc50d89eb058228d43f28e4d13ae319c4fe82f7146e13740bf893b02fa25cc8ff89a91c9e2d3427684eb22fa34d48de4d5385ee0b5411f8d53067d2d3671d8b4d0a7d393e17b8df18ffe376e3da917c8d97137429086d305b20cfc3d687af0f6637e43f887fb0de21b2c326853e98cf39344eb87e51bb625cc51b8df11472474c4d481e32016319a6f8ce4d1be1376e7e78ddb1471393615689fd18e639340a282ad13fa1f9419691f513522b7c17c81e3192d393649d82ad02fe27f25a6c44d169a28323f2ca3b0fca275c8928ebb109a1ed4726917d13f939361608a3514761f944eb8ebb108e1fc451b84dd18f51f9651d86d9058228d415689fd05fa28dc26e82af1fea263a160c88b058227f43f28e4f1c9a0cb45d492309c9f28ec16089fd1c1728dc446d173109a1ed417e917c8fcb0b044fe8e0b1c9a28dc26e923113ae27f451b814105ee222c4468c5313522b7c16b81e3067e1eac3d787a10fe20b1c773823f0d06270445a8a3905e21f940ae82b502de263c87c81a718dd39361608c7313f9382e4eb82c113fa28ec36c8dfd108a1e8c0be89732462050451d86d913fa275c17b888b111a314c4d4833302e205748de42c1855a0b0451c8df193ae376e51b8db1962e319a6b8cf73131d0b063a382c11f9e0ab40a091251ae20c8c6724d7193522b7c8f842c1858224ec0bd89729aa734d41654ccb9ec2145c60ac7531bcd2ea65be8c14911f40e47ba81748d3b22d434b869d0dba14ec27985fb0a5a2ea44478e0b098a1edc6b883c911ca14640b181e88737034c1cd4c7b9d820adc4c74c7382fa25ca633c2b31381314e23b8eb8982b11dc82d80751d7d303e2f98f0e97a341943fe8fea976310ec0d04b9188e649625b3c0a71d612d3671c8a26968f05ec49d4b258c4e0cbc39d4add80fe2e42536c873113e0b6443c4a61903a26e2465c24d04a923260c7818904a922e61718f6c903b3d8c4e447a78f4e034c83c8471028220240b781750c5214543208f8314c22074536828121420adc0868155096e06240c5855d0a96063c1a186a504aa23244658c73117129b623885151f06298482086290c82189419982af1eba3fac32c900494c301d486f810721463a7252cc10d0062042a52ad07900da043243dd041078e450a413c62510111e9e3d382ea9013034c238843710121454592481d81a6008c0a5917920811e9e069814118cd197e81990a285171acc7b442818cbe0a2c14082b70e8e0acc85290648ec3431c66d465f85160a0415b87470566429430ecddd1fd5170e603826518951646271848720be2c8219ccc9b188607cc669428b85020ab43a3834705661c4c14586730cd611c40d083390b2213f427f852b207e))) (q (q (ReplayFast.packedGroup 6 0x1df43b68ab716d61d0434e89fb13f23c74051851d21d63c7c3f98fb51f552ade92c82e913c60b4c1998ab71e0a05741664ab7a4b20ba40f1814115be0ccc0a0817515f20ad41858ab721f231c2960d25905d2280a578c277055649641748e41257e0da45008a0313ee14742d28317037a17b44fd89f901a60f1c2d28e3b062e1fdc3fc85ed102e1794305843708d62bc43598ab2a57f496417489a0a53b1acc9304791940e26844f191bd06d246144998a030a3a3ce4277884901e6113c22d84610f22087c4fd89f913ee182c1e3905c9f371b6417c860f1e9a211442487a30f2249dc10f815d1f3523f61e3846b253a41045b347078dba14f46c68c5715be07a404c870711f931c60d38c70a57b14742238b72a5770ad44c8519da33a3afc1ea80d50c5201f46c68dbd046d4ae60be8968a55f05fc498503d949a285c518902520794aae4be817b12894a9e75d8f3913b908c6118866c94cb0bf45324e758a0a39d2952c43d10814a8e70386151cbd4a7e49580df12714a6e0bf893ea533284c13b8940a52f05f44be45378a6e280a949c60b0afd4a3e27684eb24ed4a3676e90eaa51705fc4a0527fa3fe497a93ec97b02f6250a932cc1b19d61244680511189aa4442931c73102e506f622686110379072e7b985ab00c220ac3c581caa4c3117c2d28f6884ef09dc76446cb8d660be4365525f82fa25e292dc2f9067d322664489fe98af42fc56f84d118ad496615982f0a4ab45242268a2ca4a3034c41984cf02e9402e0f1900a8a471a3c1b443df86a6148c1ef524d8e16340a925c6d10db227ca1efc37707bd29be0af89e28c3329bc30c50779be6280231ac63520ed441e77382ab13b5440e2d289d084c3075c130506396ce102a55fca4d13e20c544bc40eb81d62afa532c31506262992538c54520c5186630c910315f1186630c8a709e0f40e47834a71a20e29c2924c00512ed491618d8efaa4871964870522b8ada2e2407c8b74906f1b4435888371c852e7e07b8b9e9957149492a4b97935e29343098a2c8423347469682111955232e005803911952e565ca8b9692bb150c915429d853a257291fc175174948ae2a6860686b300ac1ac521f88ea043a7e5c0fd1f95486e01a810e9a47375c0b24b979a522e5c1c98d22a42f075c0875203a4062efa908c281016148360508bbea01b0d341a7900c8e6f15c439b520397ea03b46695201811e394a8fecb85177e03dc66947378f6e1cda5eeca9b1ac602c25e9cef31b0507d662a8ca903ea2f4a0e0c1c118e9080e1018bdca3c301440a982ad02b2490288bd0f9222e3892192c3250e75451661e8b85038e33522e5d1e117090a166dc80430509085e00391448357085c2e581aaa3f7023c6c74737a3821cda8f6c519013219028f5d1eb170947868f08cd2a3d703bc5fa51e5927e05fc5004f7b8dba3a1a7a9c15902a63fca792d1a31cbd3496282921a8383070461e4c87833a066c2a28fda98df140c7a94c018a0a3dea5f9c32f174913c624084f1090506e62cc8f2503712ec62ad834f1c222ec2106cc8719560834696445d88c611725f7c0550dd92e565f78d25072a2e52104c20918012fbe1c78391173108266378bef04122fca637c215041e31ba600cc01190a082c6544d2ba3ca34aa8f4c1b7036a150c003819e98af1da439b4bd79a56315c1018bd6a3cb32ac0fb8c56838307045c251e181e22fd28e8c26d0d0145e68bc8a04a32714f48c951cf9e3205da2b4ce030bb6177c2b441ab8b1206aa8e6c03b0086103a142c285249a3eda515ca2b088e28f25d8c34d17610dbe1c4836e9b53075c89e461d8c3a41923b2c57d014b00d48e6408783ae3642031c027010e018c3b280a48fdf07642e24185830a1fbc6d451cd83ae067a8e4c09507cd471e0be8976a38b05fc49451bfa1a24262595c65b1ecd257614f84d292ab25544acc45b16551616323858492ab255422c895892ab257422f89549eb715ec7ad4837906e471a23ec38908f9413e04090090b7a413a1ccc4d7073146f64d081e313c537ce6f98a06a30746f48c189f5060627328dec9e3140e0c3c4e740b9817227ea8d6d1bd235a267c17b899ca37b278c4d0830b139d46168c291b9a3720be418389f4a373267c17e89b29f633ec469851ad85f20bfc4e6512fa35a183430789a68adf00a4897856e92b711544ad51af92ee25e42d2896ca35b29244d98611146146a65518a12a313093c28c51859342278c1898a06a2fb22f451f517994061a1c1b451778e42250240fc5df103d45c62a385550c0145b62ee86e6a2ab24141f34aa7980e2a9c608514b8e3239248025123a246043a895c79b05e519d62a38674a24b138c70bcdb71c2d448e3338da2a227050c5b350f7a24608ca865cc750412325245ec1671179431e636824b1a25392e30984450172392a704c32902823824577888e9b0b1a6c6c2463b80b64a0a30ac1a101a641e431d42438256090c77245e7816e202a0d5c1ab0bce1852092c02f024943161998c968933437c24c4a9b80362a6a557c0b10a522aba85bcec9025a371a837c5ab00c2072a146c1a7051941ae70f8d969d7306cc8894a5794ae3b9a3d2c4510b4a1e9218fc441063d0e76292839c9b2b438483548b996aa3ae240ec0a71b29159e45c881c86b3159c1ac4c0d864630327b6c52525451c8626c87209847) (ReplayFast.packedGroup 6 0x91a174c5cd185909065aa8c52843f0b546e9418181be06847ba40bda00e0f9c6d140a3a4b20ba4051869d143a21047208a3304821aec4ba80bd0dba4a0c4ec813d232a1abc26889ff221a1db45b58a0f073228a205ec9ed13fe25d417d87410dba26ac198818103c6182c3128a29017a087c88687930eda1d6c7bc8a0e8d770ad405192590482210476389ab1cfe27644c887410d7627b40f187070c7122360a68a928d3b496405182e91122090442086dd0e821a745928eef1749210692c80a313da0ba44ff82d314860bf447e8a3e848349640518e41146628fc26c82e9147a27b44ff82d30556276417b8241257509de2968d8d241209da3bec3c708d641041c5816302c200dc011427783d607a489c8099081e151400486b906e1060626890f50e71039617a8e8f2359028e3be817d030249641748ba523623c3407280a304ee25b413c89711c8225cc28e896921d61fcc3fb8e0112f245cc4be8741232a1abc7798ab30b424072072d25905d20604720877d02fa25cc28e84d512d22e940518977108225b471d87f30fee1fe470087f1102e25e48d785e522e63ad4305897d01ca259a420d25912ee25a417482d30eda05144b382f715e225e23bed25905d2060429b42798a722c7c1ea84711d7e035426185010a26042c52c8b2084ef496417484e50eda3b2c81b807f1d4a444a0c0c0a324b20b4c0c0817f0efa3b1c13b8931128a0aac17e8279125d09de92c8e4101461df4763818102fe465c13b8791108223a447387f30fee38043f88949111a40f415a8998929327344f882b51ee62612446c6d922e62232474c0d120f214747ca888b18a5239e26d90eb0a7e221c21e88b8911b136c51b89dd257a28b2420cfe102ba034483c827724b239047639299142e279443f8a0d1416137436c8c53090a345450447918c5220223bec18102fe028c0a0877d118e47fc0d08939109e24fc4a08b0f089a04c415a88f50b8a25242408cee8efb06040bf877d2532210413b8931111a25123bed2591c8206040bf877d126224ec49f89451282147417e8ab68efb496472081810146465c473877d13c2292451d87911499239e4f789eb139a1e444f8477da4b2390436c877d0a3a382a3bed25905d2460c16988e70efa276a473c4db08be43745b986b113b9210650989e5111a285a3bec33f0f561ecc70087fb1c7627bc75d8a488303028c92c82e913c606044998e4106d2135428e877d1d8e0aac503918314061b643588841089e116c4fd837f13f11df692c82e9030239041b4851d09aa24cc0518a0108ca280c29f87f30fee1fe470087f1102e0ad44c38e671d82182c3be8b47139d1df64f18a071be63ce406f91812305060692c82e910f221f4051919703023b1c72082771172314c8ce89f7087a3e543be4181a4b20ba40519197139e03444f18e4123fe09dc7f08369140e460c4fb851502c2147435a81808efb47d417a925905d2390413b9111232e1df429f87f30fee38043f888e71e722bac15a8f731555239e8cb8af9056a4ac23becb2316022ca457b844723190d7e36c92a4830349641748e4104ee44440a08e070db2210486e843d06be23a447384351cbe3b0c74e40a3a4b20ba4051817d030225a44b181e30efa31c43a08331217e3292638d25912f225a44b182f91c8225cc26a82d312ee0aac4b38af184820ad44b0477d92d2258c17c82d312fa23f44bc42799db63aea0c0c0a302fe496472082e905a6060413c893113d609dc28e89e50efa39fc5b591ad251a27a23bed25910ea21cc4f8827713ca39044f5851d133e27d43588f411d7a27a213cc0a302fe060492c814115be1df43a0827923e224aa13cd25905d2028c0bf81810efa39fc8d687410dba390413b8b6b15e2137492c82d3067e1ecc13c87fb1f2a14fc8da8a0921d62862578d259014605fc3be818102821d0473f8adf135e27740f182b51f5a26523bec2d323721df44a2894111fb3b6c8b9477da4b246e40c0814115be390417482770efa078c15590c48efb18544d489af1366219c4d184d50a3a1b64358884108a6111c4d289a70a5a17ec0698fc511f9060692c8e41030227bc4cf893113d609dc4f289f1055635c20c0d25902822b7c72082e90efa2bc4495893b127e25040f182f90a3a325c652832d1f061cc44978c9f19421acc0c04bb38a3a4982578d25905d2390413b82ab15e246b41698bb309ba31c451a89d7141a16949384c7189ba09dc1698c711ae2276c19f87af0fe23ad4762c2b5154535c628e84dd0b4a38ec18b81bd0fee1fe42f687f1102e3ad42f289d325262752638c4dd04ee0b4c50889d104820ad44c44bb3a4b239041698a45146e4a6428e8edd1c752bc64d689a9135e268c4ce87918a3a4a723bec1410f2224ac49f877d12891e4692c91b902822b7c72082e904ee1d443c891f1135a26a44d989a30a3a2ade36c86b121b91e465228a4d135e1df60f18f9a8147496417480a30a6d0cc63a086dd066221523b6c4e500fe3b12051d25905d239040a08adf014626844f181e30eda1e443a0887912661a7405889f901422eca3b6c0a324b20ba44d082ab1c820da45008933139e46b4501846522921fcc3fb87990fe235c46fa41818c8e19247b440a38556059c92c82e91c820b4c12980e704ee2bc495f92c110f2278c8de8369139e46b40c089f70d66)) (q (ReplayFast.packedGroup 6 0x1b7435f852b24e610c42168d7d21d2024c92e84a10e361a5437e856103d217820a7cb47065a367c41040578d7e121c27188ef028a0e1c02b8c7b029d0f466c584a0829f121c27188ef0d7e0e1c02b86bd0a76053c00886bb0e7249cc29586dd1cd20f446c2925d100e059435c90db07e20fa42c8c10717490f4624384e311de1afc1c380110a761af435d873924e622d436e852b02ca1ae42ef8eb70b220f4484e848709c623bc35f8387002214ec36e86bd0d76059493988b50a563adc39f86950d030a5434045918a761b7435c84e3090e14ac81a83c91b3a210438082af1b72164481e47398dba14ac35e8d8324e6138c35f8e6914d22c4c2e787110d0631b4169873905ea379c19885371d4625e473c82af12c13a8e0be917c9ce7014c7514c6d8a561c5c6368fa29627138c534856105d631b245ace6905d604da198c6dd1cd249cc78088b510f228045898e7f250639cc1984f018dba39a493986bd147a39fc3a0928306621ce44488e73852a3d0a45ac6bd028a22d4148832d1e1922d67349273116a0a54196832b238e3d0c19848b59626471c63591e48ee71b743b988b499ff05fc4274cfb82fa26e2545c2db05c2278a35fc6bf055a0baa37bc17d14051afe5598ffb15661bdc6d186f7206a121c27181451e021afc269838519f62acc2958cff0de62a2c8024cff8dee121c559854d0a56356c0f790048def40d424384e3028a3c0435f84d3070a33ec2a985510a561bdc67f88e91ab639cc24f4cffa06a121c27181451e021afc269838519f61bdc559852b090e29ac8034cfb9566150c29584a1100e04b441c8cff0806401c67d906499ff154c2a88da316ce361a5aac64d19de33dc3248cf88c9b2d54326864b19fd2d565aa8cf0a07b1bf46d150358a56051457747958a3e1e52818c1f91822124464c501d93de0b6c4e24cfb8a56121c37a8ddd19f53fd66c6808f1bba05947248b5f0d713fa6656913917b533ee8998a6a983333a460c849119f53f961028d029fc707e464b46918d0e1a444e34fd59b463f1689c900493fb27f42514fb383363eb685289011f5700ec5964f9b85ce0b7c4db481f812a207a6f1cdb708ee4a8433985b91f4d361e6d18de3200909ce1398d869dbf26ec4e285e5138d3a562f583169cab27cc4db89cd13ea49144b44e359caa0c644e64b339c7642645044957933e27944c2845f1d290c564a989571dd104f612989dd027a27c2186c31513c20c344be4a998a52201a4afc9ef08b2279a47fc9b511fe27124adc0d51fe9255e4ed845f13a1234e23788d292ab273454c89e488bb11744aa895712b6257a598cedf1c6a092a4acc99b1e9a26da22ec95908ba2cc422b8b329f070f648b1481f903e07b27bac64d19a901ce039920a9eb7199c9214f41a3ba1ef2787c93d125e24c4787892c9e7311848734f1da4fa290259bc6b10d0e2cdc78b45978a1e3b5c2cb9192857b333415e8ca49c8b069c0e542dd847e0b746894e2b93e227344f989f506323bea55fc9ed13e227344f289ef13e61acc2909260827b42c44bc8a4d157e04f435a8e2b254d2ba652590b115d22932640c23f19023912612cd131c2a3092787cb1712813bfe15689829de73f3c4cc4eef85660ab4761c2b7132a26144cb898113222c5c4c14ebfa17627b218ac315061e259a189c3190626267272ac319133a0c4c4f04e4593622c5c4d743199c8a0c2c18c89f49c8b267c18789b29c5b1484145422d845a26da705c6fd068d35ee46c8d7a9bd310d421b83811bd137ce03c8105021e11bc8a34dd382f628f2444c4d911112ba64bc8ae913b937365c78fb318991f8635886d10d0e1f82574c13d06363f5472a4ae5947e25040bd8978954b11342328938953f2a7c5528ae90b522b926c3c27120d6128a5d8c1a101aa2ec26c0c45f202d35d6063810a9ae3069c8374bb18a922ec245ac741116a2a726a7c7511a9d10fe954843e8c430aac5b8443f89ca10fc239852906ba386c310840925122aba63ccec9025a01fc23c91570282437c2718e0718d622e485b8c2d18f20a645854d2380fe3b2427281411c0e0ad4098812b05562c2c6164b25964a09a2638c2ef0ea63372629c77124a130b60118dc700b9308e069922497df43442f24bd386463c1a591c14116452d563238cf296532bbc1604b0b8a7a43e45859222964b050429e81611dca05bc12580d30a9e19f435d4b2382de467c6c04b1f8d7240fa587cfeb15164192580c4711602133c0a390349603034c7038fe295f314b441984c307152bde01d900495eb14147164af19006445a112c1b3044a361a3adc2b723c11d5e0468d228e0f1d045e9406381d2018a26bc4d70ead18861a7875a887f13cc383425f8c4237fa092c25f0249052e806814a87bf10fc1ef445d81ce1172575c0a3225516162b1858490f721ec10b488d865a22320dcc22503712ade1118bee9567390477e4aab814635d2486c0a312192a4e0518dc28997132c61142ed81460bb24a4c0a31c890a1e051828685e7028c17942eb81460baa177c0a305dd23a62018f5a91cf157c5aa484381464452375c0a30dd521062a2884287830abc1e0479386463bfa3b6c0191b9901667f28058848b028c122475b834a4242383c1a5216904be5aa812e8c4313cc31046bb891a3c3a34ec1c5206117360518fe887332a2457a42478ab6) (q (ReplayFast.packedGroup 6 0x227426e81a1075e10f4238853f10a21fd445f8f84815f00840d0834b069e155c2a480ae84d7008493a90c0815f14a41cc4021815e21f40108869063a22540d0834d07aa239c429402184d602bc44a835f058a0fa40108017802e41e21afc3e9058a0f3444a81a106be3d2c454817f10ae034c83c435f87d2225416281a1069e0d7c472905d071a1a1c918438d912a0e3426e90e1087a14fc3fa8df924da23746aa88e087670c1c78b435f87d2068431280af04d6047430582c5112a0e342ad85490d460d2c1af88a51a8e0ecc1838f8287d3225416284dd079a0fa4305840d110a22648df8650881b0fa43058895058a13741e6826b1246242484c84590ff2205c73386530bca230c2d0915b11f10fa644a82c504d602bc83883e9002e00860bf885c802f06840078021003a005c069800511650fa683890e1015e09ac3a98549079a155c2ff82c50ab61a8c0d0855107d2034c23785bf115e0014541868711550fa613580af112a0e3416287530a920f342ab85ff0ab61a8c91884dd21c210f429f87f51bf21a1c7b68d5711be17a40bf8858858b0f3444a826b122a249448384d5058a248484c87f51bf2149c47142c5912a0b140d0907901a622c21e6c89d03420c7423490e10c160d3409d826b001e008400e801711423a6c44488a4871b09ac28e8521122d0c7618e835f84d6003c010801d002e228447b889c863b02bc135875304d6156c2a486a31a0d02be44a8427063a02bc2f58898815f155c135831d0a9218042ad86a31a0202bc2ab801d0abe09ac18e85490c020d7c3a48bb103da003c46680a322c240121afc55b0a9209ac3518557003a355c46680a303de0cf2057c5570a9209ac18e8601084e003c00e80af015614840d0834b0816119c44e88991d2a2202057c31d003a003c05785570a9209ac30083cc863b109c2a4826b0342003c2ab8021069a007400b831d071a04ec1af438d8a9209ac0d0800f069e155c00e838d211607b420680af07d110360d0834f071a41743058f3508da0d2c00788a5113a3e3442883b3081603e432c8bce871b220415682c1114a21442178870863b109c0d0834d16fa23941ea860b10d2185420682ad0582229444e886110e2121426a83b3063a253c59b914f071a2202206caed04d61032213c26b11410ebe0d0834f069a43241d7435f815e181c218426b86be218444a8c6104d50d7e213835f0582229424f800f003a02ac44a82ad10e22144216834b069e10f422d84fb1109127e0d0800f0aae00841a6801d0a92005c41982812182180c218d141075d10be230842da2921fcc7008ebb10e90d7e44a84270342003c010801d002e229444e8e9b10fa1ac426e851d02fe21440698615232e40348c1835f10e9109e0078021003a005c42d8e9b112a21f428e84270857227426e81a1069e0d340bf88511066034c5be8e230876226459988810c162fba213c85b11d90e861d08cdc881b155c2a490c107d3181c1d743d189b6425a1e7c20118990f364288899244222121d7c00f0a922cb43498a7487431e245e7439990ee10242348600867b337465281fb1a050cc637e86a686130f246ce8406860b0c145318ac906122b0a182c331060a2c0a198ca7b060e29da195c2d50d1e295a188c95b02090bee26e915885231ac472e424785ea47d41568e3483eb1eac3d987a10ff614fc27684eb059507a6815833e829f14848f1411d8d9a1d32083d0291e7d02761d283af09a5025e52382e31389024e51e85ed1439015e809805718d207ec61c405783e6080465e40538d7a0514734805305220cb470940539cd21afc720852b090e138c47786bd028a015c8fb814f065a025c0298f97093e0abc7394053829e0cb47348ba5090e138c47780570a5649cc35f8739012e02640a78731012646cc04e880707421af40a291f700a6041a04bc739029e1cc419586bd00ae3a2427192730d7e1b7481a848711de14ec35c85df023a371c8d98097079e02743408560823b051409682950239053e36e8b2f0d7a14ec02b8ad5028a47dc74484e324e61afc45a8e69206a14ac24388ef029e39446c28e1120aa201c70d824700a60e848d981e9085e16420f4d0350d7a14ec02b8ad50dba49cc35f88b5028a47dc0a78d851d122cbc70882472366121c27188ef0a56201c1d080531ca2415473490e90b21053e36e8b2f0d7e3904295853b0c7a0e6417d40578e72138c93986bf066222d436e8e69206a3904295848711de14ec0a2857500ae0e0c0a781e90e6218dc213842b0a320bec0fa811b07a107d629d84870dba14ac28c8e41025a3e5c8d980991b163714403854703ea20e217dce691c821af429d814509c6121c6ea41f59c8214ac206870515660c4419e8bb5079a117c4f2896d05f607d21e6c975158a07d219ec7e91ac20e1c22f85a5067a34e21c3c9e505aa26ea188cbb5062207d454589b886230e1c22f8afd15960c4453e438795fe491c53f41e98e72015c939848709c623bc81a86bf070607a436e852b0a760e1c09680231b2a46cc1e68519013202744038f551cd240d424384e311de015c1c192730d7e1ce40f48387025a008c8d9853b0dba14ac1e68519013202741758718813b1a6c34a86fd013a15821c3c73900ae138c81a81e90a563904250849f055e162c3808e0d09f20fdc81e41e9a06a121c27188ef0706) (ReplayFast.packedGroup 6 0x33020d0ca991da9064600785cf0b2a3b5c2b086770e2905e62a190868273140c82440dd801e06347e0405d801e050c0098011000e01747e1905b185a12f426683851d3a14141998fbb0ee60ae42ba912503bd036e007801d10d6270c06d89b51336271c4dc817d09ba1acc4b281411c0e12644e0851d01ba0a2c29f85a10fe61ffc0ef87cf1c021ed409c8179138a2c0423c8477137e26ec20e89bc82f3003c4da89b9138e05f44b281410d660bfc4358d6724c20cfc4e589bb05a6139456e9191136e04644df803f057a184482d87311992328209cc00f0b42077c4dc886b021e0434842905301a6416c4df8865139604e44e2864d0ee233d209cc7410ce5037621e810d01a626fc2268447138a413c4dd40db803a0ae2057ccfb12c902b68528fab033501a60da8be723d201548a1900507fa0432032c07f00fa2e4c54f85c519590076032801d055a0a043cd89c5136a266c4db82b703c6260431c8af1138e44d48f485a718b5019600e82b7190e1e6c03291391b46297408240658f36007415b8c87050201fc2e28a9f1fd1007615b806500d217540c6879b23a60a044e1801d214a14ac27192b50c06124c2e28a9f1bba2f6a034c06523a60a044e1879b056e007485284870a56138c7f58b45200e1bd437e905f1642100c54c4065856e1e6c8e982811386007403284e31cb24012032d1d30eee270c15682810f3600742718e591b462d7c271852b031a023c82f914b0166124c032808f09c607bc7fa854d0c121aea032c68d0c5e07ba00ec9c1139627144c089c70a3a1ac46419261137e39344dd4017855a0acc00b89ef13b629144e28b17003a291c7e78a48802f0acc156806513e226dc4e684dd002e139415b89850b4e3b040c9882b0f1607240d3899f0eee01a4498406580ca0acc15682b7015a26544e390b105b600745268fcf064e0bcc52590390bd6092468690a51b8102b615b80650566050415684dd002e13940568ec9204638545dc8b0b015e091c06d86d9096a00742d3898081b7272c4cc87d71b8102be0a082ad1f9e0c9c7618175190208b2056c06505660ab4056892d1e1e00744a18fcf128902b600b84e500ca0acc0a080ad040e0c2c0f18adf194a0d0c64b40ad856e0ab45b4815d00d2169c4c08bff015e3bca034cb690a2e141425b84650d66137415b81410a7a0a2c755851d05822bbc7068aaf01b62e9a032c2b3055a27744da84dd056e3bfc2d3879f13be3f3c4f086d91ade12d44ce8247203e24bc06f806913a9007675d88450f460c3c16d823f015e0b1c0ae81e316d1005e00782ad00ca005c159801d112e27bc4ed89c5203a2f4c1878ebb047e04e44d6401d801e005c03286b1055a02b406e886f139a00745e982db09da0b344ce40dd801e1ac426e82ad01ba498443f89e517a60c3c75d82db047e268c09cc84503c63bd206ec00f0e3a13b427580af13ca21cc90e8bd31c6902be16d903a815b0acc03284dd055a26d406689b7137613ac3f2401780ca1c740a08167055a0acc05782c10a3a0334056868f13de276c00b8b17148d03364da89b713761b6418788fe815f138c0998aef034a437c0ad82b70a56181422e8f5d090600d43a488da815b137428e868f209a25547e889d080cb05041568065015a40945248a1724c2146c28e8b28815b0acc0a087eb0a0a2bbc160832702ea3f3c179800b055a092411686a7062a047c12a82b71f59019600782ad0566019481289e113ea29244518a1713960b6c11f8bd31c7e49844d9882309da13ac0f182ce80cb05047e783270fd60bcc0ba90390a0a08b41248065224a0adc7778abf154617140c982db18b1019609c86a704aa0adc0cd402193ba27c475d8a4c803b003c156871d10de27344ed89d117a61b6418990dc802f005c00e84dd1dce208c7008ebb105a1fec1609149004201944988465089e27bc4f48d7308b6279a032c1410e3a0a0412382b720463b244ab89ee802f137477388250fb60d441eb82c1003a128434a852b051200840a0824b15de3b9400b402189ba3b9c4118e011d7625a200ec01d09ba3b9c41287db023e2c34160401d89ba3b9c4118e011d7604b40998969002f003c26e8ee71046380475d871d0d660a240a0887317a6267c71a87251e6e182c30984eb13d24a1406e843d1b29003e0d085390042005c295800f0a660ab400e886109c6459a00ec00f18c2005a007c01d001e22740d0834d10fa218443a837910660d7c442889511020f4428f87f31c0245cc21588a4803b2274002885102f221f2007c017113a003c14088bd069a06841a7800f019a0f5430a8860801f005c279800f003a02b403280af002e028c0c88701001e15240d18d5e8323008400b852b0696201a032c065015f02bc4738ad8815f155c00e81ec80cb003c00e801709e602b40328f5b07410196007801d002e13cc05680211566064200bc2c500ca09ac057801711390196032826b069a06841a780cd07aa185444e8f4b10c10196135834d03420d3c06683d50c2a039c057889d11d60194453426b8a920b141af826b0aae17fc0578899114222142f4875306390d7e01088d303410c7644e85510a9216fc8698d50858b214444a817f015e21f2135d275004102be44a88a1055a227426e85570a9221c413580af0c0e2214162889921321fdc3f892b31d821e7443642c58a42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55e00982f3037e1044044c79b032607da032c015037e38bc2e2807f09262b348418dcc802702fc0df80650b8a01fc0098089243e3742009c013056606fc0328e2f1b46023c05f8dcf03dd019600982b3037e240405f815700ca06dc03f81230387070c66a41b782ae01948a281b7038731141008cf6836f055c0098919055a06fc3e0810d1b7a023c05f812309ca11d479483bc82af004c05f81bf17b6055c48c87c10209055e03f8123837e2a8c52285a9142501966ee8013855a0acc05f81bf015a2d148039005011201946de8123228a070c58886050dca007426581b70376064c8e9801316861b0412684d31876055c12b8c06838706fc15980ad017e401c8028089168a01940919145195a0ab420183fd00d23fdc19c83bb153e0b6c5824123801e0acc00a82ad017e06fc035875b223212345b386e480cb06fc15980ad017e401c8028065011336fc6e885c506fa100c1fe914c80cb06fc15980ad05d230ac8029007055a02fc65689190386430c03f815500ca2b3c61888e9180e0aec5f68c4104ae00bc2bc804b01120d2461d90ef0cf60444354848f02450c0667b8cd5040a2f1a177c00f20c50b0e0fd8c9880d32dbc03440bf855a0acc05f42038586080a15dc5c31879092e00781551e4902fe14082f3037e3ecc0df80bf068e3fac1258f591d4d092e7f59065011e44e46ee81ef045223ea05fc281037e1d141a180bf181a092c8558a73061a2ba426e8e548497199c1258ddd217a0f9a125c00f0cb2198c1a180bf0e8a005414081bf168a401c11a823901fa4adc02a91450a9a153c7c8895d04961b9c5b3840507e6123428c811504aa3e6c4e440bf837e039c177830100fe3f543318667241219644898fe9200e0ba45678c290386430c6188bed18920aec05f4301a246246489c866320090bbe87c8b6f10060434333900485bb0b9c1708a0485a725ec2f7896e859f29945688a80859b1b5c58c8950858f300c4b042c596ae2d8c5a042c383c2357c62e891f058109ae5f58bdf09222e8a101ccbf1826124465a41fd8a5241f425241a1951246220afc15f18be2ebc1028c6882bf057c1018d3282bf08040ff8be882a331940ff8be080670adc0a880a30822125c0d0815f1b6e00cc0fe82c1123a05a20fec4e3094505a60fe8ca302d2124460841fd83fa35020d0c151056e0a0a0a8c15101461e6c4e28ae702bf00cc1a28d0282a307dc0af81a102a200cc05182f320660d146e18d8b0cfe1c44295865f154e099c8d541f7868a31320afc1a102a236842aa9033152505460a88033068a42bc6268193055a0adc879415182a2057c0d08da1011e028c0fb84bb09fa02cc82f903e83ef0bcc0478da122723634058903303ee1ddc0b241f781462c7a0d0c3450066246a0afc1510df20bca0a8c03305e60d1455481f70342121c29587111c92138c008815102aa0ab415b92411b9a057a0d0c1f700660bcc1a28aa9014634dc0f78e490a8a153438884ff1f7606840ab815102aa0adc15692411f0107de1a2870d068a068615b815f855a1c8a019c00f0146005430286e5068a1bec387870b0f3600cc0af85d521b2493c6c6920907ce180c3ef8dad002200242b88d1714d22f4c69b8341056e0ab40dd8a73185e330c6138c2921e5057e156834501460adc8528d5f0dca0adc6df80a3214a0d043028cb300660d1400a80b12066450c0dd8ce514e6050460692a3191904f615b90a4806718141a08a5300660b040af851f055a1e6c1a28017027a33943479025061a257c94240338c0a1c2c38786fb068a1b9424381a109422a74019849d0baa173c0fb80b10ef23cac03f82b7068236fc59f8239167225fa0fbc6050e1e1c2c37d8345153a12742ea81a103eb0d146af41a18842224a0afc6050f360d1458880a305a6279c156824b13a608fc0d0820723a62894187903b1a32057c25b896e8343279c90481f7134905a68d38bb6802b068400a8878803f148426e8836802b005444f886b112221cc0be885f05860b14116886f095a226a00ac26b10d607d444881a1003e006c44d885f02fe213c3d38873002a228c44384dd031a06248b9884b0ff6481c44185fb05d6401200ac01f001a006c0c780150e8239fc4398169047e33320fac87303ea227c78681f50342156400f800d0036062c0c7801505b221ac163822d05de05a416e821f047e1cc41978d0f18fe0c0443342c79e1a224443582c3058b228c7a0889a85870bdc17e88a3045a21ba135c17d112107d6439886b113607d445182fd039107d644b887304d614ac44d889110d63c3416a84dd045a21bc17b823f02fe213c0a084e3067e1ebc0fa8d81089a21fc611888684d721cc448889b09ba09ac4e2891102fa22b411689db05ee0caa135c86b05aa3c3411682c304d6222a161c01f001a006c00a82f702d109ae347822d112213740d0833f14ae4a543d685a50fb6050446a8ed10991091e0f182d7196108b635e818b031e0cb40a682a483ef078c64941c985aa23f20dac18d0312401a0d0c1a1068a06840da879b031a06240e48c4d194a09740fb924d1a0d07260c78ccc836b0bcc0d0c18d0312401c802854b0ab206d4303840310d6157483e81a1119106d60da818d03120d0c7f541b590e621ac16d818d0312063c80281b5194e30cc12e8e0b195d06d60c68189036a0b0c85941b5831e) (ReplayFast.packedGroup 6 0xf1c711846b2082028c0c480a703220de40ce87588617137450381c920ee27ec79d844d1092212c3e987fb229214fc1b484e9061645ac4fb41918a5a062423580d309f20f1c41990411702064425e848f891e16422e1c52d1b22261c2e18e19227a2e022e1ca07039241dc4fd8f3b089a212440b8e668b17127c175858b0b86145c7f045c3879214b429e871716ca29aa2c5c52d079242b40518e20893f01142c58189093e0f2431f81c9225e34122c5c189093e011423580d3078e20cc8208de9156a0c6c2c584cf160d127e191846704061e4a1e4c3c90b86011424f87488b870adc1e444498b8628a42248a0e8b87117c2268a0a8293052419943c9808a1d4215dc54d07920aea208c52d1b22067c208813923950c6e05381630f51011623b80450636029c085431b88ee062402285c30636042c0a3816f227a3644692414788ee042c05381468baf1d3433745c3807600d408442738aee19b20a3cab514a901160228273080a11dc90b814685df167c011414784e60114202857d08ee446c087404584e614a423b8147080236440228758828f051c23b80cb031215d4177414784e6141423b8db708163e9c6d785450aee051c33645978aea3692139c2730b2e002c7238161091a034c0688477031214f46c8819f0612150c2bb866d0ce61764140459788ee06240658379018a486c00e42738b2e09cc23b81d90cd909ce06280cb031209cc23b85c30b2e175c28a814781a603440658477031236dc6f1840b05de3e9c0a3854302e2176639886428baf11dc203cdb7080d170e06280cb0bb2175c2c845bf8abe278c16f8a048b2f11dc2cb905324363f9a2cbc0c501960624139c19704e516563a683a08b2314f4816858b831200741bc8043081109ce2ba801c833b06240ce82731dc915d613d826d1dc9157e17282d713e50b6e16d866a8abb25bc50e854982fa27e20e4c1c90a92152c4bb45498a92072650089ef149215740e480a30ea2157c523856185b233722afca490a7228f449f855d039227bc522875122e6211c3f884dd02fa25dc2af8683220d157e0518af50c41157617e89ee839327145228a49039227ba2adc333069d152e009854a8aaf39dc11a4551992a44e49048e211b45152e6e9893e8947128c264405980b228044bb8549802e28f202cc549149225dc02c833b0ea501660a08059138a028c29c893f23fe26b44f78adf03c60b5c64a4059947a1b741298059253601767a8832d0282465c81c817501a63bc46e182af1a2101661298a3d148a13740a088970676276c29c893f1c0e47fc56389ef065628d424384e3069e41a4397815500b201741e645498e3a43ea2a3d09f003914e60bf8a3c8a6728d451b85a51419149e5a58b5103e62d0a27ed14b011e401227dc3e714f113ce5ba81f916fd139e0fd8c9682d305a467b44c989760b0224fcdab01122ee46c88e570582127c264819f0a8a15f46d084ba8993127c0448bb91b22395c160800900760f9c25dd16924ca08146a044b78566066a24fc089056602b224bd00122d240c46a041f58026251a0b4c1fb1939022605180891b2242946d781688113004c0fa8089128d0d06497823f126109366c890a51b5e0932101c0a9050107d60fa84c9121a12dc24b80a31b5e3f3c00a8345055a12ec1a0903906f2127c273870b18ba100c10144e79c6a30fa264d211006512ee0518015000e085c1a08280896f07d460680b1064640e41a280a3097612dc6e18d8b0dbe3a2a25dc1f5092e3034058890d014600542338039007a36bc1a2870b18ba080e10182c0896f07d424b80a3002a119c01c8daf068a1e6c55390af04b6313224bc0a3002a44e46d084670a9a001c25b88f083eb028c0fa8d91214a05a624b8adb1202395c160816924c907d61a281f5096a246a25bc7c121c606ea25ad1550646482224fc0391e8a3e3404688d0893b321c05644998bb6008a007c00f1dd9123e0078596890b003c853416b801e05aa234c00f2129119e0078bd288bb003c58a4431801e2c8a217c00f1a4510b60078b248857003c3be4225801e0892213c00f1e0d10860078bdc883b003c39b440d801e1c1a1f4c00f23250f5600791ce879b003c24c43af801e3822168c00f05a109a600782688733003c447438d801e42821c2c00f1fb10de60078b6686bf003c607434f801e31aa1a6c00f1d790d2e0078ecc80db003c0364137801e04da193c00f24d50c760078fc88637003c78c4315801e3c82033c00f00cd0c4e0078fd2848b003c122430d801e494a185c00f12050b6e00791c08577003c7a74281801e416a12bc00f20b107de0078fa4838b003c76b41b7801e397a0cec00f1cf5055e00787b682a3003c71440bf801e358a011c00f0ac10076007802280270adc05f80130566055c0ce801d13263bfc4ca801712c21acc0db8999063605444188dfb0e4a25fc275860d24c22634726898882a3004c0ce82b3003a3bfc4ca8157017e13744c986b3002a211c42587f10ff6139c71e9099058205444c441b7a3a62614805897e833b004c7774157802626420a8c493131502fe00982811ddd01965eb8151040208145d54013802606dc3cd819300ca0acc0df90a503ed0196009834502ae246c05f82b3055a004c019834500ca06fc2e68b93033a150c95b8b8f18fa071467e424d98de466a0dbc2f30025)) (q (ReplayFast.packedGroup 6 0x26f44e08493019a26ec27482f0833b47fc0cb405d80ba065e496817782fe270a02ec177138a1a540a6805d139626dc17e919702ea266c069860f0c7e338a02ec05b00ba05de00a8203067605dc4e585990e8218ec4e1817f032e24b20bbc9c3033a1aa438e8177137e1a540a680150676465c1a789b7133646e44e0828102e240e44e3874d0db21f4428e800705f626f41bc843d0bf63002354c71d02ee26fc34a86a902fe24b48cb899b237234fa354c695029a47543058177137e1a5410186a91a42080c19d89b714c21b646ff831f13791aa617e89b682ef270c0a68695033a034c0bb8d6902c61e9a34ac9c30d521afc34a89be8d7f0bd41968329139626dc36c899b1bde43c2354c32d06521aa44dd89c313960cec4db86d91336072430786bf0d9a26fc31f844d1a9d1b3619683290d5226ec4e189cb133626dc1bd86cd137a20cc0ce46cd8a3e116427789c68d7f1afc4df846f03391afe18f89bd08ea0672354c32d139626dc36c832913360bd40a689c30d5226fc35dc61321e2212442587d30ff645ac27490ea8d53272c01b87f31c0225640e486959602067201bcf9d002a05fc1e8892d137a034c23583c702de2ad4820803700391a4e7038ab500d901de03b82808c2b062c30a42bb8a8a0aea0d8c6dd03611a360098b708cef00ec33b462d8026332a0f5c1eb2009154e2a9862c8a4b14943f0467f8cfe45b202ac18b00a912660c68498872f11042d5835309ba0ddc1cb851d1d9e1fdc29f468180263572072c0e5230519de12988ca8cd708a48f643c189ca0f0232fc48d0ed90e1689781c886db028c1c2436b86d63dc41b68da28caf3b9c49746518dbe0d2a326c34b038a1c5a321c03d015518f689f8b7a817302e44d0463996962d440fd8b5c8c673644723840a8c5f2cb46c790048c5b153c2a18eb88c432cb491390068c2b3e8402a45ff96862d441008b5c81bb013c06e45ef9e962652078c935125225044a2894309be16ac63340e981d22e240788b78883b17bc67840e981d210722f4cb8d0bd22dea2f7c201188517a61008b848bb30694353458d84a20a1a139c57d04e50156045805500390a0e14182b705d512662c68498832f0534196877b23320a043a98ad7032d1736701810a8b8719fc3734445943624ec22d84451669123e32c8f510e9903c60768b7481d303c4074441d973e2fda182c6570cc61072167c305059e299417c848f14cd166602d8de6853301548364235852e0a5411a4239853208e2152c6bd0549110e7c98a1d088628a214cc299046d1646096801c891f05f424744e780fa0c42247d10d1a7628fa1eacdb7081d0f2628f830f1d76412c422845b1bf2479c4a642038406028c57589b885e31c7c30688490fa645aa101c33b05d506c673f805c833b05fc49640e997ee03a45e241978cb22bdc59640db832201140d8819d0e521cc485f82eb01b6093460a91ad0635036e0c8819d0e6201140d88197217e0bac178872d0312123c77882030196170c7f380bf001616646e18141054a46b46678a8b01b5080e0c8819d0e622c720cbc1b1217e028c0c8819d0e620624101819705010c6e66784e719c1080e0c8819d0e6206c41e482031b2201142be824d0dfa44f40cf852d091e423401f8497131e289c1b48a3713d628d44d4844d0b4e0b5c3d842f1831200d4140419d832201140ce824d0a5a1b74175871504fa0bc2186c06d22350bc61758cdd05db2a2c4dc82d7136d06760d88191008a067405182f105da14b424787111de2160477e86a8833b06447bd819d036206442e185bf22a646b4690419d83221ccc1758e87033906c60d881910c5a18cc19780d1008a062429e830d0afa09348528e1102a2067c29682450916001c53590f6861b0c340c8862d065e03440c4831b014e02a41ea431b83220cbc596890503dd0c360d880d10b9906c6175818901a20644197862d1ad20114186824d036236847e6819103120344197825683632cb40d88378861b064436e852d0c66062418d87190b020c340d18cc5239a3634596431b83221b74296832f01a235a40c4853d0afa02fc168848b0dfa389c18d8249093f29ac909431b83221b74296832f01a235a40c4853d032e29ac18d81b100390f260c891ff07910f561ea85050a2a064419780d10312127a1e4c2eb0791127e8e6825687930644022818907923bc424f85910e6226ac2c585d91c06170c05f85990bc3432c66745d9a17e2fd4667820f1929170e70182028b2333742c5cd6113fd158652092ad13fd127e2b0849e840706241018b2c8ac301143a943c9832211ac06983c710664104267848f093e1ca439881770a0a0f2224fca4113fe15844f6448f878e11ac82081910a5a1b7457c83c982c61642185c2fd13d909362be8dba83230f240c8849f05e206762df8cdc8323127c17583c90322162c8ae803b0741064602281c9033a09342c583c901460c2c2be83a119ba02a40c883fd05ae410c4f4430b81460cf2126c19d079209340518d6119b909361e4819d049a127c175424d9d3e33720cec49f13fe127c503848f033a14b424f83c9008a06246db824d061602a4175915c861738641858a02833b127c503819d091f1b644f1419d893e280c2c5852d079201140c485c3032e0664185846b01a613e41e38833208212f426681911af2123a0c8c833097a) (ReplayFast.packedGroup 6 0x104601d8410874b00ec36b435999a22e1466a878718e90d2659d8b5103fe2d0a0f5c1eb0677176c2e7900485230b7c4984149809e0072078c17d124e0d24148892f22ea211c3f883030282213c29086d10dd20cec38e8359127604d427182b502b62504078807b09ba3b9c3c28b730d06230449b843d1c3a0e9422085010a0a24e40b78f051fde05242344359925e0c0c8bb434985560a46007801f1281061e7c38290805f0d240178359030e1ee2051c0a303b736dc15a8d908147076c13d80a2877b2cec5a8820516b9028e0ed827d01450b1633290d88147076c16280a3090e0da416b89ea8147028c5a841db9cca12e426183bd0aee0ee436081db0346350c71741db8076130c25c81db1cde0ef20edc4c30972076c1db81030162130c25c86f909fe36bc7d3857701060ef227fc6f90d9a143426184ff0972103c7f39227214a00d46a183bc8df3143426184ff09721c04207857d0df202941de46f9814615f437c8b4b091216d479e47018d9a0ff4051847523f618e237dcb4b0df32cec0fc8b508d9b130c25c83b922620eda360c03f1dd5192e0e28a6a8c0f11642328936880f2874050893c84c709743258cd903fe312212eccd303fe310a019c6c10baa00cc303857d080e1be430287450cce0d1433a825d0a5e44cc0c6920922da0f9c5358009012a2d44233810b0d9909760198605080e1b042ea86070afa15ec37c8579068a1d8412e8f27029d09761298d170df6098c12e8cc08df730ec12c8c3c8df31be401982f28df31b042ea80330c0e15f437c44b580263c72019c6c10baa1bec301857121b200cc3ef840717b60adc25a80130aa11bee36085d503de1b9c00485f70dae1d1c37cc40720c91b9e15b80888d831b0415b82b321491b3678e82df1d7d1b0636686c08daf45840d146cd8d9a0d142038d5e8d9b028c09e46c1880e401a34ed1511fd519461ca869c880f004c05843f3850e09540a742e99fce101a0fac651068a401c0fa86fd07e60ba44ae8f91080a100c34ac13523b10fce32881f50dfa0acc35342e98ca20d145a290070a4e07d437e82e907e61a5400980b10d322a6c1af46958af241f433c8dcb0ce90fce1a286510a4e401c5a285050a2e004c6f083f3080647621f9c0b1200d0ba60098345200e19440fa86fd1e5e17443548527168a378480386fd0c0a100c35491d9221d0b9e3548d9d1ff2180c37a8dca83eb0acc00981f5068a194480380b107e6100c6eb86a90a4e2d1454c90a30d2a0b9c37a87570a3107d600983450ca21d1c33182b305ce0adc0fa8cad0a4e2d148a290c30eb60ba2150c2a10d811afe37a8b208d531c0c20286048d43401c62e8695a00e0b041b991688ca30d1480244518ca22a942288a28894b3f5c25243d58bbe07c41ea468188be118c4a542e798160b9c78e4651954a24f2326ce490a311836695860d03f6080461a460d997207cc632454b8a9601622a8cae5128e169c0e444af816202ac202808d1ab61bd47fc443b8afa48ba216c5ab17150f7e2ea9026816b177c3b480b4832f065c7f543c9811e3a62178c3fd0161053e0a78177981205da0f8c1f100123f9a123d2091fa9080e66e8fe5179d053e12389c3136a14f40ce817701ce00544db82030e8a1d1c4e389cb1392492c26e8f11061e3aec7cd814f0792211423089bd1bf226ec655843f0581080e0ce81410406411456f89b723e2266a123c2ad033b003c4dc4177801e05dc4dc4197867a414c1d04177802624b2066c54d0199051e7f58fa7074104b638a86510e2503362aa864c81770b5c0f1855080bb039c05840378bc60f7a007ca87001e272c02e89b5136e3aec42587fb032e1a3401b8517137e271c42587fb108e1fc400780bb138a03344e1805d136a080c19d84dd1dce1d3490386831d0226f2007c0bb138a03344e1819700ba26d429e801504060cec3a089c9138e148435989b714c20bdc369839d1382050427191ff1602121c1a78c7921be1a044cd89bf0e5e26ec0968d9321d6003c0b591d70fe605748ed40cd9386271c26e80cd032e01744da8203136e051c4e58ebb108e1fc4773868315ea1a320a3c9b700ba271c4da86b3019a270c0cb80bb138a00541018b6b211234f409b89bf133626f47ca8441250a1a0c3899209048d033602e89c7136a1acc4e480cd13820e744db40cd832e02ec4e28b01137e05044e189c709ba272402e801504060cec2718c7921be10b415c89b714c204b43698b6d001e05ac0a3815d1a2a26f205dc9c302ee24b405d845908be11344de89bb1c7226fa05dc0cd1396016c0a08177125a381c00a80bb137e00dc0698c230fea1fe40b78ab513761f6c40b85050a2214540db82f10856182c4de843b1d3a0e0c08f83cd15e6270205dc177125a26dc298819d133601744da82ff0c221834764811f0d2a26f428f84ab0176481c26e89c681770f143f987ff0f321f3c3da8a85067e12cc25780ba8d2b01fc00a8475092627040dec4d50a3a45240de87f50b421f6c350460d8c2226ec178831f9026206c3e787fb1d2613a471d42f18c8a3b7a066c177125a06744cd805d136a20c442587fb006e03344df419d80ba26d44db819d13963aec42587fb05e226fc0cb80378282308c4e1803713750bc602e819d139605dc49689c3019b18344db89b51d76212c3fd86d90c8a0054226831f2292))) (q (q (ReplayFast.packedGroup 6 0x3d141f98dd701620fec233851706120aac0d0446787f6023c0124347a2720a560448da2801702246d180891b0e02241a2808f0026002c01c83f3052a0d1a1a2c08920090a5614a830984a215540f742eb9ab63a6215bc44109564a12159cf6f07a1033606689ec829300c404581488453380c0ba822915ad022617582b70111091e6c68db7239a103c04791ba838f334c5a68cd8834b0fdc01e9204828715e409ec5d50c01046e4b98a3302fa0da2061c9f105ae280a060d10313b500ce3a08712804b363432640138286009400983c9056e009401983451b460acc5c940038182000c0614025856e050c1a28033027a368c2f4811b0e020694123832308ce009401c803d06120fcc12a8287040212943888da10b92373c0e381c3132a22dc55085650b4a168c9328685234217b42a04309868a050c09e80331b46023c7248345034a050c09e80331b46091c3808467007a00e46c68c0d0bfe2d7c6d0855501620c2428282b323b240fa12fc25f0219069609e8143068a00cc6d182b30936004c047811b034a3d1412a8c0a834b0acc0a183450066368c0478013068a368c4a3854b015602c457285a7034a35ec0e1449b8026023c08d83450e8e3d1405580b10bb20fca0e3c33b1b9e070c0e38c470c8e312209ec033068a0adc6c88dab177204f426484e3094510261028b74880b326c0fd8cd287df07ec608434384fa3312198c08b1f1a032c00e42b19eea334a0a1c3450066401419882b102850cc615b80ac849f0b7c00b41f599b634040fd8ca282870d140198b2d200a04f601d84b68083326c0fc8bc480670d140fa8033056604f42438529224a138c95a90072266050c3a380410cf229aa020c033027a14a40fa8345056644948038d8d0286199c20484e31c3e01041a19154828704f427180330a524ad40fa83450566449480385d5226606942438013036a093c300851701321d0c37e92090942352c233859102860adc91e855117b504f615983310e061a9c0fa82b3027a0cc428285c2866307d41a282b3027a44cc1a490070662145c535433180660d140fa82b3027a401c6c691330692093c28c87470cce4a242e1424f868a07d41599007069244cc6c6851900b61bd43a441f59bba07d40098ddd00661014127834502822a6c1a19151056e0acc1f78039034a23d419883f30d42095454f85c518b507d68a881f487df3e3412b42c1807615f425742718132002428c83ef0146120437340418e8e01041a282710806004c78e8ae50582126c09a87610d12053a160c0410e8e1d141608351068a0adc6c882710bc6004c78e8ae50a4a23cc15692ab1fb909c60098d86822f09c408b43ef87de0fd41ff86b901463dda137cccf1fc62f02127c11b04da04f408dc3450236093c1378da2849f046c127826f8dfa09bc83f424f823619ec0c78345200a2d7c2ff808f04de17346c68da11c92093c18445cd823609bc33d90331b850c262a28519057614a4351411b8b9a00cc08d8309080a14a42e1c3450ec20d0c78285c2861317341a28309200e1a3c37a8eb10cfd1a3e1a285cd0612401c899834914d5170e160801305662b943478c0a861317346ee803307fa100c08d8345168a07d429383090fd6372c37a85c28237046c15682b304911ce62828a6a8dcf023c79945cd85661732100c2011a0106866c681a11b410806625820119b517361a29005055a2ab227fc5cd0cd90d9e01a8fe685df130c24582ee863327b417c89aa85e7036c597819084bf380c336417b800a25b2066c17f13c5005e4f680131262005c0098931019a27b40bd89f31f9e42e20bdc0cd002624c44f686e905e605ec8308968820f17ec019408981120bca066c9ed055a27344f884dd020e033401989e7002624c422d909b0fee1fc415989b7256629444f986830e8e1b9c3894107820e004c4984107802e27b2066c9f113ea27b415689cd0d6a004c75f810713e6492c1b380cd05661a0c7cd8828820f27c400989ed055a3afc49889f5139a1ad443985fb0e8e1b9c8078e8704be41145b486cf13d20c642278106802f05ec00b896886cf27c416089f30d0e004c49884d913ea1ac44f682ad139a3afc943872120e610f422783190c163f7c4f440cd855a27344f884dd10e614a400b84e3034a39ac4038467136e385c1b383191c561f5c2fd8747019a13fa258c2d51bed0b2e0b3805902fe250449786b30e7212c449a8e3d24c2208c27684eb0f4224c41a082d5059512c60b380590ea605fc497873912821374129814109ca12c48c88931023e0b544a9893b191e1a0c52b44b189ba094c0a0892f0e724644498811f05aa254c49d835d067e12c449b473985ee24c238dc71b130d1cde537896a8b2304cc2c842a5865a0a92399c9ed148628fc50786d91cc11c8e4ba845912dd0a960a682a4868b0d14175471b939e069c4d04711829e27122e3c5c70e22001452247118b8e001450985a913290b7616e819c85070a0c6628b2c8e1f1e1c63e470d9b42368a115c22704561cf2385c31515691c1e9458a3e8e0b05fc4974051809e01441198e3304751c060c4818d20091be61fe86048d9b073c88c441d883a334a12ec25d17891b0638c871506961d42078c17f01e1028649980a113f113fe0af8da100ad035e0b180d702dd12e6268923e81e3250c078894488d327c44c285ab13c9) (ReplayFast.packedGroup 6 0x38da3d6c0891a791ea604492328f4f02248d0479f811244ca3cec08916891e6e0448b5e8f2702245ed4789811232b23c3c08921551df60448bba8eef0224800477381123efa3b6c0891ebd1d6e0448bd88e2b022438a47578112347a3a7c08919091d2e0448bd48e93022469347478112334238cc0890e311c4e04487128e2f022438b4745811234b23a1c08919b11cee0448d0e8e67022462a46ed8112305a373c0891a151b8e0448b508daf02245a946cd8112333a35cc0891a391a8e0448d088d4302245a7469d81123302347c0891a511a160448b988d03022466a467f8112336a33cc08918e9197e0448c3c8c6b022466945e181122efa2eec089170917660448ca88b8f022464a456581122fd225ac0891a5d10260448d3087df022464543cf81122e6a1dec0891a250e960448d2086b302241ac8c1686f32e340fd8b7e86b30fbc60d432588122e32191c0890a9617b41ac430199e2022466982051789005e04483bc8027004c00b42ad81120c0200bc0890aca1c04101833d1b4215142a68555002e0de486a824f8b9a0f3c68140178b9a093c04483a50aca0cf410191391b4217742ed8325002e293c15689df061e42ac19184b4874b02242b2833d040636842a283a48acb022400985651bba0f9c83280090afa1b5a2b2c08900261a741d044af97f607ec5f844a5811214b40e283790d2e1c521bcc089038a02fc7434313811217840f9c345095e0c4c32883fd08064a4431a85d9068a17f425186fd0dea194432f84af07fa0c4c252837903e60ad42e343798aca0de443d84492492291232fc843091a197c1734565912e226c448800508be25b2252c3fd06721294629857e896f12340b082e68673022419c41f3811234a465b81f318c512962248564862702241a284a30dea12bc2ec8635200e18742528313056a1712189c6fd015212dc37a84030625197e42181150cbd0c4e42183130256197e32f8286896f0ad491c44af8ca2176425183450dea17f431a852d01120ff44218527067212dc2528ba5095e3a640448141056a23d42e2863d195a0e548d446518112401a326c3c7102118d62518297868a17ec14b461d8112401c1fe90048bb302242fd9004852f176414b87508c2b0e0431a45e180263faa2ecc01309450a5e04482970e863faa14bc0890dba401c80284a50a4e0a5c25186fd033a14ec6e581650112197c08a8254852f0224803900508061b741fe84a51a7a14b417685d91bce1bf40d88089033a0ce48029007096e3a64055825518ba0a5c0e08089029a159415788f50d0245a455c45d98112149c802853b0dba401c6e582ed02c214b412485d9096e02240ce8cdd0dfa09522ecc0890a4e401429d86dd200e372c0b0801507fa12940548331002a06dc086444ba072062c02a8256819b0334498435b912233fc43c4227932228fc50785ab0e6507960f28518842b040c900420f811218720c2ccf502a333b41c88b8e80c707140a8874c804f191411386270c3e189425c81bf0bc219743308731030a30dc044854b19aa334c6678bbf07b6009c5fa9203041e31d478a8b85072a018a107c2151255009e044854b0ac62efc6698ab70b7231d45c291fd004e19420c2c0890bc21cc4330865d0972189431382270c8a152c596803b19aa334c2b1820f0c2a16e42ec8c75030a2e12107c089192a333c66981bf17ea083c49585cb039e31d41ad844b08c22b4a2f0c6270112080c61b833c8973189431384b90bc208bc2dc808919ba31d45c2865d1f3d17860448627044e1734330873117ea334c66785e118ea0854079892a8bc30224313861f199e2fd478a91010b960044495820f0c8232522e6c08919b912e60448cdd0c4a187c31382270cc21cc425c822f0b9a44ec4bf85d9811217822e6c0890b7247f449445b98112013c7e586ed165912e604489292406172c89d8f1523ae2a5454b844f19a50b6e04490c319a9089e0448da3044e17320e0c0890381089e0448da3200a023c16d85ff1c921fb41138bf30c4e023c724925d0a7608ec39f84bf09a2085c92042278112189c8028da3011e392492e800b05b614ec78d82271d1e1cfc25f8aaf2432155a16dc0890a760a542ec8627200a023c16d8223044e3a3c0058e490dc61cfc25f84b90b722abc35144b9983a077a16dc0890bb24014313871d0a960b6c1108cd901122fd404481bf0c8a31d40d5c04b03550b6e04485d90e02189c25c82db0e7512e63a285d90c4e12e439f851702e62e9225cc745097117662e682948067022401945cd81123f121cec98f132a26141ce89968b93004c3a5402f892200ba2e1ca711b41168e2a88a3c8af3004c2b2ca3d140215460be80588a97022466b4541806a1b340e78543033d1496155800e89932974085425d8112097225bc089168a149c6f044a58112023c0468b450a4e372a251c0891fd5122e009875285df02242458527031a1754011428f811214ac35c8dad0dd6385c5a241e5898a0bba083c5fb007602cc046810720a61bac058913d031217dc05185bd2012020423c90cf051e07941be81c4893702243338cdc88cf380c086434781121d347f541a181121d3c7f5415f81121d4c7f540578112015c61b815e801702248028089052a02c46eb800b011e3d1405583f3007a0d1c0d08d25174a36cc18441a181120a5404785ff16be)) (q (ReplayFast.packedGroup 6 0x27943438a0f09ba21fc5058f6d107a20ec0bf87fb0fe224d490390e51dce282435589d1065a2ea215bc7f3056e291423c8a3f0fb2226c0be89791d9222e46118c79023e10bc5168a37161a481c28e86830d22288424a8a4b06a21db215bca3f11364264510817d12f2124c6119255146d06c62d4846306c5039600982c7114a26440bf8929036203944cc8863132a137435882b7108e212c3f887fb0962264c1b5839d131a265c2908e4321d6003c217898889630adc42587fb1092205c42387f113221374452817f125206c44bf80e51332218c30790990bca262c4c4842f09262604854898e873b004c4528991028205fc49480e5133206c44bf836b131a2b844c5804515be07ca1b5c8a5132205fc494886306990ade45280e513321ac44c8817f125206c44bf83071ace219439289931f7a26320d8c0130362260c4528991058e05fc8cb89288363004c4528991130a03944cc8ebb109605f44b087fb108e1fc442287a30d6a0bf436c886302fe24a47f0850502ba145c4ca84b109ba3b9c0078683071a263c1ce91490e2a10f445c875081cb264445280e512fe05f44b091ff2389039600982c7002622944ca80e5132626440d889830d6605fc49489850d96265c15c80e5132626444318e411142263c5d989888363004c07288a5132205fc3bd89290ea6047615581b081cb004c452899110c6265426e811d026e1eb43a0898f13160adc4c182c702fe24a44c280e50656003c450898906d60d4c67642b7802639fc163411d823a0aac452899710c626544c182b70d0e263c2718683023a04d470f898b132205f44b0898502fe24a445087d513110ade45289910a42137477388251bf2383c4c2411d932e26544c88981023a260c58b8984823b004c4528863130217bc4b08997132a1a24171805b132214842cc832d1ea2123c305811d097226345d482b7131517be2f788a58026261a450d1ff085d22761c483d306a61ea43a445ef8bde265a44cc6630cca044a44ac6350bba0e443a3475b87261d6a447c0131341222e0098c708f1300c401a82948ceb004c50243f3802627da16dc2db0cf10f6e0098651052a17541a4879f036a140c05a81ef00121f7c37a8f990e99074633386f883770ce43c483950c79015602a90330ca1015633a83db0c0a19d412883f30026194401c80550c0a25742df80b1228606ec0e8849b02190f6e4ae865120fa450c15a81ba879f0a546d0834482271d241e78391096900be2e385dd01ce1a042a5866d0e8611e407f8d970aca1d1c023802b07260f6c0df8daf1b5609b45dc867f0d3a1bb4089802e87b740bc2c2431d840a173433482ad052a11e46cb874707b606d450e888b14120e4c2ee817d063a25ba445c01313f20f6e14a83d307b60f7483a83009113004c4fc453780260b8429b488582fa28fa440c01305b913e63268d9b09f121f622c845f1411162e00980930b16152a355c44914562842113c01313fe27b4113832f0652290c80c89d8844f004c0a089ed13fe24f44488f052072109c0ba80df044e28a452186ab13b2213415a8131132223d45078a3f14b63dca426c013033a092410f46ab802614145778a330a2e4a0c59782ab055e28f4305819d132211447468a3e844f004c2828aef146605744ff822713b20aac0ce8a3f0d4f13640c34227802627fc17e86d90e3a37f442287a30962003c15a813111ea089a185c013061627fa34fc01313fe0c2c4f69173109a1ed46b0833e83fb004c45e4143828607f46d541438fbe194414a86fd028507f613e81fc87ab004c5d2424780261a7c3a983a11b6a080a0fec0131ffe36dc7fe800903fa0f5429486a7048e1d4a353c3e704050f567ff8db703fa3ff401a83d30d4e14b41ea82070d5607640e6870f99da2e3c3878cfc8d573ffc6db81fd0d4e14b4123c6fd048d07f60cb87d70dfa45c40fe86aa90f7004c0c4818d03e521de0098a0290eb004c50043dd87ba08143a3485990b2093a438c20f049d21b618980b090d736445dc8dab097521a6257856490c307e465043eb87d636343eb408981123df20e3c089038d217e0448b9485630224158470d81121c32101c08904051016044840483eb02240fa46fb81121bea100c0890401217604491288e03022438041eb811207aa31ec0890c790d2604483488bff02242ff42638112098a360c0890d81216e0448b3c87e702241f9433b81120cea31cc0890c7102ee04480ba86d702241b545cb8112172a2f4c0890bd11836044860c90b302245e8462f811218ba310c0890c41051e0448146832f02240cb412d811204b242bc08922b913ee04484fa8a4f022429344fd811213f224bc089092d214e044911c90a302247d8426f811209ba20ec089083912ee04484ba8637022418d484181122c3a190c089064116560448594893b022424e4069811201a20e1c089038501960448064815b022405641b5811206d219ec089067902f604480bc9073022459848378112361a418c089184920a604490c6841b0224106482181122bd233bc0890ced08460448210902302248a2420981120822401c0891c491fb6044920c8fd702248f547e5811245a23f0c0891da50e8604483a08fbf0224832476181121d8210fc089043d1f5e0448b2c8fa3022480747b98112475a09bc089026d1ede044916e84ab022412a47b18112) (q (ReplayFast.packedGroup 6 0x275c4ce851d063e0c5c4ea85ed02fe274c2bf892e8247019416b82c7018200dc00f81230b4a1542091c013018200dc032801f044e1b3417c855108be09dc8a487f9102e048c4ce8b470c16194a091c0370182089c2a888c7003e117c01b91ff0902048c157870484ef04dc01b89a913ae231c8ff82af0902048a113c01f058e07a626f806502cf0bdc75a8ddb105d04de00f8037058e04dc0b381e9044e0b4422f852b090e1b7429d82770bca195430585e30e7e1c6425f84d10d3648f4340427788be09dc40a42d18a560bd422f833f0f5e09de2719016844f07a409b801f058e137c113831904ee0cb493889d884ef07a411383190d99089e448832f069e089a0f4c2d700c9059e06080370b4504de16380c1006e007c2d285a28183004c01b86dd00ca007c6f381370a5625240b3819d107207a416382d50812030441441e98026273c43a8a03047e169468d413780261ba409b803700ca007c13b836b0b4a14cc16881e9143d0b4644b86dd0efa0b4412489ac86d7059c16b840884ef004c01b81670dba019429d801f10ea1694204836b10f60bb41b6888f04ee078c65d436b803e1ea44448d4504330d4c1b441678dba1dcc93340c1847e030201bc0130dd200dc09bc167140500de76380650e821eb406687a9006e1d243e18ec70e820922066c7410dba252400a8136806f0334032801f043200dc16b836884331eb403282d7111100de16b801305da004c43c87410432182c30f861b0c4a0c9c10980370e25086600988791cfe273c1a9840d00661a0c1eb87db104a1b246fa40cd8026007c03287ad0e82224409b87a913fe224409b87ad143a1d04519835305ae1d22032c013019a0844163801f00ca27cc4f6887323fe267c10c89e9063e27bc3d6813713ce27ac8f78397030e003a18fc5a5063e415a10cc11d139a1acc36e887316d6034c4f788d124c21414288851f0856279a109c01313f5084600989e280cb01944f641cb8026039438d81ca80cb004c00f84db0a4201944f189ef058e38ec2d287f70ff21fc440b8eb5139a2d1c30585e480cb004c03292af13c5009e32c802680cb004c4f18065058e0b9417f832d070e2734108880913d1084600986b30a420dac00f406585ca0bfc1c3801f1b6227a422382c7003e137c87287ff0f6a1fcc3e782e505fe0e1c4cf82110426279c23b8045241244e4032421386ee3cc45428219067d08461bb821108ee279c7988a850432084c2ec43878a42007c305862513d2111c1bb90eb0fe61fd43e78df9150a45ac4f384f508ee011437890bf0bc6183217fc2ff065e0b1c00f8b1d00261ba47388013070e148487580d10fea37e4736819d0fee1fc43828f73030d0e1e1978207163a03440bf929e85ff231c4f48013058e007c172862705fe1af44e686af0a420dae2238f650516067415a846885ff0cbc29088d70e7e27a428186cf00b643ac3fa8df90dde32ac3418e6b13d50b1e51f928b23fe007c0b389af02f628fc26d89f105f20b1c22f8447148a209c51642c7947e3b74872417b85b227c2091c0e50b8a048c3474167947e007c0bf889b149625048ff89f1135e059c516811d13ba05ec52287410f5a04dc5108a3703d30b5c44e417b82f613b427b8e3b1ede3a4a0bdc013088e05ec3f990eb229213ac51b8d531c8206720bdc7a10f9e3a4c27a927682cf27c48ff89af05f21b7444d80d311a21414288842b144237c41e8401f82f60fcc50982c7142a07a400f8167141e05ec4b683f302fe209c49a42c782ce007c0bd896d1d8e268c3a089e50493315c8f8416782ce284200fc01f142d05ee7f683f282cf059c49a83f302fe283a0b3ca13002605ec00f8a1702ce47fc4d1416782ce283c26e83f306d6003c43f86450492031406580d3058e274417f89e5070e0cac52b8a0d0d0616442504249803e285c91b83f302ce0dac00789d113ca0e1c55a823f04921a720b3c01302ce007c1f98a170c8a28540f480d3141e1d4c1ce91531346279436589d0873b235c467863711890dae507801f142e1b7443f836b089221f42968833098610aa1b5ca0f0c8a39041558a0d13a214743598ec51ed1061e15a80e4803f0fcc00f8a1281e30b7c2a5401f941e05fc49a8013141e05f438e896d003e05043228e070ea227940788a1505b2222a078c01309ba1c748b9884b0ff64264504852d032213ec0f9401f8026007c3588a0f09ba21fc50889e5142a25b48b988470fe203c40ce8187141a1b1c0bf852b0d0624d40a08aef0942201c7038f8f0b221f847e140f193ca45cc42587fb10fe283c7208141141a05fc8a48935087a22e44d182d703c62b7c2e3401f80261c7450786e903d21d3450889e512da0bf416c80f1074a1e4400f83328607069c1f742c78026282c50882c70fe60c0c50b87f9102e1aac5098b470c160d8e73382af01c90b1e50786ab06c60b1c50a436393ca45245068a1309ba05fc49a919700a60abc4d18a17154635ba181ce010e3e2792163c16703d2284a11ec0131bce3d443a9848f004d07a64b68a0f03d208f44e8801f942e007c292423d802607a450b86d1141e1374290887f0dd20a241818b730e4210f435580f1141a22e42ad41e9941e21fc1638a0d09c60d8c4e8817f126a27948ff82d9162e0bdc4d1800f026a0ad424280e5047a07a21b1c87f065a0d3c0bf8934858f) (ReplayFast.packedGroup 6 0x463c7de8a4482473a0c01b40c390ee2214061411d888e3f1a061c021135e04743088a4512f2104c5cb80370c1628fc0618013006e21dc010889b02fe46644a0842f18f20f0415c411d92f205ec0918173147e008443b89af1136064c23a8a2115c229344f882f91d9210bc08e811f1c2a1fa485888310d4606be398873a83271c1c43b41238246064c5224123824605ca0c9c0130c8a1d4c43b8a4b13e20b642e6417b802628fc43b8979082600840c98a45089a06c40d78a4b0ea605ec25a41b1802618fc6a741af947e11340b98877251621dc010889b1d9210bc08e8e150fd242c4373419392f205cc51f81930186288422081af13e21d0443b82d7096906be51f817301862884220802110ee26bc52589f105f20b6435c84b50e621d12061c53d1136061c51b8a3f035e004c3d68a4b10ee008444d817f12823b24217811f01861f740ce41af8f5a292c36989f0832721dc4bc8173004226bc52683070326463c4f8419390961fec7008877147e00844d78a4d15c2288429e8193089e250451f853d10ee226c0c38141146e135415b41939136452451b8187892610fa0b9ca3f004221dc4d7801f006e111c26d8a4d060e05cc8b584f509d22d820b9c7cf0fa61fcc42490eb09d643c2010c9f102e6292c43b82d90326277417b81871db600820c3c87713e2064c4ee82f7030e25e40b98a4b05b20cbc366419390ee28fc0c3819312f1061e442887682e7004c5018a3f24be004c51f8173146e135428e8a03030e064e8cb928a830f004c0a08a0313e2226c4ee817f128247fc3468e0701a229340b081b70db22dcc21e810c82e7004c50180c313e23904559819d030e293417e817312f2064c4ee903b02ba05fc7f0894083270ca439982af032603920c3c013140605fc93f894082e7004c37b41238026280c51f8479251502ee1e380659f16007a02dc327025900de009803700ca007c02d80bb01ca048c16384df0b5605cc2b089d905ee49c20b9c013006e048c00f805b018201940b989df05b20bfc29091ad067e05fc3d9892f0ff6209c87589d482e7048c16380bb01ca007c2d581e88247004c05d80e500b6030401b801f0cea273c0b38521024616ac1458461088e114c4998213073622220b3c01313fd02ee009805b006e019415a819d024602ec33a89cf162e27fa05dc013056a067402d80c10246007c01b8065002a036c0b3817f128647fc05d89b082cf12b429087bd107a05fc3fd892f21d60d344ea40db948212b44ec407790a2199c42f405b855601dc01b80c101b6016c2cc8f510cba1a0203bc013003e00dc060822d0246036c19685a10b560394154805b0c7616647a8823d091e198403b81eb10be0bcc6cb413786be02c2091c013058e280a06dc01305560b7206cc62523310306009803700ca007c06082c70ea6036416c85610ace29b452380db0ef6277a06dc5a508be05fc14589430a3614741c68a388183030406cc0371115030601b867505be019201bc0130246059c447801f0182280c01b88750a76036c49987a50426036409b85df02e6141428880b482e71b740b98731073e477a09bc01301b2048c01b887502ce223c0608a03003e036c49987a504260b3409b85a50dba14ec0c381af0bc6498c1cf848323be10e4280850d097a133c1c183810e3241b46b28cb71922082c60241af8026048c01b88751406007c06d82cd026e273c35984df0b4a3aaa0c3c01301b2048c01b887502ce223c501801f01b624cc3d28213059a04dc4e786b309be16940b0816324d2004c28a8505003e137c2d287e10d061b0c41588170ca6182c21b91df09e221ec0f991cd003903660098037024621d4501801f0b4a059c09b80db111e24cc3d28213059a061c41588170caa178c06c8ae30c5d061e0098875030e007a06dc12302ce223c09b803701b6084c009801f10ea280c2d281af1056205c82b41af8026007c43a8a03030f1dd44e740db8026048c5018137139e1acc00f803710ea38fc091816701b620b43fd818681b7004c2bf80db217e07ca0c3c013003e22241e889fe82cf004c0918a03026e273c00f84df006e21d42d288c704260ddc0b380e51d6a20ac3e391ff036224ca0b3c0130246231c1098a03026e273c359803710ea007c8ff893302ce182c71f882b102e2ac20b3c6dd065e1cfc35b8037118e47fc24081230d5604dc03290390026273c12882b50f62067209bc0130246280c00f803710ea1b7429d832d168e182c09b88c70d56084c1bb8167130e0aa40d790391b660a9428285111b161f842f1864f10261f3c20f80b7093d059e00988c70426465c4998e670f8a3a4209bc0130246223c01b8b47065a053400f8a0310ea169408e8933059a1e9410982af0b8a33bc21481748247004c01b8065003e0b1c0918a3d026e059c4ec814d168e182c08e893d08c620d440d87c9030e0c644d587a5145205d42148cde830f231c1578a291d2203920b3ca3d0b4a137c0b34137858e007c01b8123147a169409b8a3309be030403282f5065a0cbc39889d913563ad419588231056003c3cc878b0f8e205c82b8a29044e28742bf893d1ae2061a113c6b30b4a135c15a84b31d0a0392091c137058e030401b8123065a0cbc3988551003e09dc3fb87f1044d09de22f817f07a2452449d8a1b135215fc18f8a26844f007c2d284df1d6a))))) (q (q (q (ReplayFast.packedGroup 6 0x24bc0668327125e050400a893d004204bc00782b705aa0d041658e15077904be72082b51276039428e8e4e819b00dc27281410dba14ec228860706aa0dec29682290626028c269838b0e6a1adc396882102c2213415a8284813b250c148888b004f0c9c49e884f006e14ec49881a9127603344a18021052213740c38937025e009c04e926d107646640e4409d8282008427084870a761a0c8e18e6b1e4e04d4282815b1e0a1cbc04e412f909e14ec0c38937004203344a184e1090e078c8e1812f05560ad4495892f01ca488c18141e389ba0c9c936883b0ef607263f88656835324c40d487411d8e092449541a9926224f401b894305221b4c193884f028200847b69165107e047c3da88f51f32496c4954065887a1154032418f834e19e200ac097127d002e01b801500160a6c11388a08017002c04b4015812e00540c7886f1141005600a809703520cbc17a800b039221cc45041c98392039416b833f0f561ecc3c787a10ff6008426e81fd03c6069c947821b043a14fc05b84151d06221c45041fd90ce22820e4c891114106a604b818f8536002e796800b2011005604b8015012e089c0fe40158a760e2407391ff1e0a050476484e500fe09442888175053207240fe818f0312063400a82c910e6219c437821f0e660c8413f87570e9e069c0d4856e83fb3c148ff828118f222848c383c10535072678281631d92050442a87ad0e8208a47968bb91bca357a04bc1c9112e025c51e8875054e29144f7855103fa36644bb86bd006e40e44ed88a110990a9e43a8a3d03920a9c19791c6854f21d451e82a7203a05f41ae42a7912e07241538977085e00da153c2a710e9025e1b2897710ea072401b88971142025c1ae436583fa00821aec0590b990a9e0be8a3c81db2f3c15380ed17f90d6e2d581688027004c1ad41a180260682031c01300c50d1e009834682bf004c0af428f80260a3a1a7c0130e6d0cde009871a8597004c165433580261572199c0130a9108ae009822a8657004c36040a180260282193c013126502e600980b885db004c176431b802645e218cc0130b7d0c5e0098560860b004c54542ff8026322217cc0130c310bde00991bc85e7004c8c142dd80264612167c0130e790b360098b468593004c53642c780261dc215cc01321fd00160098004856f004c8c842a5802635fa14dc013057109de00989ce84bf004c3a8423d80260cca116c013066908960c5818900cf24640ef80e48087004c02185fb0806002c11285170a16144439c85948087004c00582250a2e019c600829508e636dc2c1804306e22aac3a6820280cf08940ed82a503b6089400583f7047a097c11685050a2e00f40338345056e09dc3c380e50c8a0a6c07e87c1038214dc38880130556186215bc24115bd0a961a2808d1c650a6e0ed822500160fdc12f822d0a0a145c01e806704ee19b40098787068a142c2888505016a0f3c30c823b0a9a1e3213bc013068a145c28a850b0a22141433583350cda0f3c2a6829b0745097e112823d03b602341fb822d0016145c2828013068a00f4033807d04be04342de8e03189e175c1e684e309fa0b247c4423d844a023432140af80261d32005c7ad044a142c2888505045a02bc6c8823d052a0d141fb808d1ada153430d866d175a46941ae9219001602d400980e50a2e1eb494185bf038244841208364847b08b40578d91044a100c2f98d6d0ca108b63808403036902be3d6822d0a8a15542f9861b172208f401b80ae847b08b430d85f3044a2e4411e8013059908f623b8c01204219b2057c021015e0ad435240af80262e94100800512f625d434482b5015d08b611685f9056d08b61128d6d045a0e84201833c845b08946b6822d08060d146db823d0c4e1cc418d82a904a3004c8d6423d844a35b41168403068a36dc1fb85050cda2e442d9875900461a64735422d8fae194418286591b6e0fd4112850504f602940e6826d04fa389c1af912d059e38743ac4225802608b412882a50af617cc2fd82c70cb206d413b8db7047a018c3a6872b044a09bc2a982a92359089639587272412089473b4277802608b415282c7036a19642fd85f30af6094413b865100c61d3490481b30e5639da11ec0131b6e08f437583fe858f0a94163820e85a3025472442cfa25a3722166c03717490a9615282c79b6e0ad412842a5845a0a52128c22d1b2209441fa829484a33644116825104ef1e7c14a834907fd0946128822d1b22004c1ed8ba484a309446c8822d0ca214242878503103e042a128c22d1aea364405e822d8802100c1168251103a09dc6c882a484ef100c13b8545056f160c1e7427784a21004201881d045a09dc152ce49068909de009840304a21c04200881d045a0fdc02282770ce619b403187290c46392419b82cf063509de3808e49002616cc031833c84a3076c201803d106d08b6201822d0bfe08f624380a30eb108b6009840307e2100428c86eb1b6e1e6a10cc8890432007a113c01310f1082e009896a83e7004c50341eb80263c4a0f4cee9004106ee03f801e833b004c0ce41b18376064e1dd801e82f7004c3a983a1040636d43ef41738d7a053475440c38106007a010c0c3145a008443b89af113628fc0bf817d128225e4069814111a2308c0ba89f10a0a144428b801f006e0bd42158a4d14420f443f98e011e9a) (ReplayFast.packedGroup 6 0xc74334875b0e95024e05682030336152c06680970bd6024c6378143039a172452080ad0a9617ac0bc803712f605f433a41cd8a5a1c62049c0ad0a96033404b85ed03c605e423d8093020a034c10d4179819a043c0668479012e03342378479033602b414a87d70a9607440bc849d1c5e081c01783ad064505e60e880cd08de11e40cd80ad052a1f5c2a581d9039a00bc19185db040e07b40bc920e83a302b42a585ed019a11d414a87d703a2286c0828e03005e07640ef421b866625ba0efc0ad10d60a520e8c0ad0a9617b42f580cd08f211d40cd829509c2091c6478a22833702b42a587d7019a066c0f184790756025c0178e030209066e05682951b2e1d6429480431b6e050c73540ad83a219440f180ad158202b400f81df043902b608281d103c6033423c86510afa11d43728b2b0712077c07385dd033619440e692b7055602b20efc1e303a2194406686650436077c2a681d90b8108a6068816d2332088e128826e8437078c33281d10fde19420f1c10f0199068e2be85d503de29ac00488430345077e2b8866508ea180a0e8d1c90209062e2968e490e3102860bf80a0819b177410d800e80e711cc00f40138026025c37186d70026000c0ef803b00e6152c0e883fd0d521afa039c6810bba004c07385ed005e01cc1fb87630e8d01ce00181df01fe43543dc89a5058e08ca017c1e30e85004e039818b0026198423b800303be199c86a802e8027062c06681df00250336039800f0fd6062c01d8f5707ee033210ec5dd04521a0210dc0f50bc1062e03986670436007c2ee8667055a0e4c0c587468437152c15685630c8a0e2423c800f031619e42c385af100a1eec2ee87ed16361d1a0c5c1db052901ce0c58073021d06e63cf851883371a0433c85c70e8616742f040738352010c086800303be06a46cb8f7109c20efc2678073211e022c1e6418b8352003c2e580f72126010c0d440f78bba18d407b85e082b30a549148650827f12fc266923a820b041404440fd8832088c044c0eb001d01a631a86490e85000e009805900061c04072818b027e01a407e810300d605240db80890e86197488082db22761ee2044c60b0cda297c0444149828204ba034c01301ca000c02c814902b2066c03441b79356258c0be888e833736448198477035101a600980e50316000c02c814902b236e409f913b0e02066c6c88bb905563c9c0d48e9d0fca01a401080ff086200144b941598006016400980e5226e05261a288110cd2086a09fc013027e44dc6c88149020601fc0fe801e8293004c072818b027e067c2a18d91033644dc02c81a901fe198423b82ab2286435488f413f802603940c5805900060d1404780b308ee052410d805900060394009818b068a023c0598477029219740218d250e0217fc3cd827901fa06e411d81b7027e05641258ff31bb2105a0dcc5931fe2105a0a4c34505b606e4336401387aa050429e80130062039402c80030e020874729824502922aec567903909ca11cc11786810cba3fcc1d483b11e160fa42dc872f073202bc304876c845f2b3c2398701029216843368231045e3f2c16d85970f9509160a080e5001e04bc038801f048a19a434082498b560082122c63501e61592009c0e5001e0164009803d007209140a083d4848b23d400f8061004216ac342822d8cd22252009c3d500260504055821d8022022c097421b83823144086418b80b2000c3c4803b102207041a2866918a2296207dce97068903362ee874701f618d42398669003e0e4c340405980b203341ea80130282062c10d808b0b8a13947a2815a84371fac007418b828200c410d812f00e2062a10dc0310116052455d8acf20720ea41da82a507d10166066800f043a374c02c40cd81ca025c10d80cd0b42025c07280032472373c010800504be222c36e822d0e321a0c55e857302ae0b3c17a8e79041508b6002897509ba146c296852b12de1c8c4b9909b0fee0a2c3f8896725020aac0bb40cd8b8a01fc89b80e500060334260825f111607042c9888d1bbe4adc3f0816e819b050407286e311b2000c1a281c118a203340ba82a30e5e163a066c53d183e05348cb859a8007000c066422987261d1a10ec0e504371a042d3802081c33a5c05986a90c0a1e7429386f51ab5000e018800301c2040c03f88e9003e17140fe418b806e097a070c0e1227a003c1ea88d10aca2a3c0798ddd0c3a18d2070d13d01ca30740708810805719fc3a3802b0dda1f94133812882a718d407d85dc819b44f406680e501c3449c0e040cda27a0382001d13d0cc6000c06680fd01c3204407240cd8006022c331913d001e033407d86e30dae1774018804f159e139407282db0316054c9208a910732038414e40cd8cce18d2001c6590cc6199c31a86811bba1594079800f0e86105432285c7100635ac4078767019a000a0fec6350d020e3c3a34077913201da0f1c6470d0107263a382c319d506a61dd885f003d061e23c801e82e716cc0114135800a082a097cab50a8d03360028020813b084c226816680a70dec00f402785f208b43c3400f801e0c9c498894505fa49bc010400f87aa24c40138015127a213c01b809d0dba1394010800f00a60b346f3893b0c160334228860702e635dc318862b048a028c7018296819b00548a487f9102e0d8a007c09d004e0054193893d006e)) (q (ReplayFast.packedGroup 6 0x114523802f1446116428f867502fe003c0be897b113e27cc0af80370c5a22840b2807f09ca277c0ce8881023228bc11f85cd043e18440d7415f949e03d6277802080af0114523802f1446116428f867502fe003c0be897b232e47fc52789f305e60bec010402f808a19d40be897b02fe003c02b91ff0abe00ba02bc0450cea05f44bd817f001e03d451781650afe034c23585c9032213e402b40f5808a26c452380f5003e0c7c01040f5808a291c2268675136205fc007817d12f6227c03f8ec9092611d408f81bd1471011633a817f001e05f44bd889f069a28bc0bc8477008a090407a8447003e01fc217815e81eb0ce407a841c82f319d40be897b113e05fc007834d145e288c28f844102f2007c01b84db149e2b844d8919713be492c5b941798cea05f44bd889f02fe003c1a68a2f1446110423c8c79206e22e467a83c1000610bc4404165806e0504611415f9102000209bc68b0fad04a60ff8c4080270b84009411581ce0f5205fc4e5003d0156328834500aa307400080bf0be20c6205fc3450ca2015460e812901fe0ce400080d50aaa15642a68097017e0c6202ac3450a8a153417781370a76174419d85550ab219447b1805509461aa41738d5b02ca04540af4055867608dc2aa85590a9a0d141af85f100a904de09483450ba60cec2aa85590a9a04dc0bc809723f20d140d08339017f02fc221417982f20d1209bc345026e05e62f88346826f0d142e885550ab2153409b84a30ca20d1437e86a9065504de32886f90689045605f903280ab045402a834481c303842514129868a194409485550a9a10840af41298aaa15642a68136822b0cec3288115183a08e208ac33b046a08e4094811482430bb400041158ca2022c1a285d100020bb442182870242123408a8dcb1bc904a61a2800106321bf4251412180721564045895b1e89009e04b80050e4500961a28295011e00942f48bf91d32009c090866d00fe01f48d283ce824304841a24027852a00942f48345011e3a645fc8097004e2d54090c33b0e19044e2d28020804f0a5401285e9068a023c74c8bf9083a30745468121052a0d1401285e917f22a346928295068a00942f48a8d0bfe009c089852d2429048604b83b1089219346ac402580be00040128318804f122c127402580be0d1414a808f0e0244e471980250556048405881290cde1d0445c80268253017c14a8345011e0484059803d0f4e02c40128479003e0e4c0e18669049d048602f8345004a0f3c2a685451b1a17fc38088430086129415d8d250f4e1b54334801f0726070a012c0250227097c1274025879e15542a68545052a0d1489c808f1c921c0422e8025039a37948198309050d009612783cf052a0d140478e490bfe210c37f802502260ad46e74113879e15142aa854d052a0d1489c870108ba023c71980671002088439f84d1068a0a5404781751f2e3dfa088c4c30146457a07ac7fd099103361c981c8812709240724077872a0e3c5ce81fb170501a626e84d91465018e124801e809b339c1c98cee805f17242e6402981ea003a000c0930052000401e84030af60dcc058905101663a5c0468091009200bc77140498c0a1b940e2828e805f126c0144001812600a42e6800120a60ad4001402d8d5212dc198810d07fa1be48a180b30dea3d840974001812600a401785cd0006012437e800103520ff48198b1101c200e401682a90b1900b60ce8dc304a900ae15782b50cee05da000c02901263774014802f0b9a012437e86f501261aa401680030c7a149c3ce83130dca1de492b81bf01ce0e24000875f0ed600ac32f4049805e222a023c03b1dc602ca017c02d0052024c03b801f08f20134066900903522d6c438402d801e054c01482f1012500a6017800f0fd6024c014803b005e3e32014c345012600a43ae874300d200bc0d2865f011e17a42a58f451e921bb42b28047009208740e18811005a1612024c02f0126085c01485e90f3617fc034800f0b2601240df80610996448400f829f074d012601481d301c900a60498069005e0d140d2808f0bd2070433c8063003e08740588f4507f601248ec86790dda044c01440498dda197c100826700531bb4024865f00520d142a586db0efe1e046d3876f02523ed409087e50d3a04442b9867b09321d0c2c49105035a081c144880c822715cc32f825304b63ee434e4063871207042a5865f0ad617a4014809300d200bc1a281a50e8e023c38080b11e8a019c07283d308e61e142dd85b506ae173403187bf0f060f3c4858182815b141c42182e880d300bc0a9800e80c7018c0e6848a805f152c00980ad012e0ac40348467005e024a056c013012602b40218179022621c4066801e82f3004c05680430126000c8048178815b004c04980ad033619bc33685bd0005066e0cd83450026119a0cdc0ad0026024c0668f2d1b2103360d49009226d004e009847708f202b604980cd015a03ee43890d50679033601e8d9701f500be81083448027024c07f854b0e02004c23a84e5228640cc04b80210bda00144b78149007209a2009c093003e00bc00983f70439004e017801f012e004c6cb821c805f024c06685c30689004e1a2854b01262044017875d002617320bcc895003d03368108092815b007c116821d003d024e06680ad0a9617740cd8179003e078c10180932542) (ReplayFast.packedGroup 6 0x3a5c048808d1dc611e402440178026377400b801300321b8436f86f5094606240fb913c8033005c00990210016004c3ce852709460c4c59087790dfa198c7648b11002600ac6e8401780260eec1fe84790dca411c1128ddd002e1bd40e2857d0945005e00983fd0016005c0518064802f004c005879d0a4e2c843bc88f4802701dc3eb80170106002c009853d00321c642c08afb036a02640b0890f061a041200cc01300ee1f5c28b8fe10ed1004e03b87d7010606d400580c100261c64724800900320c44273913100fe039403182ac802716046d582b501fe05dc010810f002604d2060cab300161da438c8dab056a3ff481f8fda80ef020c060811b01da17ec23a846b00ee15f407f8105228e0492076c11b0182020c2be800b165603b423c80a30c06436437085d310b61464093815f0102446a0afc10502da08a40a8c2dd04dd049e2be8df3024b3f9c15a819e81db046c06080830afa007c6cb811d0cce436407f800110a613cc1c980ec823b48241d0411b810615f407f810e81db15f486c860314e22172060c0c1010603b41d086fd1566047421d8d910235047615a86211b6e046e24b811a81ff01f488d40ed810615f40da83e70012006405283108183020c2be81b5001614f40689197021604142a09131006a446c7cc86930322131c26784d11656167c325823681070d243cf82950ca2002c53586f5108101de060819080cb00ec82988431641011e0058719038a0664176404585ae000201fd22d078e2062014c88908b6059a013c0470e8d002e296800b00ca009c0418501007e1f5c21e84ff021600a404b403f80ca14b400580450a563dc4013803f010606ec296806501f6011486a800b0a563dc4013803f0042075c072835b000500fe21e80010776007c07690d500ee05a2013c08300ca14ac29680451ee2002c8988027003e00fc076c001008e0e44192404797860814675403fa26210f40234027808a020c295852d1ee2002c280803f2012025c01084431c46009a01fc045226200042bb80650a5614b47b8800b0dd244dc0cf8203007e1bfc25d80ff14362f0c1ec8bc881070194295852d008a002c21e800f0162020c898922a8107003c08b801f016210f47b884e507760edc041837b10d61112032c52b0a5a011400585010e061c24032800f0162045c00f800f1ee210f41d090d901da19c482e85bd0876247c22240ed8742380c076411788c2115c50e4065808a1c0c0058065022e075c1d0843d2392042208bc0450e0601942be81079e7a0e82032c0450afa1c0c295852d1ee2002c280803b227a3cac0328107003e075c0a84065887a025c7b3843708850116005843d0a5a14040228295049e1c041a280b12066450c546808f003a04342f4803d0f4e00a41c885791d96007a022c703041d00a62218e0301a6019419a400b8016027c01482950a5614b40058029008a027c28286e90406047437f80a102023dc408b83dd11a20cd208bcf71022e152a08ec00b013e00a410186ff0a5614b47b886e90002081408bcd0101fe045c663825904f6067207fc2051a0233ac60d8265024e06741368cc68143003c05084068053002c04f870301fe00a408cc7650fbd03fe381800b013e14ac2968f710fbd00a60058703013e1f7c0058703008a027c2968ced00520b141d0402980161c0c022809f0a5a0e845c78cfd21b20e4c00f84790051011608c800b013e0c02005c52d008a002c07f8057008a002c07f81198e0633d207fc52d0162141407f88d080af107486a80568017011429680b1001604d4010404582320474295852d052a3dc45e18125012e0c04005851b02be0da44448167008a452400f87f508de1f34757821282bf17b444441258a56046408e830108f2002c2968218823b0464295852d0e062f8c1d087df058a3dc486c857d17ca2f7c23c801f072602945bb4119979e002c295852d0e061bfc14a8301179a3dc408c8483023a2f0c092815f00d22e4a0afcbc309ca3dac0348e2e824b139404181d91ed504763818bc8823314ac2968703052a3dc437f8bcd0c8a00845e48295178601a42918710801714ac296800b016217845e782e10e061bfc0ce829517922f347b88bc300d309b413d8bbd024a2e82005c00b0a5601a4381870906e6173417082d7033a046413d891f13d504666ee84a280d314b4034841d004a0d1410a8013033901a6295852d1ee2435419e81c90dfe07d402b8103002600040ce82d704f60d6424889ea80af10146784033820611e4334800106f2007c06681688017015c0da800b0e8200cc38482028017146c2958057004201a4005853f0fe638045e280210a5614b423c801f0232011451d917313d50466512917313cd011678f8d55023e1a0c022400b80ae0084005800512e900ce3a0803317c6196c206400b8042191434f8a431cfe002a02bc057179e14b4381858a80af025c295811900ae31ca08cc0970a5614b428d850511a23f8405b80d30232286c44189a514321844593811d144a007c450807f0241046604b85ed023226a46a48a268233025c2f691490fea1fe43e6881707c60f948db801f078a0e1403f88871142048202bd1490ff2205c3fa87cd0a5a146c0be83350bda0f8c1f28655003e0f142d08add12e10116295852d008a1c0c14a8f71097501163ef8f7104d500be52080571362))) (q (q (ReplayFast.packedGroup 6 0x15c1804099800a05ea028c01100a1025e15e85cc812b0fb41f5409186f20002046c67d0541022600282d2810f00148874085800a04f2041c005049902060028f2e80ff0014300407d800a0c6203dc0050c0901e60028b0880ef00143aa40718712021200fc3bf003d01b61dc801e80d311b400f406586c2007a031c079003d01862de801e80b7020400f40598b62007a026c5b7003d011e1d8801e808301c400f403f80f6007a01bc2e50001009e322848a8047122c3bd401980fa003a00bc2b10a95004e074800b8212003a002c013002e006414a8087002e00643eb800b000a363420740058026005c00c8295014a005c00c82950b02009c0028037004602840348bc8806f005c00c80131cca0a52011cbcd0cfe081468040198032023c00980051d31006600980170f1200141a28019016202ac0ed83cb0daa098200cc0170c720064009800500160ae401186dd05d5008e12f8019802e004c389800b0e2e1b843f183ce802f004c00b8119006e17540f78099001248246c68023002e06d4009800500161bd401f83670afa067c0d188430032131424485fb0c2a09c201fc3490371006604c800906ce067c0e78843003100de00b86510afa0294009402d808218d2015c66310e1008e00b8013226219443cf83490ae206d40058a6b1ea6071200bc013000a0f24009802b00b5004e009802d002e004c0028ddd10d9005e0098651000a003c03080bc8027013400b803f0026001400586dd02861c642fa83d5006e028c0c4857d02ae14ec00082ed02821394269837d23a2008a00bc03f00260004002800f008e4364279856d002e0164023803f0026436437d800b0afa180c2e986f51ece001423f8d3500c63d4446384250445016602c8047007e004c86c86fb001615f430185d3002e1bd47b3800500c611fc69a80df084a0542031c00507a90166023803f0026436400084f3000a15b40074047808e013600b801304bd011e005803f0fae011c04a8e490e323ffc00980631efe08aa023c03f000a022201fc005016200ec00b8013000a011c421804d0dea0ff40558f8d0582023401f80a30d562d62026c06500020de401d8005001e03bc7c684ae808f062400090531f4e36bc6628543008d005e002801723f6005c0098005001e002c02690d90e2e392404a9278809b005c0098005001e002c0a1927905a21c5200bc3a1067a44f401d8857031200140cc833d01620ff420185f5094a06142a7801f002e0eea009c059000a01b405891fb00da0164026800100160de400983430e3101b60268001004a0c140a740138e021b7c370801302d2144c0ed86d5019a007a032c00523f5018e14a800b0fae1da438c81ed0aaa2acc7db4059801601343eb8005001e016438c8e4900c302540754059809a0a54000827d05d90136002800f0bf6013443886630cce016c32880e92102019a026c5f70bf60004002800f00160624026805920a6053c7f38db705c20024030843d0cce2cac206819724f207c48408e49040e1c3c38a802102ce07cc341879480c336dc0194059809a17ec02c866700662acc7b8405b800a02c202cc5fb000a02c40c4800b00b20d2c026805b000a003c005811d074249e40d980951c9209d202dc189001601641a5804d0bee17ec002800f1b22016c1dd813f06fa2cac2cf83a11e9249e202dc04d000a003c00f80e500420184216404d831217dc00586631df2013489e810680b3153c34b812c809b17c433185b300b500ce1dd801f006601640268b8880b30e3c1ca8b8680670eec019801e80931d1c0948bc2806733bc5c5839119d100662be85d521b2026c32c81e4802f15dc0fb819e802715dc0b99136800b004c00b8049068a0014081800105da09ec009801700920014081800100b20d1401d80190c72002c176884316421bcc44980330dba097a019c019002e01241a28f71000a01640198012800b004c00b8049068a00ec00c80b3011a40cc380805700420014750801f02d60cd4229897480b3006400b80fb0025012600b801300322a3486a802d800200941764019802e004c0538019004a0124009805908ee025c23a801f002e0064012802d000200842d2902102d1016600b8019004a004c15a8410809309f40c5402d802e00640128013020601f420840198026029c00b8701001600b472480190e2e048403682ed000500b6009801700160d141418db70e3204e417681030001006600980a90016123400b80a703163ff43cd80b50e16392409080170026002c38b8019029e14dc03e80028033002c00b80130e2e01f41768058802f004c00c80a707ce00640098017005736a418940198026005c01880b31d2e36a4005879d0a4e356c37a84a2802f004c00c8ddd002d006643d9050802f004c00b88e9003200ac2fd80b3007621c43318667036100ae009801711d2007c01583fd030a005c00f809700560c4c01085a5002602a400583fd015a414c2fe88e90dfa00b413d8021000a31744b99021183100ae04b8019002e000400980b30dca00ec00f802124ae169462d401980260024053801901c2004c05380191dc6023404580910016414c2be884321ae2cac0888d9c80333b8c00980a7002e23a400f800b0bee199c010814719da001434a801912e60d4c19a40198026023404588d0802f004c00b840306e600f42bd90510166) (ReplayFast.packedGroup 6 0x1563a08014809b19a400a404b8cce0052024c6610029011e32e80148077196400a40338c4a0052012c1bf066e05fc096401b822a0002004c00901a1004600883f507f2009434a801100360124019803b00aa011a01dc005005e00cc01b8011003615f418d803b0cce02140438776807700441fa801b0092081c00083d324f20e8403290810cca1c3a019c0110eca004400d87df0cce0262012c011000a00bc00d812106ce067430e87df0baa199c04087610d120082008c01b052a038c73280e300360014101802f009210f40008075012a013400a80730086198473a840f0a520a5489882ad0f1201f42a58005005e01d402687d703c206d4103802501ba00ec00881e700e206fc0e7855705ea012c46880328097158c002802f02fe159433c87431466012c2d68ded035500ee0f7801d0a8a01bc88d4025852a04ac8d18d89097628cc0bf8368803700041fe801b011e2fe405581210076009200dc3fd0002187401d801b0156024404580ef10d1006e1fe8789003501362f580f08093038c02680350091013630e8bf924120a52024c01b0132000408a81410092047410140498cce2b7c3eb401b800202ac60e801a80030014000404781fa019a000c001018e01f4445403380ea1b4c0b3834f1e12439a00bc0350039002e02780a520720072000c0470002005c04d80430016102c45d804902ca00ca005c8590742080c0268a5d0015013600c913102bd011e00b809880270d941054001802e026c00080430816004c3288a5d019d004e00080170086102c2f985f90136004c1d088bb00c6032c02d8632802729740a78fa8800300140178017013600540008013008e071c05d82e5028e2f2c67c81f904c604cc65040478136005c000801300f2381404185cf021a194405081ec8027005c20582950fae046c6c88e03029d000600a8005005e17ac000840b0fae0c042a580470026380c172807e80030054002802f0ae201dc04280bb0ca244c40008037028e21845e54017802e02740518061009a442c01581348147027400b8005005e026c00a85eb014633c403b80bb0225028e04e809b002a0424002802f0bd6005c051807f0c8201dc17b8c9e82130014017803705ca016c0844113800a00bc31a8cf305ca051a04ec09d00fa18d204ec017013a044c06691310056006409a4113983a038a04ec015000a00bc2f58017013a0b942a5857100f2433204ec13f0029005e04e8015000a00bc2f58017026e100c0898cf6826f005c03e81fc813b010c0198019013a00ca00bc0170086032c02d809d82be01f40014017802e100c0648032802f005403e80168137055c04d809d01c6307404c80bd026e059600c907a82af008404e807d01c605940ab801901c9059604e80cf0032000c0afc67320f621c20abc005002a122c91a406d817e0324036409d82ae015489880e280ff059c22f80bb013901562b8802b00fe021402a415782ae057c01281dd0241057e0ec815782ae44dc09ac02505da04d20abc40b1b220a52024c25d00920e3c3c94065810a0e82031c06300ca064a0aac383015210d202cc05900290546781801c829f016c0054147911e18441094145844e05fc44840fd81fa194200dc01b001200440a481148287013c068413f88be059a034c069002904f60b38cdf19ca1184227865d0176084a09dcd4d20ce1f5a092c5df024904c62328166801b006c00690fd0369035e0a080d7017e04ec752815b026243f40c081048277050406b803f008243f4213812f003a15d40ac413986ca25d209ac00310e104ce2be8084825b26ac0d389d88253029c066412780c20052092ce0308650316062801482372d5433680148233014c0348fae8223014c09d410fa2fe0082086c3c701a9042e058918081c302c4070832f1e4501d64f6810b00e9008e06c8022821705fc10841098006173203ac07501c5032e0658192820f032c00a41038d62147c72d8e7d023e03a207fc6290029038e03e800080eb084408180ff136e006407280c900d601d402f89ed01c627340a28155004216ac08389e9088e3b8430b87c713d620ac731868324f5041e439810712d23d2c0754107814e04ba081c9ed13ce0324035807510e6136c28f84530a7e1fcc3e7821101c627340a2817d12d204bc05b80a71e6227a207fc0ff042104060358075028202c409740ff90e627b407189cd257205140358075048604bc052801c81d302fc064815a81c701f401089ed02fe1acc3cb80e310e6138c0a0828913da001401780e901c2267c076801902b60ad47818133136e3d9421e80cd014a02b400e40ed85120394585818e81d300bc4f684dd05e627d40748ef71df614148f9819c81c727b495c80e3004103a60a08f0502de02c411e40e381c603a4075c005005d03a64f689eb09aa1a1c52b40e1865e0382073c0c90199038e144825105ea27b40a0817f01c302c40ba4015802a14e443a40d580a610d2038c0e700e1034e073847c8157039c05540d181ce038a007c10f001d033e085800e819b0434007406380c6003a065c187001d016e02d800e819306ec00740c788ee003a062c471001d0306080800e816b040c00740b381aa003a058c0d1001d02b6065800e8153033c00740a781a6003a052c0c5001d028e053800e80d701ac007407580ea003a050c0c9001d026e063800e80af)) (q (ReplayFast.packedGroup 6 0xad4092850d078603949118337041a0a345a482be801f000401682770042059c26e88890006002c014909b0fee1fc49598711056a072a006c001005a09dc010816709ba2224001800b0052426c3fb87f125661c4435987f30f9e1e6405c8213101612cc15a833704a20a4a005c003022a00340a0800a801b0cbc001816302c20004006805d01c602f4028801680170cbc0b84009822a000e0008009001e007c001800b00aa008401782ff1e9614844b784dd00be032400c83d108a603943fb85ab1d9e38c47b4400b8b9a01640044003801201d400182d901d5000e2e6800100ea003c00d801f0a76002402a802f05b2002c3958731000606d400881590182013c052816d006a019409d801d091a146429780c920221644271836f13f9004600f8075001e0154004802f05b2000c0da80cf00961e2400a40038032000a005c00100ea00240078055005e0b6400f800b21da00c412b844b031a400c10488668017007c00781b5002200d4005825680230a5432885d50076241407081ec801f003c09c8001001e28745218011016e002405380b1145226ac1e283070c26043c42487d3032a3cc421e8109008100460078a43001e0024008830b0026460403a901513b1007e0128008802700040048891002628a41858a1d1356001401786d12036041c08480ce8027031401580cf0062052c01b816f0a2a0552008c139001f000400883350002003c008801f143228940a0801302ea01d417a86d90072042c35d89a480730004008800f028201d4441800903d60404022400f8002004400f8a19144a220c00480b7007a029405880ad134a0c1c309810f108a212442587db0fa61fec0a08043001e164407484470d59003e00081411f2a286c87584d5020e0324074800f023e00e424a801d06a204ac03b81270535010e00081411106002403a80430b22286c15580210d4e1c42021c0e92316008201ec0010022086a00fc0010022007c0538334803f031400880cf019a00c400f4037829604ba00fc00111060cd400ac06b02910046004851f002a0044062801f019a05f44be80130032114c072917b0041007e00a8009252e002400a8011016603140db8f0d003e0f443f98e01006d007e00080a90142014c06480bf00da003c00f803d02a2308201bc02100120ecc0754011802a0044004817d12e10056008851f00120054058918100ea00dc518801313aa1b6422984db16e500de0588ab5018a00ac07f80cf006244246ca4015806e005406280a7005600c402183d10fe638040a088d100d605d428a814905ea10dc451860b021d010e0538012802b00dc008888714620054009808b015a050407480390b220074513812b0e22040c01040158022269c5188453002900de008851f006e029c4d38a3100ea010c22980f48087041c020c0c9001d00de00880cf018a28c406780c5134e10f400ac51f01ea01d2008c4410a3e004405b8041020e0324007809f002a14fc26e8020802b0104220851f0fe61fd43e787cd10160f841ba835100d9004622083c50826147c004801309b60f441bb87f30fea1fdc3e78e010f9a1fc4767841b002a010c1f083e506a20d4c2f18037016a015c023814111a205d403a815d00c200bc3f087d100421a0c02691731dce28ec4f08e41065200444d940618da60b643508d1480af05f400440478002022201bc4db006d010e00983d10fee3b3c26d8441013e00de082805f0032024c756401589b6033c04f80428027041c07340098002059c00980150426222428f8009013e008426e92070fe61fd43e787cd07c20d4401b8043019201b406683750bcd00de00480b501c5004e0098227006e0504053802b003604040f5404387a21fdc76787f50f9a1fcc3e784530a3e0f140208f7907ca02dc30585e3019a108c08d400980022224002802f02ce002408387d500e9002600081671112003c0048453019101061598f30806f00840098075029a00b40f9810b111e059c00088890a3e13bc00a8453014e05bc28a843d01a900b600080130ef646640398167009200ec00a805680570314094401580020052012c005006e00ba00dc0a700cd0056444844104250046388821d11020b5402a82130c2607ca004c001000a00b412e83df0601001e00380088003006c0088061008600540c980c30082000401f8145022a052460e840b0c66194418a8a5c803703ac0308043002a00440fe82df00e90056015802500c2006c002802f000201d407c801505b2000c2f0402b804a038c00080f901e62f3c60e8bfc804b001401280af002233d2012c00100c20454012877b008e4662012c0e303aa00040308011028a045400d80e5004a3e6401a802b1e8d00960088001004a31da030c06100020014008816708ca009c67a4061800a009c2e68059800a157a00dc1dd000a00bc2d0801100020ad4157819d00421a24362882d0ff6006c0938f3902ce0b8c0a9401b8042001401785a100de0b8c13b81671c5a04c4000401582ce006c00081410a7a0014008844f08c2084c02c807b00a602fc03080bb015e0b742b48b65002a025c04684d280fb05fc4d54015827a005203dc111002901e608c801480ef032c00a407381b20052021c043002901c6322809880df1914445406782460052015c02b00290196139801480c7191403d406186fe005202dce7f0029) (q (ReplayFast.packedGroup 4 0xd9428f820b001a01d475d830f108a212482587d3094e12a43f3880b02ba02dc46840038016001c002888f05ba0004003800b03e6004410986131112000c72584ab02cd0016000800b044e00241cc814d0022003c002800302ce034c01f83af01ae02fc0ad83690e22047c0f4401180ea00040058011111e003c44481670a3e001c07a81f2802300840008007001607cc35880ff001e0014034888902ce0f443fb87f10a3e136c004807501be412c1798eb31db20392007c001001600a4001400d8db201d2002c00719ea0014057400b802a001c0028317015e1732003c0210002002c004807502820034001800f065a016c01191990ef605d46f5802f0092001c0a190fd05b203da007c001001a000c0088013022e034c0bf800f00aa33d2009c005002500560bf800280270034001817f001a002c0048075005e0b6405f814101b627644d58711056a03b2008c00b001201d40a0800d0a76000c0198067002202fc034805300f204942868515000a0a642698f05005e1cbc16c87b700f900460068003000a05fc007c00b00ea003400180db13b226ac38882b51c8a0392006c005005e0004007802d04ee0024010816709ba2224001800b0052426c3fb87f125661c443f987990a3e14c4447853b00ea02fc006825100d2014c019806700f2) (ReplayFast.packedGroup 1 0x7586e9000e0014001800101f5000e0388002800f00040318002800b009c001c0010016222400381f30022084c00182770d6a0f14007853502ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32129 : (runProg 6 (evenMask 217) (s32129,get4 s32129 0) p32129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6377 := (m.poolC false [18, 39] [40] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 63] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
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
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h24 h64 h76 h78 h88 h92 h93 h112 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32129 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3767,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1113 22),(R (R Z5153 u14 14) u78 78),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1987,Z7137,Z1987,Z1987⟩,(R Z2782 u86 86)⟩,⟨⟨Z186,(R (R Z4156 u14 14) u78 78),Z186,Z186⟩,⟨Z1350,Z5276,Z1350,Z1350⟩,⟨(R Z2100 u112 112),Z7514,(R Z2100 u112 112),(R Z2100 u112 112)⟩,Z2942⟩,⟨⟨Z386,Z4628,Z386,Z386⟩,⟨Z1578,(R (R Z5714 u93 93) u124 124),Z1578,Z1578⟩,⟨(R u109 Z2315 109),(R (R Z7683 u24 24) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3197⟩,⟨⟨(R u16 (R (R Z798 u12 12) u14 14) 16),(R (R Z5075 u14 14) u78 78),(R u16 (R (R Z798 u12 12) u14 14) 16),(R u16 (R (R Z798 u12 12) u14 14) 16)⟩,⟨(R u107 Z1827 107),Z6809,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2557 113),Z3493⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1185,(R (R (R Z5169 u14 14) u78 78) u124 124),Z1185,Z1185⟩,⟨Z2021,Z7246,Z2021,Z2021⟩,Z2819⟩,⟨⟨(R u22 Z263 22),(R (R Z4184 u14 14) u78 78),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1399,Z5346,Z1399,Z1399⟩,⟨Z2204,(R (R Z7575 u24 24) u88 88),Z2204,Z2204⟩,Z2992⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4712 u124 124),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1605,Z5770,Z1605,Z1605⟩,⟨(R u45 Z2332 45),(R Z7775 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z933,(R (R Z5105 u14 14) u78 78),Z933,Z933⟩,⟨Z1864,(R (R Z6905 u24 24) u88 88),Z1864,Z1864⟩,Z2628,Z3589⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1266,(R (R (R Z5185 u14 14) u78 78) u112 112),Z1266,Z1266⟩,⟨Z2051,(R (R Z7427 u24 24) u88 88),Z2051,Z2051⟩,Z2838⟩,⟨⟨Z324,Z4300,Z324,Z324⟩,⟨Z1473,Z5531,Z1473,Z1473⟩,⟨(R u107 Z2230 107),(R (R Z7634 u24 24) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R (R Z4765 u14 14) u78 78) u124 124),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u92 Z1652 92),(R (R Z6186 u24 24) u88 88),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u49 Z2505 49),Z7818,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3292⟩,⟨⟨Z992,(R (R Z5121 u14 14) u78 78),Z992,Z992⟩,⟨Z1889,(R (R Z6974 u24 24) u88 88),Z1889,Z1889⟩,(R Z2676 u124 124),Z3641⟩⟩,⟨⟨⟨Z160,(R (R Z4124 u14 14) u78 78),Z160,Z160⟩,⟨Z1324,Z5223,Z1324,Z1324⟩,⟨Z2067,Z7472,Z2067,Z2067⟩,Z2874⟩,⟨⟨Z348,(R Z4532 u93 93),Z348,Z348⟩,⟨(R u22 Z1530 22),Z5608,(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u107 Z2270 107),(R (R Z7663 u24 24) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u109 Z657 109),(R (R Z5057 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1770,(R (R Z6484 u24 24) u88 88),Z1770,Z1770⟩,(R u113 Z2521 113),Z3357⟩,⟨⟨Z1042,(R (R Z5137 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1965,Z7023,Z1965,Z1965⟩,Z2731,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1159,(R (R Z5157 u14 14) u78 78),Z1159,Z1159⟩,⟨Z1991,Z7191,Z1991,Z1991⟩,(R Z2786 u86 86)⟩,⟨⟨(R u1 Z206 1),(R (R Z4164 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1360,Z5301,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7537,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2959⟩,⟨⟨(R Z402 u88 88),Z4644,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1582,(R Z5721 u93 93),Z1582,Z1582⟩,⟨(R u109 Z2320 109),Z7697,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3201⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5079 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,(R (R Z6823 u24 24) u88 88),Z1837,Z1837⟩,(R u49 Z2588 49),Z3506⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1189,(R (R (R Z5173 u14 14) u78 78) u112 112),Z1189,Z1189⟩,⟨Z2032,(R Z7292 u64 64),Z2032,Z2032⟩,Z2823⟩,⟨⟨Z286,Z4224,Z286,Z286⟩,⟨(R u92 Z1441 92),Z5362,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u43 Z2212 43),Z7597,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2996 u124 124)⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R Z4752 u14 14) u78 78),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1615,(R Z5787 u124 124),Z1615,Z1615⟩,⟨(R u109 Z2360 109),Z7782,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3239⟩,⟨⟨Z953,(R (R Z5109 u14 14) u78 78),Z953,Z953⟩,⟨Z1873,Z6937,Z1873,Z1873⟩,Z2647,Z3613⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1301 u93 93),(R (R Z5189 u14 14) u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2055,(R (R Z7431 u24 24) u88 88),Z2055,Z2055⟩,Z2843⟩,⟨⟨Z330,Z4422,Z330,Z330⟩,⟨Z1488,(R Z5541 u93 93),Z1488,Z1488⟩,⟨(R u107 Z2235 107),(R (R Z7640 u24 24) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3076 u28 28)⟩,⟨⟨(R u107 Z554 107),Z4790,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6377,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2509 113),Z7834,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨(R (R Z1011 u24 24) u28 28),(R (R Z5125 u14 14) u78 78),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨(R u109 Z1924 109),(R (R Z6978 u24 24) u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2681,Z3658⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4136 u14 14) u78 78),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1329 u28 28),Z5240,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2078,(R Z7485 u64 64),Z2078,Z2078⟩,Z2883⟩,⟨⟨Z354,Z4576,Z354,Z354⟩,⟨Z1558,(R Z5647 u124 124),Z1558,Z1558⟩,⟨(R u45 Z2299 45),(R (R Z7668 u24 24) u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3158⟩,⟨⟨(R u16 Z729 16),(R (R (R Z5062 u14 14) u78 78) u93 93),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1775,Z6501,Z1775,Z1775⟩,(R u49 Z2528 49),Z3412⟩,⟨⟨(R (R Z1089 u86 86) u93 93),(R (R (R Z5141 u14 14) u78 78) u93 93),(R (R Z1089 u86 86) u93 93),(R (R Z1089 u86 86) u93 93)⟩,⟨Z1970,(R Z7033 u64 64),Z1970,Z1970⟩,Z2748,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3825,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1163,(R (R Z5161 u14 14) u78 78),Z1163,Z1163⟩,⟨Z1995,(R (R Z7215 u24 24) u88 88),Z1995,Z1995⟩,Z2797⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4170 u14 14) u78 78) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1383 u28 28),Z5328,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2175,Z7552,Z2175,Z2175⟩,Z2965⟩,⟨⟨Z406,Z4678,Z406,Z406⟩,⟨Z1586,(R (R Z5746 u93 93) u112 112),Z1586,Z1586⟩,⟨(R u109 Z2324 109),Z7703,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3205⟩,⟨⟨Z883,(R (R (R Z5083 u14 14) u78 78) u112 112),Z883,Z883⟩,⟨Z1850,Z6830,Z1850,Z1850⟩,(R u113 Z2604 113),Z3540⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1194,(R (R Z5177 u14 14) u78 78),Z1194,Z1194⟩,⟨Z2041,(R (R Z7411 u24 24) u88 88),Z2041,Z2041⟩,Z2830⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4244 u124 124),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u92 Z1450 92),Z5376,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u43 Z2222 43),(R Z7604 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u76 Z499 76),(R (R (R Z4757 u14 14) u78 78) u93 93),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1619 u93 93),(R Z5807 u112 112),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7790 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3246⟩,⟨⟨Z968,(R (R Z5113 u14 14) u78 78),Z968,Z968⟩,⟨Z1879,(R (R Z6947 u24 24) u88 88),Z1879,Z1879⟩,Z2660,Z3617⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z3980 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1306 u93 93),Z5194,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2059,Z7442,Z2059,Z2059⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z334,(R Z4460 u124 124),Z334,Z334⟩,⟨Z1492,Z5550,Z1492,Z1492⟩,⟨(R u107 Z2240 107),(R (R Z7653 u24 24) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z4863 u112 112),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1731,(R (R Z6458 u24 24) u88 88),Z1731,Z1731⟩,⟨(R u113 Z2513 113),(R Z7845 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R (R Z3315 u112 112) u124 124)⟩,⟨⟨(R u92 Z1023 92),(R (R Z5129 u14 14) u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1939,Z6988,Z1939,Z1939⟩,(R u113 Z2712 113),Z3683⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R Z4144 u14 14) u78 78),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1341,Z5248,Z1341,Z1341⟩,⟨Z2085,Z7493,Z2085,Z2085⟩,(R Z2891 u88 88)⟩,⟨⟨Z360,Z4600,Z360,Z360⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),Z5664,(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u45 Z2307 45),(R (R Z7674 u24 24) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z773 u80 80),(R (R Z5066 u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1781,(R Z6700 u64 64),Z1781,Z1781⟩,(R u113 Z2549 113),Z3418⟩,⟨⟨(R Z1094 u93 93),(R (R (R (R Z5145 u14 14) u78 78) u93 93) u124 124),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1976,(R (R Z7095 u24 24) u88 88),Z1976,Z1976⟩,Z2762,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1168,(R (R Z5165 u14 14) u78 78),Z1168,Z1168⟩,⟨Z2012,(R (R Z7233 u24 24) u88 88),Z2012,Z2012⟩,Z2813⟩,⟨⟨(R u65 Z237 65),(R (R Z4176 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 Z1391 92),Z5339,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2199,(R (R Z7571 u24 24) u88 88),Z2199,Z2199⟩,Z2982⟩,⟨⟨(R u65 Z446 65),Z4692,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1590,(R Z5756 u112 112),Z1590,Z1590⟩,⟨(R u109 Z2328 109),(R Z7711 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3209⟩,⟨⟨Z924,(R (R Z5087 u14 14) u78 78),Z924,Z924⟩,⟨Z1859,Z6851,Z1859,Z1859⟩,(R u113 Z2614 113),Z3572⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1198 u88 88),(R (R Z5181 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2047,(R Z7422 u64 64),Z2047,Z2047⟩,Z2834⟩,⟨⟨Z310,Z4262,Z310,Z310⟩,⟨(R (R u92 Z1461 92) u124 124),Z5384,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨(R u107 Z2226 107),Z7619,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z510 u78 78),(R (R Z4761 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1624 u93 93),(R (R Z5984 u24 24) u88 88),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7803,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3260⟩,⟨⟨Z985,(R (R Z5117 u14 14) u78 78),Z985,Z985⟩,⟨Z1885,Z6965,Z1885,Z1885⟩,Z2667,Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4036,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1314,(R Z5203 u112 112),Z1314,Z1314⟩,⟨Z2063,Z7456,Z2063,Z2063⟩,Z2868⟩,⟨⟨Z341,Z4484,Z341,Z341⟩,⟨Z1523,Z5591,Z1523,Z1523⟩,⟨(R u43 Z2245 43),(R (R Z7657 u24 24) u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4872,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨Z1755,(R (R Z6470 u24 24) u88 88),Z1755,Z1755⟩,⟨(R u113 Z2517 113),(R Z7852 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3326⟩,⟨⟨(R u92 Z1030 92),(R (R (R Z5133 u14 14) u78 78) u112 112),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1955,Z7004,Z1955,Z1955⟩,(R u113 Z2719 113),Z3707⟩⟩,⟨⟨⟨Z180,(R (R Z4150 u14 14) u78 78),Z180,Z180⟩,⟨(R u92 Z1346 92),(R (R Z5263 u93 93) u112 112),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2094,(R (R Z7507 u24 24) u88 88),Z2094,Z2094⟩,(R u113 Z2924 113)⟩,⟨⟨(R u16 Z368 16),Z4616,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1574,Z5671,Z1574,Z1574⟩,⟨(R u45 Z2311 45),(R (R Z7679 u24 24) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3191⟩,⟨⟨(R u16 Z785 16),(R (R (R Z5070 u14 14) u78 78) u124 124),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u43 Z1792 43),(R (R Z6736 u24 24) u88 88),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2553 113),Z3465⟩,⟨⟨(R u22 Z1103 22),(R (R Z5149 u14 14) u78 78),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1983,(R (R Z7113 u24 24) u88 88),Z1983,Z1983⟩,Z2772,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3773,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u22 Z1114 22),(R (R (R Z5154 u14 14) u78 78) u124 124),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1988,(R Z7144 u64 64),Z1988,Z1988⟩,(R Z2783 u86 86)⟩,⟨⟨(R u76 Z187 76),(R (R Z4158 u14 14) u78 78),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1351,Z5281,Z1351,Z1351⟩,⟨(R Z2101 u112 112),(R Z7521 u64 64),(R Z2101 u112 112),(R Z2101 u112 112)⟩,Z2946⟩,⟨⟨Z392,(R Z4632 u112 112),Z392,Z392⟩,⟨Z1579,(R Z5716 u93 93),Z1579,Z1579⟩,⟨(R u109 Z2316 109),(R (R (R Z7684 u24 24) u64 64) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3198⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5076 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1828 107),Z6811,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2558 113),Z3495⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1186,(R (R Z5170 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2022,Z7263,Z2022,Z2022⟩,Z2820⟩,⟨⟨(R u22 Z266 22),(R (R Z4186 u14 14) u78 78),(R u22 Z266 22),(R u22 Z266 22)⟩,⟨Z1404,Z5348,Z1404,Z1404⟩,⟨Z2205,(R (R Z7576 u24 24) u88 88),Z2205,Z2205⟩,(R Z2993 u124 124)⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4716,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1606,(R Z5771 u124 124),Z1606,Z1606⟩,⟨(R u45 Z2334 45),Z7776,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z934 u86 86),(R (R Z5106 u14 14) u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1866,(R Z6916 u64 64),Z1866,Z1866⟩,Z2633,Z3591⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1283,(R (R (R Z5186 u14 14) u78 78) u112 112),Z1283,Z1283⟩,⟨Z2052,(R (R Z7428 u24 24) u88 88),Z2052,Z2052⟩,Z2839⟩,⟨⟨Z325,Z4308,Z325,Z325⟩,⟨Z1477,(R Z5532 u93 93),Z1477,Z1477⟩,⟨(R u107 Z2232 107),(R (R Z7635 u24 24) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z4766 u14 14) u78 78),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u92 Z1658 92),(R (R Z6302 u24 24) u88 88),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u113 Z2506 113),(R Z7822 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3294⟩,⟨⟨Z993,(R (R (R Z5122 u14 14) u78 78) u112 112),Z993,Z993⟩,⟨Z1890,(R (R Z6975 u24 24) u88 88),Z1890,Z1890⟩,(R Z2678 u124 124),Z3652⟩⟩,⟨⟨⟨Z164,(R (R Z4126 u14 14) u78 78),Z164,Z164⟩,⟨Z1325,(R Z5224 u93 93),Z1325,Z1325⟩,⟨Z2068,Z7474,Z2068,Z2068⟩,Z2877⟩,⟨⟨Z349,(R (R Z4544 u93 93) u124 124),Z349,Z349⟩,⟨Z1532,Z5621,Z1532,Z1532⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z7664 u24 24) u88 88),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u109 Z659 109),(R (R Z5059 u14 14) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1771,(R (R Z6486 u24 24) u88 88),Z1771,Z1771⟩,(R u49 Z2523 49),Z3359⟩,⟨⟨(R u22 Z1044 22),(R (R (R Z5138 u14 14) u78 78) u93 93),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1966,(R Z7026 u64 64),Z1966,Z1966⟩,Z2734,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3820,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1160,(R (R Z5158 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1992,Z7193,Z1992,Z1992⟩,Z2787⟩,⟨⟨(R u65 Z221 65),(R (R Z4166 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1371,(R Z5306 u112 112),Z1371,Z1371⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7538 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2960⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4648,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1583,(R (R Z5733 u93 93) u112 112),Z1583,Z1583⟩,⟨(R u109 Z2321 109),Z7699,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3202⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5080 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1838,(R (R Z6824 u24 24) u88 88),Z1838,Z1838⟩,(R u49 Z2591 49),Z3512⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3862,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1190,(R (R Z5174 u14 14) u78 78),Z1190,Z1190⟩,⟨Z2034,Z7398,Z2034,Z2034⟩,Z2827⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4232,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u92 (R u76 Z1442 76) 92),(R Z5363 u93 93),(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u43 Z2213 43),Z7599,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2997⟩,⟨⟨(R u76 Z488 76),(R (R Z4754 u14 14) u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1616,(R Z5791 u112 112),Z1616,Z1616⟩,⟨(R u109 Z2361 109),Z7783,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3241⟩,⟨⟨Z959,(R (R (R Z5110 u14 14) u78 78) u112 112),Z959,Z959⟩,⟨Z1875,Z6940,Z1875,Z1875⟩,Z2648,Z3614⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1302 u93 93),(R (R (R Z5190 u14 14) u78 78) u124 124),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2056,(R (R Z7432 u24 24) u88 88),Z2056,Z2056⟩,Z2846⟩,⟨⟨Z331,(R Z4426 u93 93),Z331,Z331⟩,⟨Z1489,Z5542,Z1489,Z1489⟩,⟨(R u107 Z2237 107),(R (R Z7641 u24 24) u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u107 Z556 107),(R Z4794 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6402 u24 24) u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),(R Z7836 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3312 u124 124)⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R (R Z5126 u14 14) u78 78),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨(R u109 Z1925 109),(R (R Z6979 u24 24) u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u49 Z2682 49),Z3671⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4138 u14 14) u78 78),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1330 u28 28),(R Z5242 u112 112),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2079,(R Z7488 u64 64),Z2079,Z2079⟩,(R Z2888 u88 88)⟩,⟨⟨(R u16 Z355 16),Z4584,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R Z5653 u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u45 Z2300 45),(R (R Z7669 u24 24) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3176⟩,⟨⟨Z750,(R (R Z5063 u14 14) u78 78),Z750,Z750⟩,⟨Z1778,(R Z6529 u64 64),Z1778,Z1778⟩,(R u49 Z2529 49),Z3413⟩,⟨⟨(R (R Z1090 u86 86) u93 93),(R (R (R Z5142 u14 14) u78 78) u93 93),(R (R Z1090 u86 86) u93 93),(R (R Z1090 u86 86) u93 93)⟩,⟨Z1972,(R Z7036 u64 64),Z1972,Z1972⟩,(R u22 Z2749 22),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1164,(R (R (R Z5162 u14 14) u78 78) u124 124),Z1164,Z1164⟩,⟨Z1996,(R Z7226 u64 64),Z1996,Z1996⟩,Z2807⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4171 u14 14) u78 78) u112 112),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1385 u28 28),(R Z5329 u93 93),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2176,(R (R Z7567 u24 24) u88 88),Z2176,Z2176⟩,Z2971⟩,⟨⟨(R u1 Z414 1),Z4680,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1587,Z5753,Z1587,Z1587⟩,⟨(R u109 Z2325 109),(R Z7704 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3206⟩,⟨⟨(R u22 Z894 22),(R (R Z5084 u14 14) u78 78),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1853,Z6848,Z1853,Z1853⟩,(R u113 Z2605 113),Z3542⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1195 u88 88),(R (R (R Z5178 u14 14) u78 78) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2043,Z7414,Z2043,Z2043⟩,Z2831⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4246,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u92 (R u76 Z1451 76) 92),(R Z5377 u112 112),(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u43 Z2223 43),(R Z7611 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u76 Z500 76),(R (R Z4758 u14 14) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1620 u93 93),(R Z5828 u112 112),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7793 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3252⟩,⟨⟨Z969,(R (R Z5114 u14 14) u78 78),Z969,Z969⟩,⟨Z1880,(R (R Z6959 u24 24) u88 88),Z1880,Z1880⟩,Z2661,Z3618⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3984,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1307,Z5195,Z1307,Z1307⟩,⟨Z2060,(R Z7443 u64 64),Z2060,Z2060⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z335,Z4464,Z335,Z335⟩,⟨Z1519,(R Z5567 u112 112),Z1519,Z1519⟩,⟨(R u107 Z2241 107),(R (R Z7654 u24 24) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z4864,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1742,(R (R Z6460 u24 24) u88 88),Z1742,Z1742⟩,⟨(R u113 Z2514 113),(R Z7847 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨(R u92 Z1024 92),(R (R Z5130 u14 14) u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1943,Z7001,Z1943,Z1943⟩,(R u113 Z2713 113),Z3684⟩⟩,⟨⟨⟨Z177,(R (R (R Z4146 u14 14) u78 78) u93 93),Z177,Z177⟩,⟨Z1342,(R Z5253 u112 112),Z1342,Z1342⟩,⟨Z2087,(R Z7500 u64 64),Z2087,Z2087⟩,(R Z2892 u88 88)⟩,⟨⟨(R u16 Z362 16),(R Z4604 u112 112),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),Z5666,(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u45 Z2308 45),(R (R Z7675 u24 24) u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3185⟩,⟨⟨(R Z774 u80 80),(R (R Z5067 u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1782,(R Z6712 u64 64),Z1782,Z1782⟩,(R u113 Z2550 113),Z3460⟩,⟨⟨(R u22 Z1100 22),(R (R (R Z5146 u14 14) u78 78) u93 93),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1979,Z7098,Z1979,Z1979⟩,Z2763,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3831,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1169 u24 24),(R (R Z5166 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2017,(R (R Z7234 u24 24) u88 88),Z2017,Z2017⟩,Z2815⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4178 u14 14) u78 78) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 Z1393 92),Z5340,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2201,(R (R Z7572 u24 24) u88 88),Z2201,Z2201⟩,Z2989⟩,⟨⟨(R u65 Z449 65),(R Z4696 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1591,Z5757,Z1591,Z1591⟩,⟨Z2329,(R Z7726 u64 64),Z2329,Z2329⟩,Z3210⟩,⟨⟨(R Z930 u86 86),(R (R Z5102 u14 14) u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1861,(R Z6855 u64 64),Z1861,Z1861⟩,(R u113 Z2616 113),Z3574⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1199 u88 88),(R (R Z5182 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2048,(R (R Z7423 u24 24) u88 88),Z2048,Z2048⟩,Z2835⟩,⟨⟨Z315,Z4274,Z315,Z315⟩,⟨Z1468,(R Z5385 u112 112),Z1468,Z1468⟩,⟨(R u107 Z2227 107),(R Z7626 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z512,(R (R Z4762 u14 14) u78 78),Z512,Z512⟩,⟨Z1625,(R (R Z6054 u24 24) u88 88),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7810,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3261⟩,⟨⟨Z986,(R (R Z5118 u14 14) u78 78),Z986,Z986⟩,⟨Z1886,Z6967,Z1886,Z1886⟩,Z2670,Z3633⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4040 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1315,Z5204,Z1315,Z1315⟩,⟨Z2064,Z7457,Z2064,Z2064⟩,Z2869⟩,⟨⟨Z343,Z4492,Z343,Z343⟩,⟨(R u22 Z1524 22),(R Z5593 u112 112),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u43 Z2247 43),(R (R Z7658 u24 24) u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u45 Z3125 45)⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4878 u112 112),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1756,(R (R Z6476 u24 24) u88 88),Z1756,Z1756⟩,(R u113 Z2518 113),Z3337⟩,⟨⟨Z1031,(R (R Z5134 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1959,Z7005,Z1959,Z1959⟩,(R u113 Z2720 113),Z3708⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4151 u14 14) u78 78),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u92 Z1347 92),(R Z5267 u93 93),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R Z2096 u112 112),(R (R Z7508 u24 24) u88 88),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u16 Z371 16),Z4620,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1575,(R Z5701 u112 112),Z1575,Z1575⟩,⟨(R u45 Z2312 45),(R (R Z7680 u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3193⟩,⟨⟨(R u16 Z786 16),(R (R Z5071 u14 14) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u107 Z1815 107),(R (R Z6781 u24 24) u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2554 113),Z3467⟩,⟨⟨(R u22 Z1104 22),(R (R Z5150 u14 14) u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1984,(R (R Z7114 u24 24) u88 88),Z1984,Z1984⟩,Z2774,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3794,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1115 22),(R (R Z5155 u14 14) u78 78),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1989,Z7158,Z1989,Z1989⟩,(R Z2784 u86 86)⟩,⟨⟨Z190,(R (R Z4160 u14 14) u78 78),Z190,Z190⟩,⟨Z1353,(R Z5282 u124 124),Z1353,Z1353⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7531,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2949⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4636,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1580,(R Z5718 u93 93),Z1580,Z1580⟩,⟨(R u109 Z2317 109),(R (R (R Z7686 u24 24) u64 64) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3199⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5077 u14 14) u78 78) u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1830 107),(R (R Z6820 u24 24) u88 88),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u49 Z2576 49),Z3498⟩⟩,⟨⟨⟨Z35,Z3859,Z35,Z35⟩,⟨Z1187,(R (R Z5171 u14 14) u78 78),Z1187,Z1187⟩,⟨Z2026,(R Z7264 u64 64),Z2026,Z2026⟩,Z2821⟩,⟨⟨(R Z269 u14 14),(R (R Z4188 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1412,(R Z5349 u124 124),Z1412,Z1412⟩,⟨Z2206,(R (R (R Z7577 u24 24) u64 64) u88 88),Z2206,Z2206⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z483 u12 12),(R Z4724 u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1607,(R Z5774 u112 112),Z1607,Z1607⟩,⟨(R u45 Z2335 45),Z7777,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3236 u64 64)⟩,⟨⟨Z936,(R (R Z5107 u14 14) u78 78),Z936,Z936⟩,⟨Z1867,Z6933,Z1867,Z1867⟩,Z2645,Z3593⟩⟩,⟨⟨⟨Z87,Z3882,Z87,Z87⟩,⟨Z1284,(R (R (R Z5187 u14 14) u78 78) u124 124),Z1284,Z1284⟩,⟨Z2053,(R (R Z7429 u24 24) u88 88),Z2053,Z2053⟩,Z2840⟩,⟨⟨Z328,Z4392,Z328,Z328⟩,⟨Z1484,(R (R Z5537 u93 93) u112 112),Z1484,Z1484⟩,⟨(R u107 Z2233 107),(R (R Z7638 u24 24) u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R Z4767 u14 14) u78 78),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u92 Z1664 92),(R (R Z6304 u24 24) u88 88),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨(R u113 Z2507 113),(R Z7826 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3299⟩,⟨⟨Z999,(R (R Z5123 u14 14) u78 78),Z999,Z999⟩,⟨(R u45 Z1892 45),(R (R Z6976 u24 24) u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2679 u124 124),Z3654⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4128 u14 14) u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1326,Z5225,Z1326,Z1326⟩,⟨Z2069,Z7475,Z2069,Z2069⟩,Z2878⟩,⟨⟨Z352,Z4562,Z352,Z352⟩,⟨(R u22 Z1534 22),(R Z5622 u124 124),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5060 u14 14) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1772,(R (R (R Z6490 u24 24) u64 64) u88 88),Z1772,Z1772⟩,(R u49 Z2524 49),Z3373⟩,⟨⟨Z1068,(R (R (R Z5139 u14 14) u78 78) u93 93),Z1068,Z1068⟩,⟨Z1967,(R Z7030 u64 64),Z1967,Z1967⟩,Z2737,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1161,(R (R Z5159 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1993,Z7200,Z1993,Z1993⟩,Z2795⟩,⟨⟨(R u65 Z225 65),(R (R Z4168 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1381 u28 28),(R Z5307 u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7544,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2961⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4656 u112 112),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1584,(R Z5734 u93 93),Z1584,Z1584⟩,⟨(R u109 Z2322 109),Z7701,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3203⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5081 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1843,(R (R Z6825 u24 24) u88 88),Z1843,Z1843⟩,(R u113 Z2602 113),Z3524⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1191,(R (R (R Z5175 u14 14) u78 78) u124 124),Z1191,Z1191⟩,⟨Z2035,(R (R Z7399 u24 24) u88 88),Z2035,Z2035⟩,Z2828⟩,⟨⟨(R Z295 u78 78),Z4238,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u92 (R u76 Z1445 76) 92),(R Z5372 u93 93),(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R u43 Z2214 43),Z7601,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u76 Z489 76),(R (R Z4755 u14 14) u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1617,Z5792,Z1617,Z1617⟩,⟨(R u109 Z2363 109),Z7784,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3242⟩,⟨⟨Z960,(R (R Z5111 u14 14) u78 78),Z960,Z960⟩,⟨Z1877,Z6942,Z1877,Z1877⟩,Z2650,Z3615⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1304,(R (R (R Z5191 u14 14) u78 78) u124 124),Z1304,Z1304⟩,⟨Z2057,(R (R (R Z7433 u24 24) u64 64) u88 88),Z2057,Z2057⟩,Z2852⟩,⟨⟨Z332,Z4448,Z332,Z332⟩,⟨Z1490,Z5545,Z1490,Z1490⟩,⟨(R u107 Z2238 107),(R (R (R Z7642 u24 24) u64 64) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨(R u107 Z557 107),Z4836,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6404 u24 24) u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),(R Z7839 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z3313 u112 112) u124 124)⟩,⟨⟨(R u92 Z1017 92),(R (R (R Z5127 u14 14) u78 78) u93 93),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨(R u109 Z1931 109),(R (R Z6980 u24 24) u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u49 Z2694 49),Z3672⟩⟩,⟨⟨⟨Z173,(R (R Z4140 u14 14) u78 78),Z173,Z173⟩,⟨(R u92 Z1335 92),Z5243,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2081,(R (R Z7489 u24 24) u88 88),Z2081,Z2081⟩,(R Z2889 u88 88)⟩,⟨⟨Z357,Z4592,Z357,Z357⟩,⟨(R (R Z1567 u86 86) u93 93),(R (R Z5658 u93 93) u112 112),(R (R Z1567 u86 86) u93 93),(R (R Z1567 u86 86) u93 93)⟩,⟨(R u45 Z2301 45),(R (R (R Z7672 u24 24) u64 64) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3179 u64 64)⟩,⟨⟨Z764,(R (R Z5064 u14 14) u78 78),Z764,Z764⟩,⟨Z1779,(R Z6597 u64 64),Z1779,Z1779⟩,(R u49 Z2530 49),Z3415⟩,⟨⟨(R Z1091 u86 86),(R (R (R (R Z5143 u14 14) u78 78) u93 93) u112 112),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1973,(R (R Z7070 u24 24) u88 88),Z1973,Z1973⟩,(R u22 Z2750 22),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3828,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1165,(R (R Z5163 u14 14) u78 78),Z1165,Z1165⟩,⟨Z2006,(R (R Z7227 u24 24) u88 88),Z2006,Z2006⟩,Z2809⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4172 u14 14) u78 78) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 Z1387 92),Z5333,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2177,(R (R Z7569 u24 24) u88 88),Z2177,Z2177⟩,Z2978⟩,⟨⟨(R u65 Z437 65),(R Z4684 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1588,Z5754,Z1588,Z1588⟩,⟨(R u109 Z2326 109),Z7707,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3207⟩,⟨⟨Z907,(R (R (R Z5085 u14 14) u78 78) u124 124),Z907,Z907⟩,⟨Z1856,Z6849,Z1856,Z1856⟩,(R u113 Z2612 113),Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1196 u88 88),(R (R Z5179 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2044,Z7417,Z2044,Z2044⟩,Z2832⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4248,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u92 (R u76 Z1453 76) 92),Z5378,(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨(R u43 Z2224 43),(R Z7617 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u76 Z501 76),(R (R Z4759 u14 14) u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1621 u93 93),(R Z5838 u112 112),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7795 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3255⟩,⟨⟨Z983,(R (R Z5115 u14 14) u78 78),Z983,Z983⟩,⟨Z1883,Z6962,Z1883,Z1883⟩,Z2664,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4012,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1312,Z5196,Z1312,Z1312⟩,⟨Z2061,Z7453,Z2061,Z2061⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z336,Z4478,Z336,Z336⟩,⟨Z1520,(R Z5577 u112 112),Z1520,Z1520⟩,⟨(R u43 Z2243 43),(R (R Z7655 u24 24) u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4868,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1749,(R (R Z6464 u24 24) u88 88),Z1749,Z1749⟩,⟨(R u113 Z2515 113),(R Z7848 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3317⟩,⟨⟨Z1025,(R (R Z5131 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1944,Z7002,Z1944,Z1944⟩,(R u113 Z2714 113),Z3686⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z4148 u14 14) u78 78) u93 93),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u92 Z1344 92),Z5257,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2088,(R (R Z7503 u24 24) u88 88),Z2088,Z2088⟩,(R u49 Z2902 49)⟩,⟨⟨(R u16 Z364 16),Z4608,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1572,(R Z5667 u112 112),Z1572,Z1572⟩,⟨(R u45 Z2309 45),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3186⟩,⟨⟨(R Z775 u80 80),(R (R (R Z5068 u14 14) u78 78) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1784,(R (R Z6719 u24 24) u88 88),Z1784,Z1784⟩,(R u113 Z2551 113),Z3462⟩,⟨⟨(R u22 Z1101 22),(R (R (R Z5147 u14 14) u78 78) u93 93),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1981,(R (R Z7109 u24 24) u88 88),Z1981,Z1981⟩,Z2768,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3847,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1170 u24 24),(R (R (R Z5167 u14 14) u78 78) u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2018,(R (R (R Z7237 u24 24) u64 64) u88 88),Z2018,Z2018⟩,Z2817⟩,⟨⟨Z244,(R (R (R Z4180 u14 14) u78 78) u124 124),Z244,Z244⟩,⟨(R u92 Z1394 92),Z5342,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2202,(R (R Z7573 u24 24) u88 88),Z2202,Z2202⟩,Z2990⟩,⟨⟨Z455,(R (R Z4700 u112 112) u124 124),Z455,Z455⟩,⟨Z1592,Z5768,Z1592,Z1592⟩,⟨(R u45 Z2330 45),Z7770,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3211⟩,⟨⟨(R Z931 u86 86),(R (R Z5103 u14 14) u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1862,Z6865,Z1862,Z1862⟩,(R u113 Z2617 113),Z3575⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1254,(R (R (R Z5183 u14 14) u78 78) u112 112),Z1254,Z1254⟩,⟨Z2049,(R (R Z7425 u24 24) u88 88),Z2049,Z2049⟩,Z2836⟩,⟨⟨Z320,Z4280,Z320,Z320⟩,⟨Z1471,Z5511,Z1471,Z1471⟩,⟨(R u107 Z2228 107),(R Z7629 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4763 u14 14) u78 78) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u16 Z1628 16),(R (R Z6056 u24 24) u88 88),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7811 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3262⟩,⟨⟨Z988,(R (R Z5119 u14 14) u78 78),Z988,Z988⟩,⟨Z1887,(R (R Z6971 u24 24) u88 88),Z1887,Z1887⟩,Z2673,Z3637⟩⟩,⟨⟨⟨Z139,Z4044,Z139,Z139⟩,⟨Z1316,(R Z5205 u124 124),Z1316,Z1316⟩,⟨Z2065,Z7459,Z2065,Z2065⟩,Z2871⟩,⟨⟨Z344,(R Z4520 u93 93),Z344,Z344⟩,⟨Z1526,Z5594,Z1526,Z1526⟩,⟨(R u43 Z2248 43),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u109 Z3134 109)⟩,⟨⟨Z618,Z4879,Z618,Z618⟩,⟨Z1768,(R (R Z6478 u24 24) u88 88),Z1768,Z1768⟩,(R u113 Z2519 113),Z3351⟩,⟨⟨(R u92 Z1035 92),(R (R (R Z5135 u14 14) u78 78) u124 124),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1962,(R Z7008 u64 64),Z1962,Z1962⟩,(R u113 Z2725 113),Z3710⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z4152 u14 14) u78 78),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u92 Z1348 92),Z5268,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R Z2097 u112 112),(R (R (R Z7511 u24 24) u64 64) u88 88),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R u113 Z2934 113)⟩,⟨⟨Z380,Z4624,Z380,Z380⟩,⟨Z1576,(R Z5708 u93 93),Z1576,Z1576⟩,⟨(R u109 Z2313 109),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3195⟩,⟨⟨(R u16 Z787 16),(R (R Z5072 u14 14) u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u107 Z1818 107),(R (R Z6794 u24 24) u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2555 113),Z3471⟩,⟨⟨(R u22 Z1105 22),(R (R Z5151 u14 14) u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1985,(R (R (R Z7117 u24 24) u64 64) u88 88),Z1985,Z1985⟩,Z2777,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3799,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,(R (R Z5156 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1990,(R (R Z7190 u24 24) u88 88),Z1990,Z1990⟩,(R Z2785 u86 86)⟩,⟨⟨(R u1 Z195 1),(R (R Z4162 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1358,(R Z5300 u124 124),Z1358,Z1358⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7533,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2958⟩,⟨⟨(R Z401 u80 80),(R Z4640 u124 124),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1581,(R (R Z5720 u93 93) u112 112),Z1581,Z1581⟩,⟨(R u109 Z2319 109),(R (R (R Z7687 u24 24) u64 64) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3200⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5078 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1833,(R (R Z6822 u24 24) u88 88),Z1833,Z1833⟩,(R u49 Z2579 49),Z3500⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3860,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1188,(R (R Z5172 u14 14) u78 78),Z1188,Z1188⟩,⟨Z2028,Z7267,Z2028,Z2028⟩,Z2822⟩,⟨⟨Z277,Z4216,Z277,Z277⟩,⟨(R u92 Z1440 92),(R Z5352 u93 93),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u43 Z2210 43),Z7579,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z484 u14 14),(R (R Z4751 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1608,(R Z5779 u112 112),Z1608,Z1608⟩,⟨(R u45 Z2337 45),(R Z7781 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3238⟩,⟨⟨Z941,(R (R Z5108 u14 14) u78 78),Z941,Z941⟩,⟨Z1869,(R (R Z6934 u24 24) u88 88),Z1869,Z1869⟩,Z2646,Z3595⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1296,(R (R Z5188 u14 14) u78 78),Z1296,Z1296⟩,⟨Z2054,(R (R Z7430 u24 24) u88 88),Z2054,Z2054⟩,Z2841⟩,⟨⟨Z329,Z4400,Z329,Z329⟩,⟨Z1487,(R Z5538 u93 93),Z1487,Z1487⟩,⟨(R u107 Z2234 107),(R (R Z7639 u24 24) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u107 Z551 107),Z4768,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R Z6356 u24 24) u88 88),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),(R Z7832 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3305⟩,⟨⟨Z1005,(R (R (R Z5124 u14 14) u78 78) u124 124),Z1005,Z1005⟩,⟨(R u109 Z1918 109),(R (R Z6977 u24 24) u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2680 u124 124),Z3656⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4134 u14 14) u78 78),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1327,Z5234,Z1327,Z1327⟩,⟨Z2076,(R Z7478 u64 64),Z2076,Z2076⟩,Z2880⟩,⟨⟨Z353,Z4574,Z353,Z353⟩,⟨(R u22 Z1537 22),Z5630,(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u45 Z2298 45),(R (R Z7667 u24 24) u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3153 u93 93)⟩,⟨⟨Z724,(R (R Z5061 u14 14) u78 78),Z724,Z724⟩,⟨Z1774,(R (R (R Z6492 u24 24) u64 64) u88 88),Z1774,Z1774⟩,(R u49 Z2525 49),Z3388⟩,⟨⟨Z1084,(R (R (R Z5140 u14 14) u78 78) u93 93),Z1084,Z1084⟩,⟨Z1969,Z7032,Z1969,Z1969⟩,Z2746,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3824,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1162,(R (R (R Z5160 u14 14) u78 78) u112 112),Z1162,Z1162⟩,⟨Z1994,(R Z7201 u64 64),Z1994,Z1994⟩,Z2796⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4169 u14 14) u78 78) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1382 u28 28),(R Z5310 u124 124),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2155,(R Z7545 u64 64),Z2155,Z2155⟩,Z2962⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z4676 u112 112),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1585,(R (R Z5743 u93 93) u112 112),Z1585,Z1585⟩,⟨(R u109 Z2323 109),Z7702,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3204⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5082 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1849,(R (R (R Z6828 u24 24) u64 64) u88 88),Z1849,Z1849⟩,(R u113 Z2603 113),Z3536⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1193,(R (R Z5176 u14 14) u78 78),Z1193,Z1193⟩,⟨Z2038,Z7403,Z2038,Z2038⟩,Z2829⟩,⟨⟨(R Z296 u86 86),Z4240,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u92 (R u76 Z1447 76) 92),Z5373,(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨(R u43 Z2216 43),Z7603,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2999⟩,⟨⟨Z495,(R (R Z4756 u14 14) u78 78),Z495,Z495⟩,⟨Z1618,(R Z5802 u112 112),Z1618,Z1618⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7786 u64 64),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3244⟩,⟨⟨Z967,(R (R (R Z5112 u14 14) u78 78) u124 124),Z967,Z967⟩,⟨Z1878,(R Z6945 u64 64),Z1878,Z1878⟩,Z2651,Z3616⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3978 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1305 u93 93),(R (R Z5192 u14 14) u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2058,Z7435,Z2058,Z2058⟩,(R Z2861 u64 64)⟩,⟨⟨Z333,Z4456,Z333,Z333⟩,⟨Z1491,(R Z5546 u112 112),Z1491,Z1491⟩,⟨(R u107 Z2239 107),(R (R Z7652 u24 24) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3105⟩,⟨⟨(R u107 Z558 107),Z4859,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6457 u24 24) u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),(R Z7841 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3314 u112 112)⟩,⟨⟨Z1018,(R (R Z5128 u14 14) u78 78),Z1018,Z1018⟩,⟨(R u109 Z1936 109),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u113 Z2708 113),Z3680⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4142 u14 14) u78 78),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u92 Z1337 92),(R Z5247 u93 93),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2082,Z7492,Z2082,Z2082⟩,(R Z2890 u88 88)⟩,⟨⟨(R u16 Z358 16),Z4596,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5662 u93 93),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 Z2306 45),(R (R Z7673 u24 24) u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z772 u80 80),(R (R Z5065 u14 14) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1780,(R Z6600 u64 64),Z1780,Z1780⟩,(R u49 Z2531 49),Z3417⟩,⟨⟨(R (R Z1093 u86 86) u93 93),(R (R (R Z5144 u14 14) u78 78) u93 93),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z1975,Z7086,Z1975,Z1975⟩,(R u22 Z2754 22),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1167,(R (R Z5164 u14 14) u78 78),Z1167,Z1167⟩,⟨Z2009,(R (R Z7229 u24 24) u88 88),Z2009,Z2009⟩,Z2810⟩,⟨⟨(R u65 Z233 65),(R (R Z4174 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u92 Z1388 92),(R Z5335 u112 112),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2178,(R (R Z7570 u24 24) u88 88),Z2178,Z2178⟩,Z2979⟩,⟨⟨(R u65 Z440 65),Z4688,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1589,Z5755,Z1589,Z1589⟩,⟨(R u109 Z2327 109),Z7709,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3208⟩,⟨⟨Z923,(R (R Z5086 u14 14) u78 78),Z923,Z923⟩,⟨Z1858,Z6850,Z1858,Z1858⟩,(R u113 Z2613 113),Z3566⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z5180 u14 14) u78 78) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2046,Z7419,Z2046,Z2046⟩,Z2833⟩,⟨⟨Z300,Z4261,Z300,Z300⟩,⟨(R u92 (R u76 Z1456 76) 92),Z5381,(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u43 Z2225 43),Z7618,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3037 107)⟩,⟨⟨Z505,(R (R Z4760 u14 14) u78 78),Z505,Z505⟩,⟨(R Z1622 u93 93),(R Z5843 u112 112),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7796 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3258⟩,⟨⟨Z984,(R (R (R Z5116 u14 14) u78 78) u93 93),Z984,Z984⟩,⟨Z1884,Z6964,Z1884,Z1884⟩,Z2666,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4020,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1313,Z5199,Z1313,Z1313⟩,⟨Z2062,Z7455,Z2062,Z2062⟩,Z2867⟩,⟨⟨Z340,Z4480,Z340,Z340⟩,⟨(R u22 Z1521 22),(R Z5587 u93 93),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u43 Z2244 43),(R (R Z7656 u24 24) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R Z4871 u112 112),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1754,(R (R Z6466 u24 24) u88 88),Z1754,Z1754⟩,⟨(R u113 Z2516 113),(R Z7851 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3325⟩,⟨⟨(R u92 Z1029 92),(R (R Z5132 u14 14) u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1949,Z7003,Z1949,Z1949⟩,(R u113 Z2718 113),Z3688⟩⟩,⟨⟨⟨Z179,(R (R Z4149 u14 14) u78 78),Z179,Z179⟩,⟨(R u92 Z1345 92),(R Z5258 u93 93),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2091,(R (R Z7506 u24 24) u88 88),Z2091,Z2091⟩,(R u113 Z2921 113)⟩,⟨⟨Z366,(R Z4612 u124 124),Z366,Z366⟩,⟨Z1573,(R Z5669 u124 124),Z1573,Z1573⟩,⟨(R u45 Z2310 45),(R (R Z7678 u24 24) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3189⟩,⟨⟨Z776,(R (R Z5069 u14 14) u78 78),Z776,Z776⟩,⟨(R u43 Z1789 43),(R Z6730 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2552 113),Z3463⟩,⟨⟨(R u22 Z1102 22),(R (R Z5148 u14 14) u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1982,(R (R Z7112 u24 24) u88 88),Z1982,Z1982⟩,Z2771,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3848,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1172 u24 24),(R (R Z5168 u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2020,Z7239,Z2020,Z2020⟩,Z2818⟩,⟨⟨Z247,(R (R Z4182 u14 14) u78 78),Z247,Z247⟩,⟨(R u92 Z1395 92),Z5343,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2203,(R (R Z7574 u24 24) u88 88),Z2203,Z2203⟩,Z2991⟩,⟨⟨Z459,(R Z4704 u112 112),Z459,Z459⟩,⟨Z1604,(R Z5769 u112 112),Z1604,Z1604⟩,⟨(R u45 Z2331 45),Z7774,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z932 u86 86),(R (R (R Z5104 u14 14) u78 78) u93 93),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1863,(R (R Z6889 u24 24) u88 88),Z1863,Z1863⟩,Z2626,Z3578⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1255,(R (R (R (R Z5184 u14 14) u78 78) u112 112) u124 124),Z1255,Z1255⟩,⟨Z2050,(R (R Z7426 u24 24) u88 88),Z2050,Z2050⟩,Z2837⟩,⟨⟨Z323,Z4284,Z323,Z323⟩,⟨Z1472,(R Z5521 u93 93),Z1472,Z1472⟩,⟨(R u107 Z2229 107),(R Z7632 u64 64),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4764 u14 14) u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R Z6124 u24 24) u88 88),(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,⟨(R Z2456 u64 64),(R Z7816 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3263⟩,⟨⟨Z989,(R (R Z5120 u14 14) u78 78),Z989,Z989⟩,⟨Z1888,(R (R Z6973 u24 24) u88 88),Z1888,Z1888⟩,(R Z2675 u124 124),Z3639⟩⟩,⟨⟨⟨Z141,(R (R Z4122 u14 14) u78 78),Z141,Z141⟩,⟨Z1317,Z5207,Z1317,Z1317⟩,⟨Z2066,(R Z7460 u64 64),Z2066,Z2066⟩,Z2872⟩,⟨⟨Z346,(R Z4524 u93 93),Z346,Z346⟩,⟨(R u22 Z1528 22),Z5597,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u43 Z2250 43),(R (R Z7661 u24 24) u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u45 Z634 45),(R Z4894 u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1769,(R (R Z6480 u24 24) u88 88),Z1769,Z1769⟩,(R u113 Z2520 113),Z3352⟩,⟨⟨(R Z1038 u88 88),(R (R Z5136 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1964,(R Z7021 u64 64),Z1964,Z1964⟩,(R u113 Z2726 113),Z3713⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4154 u14 14) u78 78),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u92 Z1349 92),(R Z5272 u112 112),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R Z2099 u112 112),Z7513,(R Z2099 u112 112),(R Z2099 u112 112)⟩,(R u113 Z2937 113)⟩,⟨⟨Z383,Z4626,Z383,Z383⟩,⟨Z1577,(R (R Z5712 u93 93) u112 112),Z1577,Z1577⟩,⟨(R u109 Z2314 109),(R (R Z7682 u24 24) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3196⟩,⟨⟨(R u16 Z797 16),(R (R Z5074 u14 14) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u107 Z1819 107),(R (R Z6806 u24 24) u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2556 113),Z3488⟩,⟨⟨(R u22 Z1112 22),(R (R (R Z5152 u14 14) u78 78) u112 112),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1986,Z7119,Z1986,Z1986⟩,Z2781,Z3764⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32129 ok32129)
