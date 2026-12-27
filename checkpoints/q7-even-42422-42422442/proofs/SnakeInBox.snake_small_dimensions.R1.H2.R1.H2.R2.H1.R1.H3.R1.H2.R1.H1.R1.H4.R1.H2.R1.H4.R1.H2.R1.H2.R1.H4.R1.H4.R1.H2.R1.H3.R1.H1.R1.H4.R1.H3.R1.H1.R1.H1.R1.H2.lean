import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s19101 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 100067102031926) (lf 90119) (lf 90119)) (node (lf 1564839) (lf 9150666041026793046100) (lf 1564839) (lf 1564839)) (lf 696403) (lf 8121147447)) (node (node (lf 5033287691) (lf 7527109335172172431384) (lf 5033287691) (lf 5033287691)) (node (lf 9076653869361651826838) (lf 87970057519112) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 614427) (lf 3547567)) (node (node (lf 12282175639) (lf 109962437656616) (lf 12282175639) (lf 12282175639)) (lf 141300197695649) (lf 7852597349) (lf 3293509)) (node (node (lf 352291) (lf 105565599039546) (lf 352291) (lf 352291)) (lf 8634004080183119200394) (lf 139104127639757) (lf 92369916657704))) (node (node (node (lf 4630814725) (lf 12483428410) (lf 4630814725) (lf 4630814725)) (node (lf 1974417) (lf 122607894986764) (lf 1974417) (lf 1974417)) (lf 9003002018649834406036) (lf 141303956283577)) (node (node (lf 87420906365063) (lf 8265042148516679974936) (lf 87420906365063) (lf 87420906365063)) (node (lf 101717107875993) (lf 1062939682751217700) (lf 101717107875993) (lf 101717107875993)) (lf 6510321749) (lf 3277077)) (node (node (lf 7969822190145161576596) (lf 1080973873275338824) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 117111747322053) (lf 16443547813) (lf 3359063)) (node (node (lf 10846928731713944436742) (lf 138550948364346) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 1062970472298815690) (lf 62129856897103) (lf 864793393975787578))) (node (node (node (lf 11208302727) (lf 13825605710) (lf 11208302727) (lf 11208302727)) (node (lf 12550856883) (lf 10738098236) (lf 12550856883) (lf 12550856883)) (lf 1728711) (lf 14020088513050675347548)) (node (node (lf 14026940553) (lf 138548666662936) (lf 14026940553) (lf 14026940553)) (node (lf 1126004372998078618) (lf 882809991307231294) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 794719) (lf 3260709)) (node (node (lf 120957017735316) (lf 7379535399074901999670) (lf 120957017735316) (lf 120957017735316)) (lf 1646665) (lf 66528037642281) (lf 3309923)) (node (node (lf 57728185999399) (lf 9298113881832055013440) (lf 57728185999399) (lf 57728185999399)) (lf 62127843434573) (lf 16175194345) (lf 13423108168))) (node (node (node (lf 84122371432581) (lf 9150341748868272947224) (lf 84122371432581) (lf 84122371432581)) (node (lf 134152768077988) (lf 140752455139384) (lf 134152768077988) (lf 134152768077988)) (lf 8120901705) (lf 141303956119745)) (node (node (lf 10268876933) (lf 11544100904) (lf 10268876933) (lf 10268876933)) (node (lf 105015911309471) (lf 7674728341350577111096) (lf 105015911309471) (lf 105015911309471)) (lf 9445746397715736690848) (lf 3424567)) (node (node (lf 10805829777) (lf 109963377180726) (lf 10805829777) (lf 10805829777)) (lf 114912455598217) (lf 7449976939) (lf 3375481)) (node (node (lf 1342130966965346338) (lf 9150666034429723279432) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 123709085573265) (lf 68727597867093) (lf 94568604368926)))) (node (node (node (node (lf 1204357) (lf 138550009004156) (lf 1204357) (lf 1204357)) (node (lf 1958079) (lf 136354475212896) (lf 1958079) (lf 1958079)) (lf 1990867) (lf 16577781943)) (node (node (lf 1207006482449645572) (lf 8855274908481676066840) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 66524816023607) (lf 1153035862943596552) (lf 66524816023607) (lf 66524816023607)) (lf 1810635) (lf 3326217)) (node (node (lf 12282224791) (lf 131952670539816) (lf 12282224791) (lf 12282224791)) (lf 581699) (lf 7315693605) (lf 3457353)) (node (node (lf 1400995) (lf 109963645616186) (lf 1400995) (lf 1400995)) (lf 42336231399437) (lf 139104396091565) (lf 1597584))) (node (node (node (lf 11074183301) (lf 1116998270368809024) (lf 11074183301) (lf 11074183301)) (node (lf 12953428113) (lf 17181696012) (lf 12953428113) (lf 12953428113)) (lf 680007) (lf 9187586568371679461560)) (node (node (lf 13892722831) (lf 8265060162915189489688) (lf 13892722831) (lf 13892722831)) (node (lf 16711688377) (lf 1044932980823097394) (lf 16711688377) (lf 16711688377)) (lf 8389369941) (lf 3424537)) (node (node (lf 1269787) (lf 954875282731991116) (lf 1269787) (lf 1269787)) (lf 8412670172896167502018) (lf 7047274535) (lf 3440987)) (node (node (lf 12282306727) (lf 8855337980866691924032) (lf 12282306727) (lf 12282306727)) (lf 61028331806735) (lf 16175194319) (lf 12483584058))) (node (node (node (lf 13356032135) (lf 1135030261064368224) (lf 13356032135) (lf 13356032135)) (node (lf 8929061901273685835922) (lf 134155385176180) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1826967) (lf 1153060609606975724)) (node (node (lf 10134659219) (lf 105563719991326) (lf 10134659219) (lf 10134659219)) (node (lf 173731159187514) (lf 140750643003460) (lf 173731159187514) (lf 173731159187514)) (lf 1827023) (lf 3211559)) (node (node (lf 14765260948) (lf 8855274924974350483510) (lf 14765260948) (lf 14765260948)) (lf 57729796874309) (lf 136905372803303) (lf 3178861)) (node (node (lf 57727112224777) (lf 9298239982621621616704) (lf 57727112224777) (lf 57727112224777)) (lf 53331750395977) (lf 141303419347153) (lf 15033983072))) (node (node (node (lf 92919001391241) (lf 1008900884732313624) (lf 92919001391241) (lf 92919001391241)) (node (lf 1499191) (lf 130856849883196) (lf 1499191) (lf 1499191)) (lf 16711885013) (lf 1157563659344150720)) (node (node (lf 14295441557) (lf 9150404808059149271080) (lf 14295441557) (lf 14295441557)) (node (lf 1581121) (lf 140750239547452) (lf 1581121) (lf 1581121)) (lf 106994141370981130044981282) (lf 3309885)) (node (node (lf 10805780625) (lf 8855392018564662329398) (lf 10805780625) (lf 10805780625)) (lf 128107132035209) (lf 16040960235) (lf 3506553)) (node (node (lf 11611234443) (lf 8855365009061525962828) (lf 11611234443) (lf 11611234443)) (lf 132506252353741) (lf 139104664576213) (lf 1008893187614048286)))) (node (node (node (node (lf 1409359877) (lf 954863186225037366) (lf 1409359877) (lf 1409359877)) (node (lf 1581229) (lf 1004380791356112904) (lf 1581229) (lf 1581229)) (lf 102762974726248130400632900) (lf 13872496543863466164312)) (node (node (lf 147339658502148) (lf 7822284261949826400280) (lf 147339658502148) (lf 147339658502148)) (node (lf 35737953443865) (lf 936856480001851404) (lf 35737953443865) (lf 35737953443865)) (lf 2056415) (lf 3293453)) (node (node (lf 10330573011789929414664) (lf 918834391085056054) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 46734412161093) (lf 15906709733) (lf 3490125)) (node (node (lf 1315106069458231330) (lf 8265096210403906191418) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 59928820162573) (lf 130307497500845) (lf 1080947480969371672))) (node (node (node (lf 1105927) (lf 954873081829687368) (lf 1105927) (lf 1105927)) (node (lf 16174620817) (lf 1004403881503293454) (lf 16174620817) (lf 16174620817)) (lf 581655) (lf 8389615675)) (node (node (lf 13892837519) (lf 113259898847256) (lf 13892837519) (lf 13892837519)) (node (lf 136901614182553) (lf 882806692772347960) (lf 136901614182553) (lf 136901614182553)) (lf 16980386013) (lf 3359007)) (node (node (lf 1302683) (lf 14228488276) (lf 1302683) (lf 1302683)) (lf 8412670172895966150788) (lf 15638257863) (lf 3408225)) (node (node (lf 12282290311) (lf 8265060184905422045248) (lf 12282290311) (lf 12282290311)) (lf 8781650092566125297862) (lf 62129856946257) (lf 954868685058244672))) (node (node (node (lf 9740061028098481635332) (lf 16644178040) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12013838485) (lf 1004407181514620964) (lf 12013838485) (lf 12013838485)) (lf 9076798002143725928598) (lf 1153060609204256988)) (node (node (lf 46730922074117) (lf 112160789856286) (lf 46730922074117) (lf 46730922074117)) (node (lf 35738356244511) (lf 140753327358060) (lf 35738356244511) (lf 35738356244511)) (lf 12986944728738600517712) (lf 3309867)) (node (node (lf 10551960982613777399822) (lf 7600923349557583544374) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 99135754527527676485877828) (lf 136905372803273) (lf 3162479)) (node (node (lf 12416524453) (lf 7600977402648716738632) (lf 12416524453) (lf 12416524453)) (lf 114912858317001) (lf 16175145169) (lf 918817896531591192))) (node (node (node (lf 7379382255801213173892) (lf 7084369463003828371480) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 93696104703966975552176150) (lf 17181696060) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15101272217) (lf 3162371)) (node (node (lf 1237015) (lf 8855274917277769089064) (lf 1237015) (lf 1237015)) (node (lf 175926223028284) (lf 140753326932028) (lf 175926223028284) (lf 175926223028284)) (lf 1876163) (lf 3440961)) (node (node (lf 15100813457) (lf 9298239977124063477814) (lf 15100813457) (lf 15100813457)) (lf 8560262138234951729288) (lf 16040943819) (lf 3375485)) (node (node (lf 15906218155) (lf 9150666036628746534988) (lf 15906218155) (lf 15906218155)) (lf 123709085524113) (lf 16980582645) (lf 837761899331797032)))) (node (node (node (node (lf 2483134469) (lf 864793392700719162) (lf 2483134469) (lf 2483134469)) (node (lf 1384593) (lf 1004407179635572744) (lf 1384593) (lf 1384593)) (lf 134704738771093) (lf 13872496542763149099064)) (node (node (lf 1216014781350232070) (lf 9298023787849274884120) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 12953526455) (lf 87970862825492) (lf 12953526455) (lf 12953526455)) (lf 1663131) (lf 3293455)) (node (node (lf 101715094446217) (lf 1135007173199233078) (lf 101715094446217) (lf 101715094446217)) (lf 97926090784102505085681668) (lf 16443613413) (lf 3424597)) (node (node (lf 11342749829) (lf 8855446063959214129210) (lf 11342749829) (lf 11342749829)) (lf 130306155323589) (lf 8855504637150434525356) (lf 13087473688))) (node (node (node (lf 2617368583) (lf 1008918476381487180) (lf 2617368583) (lf 2617368583)) (node (lf 11289668611578869858322) (lf 122606553661476) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 1827033) (lf 16980599019)) (node (node (lf 10805715087) (lf 123155503644696) (lf 10805715087) (lf 10805715087)) (node (lf 94905178124558541550665754) (lf 140749837697080) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1810645) (lf 3522847)) (node (node (lf 10671579275) (lf 16107536496) (lf 10671579275) (lf 10671579275)) (lf 13490512007) (lf 1908841) (lf 3514795)) (node (node (lf 31338833174565) (lf 7822347334334842257472) (lf 31338833174565) (lf 31338833174565)) (lf 8781650092016033906830) (lf 141303419363565) (lf 12885426211))) (node (node (node (lf 92918464454791) (lf 6715371531134182948888) (lf 92918464454791) (lf 92918464454791)) (node (lf 16443187365) (lf 122607895019576) (lf 16443187365) (lf 16443187365)) (lf 5973385241) (lf 141304224686305)) (node (node (lf 1243039678253408260) (lf 123155906297886) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 106115691405471) (lf 140748897353770) (lf 106115691405471) (lf 106115691405471)) (lf 9445746397716005191888) (lf 3227955)) (node (node (lf 8191210140627843104910) (lf 9298023804341949300790) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 128107132035271) (lf 9150666052579048063144) (lf 3482023)) (node (node (lf 12416524425) (lf 8855365006862502707272) (lf 12416524425) (lf 12416524425)) (lf 123709085573321) (lf 9224480056519836713138) (lf 1116976280136253464))) (node (node (node (lf 1138699) (lf 9297978751853001097240) (lf 1138699) (lf 1138699)) (node (lf 7010591510958326464662) (lf 140752455188542) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 761883) (lf 3260675)) (node (node (lf 2080563207) (lf 9150449844055423057960) (lf 2080563207) (lf 2080563207)) (node (lf 141300197744825) (lf 1153049061109858372) (lf 141300197744825) (lf 141300197744825)) (lf 1990891) (lf 3178821)) (node (node (lf 123708011454609) (lf 7822284280641524072506) (lf 123708011454609) (lf 123708011454609)) (lf 5302231115) (lf 68726792429645) (lf 3473789)) (node (node (lf 1400999) (lf 116562057658446) (lf 1400999) (lf 1400999)) (lf 8265082710607389065360) (lf 16980549845) (lf 954855489643642920))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 112161729937484) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368207) (lf 131955623329876) (lf 1368207) (lf 1368207)) (lf 942163) (lf 16712130791)) (node (node (lf 11476787339) (lf 7600896311467144855576) (lf 11476787339) (lf 11476787339)) (node (lf 1515577) (lf 140748226887688) (lf 1515577) (lf 1515577)) (lf 1007643) (lf 3211529)) (node (node (lf 10671546515) (lf 8265096200508301541416) (lf 10671546515) (lf 10671546515)) (lf 17248559265) (lf 7047258181) (lf 3342661)) (node (node (lf 417827) (lf 7822320309438543102010) (lf 417827) (lf 417827)) (lf 1679437) (lf 139104127639725) (lf 1179683))) (node (node (node (lf 10000343173) (lf 900825488254632000) (lf 10000343173) (lf 10000343173)) (node (lf 12953428137) (lf 14965768204) (lf 12953428137) (lf 12953428137)) (lf 9003002017000365523092) (lf 9445854497302812360920)) (node (node (lf 9731956871) (lf 8855337958876459368472) (lf 9731956871) (lf 9731956871)) (node (lf 136901614297257) (lf 140748495519780) (lf 136901614297257) (lf 136901614297257)) (lf 6510321741) (lf 3293461)) (node (node (lf 7969822186296669536392) (lf 1117002670294368328) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 112713432342661) (lf 15369543845) (lf 3424599)) (node (node (lf 10847144904496058220550) (lf 7600959383852160712768) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1062970472097464516) (lf 13503521126143666995278) (lf 878307492936286266))) (node (node (node (lf 13355786375) (lf 14228258900) (lf 13355786375) (lf 13355786375)) (node (lf 12282388627) (lf 14966587452) (lf 12282388627) (lf 12282388627)) (lf 1728663) (lf 14020088513050675216444)) (node (node (lf 14027071633) (lf 11544018974) (lf 14027071633) (lf 14027071633)) (node (lf 1126004372998013082) (lf 936856485370658884) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 778319) (lf 3309861)) (node (node (lf 120957017735316) (lf 7527109351664846848054) (lf 120957017735316) (lf 120957017735316)) (lf 57729259987013) (lf 62129453998121) (lf 3178857)) (node (node (lf 57727112241161) (lf 116561118134336) (lf 57727112241161) (lf 57727112241161)) (lf 53331750412361) (lf 16175194321) (lf 13691543628))) (node (node (node (lf 110510650499205) (lf 92369177608216) (lf 110510650499205) (lf 110510650499205)) (node (lf 134152768077972) (lf 116011630624828) (lf 134152768077972) (lf 134152768077972)) (lf 8120901657) (lf 141303419248833)) (node (node (lf 1253525) (lf 6863008542915004121128) (lf 1253525) (lf 1253525)) (node (lf 12819325087) (lf 1153049060304551992) (lf 12819325087) (lf 12819325087)) (lf 942181) (lf 3506487)) (node (node (lf 12953329823) (lf 7822338321638029361206) (lf 12953329823) (lf 12953329823)) (lf 128107668906181) (lf 7315742795) (lf 3408249)) (node (node (lf 1342130965958639626) (lf 131954818023496) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 123709085556937) (lf 66528306045013) (lf 819742003264143390)))) (node (node (node (node (lf 1138823) (lf 1409168) (lf 1138823) (lf 1138823)) (node (lf 1958031) (lf 138553498501216) (lf 1958031) (lf 1958031)) (lf 1728659) (lf 2039929)) (node (node (lf 1207006482449645572) (lf 102264782405656) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 31339772715033) (lf 1153049057083326472) (lf 31339772715033) (lf 31339772715033)) (lf 2056413) (lf 3178765)) (node (node (lf 12282159239) (lf 138549740404776) (lf 12282159239) (lf 12282159239)) (lf 1614019) (lf 7852564549) (lf 3391821)) (node (node (lf 1466531) (lf 7822338323837052616762) (lf 1466531) (lf 1466531)) (lf 59928551710733) (lf 132507057627309) (lf 1008895936929988632))) (node (node (node (lf 13221666949) (lf 1135012668878323776) (lf 13221666949) (lf 13221666949)) (node (lf 16174653585) (lf 122606285078542) (lf 16174653585) (lf 16174653585)) (lf 974931) (lf 9445854497302006923448)) (node (node (lf 10671480971) (lf 8855355973274968883224) (lf 10671480971) (lf 10671480971)) (node (lf 12416524441) (lf 140749435043890) (lf 12416524441) (lf 12416524441)) (lf 8389369933) (lf 3473689)) (node (node (lf 2080595987) (lf 1008918478260535372) (lf 2080595987) (lf 2080595987)) (lf 7822338331541218279556) (lf 7449927719) (lf 3490139)) (node (node (lf 11342766215) (lf 9298059838636526469184) (lf 11342766215) (lf 11342766215)) (lf 100949364644900102929465414) (lf 1080995317913796814) (lf 13087752250))) (node (node (node (lf 7305658333200028598407) (lf 15033565280) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416606373) (lf 17181696160) (lf 12416606373) (lf 12416606373)) (lf 2023623) (lf 1153060609606975708)) (node (node (lf 7748434236364146507923) (lf 8855337962174994251806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 173731159212093) (lf 1098992669026058320) (lf 173731159212093) (lf 173731159212093)) (lf 1826975) (lf 3227943)) (node (node (lf 1302559) (lf 9297996782744185028662) (lf 1302559) (lf 1302559)) (lf 44535120437257) (lf 132506789404873) (lf 3244397)) (node (node (lf 57728185999369) (lf 131954281152576) (lf 57728185999369) (lf 57728185999369)) (lf 62127843418185) (lf 17248952557) (lf 94568201715736))) (node (node (node (lf 110512261177481) (lf 1116987275789402136) (lf 110512261177481) (lf 110512261177481)) (node (lf 31339772796967) (lf 134154579509308) (lf 31339772796967) (lf 31339772796967)) (lf 14564368537) (lf 1157563658807279808)) (node (node (lf 1220741) (lf 100066832859176) (lf 1220741) (lf 1220741)) (node (lf 35738356260921) (lf 140750642249788) (lf 35738356260921) (lf 35738356260921)) (lf 1892581) (lf 3350935)) (node (node (lf 12953329817) (lf 9298113876334496874550) (lf 12953329817) (lf 12953329817)) (lf 8560262142083443769540) (lf 16846266603) (lf 3539321)) (node (node (lf 12550758539) (lf 8265096220299510841420) (lf 12550758539) (lf 12550758539)) (lf 123709085556881) (lf 16980549875) (lf 1134993977180651550)))) (node (node (node (node (lf 2483101701) (lf 1008906381753581622) (lf 2483101701) (lf 2483101701)) (node (lf 1417361) (lf 1004392885984198664) (lf 1417361) (lf 1417361)) (lf 102762089264516544363790356) (lf 13872496543863466164280)) (node (node (lf 1171471) (lf 8265006119719660945432) (lf 1171471) (lf 1171471)) (node (lf 66524816023593) (lf 140750642249740) (lf 66524816023593) (lf 66524816023593)) (lf 1826971) (lf 3326221)) (node (node (lf 10330573028832560988180) (lf 954863188104085558) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 46734143692805) (lf 16443580645) (lf 3359055)) (node (node (lf 10773348921001831055364) (lf 8855392020763685584954) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 59928551661581) (lf 139104127393965) (lf 10200834072))) (node (node (node (lf 1006706695) (lf 1080973871396290632) (lf 1006706695) (lf 1006706695)) (node (lf 16174817425) (lf 122605076447246) (lf 16174817425) (lf 16174817425)) (lf 974871) (lf 8255332411)) (node (node (lf 7600770206283894702214) (lf 8265096191712208519192) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9150449853405433495704) (lf 936849888300892216) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1843421) (lf 3408159)) (node (node (lf 1269907) (lf 1080987067414872160) (lf 1269907) (lf 1269907)) (lf 1630279) (lf 15638257831) (lf 3440993)) (node (node (lf 15503646887) (lf 8855355995265201438784) (lf 15503646887) (lf 15503646887)) (lf 8191291231262545068174) (lf 62129722695761) (lf 954870336271843392))) (node (node (node (lf 9740205143286557491204) (lf 16912613500) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16443138213) (lf 1044957720103157796) (lf 16443138213) (lf 16443138213)) (lf 6510288981) (lf 141304224751857)) (node (node (lf 1243006692703223812) (lf 113260301500446) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 35738356211743) (lf 140753864228980) (lf 35738356211743) (lf 35738356211743)) (lf 1585320401457348696) (lf 3326251)) (node (node (lf 10551960982613777367054) (lf 7822284278442500816950) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 99135164195684672269221896) (lf 136905372803241) (lf 3285391)) (node (node (lf 11342749833) (lf 8265060189303468556360) (lf 11342749833) (lf 11342749833)) (lf 123709085573325) (lf 9445818464107210014928) (lf 927825095786348568))) (node (node (node (lf 7379454313395251101828) (lf 7822239225953552613400) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 93696104730989123407757334) (lf 1004417078864248894) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16711885001) (lf 3187075)) (node (node (lf 2080579607) (lf 102265856147496) (lf 2080579607) (lf 2080579607)) (node (lf 175926223028280) (lf 140753461166140) (lf 175926223028280) (lf 175926223028280)) (lf 1925351) (lf 3506497)) (node (node (lf 15101075617) (lf 136351656640566) (lf 15101075617) (lf 15101075617)) (lf 8560262142083443769480) (lf 1941613) (lf 3391869)) (node (node (lf 130303739125925) (lf 131955086458956) (lf 130303739125925) (lf 130303739125925)) (lf 132505178546321) (lf 16712114405) (lf 864783497096069160)))) (node (node (node (node (lf 4630618117) (lf 900822189719748666) (lf 4630618117) (lf 4630618117)) (node (lf 1974441) (lf 1044957718224109576) (lf 1974441) (lf 1974441)) (lf 134704470204565) (lf 141303956300009)) (node (node (lf 9961593097067773902854) (lf 105563317338136) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12416639145) (lf 140747420958740) (lf 12416639145) (lf 12416639145)) (lf 2056347) (lf 3326223)) (node (node (lf 101715631349897) (lf 12215222326) (lf 101715631349897) (lf 101715631349897)) (lf 97926681079912863791333380) (lf 15906676933) (lf 3473749)) (node (node (lf 11611185285) (lf 9298167921729048674362) (lf 11611185285) (lf 11611185285)) (lf 8707854109071898132676) (lf 9298240007368015970476) (lf 112161730093132))) (node (node (node (lf 4764852231) (lf 1080976070419546188) (lf 4764852231) (lf 4764852231)) (node (lf 11289920815357227327522) (lf 122606956314666) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 1777863) (lf 16980598971)) (node (node (lf 114909770817679) (lf 9298239960631389061144) (lf 114909770817679) (lf 114909770817679)) (node (lf 94905178124558541550600218) (lf 104464342564924) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16980353229) (lf 3178789)) (node (node (lf 12550660251) (lf 16644407416) (lf 12550660251) (lf 12550660251)) (lf 15503843527) (lf 66527500755017) (lf 3539297)) (node (node (lf 22542605918217) (lf 8855365002464456196160) (lf 22542605918217) (lf 22542605918217)) (lf 1712209) (lf 16175194349) (lf 12886237248))) (node (node (node (lf 110510650499207) (lf 7084306412609045069848) (lf 110510650499207) (lf 110510650499207)) (node (lf 16443187349) (lf 1004407182856798264) (lf 16443187349) (lf 16443187349)) (lf 6510288969) (lf 141304224686273)) (node (node (lf 10268876947) (lf 131951999451166) (lf 10268876947) (lf 10268876947)) (node (lf 12953575607) (lf 140749434224690) (lf 12953575607) (lf 12953575607)) (lf 8302034753247350751392) (lf 3309875)) (node (node (lf 8191210140627843072142) (lf 105565330604086) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 114912455614601) (lf 8855486620552901755048) (lf 3277173)) (node (node (lf 15637881001) (lf 113263120072776) (lf 15637881001) (lf 15637881001)) (lf 132505178595529) (lf 2007157) (lf 1134990678645768216))) (node (node (node (lf 1006739467) (lf 100065759117336) (lf 1006739467) (lf 1006739467)) (node (lf 9076653869361651925158) (lf 140753059438696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 680011) (lf 3293443)) (node (node (lf 3691241495) (lf 105564391079976) (lf 3691241495) (lf 3691241495)) (node (lf 12953575585) (lf 1153051262549065832) (lf 12953575585) (lf 12953575585)) (lf 1925315) (lf 3195205)) (node (node (lf 8265006124671624741008) (lf 8265006138411358617658) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 13893214411) (lf 13429734148749317144652) (lf 3506557)) (node (node (lf 1564843) (lf 131955220676686) (lf 1564843) (lf 1564843)) (lf 8855446076609906966672) (lf 9298276040563618513108) (lf 1008898685172187176))))) (node (node (node (node (node (lf 1106053) (lf 131952939237488) (lf 1106053) (lf 1106053)) (node (lf 1958055) (lf 138552693194836) (lf 1958055) (lf 1958055)) (lf 679955) (lf 16712130743)) (node (node (lf 909820593553129611) (lf 7822257240352062128152) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 35737953558569) (lf 140746615652360) (lf 35737953558569) (lf 35737953558569)) (lf 104576584825608356753915930) (lf 3227913)) (node (node (lf 12282159251) (lf 116559507521576) (lf 12282159251) (lf 12282159251)) (lf 1153027620231119008) (lf 7047258149) (lf 3408201)) (node (node (lf 1351843) (lf 8265042167208377647162) (lf 1351843) (lf 1351843)) (lf 59928820162635) (lf 139104396091621) (lf 1335440))) (node (node (node (lf 11074084997) (lf 954868683783176256) (lf 11074084997) (lf 11074084997)) (node (lf 11611218065) (lf 116011227922444) (lf 11611218065) (lf 11611218065)) (lf 974937) (lf 9445854497302812360888)) (node (node (lf 113809185431687) (lf 109961363914776) (lf 113809185431687) (lf 113809185431687)) (node (lf 136901614297241) (lf 828753601639153702) (lf 136901614297241) (lf 136901614297241)) (lf 8389402717) (lf 3375385)) (node (node (lf 7969822190145161576584) (lf 1135017068803883080) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 117111478853765) (lf 7449944167) (lf 3359067)) (node (node (lf 88859811120682653817520134) (lf 7822320312737077985344) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1062970472298815684) (lf 1648378493627318350) (lf 1008908582051905594))) (node (node (node (lf 11208351879) (lf 1080987065535823968) (lf 11208351879) (lf 11208351879)) (node (lf 16308953267) (lf 122608298491966) (lf 16308953267) (lf 16308953267)) (lf 1827015) (lf 14020088513050138345532)) (node (node (lf 936836693155233928) (lf 100066161770526) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1126002723126591642) (lf 1044942876427747396) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 778271) (lf 3326245)) (node (node (lf 14765260954) (lf 7822257256844736544822) (lf 14765260954) (lf 14765260954)) (lf 40136939708425) (lf 66527500509225) (lf 3211625)) (node (node (lf 31338833158153) (lf 8855446067257749012544) (lf 31338833158153) (lf 31338833158153)) (lf 62127843434569) (lf 141303419347177) (lf 13691805772))) (node (node (node (lf 92919001325701) (lf 819749700382408728) (lf 92919001325701) (lf 92919001325701)) (node (lf 134152365310100) (lf 122608700391484) (lf 134152365310100) (lf 134152365310100)) (lf 15101272277) (lf 1157563659344281824)) (node (node (lf 14295441557) (lf 7084369471799921393704) (lf 14295441557) (lf 14295441557)) (node (lf 12819292319) (lf 1153051259327840312) (lf 12819292319) (lf 12819292319)) (lf 876647) (lf 3359035)) (node (node (lf 15100813471) (lf 8265060179407863906358) (lf 15100813471) (lf 15100813471)) (lf 128106595131529) (lf 7315742763) (lf 3424633)) (node (node (lf 10994736881380117200906) (lf 136352864600136) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 132505178579145) (lf 13724936101522781798484) (lf 864777999537930270)))) (node (node (node (node (lf 7158066364012550996100) (lf 837769595913191478) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040419471) (lf 136355548954736) (lf 16040419471) (lf 16040419471)) (lf 1744981) (lf 66528440393785)) (node (node (lf 147339658502154) (lf 7379562404179991855128) (lf 147339658502154) (lf 147339658502154)) (node (lf 66524279136297) (lf 17181179916) (lf 66524279136297) (lf 66524279136297)) (lf 1810587) (lf 3195149)) (node (node (lf 1253401) (lf 837769597792239670) (lf 1253401) (lf 1253401)) (lf 1663171) (lf 7852564517) (lf 3440973)) (node (node (lf 1351717) (lf 112162668904506) (lf 1351717) (lf 1351717)) (lf 59928820162629) (lf 139104127590605) (lf 1008913529116033048))) (node (node (node (lf 13221798021) (lf 12886081600) (lf 13221798021) (lf 13221798021)) (node (lf 12953395345) (lf 1004392886386851854) (lf 12953395345) (lf 12953395345)) (lf 679959) (lf 9445854496202495295672)) (node (node (lf 13892706443) (lf 112160387203096) (lf 13892706443) (lf 13892706443)) (node (lf 16711622825) (lf 101165807665208) (lf 16711622825) (lf 16711622825)) (lf 15101305045) (lf 3490073)) (node (node (lf 2080595979) (lf 13691617356) (lf 2080595979) (lf 2080595979)) (lf 8412634141899923931268) (lf 16040927463) (lf 3318163)) (node (node (lf 100616656707719) (lf 109964048269376) (lf 100616656707719) (lf 100616656707719)) (lf 100948774286038799349235726) (lf 1974385) (lf 900825489529700416))) (node (node (node (lf 1122313) (lf 1135039057157390448) (lf 1122313) (lf 1122313)) (node (lf 12416606357) (lf 1004403882979688484) (lf 12416606357) (lf 12416606357)) (lf 1630359) (lf 1153060609606910172)) (node (node (lf 1220629) (lf 109961766567966) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 1062977066146562152) (lf 1564735) (lf 1564735)) (lf 1843297) (lf 3162411)) (node (node (lf 10551960965571011592206) (lf 102266795671606) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 57729259970569) (lf 136904835915945) (lf 3309933)) (node (node (lf 11342766245) (lf 9298276011418640646208) (lf 11342766245) (lf 11342766245)) (lf 62128917192781) (lf 16175177937) (lf 837753103238774808))) (node (node (node (lf 110512261243017) (lf 11543969816) (lf 110512261243017) (lf 110512261243017)) (node (lf 34638441930791) (lf 17180549180) (lf 34638441930791) (lf 34638441930791)) (lf 15101272265) (lf 1157561459784024256)) (node (node (lf 14295408773) (lf 7084387486198430908456) (lf 14295408773) (lf 14295408773)) (node (lf 1441187619047702584) (lf 140751447654460) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1925349) (lf 3375425)) (node (node (lf 15100813465) (lf 116560447045686) (lf 15100813465) (lf 15100813465)) (lf 7969930299079227113608) (lf 15906726091) (lf 3187075)) (node (node (lf 8633913990596238000266) (lf 116561923440716) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 132505178579089) (lf 16443662549) (lf 10604380190)))) (node (node (node (node (lf 4630585349) (lf 1135007171320184886) (lf 4630585349) (lf 4630585349)) (node (lf 1974445) (lf 1004403881100640264) (lf 1974445) (lf 1974445)) (lf 102762974726248130400632852) (lf 13872496543863466033208)) (node (node (lf 43432789794827) (lf 8855301930079440338968) (lf 43432789794827) (lf 43432789794827)) (node (lf 66524816023577) (lf 140751447654412) (lf 66524816023577) (lf 66524816023577)) (lf 1728667) (lf 3162383)) (node (node (lf 10330573028832560988168) (lf 1080963977670688822) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 55531042086981) (lf 15638241477) (lf 3375445)) (node (node (lf 1315106069256880132) (lf 9298113878533520130106) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 100344827939109294114947140) (lf 9298240007368016167116) (lf 10939990040))) (node (node (node (lf 2617319431) (lf 1135017066924834888) (lf 2617319431) (lf 2617319431)) (node (lf 1080969475229286544) (lf 1004407180038225934) (lf 1080969475229286544) (lf 1080969475229286544)) (lf 103367511432038938879508502) (lf 8255266875)) (node (node (lf 88520417992841) (lf 8855392002071987912728) (lf 88520417992841) (lf 88520417992841)) (node (lf 1531963) (lf 1044936279357980728) (lf 1531963) (lf 1531963)) (lf 14832804045) (lf 3440927)) (node (node (lf 1269899) (lf 15033794656) (lf 1269899) (lf 1269899)) (lf 5302198343) (lf 15503777959) (lf 3473761)) (node (node (lf 8486322021408760414342) (lf 9298077853035035983936) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8781650092566125297806) (lf 1657386792527921232) (lf 1080969474624847936))) (node (node (node (lf 9740205152082650513412) (lf 774706007527112728) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16443138197) (lf 140752454975524) (lf 16443138197) (lf 16443138197)) (lf 5973385289) (lf 141304224751841)) (node (node (lf 10182981044251920580612) (lf 8855392005370522796062) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638576148511) (lf 140748494700580) (lf 34638576148511) (lf 34638576148511)) (lf 1585320401457315920) (lf 3162419)) (node (node (lf 8191075032088930599054) (lf 8855301946572114755638) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 99135754527527676485877768) (lf 132506789159081) (lf 3342703)) (node (node (lf 15637749925) (lf 8855355999663247949896) (lf 15637749925) (lf 15637749925)) (lf 132505178595533) (lf 7852679219) (lf 954846693550620696))) (node (node (node (lf 7379454317793767399558) (lf 8264961083723387158552) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101717107957927) (lf 1044957721847988286) (lf 101717107957927) (lf 101717107957927)) (lf 14564270233) (lf 3195139)) (node (node (lf 3691192343) (lf 7822284270745919422504) (lf 3691192343) (lf 3691192343)) (node (lf 175926223011896) (lf 140753863868476) (lf 175926223011896) (lf 175926223011896)) (lf 1990887) (lf 3522881)) (node (node (lf 123705863905425) (lf 138550679928886) (lf 123705863905425) (lf 123705863905425)) (lf 8560262142083443753096) (lf 68726792478797) (lf 3416479)) (node (node (lf 15906218149) (lf 136353133035596) (lf 15906218149) (lf 15906218149)) (lf 132506252353681) (lf 16712114389) (lf 900812294115098664)))) (node (node (node (node (lf 2483200005) (lf 918836588229263418) (lf 2483200005) (lf 2483200005)) (node (lf 1581201) (lf 140752454746120) (lf 1581201) (lf 1581201)) (lf 9003002018649834406084) (lf 136905775456441)) (node (node (lf 87420906365067) (lf 7600959361861928157208) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416639129) (lf 828752502127525924) (lf 12416639129) (lf 12416639129)) (lf 9224371956932425629850) (lf 3178773)) (node (node (lf 6789122479188201341064) (lf 12483657786) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 97926681115941660810297348) (lf 15906676901) (lf 3490133)) (node (node (lf 15369347237) (lf 123157785346106) (lf 15369347237) (lf 15369347237)) (lf 990906280989769924) (lf 9298226494919463764140) (lf 1409187))) (node (node (node (lf 9597689991) (lf 13691387980) (lf 9597689991) (lf 9597689991)) (node (lf 11289920813158002606098) (lf 116010826072120) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 2023641) (lf 16846315707)) (node (node (lf 14026940559) (lf 131951596797976) (lf 14026940559) (lf 14026940559)) (node (lf 855786745484361882) (lf 127554087092284) (lf 855786745484361882) (lf 855786745484361882)) (lf 1810637) (lf 3195173)) (node (node (lf 10805797013) (lf 16912842876) (lf 10805797013) (lf 10805797013)) (lf 13893165191) (lf 66528037642341) (lf 3162467)) (node (node (lf 57727112241189) (lf 113262583201856) (lf 57727112241189) (lf 57727112241189)) (lf 44535523156041) (lf 141303419363561) (lf 12885450816))) (node (node (node (lf 92919001325703) (lf 7822176175558769311768) (lf 92919001325703) (lf 92919001325703)) (node (lf 16443023509) (lf 1044957721445335096) (lf 16443023509) (lf 16443023509)) (lf 8120967257) (lf 141304224555201)) (node (node (lf 1220755) (lf 138549069316126) (lf 1220755) (lf 1220755)) (node (lf 106115691372703) (lf 855785088431390776) (lf 106115691372703) (lf 106115691372703)) (lf 9445746397716005191840) (lf 3326259)) (node (node (lf 8191210140077751713934) (lf 7822320307239519846454) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 128106595147913) (lf 9150666052579047833768) (lf 3309941)) (node (node (lf 15637749897) (lf 116561655005256) (lf 15637749897) (lf 15637749897)) (lf 114912858284177) (lf 68727597867123) (lf 10201727000))) (node (node (node (lf 2885787659) (lf 7084387477402337886232) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651925142) (lf 140753864745076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 679963) (lf 3318163)) (node (node (lf 10671562903) (lf 8265042157312772997160) (lf 10671562903) (lf 10671562903)) (node (lf 141300197744801) (lf 1153055660595642472) (lf 141300197744801) (lf 141300197744801)) (lf 8929278100447367282850) (lf 3227973)) (node (node (lf 303139) (lf 8855301948771138011194) (lf 303139) (lf 303139)) (lf 13758980235) (lf 139104396091627) (lf 3383707)) (node (node (lf 1400975) (lf 138552290541646) (lf 1400975) (lf 1400975)) (lf 8855446076609906933904) (lf 8121147507) (lf 1134999474738790440))))) (node (node (node (node (node (lf 1138821) (lf 136350985748600) (lf 1138821) (lf 1138821)) (node (lf 1564815) (lf 131956428636256) (lf 1564815) (lf 1564815)) (lf 1745107) (lf 16577880247)) (node (node (lf 147335430619140) (lf 8264979098121896673304) (lf 147335430619140) (lf 147335430619140)) (node (lf 35737953558553) (lf 1153029265873731592) (lf 35737953558553) (lf 35737953558553)) (lf 1827037) (lf 3293449)) (node (node (lf 10671546503) (lf 123156577386536) (lf 10671546503) (lf 10671546503)) (lf 565315) (lf 7315693637) (lf 3424585)) (node (node (lf 1368227) (lf 8855337977568157040698) (lf 1368227) (lf 1368227)) (lf 59928551710789) (lf 139104396091597) (lf 1179715))) (node (node (node (lf 13221568645) (lf 1008911879311720512) (lf 13221568645) (lf 13221568645)) (node (lf 16174653609) (lf 122608297689100) (lf 16174653609) (lf 16174653609)) (lf 729111) (lf 9445854497302812229816)) (node (node (lf 10671497359) (lf 7822338305145354944536) (lf 10671497359) (lf 10671497359)) (node (lf 12953526441) (lf 97867272781874) (lf 12953526441) (lf 12953526441)) (lf 6241820749) (lf 3408153)) (node (node (lf 7969822190145161560200) (lf 13423181896) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 117111747289221) (lf 7047274567) (lf 3391835)) (node (node (lf 10847144912192639614982) (lf 8265042170506912530496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1695823) (lf 132507192058063) (lf 1008913531397734458))) (node (node (node (lf 11208417415) (lf 1117015862554853472) (lf 11208417415) (lf 11208417415)) (node (lf 12550824083) (lf 130856850292846) (lf 12550824083) (lf 12550824083)) (lf 2023647) (lf 141304224719085)) (node (node (lf 3422724115) (lf 102265185058846) (lf 3422724115) (lf 3422724115)) (node (lf 68723839311931) (lf 1062957274937262148) (lf 68723839311931) (lf 68723839311931)) (lf 1843423) (lf 3162407)) (node (node (lf 14765211796) (lf 8264979114614571089974) (lf 14765211796) (lf 14765211796)) (lf 57729259986953) (lf 108807456308923179341512744) (lf 3342697)) (node (node (lf 57728185999397) (lf 123158187999296) (lf 57728185999397) (lf 57728185999397)) (lf 62128917192783) (lf 16175177961) (lf 15033720928))) (node (node (node (lf 110511187370117) (lf 954857689203769368) (lf 110511187370117) (lf 110511187370117)) (node (lf 134152767963284) (lf 122609505796156) (lf 134152767963284) (lf 134152767963284)) (lf 14564368585) (lf 1157563659344281792)) (node (node (lf 10268876933) (lf 7822239234749645635624) (lf 10268876933) (lf 10268876933)) (node (lf 864796144299327646) (lf 1153055657374416952) (lf 864796144299327646) (lf 864796144299327646)) (lf 942183) (lf 3178813)) (node (node (lf 88521357598865) (lf 112162400469046) (lf 88521357598865) (lf 88521357598865)) (lf 128107668971721) (lf 7449960491) (lf 3449251)) (node (node (lf 12550774955) (lf 138551887888456) (lf 12550774955) (lf 12550774955)) (lf 114912724066449) (lf 13724936103172250566740) (lf 918821195066474526)))) (node (node (node (node (lf 872488965) (lf 864791193677463606) (lf 872488965) (lf 872488965)) (node (lf 1417385) (lf 138554572243056) (lf 1417385) (lf 1417385)) (lf 64327135043605) (lf 66528306077753)) (node (node (lf 1207006482449645572) (lf 7527136356769936703512) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 66524279136281) (lf 17180360716) (lf 66524279136281) (lf 66524279136281)) (lf 1827019) (lf 3244301)) (node (node (lf 31337759285257) (lf 900819992575541302) (lf 31337759285257) (lf 31337759285257)) (lf 1613893) (lf 6778560549) (lf 3457357)) (node (node (lf 1315073083908046852) (lf 113262180548666) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 44535388872717) (lf 139104127590573) (lf 1080947480969109528))) (node (node (node (lf 882795696851320965) (lf 918844284810657864) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 16174817449) (lf 1004393985898496014) (lf 16174817449) (lf 16174817449)) (lf 974919) (lf 2056315)) (node (node (lf 10671480967) (lf 8855364980474223640600) (lf 10671480967) (lf 10671480967)) (node (lf 16711622809) (lf 855785095008075832) (lf 16711622809) (lf 16711622809)) (lf 15101305037) (lf 3522841)) (node (node (lf 3959676955) (lf 13825835086) (lf 3959676955) (lf 3959676955)) (lf 8412670170696942895236) (lf 16577798375) (lf 3375457)) (node (node (lf 127005875314855) (lf 7822338327135587500096) (lf 127005875314855) (lf 127005875314855)) (lf 131405666967695) (lf 62129856946281) (lf 900827140743299136))) (node (node (node (lf 40134926082057) (lf 16107307120) (lf 40134926082057) (lf 40134926082057)) (node (lf 16443187379) (lf 122606552842276) (lf 16443187379) (lf 16443187379)) (lf 2023575) (lf 1139548161054703836)) (node (node (lf 46730922074131) (lf 8855355976573503766558) (lf 46730922074131) (lf 46730922074131)) (node (lf 35738356244535) (lf 140753058922600) (lf 35738356244535) (lf 35738356244535)) (lf 12986944728738600517712) (lf 3244331)) (node (node (lf 10551960982613777399830) (lf 7379562420672666271798) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 57729796874249) (lf 132506789388489) (lf 3342701)) (node (node (lf 15637749927) (lf 138551351017536) (lf 15637749927) (lf 15637749927)) (lf 62128917192777) (lf 17248952553) (lf 900803498022076440))) (node (node (node (lf 6198790635083801870468) (lf 6863008534118911098904) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 93696104730989123407855638) (lf 17181597756) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 16711950553) (lf 9482761497348356702400)) (node (node (lf 1745045) (lf 8264979106917989695528) (lf 1745045) (lf 1745045)) (node (lf 1441187619047702584) (lf 140753058463804) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1990885) (lf 3408193)) (node (node (lf 12953329809) (lf 123157516910646) (lf 12953329809) (lf 12953329809)) (lf 8560226109437932765320) (lf 15906726059) (lf 3219847)) (node (node (lf 11611234469) (lf 123158993305676) (lf 11611234469) (lf 11611234469)) (lf 132506252353737) (lf 139104933028053) (lf 819747500822282280)))) (node (node (node (node (lf 1409392645) (lf 12214992950) (lf 1409392645) (lf 1409392645)) (node (lf 1581225) (lf 122604673794056) (lf 1581225) (lf 1581225)) (lf 102762974708232082422267924) (lf 13872496543862660726840)) (node (node (lf 43432789794823) (lf 9150449835259330035736) (lf 43432789794823) (lf 43432789794823)) (node (lf 66524279021593) (lf 140747018305550) (lf 66524279021593) (lf 66524279021593)) (lf 2056395) (lf 3211535)) (node (node (lf 88520954912905) (lf 1116992774689718326) (lf 88520954912905) (lf 88520954912905)) (lf 46734412128261) (lf 15638241445) (lf 3391829)) (node (node (lf 11611218085) (lf 116560715481146) (lf 11611218085) (lf 11611218085)) (lf 100344237589254090412032012) (lf 9298240007368016167084) (lf 10201096216))) (node (node (node (lf 4764803079) (lf 13422952520) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 116008409333780) (lf 1466419) (lf 1466419)) (lf 1777875) (lf 16980599027)) (node (node (lf 9731956873) (lf 116558433779736) (lf 9731956873) (lf 9731956873)) (node (lf 34638576050203) (lf 1098979474886524984) (lf 34638576050203) (lf 34638576050203)) (lf 16980353237) (lf 3490079)) (node (node (lf 1532059) (lf 1117024660526923888) (lf 1532059) (lf 1532059)) (lf 13893181639) (lf 9076870068535266164902) (lf 3490145)) (node (node (lf 1384489) (lf 112163071557696) (lf 1384489) (lf 1384489)) (lf 8781650092566125265038) (lf 132507192107241) (lf 1080971125838446656))) (node (node (node (lf 84122371432583) (lf 86871619387416) (lf 84122371432583) (lf 84122371432583)) (node (lf 12416491669) (lf 1004407181648838694) (lf 12416491669) (lf 12416491669)) (lf 8120901717) (lf 141304224751809)) (node (node (lf 1243039678052057092) (lf 116558836432926) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 106115691405495) (lf 140748628918310) (lf 106115691405495) (lf 106115691405495)) (lf 141302345375905) (lf 3195187)) (node (node (lf 8191210140627843104918) (lf 9150449851752004452406) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 128106595147973) (lf 136904835670185) (lf 3457393)) (node (node (lf 128104447385737) (lf 112163608428616) (lf 128104447385737) (lf 128104447385737)) (lf 114912858316945) (lf 16443662515) (lf 1080947483117223960))) (node (node (node (lf 7379454317793767399556) (lf 9150404799263056248856) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 101717107859607) (lf 1099000917376532542) (lf 101717107859607) (lf 101717107859607)) (lf 16711884953) (lf 3252619)) (node (node (lf 2080563219) (lf 8265006128515753967656) (lf 2080563219) (lf 2080563219)) (node (lf 106115691389089) (lf 8560226106682844512324) (lf 106115691389089) (lf 106115691389089)) (lf 1892547) (lf 3547567)) (node (node (lf 123708011454617) (lf 7379562422871689527354) (lf 123708011454617) (lf 123708011454617)) (lf 1663051) (lf 68727060930637) (lf 3441021)) (node (node (lf 129753983303844) (lf 138552156323916) (lf 129753983303844) (lf 129753983303844)) (lf 8855446076609906966728) (lf 139104664461525) (lf 918826692624613416)))) (node (node (node (node (lf 4630683653) (lf 954865385248292922) (lf 4630683653) (lf 4630683653)) (node (lf 1974465) (lf 14966587404) (lf 1974465) (lf 1974465)) (lf 8117540287063797563540) (lf 141303956283625)) (node (node (lf 113809185431691) (lf 7822320290746845429784) (lf 113809185431691) (lf 113809185431691)) (node (lf 16711622839) (lf 90170691387428) (lf 16711622839) (lf 16711622839)) (lf 1810525) (lf 3227925)) (node (node (lf 7969714099905612644488) (lf 12886310976) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 97926681115943859833552900) (lf 16443547845) (lf 3539285)) (node (node (lf 8412490009117514285188) (lf 131953878499386) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1062963875027697860) (lf 9298240007367613317292) (lf 1597612))) (node (node (node (lf 10134560903) (lf 1008919575893114958) (lf 10134560903) (lf 10134560903)) (node (lf 11289920815357025861650) (lf 122607895838776) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 1777815) (lf 2072701)) (node (node (lf 10805715081) (lf 136349643374616) (lf 10805715081) (lf 10805715081)) (node (lf 1126004372998078634) (lf 17181179964) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 2072797) (lf 3227941)) (node (node (lf 10738679956) (lf 7084387493895012302902) (lf 10738679956) (lf 10738679956)) (lf 15503777927) (lf 66528037642313) (lf 3228003)) (node (node (lf 31338833174537) (lf 8265096213702441074752) (lf 31338833174537) (lf 31338833174537)) (lf 53331750412365) (lf 132507192074449) (lf 13087801408))) (node (node (node (lf 110511187370119) (lf 8855193843688383250456) (lf 110511187370119) (lf 110511187370119)) (node (lf 101167016476820) (lf 1099000916973879352) (lf 101167016476820) (lf 101167016476820)) (lf 6510288921) (lf 141303956250849)) (node (node (lf 14295408787) (lf 1116987276863143976) (lf 14295408787) (lf 14295408787)) (node (lf 12819325111) (lf 140749836877880) (lf 12819325111) (lf 12819325111)) (lf 9445746397716005126304) (lf 3359031)) (node (node (lf 10805829785) (lf 9298059833138968330294) (lf 10805829785) (lf 10805829785)) (lf 128107132035269) (lf 9150666052578913616040) (lf 3252619)) (node (node (lf 1342104577679573002) (lf 123158724870216) (lf 1342104577679573002) (lf 1342104577679573002)) (lf 132506252353743) (lf 68727597867109) (lf 756691608480841758))) (node (node (node (lf 2885804043) (lf 7379535382582227583000) (lf 2885804043) (lf 2885804043)) (node (lf 9076626847213796245654) (lf 828750301493657608) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1007691) (lf 3350935)) (node (node (lf 10268893319) (lf 8855337967672552390696) (lf 10268893319) (lf 10268893319)) (node (lf 12953526433) (lf 1153055660864077932) (lf 12953526433) (lf 12953526433)) (lf 7315726437) (lf 3260741)) (node (node (lf 319523) (lf 9298023806540972556346) (lf 319523) (lf 319523)) (lf 13893197963) (lf 132507057873101) (lf 89620802043934)) (node (node (lf 1958059) (lf 123159530176596) (lf 1958059) (lf 1958059)) (lf 8855446076609772716176) (lf 8121147495) (lf 11275468840))))))
set_option maxRecDepth 524288 in
private def p19101 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4525cac6050be22e525cec573173930161468be58c02185a5cbc46b172d104e200841285eb301417a46ed898a2f92358c4c505e61bb4378877d0ece1ac43b2814f183310cc30b4c178a8215144904bbf88d22efa60ac28505e5304e1888350981b098460682628cf7000c396867a977b13145de4b978bf22e5a608c0f30225303e2e2864e97e70b7c5f94c0d8052067a38ec7390e39302e2ae8ace8e271df43894c098c7617c43254c078cb22f5a602c11317661bc25dfc407177d1076203841c96b3101c5ac4bf78e761d5e37a82f48c471d643ab4603887e113c31345498c0615243114bbf8bde2efa5cbc407096e2e5a5afc4c516bd1dce5fb877296bb0b4407982ef16ba2dca601cb750ddd2fe62318bf898032f7c30a4bff8bb6192a5fec4cb021204ec0ae4bfb826e2fca5fcc11316ae18525fbc7750ec52fd612082bd04f707e413cc279089e09ea5f9c63b17112fc6245848d05812fbe20085e108292fb62fc8420961b132c5864beb858e0bba5f4c47117812f9e09b81429783040414e8bc097cb053c5ae82f297c7090414e826297c3131c3318bca97bf2c6c3b14bdd80c2015c0064b69898211742528b689667101c59946df8efa1b7a5edc7630c292dee25c8b7a97b3096c0a14721826e2f4a373c77d0e4210d2070c2d301c22e7a164c6e705912cc62038b3097af131c1f7846d09b1038635882c701c11bde09b8b7c8deb1bdc37a4bd581c62f4e25f814297a312f42c38bcf87da0e825e6c5f9096e192a5e5c3f509bd2f2632e84b109b92f1e2308bc58a7e185a582c4c702ca2c120aac13102a92f0e299855a960b04241728b049783038c0904bbf896e1082589c0a916252ef65bc80f30e76053c35cc6f70d712eee120860505be09f25dcc4af07d6136a5dbc49b0c951b863b386e0976b1ccc5d9c7670d512ec62598ba2975f12fc5d74b5f96be053a5d7c63b0c952eb637686f30efa1ce43588737029e11e42694bab81ea0b545c142dd85ba1ac25c1c45f098204bc5c8814e8d6f1adc5c182f09753101c25a8420974f04dc5d2c4bd028d2e8e2038420883b0c8420e4ba1897a0f5c1bd839c973f03ec5b94b9d86ee0e8a5cdc40708392e6639c8736972f03942104b95853e189a5c9c45902252e460938112971f03cc5b9407782c22c1203ac075000a01da3aec52d0a221d725c6c24105792e2e31882c70c852e2612082c096cf11dc09042dd8efa1cba0aac4cb05ba04240ab413988ee2d9a050c1070141027609c809d02a92e1e16f82c096db11642008b6c970b2c1c177873717071ce43794661898e11bc3304b81819a050a5bfc72f160d2df6071814296f703940a14b0d85c20424586466182e619825bcc45f09a503863be86ed05dd036e07080db00192d8e2638b6296ef131c25984dc96eb1dd43b94b73898a0b44097814e8cc312cc33084dc8e2f1c5c382c7750e091c663b3871896e31004229841516df2c745834b6d882a044c353c7170eea1a9a5b1c46f16c52dae07e812096d3190c2698b17962e1dca5b3c10102412d9639c86b696c712c432a84dc96c31cdc39c876896bf0bbc5aec6b10efa1bb22cdc4c70b35064e010819296b7119c25c841e96b312d4190841e8a6b0a5423181148093061c29a804896af1da4356c7390d592d5636586ba96a714442ac468d8ede1a345914b518b8e144429981cf0ab12d3e2b38b4d80fe078a360c6a10ea61b025a5c60508e6155c3144b49897e192a5a3c6d70d751c063968700968b1b1c35d419582fa06525a1c307081e0c72591c07b010d1d762db855a809301240da462d80562c8a312c625087a18b23adc76f0d191b663678677165119c633880028ceb19d400146d58a3a165a18fc3070a16103c18f46cd8d3a1b2e3b686d48d5f0454340c6810d5d17962f280d70cfa1d72328c6d90ebe1b3a324c64909161942339c6cd0ce61b2a198c30b06611d3e29685588dff1bfc3a9875a8d971a2c043467f8cfe1d3a363c76d0d8d19de33b86ca968315940f04b3f8ad615b424e4b3d818e08e259dc6d70d151a8e185802d0a460cb233ec67d0d451b5e3b686cc874b1b243b786d6873f0e94244839e96732c7c0a34b37811e2cd63a686918e5a1a42599c467166312e42104b2f8d1e1bf63af86fc965b01f40474b2b830a00b4291819e8e7f1d2c35fc75f0d7d0076284801d0329167e33b873f09d1166e256846509b513b62cd84ed0b3d2ca60c0803903452c9e3be86b090b30a4c144829510b12c96146829710e1248e01a85290345237e46f8543124528962eb85130bf51c263b287670de1163e3ac87088abf131c23683f109b50286050858e8abb157c275855c87a7131c1e9837b0765163e098815486c713242c7435786c60d5c2284375944a289c228436f86ea10ec1b74b238616106c28f8330964311d40914b1f826604d40064b1d8e622c6e3ba8716963304e40424b178eea1cc21cbc379072d2c561bf83b89627132419b837b07a20eca588c63b161f079c161458f866e0eda2c6c63b0c9d0e6e1bd839a857f12fc0a441278d621df43524125854a11dc092411d824e10fc08e42bd857e126c15e45818b02163427e45838b06163c27e4b0d8276055a585c06d06e12c26231828f0c292c0e1698b02960f130422984a109a52c160988156960703ec0a744cf88be133a580c17d0325) (ReplayFast.packedGroup 6 0x44a65dc07f03bd32e622b8c6f8bc212a46374cb787d2137a5a7c46d09b90c9619280ed169d32d616b824117e132ce2f08614995f2dd435944e989d21be236ac56f0da9196e32d85f1195e1922658cc75123932be2e386248c7b097c31e85210bf52eb65d68cad96c22c1a655c30f073932a616e8b068a9b153431c4ca78cae302262cc5e118b132960f581b100192fd614c8bf499472c1c16a812f0e5e2c9c5f44bf585ae2fd2650c2970a82186264fc91f193b05bc4054c9b8b5a199264cc16f02c61f8264bc2a711c1325638186c49927154c3124c918a360cb2387c7710c810e5e25383970e1e1042647c6310e45323618783a29917147c19446b98d721daa644cb9909a5321e155811c990b03fc08f44b5896a2ea420f85db061e2d32641c72d0e0e2d32632c57718ca0e52640c499074131fe250845307920c443824c439886105263ec32f0a360e82057c15d015602bc006439b897a05220d5c3d50735036e0d5804a80d301a408e409d81fa027405080da98f710ec226812298f3148c1984a2584be28941334c77877e0eaa63ac2d5025e2fa2639c5690b3131c624b864e98df300420a4c6d984e1902635c4b3028931a61ed8c5487df0fbc259846d09b5319e098810905ca055a353c6a70829319623f864098c712fc077814680e3009c0384c5f826e18ec62f4c61807a01c262fc64d0c96127428c856d0b31317623380ef16b130ce21986148c0f0a6c61944098c0e09142044c5b88ca2fb25f9c13717e51c5e6278b5717c9041638b8410819704140654c59989e2d5c5844c57861e0e7a5f2c28f17c9315619b83b298a7119c5f645498a9218e43254c51862231121bec37d0739313e07a828f02291386237865f09c11d660858758989b04a4625c0cd028d3126198851b0a3e193a623c5db0c9d311625085e1160e2c7658e841098872c6c39884d28e6f0c4420983950e1f1c3c38d470588262c6c39884d08aaf129c18887370825112e1a887050729040e081800c848711cc2ab844b06e1032e12180ca9883147c1964c3f97be10425edc4590bc212a420a8b6d163610cc5ed4c3d88de30ee25984da9873180422c84010bc212a458487610ec61b9c58d834508212f4e0988bd2986f12842f08c3589a22c7420a47678ece108a3b7c3110edd19ee33d87268d4f1a9c0884c3383520a025a6cb4d0c21248e396892316820c3c2ed8422986302545fec6710d392eb62f08b08967b2ecc59e4b7196c213525a6c42f06a12d0629f8618967b1ccc26a4b25964e1cbc26a49238e0e1cb429f8351085e185a1d5c379075509e612082788897112c314477d80560cb23bac0a717f91dbe35384128edb1a4404847678d46099a1b5c33706d51d960118027083d1d7e02184508eb30414006475589822eb23a9c4a116e1064e28781928ea305fc5a6474785262c923a0c18316791cf60e189228e7306045a0401d82fa00720a8c4c502a106860bf81a089ab130426a423d830608f211dc183047508fe0c1823e8473060c11c41a382fe068a0d3c17f034d078e0c081e283bf06040ef41e1830207820f2c18103c90c6e183831a863b0c1c18e4319860e0c6220bc401082d06460be8190875b130c1d6441588021052208c40108210536262814c82a713140a943ab89860eaa0c7c17d031d1c9639c87248d3f1d7c34f46858ebe1a1233ac76f0ce91bee3b786fa8d7b1dbc35e470f8eb21c3a21ac76708691cb63b387648cf31dd433c470b8eea1c2a391c77d0e451b963be86e48dd71bac3aa472b8dd61d1a381c6eb0e051a6639686988d0f1cb434346a18ea61a82274c76d09d119c63b686708e531db43a846958eda1a52274c73d09d11c9e3a084e8890b1ca424247258e561212391c725090919e63938484886b1c8c21a40038cf2000a617c529034b05fc0d24be981f6053e262814e89a31304268441d88ce12d420e4be18262057c07e8156961318045844b03898a2c0a5dcc4c717712f260b68be896b705e45f04139854a04e25a7c40716b52d2e2638bc8863f007c18f4b1583022d3a2ecc2a31695028626580a08817132458a432986160ca2197c30b065d102620485d88197102c065419f830a067a0dac1870369137e26384de89bb131c26e44db898e136a26cc4c709b1108e2038422883f101c20f4381861a0e02195c30b06550cb6185832c876713241d944e1898e13820f6c18903d90ed626483b4876313241d843b789920eda1dcc4c9077109260c58248824b0404092415b8996056a0abc4cb02ad0566265815887c711b41f14bfd85c22ff20aac16302a92f2e25984c702e22f2a616c10905ca0576265815c80ef132c03b442188d212e420380ef0841050625e8140884317d421044cf88be130408a8bb5099d1abe22f8b070d5e1cea5c1c0f31705144e04e800c89eb144c2fd84f50ab130ae25c814497db12e420380ef17d90276265809c98530d7422843e3898e12bc1f184da8e231ce43884c278e3a1dea382c7050e152eee28b855a96f30abc0808bba8e6f1c5c1a846a989822de439b87330e721d9c3b486a91837118c14b804f0a8a306a269c4c109a5309614686010c292da63188b689847118c14b804f0a8a04545ab861698431314079814e824303340904c1f884e1ac231cc6390c6e13f260ec49b0c9d1c1e3b38706980f12c46034c1b9832)) (q (ReplayFast.packedGroup 6 0x121c1b683759a320b021b6c25b05d2345452280b91a21096e249848719fe021412d82071459096e1748085059a06cc1038a2b0a1a284412d88e1037628ba12dc4c709960aac10c817a83c3159c0f041cb898e132c08d80b502f5021617484930922131c24380850396096c334829f0c420dd40a3824d06da0b021bac4cb05ce34542498487028e095c1ba425b8396021417484930922131c24385cf028e096c12682570c9e0b041ba85ab1a290dd62228447089210e41ba8a771a2629422e7c4930922132c2438147049a173c1b682e68b9f12442438493028e096c32784c70b570a7c2e5866c839702142498487028e095c0e58a548a1b131c265811b017e05ea0e5ca290926121c0e5825b028d072e6898a7c810b343c04282e9039606cc2868d108993124c2488cfd04a213220e5c2e9036606dc68880bf19fa16ac0c2825d04a2303428b8a61143a072c53d45ab9a3a298227bc12f184102160428d0e84fb1b240c6c75b011502160c6809305d2124c248827d010a1326264836d83f60b12042cd11018602fc2498491088a111c2638449090e10e40c5814701d6037412a864f0b9619b4314820100961444249848f088a10e40fd8219010a003427b830b06da156a13ec2e9098e09f433544c9888e11242658d0a84fb0ba41108d10831b06345138a2105d6288a0c6c2e91a2206346948a78831b030c05f827d031a006426485ab14e6296c50c8a75142600cc1a78cf500aa16f634386c28b5706342d581b305d6285452e81c90a1916ae0d98a5914261432264c07b05d206cc26385cf0cda187c2648a59142e160e0e2850d84322382264c019099214342de44c994ee0bac52f427d818602fc17481b3091e111422384c7090e10e413e85cb0c8e19b431485ab0a2213242c181d516560db41ce855b0dd313cc2cc458394a20bac526427d817e06cc684827d0462173c4708cfb1426293213ec491090e193c13e44c98992123c22284870872285c5338a4f14d207541d48b2b14ca0db41ce838f0696274213ec447098e10e4334866b0b9e18a20d9c213042234440d982071456084c1088d11036608240fd8a3b148e2c541098211042a292c6848d1103ea131c335866d0be21b3c35f8a1f149228e428686e8836706cc10882131a2d06ce6938d05042208541098447098e112468a828104fa09140d981871496342433585831a221efc51fca3f05d6290a694ca6105d629c2693c49309222c3a682cd051497349c5254d059a4e084410a8493098e19b4682829f162234545224d278422084c6884cfb8926097467d4d138a1a006403d85bd9a2606522d5c5ab0b7a3422692c533036934063258d010c9d348e3f68d1f85a2208268ac4cb1a2a347c690cd0d1191347e68a895a834f1b3c29580390cee069a5a3cb15168e06525c4c56503c52d565aa81948dd300640ca42cb8596021c34886e894a715842bd4a1b892612445c44a139426072c0e28a529427286c0e38a129a3b28740e28a549a37124c2438cfe9a3309340a34d179a22291268ac4cb1a2a253416888c49a2b132c16782d3118d344e66480869a23124c2438d11028d191e26386470cd5344626384cb01c605ea687c48709260512681c0351a05343616a89809a170b9c100827e834b00d40d24d098922131c243866b0cda17c43274d078ace078a682c4c70cca0aa43354a2f9a0a081c1008a2e9a0b28d452bc20314ad16de020800c8b5714b426485690b6e16aa681c52b034534062c4866c99ff095c0a34cfd892633ee243814699f309740a34cf781c604fa67ac019031d33ce5a381e299e311c426e4cef80362cbe18d8b2f011133b60098b008e7f14245dc873f0af532a6292850519522ee600c8b008d130154381868893d311c40ba8bb88b4f169c4ea83c313d127661e683c7079e27422d3c3bf079227621d8c469096e17bc5cd433b8b4e0cec1d84ceb86ca1454013832e99d3118429f8c8299cf009c28a8365065923f62a0853f11f9305e072841e926f146c28f864891bf238460b88df126d06460de819099cb16dc5a94c3588a630d20bbc1771695338e256846509b92ff60b184ce978b11742694b7189460f34268447d805200b420f4435826e051a184c0111842054c23e812d025600cc21a80d706122ff2138c45d079e2dc45e2418382fe060c13843478a760d1a670c4b917cd337e231811299bb04dc0a242c3891612341614b5988ce2d62393c4b901da0522267c1310289130658f8c2a827f04fc246814888f704c409f440588be134a1a3c3c9094a117c26084cf022600441a3834d0dce11ec20283950aea1c9c33e80d69953151c362c72b0d892fa66548be899b70cf405283b2995b32b45844cd98a3e0dc22aac06b0aa9310e2508c4297a7058c5e94c95992a0c6a66bc13102850ebe1d783fa99ab16243264cd383ce0af2081c107020533362578ccc99a3115c230889e999f088c276415b814e056a24ec5e1093932de2578cb6999b0fac26f4c018aee18c43224ac986222b2224ecc0108210e061c0849c8e4b1c943bd4ccb8c0232e2664c6bf0d1d15562aa8cc787e60dba298c45d0a612e460798b91184114c622b846311650d9e253841486b30d9c1ac84508a5f14c42978450998b128420a4cc38c02205a660c0f5022532fe1888412997b18044b6443388c61cb45d986170866) (ReplayFast.packedGroup 6 0x8a465042fb8a8216d2160c595049a17844ff424d85fe165412682fb063a0a0c6728577019a12ac28c8a1306fa0b0414c85e5197a16a228cc283108617945ed863111150c76672831d042e12cc0b980cd19ba05cc2bb8ab70a3217943188afb052e222a28cc905052e22da18ec217096605cc67285ad0c7e0e0c305862d09de13d412e8cdd0aee03345638aa1159a14fc2a0831d15f6179223fc45717dd0bee259817319b90bde509880a858315dc255847f0c62265c4c483cb0e6d09362ca82ff19ca15dc06684ab0a3204f443489030c5e18c457f82c105ee0932160c4ab019a15dc481863115fe18bc09e85ad0c7e0b043058665120e22e414b8ae68583095417d82c090d3146417482238446327a28ccce50a3221a257fc5311322221c4778bef17be289a481c5e50c8222cc48187770e5a289a434c5ad0c7e182c3328ad28a3314642ca8ce50aee16b431f83830c1613bc27a85ad0c7e182c33288688a3333942bb85ad0706146457f860b0c7e326a57fc63f199e2bfa28cc59519ca15dc2d6863f070614622cac0ef05fd0c76010850f063a1c043618b0089e713cc2ca428d90ba0a344394ce585d230fa668c8b710c6296c4524ca18bc224c2647c03d00dd2bee31888f295cb07d4276486995f6150448345198c1613bc6508ad089df13bc28c42ff97f20bfa27cc631133d0bfe27c82ff027d17ee25c82590bf513e666882e9187e323c1c184f90aee2b94108821710d20a5c483470f8c62293c38744f98c7e084427644ef89de13e42ca4cd1991e3286305863f0cc9323e17485ad187d2fe60b9813e949f13145274719851e03ec5fc448588ba128c24245a98b521852242c401090e2fbc2f283850e321212636c4f71299315610e884a981b12e42fdcb331819146628c85fa98a30a3c300872d0dc22c2413785db046e098a627c2f7157d2ace08a834f15650ece19e80a509320eca622c4b9028d30fe10f8bb6819704cc0654c37826e090460fcbf1028d058e07784b902c6335a5dbcbb71395295e5ba8b1b0956115c2f08411183e295a58ec3c906222c742684c35876a0ee419b83fe88cf119c5d14c1f870e190260bc16f027d1d9e1478c1088cf119c3b34c0d8d46108a600c18504bd2fde0b58cf6949b11ac5264be5963e1a1a5e7c49b028d2ede10e884e973712fc07785f90ecd2dae0b7884e9683128c2024b3198222be65da840494fb15cc6234a558bc2295253dc21910c529e6530832a94ef0b4c168894c907f20fc4634a75858e2d72539cc0305e129a609782d1183e1dce09782d10dd9049e16880f309ee049c29a427985be09e220fc4b308ca107a2d4c7730c810f7e1ef85a909b610ec1db4a678c02256a532c137161d2986075813e94bf04d40a24a5188ae2942374cb530a221ba252ec53708d631045264339814606c446240db81460ce406d4a5b8622151457c4a598316061c13f48c58672012a41fc2d11189052607184b902910f061e683c1107d295e20084a70cf1041623084ab0622178408283508c2703a420544258c26109430c4a55894e115c29f831114a330fc30c4a4f825e323a2f2c4570bc9102e1558068815b02b42054a4d81ca2cc2525c4871493033409f4a47897204dc0778142948b0f7462a4a43897e2edc3434a3b87820de42bb853f147510de255831109390e0602d833906de0dc41ee8437070128fe2ed8a329477118425585e10622320c3868394946712cc5194a39895617841888b8b184e104251ac4b30bb617844218a3388ca03bc5d14a3194622082083c4a7197d032608380c9001928c61678816918b0b3c4624a2f897e1a1c2c48c1c945b05a45bd4a2b8956300204ec161013928a622d8c50944f118c650471788c61c5a2abc4550aad276622d8b408a1b15bc28645a793b2169a511c4a11869064628281908cb70aa432d4a2188a6311250fc46317c9287625e8bce9437118c62744cb8966132a249c51f092528662968ce4942f12fc66e437d88c633420c9c4bd06f905f60be81928e0b114c2508704942712cc50944c788ca131a248c16d092105de2388176814305840504a158c4616d2216cb27098a18c45b9812f085a1c8a509c1710abd28460af8b6a8baf099c12f85d70bf5107e077841e93a30b1c60045cf8cae17c432444fb897a0512278c4fb09e2173c2cb873d86160c3425e83ed07391a1e25f81448b9f12f42e7413981c604e229bc4b90a6d191e23284ad173517962f083da8b9f0c2c18683a28b57074c0cf45838936193229bc46b182d14360f8859886ff0a5466f409f813e0dfc1d944cb87c205c426f43db895231b420a436b87b60daa264c2530579131e256841e8927106c1974491896633c2243c45d186d093612682c0889319b432541b390420b5440b4085810a06cc48f44478a6e13f2162c18b03120b121bac17f0e790db606380110baa1792175c75505e5096e5fb8b0683970b444454085810a096c0e58a2b040e29120e5c2e91a22096c0e58085036602e405f8a351462284426485831459096e0e5808505d20bac12d8d1085d7072c51f425b817228c41758a328397021417484930922121c12d81cb146a0db41ba8d1486db28d40d98a1b0996111a0e5cd1b04b60ba40d984cb06da0a6c0e58a1b088f230c21cc2d11239072e5228a510396286447081bb14ad0db612d84930922))) (q (q (ReplayFast.packedGroup 6 0x1bda215c457094e104220fc0e317c50f7e2c4891e87b311d403682ab032e31ec2eb8267144a33621dec541052629a2194c51b06510e5e2308396854304041508122875b0144071884b02d204fa1c2c4ab171509362ed842480a3093443483ad070a1f745098385114a0e1402883bd02e20f7c1ec8403852629ea1ecc3cb08c20f621efcc5b00a10f6645b8a490aad0ef630c88bc875b09341ef8868875711b41ec84d880a301441c288c0872f104438d8b1b0b1e1d8c5a641058a821092054c2c705a22e2c60182ee80a301441c28a130fb9014625583df070a02a42bb8779020a01441cb889f113a10042f083790e1e296c43f4397872e296c4428a3b11050e5e29f857709560e1e3b789d0820b0df425587d50f9e0c442f0853f0796320c1c3405180a2182c33384ca815301441ef83850fae228c0b880a9116a166c1dd83e1115e04143ad8888820b28fc1bc87910f1e04142ba85790c620b1c168812f066a0de423084ab098a2e2c3b887770dca1c4c52783ab0e5a0aec1d6842b08062c5430886cf0a76167a082c631058e12ac322877b0e220e54187841e8153118451c8a5b1111014625583df070a02a43bc837d142a1f543e787d3062217841bc8335077a0e5c20881050e2a1c6c2a287130b1e0eb41a98095012e003c043870d00a128560b883f514b60e0c50a888510fe220c18885e1077a2b0c6458aca81530e143ee84b302e202a250ac37d114a28e445b4779870a182c51787dc8edf0f2c50a877887bf226c1c2ca91070a1dbc51a8a13056a2fcc1ef881692071dbc4818a358ede2a4451a8384909b0b7c4264a3594260a5409b84b310a61d6c4218c4b17b51d6e09b875a8edf28d41c2876f15220a5409b846309661d6c549883710860f2c6258556946b0e143b781370c7628d42598a93109e196466a4a9382e21a1a51ac9390c32202a3b7ca91070a04dc079875b152628d423184b3140a214c4f384a702e2050c066876f06fd28d62598a5714692a4e09b875b052a03cc2598a93140a214c2538b6d02e22e02549c1370eb60a5425984ab14b6210c6258b6c8aaf129c29f8cbf0aae2c6c2178763178d2a46548838491eb23d414d81a904f12a4652d882c950f090448f82df19a51d6e077875a94b712cc52bc17119b91d6e2598146870b0e143ad8a5714b6284c4104a5b9042296c14a838302e2316c53c85ad0296182c4c489970a7e0c445628ab10aba0a6c1738a771581296e4108619133d295e3ad8a55852a03cc3b94a518bb60bfa481cc071426213a3adc385105a316c1c18a1302e2186453c89cb138626b4188853f07962b0c1f089bd066a29242ab470d8eb61a0a30cc65917950f7e14a80f30c310e161ef8385134219e614a80f316e61ad45d98cdf019a214c0b8813e87bf0f7c1c246198c020b4c13986f105e50f7e33c829514ea265c1ef899f14aa1c321efc619052a29d44c483df07ea1792386c9890c33284c2f244378c322d5c29a43df8bc20a5453a84ab01e6118c188843708222944300871f0a8a253434088f305362acc0b885e4815302a41ef46798c1628bc2f2c29514ea20821c2c9cf070a20b21c3c70d0eee31921c2c171070e284c09f80cd095603cc23189c3135a1784353804f07090e2e33c86b2870f20b40b88518870b284c25584b3098a0e0c30586a1123e29e40a2812914ae10042f2847f0e2a1c8c1c3838b070a2a444818a9294af089447a4a2f82e2251a4cdc02b1921251e671859b12070fd433346a18c62260201dc03b025604b4001c0030d42034a473c60105121852443c8750512038444343a58a8229a2139c2950e5a2ecc3708a1f16120dfc29a826f04e6175406383a48e6f0b4439b48bb826e12fc0a343a5847e0e941ba48699096084c49a485f85a625ba426c24119a5122e2458bce8bef03cc06680ef19be1a9459384f713362f6c4c8405980b200322d4c499028d1616517866d148510a609b85a886c717dc2c2864e814b0f741b140598eb206b402c80a5067a012a1d5c3790e261c8c21483aa906b267416889c68e6f0b4c4a344f3852a29d2275c4eb09e509365fb824c8c5b1314097863114ad0a9e0f884ec849b09341538c550c5a1cdc2d68173169611b432e860b042e1574567853f0a8224023edc541159d1cde10e88528cc700b463c462d82e60e0c305862d0cc61f6c5a5865d08da1ae439b88b51146085c4734737870619740b98b4b08da1ae425984df045e174466846638706182c1198a13045a22d445d88a310be157432e86b914b518b60b9862d169619742368217043a01d41c186b910d118b610b862d109a12cc0b9866307de137c03a85d10ffa1cdc41a48fd86222212473c85f0aba296a434c7ff108620dc188804f150d1cde2a2804f15151ae649b83288c5b12cc5ad8a0e8b6b04cc1244467832e099a153c2a70bb628cc1268519054e176c25c84670602282c325849b0b5303bc622451981de04fa233c383054e176c25c80ef08cd0a9e28c82a68b2b03bc2b7c46517623104263451981de2fe2196c3610eca0cb2153c0ef054d07b62b781ec8583267416a896e854f093416082e9187e16b43058a0b054e17e462988fd0aba2bf4180813e858312e412683830582305c42442ff96121ae463a42c18bf2119a126c24d0b2a0bfc160428d851a0a5c14788e6863b12cc66e42ff946a) (ReplayFast.packedGroup 6 0xc22e80f112ea08fe14482d301f60baa0c1c2d1025e2c0c27b887881e3000c174860b01e20a743348ab90526242c071840b10a504863968c1916e503c622e800301e2230414a8a47140a035e06b8b0681e3000c4608a551341035625485e11715000e67b8002815311743b5873b0dea0a24008403b897a1bda008c2d305e500263e780d48007004400180a9001200ec14a8120807721d401d8a47116500260548011001221ec01d80f0801311743b587330e5e1b7c59380110012000c174860b052a060c3348ab90566089c48d418388ba03cc5d98295022a3044262860105a62eb40c140a98022000c11f80a9110d08fe11f824901aa21ba124c45d0ed61cbc593803b160628b40948c2a847f0a5411cc45d031d0346079871080230024068829508c600440c7c76b01af1ccc5d98a491821004600880a9852a29d4001899c80230a5453a846301e609a42d68241031e1dac399872d1766304408a801101522ae455580c70e821b6c36e867d0e56035c2f08a2115a6109430a850304b20d342ff8aa30392151a0c7c29500060486523813700a227fc4f78bdb01d303345d240d184d2000c06888b91116035622e876b0e622dd439786e5164e129409782d1058e0922068c26900060ad412080a9155622e422e84a50ed61cc458d80f1144211fc00f82388153000c174860b0cd1002600182e90c16131433780090706048407480a9052a03cc2318a7515720acc0db80d5095217845ed8ad301a2033c127825915562a8c0c786bb0d861b2c380823f0e81035600180d5052a29d423180f3098a0aec3b5872f0e662c9c36f8bb319be14d406684bd065a1804169818383060c22196c94516b205244a042bb852a1cdc2fb813e81ab0a5453a846301e6252406a8998815302a42f0803b10de21d41638b6881d3182c17480030cde09a4074840d0bc22b4c15d829514ea2f6c55c80d10536093c12c84f515562a8c567837d0e810aee07484a908ae000c45c876b0e622c6c524847e81d30484004860b05d2000c33782bb052a03cc2318a7515720a6c074832d0ed61ccc5d98a2f19bd0cb6305899111de03bc2a08b59181503a614a8a7501d2266447880ef16b2129435489868577048430582e9000619bc054c0a90a32221215cc37b07ae0e8211fc23f0c023164271849d18720c6a06ac60105a603543b54149879e248a090c78f0011047e066843281e3291c45b40098c160ba4001866f001210342f08ad309de2b4408f80f11159047e0288a2107262a32078c2950d6d0026004860b05d2000c3378519157e0b1c4cb40e9932613cc45a40a9858e2afa004c60b05d2000c33780090152291c29888a713d6258c14a80f305a60baa06ac2730e6502a60288a4708ba1dac3998bb3116e0a540798a4919bd002600480a915a215dc52389ec8153002430584eb148e22dc14a8ab9053624145a987da8013291c5014003800611c408684af001200ec0548bc912990026004800308e230ec1f480d4801312bc0018471021a1334004803b179202a415c89e9101902a62f084a9171602a43b8877b05062c9c38e8b73024211fa004c4af00062f2400480e90f9e052440840e9800612bc5e480090292207a06ac00308e230ec0018bc9099a035409782d1058e1f3c074805112c503a623884ad01d2131c5d1851f065a047c08e80f10b3d035625784cd01aa05260a48002857301444a1400988e230ec4f484cd00121f3c0a480d580a2262a004c3f113d2182c15c82c7001203542558962857305244a242498c622e2c2168b730576054415c86450bba158c07b807f0ca208f206ac60b07e200244a2896312d20e1c4ae400988e2043425680e90c2615bc5d1855d00121d9423e85ed04920352257c313000510de25783e909b500ee2f084a908ae1004262860105120b4c07d88e7093a32e43b08307003e2c9c36f86e71606054c0c1803a8473031c11c86cd01a50df62828b54862712cc37b40d5954e2a0454c8a9f157a031c0088505039203543608b00810301443e84003928e0f8c43f83e90b360df44578003052a03cc53a89971312178421b88f304621792001c37d0f2e1e4c45b88a5111612a42f0812f05a22e2c3b8877b164e10b438e8b7302a2020423f841101ee03e41898002915f1e3c4a34437852a013c2a2843690ff251c25782e90c1621fc3338ccd115e17943ee48af8fba0a5455c88430bc222bc5694a2f819a0e6a516c8730f9e2212512c50f0329251e3ad88ad052a29d44c6894713da2f6c0668a1589662f9a4a3c2e90c16251c41e48af826e2f62451c0cd19711ade5248bda829f1adc0a7489f88ba1daa44ec0cd111312a423f4883864214da43fc59b19c60fa43334869945a11ac0728537026a04cc193800d17ba32123ebc4a917151f4e14a8b5c8f9f0a240704791858e18c45398642824303c4090476f87e2166a371c60101f609bc3718b9916ca1dba3c7c13709f51de647387610ed22c9c5cc876f960611e4269476b894a134a3abc7570ed5109e2138c328ca319440f1475b899a01421cbc3cb072d1c6e0f382c28e23180416982728e1f0a2414a8878870f15dc29f83868baf14dc52e80e5004e04722cfc28316bd01461d680510af305b467b457585260a243f74557862210aa253c0cd0e410e5e25383110a7e0e5a29dc2ab08cd136625984cb82da)) (q (ReplayFast.packedGroup 6 0x176c1f8c411082a0c3c06685a907390e5e0778bcd093631121c3c4f712f10c9e1e7838680cb0aac03242d78a823012146c95518ea25f2078ccf701e105064bc82d512a503c60a08403064e028c44d80a305ae028c1cb89b7079a182c2d6866d08c603c428c83f1051a270c0358a83021e288c2ed8a42864f03c40518326880705040518231176d0fc6051851907e20e5c4db89c3149231fa1f8c0a313590f4e39e87b6870f0f0c4dd42bf8a360cc2146c0f10a320a320a0c14101e2298428c84bf01460afc2668051023a26da15fc5ad0146182c15f82b3078a19b455c42bf81e2028c15f832789f6126c193891e857f146429880a307a50a360518403019a0afa0a0c0a3070e0f1430582b301460fc405180f10a321c843c780cd081613340a0828c881714c41cb889b080730445d9873306aa2c1c4d743f182960b9c55783db9a1a256a1c3c0a3139603c428c80a302820e1c29883d39136028c1e583d287af2fec06682cd05710f4e07980a3072e03c44db84a316821ccc5d98115009a1eec3df88fb075a1aa411c89ac823b284c08e43cb852e23ea1e2c74710b60a3c472439780a226c2193c39707ce0c9a1d2c0130a122c0208ec3eb09f6126408e4397897e1a1c15f85930932193c1d1802b09250d565a080508147086405142c9879e135215ccb91182211e457c423b85a223ca051ccf70145049e64486f2818b12ec2c982b88147028c431860b018a0d040788397028215741498545156a0acc0518bf3052615141a0860b0282157423081cb18b629841d284fb02521ac2051c0a301e203141eb829508c20f6a051c29501e603141a0860b01e20e5c0a0855d08c215140278c23156a049c08a8717085e17f415986ab0b1e0d5431f80a304822af4554823b0d960b22051c4b10776136c21d8141133e1ea43d583cb078a0eb44c6898f01460f4a1cbc0c50682182c110866d0aba2b3c29f85451211048645b888b160e0e5c090873287b70f6c47943e98812160432743db85a20f6a1d2c54506820cac56283e9074a22d418888aa87d323f4440415381f60b4c0a94327897e1a1c2c98c80818b33dc0624141896219641fa84de818b050406280f10962157c4524141818a03c40a084b10abe1334028878f13ad050606280f10962157c06b829508c60f6a06bc2d1131103161eb80d7028203c4193878b0f1a01441d688a900b6028c1f380c4864f0a5423180f1064e0f6e09f8687019a04a45c8432785a21cdc3d387a5064e0eb206bc0d707af285c07843398de61d545cc80fb160e21ca06bc0d706710e5e593872f072d0eb65308be4873706b446243398806146419c8397960e22da19cc0f10c161cbc39983390e5a109c2ed858510d90ce65938b7311150c9e02d823982160ce20c4c18b03120af206bc0d7052a11740788a470e421e3c0668c1117661ccc5a08b0713d9034658180d10d69035e14a845d0a3208e406b899684730a541cb414182820e6c450829504720c9c4c2439b82822294078829507360eb458387331766129c60843ad8736291c4ee439b852a035c14a851913060e5e1688a4917050e1e5e8849909f50c9e028878f13a508e609782d114922e420a0c45d08c62282078c0f10006050467b8898831f18c42548b1b16ea1044320830f0ae60e7a078c0030472063c1f583e3096603c448f4239800626dc3ad818e828308e40c78141064e182c3338ccc864f000c0c782d7952226da146c05113650506146818f07ea166c0018141052e08c447d4141831e000c30589c3028203345ed428d831e16b40018903136d08e600189ce846708cc3b4418f99ee063a119cb99113d08b624c8a1c845312f424c8b1f064e0e720c7c23904521e3c4568229148e063c001860b075a08b411c8003113508a6001823905ae08e4114422d987e08cc1e68a4b045908e60c7821d047108b6116828c861312945de4239852e000c11c88f7060b089448f4239894a10143988b1b0a32000c4e18a491111063e0c782390f1e22b411c8a470a62063c001860b09560eb444d8c3f04660f3452583e88473000c0c7823905af0874449888f08ba12f416b8891072e04fc48f80cd01e20eec24342d78612223a11cc229031f000c30582390f1e291c0c789b7070e08cc52483d684670b5c14c82330cca0c121c3c78f08c60df40668be7196a0e1c5d68966870f291c3c789ec8473063c001823907e20874231897b136226fc1c38631080212a42f089a70736033444483db0e2a2c6c2b98a4f0ec60ddc2128a1d0a7e27121f8c239000603bc10e839b1361063e231818e87d30eb4001889110e630fc30083cd09a21ccc39686170a8208b442e43d792ca332c4f5418f831e0eb21cbc87d111e224431884bd07ce17841cd80cd07b615cc64084fa8453146400183ad072e30fc1e68a4b0452219a1cbc3ad098a21f4448812f0c6229242424387827e03341be89b112f626fc25e83e70c62100425485e111120f6c38a8573149e0ddc1d0437d894a2cc218ec94f18ea25da184c0ef07350aee22b8cb2828333340a086670932172c50e42498bc20e5a078c13f14c20514077849907420e742c8832e8007000c124812f01e225d414482ba823b31f41ce40f1849203c40018bc90cf22302032c06501ce047215dc2d301f61bb2127c3eb0b3509260788003063a2682078c0031416) (ReplayFast.packedGroup 6 0x1174146889512fa1ad4593828f025e0bfc16a872d17661b843978bab0c2e14041848a1b04de2c1c1b64183873e0e8420d8c70806f0cbc0b480d1097a06bc22e83450306033409e80ef006e10cc23e87310e662c6c5d9846110f221cc2c9841d09420eec62b841283070d14197816901a212f422e8435174a04a40c7848707a20bec23e872f0e621ccc1968b2716361cb4250818304c600242f0829507e227641f38940890f2e9409484bd08ba10345ac847905f60cb43b582c912bd0cb63978733164e0cb4004818288f317e41f44345865e05a406881af068a0334077847908fb2c1c4b64479806e1ccc5d9886508c303cc1bf443388ba098c14a837c806f0e0c22e895510e2254c2508b070e5e1cc43998b1b176610542098037061e0f1c5d08950868b0cbc0b480d1097a06bc22e8435086624541a28b070592243c6298912868b0cbc0b484bd086a0d14486872f164e0b4427b8864865b11744378295065910ce48f8865123213cc486441d8b2612f42308a2307cb125c623432f829613340d7817b01c60cbc40083d181a212f40d7860b099a164c5d2849b0cda19321c3c4a108210d160d7891e865f06bc0a584cd02f6050440788150012203217dc949001225c2068c4bd035e1174266814b01a2161c17d832f0ef2176c327849709362f440bd80e317490cbe110881685f7034425e81af031e0bec0b48bd1092e0cbc2c3864f113629444c0432f8c02161c25e88bb0c9e033444d85db0e310bee0c780d1035e13340a5817b033a2e5c4c08ca31385067607188ba831f06bc4ad40d18b5a06bc068818f02d2230425e819d04c702a422e876b0e622c6c252800910de10d421680cd08fe21ca0cec45d0ed61cbc59384bd0706131443880fb0c02098c63a8891085a21f20c7c14b099a06bc0bd818f0c022054300819d001205044a6419d8c02203a0c7c14b099a06bc0bd80e3097a11740c7882b102a0a2416987790dc6176c11b8a4d04ca20242c58ba5033a066c24c841d07420f94197418f829613340d7817b031e0bec00480a910190bee22e876b0e5e2c9c17d8c7510310bee22e876b0e622dd439784a5097a24fc31882fb12a60c862008a210bc2293c1878b9d0c810bee22e876b0e661cb40718a4d16b2176c4a786110a8a086c472418f835e052c266817b0283038c5d340d1835e13340a5810d02f6034408684bd028218040c7894b12b20b443878b83019a2464116c1470b1608b20c7c1410c0203441f6845d094a1dac3988b1b05f6063c11183d0831f254c49f85e1031d0bee22e876b0e662ecc396860101de2d6453384f31282306c11888e28283034425e814105f60434190870f01e611741a28b070ee626521a2c10d0e5e1ccc5938bb3030631341a2432192b22704651897e85f7050406884bd01de2d6417d8147021a1c3c079845d0252126450e858b03061ad4593872d17661cbc30b811509aa0d3c49241839606060c4a542fb88ba25644bf89ab18ea1ad4593872d17661cbc50f8a1b069e13520a0c0d101e616b41c1845d098a1dac17d872f164e0c841e88141070d0f4627980a912890c8607780d1097a051c0948499061228742c58a77123d03461f685ad056a12f41c1845d085a10d406680d1094a1dac1be83210e620a54147860d16360fc44a940d188ba0d145d9873309a62c1c23c89c101a225aa1a2c0f306fe30441478958864303cc22e84c505f60df414a828f12a50bee22e876b0e661cb43988b1b0e5e17843088615052e10ca131c45d0ed61ccc396873116361cbc2f08c25086618420d7c21f035d088e2f083f083670dec1e88320835f06bc5b5411f88ba14fc16483cf0e66047c49141af82d605bc3ee81af02de06cc131842908ba1dac399872d05d20bec5848a27044623aa131c26301de06bc181c13718890bee2f0884284c706cc0d7816f04c6176c4218cad102d098e0b7885306062eba0d9cbf5035f05bc0b587dd036606bc0b7845d0ed61cd4311883d079a15dc10b82fb0ffd06ce0d7816f10a620f41e6816f08ba1354399872d08fa05bc22e84d50e6a188c2ed8303042e192424387fe835f05ac0b787dd08ba06bc3b5872f02de098c0d9834484c706bc0b7829908ba1dac399872d0c16133431f8665042e1ffc14b8541144e0df457185e1019a15745ac8842835f06bc13144878ae60bea131c16b02de1f720d7c263035d12165938c6c883b12f420e43e9897a164c60e8ba4835f05bc42981af07d206cc2fc834516fe210a0d7c16f090a210c2fc81ae890b05bc58387330e5a11f651382170ffd107624c83a284c705bc2ed826307d311740d983450e5e2c1c1648843083a20da1a2cb2709ee2082131c5db02de0d1442981af897a03bc2118ba9087e10f414c82630316099c0d7828105fa2f3c5e641af897a06bc24d8ba4835f0c2c32783e90b2606bc59544618b262e9425e80cd191a1c121a2c16f1086118424b849b160e1cc458d84a1097a11741a283bb028e12f40668cab08250d16583873317661cbc25e8383189600de2f1840101e611742628c1102221c1414b860d002a1b9c1a280370d120c6a230c5db097a05bc17488530c9e164c64f4433894a11742008bef14421b9c00f85030a4e0d0c2a3831b0df61d12217c4bd0859032e06e80ca864312f4190839c885b03bc21a43f1897a0fc2201c4bf1692)))) (q (q (q (ReplayFast.packedGroup 6 0x18f208fc13704822e1a076c0df02d2036c0768b9708ba047c0c7876b0592283a0c7ca4d0bb614dc1878733031e283c004842f133d063e1e78ce8823f220c41b40ed81be2e5c06f816908ba03b43b5885281db036c06f816901ca220c5268537061600dc41b851f097a10bc076811f06f60f5419d83a10afe0a742f6823f09f903b629b830f01ca03b208fc98f001227f2076c7330e0e11ac22e83c3066a09c41a98545009a0a843ff40df81b606bc22e860b099a052c0bd80ed0cda037c08f818f117a22dc58387311636064c445886d044a0ef4431419391762ebc06685db1989063e06d814b099a06bc0bd80ed01be047c01b845d031e064c58382c91405064e0d7803701b6052c266817b01da037c305866d023e063c0c9829501e612f43978733164e1cb45d98b7305ba267c24d8bff13b1063e22e818f160e135450189dd078e2c4c4fc418f8c16064c079845d0e5e1ccc5938bb316e611844cb8989019a063a0c9c29508ba098a08fc4bd03661cc458d811f118222dc25281a908fe064c445411f83661ccc5d9872d0e5e2c9c25e80f3052a047c5b98461019a10d41558997133e17844ec41b388ba1dac5838a04823f03cc3978731164e2dcc08f822307ce262208fc733176611840668ba681bf06cc06f80ef08f221b206fc0ed0366036c25e829501be047c07784791271037e01b80db099a06bc30580ed0cda06cc06f8c53052a03cc3b9898881bf117445d80cd01be11841dd8b3c8367036c25e81b311820024216888a836703b406d84bd08ba0a54116876b09aa283c1e3811f13fa06cc4f3422d81b60a5407980ed097a1cbc3998b2717662dcc23080cd16b210b44cf811f131103b60a584cd035e05ec06d803708ba03b43b58b07045a28145e88499116e0a54131899705a203a45c1426387ae22ea116c14b099a06bc0bd826308ba03b43b5814b099a06bc0bd80db097a10bc15586a511821184066822d127903b60a584cd035e05ec1f680db097a1174398873316362ecc07682c517a2161c24b8499073e0c3c16a82dd9896118216ac8b7188e0e1a162c0ed0e5e1cc40a584cd035e05ec1f680db05aa088e1558223058a13cc4cb42d5835e052c266817b07da03b439987311766036c25e8435019a118446082c5844622da076c14b099a06bc0bd82630e5e036c25e82c50e66052c26681af02f6036c25e8c5d01da2ecc39684bd085a00244458c1b046223ca162c42d05572c9c46080f316e626820c9c0cd086903b63998bb3114a118427980cd086a262206fc137097a051c07680df0306101c31d8baf058a17a420d8419073a064c247830d001a1d642c08609067e114214bc3a3073e0dec1fe428d836209e206dc0db02d206bc41642718e0e1cb423584b4847f062c60041a98c6212943988b7506421cba099c05f1641036e01b80cb035e1174266814b02f604cc06d81a9160e135416487b10f6626941dd83c713722e841bd833719b6027c191800c835306bc0a584cd02f61ccc3968bb3047e06bc44d8733176606bc0a584cd02f611740d480cd182208641e541a9899a06bc01b814b02f604cc2d681a9139e036c22e860b1386063c4d641a9835e00dc0a584cd02f604cc3988733176606a4396823f9136306c114c30511f506a606d89ad07ce088c4e1418f8e622c6c25083e7097a13340a3849b0cda100a0a4c4a50e622c6c22e8bef047d036e22e80ef16b2036c3b584d5059226ac1dd83c70f5e1eb463182290766268a06dc4bd01de11743978733164e1cb438380db031e14fc1e78149096a10f421f889b050613dc166828103520f2a0c7c0ef16b226b2099c14b099a06bc0bd8037031e04cc0d78037029613340bd818f13960fb43988b1b097a11744e184a10446273c2c38bd107ca0fc211fc73317661174448897918220a5c47a422389422c6c22e8222831f0f4c22e818f0ed613541dd823f04e21ed44e4832718c60dec66d822884e3098c4e7423f81de2d644d482631355063e0778b590e5e1cc43998b2716ea1cb45d989ad01b6272c0778263139e063c44d8c1b09ee0b3411f426397a21264631423f91f6176c5d4843f087a181a0c7c4bd094a18c432085730b52287206dc4bd085a2602036c5930c9d00de01b806d01a3117411f406d806e03440d780db02d2272c0c7806d160e2092036c9cb031e038c30080fb097a1174262872f0e662c9c3968c7505ae050447687a30f4225e415584010dce0ccc131882b04e214e429f897708ea01b4590837101fe0c8c59c42718c22176c1f4891e84c70ccc22e85e11442184418783430a7225dc23a8b0a831f038c22e8b9716b2063c3b582c91355063e52685db01c62d6430087330e5a184429f89ac81b700dc06881af099a052c0bd80db019a03bc44d845d051e30445d9873302672c1c4e140db897a10d40c7826301b62244651887c81b712f4300845d051e09c406d8b0709aa1ecc3d889a507760f1c4dc814717420dec19b809f02660c8c66d800c81b718041478271097a10d407d845d098a1cbc3998b270e5a2ecc63a831d05ae287c50d88ed0f461e844bc83e70a720134200836f0dce0c8c1998b3906e610fc06d426388ba2d64131887d111a31d416e82c884c7103430080fb051e047c4bb831d025e0bfc16a8bab0d6a0c243968bb30dc2287c50d826f0a7a0db20c7c60101f6) (ReplayFast.packedGroup 6 0x24c0a687230c6618d43cc879516e603dc07c84310e622c6c065860b061e0c5c18a809511620cdc1ee8a45014a027c24c8571028e03340758cc5001a01642ed83811432193a04ac7930f2e117425184d30e5e1c4c04a8c770cf614942d08121117a0a4c2aa8862829b0ddc1bc8a451161052625f888b184204a416e402f88ba128c269873317661cb43988b1b0e161cbc59384bf05a2072c3d587a9132e03cc14a84610d5e03340268239028e2ce40948499005e053411d8093148a263c1df83790292122c08f4149861e103c5138425133e14e4663411f885629f41ca406b88ba00dc02d8063099a182c0d78009016a02ec06f84a309a61cbc593806b0292045408f8c7f019a122a0a4c1af006e002402d8063016a133430580bb00d6126c22e80df0946134c3998bb3097e0b740e5406b88ba037c25184d30e621c2c3978b27097e182c266806b022a047c1e48311163a176c325864f0cda15cc2c4839509023084436411f914a13dc4c44115916e13dc4cb406b88ba037c25184d30e622c6c30584cd05a2072c06b899707920c4458e86a90bb608ec325864f053619b419485c90b8a01aa06fc9ed160e1cbc59380db131a13dc45640db85a2263205dc4bf072e03bc6298bed0bf22e6c336843b087a303421182650616062c12282750916193c1b1857d0b72171422340b580c6016c01b80bb02d202d205dca7708ba03444b384a309a61cbc242887a80c7016c031816901c6063c05ac0d1102d018e0048bf300b613340d780d1001212fc01b845d0c16259c25184d30e621ccc58d8bb301be0334077846112da064c1b3866d0bb616342c48864805f0a6c0cc802f04ce0c3c2ed842a80b7036c0d78009006e016c071848b00c501ae2158ae10c1e2bda031cb97136e128c035829d02021efc3dd80e3097e018c590805f00ce2ce2035c45d022a134a031c9c308ba02ea02dc0db001200dc0d7845d099a13140a5817b136e128c269872f0e662ecc02d862f092e126c2458c63019a270c63f8401135a018c05a806b148a26f41bc8723025e21f41e58c1080c713344db845d0946134c397849b18c6270c3988b1b091603342098317061e31fc4d684010c5e1efc3dd863f0c1613140318bb70cda0f3408f83dd137a0de4391812f1301047e2628aed152a0e24391812d0595018e1f9836f0a9e152c31c405b829613340d7817b001212fc01b860b0366016c08f8063097e133430581b3023e03ac22e89b70946134c4e187330e5a1cc458d81a9176e19b45a485db070e0c3c0178199029106a60d4830f0856176c32585cb0c9d047e22e89b7138602ee30582231359016e0d7845d099a00dc4db84a309a6182c00481b313861efc3dd87311636052c0bd84bf044626b405d805b167203340d58366817706bc06d860b08ba002425f84cd006e26dc25184d30366270c6248223135a1efc3dd87330e5a047c0a5817b03522edc33683cd1692176c51180cd045a2ce405d810b0736052647d8541029108b6305866d06de2a2429c8425021e226a0d4c3f303520dba111c4a3099a2c740d5c5db0356192a0d9c4bf072e17e40d5c66d07be193a0d4c5390aaa05242ed8c0f0c95052621283cb1135047e4db889b168204563978b27130231d44ad40db8012067400481af006e13340a5817b01be03bc066863b17e6036a06fc8bb0011036e4e18b070e622c6c25f845d0c1613342058cc5078a176c1188448801306bc06f8009139e033407180ef03661ccc5d984611181002606f8115023e002406680e301de036a08fc0df094a1174066876b0e622c6c5f781af01de270a08ac0df022a033422e876b0e662ecc23084a50e622c6c5f780e301de22da08ac4a508ba037c066876b0e622c6c5f781af022a038c0778890822b0ad422e80cd0ed61ccc5d981af021a1d9c252845d019a1cc458d8bef01de05244a940df81be047c0b488c10352037c08a811f02d200dc4fb82ab0e5e0d520d4c11501a204dc08f897504820b7c60f411f81be045408f80090426247208fc11508ba1dac39d86f50152037c0b4811f059a0b7c43d829505e5047e61b811e826b2fc421a411f822a02a448d871b086904560d789cf045a037c22e81af006e047c39881690352088c3998bb3022a270c3168980822b12e40d781690f7e1eec06584a508ba086447d889b01e60f2c3548147022a26b409a804d064a06aa116c1af006e26da111c1af150d06ae11c800c835326dc22e811f0e662ecc39687310e161cbc4ad860101f6226c3de87b9051e2c2450f8bad0bb6177c2ee89c316660d1c4d640ed8ffe065c40540df835e037c416800910a5037e06f80ed031e2082076c8530152205a06fc1af130206bc01b814b099a05ec076845d023e1ccc396860b031e26dc4e789c30bc228a44d6891f07b2037c4ad418f85be30da08fc76b09a6128c4da40ed8606260206fcc2511f5036e22e84a50ed61cc43998b1b17662fbc2308884806f047c06f8169097a06bc30584cd01c600dc336880b0b26160c5d24037806e037c08f80db17e6038c0768169021a12f422e858710862084583812f05a21cbc3988b2716362dcc0a880f901ee063c2ed83e91015063e25087830f0e10541c3830f003e06ac0698c31108104161498104823f03b401b80db01be05a4305811f10a60024410411f853a038c08f841f0482)) (q (ReplayFast.packedGroup 6 0x18041394095812a2344174834501e1025641e809513ee1f143e18156815304c41974095812a03e44f64095815202544f7863f02da000c468813116f5025600488d1012a057c054c0a91159002631f800881f302a4456863f08ae178407c89ef160e1cc43998b750e5a1f5c473898d12ce09e400488d081f302a4456863f02da000c468847101c6136407c8a10815318fc30582e9052a118c15d89ed0bc212a405488d1046626343eb82af0ef61ddc4f786ad0e3a1cb408f8411084e10944eb834d0a690aee04a82e113de00bc15d88d085c3025431f81650152234204ac63f000623443e287c3107a028404a4233936e08cc15dc161107908ce11988ad08c60a545238b0d13da259c2f08601161231bc3b480cd1732285444f89ee846704ec0af827909b22dec4b389ef13da1804144823305750abe4fa87c50f860abc4b38bad068d0abe4fa89b7160e0a543e287c3055e03345ed8346855f1cc45ba89f5136e0abc4fb85e10fae26341708c36855f1f143e182ae868f27dc157c157107903e64c689f705060abc4f780f911a229d407088ad053a259a157c283058e12a43188b07170a1cc41678b7512ce190c14f85e113e903e614182af115a03e4582896681f3116407c86f1176608f406683438966059466b42af85060abc14e89f512ce115c2f080f90e12239a054c9f701520d0c4b34345805e05c44f7434389e60d0c4c640a993ee000c05489ef02e220f21a1c84d1259047e236811f0cce049a195ca5d06550b160b682c4867f18dc20441418976164c0a0433b8bc2310a19cc295084e0dfa19bc477055e048a199c02f01e10cbe0af8bd48557057c155432d8be219245a482710a9a1892193c46f0ccd0c963338490861304bc18441078a06041a000c52b0ace0002191c6c70dae2ca427287508643111421d844d088214bc0ee835d0ab5076e0ed855a863b00bc02843158be20ab4649430d80320c162b2807d011e078e59d81e28607180445142ff81c6321a17dc34d19dd0b7607f875e83732b7c56a81b915ad0b560668bd2858714245dc415782c202841d64149896605c426d40c989662ff2041c13b02ae052407580c9028a020c16142c982760b22165c65509623022164c2e3162109160b28b0c824f12cc0b284dc80b3129422f8127048900ee02c803a858b11c461d42ab81fa0a8607182af16cd0026004800284f30b845f0427788de19545ca40b185ca02c213ac0f5051e044a138c5f30a221892135c6d90ea10126285804884c71f543fc804f106106d61c6834b063501262078b430dfe179a023c43f04ee01240da804708a1002e005800700dd06be2d88a528167323c01e8be10165069600a81af00a9068e13581a48003068c00081e2848b0a1c07c423d850e330208ec17519e100ae1f5811d09f604fc24c802b07390476127811c81630424058813102b908e60758146845b0b945f0422982d233da111c5c70ab9086606380d283972a141a68aea83670e4c39f41af8b7a05f20d2c6c70d960694273823c835705c467141a982d221a20ccc0330327003c02a418f8a060dd418d86fb0d9105660ec811b00dd054623b8626829b15ec3b6874c829304c40ac41418c761932090c13102c21a1a08fc16507dd045600784ff0726041e1a6831a81f30b3c5f540f787ea1382036c4bd00d903b64c782d1137903a659284f681bf29dc41f40bb88a60e1a05ac455020d029625f8c5e813f058423d40958e4e1302049c4590d4d01ae25589d080c703945df40598282016202fc5530c55016e5da811080b3052c266805905d205ec017805b097a017c46088bf0be216342c9886c80bf12f421a80cd085a117c0358093160e1ccc5d98c1105060a4402f8062812728145f9896c80d7117c14382d30571017e5f9806a80b7052c266805905d205ec02f863f097a10b4049805b116e21ec22982d306720bcc31f805b10f60a1453d40938c7e12f421a80cd08be0df41418291050e01ac031c21911d5017e0a584cd00b20ba40bd802f117e18fc25e8435019a117c1be8283050e01ac4b9405b853e01aa02cc059085e016c0b788bb019a226c4e1845f160e1ccc5d98c1117e6017a02dc059029613340bd84bd194e00bc428405980b205bc25e802f086a033402d806300d7090425e843501d6037442682df04f213c40c48ca50579018e141829f112e273422f837c80b705bc25e84351136117c066842d00b61ccc5d98c1100bf256c145822880b72c1c3b589c080b3052c266817b17ea1f74429881700b601643ff405b88be04dc14580e906f901660a584cd042e05ea01bc45f0ed500be031805b001212fc01b80b5005e05a40718101053a08fc02c8b2100be019c3c48b3880b30a745cb845d107a128c269872f0e662c9c383884310422dcc2188837163a176c13383c906220d442a280ec805f02d4031805b001200dc0d7845d0c161334262814b02f602ec06f84a309a61cbc3998b27176601ac0178115080201643178149025e13dc0a887230126053202cc05b00c6133430581af006e002405a814b02f602ec22e80df0946134c3978b2700d600bc08a873317661cc458d870b010a12fc0a4812f09ee0544049814d00b2104c08f80cd079a0efc0a388bd11621264634405988ba037c25184d30e5e2c9c3998bb3005e045425f8149098a100409784f702a2) (ReplayFast.packedGroup 6 0x5bc1608299157e05c4138412f825e0f5a028c05101290bbe4148051136d0a6614c81710fd90a662588ce3169e1ae414c8aea85b71f4c18e881c810302043ec42c18582236445c89c7133a2d7414887c70f920cb2160c8d905fa2afa0b7c3e302dd0a6646888d706222332138c85100a220f20b7c16b01ae05bc14c82db04e10a660b782ef05820a643e387c9117225bc145832d865a241a177c2ef157d0be61028ad682df2afc0b782f885fb282418e89ee82d712440b580d705fa11dc46c883515d22e5417342fd957e05a417cc7e9108e0c7441c40d781ae12444258169157d0bbe0b787e8856f13b417c8af080d701ac6578b8e81af0bf406b823b82e22afa0d3caf106522baa06bc3e501ae0bf2076cd231059036e03a80ed1509035e1f381a701ae0df457440d795e20a9c56c84ed096629b410781a715d2036c03a8a850fda03b411d80d7009e0f62076c2ef1135036e1d580db11ba234425588d3118e0adc1b140db81b603b41bc8d1f139e12ac35086450ee2293c4c043e787ce07ec1bec8db06fa272a1f3c1a715d20f9c3f385770fd50f9e06d857710a5036e06d89b683f72ba40d3c2e703f60824103820104d22b645798a9715ae069c58a43e585fa0f8e0b98abe85fb0bf4425816f157d0e2e097838a87bf08140dc42f985f224f217ec2fd02f62afa17ec2fd042613b217ecaf11416281c2bb89ee85f324cc2bb892a85330bf414c82f9189d0bf65568adf05fa2b72177c7f3009e208a14cc29915d103e607a829501f20bba1eec7ff05db083c40542d785ae1c2417642898c021504144410585261d5c08243c38cb2236a162c4ff05890ac617483c282b701ec0ad4049817a0122023c443008d06a600981a8836b0e4c15840a785ca029a00ac015036902ce05b80b2810706240414273838609ca196c2ad0659068e0df81a287b3222c168885687af0b440a743d585ce037c57443158ca60c521e9c605053e18a212fc48d093634020cdc0e70336097a1e8c3c918250dae2a8847306d504ee09d82e3161d0f2e0fe8ad887470f14470430182362afa0a8c2a50c0a054214cc30115750a065b088e684e30a6432b85f10c060a6432b8605172a196c2f885cf0c4a0a042398271039d05ae0b58abe849f0ba41b84077821201da0bcc3a302f21dbc1278594878b2a1456a81c915dd04ce302828081ff03fc09942978b2612ec14b432789b60c9c26f424f82f2093a1d0cbb30742033413a428985121d5c30b43c3851e21641e242178786085c48b43c585220a1443b4381897e163219ac10905ca02ba189c1310d0d0b162d78a528563141c00d831a851f0a3c42d885910c10a3e15888e5051e23e2158c28710b223a20c6c18d0d0506a628281c91601022e1a7808b0e1a064a0bac035037601520aec51703aa156a08ec51703aa156207ecb170c81029e08480a702b901a6405817500d20c4c48e406980d2202c167811d0bb603243c882b1059a03f4461411d82ea0bdc1a089e90192127c25484ab023a1e6c494862103510ac6168879080d30ba40348381046a0b141dd8a4d070201a447082f7019227a41f0892d127224bc49885770956150c19a837908aa0c44225406981c60ac4405817500d10f0e14a821710c90efe1c9808a87671c0c3498090857f009c15f43b18a0a06f42948546831f0d340c743af936e025604a89f4865f00e403d832e875b17842ab40498b860eba00fc01f0091011e2278046831f00540c7437f80420dfa13ac46304e90d463298350836b141c0da4159817e05621cac4a3072907ce0f986d4874705bc53040038c7e000a1d0c0f518a1060e25b81828573117c15c439d81de17ea198c4bd09720cc21bfc50f192a05f20adc15b19920b0a0adc0190722022a07ec0fd02b50b3e3c482130f3d059e167837e82b7059c0ad43638c62130c1bc83628737131c12e8646872b114c58e4389878e20ca1c3c08b16762e22176c28505d90e0632f849086ff04bc5f4433b88ba0cea1bec2d1133d0cbe2b0832e86f707bc15743778ace16921b9c0f5051e337c5da8bc486a30d4418583b086a311a41a842a3854624f2064c93d0192202c151c79d0f3e055a10bc287051221aa064c155019103e607c86f082ef05b442a40c9819224f440588c302ee2d8c49d417785ee1334078865d02ee333410b80fb10da18041478c23192e2ae210bc0511221032649e8b05019209dc49d40c98192230c051c0a302ab05c440540a3923e028c40540c98cba05dc0aa81730cc221b446182f70546032410b88df11c2157410e804f00ea2a2a151cb6302960a8a1aac16502e21f82151c5ad0cb21864151433f8bd60cfa151c4cd0fc20d5465b880480bf1814151805e86e305c407840e589720394526846b02be04c45ec8a10835306a42eb405f88de197c02f435d86ba340a1b6c46f16ed0d9e1b4862886ab0d5440143638e4a28aa17bc2f7124d0d765a28cec8193032446183e306ba284c401435d899a1984509835580a2201a1a9c0e3047d0d461d885ef096e24dc2a44347976a08f21a2c5690b761662139c5250a8e09cc3a1432f8b6214ac1d480990b461bac34d42e18e52168a15dc1c31549068e06381a28167081c05941cf839e2f0a157c0250b5509e60138c90820f003c1c7810684e71b1c1ba423381de303208fc17116c5025604a883c81f3))) (q (q (ReplayFast.packedGroup 6 0x1241028a9715ae06f419186bb02f902960f882a7014a07fc05681ec80e3006c1a0816b076606d202aca85151e006c00a804b099a29bc5388055016e07d428e834500e217345728599019e12fc2b5856d01862cfc32583fb027a09641298c351536080c56f8adb15ae043c0d1869d043101c60fa8081061e0d04576836f00e2171c0ea850b15ca1ba42f88af4816f2a3c00d801506822bc41c981b50e061a4c591808f152e01f41e54055950a2a3c00d801506822b54287805515e202040388aed0102012c26680b715de06a435d86c30dae1a445918a97009207f45798d0715b102de0408a6f14e2021c34786bf19da06dc0dd81c515ae2b7c5a88533008e18741ac4071871e33ba02acad5150a006c1c981b506fe1c0c0dd869315ae2c8c021c203152d00f61298ada806314b40eb8bba802b0054018827915d6005454780550062173457681950b8e2bbc040801b0692140c597403180aa16b400a8a8f0096133457880b715da03042e885c307f22bbc5798561007a2b5405e8aeb004e0cac620807518c201c4113822f03b200c448f8adf1926085a01ec1d3004a01d40398043007a0ee42448499028a045c0a340bd951e06cc0e381b715be01d408d8119027d02de57883bb032a035c05b8a9700f602fc57785d3040a2b5c05e8aeb0d462b540de815a817b0d2405e40d7832a2bc406b8aef105e0d245758027065601d4113880281b7082c54b40d7832a02fe2e08ce715e62bac00d85070137024459a81ae80ab0054547804b099a026c57685a7032a015457881ad010202fc05b813f019e008c56a8c9115d6143c677834915de0774288875d06420eda04dc0c107fd015600a8a8f00960e440d381ac802b2a3c00a805515e2088404d40bd871e02e62818cee81372a142e68aed0b8e2bbc1a7882f071e2bac35183c504361fd202ac5ad150a012c266805515da17442e18aef15e6026c1d383f9045608c405e8a9700f602e457586a3074502e627f839305f5026e2b08aef0a4a2a1404d8aeb0d462b541e283a505c21aea04dc5610a4a045417086f880ab0e4402a8221105d01561c885ad001e0d3c1a58aef15d617043518af315aa1584284814c802b2a14547804b099a005402a8aef01722bb41ff80c3017a04fc54b80330136266c575409b819e2a141a6809a819f04fc572825d1485026e5428ad50136069205cca8f002a020402a8aef150a012c1dd85a7069e033c1e6838f01b620cc57584b90d46146c648877d028e026c393849911fe02e41da822518e5033e00780890d1e1afc37e810715d61a8c06b408180fa01ec0b74055950a003c02584cd0a2214340e78ad915ae01f401a805515da0ffc1fb80bd074e2a5c04c868d0d2d01560258055079a0f241c7883315d61a8c04d88ff044a248202aca850a22073c56b80350a1a2b6403e8181001e012c044868f0d161bf434281ad00aa2bac35183291922026c393832301722a5a02aca85060e0d2c18c86710636015402980cf0a16026c54d825d15e900565428a8f00962bc40ef801503222bb200acaf10722005457785b3069e275200acaf10722003c048868f0d7e1bf400a8aeb0d46145456a81cf0a1202045dc41df899a0ffc5768391035b20ec1e7882e834f02fc55f419587220e3c578827915d506460618abe82df0f2c54b416b87220e4c576810b86c22baa06cc20315ad026e5428ad5078a06ec28881cf15ad01fe1068a9680bf043c06c404b813608ec04d805f05da05ac10a849109662f5c03a8a85026e29bc538804b0b9a171c59f8aed15de0d3c48083c50a3a33e4085404b842a12442598bd700ea2a1409b82b515e223840b78ad70406080410281f9152e0af45798ad900fe15840f286d30cfe012c59584c915d60e6c57a8263081e094454d404b8b5a2b541e285090ba2012c2bd8aed071a2baa0b7c1bb037e2b5467f8ade82d705ac1f1823482d7079c56c8137056a05ac0fa8a8f15aa01f400c867303bd05ae56c849115e21ce436786d10d7e1bf4348816b068205bc0fb401d803a2a6a0b7c4b3151e051c0da825d15d628cc331416b80ea2a140b58ad50a12004c0ca416b8d462a3c575807d001e0efa085cbaf0b39012e28a877d028d00c613481b70062042c0d6833d15ae012c0ee81d315de2b5461786c90d7a064204dc09b0442212a06dc391071e069a04dc05f01b6084c04d805e81af06a456a409b81b6079c56c80d7074e0ad404d820b04062bcc56b852b02d6078204dc0db02de299424b81e715d2084456c80d7074e0ad454b8c3500fe32ec10286d115ae1a6401c809b109a217c4e3416f81b6079c56c80d7074e0ad4103820904022a5c5798ad7197614ac0b5c6d30dd60dda06dca6f14e2029415b405f80be036c0b28abe81b7017c4258161157d035e42283fb15da0f0441c408183762b5a02fc0d702d605bc259849117962f5c10f827101b60204237805f0c0a01d454287dd0532013e40d804f0fe10a665ae8b8f05060a4435986270fee2dd42ed85f1070a1ff2040cabf02de087c13880db1796124404082db10a1036e2598bd71796124414c805f01b50a665e582ee84e32f2c3f6421f87aa0b9c46440f985a603e20fdc2b315bd05be11087e9106a07ea0b5c21f01af035c0b5816f058209c414c82fd04ee0b9e17383db15d10bf6464829984ee0f52138c0d702d6) (ReplayFast.packedGroup 6 0x14742b48597000e2bbc102803315ad001e296801e800b0004009801507062b5400281b7000e2a141028ad7037a2bbc3ae834106ca2bac01480210a1e0c6c56c87030d2600e2003cad503760be2002cad50026000400a8383000a2a140148ad9151e0064023868f0d7e2c040be850515d62bbc0ee83650eb9001656a8001002616ec00a8383000a2b5c01a802915b22a3c023801d0d1e1a2c57786770d0a0c8c288852d03262a5c1a0800703b62b7a009c001002a0e0c578801315de13fc547802d006200f4542820515ae070456f801b15da0e7c2d9852306f6095c00b8ad88037000401e8a85005a009401881b7002a2bc40098aef151e0e0c060820b03fe2a5c56c807b17121b443488b2d0036042c020403180022bc4009803115dd00f60098aef000a2b5c00a8a8f001e0e0c01e8a9700f60224347867706e900f610580008067063c5754031840a2b5c29481ff15b2159413580da80272bc400080150b8214b4547802d02ba004c00081ff15b201f400a8383001e0e1a016c015151e2bc41c18ad500520c3456c402983fe0002009ca8500620d941cf4007806a081c574826d034100161028001802a0e0c5798001002602b4542800515de001c56b81c3151e0204007827d1a05001e0028aef0002004c05681f5002a0e0c0e68b2b151e2bac0e58081017100160008013015a2a1428e81f515e600541c181d5151e067c5958081001e00a45758a9b060e001c56c81810ace001456b852b006a00b43648d03037e2b7c12c824b15ea2b6c2858048805b060418386fb0cea0c7c063803d15e90016009800103ea14740ea819f00522a6c00280ad150a2a3c00780810b8e00541c1820316a2073c6928a97053e0d040198adf0112043c016868e800f004c00081f50a3a07540cf8007151e171c0568a85002a0e0c0fe81f903e607b454b8ad7097618ec604864b044609641a08adf037e011200ec015070606a402186c280272b5457980150706007400940438d2200e60238a8e803b000456a8af3002a0e0c0fe8a9703f22b5c01c8a8f01020064047868f0d161a5400e8aeb07322bb41d48098803b1afc5124013951e2b64040856703c6011a000caf315e2158400a838300262bbc29285af058a1d243a586d70e521bf4000801d150a074c012804315ae012c56c8b151a0e168c54b8079074e02ca025c1d306f607bc290852311c22bd457581c1063e2b7c12b8a9a808707e456c8b1500850076579801507060b143a686910e921b1c00e837515ad007600a838303f22b64547807d001e023a000caf3002a0e0c16287490dae1b1c56a801d15b22c5454b820315ae06f4000404780322cb200ec01507060b143a586bf15aa07e456b81bd05862a3a009caf115e600541c180130a2e2a3c00e8a8506f62b6403e80471a0d00765478af3002a0e0c007801d03aa145c2b081f903de2b5c0cf88e1165605fc2958029037e2bac54d8adf060e141c12c824b15ea2b6c024c31f0baa13a2009caf1002a0e0c56a8a8f0032004c00ec30515b1004e56a801515e62bc40098a85151e00640ee838303f22b5c0fe8a9700f60cbc0478aed0d1e03041b486bf00ea0b0c0dc81190039004e56a850915e6012c56c80490026142410180b6809714240fc804995ae06ec1ae40478da21a44046403186d200c2022c00f00f606340cc401f8c7e07540ae811d033e2cac1a0860b0be200a45758af5003e2a6a020c07500e6010456b81c1008900c62df8030808b0c0456f402d8d0a014a013c0cb0019005602a8aeb008a146c00a80a515aa0154575801519ce2bbc02282bf0972009c1858505151e006404080870d1e1afc58081c7037a2b7c56b818700822c7c0ac8144802b015457580150cc600b45478a85001e011428d81f5033e08cc0e681d1008d005602a8aeb008a0054542851b06822a3c0408ad5001e021c347868b0d7e1a1436b81a915de012454b820302ea2b5a024c5c70a1a2b6456a8a8f03322c540dd8048808b0154575801506822a3c578804506c2339c0b58aed15de16cc27f804b0cc6148c1bd8ad901de005e03e8565153615ec00b8b3680972bbc5788aed0b662a3c56a805f15ae012c021405f837a0ec436282c28097006427f815b013606f4024c2f915e501160228af0808f03bc02f8ad715be094c54d869d03462b6a022c05515d62a3c00a80470a4600b41988663030a2a1418583410096133403f8aed06be2bbc27f8071152e012457985af04e62b5c02280ef167101c602a8aeb0cc62a3c0078071164501fe02a8aeb151e00540238663150a003c1c8809100e31a3c34f805f881a0e740778adf00be2a6a023cad5150a003c1a0804b099a011c576835f15de0f140d486c30d222c8c54b804915e616bc654404795aa1424542800f14de29c41c8809b01222bcc34786bf160206dc1e281bb07be14542e0874f0a5a2b5c023861d06ad0156038805500fe2bc4056c51d014b07d4157407f80aa00541a08a8f02d601fc576836915de06d4380874d0a0e012c2668cef058a01ec5798049152d01fe0da87010e9a141c67781af00fa01ec579807f15b101c6547801500aa01c4578808115aa143c1a0804b099a29bc5388cef071e2bb406085cd06b60da41fd8aef014a2b640568af3017a02fc0de80d8817f159c679817c817b2bcc2878a8f003602de5a38a96815b)) (q (ReplayFast.packedGroup 6 0x319c053808100820ff4060409580e20b1c31f85ad05a220dc04a88a500d60c244eb802b13bd02560128579020205a4150866f157d022604a89da80bb017402f408782e215e43ee400d85be0624006408193be0e2405889da80e300944d6404385c6062417181370132021c0448497048e08e40408070801b090414f82df00860a3409a81eb0019030e012833313bd03060128aed0cd600942598165064d00a60b48029024901de0658131047201da056c239015902fe07d845f050e0baa055c1370b6902060558081163102f600e81fa80a3214402887ec8177009433340b9804a20b205bc7dd02be1fb202dcab500b629fa039c169016d0156152805480e301c403940b79052057c0b687e5005e209a059c4b3086902be14f8132815b032c0988076814b1f7414882870fdd013e02787cc813b1f7407a80f30fc501be0778ba4802f005c037403788be0d1c01b40938bb6024a030c45b07a1015e62d809c805305a4030805700be0512004c025001100160c38004803b0074158828f0052225a015c1710055003607580dd0019015630280548147117c07440a196de02ea04ec397084219b2004c25f0011026e0cd8008813304ec0044095818a0022048c2970011023e2338008811b0504004408b87d20022044c71b0011021e669800881072c44004408183d2002203fc197001101f610a800880db01b4004403d8b260022009c025140e004c03e89cb117a213c237814907c2047c0b8802b0966283c4f989fb09560de402488db19ba13e41be803d133d01f62bc8a068027213c0098a0702e2281c0128a0d00fa0c4c07883c280fb03c401584b10abe338c024807d14f2232c56488ce802700945038667109e004c1b8804911b5004e0098171142606ac53c89f113c22b24500407d99c6012446a407b8592002203cc53b001100561678014800b0b3c0024077859e0cd2039c2cf015d01c6167810280d30b3c3ac4067859e027202fc2cf163d0036167800c80b7072454e405588ee18a2029c5890011012e1078008809304c40b28c6a808f084c0044045909a0022020c0b102f5009610880098012202c114886c80231174140889e80130094008800912760104021c2df17190106004801104820a7c16f827a804b00440048041004a202c1998775118500960088bf500110046008891f043a202a008c91d002200240208025127a0c243cf879d1016011446140258c7e2474174804110160a8c46180f316e60ccc593893b0842010a008c439059a0024405807711850026012891f0082117c48d8287001224ec4058011097a011c583876b126224f41518bbf1186033416982b8808f010422f872f0e662c9c5d9823d019a051c09481311606230a008c2870082117c49684a309a61ccc39d8bb30dea08f4066813f02c200444614009923e01040048931175a24f4405879d0f3e01040ab833311850026020800910160a8c06888c2801301040048059118624745238161101500960128c9d008e246c48e80490a3224c2024c041160e2eb43978733127a2c9c5d98c7504ea0b544614047923603d40238c9d0082117c49d88c30262058c49884a1160e1cc43998b1b17660aa4024828b11c22924209875302220c3c2ed804d0486249c63f84fb125901260208b070e662ecc22f8a490225011e012891b0092011c498404980822c1c3978b27196100960128c99004a1e7c46182d90106027c405402585d2327c0124047884224ea012ca49008e24f4024891b0082117c3b5873317661294608802505060a2c470893b00960134020845f0ed61cc458d84a508261d4c18785db0486249c63f878f125901260208049019a0cec025ca47126101260208ce112622eb448d4047993a285a01fc453094200fa020c9350082247c0b98047126a010448f84b310162d6c49a8041123e19840bc8931127624d417b80c9125a092449c40478056202a01ec2c7148200f2020c041126a24ec023806910d9011e49a8041127612cc0648047123a202c0b8802b01ee24b449c806b099e230a023c9350966295c405404185d224d40238295009224740518137126a010425980c911860d5412281430606246a024c047052a24d402084b3019229d406a88c306aa1dec098871d113a050a023c047126a12cc265886c808f24d406480410bc2182c174863f008e012417b886d08e20c9421b8095123a0eb46138384809305940bb404785d224d4064800306e205b43e5404582c2298405081090196144a00fc2c7003d010e3978b071261010649881550a3100ae259802a807f15dc07e8b70807b13141c584f6807300bc42440358fda00bc425402588be03cc02d84048047009401182668067062c0c282608063186c6144029852200a2016c475053a040407380670245009e06f8026802b29642db8014805304343a3828b12ad009e690895a80430a545ae80f8803f03cc097401d8e8e0a3a00dca7f05762ad200cc4bf027e051c098817a802f00fc3af40158eb209fa009c1711999003e039807508ee0b72003ca6b14c6103c51b40058362009a000c001002616ec2b48005015a07d428e8a850b2e001c577800f03860be2007c001002616ec00281f50a3a15a42cb800715de02b4542801507062a3c040800f040a2b5c01a80170732022c5764017802a0e0c0008013000a07d40568a850b76) (q (ReplayFast.packedGroup 6 0x118c003808d007a2e9403684d7073e03340c185db061e210c20b871f16361a043b18338800f001430580b9099a05940284005806a000c03d80008007002405c80031096001c3ee845f000210842f8884309422c1c398873316362ecc00287ff055a0c5404780cd047a104c40b830f0bb200a405a80911079001600387dd0172000c42580090842210c583873b0dea00143f68785000212fc148800b00ee28c2005c2f30171002600180070002002442180ef0031002600387dd0172214414a800310961284583872f0e661b7c39680091462205c66180f506e60e84584826f019a01042ed823700fe0992004c0050fda1e1402e8000800f00143f680a900010016001882110961e1405c8001097e001440b80070fba002c428802f172e2f045be802b108611d43ff8b0700520a4c2a287330e5a0934004400b8006208400387dd000a205c05c884b0002018c4218b070e5e1ccc593870716e610c4000806310860a9423b884b097e038c19f85f107a600b404585390052018441e40078296212c086806501722e3c593872f160e00e2002c0b910961e140008b9f01a22c9c428872f160e210c1a88056800702e42bc87dd000603cc4108005102e0a1c3b940058172133403e8013000209dc42883bd07b9000e02487ec8003000c40b80b9000e0a1c42980010fda038441081370006043404e80050bb6002c42184a901022db442580cd0165002e2108c2b00de214418e8066800b001c0868001000a30ac5198064800f000c05c800110a61f74003800b102e1fb407d80d105a6214407184210076210c41e8453160e2fa43978483025604b45938153001a176c03c87ff050a0baa006c42110861e0c3c3803f01421d4c1ca884f061e0c5c01480d306d61a7442080970ce1002e3ee85791095001e3ee857910961f7400180b90002205c3f6882101a2059c428801d1085001600188170172214c0028007058e020442584b310420a1c079807317661bc460a83dc800b210c00180b90016001400380b9170a01f4009400b800e11640798853095202e40a782f10252120c3778b750c8a15dc00582f5019a2e9441e400b821a000c05c804b0149001e00180b905a6205a002c287102d000e05c8853000a001c0438003003e0082001c003001a2082003c0030002001403280b910a610845bc80e31086212c0058025000d002e05c8853000610844218b070e622dd45bc85db0fae2082003c101066e00dc15284770c0a01540a8802319d601e40038031001d0016008884b10a6000c2108843095204e43ee829f00020014026800b0efe08fc01980f3019a024a005ca6108de30f42598139053e1814025807506ce002c0658037002e01a424a801504aa050a002c04b000602e41b681390fba0a7c002818500661e0430f829100b5001605c800302721f7400282910ffd001605c8003053e29842598a5f00d230f44298aad058e000c09c829f006e181400680050fe229fc51e801b06b2013a008c021000604e43ee84211086003405c8b070e5e2c9c5c788208007004442880b910a6000c010c0010fd9004600887dd0af2212c4288011005e02da008c001021a019402280b910a602140448094800302e4000885300421f742bc80e510860044155885080231784008884a80430084024884a80430004429805900862082000c81710a6319c0af81650fba02e4013885100be0a5400082c700410006000829b15bd009e0988c2d05ca042410180ae804b0b1c410401d8bea2932000c0990002007401280270073146442140278132000400e80250c16009c02f8abe804f0264000801d004a285c01c40258bb601940128a4d108600e420f838100a6009a01cc0b900d61ffc1498b851095009e22b860b00ca01c42ba825b140e1fec1448812804b176c0328a4d1086178401c87ea803b00043f680b9003a15e43ee87d300430114410401d8af21f74231807d099a000400e82cd0172004c01087df05ae1f8a010c0b90042205a00ec60b0af200740208add00fa00040138137004a020c05d40018092182c03e800080bb12fc03b400180ba000204cc07d01721ffc082884e812b18fc42888430bc21fb40b28343019a222458d87630af21f74259807d099a214405c801301760a542128b4f0a7e00a2044c08508ca18fc03e80bb024e1fb2042c5790fba17944284073886a10a40668b93108500b6071802d028d009601280bc80e30094039406b804a03b200ec0250039015e0128056804f00940134019804a0062033c025075d0196012817a80bf0094334405d804a19b2020c025056500de0128084805b038c1a980ff00be00b4055809a805300a403e89e280572df417f806500b900a641b80370052277c2bc88a500e2296c015824f1312275c4f2806b023e279a01bc02913be01244664029906e00a44b087c100e201044f38089119a027c0668067006e2292044c08904522292044c07100522584040c2d3017d010603884cd0052258425f8121119a0b4c06189e50452229414382b9019a2efc21a89dd02ce2622014c029008a2622014c029119a04c402089e7097e1f040564029906e01c404089df05a201044f384bf0f82030c4f28029114a028c1e683c70112275a040c04113ce01c40408837049e047c4f24081960a2332020c071058e18fc04a88cd004a16b40988b05045a) (ReplayFast.packedGroup 1 0x11c0018001097e33740008003000a13340038001033a000a002c00510a2000400182cb1095001e03d8064800b0004001863b026e00142bc87dd0172))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19101 : (runProg 6 (evenMask 217) (s19101,get4 s19101 0) p19101).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h63 h64 h70 h78 h87 h88 h90 h94 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19101 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4801 u8 8) u22 22),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u87 Z1179 87) 88),Z5857,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,(R u45 (R u43 Z2103 43) 45),(R u43 Z3009 43)⟩,⟨⟨(R u1 Z207 1),Z5004,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1411,(R (R Z6770 u16 16) u94 94),Z1411,Z1411⟩,(R u45 Z2310 45),Z3339⟩,⟨⟨(R u107 Z548 107),(R (R Z5389 u63 63) u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,Z1670,(R u49 Z2524 49),Z3639⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5716 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1939,Z2768,(R Z3986 u8 8)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4858 u8 8) u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 (R u87 Z1237 87) 88),(R Z6064 u70 70),(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,Z2204,Z3091⟩,⟨⟨Z331,Z5024,Z331,Z331⟩,⟨Z1447,(R Z7303 u16 16),Z1447,Z1447⟩,(R u45 Z2330 45),Z3417⟩,⟨⟨Z614,(R Z5477 u22 22),Z614,Z614⟩,Z1768,(R u113 Z2557 113),Z3716⟩,⟨⟨(R Z957 u23 23),(R (R Z5752 u63 63) u127 127),(R Z957 u23 23),(R Z957 u23 23)⟩,(R Z1993 u70 70),Z2793,Z4514⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4888 u8 8) u63 63) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1281 90),(R (R Z6257 u16 16) u94 94),(R u90 Z1281 90),(R u90 Z1281 90)⟩,(R u107 Z2232 107),(R Z3179 u64 64)⟩,⟨⟨(R u88 Z398 88),(R (R Z5056 u63 63) u127 127),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R Z1515 u94 94),(R Z7370 u16 16),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u45 (R u43 Z2383 43) 45),Z3493⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z5654,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,Z1837,Z2646,Z3773⟩,⟨⟨Z998,Z5777,Z998,Z998⟩,Z2052,(R u88 Z2873 88),(R (R Z4618 u63 63) u127 127)⟩⟩,⟨⟨⟨Z178,Z4949,Z178,Z178⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z6568 u64 64),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,(R u43 Z2250 43),Z3309⟩,⟨⟨(R u78 Z496 78),(R (R (R Z5326 u22 22) u63 63) u127 127),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1610,Z7748,Z1610,Z1610⟩,Z2486,Z3575⟩,⟨⟨(R u78 Z805 78),(R (R Z5679 u63 63) u127 127),(R u78 Z805 78),(R u78 Z805 78)⟩,Z1876,(R u49 Z2682 49),Z3858⟩,⟨⟨(R (R Z1064 u22 22) u23 23),Z5811,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,Z2084,Z2958,(R (R Z4769 u8 8) u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4811 u8 8) u22 22),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R (R Z5867 u63 63) u127 127),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,(R u109 (R u107 Z2140 107) 109),(R u107 Z3045 107)⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z5008,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1420,(R Z6873 u64 64),Z1420,Z1420⟩,(R u109 Z2315 109),Z3359⟩,⟨⟨(R u107 Z557 107),(R (R Z5414 u63 63) u127 127),(R u107 Z557 107),(R u107 Z557 107)⟩,(R u49 (R u1 Z1694 1) 49),(R u49 Z2529 49),Z3656⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5724 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1950,Z2775,(R (R (R Z4048 u8 8) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4865 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1241 88),(R (R Z6100 u64 64) u70 70),(R u88 Z1241 88),(R u88 Z1241 88)⟩,(R u43 Z2216 43),Z3102⟩,⟨⟨(R u87 Z336 87),Z5031,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u90 Z1452 90),(R Z7348 u16 16),(R u90 Z1452 90),(R u90 Z1452 90)⟩,(R u45 Z2335 45),Z3434⟩,⟨⟨Z618,(R Z5482 u22 22),Z618,Z618⟩,Z1778,(R u49 Z2579 49),Z3737⟩,⟨⟨(R u87 Z967 87),Z5757,(R u87 Z967 87),(R u87 Z967 87)⟩,Z2006,(R u87 Z2823 87),(R (R Z4550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4896 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1306,(R Z6288 u16 16),Z1306,Z1306⟩,(R u107 Z2237 107),(R Z3206 u94 94)⟩,⟨⟨(R u65 Z434 65),(R (R Z5276 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R Z7382 u16 16) u64 64),(R (R (R Z1544 u14 14) u22 22) u26 26),(R (R (R Z1544 u14 14) u22 22) u26 26)⟩,(R u109 (R u107 Z2419 107) 109),Z3500⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),Z5659,(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,Z1849,Z2659,Z3810⟩,⟨⟨Z1005,Z5784,Z1005,Z1005⟩,Z2060,Z2880,(R (R Z4708 u63 63) u127 127)⟩⟩,⟨⟨⟨Z184,(R Z4961 u22 22),Z184,Z184⟩,⟨Z1360,(R Z6592 u94 94),Z1360,Z1360⟩,(R u107 Z2271 107),(R Z3313 u127 127)⟩,⟨⟨(R u90 Z501 90),Z5360,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1625,(R (R Z7775 u64 64) u94 94),Z1625,Z1625⟩,(R u49 Z2505 49),Z3603⟩,⟨⟨(R u78 Z814 78),Z5694,(R u78 Z814 78),(R u78 Z814 78)⟩,Z1882,(R u113 Z2708 113),Z3863⟩,⟨⟨(R u87 Z1071 87),Z5819,(R u87 Z1071 87),(R u87 Z1071 87)⟩,Z2089,Z2978,(R Z4779 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4843 u8 8),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u87 Z1229 87) 88),Z5960,(R u88 (R u87 Z1229 87) 88),(R u88 (R u87 Z1229 87) 88)⟩,Z2176,(R Z3073 u64 64)⟩,⟨⟨(R (R (R Z273 u8 8) u14 14) u22 22),Z5015,(R (R (R Z273 u8 8) u14 14) u22 22),(R (R (R Z273 u8 8) u14 14) u22 22)⟩,⟨Z1430,(R Z7016 u70 70),Z1430,Z1430⟩,(R u109 Z2320 109),Z3378⟩,⟨⟨(R Z587 u16 16),(R Z5446 u22 22),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1742,(R u113 Z2549 113),Z3677⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z5738,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,Z1959,Z2779,Z4107⟩⟩,⟨⟨⟨Z88,(R Z4870 u8 8),Z88,Z88⟩,⟨(R u88 Z1246 88),Z6132,(R u88 Z1246 88),(R u88 Z1246 88)⟩,(R u43 Z2223 43),(R u45 Z3115 45)⟩,⟨⟨(R u87 Z346 87),(R (R Z5041 u63 63) u127 127),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1459,(R Z7355 u16 16),Z1459,Z1459⟩,(R u109 Z2358 109),Z3460⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (R Z5498 u22 22) u63 63) u127 127),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,Z1782,(R u113 Z2604 113),Z3759⟩,⟨⟨(R u87 Z979 87),Z5763,(R u87 Z979 87),(R u87 Z979 87)⟩,Z2043,Z2843,Z4566⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z4902 u8 8) u63 63) u127 127),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u90 Z1341 90),Z6320,(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u107 Z2241 107),(R Z3210 u94 94)⟩,⟨⟨Z474,(R (R Z5291 u63 63) u127 127),Z474,Z474⟩,⟨Z1575,(R (R Z7394 u16 16) u64 64),Z1575,Z1575⟩,(R Z2457 u16 16),Z3524⟩,⟨⟨(R Z748 u16 16),Z5665,(R Z748 u16 16),(R Z748 u16 16)⟩,Z1858,Z2671,Z3818⟩,⟨⟨(R u88 Z1026 88),Z5789,(R u88 Z1026 88),(R u88 Z1026 88)⟩,Z2076,(R u88 Z2885 88),(R Z4743 u8 8)⟩⟩,⟨⟨⟨Z189,Z4992,Z189,Z189⟩,⟨Z1384,(R (R Z6600 u64 64) u94 94),Z1384,Z1384⟩,(R u107 Z2275 107),Z3317⟩,⟨⟨Z512,Z5369,Z512,Z512⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R Z7793 u64 64) u94 94),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,(R u113 Z2509 113),Z3616⟩,⟨⟨(R u78 Z818 78),Z5703,(R u78 Z818 78),(R u78 Z818 78)⟩,Z1887,(R u113 Z2719 113),Z3873⟩,⟨⟨(R u88 Z1125 88),Z5832,(R u88 Z1125 88),(R u88 Z1125 88)⟩,Z2093,(R u90 Z2985 90),(R Z4788 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4849 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u87 Z1233 87) 88),Z6000,(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,Z2197,(R Z3078 u64 64)⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z5019,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u90 Z1440 90),(R (R Z7179 u16 16) u94 94),(R u90 Z1440 90),(R u90 Z1440 90)⟩,(R u109 Z2326 109),Z3388⟩,⟨⟨Z605,(R Z5452 u22 22),Z605,Z605⟩,Z1753,(R u113 Z2553 113),Z3710⟩,⟨⟨(R u90 Z923 90),Z5743,(R u90 Z923 90),(R u90 Z923 90)⟩,Z1981,Z2783,(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4878 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1275 u26 26),(R Z6236 u16 16),(R Z1275 u26 26),(R Z1275 u26 26)⟩,(R u107 Z2227 107),(R u109 Z3139 109)⟩,⟨⟨(R u88 Z387 88),(R (R Z5050 u63 63) u127 127),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1489,(R (R Z7361 u16 16) u64 64),Z1489,Z1489⟩,(R u109 (R u78 Z2362 78) 109),Z3467⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5505 u22 22) u63 63) u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u107 Z1819 107),Z2628,Z3763⟩,⟨⟨Z991,Z5768,Z991,Z991⟩,Z2048,Z2868,(R (R Z4585 u63 63) u127 127)⟩⟩,⟨⟨⟨Z173,Z4940,Z173,Z173⟩,⟨(R u90 Z1348 90),(R Z6536 u94 94),(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R u43 Z2246 43),Z3304⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (R Z5306 u63 63) u127 127),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1601,(R (R Z7604 u64 64) u94 94),Z1601,Z1601⟩,Z2482,Z3557⟩,⟨⟨Z774,Z5670,Z774,Z774⟩,Z1869,Z2676,Z3830⟩,⟨⟨(R u88 Z1032 88),Z5798,(R u88 Z1032 88),(R u88 Z1032 88)⟩,Z2080,Z2942,(R Z4748 u8 8)⟩⟩,⟨⟨⟨Z194,Z5000,Z194,Z194⟩,⟨Z1407,(R Z6628 u64 64),Z1407,Z1407⟩,(R u45 Z2301 45),Z3323⟩,⟨⟨(R u43 Z530 43),Z5379,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1658,(R Z7826 u64 64),Z1658,Z1658⟩,(R u113 Z2515 113),Z3632⟩,⟨⟨Z823,Z5711,Z823,Z823⟩,(R u45 Z1892 45),Z2751,Z3877⟩,⟨⟨(R u88 (R u87 Z1175 87) 88),(R (R Z5842 u63 63) u127 127),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,Z2097,(R u90 Z2991 90),(R Z4793 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4805 u8 8) u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R Z5859 u63 63) u127 127),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,(R u45 (R u43 Z2114 43) 45),(R u107 Z3033 107)⟩,⟨⟨(R u65 Z232 65),Z5005,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1413,(R (R Z6778 u16 16) u64 64),Z1413,Z1413⟩,(R u45 Z2311 45),Z3352⟩,⟨⟨(R u107 Z551 107),Z5403,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u88 Z1671 88),(R u49 Z2525 49),Z3641⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5719,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1943,Z2769,(R (R (R Z4045 u8 8) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4859 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1238 88),(R (R Z6068 u70 70) u94 94),(R u88 Z1238 88),(R u88 Z1238 88)⟩,Z2206,Z3099⟩,⟨⟨(R u87 Z332 87),Z5025,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1448,(R (R Z7306 u16 16) u64 64),Z1448,Z1448⟩,(R u45 Z2331 45),Z3418⟩,⟨⟨Z615,(R Z5478 u22 22),Z615,Z615⟩,Z1770,(R u113 Z2558 113),Z3719⟩,⟨⟨(R Z959 u23 23),Z5754,(R Z959 u23 23),(R Z959 u23 23)⟩,(R Z1994 u70 70),(R Z2810 u23 23),Z4516⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4893 u8 8) u63 63) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1283 90),(R (R Z6260 u16 16) u94 94),(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u107 Z2234 107),(R Z3181 u64 64)⟩,⟨⟨(R u88 Z399 88),(R (R (R Z5221 u22 22) u63 63) u127 127),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R Z1516 u94 94),(R Z7377 u16 16),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u45 (R u43 Z2393 43) 45),Z3495⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z5655,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,Z1840,Z2647,Z3793⟩,⟨⟨Z999,(R (R Z5778 u63 63) u127 127),Z999,Z999⟩,Z2054,(R u88 Z2876 88),(R (R Z4646 u63 63) u127 127)⟩⟩,⟨⟨⟨Z180,(R (R Z4951 u63 63) u127 127),Z180,Z180⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z6574 u94 94),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,(R u43 Z2252 43),Z3310⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z5352,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u87 Z1612 87),(R Z7762 u64 64),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u49 Z2492 49),Z3578⟩,⟨⟨(R u78 Z806 78),Z5681,(R u78 Z806 78),(R u78 Z806 78)⟩,Z1877,(R u49 Z2687 49),Z3859⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (R Z5813 u63 63) u127 127),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,Z2086,Z2960,(R Z4772 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z4812 u8 8) u22 22) u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z5868 u63 63) u127 127),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,(R u109 (R u107 Z2141 107) 109),Z3052⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R (R Z5011 u63 63) u127 127),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1421,(R Z6877 u64 64),Z1421,Z1421⟩,(R u109 Z2316 109),Z3372⟩,⟨⟨(R u107 Z558 107),(R (R Z5417 u63 63) u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,(R u113 (R u65 Z1714 65) 113),(R u49 Z2530 49),Z3672⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5726,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1953,Z2776,Z4102⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4866 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1243 88),(R Z6108 u16 16),(R u88 Z1243 88),(R u88 Z1243 88)⟩,(R u43 Z2217 43),Z3103⟩,⟨⟨(R u87 Z340 87),Z5032,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u90 Z1453 90),(R (R Z7352 u16 16) u64 64),(R u90 Z1453 90),(R u90 Z1453 90)⟩,(R u45 Z2337 45),Z3436⟩,⟨⟨(R u45 Z631 45),(R Z5483 u22 22),(R u45 Z631 45),(R u45 Z631 45)⟩,Z1779,(R u49 Z2588 49),Z3739⟩,⟨⟨(R u87 Z968 87),Z5759,(R u87 Z968 87),(R u87 Z968 87)⟩,Z2017,(R Z2834 u127 127),(R (R Z4552 u63 63) u127 127)⟩⟩,⟨⟨⟨Z139,(R (R (R Z4897 u8 8) u63 63) u127 127),Z139,Z139⟩,⟨(R u90 Z1335 90),(R (R Z6292 u16 16) u64 64),(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u107 Z2238 107),(R Z3207 u94 94)⟩,⟨⟨Z455,Z5281,Z455,Z455⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z7386 u16 16),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,(R u109 (R u107 Z2421 107) 109),Z3501⟩,⟨⟨Z724,Z5661,Z724,Z724⟩,Z1850,Z2660,Z3813⟩,⟨⟨Z1009,(R (R Z5785 u63 63) u127 127),Z1009,Z1009⟩,Z2061,(R u88 Z2881 88),(R (R Z4736 u8 8) u22 22)⟩⟩,⟨⟨⟨Z186,(R Z4963 u22 22),Z186,Z186⟩,⟨Z1362,(R Z6594 u94 94),Z1362,Z1362⟩,(R u107 Z2272 107),(R Z3314 u127 127)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z5362 u63 63) u127 127),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1626,(R (R Z7781 u64 64) u94 94),Z1626,Z1626⟩,(R u113 Z2506 113),Z3613⟩,⟨⟨(R u78 Z815 78),Z5696,(R u78 Z815 78),(R u78 Z815 78)⟩,Z1884,(R u113 Z2712 113),Z3864⟩,⟨⟨(R u87 Z1082 87),Z5823,(R u87 Z1082 87),(R u87 Z1082 87)⟩,Z2090,(R u90 Z2979 90),(R Z4782 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4844 u8 8),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 (R u87 Z1230 87) 88),Z5972,(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,Z2177,(R Z3074 u64 64)⟩,⟨⟨Z300,Z5016,Z300,Z300⟩,⟨Z1431,(R (R Z7021 u64 64) u70 70),Z1431,Z1431⟩,(R u109 Z2321 109),Z3380⟩,⟨⟨(R Z588 u16 16),(R Z5448 u22 22),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1746,(R u113 Z2550 113),Z3680⟩,⟨⟨(R Z906 u22 22),Z5739,(R Z906 u22 22),(R Z906 u22 22)⟩,Z1962,Z2780,(R (R Z4117 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4872 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1247 88),(R Z6136 u94 94),(R u88 Z1247 88),(R u88 Z1247 88)⟩,(R u43 Z2224 43),(R u45 Z3124 45)⟩,⟨⟨Z348,Z5042,Z348,Z348⟩,⟨Z1464,(R Z7356 u16 16),Z1464,Z1464⟩,(R u109 (R u78 Z2359 78) 109),Z3462⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z5499 u22 22),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,Z1784,(R u113 Z2605 113),Z3760⟩,⟨⟨(R u87 Z980 87),Z5764,(R u87 Z980 87),(R u87 Z980 87)⟩,Z2044,Z2852,Z4568⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R (R Z4903 u8 8) u63 63) u127 127),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u90 Z1342 90),Z6332,(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u43 Z2243 43),Z3301⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z5297 u63 63) u127 127),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1578,(R (R Z7397 u16 16) u64 64),Z1578,Z1578⟩,(R (R Z2458 u16 16) u64 64),Z3525⟩,⟨⟨(R Z749 u16 16),Z5666,(R Z749 u16 16),(R Z749 u16 16)⟩,Z1859,Z2672,Z3823⟩,⟨⟨(R u88 Z1027 88),Z5791,(R u88 Z1027 88),(R u88 Z1027 88)⟩,Z2077,Z2887,(R Z4744 u8 8)⟩⟩,⟨⟨⟨Z190,Z4996,Z190,Z190⟩,⟨Z1385,Z6608,Z1385,Z1385⟩,(R u107 Z2276 107),Z3318⟩,⟨⟨(R u43 Z519 43),(R (R Z5372 u63 63) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R Z7795 u64 64) u94 94),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,(R u113 Z2511 113),Z3618⟩,⟨⟨(R u78 Z819 78),(R (R Z5706 u63 63) u127 127),(R u78 Z819 78),(R u78 Z819 78)⟩,Z1888,Z2734,Z3874⟩,⟨⟨Z1128,(R (R Z5834 u63 63) u127 127),Z1128,Z1128⟩,Z2094,(R u90 Z2987 90),(R Z4789 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4850 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u87 Z1234 87) 88),Z6012,(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,Z2201,Z3083⟩,⟨⟨(R Z326 u23 23),(R (R Z5020 u63 63) u127 127),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u90 Z1441 90),(R (R Z7264 u64 64) u94 94),(R u90 Z1441 90),(R u90 Z1441 90)⟩,(R u109 Z2327 109),Z3390⟩,⟨⟨Z608,(R (R (R Z5453 u22 22) u63 63) u127 127),Z608,Z608⟩,Z1754,(R u113 Z2554 113),Z3712⟩,⟨⟨(R u90 Z926 90),Z5745,(R u90 Z926 90),(R u90 Z926 90)⟩,Z1990,Z2784,(R Z4338 u22 22)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4879 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1276 u26 26),(R Z6244 u16 16),(R Z1276 u26 26),(R Z1276 u26 26)⟩,(R u107 Z2228 107),(R u109 Z3141 109)⟩,⟨⟨Z388,Z5052,Z388,Z388⟩,⟨Z1490,(R (R Z7362 u16 16) u94 94),Z1490,Z1490⟩,(R u109 Z2363 109),Z3488⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5507 u22 22) u63 63) u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u107 Z1827 107),Z2636,Z3764⟩,⟨⟨Z992,Z5770,Z992,Z992⟩,Z2049,(R u88 Z2870 88),(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨Z174,Z4942,Z174,Z174⟩,⟨(R u90 Z1349 90),Z6540,(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u43 Z2247 43),Z3305⟩,⟨⟨(R u78 Z486 78),(R (R Z5309 u63 63) u127 127),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u87 Z1603 87),(R (R Z7704 u64 64) u94 94),(R u87 Z1603 87),(R u87 Z1603 87)⟩,Z2483,Z3560⟩,⟨⟨Z775,(R (R Z5671 u63 63) u127 127),Z775,Z775⟩,Z1870,Z2677,Z3847⟩,⟨⟨(R u88 Z1033 88),(R (R Z5801 u63 63) u127 127),(R u88 Z1033 88),(R u88 Z1033 88)⟩,Z2081,Z2946,(R Z4749 u8 8)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5001 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1408,(R Z6688 u64 64),Z1408,Z1408⟩,(R u45 Z2306 45),Z3325⟩,⟨⟨(R u43 Z531 43),(R (R Z5381 u63 63) u127 127),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u88 Z1659 88),(R Z7845 u64 64),(R u88 Z1659 88),(R u88 Z1659 88)⟩,(R u113 Z2516 113),Z3633⟩,⟨⟨Z828,Z5712,Z828,Z828⟩,(R u109 Z1918 109),(R Z2757 u22 22),Z3878⟩,⟨⟨(R u88 (R u87 Z1176 87) 88),(R (R Z5849 u63 63) u127 127),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,Z2099,Z2993,(R Z4794 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4809 u8 8) u22 22),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R Z5862 u63 63) u127 127),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,(R u45 (R u43 Z2115 43) 45),(R u107 Z3035 107)⟩,⟨⟨(R Z244 u70 70),Z5006,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1418,(R (R Z6855 u64 64) u94 94),Z1418,Z1418⟩,(R u45 Z2312 45),Z3353⟩,⟨⟨(R u107 Z554 107),(R (R Z5407 u63 63) u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,(R Z1674 u94 94),(R u49 Z2526 49),Z3653⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5720,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1946,Z2771,(R (R (R Z4046 u8 8) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4862 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1239 88),(R Z6070 u70 70),(R u88 Z1239 88),(R u88 Z1239 88)⟩,(R u43 Z2213 43),Z3100⟩,⟨⟨Z333,(R (R Z5028 u63 63) u127 127),Z333,Z333⟩,⟨Z1449,(R Z7310 u16 16),Z1449,Z1449⟩,(R u45 Z2332 45),Z3432⟩,⟨⟨Z616,(R Z5479 u22 22),Z616,Z616⟩,Z1772,(R u49 Z2576 49),Z3733⟩,⟨⟨Z960,Z5755,Z960,Z960⟩,(R Z1995 u70 70),(R (R Z2813 u23 23) u63 63),Z4534⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4894 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 Z1284 90),(R Z6264 u16 16),(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u107 Z2235 107),(R Z3182 u64 64)⟩,⟨⟨(R Z401 u70 70),(R (R Z5257 u63 63) u127 127),(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R Z1517 u94 94),(R Z7378 u16 16),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u45 (R u43 Z2395 43) 45),Z3496⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),Z5657,(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,Z1841,Z2648,Z3794⟩,⟨⟨Z1003,Z5779,Z1003,Z1003⟩,Z2055,Z2877,(R (R Z4648 u63 63) u127 127)⟩⟩,⟨⟨⟨Z181,(R Z4954 u22 22),Z181,Z181⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z6576 u94 94),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,(R u107 Z2269 107),(R Z3311 u127 127)⟩,⟨⟨(R u78 Z498 78),Z5353,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u87 Z1615 87),(R Z7765 u64 64),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u49 Z2495 49),Z3589⟩,⟨⟨(R u78 Z807 78),Z5682,(R u78 Z807 78),(R u78 Z807 78)⟩,Z1879,(R u49 Z2688 49),Z3860⟩,⟨⟨(R Z1068 u23 23),(R (R Z5815 u63 63) u127 127),(R Z1068 u23 23),(R Z1068 u23 23)⟩,Z2087,(R Z2971 u26 26),(R Z4774 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4838 u8 8),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1190 87),(R (R Z5870 u63 63) u127 127),(R u87 Z1190 87),(R u87 Z1190 87)⟩,Z2155,Z3056⟩,⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),Z5012,(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨Z1422,(R (R (R Z6931 u16 16) u64 64) u70 70),Z1422,Z1422⟩,(R u109 Z2317 109),Z3373⟩,⟨⟨Z565,(R Z5443 u22 22),Z565,Z565⟩,(R u113 (R u65 Z1723 65) 113),(R u49 Z2531 49),Z3674⟩,⟨⟨Z883,(R (R Z5731 u63 63) u127 127),Z883,Z883⟩,Z1955,Z2777,Z4104⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4867 u8 8) u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1244 88),Z6112,(R u88 Z1244 88),(R u88 Z1244 88)⟩,(R u43 Z2218 43),Z3104⟩,⟨⟨(R u87 Z342 87),(R (R Z5035 u63 63) u127 127),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u90 Z1454 90),(R (R Z7353 u16 16) u94 94),(R u90 Z1454 90),(R u90 Z1454 90)⟩,(R u109 Z2356 109),Z3437⟩,⟨⟨(R u45 Z633 45),(R (R (R Z5487 u22 22) u63 63) u127 127),(R u45 Z633 45),(R u45 Z633 45)⟩,Z1780,(R u113 Z2602 113),Z3756⟩,⟨⟨Z970,(R (R Z5760 u63 63) u127 127),Z970,Z970⟩,Z2018,Z2840,Z4554⟩⟩,⟨⟨⟨Z141,(R Z4899 u8 8),Z141,Z141⟩,⟨(R u90 Z1336 90),Z6312,(R u90 Z1336 90),(R u90 Z1336 90)⟩,(R u107 Z2239 107),(R Z3208 u94 94)⟩,⟨⟨Z459,(R (R Z5284 u63 63) u127 127),Z459,Z459⟩,⟨Z1572,(R Z7388 u16 16),Z1572,Z1572⟩,Z2435,Z3517⟩,⟨⟨(R Z746 u16 16),(R (R Z5662 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1853,Z2663,Z3816⟩,⟨⟨(R u88 Z1016 88),Z5786,(R u88 Z1016 88),(R u88 Z1016 88)⟩,Z2063,(R u88 Z2882 88),(R Z4740 u8 8)⟩⟩,⟨⟨⟨Z187,(R (R (R Z4965 u22 22) u63 63) u127 127),Z187,Z187⟩,⟨Z1365,(R (R Z6597 u64 64) u94 94),Z1365,Z1365⟩,(R u107 Z2273 107),(R Z3315 u127 127)⟩,⟨⟨(R u78 Z503 78),Z5363,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1647 u24 24) u64 64),(R (R Z7786 u64 64) u94 94),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,(R u113 Z2507 113),Z3614⟩,⟨⟨(R u78 Z816 78),(R (R Z5697 u63 63) u127 127),(R u78 Z816 78),(R u78 Z816 78)⟩,Z1885,(R u113 Z2713 113),Z3866⟩,⟨⟨Z1093,(R (R Z5827 u63 63) u127 127),Z1093,Z1093⟩,Z2091,(R u90 Z2982 90),(R (R (R Z4783 u8 8) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4847 u8 8),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u87 Z1231 87) 88),Z5992,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,Z2178,(R Z3075 u64 64)⟩,⟨⟨Z315,Z5017,Z315,Z315⟩,⟨Z1432,(R (R Z7026 u64 64) u70 70),Z1432,Z1432⟩,(R u109 Z2324 109),Z3382⟩,⟨⟨(R Z590 u16 16),(R Z5450 u22 22),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1748,(R u113 Z2551 113),Z3707⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z5741,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,Z1964,Z2781,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4874 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1253 88),Z6140,(R u88 Z1253 88),(R u88 Z1253 88)⟩,(R u43 Z2225 43),(R u45 Z3125 45)⟩,⟨⟨Z384,Z5043,Z384,Z384⟩,⟨Z1466,(R Z7357 u16 16),Z1466,Z1466⟩,(R u109 Z2360 109),Z3463⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (R Z5502 u22 22) u63 63) u127 127),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,(R u43 Z1789 43),(R u113 Z2617 113),Z3761⟩,⟨⟨Z986,Z5766,Z986,Z986⟩,Z2046,(R (R Z2866 u24 24) u64 64),Z4574⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4922 u22 22),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u90 Z1343 90),(R Z6348 u64 64),(R u90 Z1343 90),(R u90 Z1343 90)⟩,(R u43 Z2244 43),Z3302⟩,⟨⟨(R Z483 u26 26),Z5299,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1584,(R (R Z7460 u64 64) u94 94),Z1584,Z1584⟩,(R (R Z2460 u16 16) u64 64),Z3553⟩,⟨⟨Z772,Z5668,Z772,Z772⟩,Z1862,Z2673,Z3825⟩,⟨⟨(R u88 Z1028 88),Z5792,(R u88 Z1028 88),(R u88 Z1028 88)⟩,Z2078,(R u49 Z2902 49),(R Z4745 u8 8)⟩⟩,⟨⟨⟨Z192,Z4997,Z192,Z192⟩,⟨Z1388,Z6612,Z1388,Z1388⟩,(R u107 Z2277 107),Z3319⟩,⟨⟨(R u43 Z522 43),Z5376,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R Z7796 u64 64) u94 94),(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,(R u113 Z2512 113),Z3619⟩,⟨⟨Z821,(R (R Z5707 u63 63) u127 127),Z821,Z821⟩,Z1889,Z2742,Z3875⟩,⟨⟨(R u88 Z1134 88),(R (R Z5836 u63 63) u127 127),(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2095,(R u90 Z2988 90),(R Z4790 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4851 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 (R u87 Z1235 87) 88),(R Z6028 u64 64),(R u88 (R u87 Z1235 87) 88),(R u88 (R u87 Z1235 87) 88)⟩,Z2202,Z3087⟩,⟨⟨Z328,Z5022,Z328,Z328⟩,⟨(R u90 Z1442 90),(R Z7297 u16 16),(R u90 Z1442 90),(R u90 Z1442 90)⟩,(R u109 Z2328 109),Z3412⟩,⟨⟨Z612,(R (R (R Z5463 u22 22) u63 63) u127 127),Z612,Z612⟩,Z1755,(R u113 Z2555 113),Z3713⟩,⟨⟨(R u90 Z927 90),(R (R Z5746 u63 63) u127 127),(R u90 Z927 90),(R u90 Z927 90)⟩,(R Z1991 u70 70),Z2785,(R (R (R Z4366 u22 22) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4882 u8 8) u63 63) u127 127),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1278 u26 26),(R Z6254 u16 16),(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u107 Z2229 107),(R u109 Z3150 109)⟩,⟨⟨(R u88 Z389 88),(R (R Z5053 u63 63) u127 127),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R Z1513 u94 94),(R (R Z7365 u16 16) u94 94),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u109 (R u78 Z2364 78) 109),Z3489⟩,⟨⟨(R u78 Z698 78),(R (R (R Z5508 u22 22) u63 63) u127 127),(R u78 Z698 78),(R u78 Z698 78)⟩,(R u107 Z1828 107),Z2639,Z3765⟩,⟨⟨Z993,(R (R Z5773 u63 63) u127 127),Z993,Z993⟩,Z2050,Z2871,(R (R Z4587 u63 63) u127 127)⟩⟩,⟨⟨⟨Z175,Z4946,Z175,Z175⟩,⟨(R u90 Z1353 90),Z6552,(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u43 Z2248 43),Z3306⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z5312 u63 63) u127 127),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1604,(R Z7733 u94 94),Z1604,Z1604⟩,Z2484,Z3561⟩,⟨⟨Z776,Z5674,Z776,Z776⟩,Z1873,Z2679,Z3848⟩,⟨⟨(R u88 Z1034 88),(R (R Z5806 u63 63) u127 127),(R u88 Z1034 88),(R u88 Z1034 88)⟩,Z2082,Z2947,(R (R (R Z4750 u8 8) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5002,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1409,(R Z6712 u64 64),Z1409,Z1409⟩,(R u45 Z2308 45),Z3326⟩,⟨⟨(R u107 Z545 107),Z5385,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1661,(R Z7848 u64 64),Z1661,Z1661⟩,(R u113 Z2521 113),Z3635⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5713,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u109 Z1925 109),Z2762,Z3881⟩,⟨⟨(R u88 (R u87 Z1177 87) 88),(R (R Z5852 u63 63) u127 127),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,Z2100,(R u43 Z3002 43),(R Z4797 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4810 u8 8) u22 22),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (R Z5865 u63 63) u127 127),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,(R u109 (R u107 Z2129 107) 109),(R u107 Z3041 107)⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),Z5007,(R (R (R Z268 u8 8) u14 14) u22 22),(R (R (R Z268 u8 8) u14 14) u22 22)⟩,⟨Z1419,(R Z6868 u64 64),Z1419,Z1419⟩,(R u109 Z2313 109),Z3357⟩,⟨⟨(R u107 Z556 107),(R (R Z5411 u63 63) u127 127),(R u107 Z556 107),(R u107 Z556 107)⟩,(R u49 (R u1 Z1688 1) 49),(R u49 Z2528 49),Z3654⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5721,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1949,Z2774,(R (R (R Z4047 u8 8) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4863 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1240 88),(R Z6072 u70 70),(R u88 Z1240 88),(R u88 Z1240 88)⟩,(R u43 Z2214 43),Z3101⟩,⟨⟨(R u87 Z334 87),Z5030,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u90 Z1450 90),(R (R Z7344 u16 16) u94 94),(R u90 Z1450 90),(R u90 Z1450 90)⟩,(R u45 Z2334 45),Z3433⟩,⟨⟨Z617,(R (R (R Z5480 u22 22) u63 63) u127 127),Z617,Z617⟩,Z1775,(R u49 Z2578 49),Z3735⟩,⟨⟨(R Z962 u23 23),Z5756,(R Z962 u23 23),(R Z962 u23 23)⟩,Z1996,Z2819,Z4536⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4895 u8 8),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1286 90),(R Z6284 u16 16),(R u90 Z1286 90),(R u90 Z1286 90)⟩,(R u107 Z2236 107),Z3195⟩,⟨⟨(R u1 Z414 1),(R (R Z5267 u63 63) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1523,(R Z7379 u16 16),Z1523,Z1523⟩,(R u109 (R u107 Z2409 107) 109),Z3498⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z5658,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,Z1847,Z2651,Z3800⟩,⟨⟨Z1004,(R (R Z5782 u63 63) u127 127),Z1004,Z1004⟩,Z2057,(R u88 Z2879 88),(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨Z182,(R Z4960 u22 22),Z182,Z182⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z6580 u94 94),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,(R u107 Z2270 107),(R Z3312 u127 127)⟩,⟨⟨(R u90 Z499 90),Z5357,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1621 u127 127),(R Z7768 u64 64),(R Z1621 u127 127),(R Z1621 u127 127)⟩,(R u49 Z2496 49),Z3598⟩,⟨⟨Z808,(R (R Z5686 u63 63) u127 127),Z808,Z808⟩,Z1880,(R u49 Z2694 49),Z3861⟩,⟨⟨(R u87 Z1070 87),(R (R Z5816 u63 63) u127 127),(R u87 Z1070 87),(R u87 Z1070 87)⟩,Z2088,(R Z2972 u26 26),(R Z4776 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4839 u8 8),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R (R Z5871 u63 63) u127 127),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,Z2175,Z3067⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z5013,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1423,(R (R (R Z7008 u64 64) u70 70) u94 94),Z1423,Z1423⟩,(R u109 Z2319 109),Z3375⟩,⟨⟨Z579,(R Z5445 u22 22),Z579,Z579⟩,Z1731,(R u49 Z2532 49),Z3675⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R (R Z5737 u63 63) u127 127),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,Z1956,Z2778,Z4105⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4868 u8 8),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u88 Z1245 88),Z6116,(R u88 Z1245 88),(R u88 Z1245 88)⟩,(R u43 Z2222 43),Z3105⟩,⟨⟨(R u87 Z343 87),Z5038,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u90 Z1455 90),(R Z7354 u16 16),(R u90 Z1455 90),(R u90 Z1455 90)⟩,(R u109 Z2357 109),Z3439⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5493 u22 22) u63 63) u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1781,(R u113 Z2603 113),Z3758⟩,⟨⟨Z971,Z5762,Z971,Z971⟩,Z2032,Z2841,Z4556⟩⟩,⟨⟨⟨Z161,(R (R (R Z4900 u8 8) u63 63) u127 127),Z161,Z161⟩,⟨(R u90 Z1337 90),(R Z6316 u94 94),(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u107 Z2240 107),(R Z3209 u94 94)⟩,⟨⟨Z463,Z5288,Z463,Z463⟩,⟨Z1573,(R (R Z7391 u16 16) u64 64),Z1573,Z1573⟩,(R Z2456 u64 64),Z3521⟩,⟨⟨(R Z747 u16 16),Z5663,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1856,Z2666,Z3817⟩,⟨⟨(R u88 Z1022 88),(R (R Z5788 u63 63) u127 127),(R u88 Z1022 88),(R u88 Z1022 88)⟩,Z2066,(R u88 Z2884 88),(R Z4742 u8 8)⟩⟩,⟨⟨⟨Z188,Z4991,Z188,Z188⟩,⟨Z1383,(R (R Z6598 u64 64) u94 94),Z1383,Z1383⟩,(R u107 Z2274 107),Z3316⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z5368,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z7790 u64 64) u94 94),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u113 Z2508 113),Z3615⟩,⟨⟨(R u78 Z817 78),(R (R Z5701 u63 63) u127 127),(R u78 Z817 78),(R u78 Z817 78)⟩,Z1886,(R u113 Z2714 113),Z3868⟩,⟨⟨(R u88 Z1122 88),(R (R Z5831 u63 63) u127 127),(R u88 Z1122 88),(R u88 Z1122 88)⟩,Z2092,Z2984,(R Z4787 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R Z4848 u8 8) u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u87 Z1232 87) 88),(R Z5996 u94 94),(R u88 (R u87 Z1232 87) 88),(R u88 (R u87 Z1232 87) 88)⟩,Z2179,(R Z3077 u64 64)⟩,⟨⟨Z318,Z5018,Z318,Z318⟩,⟨Z1433,(R (R Z7144 u64 64) u94 94),Z1433,Z1433⟩,(R u109 Z2325 109),Z3384⟩,⟨⟨Z602,(R Z5451 u22 22),Z602,Z602⟩,Z1749,(R u113 Z2552 113),Z3708⟩,⟨⟨(R u90 Z920 90),(R (R Z5742 u63 63) u127 127),(R u90 Z920 90),(R u90 Z920 90)⟩,Z1965,Z2782,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4875 u8 8) u63 63) u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1254,(R Z6198 u94 94),Z1254,Z1254⟩,(R u107 Z2226 107),(R u109 Z3137 109)⟩,⟨⟨(R u88 Z385 88),(R (R Z5046 u63 63) u127 127),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1480,(R Z7360 u16 16),Z1480,Z1480⟩,(R u109 Z2361 109),Z3465⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z5503 u22 22),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,(R u107 Z1815 107),Z2626,Z3762⟩,⟨⟨Z989,(R (R Z5767 u63 63) u127 127),Z989,Z989⟩,Z2047,Z2867,Z4576⟩⟩,⟨⟨⟨Z172,(R (R Z4936 u63 63) u127 127),Z172,Z172⟩,⟨(R u90 Z1347 90),Z6372,(R u90 Z1347 90),(R u90 Z1347 90)⟩,(R u43 Z2245 43),Z3303⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z5302 u63 63) u127 127),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1599,(R (R Z7538 u64 64) u94 94),Z1599,Z1599⟩,Z2481,Z3555⟩,⟨⟨Z773,Z5669,Z773,Z773⟩,Z1866,Z2674,Z3829⟩,⟨⟨Z1031,(R (R Z5795 u63 63) u127 127),Z1031,Z1031⟩,Z2079,(R u113 Z2928 113),(R Z4747 u8 8)⟩⟩,⟨⟨⟨Z193,Z4999,Z193,Z193⟩,⟨Z1394,Z6624,Z1394,Z1394⟩,(R u107 Z2278 107),Z3322⟩,⟨⟨(R u43 Z525 43),Z5377,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1657,Z7818,Z1657,Z1657⟩,(R u113 Z2513 113),Z3620⟩,⟨⟨Z822,Z5708,Z822,Z822⟩,Z1890,Z2748,Z3876⟩,⟨⟨(R (R Z1146 u70 70) u94 94),(R (R Z5837 u63 63) u127 127),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,Z2096,Z2989,(R Z4791 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4853 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 (R u87 Z1236 87) 88),(R (R Z6040 u16 16) u70 70),(R u88 (R u87 Z1236 87) 88),(R u88 (R u87 Z1236 87) 88)⟩,Z2203,Z3089⟩,⟨⟨Z330,Z5023,Z330,Z330⟩,⟨(R u90 Z1443 90),(R (R Z7298 u16 16) u94 94),(R u90 Z1443 90),(R u90 Z1443 90)⟩,Z2329,Z3415⟩,⟨⟨Z613,(R (R (R Z5472 u22 22) u63 63) u127 127),Z613,Z613⟩,Z1756,(R u113 Z2556 113),Z3715⟩,⟨⟨Z932,(R (R Z5749 u63 63) u127 127),Z932,Z932⟩,(R Z1992 u70 70),Z2786,(R (R (R Z4368 u22 22) u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4884 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1279 u26 26),(R Z6256 u16 16),(R Z1279 u26 26),(R Z1279 u26 26)⟩,(R u107 Z2230 107),Z3158⟩,⟨⟨(R u88 Z396 88),(R (R Z5055 u63 63) u127 127),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1514 u94 94),(R (R (R Z7369 u16 16) u64 64) u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u109 (R u78 Z2365 78) 109),Z3491⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),Z5653,(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,(R u107 Z1830 107),Z2645,Z3769⟩,⟨⟨Z997,Z5774,Z997,Z997⟩,Z2051,Z2872,(R (R Z4588 u63 63) u127 127)⟩⟩,⟨⟨⟨Z176,Z4948,Z176,Z176⟩,⟨(R (R u90 Z1354 90) u94 94),Z6564,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,(R u43 Z2249 43),Z3307⟩,⟨⟨(R u78 Z492 78),(R Z5324 u22 22),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u87 Z1609 87),(R (R Z7740 u64 64) u94 94),(R u87 Z1609 87),(R u87 Z1609 87)⟩,Z2485,Z3572⟩,⟨⟨(R u78 Z804 78),Z5678,(R u78 Z804 78),(R u78 Z804 78)⟩,Z1875,Z2680,Z3854⟩,⟨⟨(R (R Z1063 u22 22) u23 23),(R (R Z5810 u63 63) u127 127),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,Z2083,Z2957,(R Z4768 u8 8)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5003,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1410,(R Z6769 u16 16),Z1410,Z1410⟩,(R u45 Z2309 45),Z3328⟩,⟨⟨(R u107 Z547 107),Z5386,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u88 Z1668 88),(R Z7851 u64 64),(R u88 Z1668 88),(R u88 Z1668 88)⟩,(R u49 Z2523 49),Z3637⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5715,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u109 Z1931 109),Z2763,(R Z3982 u8 8)⟩,⟨⟨(R u88 (R u87 Z1178 87) 88),(R (R Z5856 u63 63) u127 127),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,Z2101,(R u43 Z3007 43),(R (R (R Z4798 u8 8) u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19101 ok19101)
