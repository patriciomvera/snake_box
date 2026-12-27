import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s29784 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 7315365925) (lf 954868679756480540) (lf 7315365925) (lf 7315365925)) (node (lf 100949364644899552838074382) (lf 1153044111160246308) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1144045712696983758) (lf 1044913185855340558) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 110511187370117) (lf 3383707) (lf 110511187370117) (lf 110511187370117)) (node (lf 1499191) (lf 1135012667535654958) (lf 1499191) (lf 1499191)) (node (lf 1827015) (lf 1062977070374420584) (lf 1827015) (lf 1827015)) (node (lf 134705544077493) (lf 1153011673150717988) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46731190542357) (lf 100059182235664) (lf 46731190542357) (lf 46731190542357)) (node (lf 35738356244535) (lf 13825065018) (lf 35738356244535) (lf 35738356244535)) (node (lf 1990885) (lf 1071931485487333384) (lf 1990885) (lf 1990885)) (node (lf 141304224653533) (lf 1098971775351849002) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 999903581552459926) (lf 86871619387416) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13490512007) (lf 122604673761288) (lf 13490512007) (lf 13490512007)) (node (lf 136904835899593) (lf 76969840934924) (lf 136904835899593) (lf 136904835899593)) (node (lf 3514795) (lf 1062957271447273528) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3490127) (lf 1597579) (lf 1597579)) (node (lf 11142328850567594819598) (lf 1135043453861691420) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535523155985) (lf 116009885728810) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577380161132188991568) (lf 9445471637450629873684) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 13624500363) (lf 10939219996) (lf 13624500363) (lf 13624500363)) (node (lf 1107989974220062870) (lf 1144052852273938478) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711885001) (lf 630578718380752904) (lf 16711885001) (lf 16711885001)) (node (lf 17114783975) (lf 9003074047650059616292) (lf 17114783975) (lf 17114783975))) (node (node (lf 954862087250813074) (lf 109955994992656) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34638307647519) (lf 136352327729216) (lf 34638307647519) (lf 34638307647519)) (node (lf 7852597349) (lf 6051171644292049518604) (lf 7852597349) (lf 7852597349)) (node (lf 141304358985967) (lf 9445588743135569625130) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 319523) (lf 7822284261949826400280) (lf 319523) (lf 319523)) (node (lf 114912455598217) (lf 1004392886252634124) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040943819) (lf 1152998479011217420) (lf 16040943819) (lf 16040943819)) (node (lf 3473693) (lf 1044942872669356092) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000343173) (lf 3228009) (lf 10000343173) (lf 10000343173)) (node (lf 1089971177395601554) (lf 10603675678) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 131955422757064) (lf 116010422599730) (lf 131955422757064) (lf 131955422757064)) (node (lf 9445818464107210014928) (lf 882786895388966932) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 43432789811215) (lf 864791194952532022) (lf 43432789811215) (lf 43432789811215)) (node (lf 11511308769138242387992) (lf 138550545711156) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 2056415) (lf 7674512142180183867400) (lf 2056415) (lf 2056415)) (node (lf 9445854497302812360920) (lf 855775192826740774) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12282159239) (lf 1080969471201902608) (lf 12282159239) (lf 12282159239)) (node (lf 35738356260921) (lf 8855365009061525962828) (lf 35738356260921) (lf 35738356260921)) (node (lf 16443547845) (lf 6567779557548658819084) (lf 16443547845) (lf 16443547845)) (node (lf 70927023808577) (lf 936846584397103154) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 10847144907794593103878) (lf 9298239960631389061144) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 1153044109549633548) (lf 1679437) (lf 1679437)) (node (lf 132507057823949) (lf 8707908114877520871436) (lf 132507057823949) (lf 132507057823949)) (node (lf 3309863) (lf 1099009158747635772) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3277173) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864357) (lf 138549069316126) (lf 64325255864357) (lf 64325255864357)) (node (lf 9002984002601856041108) (lf 129756532932668) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 112434676557187076642734132) (lf 8560054952304818077732) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1140973577) (lf 16644333688) (lf 1140973577) (lf 1140973577)) (node (lf 68723570860085) (lf 9150512902146787754038) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980353237) (lf 7674611221371986198536) (lf 16980353237) (lf 16980353237)) (node (lf 2072701) (lf 9003074048749571244070) (lf 2072701) (lf 2072701))) (node (node (lf 3959676955) (lf 16107044880) (lf 3959676955) (lf 3959676955)) (node (lf 97926681115941660810297348) (lf 136355548954736) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 8781397853597086302220) (lf 1908841) (lf 1908841)) (node (lf 141304224686273) (lf 9445795913116475555890) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 127554490237064) (lf 864790088797028380) (lf 127554490237064) (lf 127554490237064)) (node (lf 130306960629957) (lf 116008409333780) (lf 130306960629957) (lf 130306960629957)) (node (lf 110621361578709332567834702) (lf 765690005736996878) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3178809) (lf 8707908152260916215888) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351139265865924620) (lf 13690830876) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 131405666967695) (lf 122606687027238) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129856946257) (lf 1152999578522845198) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1138699) (lf 3539327) (lf 1138699) (lf 1138699)) (node (lf 31339772698647) (lf 13690830894) (lf 31339772698647) (lf 31339772698647)) (node (lf 1630359) (lf 1099008065611399276) (lf 1630359) (lf 1630359)) (node (lf 9150688575524852891828) (lf 1044925280483246116) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 83418980840614172431630340) (lf 229392) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35738356211759) (lf 16912449594) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990887) (lf 8707718961494147710984) (lf 1990887) (lf 1990887)) (node (lf 1153060609606975708) (lf 936842186350624810) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 2080612377) (lf 864774695634190360) (lf 2080612377) (lf 2080612377)) (node (lf 1646665) (lf 1004407179635572744) (lf 1646665) (lf 1646665)) (node (lf 16712081641) (lf 1044912086343680012) (lf 16712081641) (lf 16712081641)) (node (lf 3293449) (lf 1071986461069115448) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3490133) (lf 1089541) (lf 1089541)) (node (lf 32439284441139) (lf 927828389891784734) (lf 32439284441139) (lf 32439284441139)) (node (lf 62127843418185) (lf 950367284923760682) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175194349) (lf 7231889370199221420052) (lf 16175194349) (lf 16175194349))) (node (node (lf 42333143965709) (lf 138549404860444) (lf 42333143965709) (lf 42333143965709)) (node (lf 66524279136309) (lf 864790088797077556) (lf 66524279136309) (lf 66524279136309)) (node (lf 1007709) (lf 7674476113383164837896) (lf 1007709) (lf 1007709)) (node (lf 70926621122665) (lf 765703200144965670) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1237015) (lf 136347495284752) (lf 1237015) (lf 1237015)) (node (lf 96111964126363120197550110) (lf 9298276011418640646208) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7315693637) (lf 639588116927201292) (lf 7315693637) (lf 7315693637)) (node (lf 140204578824383) (lf 8781587021274110623786) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1368227) (lf 7600959361861928157208) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443769540) (lf 116007872430092) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9224444023324234301610) (lf 8707718963693170966540) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473695) (lf 1153029265336860732) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074117765) (lf 3195245) (lf 11074117765) (lf 11074117765)) (node (lf 31339638579221) (lf 7600923336363444011038) (lf 31339638579221) (lf 31339638579221)) (node (lf 1990867) (lf 116011227922488) (lf 1990867) (lf 1990867)) (node (lf 16846332147) (lf 1098959680723976212) (lf 16846332147) (lf 16846332147))) (node (node (lf 81605370723237347941498886) (lf 1597498) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34638576115755) (lf 12214288438) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728667) (lf 738665109706276872) (lf 1728667) (lf 1728667)) (node (lf 1153058410315186392) (lf 1062940778772791334) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 3825410069) (lf 13422362640) (lf 3825410069) (lf 3825410069)) (node (lf 70922862567481) (lf 131955220676686) (lf 70922862567481) (lf 70922862567481)) (node (lf 7449944167) (lf 8560027917512914272268) (lf 7449944167) (lf 7449944167)) (node (lf 70926889525313) (lf 1153019369732112434) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 15503646887) (lf 918821190502694940) (lf 15503646887) (lf 15503646887)) (node (lf 100344827939109294114947084) (lf 1004396184921784334) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1135039063399416036) (lf 9003074034455920082956) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3457325) (lf 8707746012778725933118) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7305658333200028598407) (lf 3408249) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325524299797) (lf 100059450884142) (lf 64325524299797) (lf 64325524299797)) (node (lf 680007) (lf 134155384815676) (lf 680007) (lf 680007)) (node (lf 139104664576213) (lf 801730897383931940) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44531361882121) (lf 17046986878) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362575925) (lf 138550679928886) (lf 4362575925) (lf 4362575925)) (node (lf 778271) (lf 9445498652451324379144) (lf 778271) (lf 778271)) (node (lf 68727329366077) (lf 801734195918815274) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1946329101) (lf 1117024657037197328) (lf 1946329101) (lf 1946329101)) (node (lf 125908377215173) (lf 139654620758136) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282196222757368004680) (lf 765688906225369100) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 1157564759124345024) (lf 114354578489400) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 11476942986) (lf 900819985864507420) (lf 11476942986) (lf 11476942986)) (node (lf 8707854109071898132676) (lf 1153037513016737812) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 140203907735787) (lf 8781415869095107444750) (lf 140203907735787) (lf 140203907735787)) (node (lf 3326265) (lf 9445831958406169002064) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1335429) (lf 3424585) (lf 1335429) (lf 1335429)) (node (lf 34637770743823) (lf 1144027563506122780) (lf 34637770743823) (lf 34637770743823)) (node (lf 8781650092566125297862) (lf 1044957720237375526) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 70926084186217) (lf 8781587005880947834894) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9597722763) (lf 107215269134352) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855654) (lf 1144027563506122798) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385289) (lf 1153052361456877678) (lf 5973385289) (lf 5973385289)) (node (lf 8121147447) (lf 1153011673150750756) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108257235091) (lf 139646432673808) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823350956079) (lf 9150485886046581620800) (lf 69823350956079) (lf 69823350956079)) (node (lf 1925315) (lf 8707800026287440527368) (lf 1925315) (lf 1925315)) (node (lf 2089087) (lf 1098971775351881770) (lf 2089087) (lf 2089087))) (node (node (lf 4362330137) (lf 819738698957897752) (lf 4362330137) (lf 4362330137)) (node (lf 57730333745221) (lf 950373879711924232) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925227) (lf 1152998479011184652) (lf 1925227) (lf 1925227)) (node (lf 3162383) (lf 882809985133166652) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 92487031319406406334308386) (lf 1144001175226794014) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912858317001) (lf 1044957720505810986) (lf 114912858317001) (lf 114912858317001)) (node (lf 141303419347177) (lf 9002812830075578630164) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9463480452) (lf 105557613084718) (lf 9463480452) (lf 9463480452)) (node (lf 35737953542169) (lf 9150449850652492824628) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007643) (lf 9002641686692668473352) (lf 1007643) (lf 1007643)) (node (lf 113643749955258445950943320) (lf 8707628905994274553894) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10268893331) (lf 100059450884112) (lf 10268893331) (lf 10268893331)) (node (lf 140200686117023) (lf 8855355999663247949896) (lf 140200686117023) (lf 140200686117023)) (node (lf 6778560549) (lf 9002650696090946486284) (lf 6778560549) (lf 6778560549)) (node (lf 9445881521099197104318) (lf 9445777894319919530026) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10773348927598900822020) (lf 9298077831044803428376) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8560262142083443769480) (lf 1004407179904008204) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8389533805) (lf 8707745985290935238668) (lf 8389533805) (lf 8389533805)) (node (lf 3195173) (lf 1153035862406725692) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 64325524299827) (lf 112160789856286) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762974726248130400632900) (lf 129756532932664) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 6272640672762163413028) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 927828394254614662) (lf 13087801408) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 94905178124558541550600218) (lf 9150449851752004452406) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956932425629850) (lf 747672308961034248) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8389615675) (lf 8707718977986822127654) (lf 8389615675) (lf 8389615675))) (node (node (lf 972861642219094152) (lf 13690830864) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 17181450430) (lf 9150666037728258162766) (lf 17181450430) (lf 17181450430)) (node (lf 16577798375) (lf 6272640659568023879692) (lf 16577798375) (lf 16577798375)) (node (lf 141304359002361) (lf 1071954575231516722) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 15637733541) (lf 3892690972) (lf 15637733541) (lf 15637733541)) (node (lf 112713566560397) (lf 1004407180038225934) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135039063399366860) (lf 738668408241160206) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3375413) (lf 8707908142365311565886) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 99517816152213) (lf 105557411708974) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777875) (lf 1062972120357503038) (lf 1777875) (lf 1777875)) (node (lf 139104933028053) (lf 9002812838871671652388) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 3422724115) (lf 83565970915344) (lf 3422724115) (lf 3422724115)) (node (lf 8389140541) (lf 954868679756480570) (lf 8389140541) (lf 8389140541)) (node (lf 843877) (lf 936823494652919816) (lf 843877) (lf 843877)) (node (lf 114852675792889672121417788) (lf 9445534699940041080874) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663780156267462668) (lf 819738698689249304) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 7822338331541218279556) (lf 950336496316022792) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132506789404873) (lf 7674611223571009454092) (lf 132506789404873) (lf 132506789404873)) (node (lf 3187075) (lf 134148203708472) (lf 3187075) (lf 3187075))) (node (node (lf 128654337392778) (lf 1135007169977434140) (lf 128654337392778) (lf 128654337392778)) (node (lf 8707854107422429315212) (lf 122606552809508) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140203907735759) (lf 8781451897892126474254) (lf 140203907735759) (lf 140203907735759)) (lf 3473723)))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 1335431) (lf 1335431)) (node (lf 61027123585063) (lf 16643981340) (lf 61027123585063) (lf 61027123585063)) (node (lf 8781650092016033906830) (lf 1153044111294464038) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 111225898279995991999184976) (lf 738671706507608084) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10403045515) (lf 107212584484888) (lf 10403045515) (lf 10403045515)) (node (lf 855784546461073558) (lf 16912449582) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901657) (lf 5460866824533992112136) (lf 8120901657) (lf 8120901657)) (node (lf 16712130791) (lf 8707800041680603316260) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136316053) (lf 1134993975837704208) (lf 117110136316053) (lf 117110136316053)) (node (lf 69823216705591) (lf 116561118134336) (lf 69823216705591) (lf 69823216705591)) (node (lf 1597603) (lf 8707908112678497615880) (lf 1597603) (lf 1597603)) (node (lf 115457138711704186097745982) (lf 8560145027595900534826) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 4362313745) (lf 9150404799263056248856) (lf 4362313745) (lf 4362313745)) (node (lf 99135754527527676485861384) (lf 1044957718224109576) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16846266603) (lf 1044912086343712780) (lf 16846266603) (lf 16846266603)) (node (lf 3277077) (lf 1071961172301299772) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3195235) (lf 2483200005) (lf 2483200005)) (node (lf 819754100241744018) (lf 9371765731446508404766) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 114912791199944) (lf 1071979318270083114) (lf 114912791199944) (lf 114912791199944)) (node (lf 141303419314385) (lf 1062930883168108564) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 112159649513604) (lf 139651063988270) (lf 112159649513604) (lf 112159649513604)) (node (lf 11511056563710617616408) (lf 116560312827956) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1810635) (lf 7674485120582419595272) (lf 1810635) (lf 1810635)) (node (lf 141303956283625) (lf 801731997163995174) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10671546515) (lf 900825483422728208) (lf 10671546515) (lf 10671546515)) (node (lf 139650863194270) (lf 136352864600136) (lf 139650863194270) (lf 139650863194270)) (node (lf 15638241445) (lf 8707529812508821061644) (lf 15638241445) (lf 15638241445)) (node (lf 70927023841401) (lf 9445804915917683802154) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1026919682161262724) (lf 131951596797976) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15772262603) (lf 1062965519932293132) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091627) (lf 8560226075896518934540) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162407) (lf 1153049056546455612) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 2617368583) (lf 2617368583)) (node (lf 33538930286629) (lf 9150539910550412492830) (lf 33538930286629) (lf 33538930286629)) (node (lf 134704470204565) (lf 116011630624828) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727597867061) (lf 765702100364902436) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 927828394254614662) (lf 14228414548) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35738222026781) (lf 9298059833138968330294) (lf 35738222026781) (lf 35738222026781)) (node (lf 8389369933) (lf 765686707202113544) (lf 8389369933) (lf 8389369933)) (node (lf 16980599019) (lf 8707800042780114944038) (lf 16980599019) (lf 16980599019))) (node (node (lf 118757524668552) (lf 13825064976) (lf 118757524668552) (lf 118757524668552)) (node (lf 1663171) (lf 138552693194836) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 7231871351402665394188) (lf 16040911015) (lf 16040911015)) (node (lf 141304358969537) (lf 9445669812326908952626) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1351817) (lf 376860) (lf 1351817) (lf 1351817)) (node (lf 114912724033677) (lf 1062972117136277518) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574799) (lf 747675607495917582) (lf 69826572574799) (lf 69826572574799)) (node (lf 3359031) (lf 8707800059272789360708) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10268778631) (lf 3441021) (lf 10268778631) (lf 10268778631)) (node (lf 99517749035156) (lf 136347495383086) (lf 99517749035156) (lf 99517749035156)) (node (lf 1777815) (lf 1044957723055947856) (lf 1777815) (lf 1777815)) (node (lf 136905641074869) (lf 936838887815708708) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7748434236364146507923) (lf 10200743952) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570810909) (lf 1144019866924613690) (lf 68723570810909) (lf 68723570810909)) (node (lf 942147) (lf 882780298319200264) (lf 942147) (lf 942147)) (node (lf 141304224768237) (lf 936842186350592042) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 87421577519247) (lf 10200776728) (lf 87421577519247) (lf 87421577519247)) (node (lf 1630279) (lf 1004393985495842824) (lf 1630279) (lf 1630279)) (node (lf 15638257865) (lf 9445498654650347634700) (lf 15638257865) (lf 15638257865)) (node (lf 3285391) (lf 1062953972912341048) (lf 3285391) (lf 3285391))) (node (node (lf 4093992973) (lf 136347495383068) (lf 4093992973) (lf 4093992973)) (node (lf 100949364644900102929465414) (lf 1062965521542905892) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1144046262788374758) (lf 1071934784022183950) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3277119))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 90117) (lf 90117)) (node (lf 7315169293) (lf 12885426204) (lf 7315169293) (lf 7315169293)) (node (lf 114912858300559) (lf 950352991003951142) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 1062927584633257998) (lf 1974385) (lf 1974385))) (node (node (lf 13490004101) (lf 3408255) (lf 13490004101) (lf 13490004101)) (node (lf 34638441930803) (lf 1144019866924613678) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023647) (lf 1071984269629177960) (lf 2023647) (lf 2023647)) (node (lf 9298276040563618513108) (lf 855774093315112996) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 46732801155093) (lf 3892543504) (lf 46732801155093) (lf 46732801155093)) (node (lf 35738356244527) (lf 14227767354) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876163) (lf 1098953083654209544) (lf 1876163) (lf 1876163)) (node (lf 139104664527069) (lf 1153014971685601322) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 999903581552459918) (lf 8855148807692109463576) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15503843527) (lf 116007604027400) (lf 15503843527) (lf 15503843527)) (node (lf 16712016101) (lf 855760899175546892) (lf 16712016101) (lf 16712016101)) (node (lf 3178761) (lf 1062963868517138488) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 1974465) (lf 819741997224280094) (lf 1974465) (lf 1974465)) (node (lf 62127843434569) (lf 122606955495466) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192107241) (lf 747678906030800916) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7453250302387237781643) (lf 107215269134364) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653868811560468630) (lf 7527091336166825705524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564270233) (lf 630578718649188360) (lf 14564270233) (lf 14564270233)) (node (lf 17114783927) (lf 9445795905419894161444) (lf 17114783927) (lf 17114783927))) (node (node (lf 7822230218758660702340) (lf 112155286683664) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 69823216672815) (lf 138551351017536) (lf 69823216672815) (lf 69823216672815)) (node (lf 7047258181) (lf 6124958620587021942796) (lf 7047258181) (lf 7047258181)) (node (lf 141304358985919) (lf 9002893906963499352106) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 352291) (lf 105563317338136) (lf 352291) (lf 352291)) (node (lf 128107668906181) (lf 950350790235832332) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943787) (lf 7231979437793722482700) (lf 16040943787) (lf 16040943787)) (node (lf 3490077) (lf 1062957271447273532) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3260777) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 1080950779504181278) (lf 1482805) (lf 1482805)) (node (lf 696403) (lf 1062965522482430002) (lf 696403) (lf 696403)) (node (lf 1990771) (lf 1044916484390223892) (lf 1990771) (lf 1990771))) (node (node (lf 43433863553039) (lf 12215148598) (lf 43433863553039) (lf 43433863553039)) (node (lf 34638710399027) (lf 139650057355316) (lf 34638710399027) (lf 34638710399027)) (node (lf 1826971) (lf 8707529810309797806088) (lf 1826971) (lf 1826971)) (node (lf 1153058410315284712) (lf 882796790993616934) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6715326495144419672198) (lf 1116998268757737488) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362592317) (lf 116561923440716) (lf 4362592317) (lf 4362592317)) (node (lf 16443547813) (lf 738667308461096972) (lf 16443547813) (lf 16443547813)) (node (lf 70927023743041) (lf 1044932977064607794) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 10847144912192639614982) (lf 86864505847836) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928820162629) (lf 1004392886386851854) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091597) (lf 9003056020057410568204) (lf 139104396091597) (lf 139104396091597)) (node (lf 3326247) (lf 1153052355081388092) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3309941) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864341) (lf 139648580960286) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 129757338239036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104933028083) (lf 8707628904894762926116) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 44531361898505) (lf 16644595832) (lf 44531361898505) (lf 44531361898505)) (node (lf 4094124061) (lf 116560447045686) (lf 4094124061) (lf 4094124061)) (node (lf 16980353229) (lf 8560054936911655288840) (lf 16980353229) (lf 16980353229)) (node (lf 70926889558125) (lf 9445795906519405789222) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10671579283) (lf 16643981328) (lf 10671579283) (lf 10671579283)) (node (lf 97926681115943859833552900) (lf 138554572243056) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66528037642313) (lf 9002758782482003574796) (lf 66528037642313) (lf 66528037642313)) (node (lf 141303956250817) (lf 9445831941913494585394) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1400875) (lf 12080021532) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 1044951121959649300) (lf 121509793800333) (lf 121509793800333)) (node (lf 110621361578709332567834670) (lf 765690006005432334) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3211577) (lf 9445777915210640457808) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1106053) (lf 3293509) (lf 1106053) (lf 1106053)) (node (lf 34637770743847) (lf 1117004865827602460) (lf 34637770743847) (lf 34637770743847)) (node (lf 113813078204559) (lf 116009617293350) (lf 113813078204559) (lf 113813078204559)) (node (lf 70926084202601) (lf 9002866869972572291086) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 1006739467) (lf 3244417) (lf 1006739467) (lf 1006739467)) (node (lf 65424767508519) (lf 13825065006) (lf 65424767508519) (lf 65424767508519)) (node (lf 2023575) (lf 1099008066416705644) (lf 2023575) (lf 2023575)) (node (lf 9298262528114529304756) (lf 1062939679261163556) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 83418980840616371454885892) (lf 131948911755280) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 35738356211743) (lf 17046683706) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892547) (lf 7674728314962298044424) (lf 1892547) (lf 1892547)) (node (lf 1153060609606910172) (lf 1044928579018129450) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 2080612369) (lf 10200924184) (lf 2080612369) (lf 2080612369)) (node (lf 57729259987013) (lf 950367282642059272) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145161) (lf 1062926485121597452) (lf 16175145161) (lf 16175145161)) (node (lf 3326217) (lf 1099008059235991608) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3539285) (lf 872488965) (lf 872488965)) (node (lf 63225878470707) (lf 10603577374) (lf 63225878470707) (lf 63225878470707)) (node (lf 44535388905489) (lf 950373881993625642) (lf 44535388905489) (lf 44535388905489)) (node (lf 16175194345) (lf 801722101290909716) (lf 16175194345) (lf 16175194345))) (node (node (lf 5167521805) (lf 10940039198) (lf 5167521805) (lf 5167521805)) (node (lf 35737953558553) (lf 12080070708) (lf 35737953558553) (lf 35737953558553)) (node (lf 761883) (lf 8559919828922833928200) (lf 761883) (lf 761883)) (node (lf 70926621122617) (lf 7231889380094826070054) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 2080579607) (lf 138546786975760) (lf 2080579607) (lf 2080579607)) (node (lf 96114251527134608856891438) (lf 9372062987713613070400) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 7315693605) (lf 7010402336126691033100) (lf 7315693605) (lf 7315693605)) (node (lf 140204310388927) (lf 9445669807928862441514) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1400995) (lf 109961363914776) (lf 1400995) (lf 1400995)) (node (lf 7969930299079227113608) (lf 122604942196748) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 8781505939988143390732) (lf 1941613) (lf 1941613)) (node (lf 3490079) (lf 1044949469739221052) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221601413) (lf 3244397) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864371) (lf 105563719991326) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728659) (lf 122608297689144) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 1153002877057728532) (lf 16443662515) (lf 16443662515))) (node (node (lf 113810124955787) (lf 131954482479162) (lf 113810124955787) (lf 113810124955787)) (node (lf 94902964506261946789871642) (lf 1144014369366425654) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2056395) (lf 7674584199774221926408) (lf 2056395) (lf 2056395)) (node (lf 1153058410180968664) (lf 1071947978161750054) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 31337759285257) (lf 1080973869248479248) (lf 31337759285257) (lf 31337759285257)) (node (lf 8657575993) (lf 136353267253326) (lf 8657575993) (lf 8657575993)) (node (lf 7047274535) (lf 8707601870102859120652) (lf 7047274535) (lf 7047274535)) (node (lf 70926621089857) (lf 855781789896507442) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 127005875298439) (lf 927828389891653660) (lf 127005875298439) (lf 127005875298439)) (node (lf 130306155323595) (lf 122605076414478) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080994218402152652) (lf 9445795892225754628108) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3457327) (lf 9002893917958615629886) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (node (lf 64324987297813) (lf 864791188308672558) (lf 64324987297813) (lf 64324987297813)) (node (lf 974919) (lf 140751649374268) (lf 974919) (lf 974919)) (node (lf 139104664576181) (lf 801730897652367396) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5435957261) (lf 17047249022) (lf 5435957261) (lf 5435957261)) (node (lf 35738221977629) (lf 139650191573046) (lf 35738221977629) (lf 35738221977629)) (node (lf 1827023) (lf 801715504489578504) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658419804) (lf 801734196187250730) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 4093878293) (lf 1144046255204073488) (lf 4093878293) (lf 4093878293)) (node (lf 125908377247941) (lf 139654889193596) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282196226605860044872) (lf 765688906493804556) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 1157564758855909568) (lf 127550328635448) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 15704875170) (lf 918834384642424860) (lf 15704875170) (lf 15704875170)) (node (lf 8117504253868195217548) (lf 950352990869733412) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192090831) (lf 9445498655749859262478) (lf 132507192090831) (lf 132507192090831)) (node (lf 3359035) (lf 9003074085033454960744) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3490121) (lf 1597573) (lf 1597573)) (node (lf 61027123585067) (lf 14227767324) (lf 61027123585067) (lf 61027123585067)) (node (lf 8191291231262545068174) (lf 1062965521677123622) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722695761) (lf 9445669792535699652622) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403029131) (lf 1335312) (lf 10403029131) (lf 10403029131)) (node (lf 93696104730989123407855638) (lf 14227767342) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901717) (lf 1153055659186454644) (lf 8120901717) (lf 8120901717)) (node (lf 8523800631) (lf 8707718976887310499876) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136283283) (lf 86864505847824) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823350956063) (lf 112163071557696) (lf 69823350956063) (lf 69823350956063)) (node (lf 1925283) (lf 8781587002582412951560) (lf 1925283) (lf 1925283)) (node (lf 70927023726655) (lf 1153014971685634090) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 4362330129) (lf 7379517368183718068248) (lf 4362330129) (lf 4362330129)) (node (lf 57729259970569) (lf 936823495659749384) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 855760899175579660) (lf 7449976939) (lf 7449976939)) (node (lf 3293455) (lf 936853181466918972) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 92487031301390908245950482) (lf 98966650126366) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132505178595533) (lf 1062965521945559082) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175177961) (lf 9445534687845413175316) (lf 16175177961) (lf 16175177961))) (node (node (lf 112159649513604) (lf 1335342) (lf 112159649513604) (lf 112159649513604)) (node (lf 66524816023605) (lf 9298023803242437673012) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825608356753915930) (lf 9445363544462503018504) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 113643749955258445950812216) (lf 8781415882289246978086) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10671562903) (lf 918834384642424848) (lf 10671562903) (lf 10671562903)) (node (lf 140200551833759) (lf 8855365006862502707272) (lf 140200551833759) (lf 140200551833759)) (node (lf 15906709733) (lf 9445372553860781031436) (lf 15906709733) (lf 15906709733)) (node (lf 9445881518900173848766) (lf 8781713122063677227050) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 12148056197) (lf 113259898847256) (lf 12148056197) (lf 12148056197)) (node (lf 8560262142083443753096) (lf 950367282910494732) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7584194637) (lf 8781532961585907662860) (lf 7584194637) (lf 7584194637)) (node (lf 3260709) (lf 1062977062656868412) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140480991253) (lf 113260301500446) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 134154579509304) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 747687701855387684) (lf 2007157) (lf 2007157))) (node (node (lf 113259295359110) (lf 13423370312) (lf 113259295359110) (lf 113259295359110)) (node (lf 94905178115550791936065562) (lf 9298023804341949300790) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6241820749) (lf 7674593206973476683784) (lf 6241820749) (lf 6241820749)) (node (lf 8523833403) (lf 7674728331454972461094) (lf 8523833403) (lf 8523833403))) (node (node (lf 118757524684948) (lf 1080976068271767568) (lf 118757524684948) (lf 118757524684948)) (node (lf 565315) (lf 9372081009808703979598) (lf 565315) (lf 565315)) (node (lf 15638257863) (lf 747674507715854348) (lf 15638257863) (lf 15638257863)) (node (lf 141304359002353) (lf 1098976173398392882) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1368201) (lf 105557411610652) (lf 1368201) (lf 1368201)) (node (lf 130305886871693) (lf 1004417075643023374) (lf 130305886871693) (lf 130305886871693)) (node (lf 1957999) (lf 8707601871202370748430) (lf 1957999) (lf 1957999)) (node (lf 3424565) (lf 8781695118660283990078) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205143286557491204) (lf 3375485) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 134702322573477) (lf 109955995090990) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827033) (lf 1071979319612260414) (lf 1827033) (lf 1827033)) (node (lf 139104933028021) (lf 9445534696641506197540) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10403094675) (lf 900803493189845008) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311901) (lf 12885426234) (lf 68723839311901) (lf 68723839311901)) (node (lf 876645) (lf 1062924286098341896) (lf 876645) (lf 876645)) (node (lf 114852565098911132447113276) (lf 93462515351594) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1302559) (lf 83566776254488) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 1004379691844468744) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175145191) (lf 8560054939110678544396) (lf 16175145191) (lf 16175145191)) (node (lf 3195139) (lf 140746078781496) (lf 3195139) (lf 3195139))) (node (node (lf 4093992997) (lf 1144014369366392860) (lf 4093992997) (lf 4093992997)) (node (lf 8707854109071898083468) (lf 116009483075620) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203773485263) (lf 78069352562702) (lf 140203773485263) (lf 140203773485263)) (lf 3506491)))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 61026049777679) (lf 16912449564) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712209) (lf 950357389318963242) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992464) (lf 738671706776043540) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11476787339) (lf 878307490654584856) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974220161190) (lf 17046683694) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564368585) (lf 6051162634893771505672) (lf 14564368585) (lf 14564368585)) (node (lf 16712130743) (lf 9445669804630327558180) (lf 16712130743) (lf 16712130743))) (node (node (lf 117110136283269) (lf 100059182383120) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576082975) (lf 9150539929242110165056) (lf 34638576082975) (lf 34638576082975)) (node (lf 8929278100447367282850) (lf 8781713103371979554824) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 115457138711701987074490430) (lf 8707718980185845383210) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 4362280977) (lf 900803493190123544) (lf 4362280977) (lf 4362280977)) (node (lf 114912455614661) (lf 1062965519663857672) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726091) (lf 1062926485121630220) (lf 15906726091) (lf 15906726091)) (node (lf 3293461) (lf 1098982770468175932) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 4630683653) (lf 4630683653)) (node (lf 1089971177462849698) (lf 864777994169171998) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1080978823360118984) (lf 1098994318964588586) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17248952553) (lf 1098959680723943444) (lf 17248952553) (lf 17248952553))) (node (node (lf 13691363460) (lf 12080930868) (lf 13691363460) (lf 13691363460)) (node (lf 11511308769138242404404) (lf 8855392017465150701620) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 2056413) (lf 8707502788712033533960) (lf 2056413) (lf 2056413)) (node (lf 141303956283609) (lf 8707664934791293583398) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12282159251) (lf 918839882200645648) (lf 12282159251) (lf 12282159251)) (node (lf 1144019871287656606) (lf 138551887888456) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16443613413) (lf 9002677717688710758412) (lf 16443613413) (lf 16443613413)) (node (lf 70927023841393) (lf 9445831937515448074282) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1368103) (lf 136349643374616) (lf 1368103) (lf 1368103)) (node (lf 13758980235) (lf 1062972117002059788) (lf 13758980235) (lf 13758980235)) (node (lf 132507057873101) (lf 8707800028486463782924) (lf 132507057873101) (lf 132507057873101)) (node (lf 3211559) (lf 1071986461069115452) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3506545) (lf 9597689991) (lf 9597689991)) (node (lf 33538930286613) (lf 9298113863140357341214) (lf 33538930286613) (lf 33538930286613)) (node (lf 9003002018649834406084) (lf 116012436029500) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 66528305913909) (lf 765702100633337892) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 9346855575561) (lf 14228676692) (lf 9346855575561) (lf 9346855575561)) (node (lf 68723839311931) (lf 112162400469046) (lf 68723839311931) (lf 68723839311931)) (node (lf 6241755165) (lf 765686707470549000) (lf 6241755165) (lf 6241755165)) (node (lf 17114816755) (lf 9002947947960004640806) (lf 17114816755) (lf 17114816755))) (node (node (lf 1269787) (lf 1080977167783411728) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 139652204838996) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 7674593209172499939340) (lf 16577781927) (lf 16577781927)) (node (lf 141304358904001) (lf 9003056040948131495986) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1908901) (lf 131948911902748) (lf 1908901) (lf 1908901)) (node (lf 130306960662733) (lf 1071979316391034894) (lf 130306960662733) (lf 130306960662733)) (node (lf 69826572574767) (lf 7674593210272011567118) (lf 69826572574767) (lf 69826572574767)) (node (lf 3408183) (lf 9445669822222513602628) (lf 3408183) (lf 3408183)))) (node (node (node (lf 110511187370119) (lf 3506557) (lf 110511187370119) (lf 110511187370119)) (node (lf 134152566751396) (lf 139646432919598) (lf 134152566751396) (lf 134152566751396)) (node (lf 1728711) (lf 1071979320820219984) (lf 1728711) (lf 1728711)) (node (lf 139104664461525) (lf 1062939679261130788) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1220629) (lf 1080947480969019408) (lf 1220629) (lf 1220629)) (node (lf 8389107741) (lf 13422362682) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 936823494652952584) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067245805) (lf 1044928579018096682) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 105014032031887) (lf 1134990677302804504) (lf 105014032031887) (lf 105014032031887)) (node (lf 5302198343) (lf 950352988990685192) (lf 5302198343) (lf 5302198343)) (node (lf 136905372803301) (lf 801717703512834060) (lf 136905372803301) (lf 136905372803301)) (node (lf 3318163) (lf 1071961172301299768) (lf 3318163) (lf 3318163))) (node (node (lf 7315365931) (lf 138546787074076) (lf 7315365931) (lf 7315365931)) (node (lf 100948774286038799349235726) (lf 1062972118612672548) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1080995317913796814) (lf 855761998687207438) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 3350935))))) (node (node (node (node (node (lf 90119) (lf 3195205) (lf 90119) (lf 90119)) (node (lf 7315365901) (lf 1135012667535654940) (lf 7315365901) (lf 7315365901)) (node (lf 131405666967751) (lf 1004396186532397094) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856946281) (lf 1071934784022216718) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13490135177) (lf 3441023) (lf 13490135177) (lf 13490135177)) (node (lf 31339772796967) (lf 927851479636181038) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826967) (lf 1099005866588143720) (lf 1826967) (lf 1826967)) (node (lf 9298276040563618513076) (lf 882795691481989156) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 46732801187861) (lf 109955994845200) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356244511) (lf 16107044922) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876131) (lf 1152996279987961864) (lf 1876131) (lf 1876131)) (node (lf 9445872513900345131228) (lf 855777391849996330) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 999903581552427150) (lf 9150296712871999160344) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 13893165191) (lf 122604673794056) (lf 13893165191) (lf 13893165191)) (node (lf 15638241481) (lf 882782497342423052) (lf 15638241481) (lf 15638241481)) (node (lf 3211529) (lf 1153035862406725688) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 1966272) (lf 86865311285278) (lf 1966272) (lf 1966272)) (node (lf 44535523123217) (lf 950363986388828202) (lf 44535523123217) (lf 44535523123217)) (node (lf 141303419363565) (lf 765693304271880212) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1155085) (lf 1335324) (lf 1155085) (lf 1155085)) (node (lf 35737953558581) (lf 100067638165556) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711884953) (lf 7010393326728413020168) (lf 16711884953) (lf 16711884953)) (node (lf 16577781943) (lf 9445831934216913190948) (lf 16577781943) (lf 16577781943))) (node (node (lf 954862087049461892) (lf 376848) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823216672799) (lf 139650862661696) (lf 69823216672799) (lf 69823216672799)) (node (lf 7047258149) (lf 6272532573176966791180) (lf 7047258149) (lf 7047258149)) (node (lf 141304358887615) (lf 9445615764733333897258) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 417827) (lf 8855301930079440338968) (lf 417827) (lf 417827)) (node (lf 128106595131529) (lf 950352989259120652) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250155) (lf 7674701295563557027852) (lf 16846250155) (lf 16846250155)) (node (lf 3522845) (lf 1071964470836232252) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 13221568645) (lf 13221568645)) (node (lf 33538930286643) (lf 1116979577060016158) (lf 33538930286643) (lf 33538930286643)) (node (lf 1745107) (lf 14160461880) (lf 1745107) (lf 1745107)) (node (lf 8255348851) (lf 1062930883168141332) (lf 8255348851) (lf 8255348851))) (node (node (lf 43433863667727) (lf 13087719478) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638710399019) (lf 9150666023434607001652) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728715) (lf 6272631650169745866760) (lf 1728715) (lf 1728715)) (node (lf 1153058410315284696) (lf 936839987327369254) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1253401) (lf 918844280247222288) (lf 1253401) (lf 1253401)) (node (lf 4362592313) (lf 131955086458956) (lf 4362592313) (lf 4362592313)) (node (lf 15369543845) (lf 738667308729532428) (lf 15369543845) (lf 15369543845)) (node (lf 70926889590897) (lf 1071954575231483954) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 88859811120685952352403462) (lf 86865311154204) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 1004393985898496014) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127590605) (lf 9445777877827245113356) (lf 139104127590605) (lf 139104127590605)) (node (lf 3162411) (lf 1153055653616320572) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (node (lf 33538661720085) (lf 9298275992726942973982) (lf 33538661720085) (lf 33538661720085)) (node (lf 974937) (lf 130856849883196) (lf 974937) (lf 974937)) (node (lf 136905641320661) (lf 8781415881189735350308) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5435957263) (lf 16912769148) (lf 5435957263) (lf 5435957263)) (node (lf 8389107771) (lf 131953610063926) (lf 8389107771) (lf 8389107771)) (node (lf 778319) (lf 8707628889501600137224) (lf 778319) (lf 778319)) (node (lf 70926889558077) (lf 9003083055948826001446) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10671579275) (lf 16912449552) (lf 10671579275) (lf 10671579275)) (node (lf 117111747322053) (lf 139654083887216) (lf 117111747322053) (lf 117111747322053)) (node (lf 13282196226605860044900) (lf 9445480640251838119948) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 1157564759124410608) (lf 104457765879864) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 3959808043) (lf 100059450884124) (lf 3959808043) (lf 3959808043)) (node (lf 130305886822541) (lf 1062965520469164052) (lf 130305886822541) (lf 130305886822541)) (node (lf 110620845065368920025317422) (lf 8560054940210190172174) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3277113) (lf 9445795929609149972560) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1138821) (lf 3342661) (lf 1138821) (lf 1138821)) (node (lf 25841409253391) (lf 1144026463994478620) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717199) (lf 122606687060006) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856913489) (lf 7674728318260832927758) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2885787659) (lf 3277185) (lf 2885787659) (lf 2885787659)) (node (lf 34638307680295) (lf 1080977167783411758) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002143725928598) (lf 1153051261139943532) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9298276040562678857908) (lf 1071946878650122276) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 83418980840616371656237060) (lf 136347495137296) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 69823350956087) (lf 1135043453861691450) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892515) (lf 8781532959386884407304) (lf 1892515) (lf 1892515)) (node (lf 1139548161054703836) (lf 1062942977796046890) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 4362330141) (lf 98966247473176) (lf 4362330141) (lf 4362330141)) (node (lf 57729796874309) (lf 1004410478170505224) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016073) (lf 1071933684510556172) (lf 16712016073) (lf 16712016073)) (node (lf 3195149) (lf 1153051255569743928) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (node (lf 63225878437907) (lf 1080950779504082974) (lf 63225878437907) (lf 63225878437907)) (node (lf 62127843418129) (lf 1004417077522071594) (lf 62127843418129) (lf 62127843418129)) (node (lf 17248952559) (lf 801722101559345172) (lf 17248952559) (lf 17248952559))) (node (node (lf 5167620109) (lf 13087522846) (lf 5167620109) (lf 5167620109)) (node (lf 66524816023607) (lf 7822284277342989189172) (lf 66524816023607) (lf 66524816023607)) (node (lf 1007691) (lf 8707493781512778776584) (lf 1007691) (lf 1007691)) (node (lf 66528306077753) (lf 7674611237864660615206) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691192343) (lf 139646432821264) (lf 3691192343) (lf 3691192343)) (node (lf 106115691372703) (lf 7600977402648716738632) (lf 106115691372703) (lf 106115691372703)) (node (lf 7852564549) (lf 8707502790911056789516) (lf 7852564549) (lf 7852564549)) (node (lf 9445881521099734106334) (lf 8707908131370195288106) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1466531) (lf 8855337958876459368472) (lf 1466531) (lf 1466531)) (node (lf 8560226109437932765320) (lf 116007872462860) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584194661) (lf 9002866868873060663308) (lf 7584194661) (lf 7584194661)) (node (lf 3277089) (lf 1062963868517138492) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074183301) (lf 3162479) (lf 11074183301) (lf 11074183301)) (node (lf 33538661834789) (lf 9371810767442782191646) (lf 33538661834789) (lf 33538661834789)) (node (lf 1744981) (lf 122609505796152) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 9445777882225291624468) (lf 16577880243) (lf 16577880243))) (node (node (lf 113810124955783) (lf 927847081589628992) (lf 113810124955783) (lf 113810124955783)) (node (lf 94905178124558541550665770) (lf 7600923349557583544374) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1663131) (lf 8707601867903835865096) (lf 1663131) (lf 1663131)) (node (lf 2056315) (lf 1098969576328626214) (lf 2056315) (lf 2056315))) (node (node (lf 3825410057) (lf 1117002666804314128) (lf 3825410057) (lf 3825410057)) (node (lf 11806492703664705601592) (lf 138552290541646) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449927719) (lf 8781388846397831544844) (lf 7449927719) (lf 7449927719)) (node (lf 116061638510497148659695680) (lf 936846584397135922) (lf 116061638510497148659695680) (lf 116061638510497148659695680))) (node (node (lf 1035927981061849222) (lf 10603446300) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724082829) (lf 116008006680590) (lf 114912724082829) (lf 114912724082829)) (node (lf 1135039063399416012) (lf 9445831921022773657612) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3162419) (lf 8707800055974254477374) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 40133852274697) (lf 40133852274697)) (node (lf 93091568025198314593337364) (lf 12214255662) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 974871) (lf 140752454680636) (lf 974871) (lf 974871)) (node (lf 134706483601589) (lf 7674647265562168016932) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5435957257) (lf 1135039060579942512) (lf 5435957257) (lf 5435957257)) (node (lf 68723839311925) (lf 9298276005921082507318) (lf 68723839311925) (lf 68723839311925)) (node (lf 2089183) (lf 7674647250169005228040) (lf 2089183) (lf 2089183)) (node (lf 114852675792889672658419772) (lf 7010564482205951082538) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 4093878285) (lf 83565970948120) (lf 4093878285) (lf 4093878285)) (node (lf 117111747289221) (lf 9298276037806919712880) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282196226605860028488) (lf 7010528436916257636364) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 1157563659344281792) (lf 129749620326456) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 128654337392778) (lf 12214255644) (lf 128654337392778) (lf 128654337392778)) (node (lf 8707800064226900869260) (lf 1004396186398179364) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140203907735783) (lf 801718803024461838) (lf 140203907735783) (lf 140203907735783)) (node (lf 3391803) (lf 9445795942803289505896) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 61026049810447) (lf 1135023662652096540) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125297806) (lf 1062972118746890278) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 70926084186193) (lf 9445804900524521013262) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 11476770955) (lf 548880) (lf 11476770955) (lf 11476770955)) (node (lf 93696104730988573316399126) (lf 16107044910) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5973385241) (lf 1153055659991761012) (lf 5973385241) (lf 5973385241)) (node (lf 16712130803) (lf 8781505953182282924068) (lf 16712130803) (lf 16712130803))) (node (node (lf 99516071190661) (lf 918821190502694928) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638576148527) (lf 113262583201856) (lf 34638576148527) (lf 34638576148527)) (node (lf 1990851) (lf 9002947931467330224136) (lf 1990851) (lf 1990851)) (node (lf 115457138711704186634747998) (lf 7231979454286396899370) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1946361873) (lf 7527091320773662916632) (lf 1946361873) (lf 1946361873)) (node (lf 57729796874249) (lf 1004417075240370184) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960491) (lf 882782497342455820) (lf 7449960491) (lf 7449960491)) (node (lf 3178773) (lf 1044939574134423612) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 2483134469) (lf 2483134469)) (node (lf 100617462112403) (lf 819741997492781086) (lf 100617462112403) (lf 100617462112403)) (node (lf 132505178595529) (lf 1062972119015325738) (lf 132505178595529) (lf 132505178595529)) (node (lf 17248952557) (lf 81367887446036) (lf 17248952557) (lf 17248952557))) (node (node (lf 112159649513604) (lf 1597486) (lf 112159649513604) (lf 112159649513604)) (node (lf 66524279119897) (lf 109963242962996) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827037) (lf 6272532570977943535624) (lf 1827037) (lf 1827037)) (node (lf 113643749955258445145505848) (lf 9002776811174164250662) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10268893319) (lf 12214255632) (lf 10268893319) (lf 10268893319)) (node (lf 105565935550622) (lf 116561655005256) (lf 105565935550622) (lf 105565935550622)) (node (lf 16443580645) (lf 666609714691473420) (lf 16443580645) (lf 16443580645)) (node (lf 9408965512754617893054) (lf 9003074050948594499626) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15369412773) (lf 8855364980474223640600) (lf 15369412773) (lf 15369412773)) (node (lf 5302231115) (lf 1004417075508805644) (lf 5302231115) (lf 5302231115)) (node (lf 8389501005) (lf 9002893890470824935436) (lf 8389501005) (lf 8389501005)) (node (lf 3309861) (lf 1071984262045827132) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3375473) (lf 1006706695) (lf 1006706695)) (node (lf 64324987412517) (lf 9298086841542593069086) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632852) (lf 140751649374264) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 64329148440629) (lf 747687702123823140) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 113260302033034) (lf 13691805772) (lf 113260302033034) (lf 113260302033034)) (node (lf 35738222026805) (lf 7527172402059630149686) (lf 35738222026805) (lf 35738222026805)) (node (lf 8389369941) (lf 8707610875103090622472) (lf 8389369941) (lf 8389369941)) (node (lf 17114833147) (lf 8707745999584586399782) (lf 17114833147) (lf 17114833147))) (node (node (lf 972861642219094152) (lf 1117004865827602448) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1614019) (lf 131955623329876) (lf 1614019) (lf 1614019)) (node (lf 16577847527) (lf 747674507984289804) (lf 16577847527) (lf 16577847527)) (node (lf 141304359002305) (lf 1153019369732145202) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1908903) (lf 112155286683676) (lf 1908903) (lf 1908903)) (node (lf 121510062301381) (lf 1044957718626762766) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856929871) (lf 8781388847497343172622) (lf 62129856929871) (lf 62129856929871)) (node (lf 3506485) (lf 9003074061943710777406) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740205143287027277830) (lf 3391869) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 134702322573461) (lf 113254932627502) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777863) (lf 1062965523690389572) (lf 1777863) (lf 1777863)) (node (lf 136905641205973) (lf 90163980468260) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12013707411) (lf 918817891967762448) (lf 12013707411) (lf 12013707411)) (node (lf 4094074909) (lf 1116998268757737530) (lf 4094074909) (lf 4094074909)) (node (lf 942183) (lf 1098953083654176776) (lf 942183) (lf 942183)) (node (lf 114852675792886373586534460) (lf 855777391849963562) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4228112399) (lf 864774695634042904) (lf 4228112399) (lf 4228112399)) (node (lf 8412670170696942895236) (lf 1004380791356112904) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835915977) (lf 8707628891700623392780) (lf 136904835915977) (lf 136904835915977)) (node (lf 3219847) (lf 936853181466918968) (lf 3219847) (lf 3219847))) (node (node (lf 2885984269) (lf 105557411708956) (lf 2885984269) (lf 2885984269)) (node (lf 1695823) (lf 122606552842276) (lf 1695823) (lf 1695823)) (node (lf 140203773452495) (lf 936826793187803150) (lf 140203773452495) (lf 140203773452495)) (lf 3522875)))) (node (node (node (node (lf 1204363) (lf 3440975) (lf 1204363) (lf 1204363)) (node (lf 61027123585039) (lf 17046683676) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535523156041) (lf 116009885696042) (lf 44535523156041) (lf 44535523156041)) (node (lf 13577380161132323242064) (lf 7674584206371291693076) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13624270987) (lf 10939990040) (lf 13624270987) (lf 13624270987)) (node (lf 1107989974220161174) (lf 1135039055815114798) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711885013) (lf 6124949611188743929864) (lf 16711885013) (lf 16711885013)) (node (lf 17114783987) (lf 8707908128071660404772) (lf 17114783987) (lf 17114783987))) (node (node (lf 810731505810817156) (lf 3892690960) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823216705583) (lf 9298113881832055013440) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876069) (lf 9003074032256896827400) (lf 1876069) (lf 1876069)) (node (lf 115457101795695841518534718) (lf 8781505956480817807402) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10625612833327407104016) (lf 10201022488) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 128106595147973) (lf 950340894631034892) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726059) (lf 1071933684510588940) (lf 15906726059) (lf 15906726059)) (node (lf 3391773) (lf 1153025966801928252) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 4630814725) (lf 4630814725)) (node (lf 8929043885775664726162) (lf 927828389891883038) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 131955422773452) (lf 1153037514493132842) (lf 131955422773452) (lf 131955422773452)) (node (lf 16175145169) (lf 1153002877057695764) (lf 16175145169) (lf 16175145169))) (node (node (lf 1171471) (lf 13087703092) (lf 1171471) (lf 1171471)) (node (lf 11511308765289750364184) (lf 131953475846196) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1810587) (lf 6272559592575707807752) (lf 1810587) (lf 1810587)) (node (lf 136905641238745) (lf 91263492096038) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10671546503) (lf 927847081589604368) (lf 10671546503) (lf 10671546503)) (node (lf 139650796011678) (lf 139651399532616) (lf 139650796011678) (lf 139650796011678)) (node (lf 15906676933) (lf 9445399575458545303564) (lf 15906676933) (lf 15906676933)) (node (lf 70927023841345) (lf 97860561862706) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10846928735012479320070) (lf 138548666662936) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15772278987) (lf 1098994316951322636) (lf 15772278987) (lf 15772278987)) (node (lf 139104127639757) (lf 8781587004781436207116) (lf 139104127639757) (lf 139104127639757)) (node (lf 3227943) (lf 1099008059235991612) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355786375) (lf 3178869) (lf 13355786375) (lf 13355786375)) (node (lf 64325524332597) (lf 131951999451166) (lf 64325524332597) (lf 64325524332597)) (node (lf 8117540287063797563540) (lf 122609505796156) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727329169461) (lf 7010528450110397169700) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1140973581) (lf 16107462768) (lf 1140973581) (lf 1140973581)) (node (lf 4094124085) (lf 9298077847537477845046) (lf 4094124085) (lf 4094124085)) (node (lf 8389369885) (lf 7010528434717234380808) (lf 8389369885) (lf 8389369885)) (node (lf 17114816747) (lf 9445669805729839185958) (lf 17114816747) (lf 17114816747))) (node (node (lf 2080612379) (lf 1135020364117164048) (lf 2080612379) (lf 2080612379)) (node (lf 46734412161093) (lf 9150666041026793046100) (lf 46734412161093) (lf 46734412161093)) (node (lf 15503777959) (lf 8560036924712169029644) (lf 15503777959) (lf 15503777959)) (node (lf 141304224751857) (lf 9445777898717966041138) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 15637717129) (lf 139646432821276) (lf 15637717129) (lf 15637717129)) (node (lf 121510062301325) (lf 1153044109683851278) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856700463) (lf 8707610878401625505806) (lf 62129856700463) (lf 62129856700463)) (node (lf 3424567) (lf 9003074065242245660740) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13490004103) (lf 3539325) (lf 13490004103) (lf 13490004103)) (node (lf 134152566751380) (lf 927847081589604398) (lf 134152566751380) (lf 134152566751380)) (node (lf 2023635) (lf 1153044114113036368) (lf 2023635) (lf 2023635)) (node (lf 139104664461493) (lf 1071946878650089508) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46732801122323) (lf 86863432089616) (lf 46732801122323) (lf 46732801122323)) (node (lf 95509714830349899919687708) (lf 1117002666804314170) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1892581) (lf 1044909887320457224) (lf 1892581) (lf 1892581)) (node (lf 141304224719085) (lf 1062942977796014122) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 105014031999119) (lf 1143997876691763224) (lf 105014031999119) (lf 105014031999119)) (node (lf 13893181639) (lf 1004396184519131144) (lf 13893181639) (lf 13893181639)) (node (lf 132506789388489) (lf 7010564465713276665868) (lf 132506789388489) (lf 132506789388489)) (node (lf 3350935) (lf 1098982770468175928) (lf 3350935) (lf 3350935))) (node (node (lf 7315218445) (lf 139646432919580) (lf 7315218445) (lf 7315218445)) (node (lf 100949364644900102929465358) (lf 1071979317867429924) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1144046262788374734) (lf 882783596854083598) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 3375425))))) (node (node (node (node (node (lf 155655) (lf 3227973) (lf 155655) (lf 155655)) (node (lf 1351112876378849292) (lf 13422362652) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 114912858267791) (lf 116009617260582) (lf 114912858267791) (lf 114912858267791)) (node (lf 70926084202605) (lf 1098956382189092878) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 900803497552822404) (lf 3473791) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 34638441930791) (lf 13422362670) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023623) (lf 1071986467847127148) (lf 2023623) (lf 2023623)) (node (lf 9298276040563618382004) (lf 936838887815741476) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 83417800140907063963435012) (lf 113254932381712) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 69823350956091) (lf 16643981370) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925351) (lf 7674701293364533772296) (lf 1925351) (lf 1925351)) (node (lf 1153060609606975724) (lf 882798990016872490) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 8191210140077751713934) (lf 9371657641756916432920) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8486430125394151096454) (lf 950363984107126792) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803273) (lf 936825693676175372) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260681) (lf 1062977062656868408) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466419) (lf 864777994169073694) (lf 1466419) (lf 1466419)) (node (lf 62127843434513) (lf 1004407181917274154) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192107217) (lf 765693304540315668) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1946296333) (lf 1597468) (lf 1946296333) (lf 1946296333)) (node (lf 31339772813337) (lf 9150404814656219037748) (lf 31339772813337) (lf 31339772813337)) (node (lf 1117012018828214424) (lf 7231754255613330292744) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 2039929) (lf 765703199876530214) (lf 2039929) (lf 2039929))) (node (node (lf 954862087250813060) (lf 131948911902736) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 69823216607263) (lf 9372026958916594040896) (lf 69823216607263) (lf 69823216607263)) (node (lf 7852630117) (lf 639588116658765836) (lf 7852630117) (lf 7852630117)) (node (lf 140204578889919) (lf 8707800044979138199594) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1351843) (lf 9150449835259330035736) (lf 1351843) (lf 1351843)) (node (lf 128107132035209) (lf 950357387305697292) (lf 128107132035209) (lf 128107132035209)) (node (lf 15772246187) (lf 8560145011103226118156) (lf 15772246187) (lf 15772246187)) (node (lf 3408159) (lf 1098986069003108412) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 10000375941) (lf 10000375941)) (node (lf 31339638579237) (lf 1144001175226892318) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728707) (lf 14965768248) (lf 1728707) (lf 1728707)) (node (lf 7852679219) (lf 1071938082557100052) (lf 7852679219) (lf 7852679219))) (node (node (lf 81604190059559036492267526) (lf 1335354) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 33539064487979) (lf 9298239976024551850036) (lf 33539064487979) (lf 33539064487979)) (node (lf 2056403) (lf 738665109437841416) (lf 2056403) (lf 2056403)) (node (lf 1121531563521933528) (lf 1044926379994873894) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1677893641) (lf 927851479636181008) (lf 1677893641) (lf 1677893641)) (node (lf 4362575929) (lf 138552156323916) (lf 4362575929) (lf 4362575929)) (node (lf 1892455) (lf 7674584201973245181964) (lf 1892455) (lf 1892455)) (node (lf 70926889590849) (lf 1098976173398360114) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 12282290311) (lf 864777994168942620) (lf 12282290311) (lf 12282290311)) (node (lf 59928551661581) (lf 950352989393338382) (lf 59928551661581) (lf 59928551661581)) (node (lf 9298240007368016167116) (lf 8781713105571002810380) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3195179) (lf 7674728344649111994430) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13356032135) (lf 3375481) (lf 13356032135) (lf 13356032135)) (node (lf 64325524299813) (lf 12080021550) (lf 64325524299813) (lf 64325524299813)) (node (lf 729111) (lf 134154579509308) (lf 729111) (lf 729111)) (node (lf 136905641320629) (lf 9445498667844487168036) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1140957193) (lf 16913031292) (lf 1140957193) (lf 1140957193)) (node (lf 68723570860061) (lf 136351656640566) (lf 68723570860061) (lf 68723570860061)) (node (lf 1040479) (lf 9002776794681489833992) (lf 1040479) (lf 1040479)) (node (lf 70926889492541) (lf 9445804913718660546598) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 86871821664394) (lf 17046683664) (lf 86871821664394) (lf 86871821664394)) (node (lf 112713432342661) (lf 138555109113976) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282160193960349040712) (lf 6567806579146423091212) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 1157564759124410560) (lf 107756703416376) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 90068884532267569981440010) (lf 864791188308672540) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306960629901) (lf 1098994317488193556) (lf 130306960629901) (lf 130306960629901)) (node (lf 110621361574202983892762670) (lf 8707628892800135020558) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3309881) (lf 9445804936808404729936) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204357) (lf 3408201) (lf 1204357) (lf 1204357)) (node (lf 61026049810471) (lf 13825064988) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405532684431) (lf 1044951123167608870) (lf 131405532684431) (lf 131405532684431)) (node (lf 70926084202577) (lf 8560226076996030562318) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 2885804043) (lf 13086457872) (lf 2885804043) (lf 2885804043)) (node (lf 93694038668630720082395158) (lf 1135020364117164078) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777753) (lf 1153051261945249900) (lf 1777753) (lf 1777753)) (node (lf 8523817079) (lf 1098968476816998436) (lf 8523817079) (lf 8523817079))) (node (node (lf 99516071190675) (lf 138546786828304) (lf 99516071190675) (lf 99516071190675)) (node (lf 35738356146207) (lf 109964048269376) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990891) (lf 8560226073697495678984) (lf 1990891) (lf 1990891)) (node (lf 1153060609204256988) (lf 1071950177185005610) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 2080579601) (lf 9150395792063801491480) (lf 2080579601) (lf 2080579601)) (node (lf 44535120437257) (lf 936823494854443016) (lf 44535120437257) (lf 44535120437257)) (node (lf 9150666052579048063176) (lf 1098955282677432332) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3244301) (lf 1153055653616320568) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 92484965266054652776169490) (lf 1134993975837835294) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 62127843385361) (lf 1044951123436044330) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194321) (lf 7674647256766074994708) (lf 16175194321) (lf 16175194321))) (node (node (lf 81000833945388945089052676) (lf 10939220014) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 66524279136281) (lf 105565196386356) (lf 66524279136281) (lf 66524279136281)) (node (lf 614427) (lf 8781280757807751200776) (lf 614427) (lf 614427)) (node (lf 70926621024313) (lf 8560054953404329705510) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 3691241495) (lf 12080021520) (lf 3691241495) (lf 3691241495)) (node (lf 140200686117047) (lf 112163608428616) (lf 140200686117047) (lf 140200686117047)) (node (lf 7852564517) (lf 8781289767206029213708) (lf 7852564517) (lf 7852564517)) (node (lf 9445881521099733975230) (lf 9003056036550084984874) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1351717) (lf 8855355973274968883224) (lf 1351717) (lf 1351717)) (node (lf 8560262138234951729288) (lf 122604942229516) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 68727060930637) (lf 7674728317161321299980) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178789) (lf 1071971067906097212) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221666949) (lf 3244399) (lf 13221666949) (lf 13221666949)) (node (lf 33538661834773) (lf 109961766567966) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135043605) (lf 127557509644344) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 9445795896623801139220) (lf 16846315699) (lf 16846315699))) (node (node (lf 86871016292486) (lf 12886237248) (lf 86871016292486) (lf 86871016292486)) (node (lf 94905178124558541550665754) (lf 105565330604086) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056347) (lf 6272640657369000624136) (lf 2056347) (lf 2056347)) (node (lf 8523849851) (lf 1153012772662378534) (lf 8523849851) (lf 8523849851))) (node (node (lf 84122707067016) (lf 927853678659469328) (lf 84122707067016) (lf 84122707067016)) (node (lf 17248559295) (lf 139651802185806) (lf 17248559295) (lf 17248559295)) (node (lf 16040927463) (lf 9445471633052583362572) (lf 16040927463) (lf 16040927463)) (node (lf 14167680481138641338432) (lf 1062947375842558002) (lf 14167680481138641338432) (lf 14167680481138641338432))) (node (node (lf 1368229) (lf 100059182383132) (lf 1368229) (lf 1368229)) (node (lf 130305886871749) (lf 122605076447246) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135037413930598604) (lf 6272631653468280750094) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3195187) (lf 9002947961154144174142) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9739988966106397196292) (lf 3187075) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 93091568025196665124454420) (lf 1144014369366392878) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038938879508502) (lf 1044951124778221630) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104933028069) (lf 8781451909986754379812) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1204243) (lf 83564762955792) (lf 1204243) (lf 1204243)) (node (lf 4362575901) (lf 927847081589604410) (lf 4362575901) (lf 4362575901)) (node (lf 1826975) (lf 74770817679368) (lf 1826975) (lf 1826975)) (node (lf 114852675792889672658288700) (lf 8707664936990316838954) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537050976269) (lf 810731499300290584) (lf 33537050976269) (lf 33537050976269)) (node (lf 8412670172896167502018) (lf 9372063014101892137072) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 136905372803303) (lf 7231889365801174908940) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162371) (lf 130849266171960) (lf 3162371) (lf 3162371))) (node (node (lf 128654337392778) (lf 1116992771199516700) (lf 128654337392778) (lf 128654337392778)) (node (lf 8707854109071898132620) (lf 950357388916310052) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192058063) (lf 7674647253467540111374) (lf 132507192058063) (lf 132507192058063)) (node (lf 3440955) (lf 9445831973799331790956) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 1204359) (lf 1204359)) (node (lf 34637770711055) (lf 16107044892) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125265038) (lf 1071979318001647654) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 70926084153425) (lf 6567779561946705330196) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 13624254603) (lf 1597456) (lf 13624254603) (lf 13624254603)) (node (lf 105015642841255) (lf 16643981358) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901705) (lf 5239505895649074839560) (lf 8120901705) (lf 8120901705)) (node (lf 17114800375) (lf 9002866882067200196644) (lf 17114800375) (lf 17114800375))) (node (node (lf 117108257235077) (lf 10603446288) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576148511) (lf 9371873836529263165504) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990819) (lf 9445669789237164769288) (lf 1990819) (lf 1990819)) (node (lf 115457138711704186634616894) (lf 7674701312056231444522) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 4362313753) (lf 100065759117336) (lf 4362313753) (lf 4362313753)) (node (lf 99135754527527676485877768) (lf 1044951121154342920) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040960235) (lf 936825693676208140) (lf 16040960235) (lf 16040960235)) (node (lf 3195157) (lf 1062953972912341052) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 4630618117) (lf 4630618117)) (node (lf 133602945179827) (lf 100066161770526) (lf 133602945179827) (lf 133602945179827)) (node (lf 132505178579145) (lf 1071972721200316458) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175177937) (lf 936830091722686484) (lf 16175177937) (lf 16175177937))) (node (node (lf 13691363466) (lf 131952334995502) (lf 13691363466) (lf 13691363466)) (node (lf 66524816023577) (lf 9150485879449511854132) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810643) (lf 639585917903945736) (lf 1810643) (lf 1810643)) (node (lf 141303956300021) (lf 9445498668943998795814) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 12282175639) (lf 475152) (lf 12282175639) (lf 12282175639)) (node (lf 139650863194294) (lf 131954818023496) (lf 139650863194294) (lf 139650863194294)) (node (lf 15638241477) (lf 8559955859918876213260) (lf 15638241477) (lf 15638241477)) (node (lf 2105473) (lf 9445795908718429044778) (lf 2105473) (lf 2105473))) (node (node (lf 15369281669) (lf 116558433779736) (lf 15369281669) (lf 15369281669)) (node (lf 13893214411) (lf 1044951121422778380) (lf 13893214411) (lf 13893214411)) (node (lf 110016824881924623630630988) (lf 9445615748240659480588) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3326245) (lf 1099005860212703292) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3457393) (lf 2617319431) (lf 2617319431)) (node (lf 64324987412501) (lf 116558836432926) (lf 64324987412501) (lf 64324987412501)) (node (lf 119311307415701) (lf 122608297689148) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727597867093) (lf 6567806592340562624548) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 113260302033030) (lf 13826023502) (lf 113260302033030) (lf 113260302033030)) (node (lf 4362575931) (lf 109963377180726) (lf 4362575931) (lf 4362575931)) (node (lf 6241820701) (lf 6567806576947399835656) (lf 6241820701) (lf 6241820701)) (node (lf 16980599027) (lf 9002893904764476096550) (lf 16980599027) (lf 16980599027))) (node (node (lf 118757524684936) (lf 1144026463994478608) (lf 118757524684936) (lf 118757524684936)) (node (lf 1630403) (lf 136353669906516) (lf 1630403) (lf 1630403)) (node (lf 16040911047) (lf 7010510422517748121612) (lf 16040911047) (lf 16040911047)) (node (lf 141304358969585) (lf 8707718984583891894322) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 15637733513) (lf 113254932529180) (lf 15637733513) (lf 15637733513)) (node (lf 130306155323589) (lf 1062965520066510862) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856929839) (lf 6272640660667535507470) (lf 62129856929839) (lf 62129856929839)) (node (lf 3522869) (lf 9003083069142965534782) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9740205143287027277828) (lf 3416479) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 134702322458773) (lf 475182) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023641) (lf 1153037516237963332) (lf 2023641) (lf 2023641)) (node (lf 136905641205941) (lf 855774093315080228) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12013756563) (lf 927825091356721168) (lf 12013756563) (lf 12013756563)) (node (lf 8389107765) (lf 1135012667535654970) (lf 8389107765) (lf 8389107765)) (node (lf 942187) (lf 855758700152324104) (lf 942187) (lf 942187)) (node (lf 141304224768245) (lf 882798990016839722) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 86441664369572064459407374) (lf 918817891967795224) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412670172895966150788) (lf 950350789967396872) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712016103) (lf 8781415867995595816972) (lf 16712016103) (lf 16712016103)) (node (lf 3252619) (lf 1044939574134423608) (lf 3252619) (lf 3252619))) (node (node (lf 7315218469) (lf 475164) (lf 7315218469) (lf 7315218469)) (node (lf 61028331806735) (lf 950373881590972452) (lf 61028331806735) (lf 61028331806735)) (node (lf 9372026984762366017742) (lf 1062927584633225230) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3195197)))) (node (node (node (node (lf 1335435) (lf 3457359) (lf 1335435) (lf 1335435)) (node (lf 11142328850567594852366) (lf 1144046255204073500) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 62127843434573) (lf 122606955462698) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577380161132323209296) (lf 9002749779680795328532) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11476885643) (lf 13087473688) (lf 11476885643) (lf 11476885643)) (node (lf 1107986125593821334) (lf 1144046255204073518) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564368537) (lf 6272523563778688778248) (lf 14564368537) (lf 14564368537)) (node (lf 16577880247) (lf 8781713118765142343716) (lf 16577880247) (lf 16577880247))) (node (node (lf 954846693886673028) (lf 105557411610640) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823216705567) (lf 131954281152576) (lf 69823216705567) (lf 69823216705567)) (node (lf 7315726437) (lf 9445795890026731372552) (lf 7315726437) (lf 7315726437)) (node (lf 141304358985975) (lf 9002866885365735079978) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 303139) (lf 1116976278525132824) (lf 303139) (lf 303139)) (node (lf 128107132035269) (lf 950349690724188172) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846282987) (lf 1098955282677465100) (lf 16846282987) (lf 16846282987)) (node (lf 3440925) (lf 936856480001851452) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3211625) (lf 9463472261) (lf 9463472261)) (node (lf 1089970077883973778) (lf 954849988058759198) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 131955422773448) (lf 1153044111562899498) (lf 131955422773448) (lf 131955422773448)) (node (lf 17248952529) (lf 855765297222090772) (lf 17248952529) (lf 17248952529))) (node (node (lf 25840603766799) (lf 100066497347638) (lf 25840603766799) (lf 25840603766799)) (node (lf 11511308769138242404376) (lf 136351522422836) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 1827019) (lf 666607515668217864) (lf 1827019) (lf 1827019)) (node (lf 141303956185305) (lf 1062940778772758566) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 12282224791) (lf 12885426192) (lf 12282224791) (lf 12282224791)) (node (lf 1581121) (lf 113263388508236) (lf 1581121) (lf 1581121)) (node (lf 15906676901) (lf 6272631652368769122316) (lf 15906676901) (lf 15906676901)) (node (lf 70927023808625) (lf 855781789896474674) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 10847144912193109418018) (lf 139648178307096) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13893197963) (lf 1153037512479866892) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091621) (lf 9445669791436188024844) (lf 139104396091621) (lf 139104396091621)) (node (lf 3260711) (lf 1153051255569743932) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134610055) (lf 3195253) (lf 10134610055) (lf 10134610055)) (node (lf 31339638464533) (lf 136350046027806) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406036) (lf 127557509644348) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 112434676557187077582389300) (lf 7674611236765148987428) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 44531361898509) (lf 16107724912) (lf 44531361898509) (lf 44531361898509)) (node (lf 33539064504349) (lf 113261912113206) (lf 33539064504349) (lf 33539064504349)) (node (lf 14832804045) (lf 7231889363602151653384) (lf 14832804045) (lf 14832804045)) (node (lf 1144052860663513322) (lf 8707908129171172032550) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 3959660571) (lf 14227767312) (lf 3959660571) (lf 3959660571)) (node (lf 97926681079912863791333380) (lf 9298239993616737894484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266164902) (lf 8707610877302113878028) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304224751809) (lf 9003074055346641010738) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1908873) (lf 98959939239964) (lf 1908873) (lf 1908873)) (node (lf 130306155323533) (lf 950352989795991572) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438094895) (lf 8781397854696597929998) (lf 69826438094895) (lf 69826438094895)) (node (lf 3522871) (lf 9445795923012080205892) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10268778629) (lf 3359103) (lf 10268778629) (lf 10268778629)) (node (lf 134152566636692) (lf 12885426222) (lf 134152566636692) (lf 134152566636692)) (node (lf 1728663) (lf 1062977069569114216) (lf 1728663) (lf 1728663)) (node (lf 139104664330421) (lf 1098968476816965668) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 29139004497941) (lf 3087237136) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564735) (lf 13690830906) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 1062924286098374664) (lf 1925349) (lf 1925349)) (node (lf 141304224719069) (lf 1071950177184972842) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 999886538786652302) (lf 7379409281792660979736) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15503794375) (lf 116007603994632) (lf 15503794375) (lf 15503794375)) (node (lf 16175145189) (lf 9445534683447366664204) (lf 16175145189) (lf 16175145189)) (node (lf 3449251) (lf 936856480001851448) (lf 3449251) (lf 3449251))) (node (node (lf 4093943821) (lf 927847081589604380) (lf 4093943821) (lf 4093943821)) (node (lf 100949364644900102929432590) (lf 1153037514090479652) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1144046262788341966) (lf 936826793187835918) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 3408193))))))
set_option maxRecDepth 524288 in
private def p29784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8bc3e787750f7606fc10c81ed0b46344a1c5ccf10516341c6698287021634542a181a10a4e33040d3820b058a07e465480490372076c1398d0f19da152c07881bf057b14e4117428b8516344467d82bd03f6338215ec10b1a2a0a2c67d854319a606842938cc119e2069c15e81b903b609cc6878ced01e20a140f480890136025465c8ca900b200cc1d987bb0eea1dcc3e7800909f208ca15ecd1100920814654428b99f6069c15e810d19c20a2c19f8224851733c40ed8d0f05161abc68b834f04490af66698527198233c40d386330c6a18a46878d171682344c357828b19c216740f6809b012a32e4654822302de086c4e9428b821634542a18cd30342149c6608cf1034e07e46548049037209cc67680f1050a0b1c117828985761f3443787e0821b16740f5410b99a6042c08681db1a1d043667882871a0e33ec08686e90dca344468b834f0c6a0892086ccf10a961ab4290852719820af42b4838909ee198442e87710f7233c435685210a4e33042a582bd0ad20e2427b866110c61dec3cd88610ef220242b2828b05120a1c329810d07220e2c685439186aa01442a283728717149c660838909ee14845c98b8f06a60d6c01d839107160d8c237882d0efe207444283fb0b6634421fdc84d106e180c2a5852103422e4c29f85cb0b22165c2ce84fb1a26338466f86450c16035c38b85e7076a0fea086c52719820f040868d0b06a600ec1b1410d99f633c41438d070a4e33045c8835500a215141ba84df08be127432f8d1107ca32a4019816f1fee043232fc6030c22181468b8d13069e1c943b544f7889a113c685834186aa01442a28374857b33c43568521166633b42938cc1034e20fc3ba884910be198432f844d089e13dc3218d0b06aa01442a28377078233ec15e8d110b6e08140fd86051952338468980950bfd0af667d828107ca32a40fc824119c200740f8410b99a6149c6608cf103b6343c29086ad0a96042c226844f1a160d54028854506ea0e242b488430ef21f9415e410b99a6076c687854b19e21ab42908b3319da194c0d085271982069c5c8901f1a160d540288545037233ec08585650ad20e241ba837309be117c23a8477093a0d0415d87e10fc61dc43ba87b90f2e0ecc000800720390d063018cfb06aa334c687854b19e21ab4290865303422e5419f8b4106821db43b58d070dc21c8c39286610e1a344c2af885d079e40043b88411046e1ee457085dd037d042e3568521034220f441f88430ee21dd43bc87b90f2e217c3f283b30cc20aec000800705e6042a80fc1db1a1e152c67886ad0a4206842938cc10076407c3018565107a20fc42187710eea1de43dc879710be1f941d986610576001c08582f319f5407e2938cc100760d6c1a981db1a1e152c67886ad0a42068480f87710f7206fc15e87e30fca1dd43bc880510be210c1b086612042159215ec2bd19e1408637090210b623442810c53f0b92165c2ce8cdea03f0d4c2908803107a21741b185650cc20f042d786e10b9a344280ecff702111f1643787c49fe716742e54ff1840a3442599ccf1050a06843238527198203c411987cd0ee21f840ed8d0f0d5a0af67fb82bc8a4f33c40d3804d0a4e344429f81b9039e076c121827104ee334c6878cfb19da34540d0854b050a14843238b330dc21b9468b86350b92165c2ce8d1319c2083c16381bf046214e63dd88710f9d149e29c824304e209dc67d8ced1a2a1ba42938b338c8e06945998cf08a734074654804d19e2069c0dc85010a3a14e42a181cf1a1e34546698ff319c2407c1258ced01ea3fc4092811d026e127c0ab501f9a2a1ab4058854b003a024465c80d70f721dc441e885d0aca04942d8844d0cc13fce0d38ff3203a32a404a81eca03b081467d4b33839e076c6698d0f050a1ab432f885d0ee21ee43e683b3000e08ca403c01503d90fce23c82a087db0fcc25c83ec8b4f1e3c432880683df012405840a18b4e02840f74b318c9608fa596c24904c633b468a89538a86253e325823f001e06e22e8c2390476003c28081b88b9b173427f85d081af068c02c820d0381035606a801501ad251e4a38953129e10a420e895a928f2cb44a7894b083e251a596cb2d166210845994b2d885a109c5964b4199f6345c1a48cf092a710bc21584251681253e4a7895308462512686c6a91a19406e02b854b0381343630886e316d926162398471013202742684983813607c62ce81f092ff25fc4c185631309337e66f820f1a260e346864cdf99c20e3466f501189d64042728c1a1033e068c72843a3812a02c21cec3a3073a123280cc5a503d9405e0b280268767152c0e143ad876611d41d645a18b42167c2684821894605522b6c4a302ad15ae43b882489e315b4278856a8147059405147818f02208280ac11902a9404e275837d076e10c4209501186fa105a807c3b707d14036327823e8bff168c0f845fd8bfe141c2fe500b894a055a0acc15f05be0b3a0a7c15908f2053a804c5490b2a1792803c13902c6061a802c5f301a5400e29a858ea00316f42e2851a9fff0bbc16b89f69ffb0a941808ffb84520a4a7fcc22905aa09b2568c499055e1aca553c60d0c123eca4c7c98f154e2b441538ab0931f269c4cc82a5131d2a9e15882ab154d3fde660814919e13fd6049809709a13fce28984ff009a06e27f8c0f50479) (ReplayFast.packedGroup 6 0x1cb6276872c8e6313b43984ccb8216332a11ec1ad047908e60d68238847706b411d50e1826e402a0c2c4ef030905fe277817e830313bc0c0472f89da1cba399c4ed0e65428636a90a0a0e30cbc83847c783561f1a050c1ab0141401e2779006a0c71b1436190a30d2a418a86fc6dd0db617b468b90430d85061e2778186a1bb005c09150db8b0e1b020c1c4ef030541de83b86b29fe31a847f850d98cf619a481d50d78b7241d286ac48b02a5434e275837d0919434639b87110d9e1da437785870ca61b1a867c26304d639d2812c65d20494336099856c903321ec41a8818a04b110c26e82f92049432e414887aa04b1bbc08290248ccf1a5c36286c90cce345a864c09902cd431e24483b090ff1a3c39c86cf09ba0be432c88750ddd186e2b085ab0c351ff63fe834c90cf1b6436b851a902321b440847a590021e9235ac6b510ce2204273887f0e2d43162e1865ea1871a6c860c6730d89407636984e706321a4c38b47eda03a1fb285fc69b0d9142f6369831920d942ee33986c2a173058c80b445f893e117a5cac4ef06662e52229c44308a50e5e1bd8396a16f1b242a9848ca16b1d44859c6970d89117e33f845ea16312240a84829906a20a240dc881103542be3398708a15b00fc05850ab89ce1a3c85541f1835607c2855c5db0c3e1c6c854d02d10a9414e36090531a2d429e2218493020a196c26b845486cb11141b24cdf888a337a42bc85910ad429623c848b0d89428e34c856f0d81428627687510d2e1cba22fc44509c2117a84fc4e30e15427644387cb90b21f2a84dc5c309c61c3284cc44508bd21d6359829b853621d23ffd0270ffd425e84286b28227046c0898026a12b13843864869876e1342412c4d510490a6e43b886885330a64245829aa1271e8c41a887a904b1b3c34784430926195c41250918da21964847c2e10ddd419e83386b0a0e31a8c838508d826e422e24f8152a0e313b43aa9070a113110c32b8454a10f102406a5033897a12d4819482588aa20944148877106a21a4441887b0d621c5430286eaa10b15ac4344fd38ac63f4a841c15702a601048305081852641fe167907d8fb641ee43b87eca0f31b3c81447d991021f6283bd02d10cd41d634e86a10a3541ce443881f90b2207a838c6d50e5d41be33f84e10e113fee34882a91ff541b6114815888bf046422f506b9fea009a834c6d70e11419e2358396a0cb1a6c36250638af6146c2dc86d90e094186277832d20be016c0c2505f89de0cb481a8ce102c6009a82ec4cf0e11416e1338e728fbb21b43ee50598d321a5428d47fd8ffa21fa82bc4ed06621cbc2678180a0ab1b7436d851aa0a7112436d8650a0a3111426f845e88b7111422f436586ca116a827c5330b914136222845aa097165c3118b8ea09303d411c5047827a41161c0848c9a2f15ec68b50438cce19dc28d50418a6a1a2a81fc6d105b61bba81ec2291e9540ee2f485ed0a3540e62528152a06f0a9c149503589de0cb4819c13f030140c62528d148fbf20043ef502f8942161c364502d910221fa815c4e30b861c2a685c2f31a1540a62738693064a1c5a813c87710e9409643c902308a9209e41386ef10da21e2407c22904d90e661cc882510ee203a7fbc4a51fed408e4368826a043139c367873d1a161c5c80fc875203b21dc4414ff78266054a7f8c54f0e59345e34b84ed0ade146c36e85e90e59345609b81529a27198c337851a8f5720d43d5479d90ee1e723fec8810ff9343e09b86a30539342e39e8d078d9e1bba676c49d0d8933860b2818099bf137c1b2845c8f7301c43dc886f0f05334e2ae855b091933062d185f8972b1a8c397423f8a1e144c07b823e9727011c5c8cff501612e3e29985ca9683037405747cd835a1f32599c6af0c161592596c5590bf12b8604f84d092a70d2c16040bb8a761c2205bc0b7001a02ea0aac4a502a9201e2ac85a3100e07323e6ccfb02161f34665494f8d2e1b1a13ac1ad04e921962a08684848306b412048638c961ef2430c0cf00be123242fc54f0bf109d607a827516612176250858d0d8d212604d81ec901720cc40548418a4e1eba41dc0b9105b0f4c1f384d0903b0dfc1d847cf808e04723e6c1ff03e608046548ce11a221f1e04a81f08f7b03d43d6c1ad047d1e6e24d848c8d97013c22c81248d871b0c23b86ca8f1b2194420477f8b2e17223bec8710f191dee27187088edf143c2fc40098ede0022118c1a1050a08c23b9c77300111de629f85c88eef05f406747758b4a13421bbc35507ca0dda3b8c3530a5a113c1b1470f87c20f3c268470790de1f32330c4cb07dd197e38384bb0e1d19161aa83768bcf019c24645d1834e254a29cc1a70ba1149e43787b889f31ddc3de44f789f61df441d446f90a21eb21fdc5990b3613421c5c5970bf1072e28d80270396146c01386a5057b0504150428b834e150c32581b9001e08f2085c1a719e2149c660810b04862cb2117c8710f8d042e0e78cfb0516341c0858d150a86069c11782c319da09cc4a7422f871633841178ca9057a0fea1d9c6350b910af66698cf10516341c143810b1a2a150c0d085271982069c006809b037232e40ed827300b2343c67683b301e20af21fdc1a703da16747f8422f99a633c41458d07050e042c68a85430342149c66081a7009202540dc81db04e6343c676854b01e2)) (q (ReplayFast.packedGroup 6 0x47060ca8934a37f258439f8966a37b06544af50ef827a43ba83fc229062e41fc8d950778d2241da8ddc3310e5d46e636885af0de146ce09791b2a36f143c2e551b584520c5c1708f4aa22b44540bb51b3862e3fea790c31503ca3c823eac45504db1f5413651b18b6a1bc243ac65910e946be2848688a1bb002c86e51ad809a46ae2a181b8a353469c8d48327063a28d28d4ca23063e29a28d3d1a506320c94512486b8ac621aa8d2c321062a0c8c52351a3937e298c0c78966a0ef1cfc83b51a18e7e2c128cfc5530aa212321ccc429073126ae24a8491135546768cc870b0cbe1b5c2a18688a0b708a449a4ea588620faa444c8891d4a416c7aa4ea584a2095474848899d4a22247e2519b8b8602d28ccc53f0371465e4cb8a37031e24d28caca41133a063c49b5193957a1cfc5615191925e28cc0c7898ca31f13bc276833ca317462c4b14c95991e1ba464a518da196341a705c0bf1c15462e4dd818f14bd22261268f628fbf1f7c44447d590521f52407c2e1101d462623c818090eb21d4848507d84520c6434990bd20fa0a4a83bd0772039461e1be84350761461604281370ad9460e2e1900ea303407c27441278f461fca090c127001e0482359c6570d65437e34b872f21be1cca8bfc5db0c3d45f604d80268c431584310517b881210fa8bcc6cf2049445688a83fea2ef1b4c18e84e8a2e345c432f5175812a07b28b9c433082945c631986c2a2df0d64268516d8ec640ba8b5c5f10821423e32e908e8cef1a6c3ac9165065e1b2439787330cee153c82a510f863a443a8b4d0550e59161602481b88af315e42c2851aa2cf165c28d51658eb242ca847c6d1211d458e2c686c8a2c320343db45f38bea17cc28d515f8a7a0dca8aec165019605fa1c3c3870919421684286b0a2b7142434251598a820dba8abc2cf0feb1fd443e514389c219c48a15155812202c28a9c4870761400e2a99002a2a30df4208514f826e055a382d00110ce1c128a6c4ad0791452e042814ea1af16fc86b437180960dc28a4c4a521aa45028a3c4cd07dd4516025854106e9450e2529062a283129489fc5890d9144f62c486c2a2770dd429e83eea0c71d74831513980c20732807c433201d1e5e08387970fc544de3ab86970d9144d63a886d522671a5c396513180d6053a858c4752161419e34990ec8b07160c28d48119022211c833512f876e1062896c5450c8944ae2458156a25304cc0ab512786fa10f2892c5970b95448e199818087330d74269839908a5425e84b8454a243012c1b9511fa1961baa88ec0910169446e26583f0a2331a8c1998734a22f016c0435115903e1ea2822c05f2089444e43384d0a2230f7c05a510f8bb61c62886c46d0d65442e1d79109890e1b22883c0470161441634f82370ca1440e2568714a2033fd405a50ff8a3643f61de85eb082121fe24c82b510fd43ee367868f0e2943e60208086a1ef007408e50f5802a021a851d0a310ce1c22833c6570ac6419a437c53b0b9105060a0886ea1e7051c67950f18fb23fea42dc3ff20e61c623c0c78110b543be09c8026a1db1b3c27450eb8a820dca346c3b708211a1e34685010d0d03e609c80f8a1b315640e647318daa1cc2868c6d309d11f363e6810b04f5433e351872ea15714dc1b942bd89ba1b4417386ee838f071c15e506180a215140dc505f8daa1cb2823d0d90e5940561da83f89ff3176c191871a9a2f0f2c2684d0b8b1a0eb2446c69b0d8d22061be83a890ef0104022845c90e3050402ec05d09190dae1b5904c90df04ec013486d8dc24342333c4a50ccd21ae39f90aa90b304fc82f4853827e4182412c73f104921463ab8d16909b0a947fc483584d2433a403c4dd1a1520062779046821b06a4086471783560432119c1ab100d07ae0d481ea83cf127c80a41bd834206f20d2c1a5046507060d081c0838b06840e241bf834206fa0d1c1a303cd0d7e1a9835e86c30d4c1b0436386a60d8a22ac44308a91146221845089d3139c38b417789d205da38cc4e70e311c5627387148e3b139c38e440189ca10021ffc4e507fd0fe627283f887fb13941fe41b1833e06c23fac8010fe91f5e40087d68f4720d43d14813906a204a417c871105d1dce4388772900b21c440247f790e21fda3cbc8710f2d1ec643887b0902f216440b47c990b21f22423c86d10d51f4e43687d2906321dc418481590ee2052259c88109651fae44087ea8ff71fec42948338ff6211a406c7fb10191e4e41987928f1320cc3c4483990a222323fcc8510ff11f9642887e48f3321443cc44fb90de13ea004c86f001120de437884c8f2321bc3c844fb906e13ea417c83909f512ce41784b2906320c425950e98a96070e0d081c2a1cf438c28781e9003a1eb21b2c49b09be0d92872c13303011c6e273871a95a31a445684ff189da3fc285fc4a5217d33862778ce0a09306b4824477180761dc2424c1ab1091260e0d58982966306b459845d184e61742145c273051540660d59018a01b06b480645ff835617fa0dcc1a703710dbe1aa836e86eb0d541ba46518892194207cc44b01f107360d481cc83d306ac0f44463888a118a22ec44508b91186222846086e30d541b8437386aa0dca209c4eb08250e1e1ab8386a1c706ac0f541ed835607b220ac4eb082910462758410882f13ac20b441989d6106239ac4ed0e69) (ReplayFast.packedGroup 6 0x2ebe5d88baf18ad28e627684ef14de46948d48a3897770cec52381cf1499169e92c8bb50982120c27684b508e6088c52681db04ee1b1c2d34bb5a4b20cec18990e31762315c2ce8baf840a31c25d5c09b03d12e8627584ef14ab02fc0618a54949b494c5d78ba104022eea25fc4ed09de0d3c19c433ba31e0cec526847309060d3c24281d902ae073c26084b5053e1c5c139870b18d10cee27684ef189a0cec92c8c4d09d613b411185fd09de035425a834f0982121423987170e1612fc0ef81571756494c5d78bbb0dce49125d5cbc118da2f746488c1902da086c4ec44bf9756120c23981e10d9231e425f8bb524a62f025dacbc5176912fe27584bf096a0e841f8843c978b31f45e24bab9756311a5e2c4eb09da17f4641860f178931f630b86af16c131e627584bf096a10fc1f78947176b494c5da4c4d83a6075491a8223069e49646268297231d3136242847302ae130413c827b189a14ec2ce81ed0b92003400e906f023d313625a847309061b24242815709821c2c626804f0a82116408f8683003a143c0f64c4d88e6120c364848502ae13ac25f848109de12d41f883af087a251c63e8c79189a4976357918aa46b121423981d302ae0d0c91a4c63a4ba308c0fb8c62a4bb07cc1008c34a4b70634456501b8342406a634cc6924892e361ca838d1719323e0d581ed0a22009a1a1c4ef09da0cfc19c8342989731b461f81fb191d0d0e19f83430626315a1a1c343068e312a92cc09503d12fc60cb898097572eac0ff8bf0949b13b427781cf0677293419d5253a4a6080c0ff8c62a4af1ed43c4806ea4ab141c2e5525397ea08145fd52518c6a1da2924c3f712b5491650d84ef14c206244de5235a492280c602c189134529362418485246a0a8251dc5d9151d0c4e27684ef062628ec5269244978b13b45b28bc50bbe2a525e2c4eb16912a7e54f821b041e2f2254fcbc5042a3012523c483090a0a8251dca3b0627291c1894a3b89da13bc9228a3b064e2be253dca7b153d28c6518924f8bb228a2919c5d915152a3627584ef124e28b40608a8c94f71cec54a431389da13bc9198a7b06262892919c4ed09de0c141838a3094df13b427791a9146248cc5374c9587ee4022645c73d153531a66458c6918da1b8c6314c8b992a1b9c3728c8aa49b036c02a806ea497492c5e4821d1871492e109821117b521064209236a49313bc52552478332245a0c9c193031a2422922c4ed09de29c4513831f1505490e02b8a90949b0c6c18e8a4ca48313ac27780d4a47f1d0c3a48b6a948f13b42778311061e0c0c523523d80ae070a91dc74716d548e62a48566a46f016410d8a90a46b13b42778338a4670c5c53d523189d613b431485fca45f153c27584ed0b2e188c2fb4a918a9a0702496c4eb09da13bc5188a91018224b2916c1d3054146a627684ef235129d627584ef144a29d4060891c8bff026c2ff522b8ace487e41987c28b4f1c343b2446d894a1b22148c25b04be3a3a147c29108da0a3a01bc03706be169c057406780ce018420950c18a7e487c3b085ce8c4f165c2ac8627081217ea7a0c80d0f1539e673c8e2b04ca39a273cc24f049a3862736c75f218138de2ef87189c5f192c11e4e1d9c3a38dc73c82531e81387670e8e2f04be39b270ec24704923872914c5970b8d489e24e84e10ce241322f7c5ef07061042051c0cb0145444e2719112874b0e9429b804506e948960798099004d443e369910ea44704fc19681848463191c1185221808a14dc1d28372a43f167429f85ca8173012405c521d89c2138c3224e578a7a150432f45a38b4645d26b3c4e30b8a1c2a6a0cd411cae3bac0ff8d669caf07cc0fa8d7a9a83395c73581f91a81486e90d8e8703ea365a90dc1f903e6351a90ccf091ae207fc72f520584fe398e07a82409aeb35d47318d6b03ee3512731c1fd240935d66cd8e8b03ea3c326a5cd4b03f207fc7314d4b9aea07cc6a5521783fa3eb290ac00b002e047a909d213242a3c6c0fc8da8a42b07ec1028d6ca4273e5c78281fd1b254846471856311a5483e46f88d30846235a906cd810d5e36828fed1fd13c5482e6d0920983ea3c4a903c75506a124ce05680a7126548161018e5aa4070044058520184520a9c4cf4e539ca63afc8ec8d52a3ff2b240f28a6c9ebb3d7453351fd831628ca8fdd1d119c2055c8fcc07f23ef01e401351f583a6055a8f9cabf160e08a457351b38b46438a3edc16123660c5c3ed51f1803a04927b1cff523ba02c27aec1e515553d6e58381e5152d3d0e7a18f491ec61ab47ae4f43a3e23d6c3558f42a3e31abc3548f46a3df011c09247db8fb641ec16551ed89b602b40b851398ab244e28c3c58b230d434634790d0a3d703340658026a3d3012c88e5047809a014422e44ad8e16411c38443f9895a0fe28f3c53b0d094796826845b009e0472059c00b0165478e66981cc827b122409e841323c30efc0134cdf8936337a8efc49b07614776023804b08b9411e36a90d7208d405e8e88185030604f480b51dba0ea1cca8ecc0492331475e36886eea3ab024406951d388f212241d7519d809246728e8c16302720602149c251052545868b0835e81f3058c07c51cf82c20b84368907ea39b06544b1426da14e041416f822904d9472e2b3807123931e2442251c7a17a1fb480e51c5881210f28e1c3b507f9))) (q (q (ReplayFast.packedGroup 6 0x38d293bc5030a2a1a125afcabb0cb62d7a93ac1cd0706156420c52738a06142c2c7519fa33e163a5fdc50b06ae14441ac8bfaa12f124c84b5271812249aa937caeb06422a6a936d1cf15c549ae02d80cea4d30a8414c869f0f5944b6028912ca4cf395c1b746b58d1e1b4c18f86b4a4cb01348cc5205a40a09ea931c091019d498628285130b951e6e1c0879aa36f14048db4e399c720c7c18b8aea9c732c2c1928ac89987330c71c525f8eaa470a855c39f215542262499088a4b7149c0de525388061342927c5990e69492e23b84790539491632486dea48313fc2878684a19f0cbc867523589fe143c3414cc382920534661413b85320a8409d87aca4631a8c399447388e61342879c64b235138e68798e38a4370e041d852198936461a908c095016948060c78924a3c3478418f832714ed4786585831b1535474e0628958a3871b5438551b989d60df43cd43f388ee0fca868c31f21a146b67d88f2b03f63f92893c3af224e0eb28d4c5430d09469e20a841906fa110255dc6570cb22aea8d2c1a704f1468e16e916b83ca0b428b2c1b504fd453617686590ddd448e005800d019d447e37884a98952453286ac5730afe4152556d0d50cb2195c55650d59566196c58e4de79c06374c0f98de69ddf3bbc78d8f57058e3e5a777d0d51e1a0b0c77750d585920b147a750c186ae111c24650a989da111427086d51fe941fe0c989cc82a311c423f81509ff311dc86a4f45835a06a414f4c3588fa11243d6829e89a704dc61a8156888710b420f895880ef220c83d82ce80eb110c2698830800301d400080769d431c6c83991c2982b124c60a4e7d84fe09e432582409cdf42a430e4c9183362422647c2a924011f6e11487da990713648dc4c7d82c241fa1ccc4910731199e3ab8666980b06346024231849608c263cc6931ff131ce2ce90c098e304e40bf429184c60a42626c711234d0efe3a08c4c859b150416640a3877e028a05cc095017131a609f912298cb193428785090bf6193c39a482589ce209262bc27723593136369830709d10fe62ec83f90e3113a634784e89897105c20a838523c11e6e222879a988f09fc13c864b0d0530fe3af8c398ce6197a613cc27187209741338e7a98733db47de82611d1530d623b829e984f3e2c75082591f79209e32e882708a9308e44190271a0d306634b875908d9305e1aa85150a06127c22e904d02321a1260ac6570de92ff6252916497f717e420c4bed899e1c2a45cc5dd0bb222e25eed21111bd2f6e1aa835709460eba5ecd1d30ad92f5690d921897a3229c0c58896979f004c01080b0979707cc64f489f913e06544534bc9835e35d41008d4a978b13b4223835716eb1a8c5ba4bc386aa0d6427185c307e12eee1ac835722d52ed624e845c975f129422383570d362dd609b848c959704fc1504a478942458a496c51b0f52238c49688d10e8623ac34b84ed11a2111c1ab8acb094a12340998a469597227c0cb88a694df19cc25290b4948f496c453492d8a36291c45e8a6f0f52238c39b802506a22a7c475873b125a239a54fc32f048124b61a8802504820cb486184a5125a227a537c51b148e22f428d88c90f52238c39b8021116a07b40f28a6f0ce609ec53ac1db0d8529be30188e70b920b942d88f0c948f146c12180250f5a004c0dc86031472291c462832f116a17e447585db136726cc5378e7d049a3dba537c247048a3a32523c8c900260094010801b0452323c16e8eeb03ca22d251cc73706a126ce7378f4504b23d423d4c35906ae008400d874b0e7e1d1447588d111ce481c19888ad116a28e44d987a90bba235c067841894731cfc475874b11a21d144739207116a0cc445685d30f5202fc44b47a98e96234439f88eb0e8a239c90388c9066222b40b09071118a04bc45a82ff02ee1ea43e581e5043d26ce1ac8357017a031420c88d6925b22b40c7889691031d5c89946f589aa447c22a4459886a2202166c45906e90b2e16684b10595160e2bb85828b3f153c2cf851a8ddb1bb425486f48b4f005405844bf8016005405a4377809614f41bb44b5927e2c4c2158b0e868730fc0f98c6c86771cfc52e431389d613b419d834305fe0c4c25a8a472482088c0e785fd249612fc2d38bcf03e62f0a2d3c4eb09da17f42778a8d14ea24b4162831f249e319225fc4eb09da17f492584ef179230e45468a75125a176418f8a28896b13b427791a914de28e48d2831b15950d0e19d8343096a49045e444b5868612d425f92410b4e26cc9188bdb03be2f745e584eb090613b42398bd50d921abc54b8b690bbe2d2a4d9cbcf03f62f622d3d24117962f3c242847316ea055c0a684eb09da13bc8d1898b136607ec2ef8bd924622f6a25ad24117a10d0e05e833b090611cc5d785a7096a2ed410a8a9f183e30fc0e78bed0686075436443438686090c27781d51862152430586af0a4a159442187e517430b040a2918a896b2ebc2d3833b098212d49188c630e16312c5dd8c23186a1b9c5d08964977708345dd81fb181a073c5fa4bbba46230540e78bfa976b30e4632820d03e6305c0e78bfc8b4f0cec25f8c270b4e13ac276862d0bf92ec654d8a970e7e2a525d7c4eb09de28ac4928a8b81822a2a2d3c21518e50cee38b85a7176a0cec1a845a7a4b211cc24285a702a62eec19d8baf09de4654537831b1471) (ReplayFast.packedGroup 6 0x12845438e1901ea048c020892500da33d4663826719dd1b9e32c8f710dce3e3a9a0c34f267e262c0a78ff903be11b299fc2a714da0cb4492933d831e28aa806c32f0d46343c806872e8bd717ac8a8533b88da14d45fe5339881e035299bc4a522c50d8601685210726113c1b092b50ad14cd634d829ca593137417d92c8a6671d7c85d501fa03e320a998c31d264e1fb48bb532fa0f64c9a984c331026643949848184a60f4c1c0c2532d8ec64cae34d914080ef08a403b901ca2d7057c171916aa653435c314905ea64f1b44172916aa64b1b44173815f059d4c8e5ca8469899e31a2200c831103e11a420042d182be0b428abc8510db62202377c6d122ae1bba2a8c7090d861b142a88866a48f3d5474882471ee501ee09a807b0ad93a3e7df8e719d2238c60fb8f128b83170428d4d758a661b0a6a5c6cf0e761c52399c6970e65271e58f8b250e762c8a1e1c3c3071e0d7a420ca99152e1d1c53f443b908206c2135c419087509a6058809302fd099612782538326280c0c5893e849f093c9238a4a849f41fc4e3424d849e094c1328267049a38c2127c26b049e3a3c12b8e6a849f093c1348e7084d7385c70d82511c3d09961298e2d04aa3922129c26b04ca094c7a94d3f9aea352c10281fb1a7d39069918039007a3902991ce1b00763a12990c03f07454c7e29281b0834b0a140d252d18e7a4b4298ec331240d049e0938170a637016c8ea531991f206644d14f49925e06645574e3d9c7a097c1298f489c7b38f41238e32820f03c40835127a622449c220505b926e416c49753179a0a0e4c7d4531586fe0eba989c01f002202d2988c4a108814c3e00b801d01a5252e1ca894a8e0f03cc0b343fd8bb20ff227ac4db09ba2d1a0d2c5270e0e48f427a81a4a61b148c1c980011e820d7a985c7390e8a2d9282bc1330eb21a5c82b5309a0ae489623b9224a60f1294912c15702a6016c02092249ca73af475381fb03e607e4729530588964c0e2228124a603145400987ad024a3fe414e52ff8c9608ea97ec161025e0c5c0bb52fb80aa00ac06d8070a5f3147c2a583950c26159a97bc52320364bd61af90c5900a1eea84cc49f21313d1e33f90c49cff39fc7388f5304b23d1a73fce7f1d1e091c7b84e7f848a093473f52d9834e4b640dc43fd903640b41fe52f3865a0d422bec6990d2a146c689857ca5e3104420a8385019d4bbe25286c4a5db1a2c5da86848b4b169487152eb81e60472881c6a30e690ff61ff83fd08d6440a974c02b0a3e0f1c973c39306bd38ee587842f163d386671a8e3b04ce3862972c10505ea34d2971d0e125c3077c85f52df8d2e1d5c8a0502188ca4082040c1370ada020442948c19182160609b869b1e8915d62c0857520a93d8e00c801f019d0dae33a849d06d532460cb8c9098e3058c6384811888a3d8a09ec491102104e609c813ca1bf1d5c86f5291a5220faa2d4c3b90b51442633883648c7311d488443a5874a01141ba85410d8d18c636386390c620fb296ec2b1054e2b4a96dc2f725914b66009851aa5af01340dc52d58a761a2a969c6eb04ba1bc2968c6cf0de14b3e225844904790fe638d846b07f14b363678718a5970e0c20952c98b621bc2436d02f094221b2828c49d20a14b1e00d802106ae033c209457d8af61b0a2b8c57d0ae2146a33ed1050cd6146c33e9104a2df111c8b752c58be245ca30cc5630c314b0e2e1843707d11a262248688a34b06b48d252c1876e1052944c6d10b624a2295fc3b708660fba8b9c3b722e521a6275886888bb0db422e52bd9ee63e340fd8f0292bb03144ae52bb87be0f4c20852b9a026163a95bc56706be4ad6402883ea5670edc2189150a5631a8c1978732a55f0b8c57952a3a546220a842d08508a94ab641587a5255141ae23f813520d54aae1c1848ca5530bd48f652a78daa1d4c81552a58022008c08e52a3a0f60b42950c53d0c894a7e017852b03610c3e07a804d02490ade15682b7132d0b3602782cc86170c2c187529d86ba27aa895c47722554a6e3fd87c2a20b4414800870ca5331ec40d85297835a06a415150958cfe425294ac53d0a7641323c0c5dd0f014a4e023811ea22b108c1bd80c522294a4629e85c8a51f141c2e4528d910a211c358528b8a26172288ac31b0bba4452944c2e50de1209e26a88268cdb19b4882513b8c761db2359c4930d65447e01781b0a21b44ec1f54a8f80fe04540a7492b951e0304495503f8cae40fa187c30f14d121f62448156902f018406747a18f421e9440b887d223d422626a9088936b437487c49a9a39e27b247bc2eb13f51e0630f878107fd23ce4798427085e26a2479c8f3084623da4d6c9ad136a109447d434d869a4532432c45d10ca116a254c5b5015612a488651878c5a1db2563c467158d06460c889788fff02148c3435b86b61584893436f8a7a0dba1a6c7ff06994a1e0428820a21b136417891b0a13b19f4335851a843f427410f46b58d1e058418f86d30d6a13a4441888520f6211c358825d04960b3a5afc4f90f1d2b1e423910c95772d7c55d8ac6a50b14f429983a8a5071df43c248278206209a57cc6cf0da22be2940c5330b1d01d61da8074a4ff406c02b87b8988f09fc29d8c46a4fb195c377525ba4b61e0a259c3b5103612cc93dc4692029456e27e915aa4f33dc41328e7e9cf339e473a8f3d04a6)) (q (ReplayFast.packedGroup 6 0x15242b3883d0a4e083c80d521f8a96159c90f80d6a6ab127c82653538c7e1db29a8c03f22a948ae29388450f1648f42b482af00e506962a58393006214a497b901b0b6648aa078c0f103494d3e02b90e8a69b20343c58072a69701cc3c2878b100a20cc1af85b30acd2e3e276876a92ef18cc5c749458a96383a1e2c3c501d2251247ac977014e02b447a4a0b8a1e1a2a4aac569239201ca486c90d014e02ac505490d92aa02b44865349a56a13c24bbc8ef015625da885c4a12215458e250869b22c54d1e15081d50d854d160cb89e2a68706544c6534198d2133c88c533fa1de123299ec6a305410ffe1bd842507fd216e2ef885aa3631b4c38c50538d2e414a839c4dd05f646c280ad0732029206640c86f0a0a319e482852e78b1a43c2946c4cf02fd49e627084d0a127424c0b85253863a48d64419201a0f645aa8c0c12902a5455e25086c8a2970d3c78950f189420ec2868c4090bf9432e1389048a12f06b40d48298a113148c973507d9e163b1c1068e009c1f070490f8564997332e47074e0d8e821a3c38d4cb999720e4c70650779f863c4c1078ecea0d7196c84b4f43810a15b2731c131021e40e25bac229054e08ec79e46218ebe30fc36185ab0c412db622487ac958f04cc0bf478181861e02532c6d10cb20bb415982290d222994255914d10ea21cc23390f094cb1a441679081158e1fba52dc09d01a5296652d8a650cba296252dc6590cb6296a511c30b16da28d41818a2296db0c041848a2496bb13b45ba405d826a0172185c30506152c6e27e928e956348d44374aad955a2ca458d865d156114be297911e95772aec5b68ac50cba2d72726ca71144e0c5c5354a698592082c1468a689c3304dc099833499db04c48354a9f8c7e08923e6c17b24a51bb62d291b30e590e661cc8aa71f5618147d643999f5e3ed43098fba84af195c15e90cb2111048e53b8257152e0d3c0918a6d065a4b8c51592011315048e12b8a9702461bb454c867314ce08a41408663047619c4549839915361b4c17f892505ba3cf49a080fb13b2057c26b906d024f029c09346ed87322a6c36986930246194c17f8223152a0b942d8873b23021bb21ccc92506620e6235ac62b22ad095e4ec825713160654492425784ae048c32986b514560cb4198813314ee29b454d89d904462a5483b848f08ce124c0a9907d1526046453346b593b2062c4924257924a1ad44c582af04ad1ad635a87cd1456088c54a8563150e1b1604290cc8d6b048c3298223152a1b144c58a9f14ce0aa4536832d065e46145158a9b14ee2a1c39f84970d691b1624c82af14da0cb41978a2b15361b1453b4a9f84462a541a78a8f0f9a28ac198813314ee2a6c4ec873f05c6029c6d0915504d129d60b2817e8d8b1a3c39f928d21a1048e1a781230d862a5c54f86c514e92a7e1a781230d862a5c36282508247076c091464b865a0902091c6c50245095e536832d2679048e12b834f02461b0c54b825184a21abc3558fb684a33f143568fb88247094413f834f0246077c4928d0501c2039c7048da1008e4552091c25104f6048c13f80f5069e22d44598223124a2a5454f8a990cbe192c54d873f152e16342c18a870b7a27642178441016e029c6cb4a9f8e762a7c54d4a898a9e165c49646e395361cec54c42578d8a0d3c7b9825104f6048c12b8a75152d095e3718f7104ae3dac319853319da22d44598a890aee4002544c9d9151202b467ac0b71b0133b654a8a990b921d1439d85990b2e2a5c8998a9a8dc71b8c7b84a75869e3dc47b982571ed6088c0ef8925152a33bc3a280ed01ce2a647b48d810cbe20d61ef80b68c9741c473142578ac21aa43618a9684a3299c1288ced04ae192c373ce19106a49e2325c25704a233b453a8a9714ce0d3c15482b5052229b44c5832f230a053c1118a9b150e077c54a873f0ac6393212bc25119da29d454b8a6704ae0ad467a898a84af299c53a8a97069e1b9c8ec81d90c9633bc6c080e71249094653a8a9714ce0d3c128914b13160ad437381db24ca192c7a18f7104ae38d28a5ca6722961b9c1548a6d039e0764269514ba4ca33d60ec814e8dcf197c54c86e70cb23e2a128ca671cfe33d4128825d1cd3099c7344f8f84a239fa67aca6704aa33d253ac34f0d86299c32581db14ea33d47c78ced04ab095412582611cd5095673a82551e793e3e9a08e3499eb299c53a8e491cfe33b609187bc94eb0a4441a8f7082471b1409147cd83162762362ccc714ed192e17a89d8824729dc327864d0c96048c3e68a970d8a299c15482b514da262c1969185065e088c5158a8715362a5424b85630e7e1ad23e6ca97069e3dcc7b886a90f9a3daa371c65f1eda1b8c54c47cd869e3dcc11181df124a2a54677873f0e8a03840768a9b153237cc7b4931d210e1cb2362c23714da048c54b864b0a1214041a782af1316088c54a86c50f9a2a1c2b18fb70d563ee23e6c07b229602140e6827103c11b1654b892504460abc4c581df0b1e43341ccc9d9031628aa091c64b0c9a143c1a786c519da1b0c97784a1152615844c58a870246299c53b8a7504fe03ec11181df124a438c54a842f00da0e643e68a89198e332466d81f503ee328c1ef8cfe998f0b8c4ec4a75869e29d2091c64b0c9a0d3c977898b0d864cfc0ed834f0c9a192c6768a9325de262c08182430d8a) (ReplayFast.packedGroup 6 0x2e82409cc2126ce2e949b887b30fca1114225834710260ae45ef81452525204e1a38812a6e311149b881b1007a00d46148ba506ee4e0e9948c20a6e31114298852b185230cc1bb8ba526cf07fc610534380b2085c0de533d8486091c9678c1aa6774ca45fc81fb17d54ca610081f318654c665f0814b170511ce2388472a4af00bc12f814b24ae06c2986c4df07dd4bde2a692370bcb4a6c2f252d181e21e0a3c9c3f7246e1f043c980c8a58f18fc22052c388224d74205527789fa13fc2fc4e7f8d4e39fa91dc01b0042033a73fd23b151a1ce45914b2f965e10b44a44e1f890e1cac20843c5871e0f12205c4eb08f6102c2684a8da4761d0439e8b668dcf026c06742918dce387c1488e1b04c2392212aca8d04aa39fa7c7c017003a033a546cf8f1519387e373829104b2097470f5273841e490a926c25f1c4d483e2d087290bf1477e01580e900e1464e6ce8e8d04063eea8c7c76b0ed21ae43864c9181ea047a4aec95d134624fc0ca8a0292bb324498c8978925724ac05f895ca2e317cc89a4d11872634428b7c091081201840694e4d8ea64ca2511ca231c9929963a38a64a2db00c497b514d80624c32898c75d22e14456015924c81b3137406c50a38eba428a3d5c3190f55441609b933c8ddb1a8c37643c38a520f0a87dc69726753d1e3b08f46986b112c61a45e78a62179a2f5c59726cd0ef61de85eaa1831ce487d4fe986b23fa25fdcbfb01a10dae26f836a97772eec068486da2da21b233ec4e30cf9421627191048397425c0e549ad8926421209ec745027923ce47989ac986b11fc61a508f8e8e453281fc4e325853fa696380d09fc7135484745e7807a0d8a032d18f039a01942f34e698a0e0732715c14b00e537e6252876c9be3012c1bb83e523be457a69fc20f04323bd2641d193157d30b64b28195143530164b089b9032a285a5f8c92f2686278a22ec4df08b92ed627784d108fe0602505c4ff1415234e5d588d291af1a6c3b248d3830605940f4489f9fd23f8c3568f849027052415c4191902630140c88a02902727345f88a4a8f53129489446b39be2239a068c0d11191180693b811d08c512ce1aa8013004a127426f904d2706137c5da40d985e64b42068c0d101b2238a1cbc4ed0d65036630088d711be30b445380d911ce0b9c26e86d1113e057c30088df0f52034446b84e5072e236c60b88d5083e12cc6414397914e0364473889f0c02237c3d480d111ae124c32b8257057a03ec43d88131a7e2f7490788d322620e5a6f8c65711b5036630088df0f5222e46f888df11ae1444010850b00361d5498e88ad0bf622d406c85dd018a38526f8c8a7113e144430088df01a2235c28585f711d6176469f927317ba0b8c7da4d3f912e062c36288ac985b177445a46018c02227a359d31d1859180645c8515004a225c5e88d3f11d61acc12088c50c024e2a359cbd10d6622e269fc02100361d6c69f4ddf8662439269fc33101a64dc2359c32d27150a6e81f829b0d6531ee3a19384982f137c60b4b5d888e0d5c24f8b5c985b1b548b74bd382c24452300c8d70a220084285801b0246030c2ef860101a607345e940d181a2227e44f889697b70a9c1148e2a81a3225c45c8bd120ae009428a80d10502090446b85110042142c00d938b02460734069860101862f4c2ef88ea97a737c46fc82851bbd2f465e888ac97932f2469f4a8d9cfe2a347348254951b39fc12e825491734e1c46840d1a70e234425288d70a22111c1ab80210a16006c4628b5d175e1a6c860938d01a207b43008a8d087e483c45c4a8d810a16345ed48b998f62f4c61688b9042a2a329c6c76322814e2e010801b0266034c0c253898eb21cca5e1cbcf17854e1e4538199112d4e1618386d30bb21c629c1c6790239118633c849f08c1430634d84ef027e4302260c4c7098212325f6c4bd17d94e0654d8303161548ee5b4923b16494dfe270904c92af02b405389569b1f363c3578dc2a6fb1a6c351876aa6f70fec827452f84c214ba97ec0ed072a0002863c56d0946431a310c6730c4102ce04880b323a9422e08c908aa147428c1aa9226a147127485144f78342153427b5231a46238d40a68cbea46305240a38cee847b319411e518389c621a23efc3190d261f7c80e45f58bea427289fc4d1079a4402828c69b227d40de00681b88fbf1f7c0968229206d118608c84609037046482843f9a05a206c2ec842707f142f609980852015320e4398c828e371a4c38d482582022092823c33324611fb682391aa8f571a4c36990bd0fda1c7214ac6d306321a4c836907b11061c743f987ab0fde1f74114812f25fa48dc14a4221853e06ec1104ffd89c6460a09ac13502ad15be34c856f0d911f663ec8ffca6f3076c13d477b8dae1dec8db53778a121a943d6829ca6eb138424e867120c509b632d82a904d9422601890888287006c012814321814dce19782a0a147489c33884e11cae428a9b8c1850306122c26791baa6df1fbc3ee828ea2df0084012816722dd4db621a9150a6d7062c4af503d860240f2256c4e10daa12b29b4c66520754d9e29986230b914d9602a839300e24d8e8e484f0818f083402c80d7018e1e4c3e053618b2e18a4437535f8b2e18a42e5535d82f60264978d2f101a942ae1ec90aaa6b70f6405b4e0f8a9601641068e0ea6b3052c0168072a6af)))) (q (q (q (ReplayFast.packedGroup 6 0x28ca032ccd300c90c161248e4a85ab150c82a419383260b5417683050e8e0acc4e28f64860b0b540c9830511ee0d3436d84cf18d208ec4fc8a4313dd0d3636d84cf18d208ec17686dd0d9a0d344c790e50e522a5c5838ae723e60a948368f5114fa4dba4c7c33f131e3cf40cb899f045226621a6c2ed09ba1b341a649c58e463dca47bc19305aa0bb4366907f09ba23dc1a6c74705660d3247bc30520fe063452f430585aa0bb419f86db060a27144fb819111ee29c411d903d13d923de45388a5067e064439188f70669271618289f70db6133c634823b060a0b5452189ec860b27140b98305061527160c68305148126465d788f68617066449b430585aa0bb436d84cf060a31a411d8197061640f487289968617066436d84cf18d208ec176872306163d541a58f3c8617133c634905a860b0b5419f8191115622b41828a710e4623da182c2ed067e1b6c11d8a37066a40f20c9c4cf061631a40c9833f0321064e0c982ff061629c418284cf18d20b544e284dd099e31a409b86a30db61b5436684bb148a423c43d8829214e28fc51a87bd05390c16267830b18d20b5417686d50db612ec18289910f7a40c451a868714b20d147b84a35893e21924c8c30b05fe343a15ec4dd02be424c15e430b85fe0c2c18182d505da1b6c11d903d14d90c2e185830914ed0c2e18582ff13ca28d455b819713212ade26790e494e31b6c2528153826e343c3de815285ab29c416a8ab695df1ca43908f9c956f1b5455b4acd841a08547654ab7831a2982541d2910b990b5616a86d516110b5653886db099e31a411d86d505aa2a0c1148ae89507133c63486d515062ba2546c72303012a0e36e86d50d9a0a94180906d1e961fbc39487dd1ea20a3c54c8a7d8436083c6f688491dd529c636a8a1a91ef1b6c36e8583217d0b5616a88f694d70bcc16d89de9493112c5b64a43854a0b6c51ec2291e7928b600a8e689453112422286fd0d05289e62386fd04fd26964d28c7e944b2f94644844f18e9269664486ad18a126263748c84930f0aec4aac7e50f7d23362cb853b0dfa1722458d2b50acd148623f847102ad0d86222847b08e20ebc1d883d9225906ee4588b7b03762fac1b08c5717be00b40e781db1806307461780570a96148461483931c561e0c29381c305020a141458c1a8a43015c0dd8beb18ae2f7c0168445068241841c4824304e638ac9688c1a86c322c40dd8beb088a11ec23e847118760d840e781db1806307461786c70a421ab4466912d06820ec41eb83d9184230cc1028ba4919b30bc2a58b7b00ae06ec5f5847b08e230a41d78031072615a441e88450a4e1e240e18073054e0a1455b827118350d8660e88b116f62f7c01681bb17d611140a581cf03b6300c61780570a961484356836118520d041c48954916306ec0ec8bea902714942ebc54b0acd08ae2a7822a837706ec60e45d59cfe2a345904347872645b2115c449088e14cc8b341bb902606ec60181a90892111c1158c370ab2074c5bd802f068e0cfc9c185970a361474299853b036230bc61d87b30d5a1f940a682c0868f30841a381bb180608ac61b81d316f615640d48449088e11ec23e84712706165c28d85330a7614f46178c3b0d8e30a41d786ad07262c4227dc6290b2e17ea115c22b09f606ec60181d303aa30bc2a48a2d0c1a2a7c615422b89f608ac0b98c210376300c23f8471069e30940ba8bc703a62dec0ab8817029a02445d2816d01ce23ba27dc1bb1806075461e8c21069208ac0b98813185e14942a486af0c16159442187e5174108ae2e98c210376300c263847d08e226240ea8c2f045630f439686c906921abc3058b6f04462caa115c47b098a174c11584111312131c23e84fb0e6a0d3c54f44fb8376300c23d84c50822074c54f8b7b0992131c262847f096e11c41a78157176a05344c3422b902606ec60181d303aa2dec617802f0a4a152498f87b7106608ac5998c3c845706ec60181d5185e204c0e98b7b005e4c7c3db88330f5e152429289890ba630840cf84c9098e131423e847f096e11c45168157068e0534115834f0e6a2ed44c3422b8a92174c2638449089611f44d287350bae29f44588a270baa13ec1998a6b048208ac53845d78ba611f426387350892112c2eb85dd119a292427d8333159a0904577822b8456306a4d2c54915062c5c2ee8b270ace18fc1ca8c2a931328942e98c210376300c262847b08fe11c45148c3d147a104431f834703a62dec0ab814d1312176c4d24a3d944a06ec601933d185e152451e8a430bb2074c516c5251842204c2228a2c948730841a38a7c947b4cf461785490a4a308440981bb180611142ed81d3145b2dec017931f0f6e20cc2b285670d5a0e241ca8393187630ac614915907ae4ca2514cc2106921cdc0dd8c0308fa11c40ea8c2f0d921abc5904a25902606ec6018a25184a0d3c61e81d5185e149435785490c16159441f81d30f62447c5bd4a258ba63084264847f05fe1c4c61e8181144a0c7451e8a290bb228b431a9328947b30840dd8c03098a11ec20c8817012207fc5d24a258ba6131423d8a250bbe176c51e8a430c7e104299ec1bb03aa300a61ac14d2229204e224824304be091c5ef87bd183506ee0dd8813048630d499e48138892112c4098281050a090460d536787be11025d0cc3d08fa11c461786c90d5e) (ReplayFast.packedGroup 6 0xa3c36d91d10f5a1b740c188490eb215d409486d50d0e04846028bf1049a4b6429f85b11ddd126624c806482c33e740b08f548b3f455400591d48aeb088c032434d804a004c1aa8600832706240bbc18b11f105861648f12827b065448b41298e460194094875b0976133c6ef82e102560a3c36d86d502c203ec082813d032628d4343899116ae0cbc806865915260d344af413d8976133c6ef86db0daa22b44558a57027a28d20b0c12900ca133c6ef82e102560a3c36d8177115a22ac09e875b099e377c52f857502c228da2bac659099e377c36682a9101e1f443f5906d059f0c54515417782520194095828f05c20b9c366817718fa062c4b181938eb61a5c8a0417780ca04a43ad81610256054e0c5893482530194095828f05c21b6c36e86cd0e46064c411875917fa3064252865302a608ec0bb812911821f4c46188c50b0504a625281530db608ec0bb875921f61b545fe8653183212ec36e86cd025203ec976814f06aa01140ee82cf1186160a167c0fb05ce057c26e8229062e05a416787eb10e61bcc30a8e1d215635ea0bbcc19099e377c36d86dd115a22ac2c1412997fa194c3ac90fb094a306434b815f0db6132c36684c709da1f4c46188c50e6615d482a859f05fe2b5c53690b70aa604a45e98adf083202f40bb87a720f6468a3e9c2e702be13741148317059e1fbc3f987eb0fa61e8c439826f02e2080c3794823851e04ac17080650e46064c25d84cf1bbe1b6c36a86cd1046054c11d898f146a21e43a2899994be062c4b1487981f60b9c0af84dd10f247cc5738a5f062e0b3c3f58873251121e626e8659133221e43e989a9146e0aa440749a98316473c49a498f8d0e264432e8105131e1d1412b498f85ce47cc7a94823899e377c26e86cd091e127c4c789910cba041481284550e8a208c8f98ae714be1fac18b932493232d5c9368a56931f127c247847908ee0b9c0af84dd065e0a744c782270e6e40945ab8a570cb21bbc18d8a928327133c6ef86cd1322064c1978153131e123c24f8737204a2d524c8c8dd11be1b6c36e89c4918303ec0a78e3d03ba1c9e74082491ce51c8e0958065099e377c519818b125d064e5b08ae5239e2972032c12b051e0b8436d89f9135201940c9828104761c8c17382291e960c5414084cf21ca288a0c9c72700ca1c8c4fc819314e22b3a032c72713f2064c03288c113222b3a032c9a90e4e27e4095828f05c20b9c0c986db050208ec51e84a50d2e04cc14084cf21ca1b7426384ed0e52019251ec28f05c21b6c140823b1352064c525833523692646276899093f328f40c984cf13f128fe0e482a0947b1b6c140823b02560a3c17089a903260b9c09689a28e4f064c5578a3d0e4e064c36d84cf04760a044fc4a3d8e4e04ac14782e105ce064c26789f9045204b479e82a9134d268608280ff134127e60c88c69159d267e00690f68e4f267c25d86d50db628d43de849f135204ac14782e10326099417386dd099e131c276813318d24394394872700cb01945678a7f04523d4453e8eb8933f26a436a812b051e0b8417381930db6133c556868704ca31a411d899f1ea526a60c98aae933f08a456749998e8a4242170c19315e604ac1708851832a24da170c99d099e0b82255c35701a248ec2f8841889330cc41a842e19bbe0a9e520818b126d04ae09589f6827b214460c412b899e26640958ddf0db604f44f1828f0dba0a9c60c88a7114a160a153ca1913522732095c12b12f104f6095897913320cbc35189e3051e1b6c265898f026e054c53887370e420a7423a84a3093e1ef40a7806b054e28645098a071fc621e409e841b0846104450742a793320cbc4c7875b142d0586197898e82a71b6c19781528257278c1478193025627d417081450db6133c0c88c6916ea279a095c9e3051e1b6c4fb82e1025608ec4f6812d854e28f2095c12b0eb20cbc1a8412b93c626640958223142d04ae4ec812b143227dc14784cf0d9a1d140968c6913d904b617082b5093204b41148691062a21d425590808257266414786db0daa28644e689f7056a04ac8e782e113da27e434285350a76058450b8745133e28fa0c7c18f121128fe1978aef1eee3de43028f7a82c327dc0b0875b256227642f8831b141e03140bb932f0f4d27e64cc8a19139a0ad414789f71432473c4f6832f0cb23df44cfc31b13b126660c98a028207040c50048f7899e12ec0c091d108f24792399c6db0e66306487d859e869b3e3c18d8e0a851f1b5450d84cf1332267c6ef8999133e04cc2678a8d069a064c36a8af705be26644cf813311ee1b6c36e86cd098e13b4823823b15a608a47a889f905fe1c9c0ac8a8114fa1fbc75c87dd00ca0a3c25282a9165127e64cf8ab71331267e4cf86d513df062c4b249c58b0630624cfc6d514c126664cf89990daa0624530499f93320d340c986d5133e2bdc16f86d515ee1b6c2678c6904762b4c96e8a3c933f0d3447b89990daa133c366833127122c245b382df02be0ad4634818115322ba4094831504521a4484049998daa26f24c7d105201a343c07a81d3029d23de390872903261b541a88b22869b1b5456041938daa064c56088f7032629ac4c78999069a133c87281330dba133c391817f10923d7478949998326278a4c7c7470e92064c47b8abd25be2afa47bc193131a064c9a2434d831a)) (q (ReplayFast.packedGroup 6 0x2c0c50982e709ba1ce40af8b550e762d6c82b8bfd14ae2a4c329831b0da21bca39cc2d314262d5c39c8b590fb62d6c39f822316a91f6e27187371606236c46c931d20e21b5452b8ae315260b8c0f287db1572497c58887091ace16f4779866b0a361abc7f88f0a8e733074169873711b2236c5ab873916b6214c9b58a128cef1b0c34a868a886710cc7fe8e5715dd0b4e581867705a6284c5aa8b5b02be30bc3b0876316b22d5c1738c2a985f0d44091895f05c607940538f13115b49646d0467785a62d5460e875b0ced214e9848a568fd7284c98e8c288cef284c46d88d9261230a2169ca1305c6307433b8b5705a62b8c4298b5b0fd6295c18b8a9303ca2a845ac84e30eaa22b2550c15f09ba1fd23f5cb5705a62b8c98e8b590da24b2443987eb15422a4a429c2d310a62b8a169c15f05c604dc6178b5b0d460cbc838829d16b2089c36892c910e61fac16981e5152530be0af82e318571a3c53e8a9298534dac52b4677983a284c171867715c6214c5ad87591526079478991b30b4a44ca429c15f05c628d454946779426236c46c867716b61b4c5e2903121c22d6402092c910a621cc52b87eb063e45ac54949b7a37a26da612d253221d308e46d88d9063a062c52b8081166a3086217886a983b257c4db819514250c167b98e4b060a098c5988fc4978b43843af92e0946b1a4c53e48ad96223c4a33bc4a50b022f1433b456f9fee1ea402084a50ade13bc2718bc3115a4c14092802302c6418c2be866f1469306e433902a8feb4a243fa932696a7138c36a90ae95430c548b548ad8b8630fa440c065110115fe2bf90d52076440a33bc32f094a1d6433b88ac8b8316ec2e04a5b886e02149734a3b883203424d0c75f0ce642943af869b0ce64d1a4bac75f25e51bae3ab90df11590a4e14986eb1d1208146a446eb8402080c6cc42939b823a740ff8fb2825f1b3c349812f064a40a44418885204e1f7437586f125a60a4a205c40b16a61774550440b8bb628ea043c06308f613442058a5a8033004400c84a50942021a081c9a1020625d2601cd351c8a07f47134beb9b423efc5efc1fd1e252f6e50e873d14352f4e779820d1be52f1e54d8741152d2e9622291dd22010c165d2824506092e967aa825b1c652e868cc91ab0cbd2dee02b854b23952dd623a84770abd2db6018936496670d5c1ac841101a12cae04a87c720321c2a593ce39146e290418c8a62962f0b7417a89f696231c5c2d2870a955b14c421d44e5955a4784515831d14c501d6272807495df132c2f7886695bf111493c4ad78022008c0924ad3820a4ab4853457d894a15bc689857d25dd2ade0ca8966935b04144d64aada3c229024d6c65b135927e624f8a6a8e0f27e43834147955a051c0a48cd8955b32f40a68e2484d300fc9a88268951b057c53e4a8183d22eac04f817e94fb1b4c0f2831d254645da538c04303ba46ac3614a6b89c241843f6937e94b3438c0f484ff206d24a615a892883a329640e882990ba2291252cc69b0d861b242e884792669291634d90a5054128f607b816690bf034c8ea83bb0791188e2cb862310bd28e62e180b69077003c07b883a8e4f38f43938e20946b0ee48894a23803a003c05849f9801a47c24e2c5430b0926a6252906493230cbc882498f8d2e455a4bfc047104523de3c49114918b04640a7476f8a121dba30ec8550c39230e3678c2309d123067b28e831182098412f8f9b04ea38fa460cf651d06091c7a546ef82be1bba456c69700ca1cba455d01d05ce407a44ec133260e4392379d3270b621fac43986f28c9b08ec97f864d25dd21e636a87510e1521968fc814e90470484648827a90333c0478186a91df5203e25086970eae436a2d0c47d0b4241623f9c5830d851f4e02d84090f4f026c06947778e6a18b4397472983b20f5c394473384860492394c34103b60ec2391c1f503f22fca340c4fd24a9194610784b08adb198c328453789c60fba258c02b24fd12be24e837488b7048c170439d89be21a21b7c54f0b2e17e43958729245e14dc1b7817d00be448c04c84d10e1e4874914436f8a6e0e74246858f093a0dd41b7912302f61c3a02fc05f0eed0f2627183ea85c329fc492819913b10936805856d0b1d04ee25784b110320f22096c5cd1fc904ae340845a825333dc66d82c919d50196032812d02520cbc84b4129825a22ec094812d254a04ac170889d035a03fc5ed88c2825b0934032813b065e04b2147c86f0b9214fc12a412d8db608ec094812b051e0b841738bf1025a05de0bb8980825b04b48e046858d5a1814562457585221ef412a434d8312297209dc24d00ca04ec51c80650daa15d436e886f0ca6438c094812b051e0b84173815f09ba1b6c8eb887b0f460d443ac91a90d0e1a145e48535014a02dc6028bf102e216c407f80fb1f6605dc66f897e8277093409486db069a1a8c09d81cf09321ef4300c29117e1126612a8bf0869b1b7403290e3025204ac14782e105ce1b6c11d83510eb2462c5f8865904aa073c300424d8252019436d86d5099e0cc424c87210e3e1d640c091d109121eb41a6915b11ee04845f8824d03b6073c2af46019ea63b347cd8a691e210d36032833109321b6c8e886dd099e060c424818108f21d6409486d5097618041a6886511ee415408e91a90a76011c5e44601899e019424c833105c2) (ReplayFast.packedGroup 6 0xf0a375c12714011b0624f87da8bdb012c85543bd886a0ef22f4c5ed0bd217c4068851a8ccb0094980429b8e8e0a6a242c48519d9187627587cc80ef0c6403b4307860e4e02063c08f018d16063bd865e8aff085464a457b899a4d7224ac495104d12b675c8ded04363d42230c30114c9100672181691b310ffe243869f21fd0ed61fb821b25ed005e0cc801686f3177c1ff412b8256146a00bc01712c50c3627586a525550bae351813f06664a5c2bf41d79c9a18dc5dd40d98ea612b203ac35706b228ea02ecf6f1de608546f9401783ae01d4273884d094a0664277813312be111400b8893112e2494188893702be1b4c17589350d3640c4870848d26ea045c088805d06f21f64066802709ba1cf44ac81651c6e05fc44180bd23aa0274813840110b603644a8841b0b564c32175c6d302be0c440cc8461125e0bac44b889300ee1cf48a187d8802f118422284ef094a06644b38893112e1a5c37588810c3a0c342f885ed002d0c363ab90530eae1a5c2bd86790cca40ec44041d780ea066419f84e712be099422284a5033213bc099830d0d821a6c2c08baf206243842468117022221c41bc80cd004e2564492830712c224dc0b28c7b0e861b4c0bf8883076a02f40eb895110b61f64884842312911b061868461033224d44b0892f05d61ff4492430d89de11142528199061a1a6c2c08baf2062438408b811110e2259c013816518d10c3609984610332259c49a892f20720c34824893714861f6233ac4dd0ddd0ac61588aa48c3b1a5c3ab8881101e15ec9b44461894a19e408c881b08c2053c7fc861c8af7127433a857b0d811f6e08b845c8fab4c3c8034781a38e263239ccdf304363dba318c7d51611187691086c688cf104c06843a59616079454d430d893a19c485a42f387f61722152c47902fd04c681690ec80eb01d4233411589461ffa03ac84d0e7204c427380750332259c08a875d26560cfc186864d066e416c49a892f054a3cfa16cc0ad12a104563ae84a5218621aa03ac13100ea06644b287db060e0bcc4974075833225943c084e7126e1b4c0af830705b204cc25284ef0e7204c426b844d0e7a398c81c912901f60454435869b0b022ebc49280cd12b238dc441879d204e01d40b8880710da25440528653074a18c2066c13309de4574066861d004d21ae0999039022a12948948e63067e0cdc0c28ce100b6225c44980268c631a6c25286311351214e26481868f0304c43ed400189e24724000430786220c1c53b43cd879a02da39cc7390f01213619f82648ffb0c443a187fc906324bc49a91c7126d1ff663c82a50ff91ce6098819912ce1d0c49283110e7224da3f5c01503991ce636987ea8e0b138c382430d861a0c1c49841d7a1c204dc34d830720f6409c9928807044e194c14f81d70d8d187639c805c87f3109c2ec83f90c391fd60cc89248fb706644b347d9833225923ead1c715810bce39e82f309ae197481091788fa3463422a4469a47e2d8c39e8b6488cf06644b14131833204c44b143878d460ccc2348776832f1a8c1998aca8263119c96f8196802f08e400b8131070d065e0cc81968f572634152899689570d6425546eb8eae1a5c09f8333252e411c37585f101a1065e0cb88f88f434154899446788ce1e060cc89608e9f17cc06a446789ce0cfc3a78265094a1a5c09984670666343c15081d503a61b1c13a814e88cf129419f84d703323d2449b8935020a0bac15284670ca6197485a8964851b3cf475e828d1ec91d3e273833f04ca29bc26b874f033224d44b289370e92057c18087f512491d3e1998d0f0d2e04cc150874f04ea074c0aa474f8d2e0a8425281d50d8d0b6616c82f316111ce6264817e88cf08a442687d50fa2119c23287d88de73b1c3088ec889cf0cfc4ae441f960a2bec2118b00819b45740668026876b0ed420f84db0bb6139c0af910f0da61bca1ffc0c307fd1c7619981848c43049c58c461b86f61e02093c12714250a7634f829c824f088c093412d975e2272093cb551606307461481271686257c216812d263a188439b8b5b0da61cfc5ab88d911b625d444e8ae305fe048c34985db0e3a1eac4438ab910ae30fc30d90ba8c4310b43a7873912ea2b8c8e3901d1572221c42b86208e731d3c216813316ae1ce45718319152621ac7a18b348e73308c549412d824e2d0c4af8c1d18521ce43ed8127183a2d0c4af842d015204b47fb80fb16b2057c26d82e70b5e1e840b8412d8e222d0c4af842d0eca2d6446c88db0b5e22ac0968ae30102110239cc739085a02a40af84db16b62d6446c88db1bbe0b9c2d7816302ca1e840b880fb10c91fae91a910e8fb71cec5ac474fa63a2d6a39cc73916ae1d145ac4739a0ae2d6a379c883110e20c440f927a8803139c1da85df1c6e220c20088868adf469c21e456d865a2682169c4b909961c2214ac065219d049e1698737183a284c46d88d9067e2c0c39c86a7094a049c5ac8bc515c6154455c856d16aa1d3c2b787eb1116295c5ad84f9052915b639b8bc515c62c0c46c88db094a154455c864d0ada2d6c3d585db152515b6271873711b21b5434b9135183243ec2b68a8910f115462718673187e17142a84127983a1ce416987371606284c46d88d90de64cac57192df16b64dac18c8a57113a3fdc091895f01f60b9c26e815f024e4c9a379c2d3183a))) (q (q (ReplayFast.packedGroup 6 0xc7c11a84a50de104ee03b82d90262061c0cc86cf02760c9c03b82d9016e04c413782bd8f4a0662137c1990d9e0af45288a3720e621cc816826f20cd0af60c3819902662a042d791ff1ad504ee0cc86cf00ee13d416c80b70262061c15e86f1146604ec48b46f1826e0cb48e8818524d236845d587650c6a19d60e78bc88277297c52885b520e621ec3d18829214e46140938a4f211a10ac07d813b25510af609881990e2a1e9203bc131030e066415e84a500ee25943ce831f91ca239c514823480ef04c40c382bd033201dc378812f265a24dc4b0831f15422492097c92f09ba24d483c812f110616c481389610cea1d8c329913c8de3062c03bc131057a12940c380771126225c48b8a29134101de15e8131030e066437880770f4b2a94349878195562a3453346f1814e1b3c193d03101f604b426e932d148229740af9093259101de05384dd00ee049c08286f122f221cc43d8465205a1e8c876817105fe056c872826f146d01de05386c109be07741938a4100ee28da193c4a502661fd47fb8d451b0241241238d7a857b066415e8963125e25943528781064e24923c0c131030e0af449789630332259432c867510f620a48538127093e225c449891714521c5215ec199057a2d9c34787808f3b062c530478196122a3454c42bd8262062c0cc82bd157e1a3c555815f2662299a15ec4dd014e061c0cc87150f02049c32e8105057a203c5834781814e127c60b908d01f61e0452f88e114511e06352865905fe0af484b8a2914811c560c3819911861a942d7879d14d909be1918a2a83bb127c83087ed26a904c647c818b030e260409881dd04de26ea098c1310f0109be4ba878083bb0664347886a830f061c05b8017162602b455781dd0e2a2c643d28b2104de368497292650eba366c2d98b1e8e2b077400b89a3030e127c535826f816e005c58980ad155e35146c0824704be09846bd8d3504ea09ba0eec187016e005c58980ad164616d46d092511b35061e13281870e2a005c5578b19020a24fc05381dd002e2abc58c893f014e1e943f78b208f4b041426b8017214e20ac3d2817102be2bca0eecda103ba392a38ac01713461b0424f8187026624fc3fa80a70e2a36843f7c75d04491c5600b819916421a3c00b8af3151a29fa0c3c2650332005c59186cf155e061c58c91790de211942488873161e40b438a85d325662c542ef8a7e830f137c00b89a30d82127c0998199127e029c0c387670ed20dac0dc87f50fde03b40728ca31a5201e431a92bf0f4e2f223fac4ef1022455494647ef8c7e365a0c3c017127e029c26f86c1093e111409984ef16462abc46888cf1b4220440589155099e02540c38f1305fe1a94590836b03723a440fb8fbf05e60fec82c91408fbb029c6cd47d78fae27042da89ae8faf16c42d989b0874b3a2c1238f4e859703d48f7407782be01da137c017016e367c05380ad1275089e7468d9d03ea3c3a0ccc1990316259a0eeca2323dd0666561801714c626fc5928133161606647fb812d20922bac0ee83a5150208a43af8ef08333005c5928a63137e2c2c0af813311d623a45b48199024e135c08287f50cb6429c1968081145220ac0c291d126ee492c59e87d70f4a088c5d582270f5a2cc4137817116ca14040fa85630b1e3cba0cccb69137e005c5928a6311d223ac24f8a2915d60aa4585822902660e945408a9b062a0b2c3f787dd1ff606648248ee8945304cc8414a0198ae3a424e3c18b134320c44b34931869e3dca47bc31d124908860a282208f9705145f8479d863a0c8c5644221824e04840808e4a82b31b4c0af910f063a176c44188870f3a41ec3e5817102b20374113822091b328dc8e38a4091872da45838abf238e2b9a1ffc43507fe46e23fec5df0842030c75047f596162b0c575826d16d11bc632e867589ba341a096c32d212e13bc0964131802e268c4df899d137a26344c0898b063a04c409f832d0d4a049c4dd849d266a089c992867520f6194c4419065221e1d8c4dc4131a2f23f8c232813110e516be36784dd238e290446388c914ee04cc19190671106221c813881f1a0e1bc432986590cba2c1c0938ff70f52044408b88310fea2c142d78aff06ca2bec1bc8b0122ba47da3fac763227907765318b6b16162b0c57588e911d62a6c11483150cea194c32c8b691fee1ea444e9049069e1b0c0ee88888f0326fc4cb878113391a9632c84dd118518c615487fc86171a9451f4199893e46020c6cf0b1f2a082c76340178332063400b891685df138c2e18ffd25664afc8a2870c846b18c4574401791b21fd417780170d1e1d04546830a81f3043c11a80f891b705940c348d991b2139a0e0c1c12536178a46cc199067e259c112813315020e1c0cc8925126e07941778017126a0ab477948cd816e35a2455c01f2405222e3568da685b3029c16c4811816e137c408488191ee1ed243cc74b0e8e2d8a095c6dd09762d7424f81190255201e006880690e31b3c964486b93162a344ce485b93260d744ca484d8ac245fa413c1df2251206e27b87c2901f124c32b87d0900f0eec886461b884e158c30d47ff8b820fa23fec4d7020a41aa14dc4d5053501de36980768fb72ccc62547d98ebe2d4a3e6c6a326e503c612480f08aff18342bf446988d2271a3bdc53b1451189631288cc8ddf09cc87943c38062) (ReplayFast.packedGroup 6 0x3a423fac6550fea203e6d082031f7d1fd67df81db1d221f762d18e308cab08d41e08fc30caa1f740ec8d050fea3ee44078ecf10563684326802b0f5238244c19077068e490c7d487bb07ae1df47d880e9015d1ea601580db0f5120ae2a48d0507820f7c1f28fb11f524c5c3068523102722c4844480f839e1f723fac1db0fb91fbe00681f08fbb19547e182351d221f747dc87ef1d9e1fd470489831e2607d46d083df07ca1c547d88fa9101618341c6884510251fd674887dd1f721fbc76786551f8608d41e092370f761df440287151b42193401a8b408e2b14941e083df07ca3ec47d4803d0e291fbe7e187dd1f72152474885250caa08d41e087ef1e2607d46d083df07ca3ec47d4860d007a0e3495b47ef8fba19544c18e090f8e36840e987df9f7208d41e08d0501b61e941ca931707ae3ec23eece910caa3f0c11a83c103aa3b3c3ee8f1320ee07d46d083df07ca3ec47d487df03be34123efc531007a015c1c792f515211f7611a86551d2207547678fc30782260c70487dd1b42193401a80dd0f511f763e386559f7e1f7c32a8f1303ee0764748465583b23efc748820326423682304c0590a56164c1e08a910f7619547d487dd07b218247d84655900a15340cf8353007a179c417843b089a1954321824320823f123efcfc31f7e08d41e08d050f961f7c78981fd1b42076c7dc851f0c0a1e8c0ed8fb907b2073c7d88ecf0fdb0e549ab47df9a0a3efc2c982350782073c76781db1f72147c30287a30fba36840158bab1c12036c04587a88fbb0f643ee8fb1076a38223eec04b22a91f2e7df8e9103ee3c4c10188ac8f4734143d18fa88f572eac70447a9a46e2d7c05747a58056022c97d9283015d1e8e98b9089256a1e723cfd12d20de41821d3c63d074e11023cec60524711e0697d91c90acd1c561c6835e8c9b0234045864d1e251bc629e91208d8324141ae895e8d4b039c6d04665850e43a221cc1d903b60c22158c38908710aae3d582ab056119364c18e088c632c4c58c835d161d0c0e10d8fc2860318c418189d10602273a318c9f513a60c544f34309a62e3ee2181c303061227922d7c9d312da066c47f431f863e17642ed89d689eb03840a688ee89af1f7c4f14495885225421b5ca7f124a066c4c54327864e176c9194327969e177454d432596162bac18a8a9a818b030448380c511fd030605f80c113ad0c7e50f89dd0bba284215ed20b1d2109be0fa8da0847f02ac50642359412242405b80ab1b41088638b8f1282ef24442ed88fe82e325b42ed897c827704ec0bb415b9e6a3d7c7ea8a691dc10566280850f0b9103fe5788af50cae2bda03bc17102b6041403b814501fe392c4cf8159008e088408e41599b4206649328e9103ea0562110cba101ea491a0cccfbf0cbe080c500415b820a056c5618017155e1d7c55f868f0f0106262d98d9a82e31f2c03b415b80ee04140ad8145133e441c4ae875f069e065409d896302e20ad40f89265030f360473a81f51de505c603b8145133e441c8e8811d009a07a45e4415b828a25743af80ff1c6a0ad48e6412f9cea080c7b6410580ee04bc082815b0442051449780a71b4202dc0b8813119bd05c64978145156a01b4682815d807e43d4058415b9e92041603b8145025e03fc725899f0242441c6d080a705b2259c082836b25ae3a4410181f51f7e05660f88f12825f01dc09787ca827b04f45b185b3168d04f62d885b5168904be0ac8077025e049c0ca813c825f056403b80ff028a04bc3b1849d032a04ec6168c0512ce137436785b125b621cc816815b02ba352c38c869305fe47048e8813f20664cd413a91e482bb176c492415b89de224c44b849d0ec6111472285cd09be0dac22e82f30b92059411f834f21de4cd4418415980ee05144ae413d985a259c36784948277062409e412f825e01da098c99f220d04be0ca8ab7020b30b443f896281030d3c971407780ee061c0408131178a0412040c1990102258c49b868f025d02060c58080825f2a344924105938e020603b8131030e02045e28077030e02043af813103320af446c81330f522684326826914e2029c6bf8d91048e353a040c131030e0664040812f02ba04dc16c80b704460cb40c28bab020a3d746b54105a06a056c1969097016e04144b1889712a228a4569849f024d0416196903502b6425c09d8a2908ee127c08281268277140c28888df11aa172c2d987dc825f020416c80b7030e06640978aa51556057c18c8a350246364a097c2d9016e230c0cc813b05523602040c131030e0664097815912c6224c4978897122e1a3c51480810446127c4a48961024e158c26b89ac82b3061c098812f033205640aeca5f0d1e29045468a2a82b304dc111832d206a47440c2926926ee425c0ad8bab02ba049c3328a29010211dc92587ad0a02163c0828ab5157e2af42b18f5d1e15041626b80a7026e04140b8879f2046429c5838b6102b22a5a0aec137093e47d2097c199106206643d28199014e236409881870332230c347812f02771a3c5648a8d14d904be09986310552049c24f86c10fea360203bc131030e066403b813b13de05743678235031624bc4a8812f20e640c443d80fb0f464aa211ac6cf02ba062c4b1892f12a21a94839832515a621ec49a81270f46423407d91ec827701dc16c80b70262061c0cc813b14c2)) (q (ReplayFast.packedGroup 6 0x305e4d79259182d242e4858017128131ee67d8ab70b4634042c983b5175632da4d7c1df03b6088c31e862b0ae626bc4be8b2b01da318e00b890892fb33243a3c203194515ce599858b0b1215cc45580b70ffe21042ea90d50e5a121c34687470b3e25f257fc3471f511c4e28f8afe8383164c389821903812c7e58f80b6989736847df8c3d84063a42456c057115929be5378d2901c2328a61dca97152930de50b80a712c130ce5a28a1701522582617c18b14b930ae8d989c2985303ac9068b60984703b46514c1d893a12841a046618976198260dc4bb2235305e4d08a9497fb05fc0c84bf5897a451a5b4c01715e52cae076893e963f138c5954879963e005c50b47498e9221e2326cb690c9904c602b8287037a1efc3f282bb057e090c0a2814b02622d5a5f0cabf1579204e05b83c126a2455455b804b10252f7e09183508fff306c81584e30a02395c26587fe97a7005c53f4bcd8dba1b6c4964bbba3662eea5e3c55b0fd71fac0f44bc599b633fc0fe8ca297772eac4e14b5b96b61bca5b5c9bd0e7626fa55fcabf0e8a2b025b4cb6b16d21cec5b34b6b8e7e1d145b548b796b222da5afd31918892d766318bf4916f3ecc3038fb48cdf19bc5fd89a1116e1c525add07d0c223c341068e0296b3182c3088fba96af389c70d81f71c892d4e7798f6d03ee39d25a7c9630e8a259254bca9711cb1d1454c474991ca2c843a48b6691cb1d2c47248e19d8a3c241078fae90c323844304b4d88da445c0f04b2f885e2cba5a5d20504752d1e5a38fad0c223eaa5a3c6150c2e3eca5a0cb411f5e181c7d64b418c1e18547dd4b3d80c21e9a575c3b700cd2b9e31c92e695732bac55c474791b22b9c2128b4b169a1d1c58a473d8e7a2c3a21ccacb133e2b341c99089101621142b384f10a9210e24e9ccdb13a6340216ac1a705a92b4e5068acb145e268402c8acd15a5204e5658a2f133e2b342a5839310252ce674681f71e1d2cd67d28ec3043637f2580ccfb1946037c65b4aff8d5e383a57dc06123a9267e4cf8fa295eb49745744af19f663c2c0fe8d9895df2bac7d08ab9872a33e2549cab915252bae1c6838f19f92ba65e98ebc95cf2cec59c8747161d2b8e072834b127d2b4e42086a712892b3628f85251d152b2e50f8fb2958706ec5e6820d18152ae655c8dd90416378a55cc21704223aa255bccc919fe07dc66d4ab5953a39ac550c2491c352a76123825f1c592a4e6fd8ec1041a3c12548ce5b1caa08346e84a8d93023eb2544c2111e1d29ee7da8f0b042a3802538cf051d0607dc7cb4a6f81ba039c65b4a6b93763552532cd9d1aaa083c6b54a579f4636540fe8f0685ab1a5c89986c30c72157c16a4a519f6a086c7004a439c0634a41018dd0947f3a0c7cb82031b25270e4dd89c304063eec10d8e02947716943964a3393823b22517c9751d91287e74481f71e1528464958a2e941b2804701473d96761cf459e4a019ba207dc6f149e799b6340410a8cb693af29fc6458a9893a7083c66849c793a6271c765820b1e1d274e7828f99041e3b024e3c21904263aa24e1ce8d043637424e0cd55040639524ddcd9d043634a24d8cfad135f3a1c1018d96935b3b1466880e31bb126864d08ecb1d5208546ec49a193422b341078e0493433c3c10d8de2933f3a140fb8f0693033c240fb8e8692fb3ebc10d8dfe92eb39540fb8ea892bf152c2b2493b94061d0650c8741143924d65018a190e8e286a488cbc714fd23be218858e91cb1d1459145a1834e1b0c36485430b412386277933e91b313e449f42338dda08ca43ccb1f10f22d820a0c141053d23464e180c111fd1ea604587a8838315340e048c388fa131c39643358dba41548ed81c9066922c653d8a9c915b00ac038487f88ea11dc3fac55f22d11f7e5ed8a028f1f026c02f47159a26416436484750abd19562c983b48c9b2d849858b628bcb319c62c844f17c113e64b2874712c510e63578f6e846b15242a68ec6820f15342f2924280d7052c083403789f201ac0ed8fb903b2341411a83c104ea3684326802b039e3b3c02b803707ae3ec40748395015e4a0c0384037846a0f0427c806b03b234140ed8fb904ea36843268fa9262e148c073803684eb076468283c107ca076c7d48fb9039e10e4291803121123b3c7b988031016203402b854b245501ae74884f9046a01ac682878f1e2609bc0e98ecf1d224d4470481df1f72152c38a90c501ad01ae74884f9046a01ac13a8ecf0fea3ec432a8f1304de015c01783c107ca3ea4298838f06be20343c580ed00e1195627c8655046a31ac63681ab13061f1c0f880a11c123684010809f0fbe14cc2a791130bd51fd674884f9046a0f7c6d092090f1f1c5c27c42759d2200bc27c823503aa3ee47b9810d1e2607d46d0871510161ed498f852f04be091c7e28e4b04ea3d5227cc8ad10fe1fd47dc88b11d9e152c11a86551f7e1f746d0802b0782230c704808b01b602bc3c784f901ae46cc78948c38caa08d47df87f51f721f746d085ff17bd22c60e788ad9d2208d432a8fbf0fea3ee43ee886b840636823eec7dd1d2221ac43fc1d91a0921ae3ee8e9100920f040e78ecf10d63ec44188f7290d7168c78983c107b23ea41a3820d22aa3822418c0570a964be41ca883d107e211429388050f1248f48449359050a3ea47258f5504e241823fac7f503b6) (ReplayFast.packedGroup 6 0x3241a580fd031a07746cd8e03109216ba0eec0c9069603f427b818d067e1e3c0ec81dd2366147c2a587af00ae098439c8a6b0d5e159441e883f1086149c40287e521d24ba41408285166a12b4830828b048609c432f86c3058234340a58e4884c316bc906894483bb36642d791b314a1063604a83a303de00fc0f040fd8696032407e826103ba2d1c45b9087081210fc2fe898f044a4c741988a97031a484c308820b1e19077607e8bc903b20d2c0648af10aa6366c67f8f6d0d5e301407381dc8b5f276c05389268aa72bc42f18c05225611b45b0426181fa2f240ec80c915e209845ad86111b36380c67f80db1249098607e8bc903b20d2c1308f0d1b36380c67f80db041a249a130c0fd01922bc45e481d90696178c5378c0503bb25a4895846c834308346b540fd819203f404881ef0b3e204c5a38409116d03f61a580c903ba3ecc7868e030a96083406b87bb100a02dc1e080fd03b233fc8448fa326b62d1c7d680e3124d03f605b83c114463c347d9854b1c06035c3dd88050f62083402c808f03423a2c1308b4726b63e8c1a98347007a179c67f931f0ee6113401f824301fa04945ab42619e1a380c1068a9483bb0d2c06484f7067e02dc51183c104c207642d780570e2618442a5851f0ee21abc4a28565107e210c40287e52112154c602814d079a44ac0a782c126b60f742368c57048607748ce8abb1f4d1dc628f8df315d23bcc3b8921f26b60e547b4471381920d2c27b8a2304c207642d78e0120fa0384492426195962804308851f16a601642a5833f0d5e25142b28e0f152220f442185270fca43a46028281050a051477582c1048609847178f108b5f33f4308871289ef08941a5c0c909ee0d2c3c88fb31756366c1118e030b5e076467f80db0c2a212610d91b31f7516be30185af1ed91e461a58bab069646cc06484f706961e440ec82230c061ebc42489bb14a2152c28f87390d5e159441e8527247a0a0414284ad0516197c89e88d9014e24d2424ca6f0c291ebe67e8cb719de340428f80590d5e086c4a247918c061e3e149824d0b5f290c02c8acd0d5e30ac4a2434b89ee088c30180c917922bc40ec834b1e1a33fc6cd8f6d00ae1abc2d78fbb0c5e3eb41ca936323bd16be1078615014e27621a5c4f701922bc45e481d90446178c3c785af069618bc1168f0903fa365a1a5c6030a96147c2b288430fca20fc4028bc906960534160824320c2295c97483931b3a4d5c6b545af8b5e36023c7cca303fa336a2f1c6af241a16be0fe8ef289ef496430180c909ee204c295c04922a913de11180c90a563ecc7868e030a96016410680d70c2a1f0c3fd84f70c5e3eb40718cff03b21e3a27bcfb30a96180c3208fbb26b616542f18fa30e22148c27b452b8446180c064852b0c5e1e440ec81ef01261c4c0bfc5af04ca41f4574817f0d5e0d2c0a68479091604cc36489a68e2733f466d8cb70e2633ba3c8ca0113021e3e1118ae316a514ae05b82230192268429581ef012616ba3b8cf6b034a3d9a2d7c26517a605fc09985ae8a5726843018acb14022b4c28f8059254e13de4a286a71221032606481db14664964517422f843624920e0c789186903260ed80c9179207046cd81df19fe2eac0ed8bc91486036c5dd8924845b0d2c595413181da3eb2064c1df038233fc0ed8e8b005e3db40649155016e012c02383c11f463914298825f03621ebc3da852710160d7c1c78fad175631ec78692731f7503260e08e0303be33fc02b81db1d1600bc7b680b714460f0429586030f1e3c343b8820d067e08b42a7822f1f5a17b44cf8531019204c2117c0e3124908b6786820d011e3a2c0d08b411f7617b491b8595133e1eec3e183530a6208bc3b984f70876068c1168243184e2cc47a7478f8b4602541d18fbb220e012c91b8e451f461eec12f853125311dc629585738c060892295c1c11c06077c67f852b04464964786820d01c2249a295c1c11c063db40ef8cff0a5618f431585728c2b247c00b88fe8c0f16b46cb80db1bfd16b607480e31a5114ae070834b12810f366ff820d1e1107060ed83cd1792070430391b3232507060ed8bc9135e46cc0e0424d9cea080c6c041c183b6077c4be80571792464c0e08a3f0a56212427f85070f1e0934602455381da2582295c1db13862a521e6c1db0a56185430383cd175614d65468c7b16710f360ed81df0a56181c60b85ad0b6626bc3c881ab0b4602545a080751d1a3dbc2f683cd005e02dc8838fa507ba391c0a5825f253e1ed4405835f0ee20e247e0843f0a6a10642a99003216240643d0870b16d51e460ed81df0a56181c60b85ad0b6618544d78b53151a17b44cf8b390a9e089419f80c9152604c65388287026229b439f88e520e22a6a064c031144622ac5ae8a0d00ae0534070806f0f061e143c8880506be0e2421f83f501920034009804716ae219492b8a9111e1032605b83dd0162022404980c91586483c89f4c17956e168c680452b935e22ac511852b22aa02440238c1698f710242cf4c1780262194602452b98f617b44d781df03b614ac60b85a3141a03844b0452b999233bc55b8cf9196e14ac2d18095007a3404883843b04be32fa63dc1df03b631ec02b8c8522aa012c0238bab07872d4c546899f16ae0e3c1e18f4126b132160ed81df135e31ec60b85a3151a283463ec0e312c1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19d454a86e39866299233ac60b0c1e2f54220858d0a6918265d88a650c12182c2ed89670cdf039c4e981df1d8e083c78546099762181e61b8a648af71b8c458408f803200040478607016e18241ef8001044a181c2bb80b707ce0f4c048866f0afe17242cc858d03be0d4402f857b2586402c06a84ef02464dec47089d3188a0534479466f9666190e30880fc8c0f20d45d888e10c0e103a047c019000226845d8857f011e0f7c2d3408f803226845d88001016e0f94960808f0c8622c4492862b084e10bc2c68a848c8726845d880010c2216f4321862b0cde1b0a321c9a1176201d445985828c8326845ef408f9ca23b147438f091f5e37fc7cf8f690a9a165491b8059011e0d4c01e85310f7610ec41787730486091c32180ef0f5a3d32315c6170c1e3ed2265c1bb0e462eb205dc56f0b4e12e426580ba8c23198c2c045a78b96166c2b744ad81ca12b21b5d05f0d3a1a8407ec8ab200202da05ac37707ca012c85480b48033000411186330c6e2ccc2d38bd50b7e006400086370b4e2f5411180fd0002088c2d3863717aa16fc599836a8b7f178c07eca6501fa03ac631436b93ae22cc2dc85bf20b245041b545e39222210445981d68b4f169c2f180010c6602dc304c1e10c724aec98d45a78bc6000431b82230b4e238451c88d90c0f03b49a889d28bc7000431b8b330c66088c4d085a70bc6006634b81e10afe1b2400c887e8bc726840008a3913ad169e48888410b864c4c0eb45a1a1ae417a2bfc53b1ae914d67448d9903ea3c2a27bce831e0a07d46c944ad81d634a221cc96712c21cec4b2440fa37e258a0ccca39000103f6075893e800300040e780fd0f9505fe18e8b2481fb000407e817f033215641198cc0849b48346cc4199800203f40ea88b71756000407e817f24b2074c0cc41eb8c0e2c020bfc0fd2366180c00081d303aa073c0bf8e8b1f663db467f8fbb005e2b342a486af0aca20fc3d8931f0486309c123825f1e9e218c722417f81fa2eac00080fd03d61bb40ea822303a6073c2078a43052609344be86af087242fc537817f09e910e649d801714de250a207d25901f90dce5e38a3a83d703f400087eb000203f428381ea833329bc4b040fd800219d407e8001016e0f041b981d319fe07540e78b531f661abc0cc8e0322de45545a3804b046a3e8a0ccc0fd00020dcc0cc822503aa3ecc0e7834b0ab207345a986af067e0a040e98cff016e0f045118055081e4d6c7d190890726202440687e50f160aec15f9359048605143e78b56881f2d1c63e8fac86e702dc1e080fd1e1a00047dd81d5039e074c7d988b716a633fc2a48acd0d5e10e42b2935b009620f47d69155106e15fc70141998002073c11180fd033200041b985d303a618bc60b8fad045a2d4a1b9c603016e0f04320935b03a610e467f40fd8002073c000837303a6174c0cc80fd044602dc60b8a1f078218445a986af046a267c9ad804b081e4554500440f943e184463e898086e700040e78001033203f4111837303a62ada1b9c0b7078222dc21c935b009645541b940fd844a000425681d30ab2174c0cc81a90c5e13dc0488afb039e02c420785f1016e012c29a8a1f01fa2ae42a9c5d521e21cf227bc4ad0c5e00040e78a0116a62b8c4c044ad833222dc43c8199116e000432081cf03a602dc9ad8ab7078210e21e1c92712b6177c4b54373967228044c092c101c649221a5c00b0b4d0c0e631893e83330754000c19900023b3c7df83031f720d2c78983730c0a0f0a1b9c3731b42088c1018e9103b22eac6d08d051c12036c493821b078746cc7e143738a3e168c05b83a31f860f04025803f0f450d2e767834b0c0a3f0c25681fd1b410d2e28f81f703fa3a446d081d900920dcc8aa921f1c110c0e0008ecf1f7e076c74881f71e2621ac7df85a3016e2c7c7e18bab1c12086c304419980023efc1e18da10332076461e419980020f0c6d08ecf06963ee47df84f706063efc7b98037002e16c40b48e4b18ae0664361825116510c0e7b98d05006e07f478980a7015a20c47d8890b0f5618bc181861489ef000462583c380020d2c7df83c303b200fc1d18e7087873ee428f8ecf03c201248aa8e0906e60f0c3028fc3095b1f7405b43c38a96487c2b38f13107a168c29392371f850dce6829317072a4d6c7d8434b80023efc0ed8e9110d615cc0008ecf03be341402b834b1c1221e404881df1a0a076c7df863d22aa441c5d5804b07850d2e0008ecf1f7e21e431e862b1f6219547e14261812a07ba0bfc017127d03f65e787fe81931cb42d490748003032407e8ec90de63b1c000822302fe35544e081d919a23af435780e71d7a33444b486c318ae388c0a588fb031b0554245846c82ff000411180c901fa3b1c3798ec9031a02dc4ba83c103b201240f78cd11d7a455401080930d5e05fc4d6935b1d8608d61c99349211105fe6ec8ec7181a249c4b48b6d13423b0c60e83e30b41000607e8ec901923b1c28f86f302fe27046aa81d903fa334475e8ea90d5e05340008dd90bfe3b2c11a8565107e210c40287e525d23b0c830824312a50006015808b01b62db4761906100a21514121911500021e143c383890efa1f941b982c10782005c057417fa4b2032407e8ec912ea076402481ef19a24554049817e83bb3c2490b8d9681fb032407e81dd236622da0eec0fd1756) (ReplayFast.packedGroup 6 0xa3e4d182af159d068659080b5802e286204ec61715722cda02fc05f000202740ac80190b2e172428193610a0a1fcc29f85eb0b460b540f083511876172429f815906620cbc9388b4b240a41f4574828f0d5e2afc562409d80be000400c85970b9a17ac2e4936102b213f428185050a7e13ec3f983b718760dac04e80b50826260c39140b580be000400c85970b920b5429f81590a064d8428287f309121f345a59205051e2f8204ec4090de5017e00082d5240e1c5c98e86d509da100404e805f03c249c405b84e302462b0c4168ff50a19017e05a809d00020b54903871700321cac98e86d509da165c0ef854f209613ec94084e307be404c3848fe90122498c7b1845b213a017c03d879b21ba465491881e519b63c2407688f8816b000416a809d016a1004903871700321cac83886e1067e1c443538a470c2215fc91391250fb20f7c11d81a103c2306438989b51c82048c5748a9120fa2a7498f87b310720f343a641a185aa4c74000809d003215fc89283df1fd2119a04ec40100020b549038717263a1b542768019030e132c295836f03c20684843926b17aa027404c871509a2258c381825083430b5490384010002006438b852b09960dbc0c38123034241f42aac6af12c50dbe2a7904b09f64a041db843120260df41b783c88a57100416a920700021c5c0c380190e5641c498e86d5148e18442bf912509c61f64384823b0ce2350429581df183226d45f88a9d154114ae27184cb0daa13b40f0854f0d7a13ec434852b22464ce491d8f6301322182295c23b1a8229bc82d440180020b549038717263a1b5400c81a70a7e07640ed912509c61c2462b814f080247641ef85bf0cd63fa42f980d502462ba492e907c88030b5436a8019000214fc89284e30e12315c0ed81d9034e1c5c98e8597072e14ac200912301aa17d40dc4401829e29bc484892515ea1002295c019000214fc89284e305aa481c1cb81d90daa1c2462b814f03b6069c38b872b263a291c3089171087e03540f58c05124a41f41e6c617079a3b12286ca2302cd119e2a786430bd50b5600c84670002165c37685f90aaa143428585fd081a43443b792770c460b543f98a470b921a0438186710ce61c4c1e4852b221a01140f047138b7e078401f8b4c8ddb0b5423380010032165c31185fd0bf249dc3b78bfb0a1a155c2aa87130fe6291c23686c90b921a04338867308f20edc871841307be1bb40ec8a6f0e260b542338001003249dc2cb85c90bf214345fd876f0fe619c42aa8a470c4611b433986c908f2438c3768c5703b248c447c46ed8b2e17e434085fd0aae0edc20983df0ede188c0f08187136a1ce40d08123061613dc11d8d41050629b20d0c6ed03411ce65f8892503422a440fa924c8e27119c112452ba0c20f2489242d588ce000400c85970c4617f42fc8bb1081e155c34082d521a21c4c0ec852b0e2a1cc66cb80e719f51c4e00c84670002188c2fe8bb1081e165c2fc85570d020b5486889830e264d44391cbd50e2b03ac6cc861718511c4e00c80010c46078216ac3b708260f7c16a86f383421c5c376ca9103ea03746f141a19aaa34a438b81a08dc73eac67d83931f3d1a861ef91270a7a449233accdb03ea332227ccd551b32328c1a38d9488cf0004314801886af0d5c1ac8466880f15fc2e442d583b229ba00cc0010e2e0062047c0171629006600c81d9011e000400c82d5003213e433a8407011e1a84361857b18ae274c532923101ce053c47c46a1803201242bd9155134119d6203808f0002006429f81a709f216fc85d86c30c7206e4331800b001a004c02886ed221616f42cd84410822251c0698fab1f5e07ac30583c2880f088c203460981224442203c08f0032000416a84068b7f42ec8ec44f983b60062234c0170e86287216ac53f09da230c89a91330976133c17986330c6e2ccc16a4407803200040ec808f03b61b0c62b840708d218dc4eb89d311c248c4076914911f1101e047801903b61b0c000853f034e19cc5d080130e2a16e4112436b969e2582047c01909f20dac0ed8225000207642df8609118613b429f81a706a20cc406a8f8f247621fc33a83b70d42101c1ed808f21920fea350c4111c3e0e0c8b4467583b214fc2e685cb0daa417c2cd879f090e387c1d784408c1318242078d9d01ce34022dfc01909f20dac00081d90a7e069c03a89a1124a30ec5d881eb20be02ec2de907486d700640249155000213e403a89a117620dac61d44f98032000431b84f90446178c2df88e08cdf24fc00b893a89f318dc0ec80490446178c4d088e113a6024459580ed233613e2320c02302cd181e00b88ce811f41d43fa4019800200640478675044e19043798c3b14ca181c305866f169d181e3038c3a8c83190433a8713044e023c958801900024c74398905f24763d8c7c7848b0d3a1a8412090011a82048c371860f17aa11047a1919503ca465c75482851de51c4e00c82248ceb023c00c80010cea44d4379d1330afe16642e4467580320004112808f0c82024405b83d307be4bc4198931d138e30ea320c0190c820892047c0190002023c11386090cea1bcc53287130c16176c47487230cde10e2391c57f0c2216f4376850b12591c4e00c8001011e089c30486750c0e1bce2bf88b50af618442de88b30ddb1fcc2c187148ceb006404782270c12)) (q (ReplayFast.packedGroup 6 0x6e111801a806f255415c401b80323b3c68280370002006c4c181d71f7207ac7e19077045a368405385af044208be3068fb0845b0064000882b016d088600c8d05006e000425880ad262e0f5c49141eb8032341400d81d71f72000401b801703d63ec405d83c11ee60784076814d04ea4bf48a68da10f0e3ea40b487e520c2392c1218c5704a20b020f5d0d1210e102498e8b1b09f5075e00c800113063c4c767805718d6076c7b98e9103ae3f0c83b924303ea1f046d08789012202dc88383e507be392c7d48fb1071e4d620ebc53326be17ac2a7862309c64c7436a84fb10d23e3c864401b80323b3c68280011c12006c7d880e3124a083411040bb80323ec4682800126be02dc29e8da11f520eb41e2401b803600647048ecf1a0a00040eb8fb9045a3f0c10d81eb01761732116c0191a0a3b3c00d81d71f723824000840107820f5c38b8fa908b63c4a0ebc0191c12015c000853303b63dcc748802f013a3f0c2d3821b24860f7c1eb87bb0f8236847d487b10f12036c29881b1125201ba04ec53326be153c95c84fa803700647048ecf1a0a006c7d880e3013a3ee457383951291027600c8e0918d6000404e857706ae15fc2cb935f0c4617ac27d86d5263a0dbc2c18869003e190200dc0010afe00647b98e091d9e341400d8fb903c21b0c62b8e4b0296075c7e185a7043607ae1e083d715fd075e00c8fb91a0a00049af86a107820f5c6d08fa901b6453200dc0191ee6015c00081db0b1a3a44220936707b60f5c6d08fa901b614c492b8e4b003602761178fc2803715dc2cb86230bd60e5c2c187d9244e2b5a00cc01903a600040f586290c6e2ccc11a81d70036006403081a9013a17542d0846724c6411c0e684fd0aba0a9204ec1eb0032000431b823503ae027400d898303aa15fc31c822d054b18dc3148afb257643f42e7423583d6000431b81d7013a006c4c18a39045b190c0c3822d17a907ae11281d78446075c19f809d0032006c030800103d6193458d81cd25620cbc35185970c4e4d842fd840d0e5e12ec5418091220e09fc03241eb82b217344c181d500c21a9c361857f0c7221bc9b08507039a0a0434d86c9093a1a2c12182a50782190c29a8227030e182c2a482bb046a1fa441984f10aca0e542928bd507ae3a120ebc223013a006c00089830032075403081eb20e201740eb82d525e6498a16ac1870a6a089c357860b16c1075e838805d130607548b1869b0afe18e40eb8441016e172c5ea859b0822251a0f5c019013a006c000898303aa018489c81cd0aba156c340905f03ae2ec420781eb054b4aec57d41eb8782190c0c38535044e1abc3058b6f046a177c5a8868d07ae039c6ca41d789c6075403086c90d8611c437d8985102e034c346861d06a102760e7801880eb165c2ac85f9065e44e2033caef0dc501762cb8b2c803700640e9801b003200040ea806700ea027430186370446178c46c81eb07861f1c4f3805d0d5e155204ec07500ce00640e781d50036000461d864d06d61d2495885cd06e6279c53d805d013a1abc0eb407580ce01d400c81d5035200042bf82d504460c0c8999137099e0a9419a430385aa088c00086370032075431c80670036275c2a983030f8e37c44f38a7b07261bb2181c2d5000218dc0f5822306050b5600c80010afe019c03a801b03520b5494785f485ab1a9c0338019039e075400d80010af610e42e6810d13ce29ec04e81d787be1bcc389409d878207ac1eb841680cf00640ea801b0002165c2ac862909f617e40eb8c3b06d61d242e485cd046614f41db901305aa4d9c0339275065e0f0c04e8f091bfe08447c943c39c0233f40718faa85ab000400d86290e72075e00085970c52006c2034199802e2f6a00dc2d503320b5400d80190352000431b81d7044607ac33742d5803600640d4800105aa075411283c300ea1cac2d1907120be156c34e81cd200212fa2d1c7c71762279c53d805d0d5e1bcc2aac713016d0f0e11285970ab217ec2fc9071106a02dc57590d885ab006c16a8019039e075453783c2882f01744f382270dda1abc305823487870f0c00d8019124a103c98e907120be0dcc02e8a7b225649721e1c01b0002165c87181870a6a29bc2aa401b8002006c2e180b70002006400d85890352428c2dc85c30c52073c898863700ea1cc40f591590e2e2f545778948803708942d186a7003200042bf87230d8618e4331867106ee006c68583570b7e44d420b83c3078218ac7cf8cfb0e2a3eaa1e1c94719f637fc7d58faf0de603841e145bf8352165c2ac84fb0be617e22d1c019000207540e7801b03d62b9c086853517aa190c30b894a8037006c4c7910b17f60f5c2df80ba803718e40d48441087e16f41e584190ab217e42d190a1065e006a39cca6f06d51cc62bf9059205d168646c85a10cdd1cae1ef80ba8e47075400c462b8c562bbc59b47158de608d21a6c34d142d1c4e1e083e5046a1bb2379c62b0c163eba376cfa51bfa1af610a8f068ceb378c0fa8dd08c8719d46514607802e1d022fac57f0f41006e00d90d88b7f06a42cb855924ee1dbc28d45838c22160c2d1cd130d85017e2108b148033006402f8629000114ae30388a480bf017c11244678e6203ac611445b841a0d1a200d35f0a7e07821e6c563161d0dbe25c8703082611d485942d594de258449f874b12c5) (ReplayFast.packedGroup 6 0x15541aa85110042142c2818143044622d40f685f90af6009425992270b8e11042c6912703b2075a012c55500260094281811f03a206e42be8503044614442e481d10a2200840f68013016207642aa8025023e050c11188b511d6232418e81e524260d3c00d82e3028e22620e8c1430446144428585f9004207b445a85550a0607442e481d783ae23aa0e8c5550026009408f81270286088c2c1850b004202c40e88e7d0e79075e00980210162075c2ed8c048287145428c8503028617a425583312711050e06886970aaa13ac22380250042095c98e86d520e2059c7f491832622050a12bc7590d2e155412b91bb0275095e3ac802103d2004c05885110a06172439d81d90d2e076c0008a4706aa306c12b9127092a46b212bc5110a2a14642858503125a095c17288ec8aab22e439f8bd1094a03442758baf002644a47fb85550ab51cfe47388b90446229c5e785110a06172417d889711be029c2d88d9a8e7b225c45388bd014e4b9239dc511004207b45e447399eca39dc0f98ef4818f05d4063472f826e264446b82a084cf39dc1338f7c819f1d742e18c3881333a3c04c8ea303f6399a04cc1f304023cda043cdf31c021ab47034063810e026403180ce8e572c4c00b8a0885bf2abc16f8af28e530b1c20f472385ea0b7417489f48de707ec6e7456d8ada34841028dd28adb08040ff8d2c83a30cb484b813f09de1d7c2b681d1266a184452487ad0de6007401281631446344c0f48bc90e060fea10fc5db03ca443c18e821e866b12545ea4275828e330c0fd9230838f0c74782412d827e0cb409690e5206633840c284cd06d20d445d582230eca1a8c0cb9341038e073c19a900504ea2f22352c4df2529185e356890c8be7185c2f989e489af137c9aa431b86360b9c26b466d8db619b224ac6a5129212544b0423ba5fe41a411d47159cf2124412d82451c2d030646880c10186272a389cdf51bde0a146ed40bf817e2a2a19dc40f0b46062c19d46418c822c1a379c75f0d860754522431b92f2267418d898c8de341a490246279212189c49b46ed8316285a371cf6324761d3a352cb2f166e10ac5a246a186461ff232ec65d14351a7612a9049052119de33b86c88d2b324c63b844f17d119c603e921a826b01e409a466f91ee259a26bc9ed143a135c4fb432584fe03d413d418f831e064a18cc32506320c7453642cf859e29041678a7706422b222fac3250bea0c6453b4663989a49bc531465d93de2982326c47510f919068d08b0a86370b7c0c9431780323ee2167c2cf146e0c6c53642cf862e0b3a31cd31d027518ae00c8f548c4f064c16f892e8c3b17cc18e89ce8c2f17cc4e7831d13e517d619183248be717cc18a832313f917ce4e8831913b9178e50d8a170e76287217ccb050e8a2c1a173c19305ce2c2416f8ac085cf0be41738aaa8b9f03ac0728d308b7f27642ed8a168b5f30b44de45a7985a25ea0c9c01900ed063e4de82f91319041617c8104827704ec0c9818f12f10d361a689b8827704ec4e645a39432287439f8a168b43286450d8745142d0cee52f833b14c5160e91d8bfa852b1d6c14a457d8ce64ccc0ed827e8087010c020827e873b1f9415c4385873a0e1485c457b8a1614442fc8b328aef1db400d455d835a069c13d455b804a0d5491381248ab305ac0b68d3c8aab39b4339869503b248121cec445073908f63ea823c8aa70bd400c4551897a417214ec01705f60b8c57b4237846e0a72286cd910d5a373227ec2511ee513c61718018856f0bec00c428f856e0a3a26cc60d0fd912fe049850c881b036c3d24407881a40aa1abc47d080d04e61ab81388923096454e445f8a3e1e7222dc73b10e1114622f89f888730f9437844338ebe1542182c2430609105e00e883a88234b0c20a440d978610ca204c75d0af9101e23886c8810f120404344018e5244b21ffc15f05c629f200cc73700310ff627180a10e2e438c0f49259013e0fc427f800d15be0dd21e2c99914310f0e4ce885113ed0e3e09991fa86e713142f7436f959e005c4f6415393da054c51b436b9dea053466e4369826609a4883814e866b0344069806105a90cbe5d588db03d10c0e5b489f685ab425c91282a083d73d0c0f542a58cf212744464257a0aa2f34465411981f6046412b812684eb1024541406b89fa46ba016c02d00d508d626c835d092219748c68450846726dc50a41eb9272005c48241d783ae07aa117c6d3184908b621383fc84430da41ff421589aa1f42108c4d524f9075e0eb81f703ea371a086c10d1a5e03a470841eb9e6635dc1018e6483af3a7c0fe8d4c821b038c06d8dbc817703b47d8407584860b0200dc2250003088c00d80191a0a07547dc80bb021a00047e1822d0d49000600c80010b2e189c89c805d00ea3ec483886a301d24d842e4872f1b420194048910722c9043600c80010176260c789801b039e3a440ea8fb9021a3f0c116826e821b02ec00c801b1ee607547dc8d050002165c313913900ba3ec4838839526c2172436182510a7a0eb44a640bb803234140008e090176038c06d8fb1106a368205dc0191c12006c0e78e9103aa3ee400080bb1f86075c0868f1283af006410a81d7045e249a05dc0191c12006c0ea81cf1d2200042cb855900ba17ec1198f1303ae02ec4928aeb042207341978f9c83af0064000883504dd))) (q (q (ReplayFast.packedGroup 6 0x141e27f85068cc715743ee4575848615d22fac2810be90bde1408662845300c4114424985ea0bda016c2490059182602486088abb1574008466da34a004216ac13705a90276314809c825719b409544178896105a18fc31f023121861f48859809602c2428c01705f60bd455948498c6a2f22421c987037d0416121810490832954508483b996e07ec65a406980d2009a41ccebf1f0e0d1c7c0483199e607ec66c482f96a620bc72c82011df920be0f981fb1cf507de99d81bb18c207dc5f947eb898e13143f5898918bd20ae018826c902f2dc45b984d08fd7320463f84d08dbf2b1c13242b38e461fac17182d713c10aa615982a9159d193e32786de90270e4c1c68cf0901f01848f145f7802e2c622a7c54f11de17da404c3db1a2d1ffe49f842d885a04623facb15084e24fa3f9c0ed229904460888026842b135481082148fdb135468347eb93be005c55445d78a3e175a1a6cfff255e280a14ec29d06991f7e0ec801a88d314fc3bf42df823211a450184f115e5064e00b82df0325141e28383b90e991eb600b8b22833306643ef82b716450d361a689f505ca2812376c2fb091f0b8c584434d85e20b5c4fd431d803231aa136c523071a152495b42298a460e4c5bd416380323dca08cca17180a057c5b1816314ba0adc08c41c78992130c2678093172642b40a7415f90f22c1450b82e309e2057c11481c7069a4c74091832d16ca28d457241c7960a21e450b84f104520b8c9038b65069a2a5446981e5038d08a650b81190f5904b609681638dda2582096c737142e297408cc13310f22c14171811916ca2a54540831d03ca12ac782411990f22c141718961014e237427790571bbe0cc49038b61099e05940b1812d16c62b9426e869102322af411c82a9045209b443a8d7b16aa123c408411982321e3a3f4ca75004d1f763cd86c68fab2d9c1728b068b47168c17a8c82847f255c11f89668fa3341467481f919651f3e6598db71aca0d1c6e245a78b4e00023e6cb0705c628623e5cf6d0d5a3eca117c9b9137e25e44ce822f13151ebe14c83f304e234523d6cc2f12c11eae7e88f1903f63e523d2c047007e1e8e0a7813a870b00647df401380260e123d0c01323d50b5600982d4871f004c1c742218026088207ec01301f91cc600987308193004c0644141802605023cec01314510bae00982ea819b004c0664433802610ca2e0c0130b81102600984088f37004c82c479180261fca3c7c01310c91dce009889c8e0b004c38240d9802603623b8c01321dd1ad600986b4890b004c2424571802615c233ec0130cf91d3e00990848e9b004c889474b8026405a2bcc0130af11d2600990de8ccf004c33347458026219a3a1c01320851d0600988588227004c089473f802641d239ec01320a91cee00990008a37004c28d40278026009a137c26f1e2635e40ff8e668d672bbc67d46a1808607644118c468d3b33fc2f4c14d1ed9171e17d81928a0b141494541cb8e6e072c00d45a78b460b8c32045a18b46160e27886408afb15f474e81f31e5915f610081fb1cc115ee17d8b3a84ab09544d8455b9f5608146dc41cb8b420b8c0e5425584aa08041028d468aab27b41718ac88a332c5c00c40218486008217bc2f705d2281228bc201040a350a133c2430d390966460826704ba096474b45159c7624fa289c4a50d8d120e23e848310591446298803d071a458498f450b961e005c5034503872a147c5bd44b3a32a0b748c8444385c60b942d343b3869e0064146826f0e2e452a151c34f05450be673281ff1aed0a8e151826f85f207cc13742f99d2207e46a7428d851a3a446a782051d450a36407820105190a8e1a78d791cce07fc8a5428d83fe372a12ace9903fe36ea0a4c149029a3262123c9331201031e2a580c683970be458441ad843e27620d4c1a9169206b42108b44835b25840d4c4430352109c4a841a988862cfa008c0110a55058635181a9035a0ccc09f82a281a318dc5e440238e2a2ad2008c8bb01a206ac0d6824704aa144c0d3850500320044259850302c239ac0fb83b31ddd004600981ad0a2e144c0d380230022007c0d485050a1623040e588bf05060a32123c0d111760d3c123825585ee0bd445440d19176095406882dd069e091a068c255117606ac0d381ad069e091c28880d104b2091473945118aa62282123c1a7035a00647488f55048e24c212ac255118d142e0d581ad03523d2c7758eb9041622ba12ac8bb0356069c0d682dd0966140c73581f71dde00640b086fd04a9140e25988bb05ba069c16488c0896722ec16e81ab034e06b47758e5b048e3bca255c0192295111e34986a0872f004c0d5917c86b300647ce4355955e095e00b89e283a307444f141d783fe39820e8c1430325062603b814385c62aaa068ce81126207cc78140258b424c742d140138026229a010c2f500ed004e01080130e7e138445c839711d61a3c0a188c907fe22d2010c02511c5004e45380d111ce0bec01288e30d6614542818683002600840588897014e367a068c143004a03441aa801306b200842858503117202c44538897014e06247fe83c9119210c41718bdd0b1e36620c4c0a70a22140c46a88c905c636843b088df0b9606220a1c8a709e22322012c0250aaa050c44d80171131050e0128143111e005c4484143832a00940cd88a2804b) (ReplayFast.packedGroup 6 0x1efc40287e521120ae415f82430d5a41846da4005829a031c1e081cf01720d3c0028d6d1aee354410c901b068e1efc3e08d6f0fca1e241eb92fd06d500160a680c70782073c1a7833f034600146aa8d9300ae083c332828708b21efc121839c800b031c0e7834f000a1d7c37e83f31aae358c16282130d5a29e21f9c14d07820cfc107901b068e1efc3e087e50f124bf41b583d71b4636d4143825d0571068e19f8d611b56015c332828704161efc1a387e51b660ae41219060800b1de42c88159029a0f041f98d57058a084c0028d5907ae356c076860d124d00161c990890062200c40687c50f16068c002807287e705341e0833f041e406c1a387bf0f821f943c492fd06d60f5c6d1828705720afc121825b04ba1a9c93291e71a750dae19f8daf1b4a4184143824305710c36105834684fb183441540639212109c50740138026018a08ec375218e047a063c0c70b9a1d7c8db853f224a1bf40e781d903b602e41a7811d023209f414c814f08a20134932832125421ebc5ec92c7092a3b147a68f9314d23c2214cc0b7061a0dac3568cfd053236621b5c0b7121a3d6c6b5430d816e340c6cf8299829a23d213ec0b71d7a3dac6778ef31ede360448680e70ac619420adcf9b061a3d9208ec0c70b9a1d7c37e81db01720d3c08e80b702b607e46c18dad1b4e1ab43e6415b816e35b478f8f190c2e3bd208ec0c70b9a1d548db81cf03b202e41a78737023a13940ad85f305c6145a0adc1a705320fcc3ce8321028e08ba08ec1f9058a0d3c0ec80c70b9a02dc3aa853f224a073c0ed81a702320f0c0a78451009a4994950810f0f5e2f6459392c7092a1d2c3d083271b79031e0e781d903b602e41a7811d04ea315c02680c702b607ec102836b119a0cfc0a68ce719c6327c667825d0d5a447414382bb196a1f84293934282b7056c77981fd19e9056e0a68cdb03fa02dc65140c7848e1a74063815b029a3472123cf79029a34220adc33f018e05340ad8ce504163352063cebf1dfa33cc7c381f91b1644740638df682b7053412e8d1919aa1ab4143854b108504760ec80b9023a053c0ad82470a7209f2123c15b03b204740a780b9048e0a2c13ec34f0e6e09f43aa822e84fb23d405b87d710ca3bbc69c816b12e5091e0d9815b03b204740a781a704fa0d3c39b813b23a21d2c3d082470481056e0ec811d029e073c39b813b032e08ba063c0e1018d04760e781d9069e01340ad829907e609c407a914f0239056e62b81cf03b202e41a790cb0a0e481c3ac813d1dde056c4ce8b09160e195c32c8b03118a2aaa283c34f017201340d385070e96447490983190a2f17d45644507859e0d3c05c80b724250c8613887bc848f319411740b9869e02e446981cf07e607648a7813a8173076428380b918e6073c1a788d30a2e091c1908d811aaa364c44c82870b662b6a190cc330b660d3c4a880a701ce27544f589c9064233da123ccff1b363b247cb8f6d01ce0a1c12345178d0a17fc1a788d303b2141c05c8c73039e145c102888b1aae348c64e889902ea03842d9891491170d3c0e7850718e602e40ec88d30d0a17fc28b820503b2076c1a78899027616cc0a7912b15b6315c28983c511360a1c4458dac9137360c6508d27042e05d407089128a2f226c4508d8b1ef237dc0b68517113922864508cad1b5234b4143821701c2246a450c16d0a2e242244dcd5f02da2282342c34f11a607640ed8507017231cc0e788990d0a04ec0a7912b18ae144c1e288a7115e22a444d48af9b821ab46e448a982da242405580e713aa346c10c8d08914f3e1c6798d8b1d7e3de47c4856301ce08642584685869e073c28380b903b6226446981d9040a16cc45388a9027608140a7912b18ae144c56d8285050e35f46d68da71b5609c412e8684915336243028d8c914f35743028d608a0f46cc1a781d903b6069c87185a503d22964469809f062604ec0a785212256315c28387350a261d92452c41b0352404424a45d9884e17644b348a383b20eb2450ced11bba037444ec17511f904b609685b10cb9226e76f86ad1dc101a623f847b089601a244cc12d18091f763ee8a708de7379c50082010de5225e546889703f6080472f48979e4e07cc74c4891998a07ec66646f38de6379a447cdbb03f23c9a33ac67510d521a60728175122d0bce05b80b107ce024c7fa86f905e514d629a8d73040a3cb229ac1fb03f237020ebc53503ae07e4434487f9cb235a40ff8ef290fb3ccc7dd81f31d3d21e66e38fbb03fe3a7a438cc61177207fc5fc486b9a4a34840f98d2890d307cc6a448678b9a166c169853b0b9515f62be8aca8a2f03740738cba8a1b14346e18d890d563712286c50d0d52363a097c12f051a0a4c35785171b1607fc73d412f851a0a4c90686af025d13f66b481f31a85094627e82511ed61aa47b848658b9a02dc47a87d71b35218e05085a515c207a240dcb1b2501095e12b89e083af075c6b9456d8ada290a3eec7dd03f607cc74947dd9cba080478d4295852a1a7e8fe892e8ae300fc023814e895713c45554295852a0d5455289e30ae2299c5f8813315562a047ae84f105c612ac790457186aa1d6c3b08570852b0d5414a81d08ae3278c2e38ac088b341840ec81db039e13e2186c6ad1f2908861de8445093646e4186869f044215c422c41c590360712136c60d04d9)) (q (ReplayFast.packedGroup 6 0xdc7b68f651d7a07f41058d81034a406c7b387c307b220cc97c8f68806f001405c803b069e031c1e08007039e07640ed814d006e3b240fe8d55009202bc761914d01c245546ec40af839e001476480b9069e031c1e0800707b2035c7624037829a0f0419f805702d202bc8308243006e484c7cb83d902b63e4a057c33f1f463e440fe8287041600dc33284f904861efc4e287e51f4e1ab415f403b869e02e406383c1000a001c0e7833f00763bcc7548f05029a015c01b866504861eec830880521123c1a01dc00501720d3c06383c1000e073c01d8efd1d4e08146b480af01ae3be2057cef507b23bdc0d28d3f042e3bfc63d8de08077001405c834f018e0f04003814d015e015c01d92131e36056c78b83d91e2a05a61c9908900624d320add2f923924bf2057c005017205341a780c70782001c0e78eb1040a35440578eab07b23ab406bc613113102be1c99089229a202c07680e1108a3ab46eb845f18f63aca01dc33f0a96015c143923d006e1eec121825b04ba201483090891c52315c7914007839e07640ed833f0f56001c01d8f0b1d5e3bec29a8049015e00cc10b91551bc902be121825d138a3cba01dc33f00763ecc7b58ec703fa05341438057041636640de803300921eec3df8243100a1f9483081b9138a0afc7d0851d1f6e00c432d836280770cfc0fd85351f0e3b7c1058033048609744e28fea800f346467e81fb19c500160ec81db017214fc002800719fa338c5cc8b9703f2035c6554007800e00140ed80b9069e015c01d80e7005602bc0fc8f6b1f2a0534143820b24b601ba057c02b01ce015c19f8f0b1e323bec0b6814d050e01bc3c187870a4e11bc3f29343033a0ae46f281730486448c8cc403b800a14fc0ed80b9007606ec6b98c3101ad00ee003800503b60d3c19f803b24ca476469b8d891b32369c12d8075841600ca01dc0050a7e076c1a78313036600ec6d38c6f05e500ee0d983130486001c002853f03b60cfc10580331b12313c179403380ae053414382b912aa06f2003c0050a7e073c0ed80b91d8e3abc6078c1103f2035c6ae40058a7e073c0ec80b9000a001c5bb8cd1199e2de40fc80d71939001e03a80050a7e076405c834f007606ec66e8b7d000e035c64f4007850e336c19f816d015e090c0038c5704e2339c66b86ad05860a241184007850e051c65e8037057200cc0038796815f336c932814f028e32f412d896e8077152c03a800503b20d3c01d81f919ee0a1c10581bf0f7e1f94044824324ca053c9188cbf02d225b2044c33f05720aec91886ad18ae340a01dc075000a14fc06381d9069e022401d8b83170a035c65140898a960cfc83083e504863294143820b037e1efc3f282b90576052435680ae807701d4002853f018e07640d7834f00760224665838d171a329c5c580d68113152c19f83df194a0a1c162820b037e1efc3e187e50ff21fec19583290e2205cc0ba8c9722460354868919907ea32bc12190090ac60aea01dc54b00ea001406383c103b20d3c04483df194a0a1c10581bf0f761f0c4028833194e148c1af856900761ab464c80af98ae32c2044c0050a7e07640ed834f075a02246528b871712035a044c2c5041629ca03ac0050a7e076405c8b8119de33645bf81f901ae3282002c0c7078202e41a7800500ea022407380af1de605b40ad8ef7072642247a088ac82b73bd402b854b067e0f5c8308ef904860e548ef84b10f061e1469f85270fee3bfc0e18469062a1b8417e40af878207e47b2820b068e12c47b3839507ae3da2044c075000a031c0ec81db069e056c04480af1b01056e002853f017206ec60f8d6901af012417940af878202246c182c504160d1c6c283d71b0e0236076891c81130f041ef83e523b20eb4189808d011203b47bf830d1ee902361ca88131efd0226024853f1242082c62482f280eb001429f81cf0172394c75e8ea71812301c0d981f905e6354a002c0c70782073c05c833f029a035c00280e70056453403a80891d863aa41eb9061011a3b1412192fd0f0a1e1c3be87e5015e0b040b486ad1c46315c766408987820534073914d00560cfc0b681f91d560f5c83083cf1d5a090c97e83950f0a1e1c206877d08de1f946eb80af033a0b0404481730d5a4bc43128eb480eb031c1e0814d01ae0014073914d0056076c05c834f067e152c02b806f0f061e1c29387e50cca070c80d82850346418403a86a70d5a084c0fc820f02b618947cc42139e3e3bb437e86ee83473e440fc8f1481af053406383c1069e0cfc1ef83e523b2090c06b8057006e084c16086a70d5a068a109c7e30fce20143c4908925fa3f1a01bc287006e19920d1c0c707ca0f7c1e0834f034618947e587f31f9d068e06383e507be0f041a781a31f963f3c13e8fd68347476418980490a7e0daa06bd1d90626090c06383e500920f7c0a6853f0782073c19f80d704260b0435386ad03460dae3bd82f284271f8c3f388050f12422497e8ed283473b9476b827d1db5035e06383df07a601242cb84690eaa17f42fc838322aa104a002c14d018e0f040e780b9069e0cfc002859708d218943aa85f90a8e035c6aa8d6304ba1ab416087e30fce20143c4908925fa35641eb8d5a81af053419f81a31b2636b46b6825d0d5a0b043f087e70a4e1e2406b92fd1a5643446d241a380ae0cfc14386650f76) (ReplayFast.packedGroup 6 0x10c2d783c305ca13dc321822f0cde039c0a6816c809f088c002808900262f5421f803700760f5c1ed834f0e6e1d5437e855d009e02bc26b8463008a01041e1811b17e2096416e866f00ee190c117805d80da281a027c34f000a088c01d8089002600dc5ea83cb07b60f5c3af87550df21bf42de85c5009e157421f805d008a0f1404684e50e72021c0eb86ad1b5a3c7c0fa8e96810f13ac1e581df03aa163c2a785210c9a142420c880905aa481202ec75504460014044801317aa10fc01d803700fe2a3c3268087224644bc311805d03c1021e3aa8005069e1cdc099818522f6021c0108b17143a16fc11340878e6e021a027c55d17aa10fc27584a702762ed4022804300a60484027818524461224902876f225d013e264855d02f2467c0f0880f03921d3a021c00b008643e43004045a3a21e843a54013800a022401d803704460d3c20d80130eaa1bf405c80bd0276138c20d811901ae0fac8868045009e053a06bc3b70bfa018c06b841e817b138c403855d23a202f4872878f099a0fac027910c817b02f413f8600817b4854411804f079213341db80d3030502e601b86fd0aba1d5420d80050076088c1a78899015e474405c83c3017a09fc08d874b0f4217f403180d785c60c9c11340bd8aba02e48e884e323ca2fc423c82910302115c26683c88173127c1c740af807600dc37e84e302764264046c0370dfa1d54002834f0e6e139412c80878312278a009c0370446141420d8005011200ec44c808d010e137c05782270c1a075c0ef881b0d7e413c23387590d7241342cc85d906da256426f92c100261a32057cb1b0b2e13ec1db8a82810f088c00280891132023401b80870c4a2ac435c81d70c1a089a043c089069e00141118899011a13dc01b85050836021c0eb81df1036119c3ac84e50ee619bc1e1408d817210bc2bd8a06810f088c00280891132106c1a784f7010e119c075842f03a635ac6aa820b150d021e044834f000a13dc0438223113200dc2828949072a108c2b1864312b2258c4b289090eb2171c272832500861e82043c223000a022444c860d0ac200dc58d803b069e02f405c84f7015e1d6404689630a7a158c043877f1512248205ec0e501d621aa05cc96505f62422057c223006e0564002834f09ee12b42729223240a189a046c127011a12b44b1856312910236306841b015e0fac26683b7030613ec04640af897a060c32e83c50cae0b9417d85cf1205023603183c50cba195c17d8fc081131c5c01b403b806e088c002803b0e2e023201dc223006e17343aa80c70dfa1be4380875f236e4984002834f0e6e0cfc04480af087a02e48e88575023205cc8d38bb5017a1e840bc80831e860f0c0ad81d5045e035c096816d029a2f2c01d4173899a100c0c1415b823247448d38bb5017a1e840bc80831e860f0c11780d7025a056c0b6c4fd1b01056e14c814d179504b66a1814d1935035e11f82d9035902e61a78005044600dc2e687010eaa031c04480af08361bf405c40af815e06a45ea408991a60222057c68109d60df48a884cd0b36172c9429189015d031e93b912481731c5c8db86810b9a2f5421e84eb017202ba01dc03b1b3902e609d807b010a128c8c2814f039a48140f08707073e4dfa057c13b00f602148c28521039a0fec4bb81e0811b4b1c19a40898d0202842ce89831fe633044bb853d0ade0eb4042813a806f00145e4834f11a600da01dcca31aaa364c019c219006500de01d8037000a2f240508a4d044604ec044808d09c602bc21f80850a42218a057c5a508620ff2046c223000a2f240508037007604ec0448899069e19742d88871011a10fc05780b909ca169439a40b988ee121c09a86e7083102be7498da903fe3e5a046c005179229341a780852256218c25d83d50e6a2f642c68764811311042b7807b0dcd01d6420892b123100ee00291b3179100de0028bc92366001412a8bc90142088c1a78899175600dc2d888a517ea14dc0c1812d0b5d00de0028bc9069e2eac1118255113200dc14981df10f22294960866117ea060c09d832722561cd201bc6130c1a21e2002c2230009001e7b681fd1b01001605c81d9000a00dc003883119dd001e1a780b9018e0f04002800703b2073c01b803b0a960cfc03a8cdb19ca33741028287193e022404681bf0f7e1f9415c82bb04ea1ab462b8ce6811b02e40ec834f018e001401b81cf007601d46728cdd19b6081464f8049042e455441d4089848609744e28ce680eb0f0400381d9039e00ec2a5807519fe33dc0fe82870416328c0df87bf0fca02241218585138a14046818263049632fc3de8cea80eb00ec2a5833f03f607e46848cad050e082c1628049037e1efc3fc832902ea455465d403b99aa33440fd8cce806f0d3c05c80c70782001400381cf03b2076c01d803703f607e404680751da2357c0a68049015e3b548a680e122aa3772057c14d067e41841ec82431db24bf43c387e505820ae435682831dc209cc75d407583f207ec1e08057015e035c1058075068e090c12e8db1138a3f7206bc24702d23f22057c05720c2090c03a8247015e4bf490983d91f9902be2a5833f0f061e1c29387e503860b0414082850d5a3d5c1458fd480eb0cfc03a408d83f207ec1e08ebf1ef2362c10582c510720f640468f82806f00ec1a780b9018e0f040028007039e)))) (q (q (q (ReplayFast.packedGroup 6 0x21fa03dc1f3173d01de0098019000207641374075944227c4157897a80db02ac360406197fe3004268403b8e2e00ea02ec085218d013e17282fb13ed00ee111804f00761a0493085cd016e004c137853f03b21d140ed879f027644ac0a78bd908da315c24a8441113e0f12027c03b0b9a1cdc027853f224a017482f8477091607640ab813a80bb013c39b803b03b2076c09d912b08da0cea027c0190076173405b8061224a013c036811900ba183c0eb8bd5074e1cdc09d912b08824cdc19d406d8e6e417c09d848b1e86110419a4061816e00ec8db85cd0a6614ec0eb805d20e248142ba869e80bb02dc00c81190c16031c027403b8b9a02dc98e80130076172c29f826f0afe0172027c2f903f2013a02ec5830049013e0f98d4c8077165c00985cd236e02dc1a8832d00761c0c01b804f054648142ba80538956278a027c01306a2048c2e6931d023246dc05b81d903b6073c36185a70fa2013c1e181e505c635e479c80e702ed013e1a8832d219a053c24a84410aaa0c847c28f59050a3b7201dc01306a2048c2e6931d09de02dc01b803b02f605f41fd81bb03f207cc0f28bbf173e19041e181d9201500ee05b85cd00260d444338599006e1c24091931d0075011619381188077165c2cc88a50ade10445ea81d918ae053c1e181e505c60c7c794403780261f7c1d9403384fe0a4414a4013802649641118013069600cc931809106d2441c9a880370e6e0f0c1178147246207946634033869e00140098033016e00dc01d87dd09ca0614911813306320f0a01dc3b70c6a20d420992c10aae0e2a01bc033002602dc1db8a23115613ac0028759006e20d41f3803b08264b0423a847b0c4a1c844088b931fea289c3c786008077004c3ad834f240e05643ac834b144600140489263220e0da4029857504fe2fc201bc759069e481c0198013016e0edc1a58a23000a20bc01b809124c645549a8910706d2012c13a83c3088600ec73e899704722fc464784911cd500ee819934118f60fa201bc75b000a22641a787dd0eb2481c00980b7115600cc80980370ae21d2c1e282cf00ba1cbc2b181d50af900de37980b72026481c1db834b115604ec1e1815d0e96488c221804724ea2adc9188a9301c223c2019c013000a0d3c019875b240e1d6445580b71446167c92c803b0fba1bcc0ba8037030a1d2c91184790266011c22e8e7d047a1a1c24c403783ee02dc45584ed027600dc2b8889701620f7421f935b1fea021436d86dd0af22f6201dc34f000a004c019875b240e1d642cf88ab0e6e16ac0ac8b1b09f600ec39a86cd099e1664032818310de09fc90280fb027604ac093865d182a0f1201dc0b709161c7c2418185097d00de072891680670d3c00980330746234c3d240338066004c2cf8a2311561d842fe8005069e1cdc01b813b0e96488c0238e7d04722fc44d9871500ee0c7a01bc34f002600cc45585710162025c2cf874b016e138c0e38761023217f43af8005078a13943ee86f9090a11cc7a1815703be0c9c7e9805c8067088c0198013000a0d3c2fe8765113201142b884a5026a475445583a30ee600ec2d88036808b22ac511859f24b21f7409d874b244600fc02385f304ea39f40c740378fba1bcc43e8175043a28c2019c013000a0d3c39b86350f8e173428283df0eca167c44c803323a21dcc3a59223008e39f418d40338bfa0c9c01980370086245c8e98924808702fc51580c314a500ee20580751c0a00de6ea81f31bd100ce7028faf10d23e62009c013007600dc1118005069e1cdc01987550df21bf42ae8043008a1cec09d804f027e0c2a022c5bd023216ac284876f25660c9c38b822707862c5c1718bf11212283c50e867d0c3a0fe2021c119010a4614866871702a60bdc021876f25660c9c78e8dab03ea3a52021c4a3010a16f439d8579218e0f5c98a4033802600dc1118005069e14140ac8b1b006601ec0429185225607340f085eb0b1a15e49278764806700dc1118013007600141a7813b008600cc0058367008a488c819903501a613347524045806e0d3c00282230076004c02181f10786110c27b8033001604ec8e88159009e0c643ac8052806700dc1a78005044600ec009804303e204ec8e88b1b02b2141419f8045004e1d2c3b884fb00fa01840c081e10786133c2c685790eca440c1208d41009e4904121844309ee089c09482c910fe00cc754404f84ce48145f84043827613bc58d8505002a00340b28ce10e8211e423f8489039a010c2cc88090e1e0eac0ef83a88087122c23c904f0b9221bc0f086a504ce1b1c3508bf08027013c0098005011200dc2d58223069e1cdc44c80430cba04ec0368765010e054c17b84f705f6273450e90790b7e39ba043c34f0e5e074c870406d8086088c00280891132013c01b875910360f140eb856300bb281c4a4818b149d010e01b8223009e2c6c0ac8505000a02240098bd5087e0d3c8e880a3008a002c02187591036014c2ba805d240a07345f8807f03c10176911917b2681014e282862510de2ac49209341022639f2021c34f04460014044801317aa10fc01b804f0a0a01148e8889902b200ec1eb83db0b561cdc3b287730086189435d86b70786014c96a8b3117e20b9c43b89b305ba05dc0b8805d0c85014e1e186530cf2049c2d789ab0da21bd407d8e7d00a604fc91640438ee6) (ReplayFast.packedGroup 6 0x5ce0b98f37040a35e20b9c1f903f6372a04ec3931e61024668f8fdf1fda372c771809d0255009e01f8091004d05c623b915280db01b43d44141828201040f04129802219dc36486110d3204a20b7c1dd111e08140fd8d7082db0a7400c416b8cd219ec28d416583d228b4871411d87ae04720aec571038e4554563415b84e20c3a09ac1e507850446088849f0269056620d83ed114904ae291812a82af1c648d88af915ed05563fa811882a70c1c53f817f15e50546018839300ae1ee49a741498b8600ea08bc4450d11044608b8110828f0a5455e412d90a2092412b412b8726152c058856882531d1439d870a824f21f404a81fb04023992092cab7112208040f98ce4823718fc31a825480bf017c39541139d3607fc6df4101863a2ffc1008c8c81ff006449d8607255d035e28681f91031031e7c682051b21025659c887c80670254883803280fb01f40c340b9829e2572003c007017102fe0098a9e800f001c0fe82051de5001e6b481fb000d02f63e188330f7620141c990890b66175a05ccefd1b1607e47b640b1872620fc42288050f12422405588ac815f094405181fb10323cbc3558f30815b12fc41640a3813a4af47c586a91f0d027604e8fef0d5a3fb204ec6af0d563faa011c0231cf102360098350804f016c013406980d21c44111840e80d312944848069112602342a9892e811b30fc219803a80d3259415b8908800b111400281270145001603481d9011a027402481db039e02bc056800504464554238847d0d92054429f844500ea0d04262847b082602c423486390bf902c62638449088a11ec23e855f0e5a03f42d386830d2902be29f8075098a11ec1ef86090c6e4d7c13540ad813a01240ec808d02a2132423f915517f90276046806903b2054422280750682028c002831d0e2e06ec04e81f90ba22ea45ce8ba7029205ac1638972814702340ec815112b902762f281f9176602bc5ce408d809a0764222844b0a42047a034c44508960274051809d088a01d41a084c5096e02c4139808d088a01d41a0809d016209cc2f280ad034e01240fd8069037502c6524809c815f113c5de40ad813a111403a8341089602b45128273166102b6222844b014701341388124813b028c6218c51088a01d41a08c75098a12dc04e83f108fa11fc63080b10376073c14f8c13050a02b4057929d13d102b60e78c1318a2111403a834118ea0d4c62b80b90a5a191c14291b31756321c5eb854d043601640e2859121c5028e0e781d9015a11f423f829f098a12dc2228075068202741f884c9098e02f405f80c718ae0a1438680a3040a31646338b83078e092c56a8add15460e4c9bc87ea8147111403a83411766028c56e835d15b102b60ec84c5096e111403a8341013a0fc40a8847d08fe0a7c26484c7098a12dc05e80bf018e0a140568b5f040a2e740a58816815b111403a834112e2265442d80ad1765031e5d48205188902fe6208205174d02f66058205174502760ed844500ea0d0423e8471017a06ec04e8c570d8e02fc0fd8c5918be319c06381e503b22e0c0d281cf1815031e05e81bb03f631140ed8c5f0d5a111403a834118b22bf41c981d9170502fe23e847103b61b1c26384b70e1a02f40dd8445188626946308c89058e2c3417886e501fe0014646409d817a06ec0ed844500ea0d040ec8151017e31d46288be5188631fc5cd839302960274163899a817f07ec04e40bd8092069c034c1cf012a2eac0ec8068813b076c2228075068211f423f8c4518b2310462f81d9039e05445c18b5f053e302c1c98285132502361f8809c80eb0234222912d08f611c403a81db03b20ec421b8224816302c463081fd175901d604680750dc211142a2844908f611f4238840103b2076c002822306c2291c00d81cb0d0602e43748c8c81732ef41028c8880eb076c23d847100ea07641d8407580ea11140468545089211f423f8471074202e4345868304ee1b240aa80bc81731114046912d07420f5c263847f213e02e413b8821017b00144ae40b9a0c2023203ac0b900ea076c23e84710d8e02f426384b70e1a0234222912d08f611f423f847120c209c405f81bb03b2073c1b083b1054202c421b80370aed02fe0468445225a131425b826107de0e8421b826108fa11fc0e782a1044a00dc0e580130ab2286a05ec47b088a11c4200808c80eb076c05c92cf04e20234222847b08fa11fc23886c7250e02f403a8c53189e25742008013044631446868c54817b023422284c708f612dc23884010e1901d6222807504662d9c05e8101137902f65f386ad17c502e604684c7088a11ec23e847f096e11c405c906110ba10049bc81cf0e1a314462189a5053e02f460940b9817231140469061040a4de40ec8361175102e626384b70b561c34046847b08fa11fc238906110ba4de40ec81cf06c20ec414f80b9040a0c74002935281732ef45d38bb701722e8a05ec28515d902e614286ad15d902c60fd81f9177102be5dc8c6102de2f92051cbad0dd22ef204ec4c7096e1c3404e80a30bca289405782051779028e2228b43142a1bac2da82f118c1027626384b70e1a111404e80af024e028c5a140af8bca28941028b9d089e2eca051c445002e02b458e82fb175902765f38bbd02de319a046c1db08f611c40ec83ae8113076c36440878dc6027203ec16d03f2)) (q (ReplayFast.packedGroup 6 0x44039808b0c5a027c37b85a90122049c010889703ee2f2427183c1012a0f4404d800b0052217c13682b305c21af4379409b9792138c0fb808b013e1bdc2778b90812b13bc7fa886081230edc2f7816b05dd022e010822480e718fc01084e300e601ee4ae815d04c901ce01080230ed600445e485bd0b8a1bf43cd895d04ca1294413851280e306ec26581f900f50086010806380460742010c0130a3201c42e181190b8a004413783df07a6060401089f705ba00046368c6b215a4d4403180932582104c2ab874c80431464011802080e3004c04c801900e2014a02dc4c30686018201bc5a30031008e36a805b0eaa138c92f85bd0022359c39f872d20e208ec384920706624a9c2768023006e02b42388445022e08ac09440379a8247f482d4023804601cc03e8037048a3502039ca23015a011c98140718aa60b744fb406f894602141bf8579075d016e953822480b303cc08f867f25d500c60ed81cf00aa031c02c805b040a347c7ef8fed1dc60244018839300ae315c0b480731c9e02ac3c180f102a23d84140828a80b736dc6e58dc51966359429483930062015c2a5934a80b30164102814d1965016668f80910296315c727405580760f0438b87d11af23c947818eb7007a422402b812b100605a429382af269d00fe0fc81e50f9d00f679881f91b8900e61808017159e0b8418a8302806b0a3492c8098805f026c92c8223005e026c00c87110c06000c04c862d0ea61d5c9a9863b012a225c2be85930a9200d4092839508be20f441b85e107ee167c37940358006164c0e9931b0de60ed4517402f813600bc96280b6805f026c2f883f500321c4430180031756025404c85930c7e18ec44b857d0a921784427878d08be0e549a88124804f35540fe8ea880070e1400980031f760e14013802f1f2e1c94316876b0bfa0cdc9be833912ba04fc7a2915d094a438481881d300fe077c0ec80cd01ea0502017c3451ed9009e49f818f004e00bc67f4027804e039c6cd402f805e380c01380031f7600d43e981d9179100d60138d9b01d63eb2017c02701ba366a004c00300123eea013c0031f76009c70180e51f5a18bc112402780063eec63d8fad01da4d4467f40098c5a0e12001c003039e0022001cec9006a00bc67f80271f5a00240ed8fb3154e0e5401c8e03076a0164279800316f500e60138fad005e33fc00481db1f660e5401a80391b3619445d58f0c8073002401a802f19fe009c7d681db154e3ecc1148fa300a2455201ac02f19fe009c098402f83b200260048027831e2a7c1c24009804e2eac00440279d1600d472280390cda00240178cff1eda01547d685d3179200fc01380ef03be3ecc1cc85250a924c7c0a387b30f6e09fc3cc88330ace0e241c691171f4605142a08375089a042201ac0351f6600bc0ef8cfe806b00240178cff1eda01547d68e8b0ac214942a4860d006a1edc41985650ace1f2c01e8fbc806b3a2c0d8803526a2366a02ac05b1d16090c1d2825f0022391402080f5072e009c5e4403d87120e341668fa2805f3eb4004803d17563a2c0ea8ec9005e3c342f4820f24861f043c4859500ae01cc0378425085e041a01ece8b1f5a174c7d983990a4a15241ca8567108a1e240ce40098ba6015467f8009007e380c01e81d303be3eb41cc8ec9076a16541d18f0c807b015467f80091c063a2c05b935b07823e8c0e98f6d007a14c4764923708761eec121825f074a201472282cb089a179a02ac0091c063a2c02a802f031e288c05b83c1011601c49ad8fb31f4614942a4839302d2422440587b5108a4c7c0d1856880e3075476492370f761ec440285ed00e23e8c72285310bce011c0d8844d0e65022e70185d31f5a4b0407183f7127a005c483407183aa17b47b68ec91f46097c55640099c063a2c6cd81a5001201c467f818f01b60754764821b0c2901c60ef800980123e8c7d985491d1614946cd807119fe0e4c97d878b1066063c2b9856680e3074c2e98ec9246e1f0c419818f153e3a2c7d985251f7e04bc5ac895e80133a2c7d985251b3600d40458f6d035233fc06d8055112a06e4722800900e20e240d682cd1f7900267458d9b006a067c3c1878500121ec4077931f04861b2c61341b9806a097c0a58881263d06b67b6852f03821ed20d4cf6d1d160e840e98ec90876097c61382cd1c8906967018d9b01163eb406f81a519fe01640e98ec8834b380c7d68d9b01be022c0d48fb31f5a380c02c81a4835314942a4860d072a1e020d2c1d51d91016602c821b0f25068e15a8f6c833b17a497e418f80260e120c4c6290c6a1cb20c3c48109d63174973894683072ffc0f98c6a83033a6c7d881f31e5505fe00c9207009e123c9038a1a82f702bc05186af03f62062016c14b050a03c43ca87e1005a005c15c41798ec609943ae817b143605ec0bc86790d761d8c3ab86530e6e2574894813304d240e407d8c57109206ac1c782ff1406284c10a8a1c82f705e433c86bb0ec61d743ab86530e6e005c2fb87ad127e14ac59287ed09aa0654439887b134640b44148133071e40e417f80fb21da119422a41798ec61d7414e409f8446026c0198265013e18ec31f857d112e25740998269024a0e5407681ea813f088c019865f02da0262019c03301372f240f482231792027c04d86df12b905de4388201040a2e7a0bac3130021) (ReplayFast.packedGroup 6 0x400b8a1b08c20dba002c00101460a7403280810146023401c82ff0116079403b8005006e021a002c00100be24fc3688a03000a029c3f887c90412081c2d581af005d00de00081e50032005c1b78909055a3dcc6f98ef30e4a2a7c06180a1006d01de0008081011a00e45d5817d0032028c03981e51e2625743ab913b153e18d48458f0b1e1200bc1ca81d906821aca035c00106dd00e6000806500d604cc01c806501020d647b2875700ee02ba035c06500d6023203bc001051d01ae0008039065e3c140f282e080cb0204051813f02c20ccc03b80af00a6019405680b480cb028c040816100ee019403540b58d460ccc0b0813f032e0c2c3bb81cf0e7a00bc29d863504a102be00081a0815b08dc17540ab8be24d02051c001044a026e0008073011a4a9c3a9852b01b2499c04d8a030c620b8c04a409b800214ac06c92a70e561d4c00b8a1306ba0b5c04ac0191f51023e000808f13fd024600089a2811b0004181408b80020b82043cc63000202d400b852b033625e403480818002089203bc04f06661d22039c0010a1501be000857680d700045ca9187223101a6333804e80c7000453f405f80021eb4502405980022572027c011009e1d5c34b86b50d910156000805e809f0004027829505d212943ab819126460aac0b1404f8002129424e8757052a048408187230032392a026c0010e5501260008252807f0004132403b80320096000834c804719e489e402181420a34080917507ba1dd2007c6c30d921a643a1400b84a205ec051800b001e1ab40574013818e058a007c1fb1e75002e0bd92bc8003004c000400585c60b42000c0210002013c01180050dda2a640f289f6800b0084005800f000a00c40248ba1004a02da011c0210016003c0028031009202dc01d8023174100ee007800500420764674800b006201248aa8deb0002013c37680e1121d00060ec8000806305cc5f540058042496452c831303c600140078863036606d411181d90fbe00c4027921d00990086005800f0069002e0098717001e008458b8c6b18da0004121803b00ee42b40ec83e70016024c7fa83fb00ca491432788888043003c01080130e2e00fc029c04f009b1bb450d40479e5607e46df403f80760f040008c6d18d601dc85681d907ca0f7c1f380931d223ea40c083fb0a220c5c319904e8043004c01d81490782003c0238021039e07640ed87df004a41848ec803f00a9011e01089f7007605243ef80250285003e00c804f001e27dc2478047007616f417a8aab21c6008a023c223001e27dc00c804f091e011c2d0931d054d011e00c804f001e27dc24782f5187e014a010c03b0b7a438c0104037882a283a012c4e31622008a007c22300320b8c0078025009e178c198865c804b05fc11185e2801f009401d85bd21c6009401d85bd0292006417182dd0e6e008400781a70c221e4433989e2804b006417182dd004a30fc4f140258e6e006416e804704460b8c2d0802520e2470c4f6803703d22eac0b284b924b2438c8d9800d003a13fc2878a3b243a09042438159083215bc38980c5018223f2023c7370cbe138c92f80530ce6088c2d0400f829200ec011800e806f003c2d0920706621cdc32f803704ee07643d140378daa427c01b400f801e002c01d8037816e2f22007c037240e0cc400880190e6e2e84006800f009201340b3804703b6001c29a86af0f1e462a023c737174206dc01b920706621b5400880190076138c2de87090e7e045c39691830bf601ac22884b280871ab479d4023804202340ec801309c6008c36a83310e1209dc3d14023804202340ed9333044606d400987df039e07640d981a709c604642d38123004611440a7912b0c9a056c13b810f09a6197c2a882d30b021c1408e833d0b7a01bc2af815d158e45ec886402380460f0c17181e5143a33a427a821e804704d4781402189c6002c01180130102008495385c31e8e026445584070b3e1bcc0218a23011a39f419e815d2525010e00992f300c6010c034813a8043002c01180130102024404385a101320f7c1e985c50116046418984e3011a011c2b881c711564554416874d00421bec2fe86f104f60a5c09183271dce3ce41068e14808f023418984e300e619ac37d882d1fea011c13c84170c9628f2023c04700b101ce00984e300e61bc2048c4e3187e19cc1f286f104fe489c4d4897e810f002c271802300261b54384866b0102470c1ef9207066241c4189834b144604ec05680fd24c6090423f81bb063a00847a181f317ee1ca45f740818046004c00584e3179209bc2e280810daa481c19887d90e1219ac03e813b078a1abc0eb808703be44ac82f40819792170c011801304de002c27185a10ce60234378808100e74bcc09d4063961613c450e405b879a2c82011c2250013170c0fb8bc90c06002c18984e307821b8401180990c7e18b431d81270afa0d34004851f0b2616dc425878d013e099437b80951fea0f4422f90ad00cd008e06792a701fd00861db92ca8017008400580732056008c16f800b00e6138c84f80630042016a045c1830375016e13783d300b61c8c6358b93105a1c9c07b830480e71b5c005806300421c8c00c80990df615d2005c00b0b86022a014c64301c619d2005c06309c6002c38686d70ae9002e010800b0afa18ec01184e30dee463a005c02104ca))) (q (q (ReplayFast.packedGroup 6 0x107404740079a223f62001c003000e00640338081017e027c05b401981da0202001c0810006009c016863f003100b60018027000e019c31d801980320a32013c007004d000e00380030102009e31b863300cd000e040800703b6019c317863f0006073c013801901fe025418b8da11d9e3f0c058845e804f009c3218bc5000e076c03380298c6e0202013c7171946000c01380070052019c31f8cfd005a46cc680402d8c0a0462014c20303b63322013c0191a09001e06380750006015c5e48bc520c2073c0148243004e001c0608c5704e6300c0168eeb03fa35ea02bc019018e02e403a800301020284014828d0236015c10180df0e8d015e6a280e9199100a60e781db0052015a06fc0b91b4218ec31f862d005236646cb83950b5a01cc9b68b3c818f02dc007808080af015c0b140c1803601d406380c100c1031e32f80510a8a076c90e870d0daa1b6401580c70cc503060ed8c1d003601844a7802f003501d603a80808177039c05c407580ea18dc31a80191b423ec468280e9017101d629e83e508720ddc06080750c6e18cc6f8407589361734340926101761d1441a801b00ea2e92060c377088a10e41f2804b0a7a12041c0837f06fa0e6c06085cd24c202ec3a29100818318d48ea80191c123ec468280e30171023e0478017141d01d60c3807481771c0400d40b3886e01ca04fc437018201ca014c63f00ce003c01480730722027c006804b016618d40f88019057902ce001825505260e544be409f8722457c875809e8053019c00780b9005247a4233402980ce003c05c80b3016e44b401480bb04aa15b407180df194502ee3f792a0805300a405a40b3871202e490c849b0ce202cc00c80bb0c6a34147d880e31c1102ee033800f00ae000c05d862d02c502ee05c80670c0603dc08080fd021902ce033800f016d015e30180ed0172015c03380bb0c5a18d4001800f03c244b41c8921909360e243388101020602cc07b80fd01c63812081c4670171040667d8ec51f5e3eac22f851f107a4d5c2938f09246e1e9c6ff40bb8172006405d8d0480af006407686030c7e18dc31783171a0a3b3c0018fc300ae152c28f81e101fe117c9ab883d108a3c4c2938789247a4d641428e4b0c5609c487340ff87120304007839081fb02e407180e91bb23804694851f09b2012c9088de281ef33446808cfb0caa32da076c63b0032341431d80190c7a3ec407680b881eb04cc0794067875a019c03940f398e21fa2078c39300e501c62528071091903be03b80930f4203ba06cc37d00e502e663180d880cb16c40324077817201da077c09320260222000c0010969016e000805a8013000400440e18002054a06ec00102ad0366000893e81af000456740d18002095a067c001056503260008bd2818b00040c940b980021ffa049c00102a90226000851480fb00046fc407b80024df203ac001171d01c60008e1880c300043b6405d80022bca021c001140500f60008766805f00043b4402b80021daa011c001066d00860008a4a803b16740f68983001a00743ed400f804200ac000800f008600845fa8437153e2fb4067800117da130c26484bd20c20d0401185d510c600c2007c001005e010c1f285bb0b8618cc31a90e300ba41840ec800f0baa000405780b90079003e60e800e80bb438c000819904dd00be00081a7035601741f28635005d01760d381ab11562f22021c0010a56008426780430a7a16ec39f81888087000401084cf0986132425e807b17ea2a7c317886317921514064402b81262162010c0210c6a008403d802b00ba010c0d5817500e21c3a02ed06100ea0c4c3874043804200ac2e185bb0a7a01ec319862900c20d5c3cd870f228213bc09d402f84de006403e8349119d00ae000802100f600ac2e1871702da09ba015c0210a7a0f5c03d802b068200042dd81a70e62162c1c485c3039e0764314802f0b821cf438b85d50fa2010c324803d0fa9010e6d08ecf062e41dc7d880e9096100f6286825103f2035c021803c805f2dd440e402ba0c200841f081d900ba000405c402180424184015843706820f54017805d800242644ae402f800200840ec80b880570084017802b20c2162460e913d011219e40ec8171068100ae03d802f0042180c05781cf03b6076402e824d00323b3c682831700063ec401580e90a050176000802f00f61984815829c805f0004132807b0cc200848308051034e00bc84d8537212a315c1dd83410ee24a1c02c402f800200bc3b380050b16017402c402f800200842a2906100f6162460e8179018a1b1c1dc848707de137c1a08a5b12b90086000807b179200cc050802107de14dc26f80cf00a600bc3b381791416438a067c00102da0a32010c00100f62f2452683d5153e008400c817710c50186000806109da17545e08c0103fe31b2030c001079e018438788c30ba9018614683e10e1e018418e81ff177d031e25084ae818b1624331400b800202bc00580b998ae02e203dc00107c601ea03ac44500ea0d02060c019061102d60688bd4815b000431840a7800214aa051c001049d021e0008b2480ef0004589406585e2000a027c743111900e60428072800b0004032808101460234039800506aa04b40278019015e125c154803900be2b3c348887509ba280a01cc001000a0d540328081009e02bc051808d006f) (ReplayFast.packedGroup 6 0x11c50e404b884a023a021c03900b100060458001008500be0178118805700ac08c400b80763834966800a809301a408c402980520364019401d83560072023c0010191011600385cc80670ec40394031886a01ca017c58b00e500ae2c3807280531284039401785e2000a009c84905790006000803e800b180c0304001800e005c009802d0002046400280af0052021c2ed90c11106409c22d402980c24c8a002c01700020464014808f007613bc009869b0056014c0028087005e03842ed831d1f3a3f0c202807100b1001634d813f000a0ccc1be84a121a610c42608063238a4462015c05300261a6c00b8001014e00a4047813f00560df425090d325ce112c62d808301dd00ae01d8017000a02240178fb0800300b4014808f0026005c05580870d9e02340709201005a00ec014808f002602ac08282950062014c070802b002e021c44180dd0ba60114000804d22e61a3406584751756004c8288033215a076442440018782005c05c80010b1202a41528d97015a0dc47cf40458d36005c05c8589032a024431f846c806300a40478013015602bc0168017010e1b3c018888320f60234070916a80631b3c055803b008900ae016803b0052023c00980ab020a0a5400b80870d9e029c09f82210056220c01880af008b03842744031886a0ef434d84a10b0e013c1b990d2805700b436784dd204e00c4029802a8063409c00b8621005a00ec0578053042100ae34d886c805300a400b80870bbe00ec04680e10da648d48d84029807e00a41c380128053004c1fa8017012600c402285fd01720464023807b005600a4061803b00b2021c062822d0ce6144c42a884c808f00ec7f3843f230a0162018c0290172004c36a8031172a062c05140318232004c3518029017200ec1fa8751015e186c039803101aa04fc1998c6919c21324069880109460162018c01300b200fc09b871c805300fc1fa801309de04fc08c85dd00a600a43519323000a0ccc634806119c2061426484a1208a034a014c03b0bfa00bc7e140218b1a01ca009c0b9004200ec02380170026021c1918049110e207c0148031088e0de40268073086e02142c5800f0759004e02580130145012e0c580b88093177c38d402980520462010c029023200840398049011d002e005802c809304540184047802e035a010c0470712012c00b80490041012e00b8005010d011e00b80d70d2600ec1ff808c806300c405c4013800a005c00986c5012100a601f8029008e01640028603000e014c042806e8063005c028402980d6011c05786910076180c00b8087005631e42ed8885110e211c42b8031009601cc014805b092e186435885ab027a194c32f404b802e00fc018804d09b600ec035808718f2221c42b88830ad6011c05785db0c06016409984a3010a03140f3928700ee188407d861f09260d6c2294031807601ac01f8017010e31e44428847008e02bc02586c501222b4432983650c422094018404b80d6005c0438047015e0c8c0398c210171011e035803b002e011c0438c791106409c0254051832a0242025c017010e001c22d802c808f00fc00290bd00b100ce17d80028063001c0164013832a02e2005c011015d00267f68d1f07263f7a003c013010200240ed81d9000e098405b81ef0b86003c04b801107d218fc0054007810200240ec80030066001c018816f0c6a00ec0234031800e020431f8637007600c2003c08100261694003863f0c6e1c2a003c5a501420024019801300961c3429b8543000e4184028867f0c89001e0ed805503b2000c02e805700e60814003404b8066020400481d9021616940ed85c30c6a260c3cf806c80130204019801300121694025811b0e2e1c2a025c0810142004c3e383a3163e02dc025863f07d1002600480b7016901d6067800280db02e402e805700e6036c65c406388fe214a02ac55b1fc100ce02a803300e602e4212842f0026057c2e1800f201e023a02ac03300e6017c05c40338066106c04085c3001e162c81f83ed075a0eec856403380660154021804d01721084047811509cd015601980b9002e015408a8058806702e4216804c802713842718033225a004c20d80b900be0174039405f88560132019c0130076138c0198701017202dc137898301ca03ac69940338076138c05b828d17921bfc0198080805301cc214804c802700ec00980a500be00a403180bf0519018e00981d900060814014803b00c61bfc05d8d1e80c7017c01480bf0cbd00a6014805f8026029401d84e109c6017c3808fb10226011c89681d90a7e16740e789831fb6042c9af89771dba384c7f383ad05b201b202fc013014a09540ec84e109c6004c0528255225a000c08582051fb2017c1d680f11fc1017e00980a503b6095202ec1db1145004e01f805f002600ec031808100ea004404d80af010e1a3c1ff805c80eb1b1402c405f8086004e27180b70076004c38080291b7d004e27180b70076004c14680bf04a9004e27180b70076138489681d9039e076c02b8013017e32ca009c01700060ba406884e3016e00ec05f8db71b8a00ec6e58c390026359405780bd0a960ab491e40579b5e32a46dc83ad01e100b650d801700bd0046008875d226219cc01d8589005a0a340ec8c57031a0162016c9c5163e0262008d1310b7219cc008840900b1009e25180728033)) (q (ReplayFast.packedGroup 4 0x29c007804f007600fc099915d002a0bb411a8047022240e200ac03f026602bc25280a7001e051c80590391cc60e3c02080230d360332009c00f009e004c1df808c8027000c20d804d11062054813803b0172001c254802c801f016400780af014e0122007c03f001e4d0402a9322801f001c016803f011a01640998001006e01ac0a38691055a0a6c8458046801b000c026808f00320dec2ef800ba02a002a004c13901e5001600380170059000e02c800700a602e4030803b001e0014001806703b200e400483ed0026007c02b801d00963ec2004c003001e0014033800d21590016000808d03be0164003802d05b6000c002800900763ec402e8014800b001c016808d05b602e400481df085e006c0108004806b066c02840098076002402d81db0069002e00581188027004c08c40618c060202008c0110231003e0078118808b180c022401b8c06006a02ec60300f9016e31d811880af18d408c40558c5a046200fc6290231002631981188007020431b863f007600d4040803b001e02cc31e863f0c6e0764001800903f6081400f8055036601d202ac05500ae0e4c1d18db680af0e8c65940558746371200fcf25013a33a2006d35100190056894803e801b007c006801500b203d401f403180620462023c047142501460238978809f) (q (ReplayFast.packedGroup 3 0xc00280b90016017c009803b00123ec402b81d9016e0952004c0cf000a000c05c800b00be004c007803b001201ac00686a7055a00547c2400d8016022c007804f06220044006400980fe01e4009800b007e022c007804f0622003405380f90f420022005c0030026013405c800b0842023c06c801700b200bc01c8032802f02e401380348017003c009803b001600540128fb0802b001c01e400b8016023c009802b008600a2005c0030116003c0278311009a00ec00580b88027000c045800f009e0c44026803b0172106c0098031011e002e2ef87fd08d6002a009c0590006004c1588011800602bc008802d009a) (ReplayFast.packedGroup 0 0x1000e00b40018005008a0192002c00100b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29784 : (runProg 6 (evenMask 217) (s29784,get4 s29784 0) p29784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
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
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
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
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h48 h72 h78 h84 h87 h88 h92 h93 h94 h112
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s29784 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1113 22),(R Z5151 u78 78),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2022,Z6348,Z2022,Z2022⟩,⟨(R Z2839 u87 87),(R Z7140 u94 94),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z182,Z3881,Z182,Z182⟩,⟨Z1360,(R Z5549 u87 87),Z1360,Z1360⟩,⟨(R u107 Z2235 107),Z6676,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2992,(R Z7452 u92 92),Z2992,Z2992⟩⟩,⟨⟨Z472,(R (R Z4756 u72 72) u78 78),Z472,Z472⟩,⟨Z1573,(R (R (R Z5733 u48 48) u93 93) u112 112),Z1573,Z1573⟩,⟨(R u113 Z2508 113),(R Z6853 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3198,(R Z7595 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4932 u48 48) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u107 Z1819 107),(R Z5992 u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2668,(R (R Z6992 u92 92) u94 94),Z2668,Z2668⟩,⟨Z3337,(R Z7750 u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3686,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1173 u24 24),(R Z5190 u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2053,(R Z6414 u94 94),Z2053,Z2053⟩,⟨(R Z2866 u24 24),Z7201,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4146 u78 78) u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1411 u92 92),(R Z5586 u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2276 107),(R Z6721 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3042 107),Z7484,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4817 u72 72) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1589,(R (R Z5780 u48 48) u112 112),Z1589,Z1589⟩,⟨(R u49 Z2524 49),Z6886,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3239,Z7611,Z3239,Z3239⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5015,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1876,Z6044,Z1876,Z1876⟩,⟨(R u113 Z2719 113),(R Z7008 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3455,(R Z7777 u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3795,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1306 u93 93),(R (R (R Z5263 u48 48) u93 93) u112 112),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R (R Z2101 u72 72) u112 112),(R Z6498 u94 94),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨Z2887,(R Z7258 u94 94),Z2887,Z2887⟩⟩,⟨⟨Z309,Z4474,Z309,Z309⟩,⟨(R Z1439 u20 20),(R (R Z5645 u48 48) u112 112),(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨(R u109 Z2320 109),Z6758,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3099,(R Z7531 u94 94),Z3099,Z3099⟩⟩,⟨⟨(R u107 Z558 107),(R Z4864 u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1626,Z5819,Z1626,Z1626⟩,⟨(R u113 Z2556 113),Z6935,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3271,(R Z7691 u92 92),Z3271,Z3271⟩⟩,⟨⟨(R Z959 u20 20),Z5052,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1943,Z6100,Z1943,Z1943⟩,⟨Z2772,Z7027,Z2772,Z2772⟩,⟨Z3505,(R Z7794 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1322,(R (R Z5305 u48 48) u112 112),Z1322,Z1322⟩,⟨Z2205,(R Z6586 u94 94),Z2205,Z2205⟩,⟨Z2972,Z7418,Z2972,Z2972⟩⟩,⟨⟨(R u16 Z358 16),(R (R Z4698 u48 48) u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1526,Z5690,Z1526,Z1526⟩,⟨(R u109 Z2361 109),Z6812,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3158,Z7562,Z3158,Z3158⟩⟩,⟨⟨(R u45 Z634 45),(R (R (R Z4894 u48 48) u72 72) u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1755,(R (R Z5863 u48 48) u112 112),Z1755,Z1755⟩,⟨Z2628,Z6956,Z2628,Z2628⟩,⟨Z3305,Z7729,Z3305,Z3305⟩⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R Z5117 u78 78),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1986,(R Z6198 u94 94),Z1986,Z1986⟩,⟨Z2808,(R Z7097 u92 92),Z2808,Z2808⟩,⟨Z3581,Z7833,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u22 Z1119 22) u24 24),(R (R (R Z5167 u48 48) u78 78) u112 112),(R (R u22 Z1119 22) u24 24),(R (R u22 Z1119 22) u24 24)⟩,⟨Z2032,(R Z6364 u92 92),Z2032,Z2032⟩,⟨Z2843,(R Z7144 u94 94),Z2843,Z2843⟩⟩,⟨⟨Z194,Z3886,Z194,Z194⟩,⟨Z1368,(R (R (R Z5561 u48 48) u87 87) u112 112),Z1368,Z1368⟩,⟨(R u107 Z2239 107),Z6694,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2996,(R Z7456 u94 94),Z2996,Z2996⟩⟩,⟨⟨Z483,(R (R (R (R Z4763 u48 48) u72 72) u78 78) u112 112),Z483,Z483⟩,⟨Z1577,(R (R (R Z5745 u48 48) u93 93) u112 112),Z1577,Z1577⟩,⟨(R u113 Z2512 113),Z6859,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3207 u94 94),(R Z7599 u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4969 u87 87),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1837,Z6000,Z1837,Z1837⟩,⟨(R u84 Z2672 84),(R Z6996 u92 92),(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3357,(R Z7763 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3713,Z35,Z35⟩,⟨Z1255,(R Z5228 u87 87),Z1255,Z1255⟩,⟨Z2061,Z6422,Z2061,Z2061⟩,⟨(R u88 Z2870 88),Z7220,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z262,(R Z4182 u78 78),Z262,Z262⟩,⟨Z1417,(R Z5598 u93 93),Z1417,Z1417⟩,⟨(R u45 Z2300 45),Z6725,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3063,(R Z7492 u94 94),Z3063,Z3063⟩⟩,⟨⟨Z512,(R (R Z4823 u72 72) u87 87),Z512,Z512⟩,⟨Z1593,Z5786,Z1593,Z1593⟩,⟨(R u49 Z2528 49),(R Z6892 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3252,Z7620,Z3252,Z3252⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5022,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1884,(R Z6062 u92 92),Z1884,Z1884⟩,⟨Z2731,Z7012,Z2731,Z2731⟩,⟨Z3464,(R Z7781 u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3811,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1310,Z5270,Z1310,Z1310⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6538 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2924 113),(R Z7263 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z323,(R (R (R Z4536 u48 48) u93 93) u112 112),Z323,Z323⟩,⟨Z1477,(R (R (R Z5658 u48 48) u93 93) u112 112),Z1477,Z1477⟩,⟨(R u109 Z2324 109),(R Z6784 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3103 u92 92),(R Z7535 u94 94),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u16 Z577 16),(R (R (R Z4871 u48 48) u72 72) u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1638,(R (R Z5843 u48 48) u112 112),Z1638,Z1638⟩,⟨(R u49 Z2576 49),Z6941,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3279,(R Z7696 u92 92),Z3279,Z3279⟩⟩,⟨⟨(R u84 Z971 84),(R Z5065 u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1967,Z6120,Z1967,Z1967⟩,⟨(R Z2782 u86 86),Z7032,(R Z2782 u86 86),(R Z2782 u86 86)⟩,⟨Z3531,Z7799,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z139,Z3859,Z139,Z139⟩,⟨Z1326,(R (R Z5521 u87 87) u93 93),Z1326,Z1326⟩,⟨(R u43 Z2216 43),(R Z6596 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2978,(R Z7434 u92 92),Z2978,Z2978⟩⟩,⟨⟨Z366,(R (R Z4706 u48 48) u112 112),Z366,Z366⟩,⟨(R u22 Z1530 22),(R (R Z5700 u48 48) u112 112),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6817,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3176,(R Z7578 u92 92),Z3176,Z3176⟩⟩,⟨⟨(R u16 Z682 16),(R Z4898 u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1771,(R (R Z5867 u48 48) u112 112),Z1771,Z1771⟩,⟨(R Z2652 u20 20),(R Z6961 u92 92),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨(R Z3314 u112 112),(R (R Z7735 u92 92) u94 94),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R Z5129 u78 78),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z1990,Z6230,Z1990,Z1990⟩,⟨Z2815,Z7104,Z2815,Z2815⟩,⟨Z3587,Z7842,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3654,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1162,(R Z5177 u78 78),Z1162,Z1162⟩,⟨Z2043,Z6384,Z2043,Z2043⟩,⟨Z2851,Z7160,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z221 65),(R Z4012 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1382,(R Z5571 u87 87),Z1382,Z1382⟩,⟨(R u43 Z2244 43),Z6708,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3009 43),(R Z7460 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z489,(R (R Z4767 u72 72) u78 78),Z489,Z489⟩,⟨Z1581,Z5758,Z1581,Z1581⟩,⟨(R u113 Z2516 113),Z6870,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3211,(R Z7603 u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z783 16),(R Z4991 u93 93),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1851,Z6006,Z1851,Z1851⟩,⟨Z2681,(R Z7000 u92 92),Z2681,Z2681⟩,⟨Z3382,(R Z7769 u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1276,(R Z5234 u87 87),Z1276,Z1276⟩,⟨Z2076,Z6432,Z2076,Z2076⟩,⟨Z2877,Z7246,Z2877,Z2877⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z4383 u87 87),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1425,Z5614,Z1425,Z1425⟩,⟨(R u45 Z2311 45),Z6729,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3073,Z7497,Z3073,Z3073⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4838 u72 72) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1608,Z5792,Z1608,Z1608⟩,⟨(R u49 Z2532 49),Z6899,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3261,Z7626,Z3261,Z3261⟩⟩,⟨⟨(R Z907 u20 20),Z5034,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1888,Z6072,Z1888,Z1888⟩,⟨(R u22 Z2749 22),Z7018,(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3489,(R Z7786 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1314,(R (R Z5287 u48 48) u112 112),Z1314,Z1314⟩,⟨Z2176,(R Z6554 u92 92),Z2176,Z2176⟩,⟨Z2942,Z7398,Z2942,Z2942⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4572 u48 48) u112 112),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1490,Z5669,Z1490,Z1490⟩,⟨(R u109 Z2328 109),(R Z6797 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3115 45),Z7542,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4878 u48 48) u72 72) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z5847,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2603 113),Z6946,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3291,(R Z7702 u94 94),Z3291,Z3291⟩⟩,⟨⟨(R u84 Z1019 84),(R (R (R Z5104 u78 78) u87 87) u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1976,Z6140,Z1976,Z1976⟩,⟨(R Z2786 u86 86),(R Z7073 u94 94),(R Z2786 u86 86),(R Z2786 u86 86)⟩,⟨Z3563,Z7808,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3868,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1341,(R (R Z5532 u87 87) u93 93),Z1341,Z1341⟩,⟨(R u107 Z2226 107),Z6616,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2984,Z7442,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4737 u72 72) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u22 Z1534 22),(R Z5711 u93 93),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u49 Z2490 49),(R Z6842 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3182,Z7587,Z3182,Z3182⟩⟩,⟨⟨Z696,(R Z4909 u78 78),Z696,Z696⟩,⟨Z1779,Z5954,Z1779,Z1779⟩,⟨Z2660,Z6965,Z2660,Z2660⟩,⟨Z3318,(R (R Z7739 u92 92) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R Z5136 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1994,(R Z6312 u92 92),Z1994,Z1994⟩,⟨Z2821,Z7125,Z2821,Z2821⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1166,(R (R (R Z5184 u48 48) u78 78) u112 112),Z1166,Z1166⟩,⟨Z2048,Z6400,Z2048,Z2048⟩,⟨Z2861,(R Z7192 u92 92),Z2861,Z2861⟩⟩,⟨⟨(R u65 Z231 65),(R Z4052 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1407 u92 92),(R (R (R Z5579 u48 48) u87 87) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2252 43),Z6714,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3033 107),Z7475,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z501,(R Z4782 u72 72),Z501,Z501⟩,⟨Z1585,(R (R Z5774 u48 48) u112 112),Z1585,Z1585⟩,⟨(R u113 Z2520 113),Z6874,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3235,Z7607,Z3235,Z3235⟩⟩,⟨⟨(R u16 Z791 16),Z4999,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1863,Z6012,Z1863,Z1863⟩,⟨(R u113 Z2712 113),(R Z7004 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3417,(R Z7773 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3767,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1301 u93 93),Z5257,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R (R Z2097 u72 72) u112 112),Z6440,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2883,(R Z7253 u92 92),Z2883,Z2883⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4420 u87 87),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1434 u20 20),(R (R Z5638 u48 48) u112 112),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u109 Z2315 109),Z6742,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3089,(R Z7513 u94 94),Z3089,Z3089⟩⟩,⟨⟨(R u107 Z551 107),(R Z4859 u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5808 u48 48) u112 112),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2552 113),Z6913,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3265,Z7631,Z3265,Z3265⟩⟩,⟨⟨(R Z934 u86 86),(R (R Z5047 u48 48) u112 112),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u109 Z1924 109),Z6086,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2762,Z7022,Z2762,Z2762⟩,⟨Z3498,(R Z7790 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1318,Z5300,Z1318,Z1318⟩,⟨Z2201,(R Z6574 u94 94),Z2201,Z2201⟩,⟨Z2959,(R Z7413 u92 92),Z2959,Z2959⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4674 u48 48) u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1522,Z5678,Z1522,Z1522⟩,⟨(R u45 Z2337 45),(R Z6808 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3139 109),Z7553,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R (R Z4884 u48 48) u72 72) u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5855 u48 48) u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2614 113),Z6952,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3297,Z7722,Z3297,Z3297⟩⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (R (R (R Z5110 u48 48) u78 78) u87 87) u112 112),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1982,Z6156,Z1982,Z1982⟩,⟨Z2795,(R Z7086 u94 94),Z2795,Z2795⟩,⟨Z3572,Z7819,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3876,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5539 u87 87) u93 93),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u107 Z2230 107),Z6656,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2988,(R Z7447 u92 92),Z2988,Z2988⟩⟩,⟨⟨Z455,(R (R (R Z4746 u48 48) u72 72) u112 112),Z455,Z455⟩,⟨Z1538,(R Z5716 u93 93),Z1538,Z1538⟩,⟨(R u49 Z2502 49),(R Z6849 u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3186,(R Z7591 u92 92),Z3186,Z3186⟩⟩,⟨⟨Z761,(R (R (R Z4916 u48 48) u78 78) u112 112),Z761,Z761⟩,⟨Z1784,Z5976,Z1784,Z1784⟩,⟨(R u84 Z2664 84),Z6970,(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3324,(R Z7744 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u22 Z1103 22),(R (R Z5145 u78 78) u93 93),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z2017,Z6334,Z2017,Z2017⟩,⟨(R Z2835 u87 87),(R Z7134 u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u22 Z1114 22),(R (R (R Z5152 u48 48) u78 78) u112 112),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2026,Z6350,Z2026,Z2026⟩,⟨Z2840,(R Z7141 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u84 Z183 84),Z3882,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1361,(R Z5550 u87 87),Z1361,Z1361⟩,⟨(R u107 Z2236 107),Z6680,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2993,(R Z7453 u94 94),Z2993,Z2993⟩⟩,⟨⟨Z475,(R (R (R Z4757 u72 72) u78 78) u93 93),Z475,Z475⟩,⟨Z1574,(R (R (R Z5738 u48 48) u93 93) u112 112),Z1574,Z1574⟩,⟨(R u113 Z2509 113),(R Z6854 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3201,(R Z7596 u92 92),Z3201,Z3201⟩⟩,⟨⟨(R Z774 u80 80),Z4933,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u107 Z1827 107),(R Z5994 u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u84 Z2669 84),(R Z6993 u92 92),(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3351,(R Z7755 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R u84 Z1245 84) 88),(R Z5223 u87 87),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2055,(R Z6416 u94 94),Z2055,Z2055⟩,⟨Z2867,(R Z7206 u94 94),Z2867,Z2867⟩⟩,⟨⟨Z244,(R Z4152 u78 78),Z244,Z244⟩,⟨Z1412,Z5590,Z1412,Z1412⟩,⟨(R u107 Z2277 107),(R Z6722 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u107 Z3044 107),Z7485,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z509,(R (R Z4818 u72 72) u87 87),Z509,Z509⟩,⟨Z1590,(R (R Z5781 u48 48) u112 112),Z1590,Z1590⟩,⟨(R u49 Z2525 49),Z6887,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3241,Z7616,Z3241,Z3241⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5016 u48 48) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1877,Z6046,Z1877,Z1877⟩,⟨(R u113 Z2720 113),Z7009,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3456,(R Z7778 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3797,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1307,(R Z5264 u93 93),Z1307,Z1307⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6518,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2893,(R Z7260 u94 94),Z2893,Z2893⟩⟩,⟨⟨Z310,(R (R Z4494 u48 48) u112 112),Z310,Z310⟩,⟨Z1467,(R (R Z5646 u48 48) u112 112),Z1467,Z1467⟩,⟨(R u109 Z2321 109),Z6760,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3100 u92 92),(R Z7532 u94 94),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z559,(R Z4865 u72 72),Z559,Z559⟩,⟨(R u16 Z1628 16),(R (R Z5823 u48 48) u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2557 113),(R Z6936 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3273,(R Z7692 u92 92),Z3273,Z3273⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z5059 u78 78) u87 87),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1955,Z6112,Z1955,Z1955⟩,⟨Z2774,Z7029,Z2774,Z2774⟩,⟨Z3506,(R Z7795 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3848,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1323,(R (R Z5306 u48 48) u112 112),Z1323,Z1323⟩,⟨Z2206,(R Z6588 u94 94),Z2206,Z2206⟩,⟨Z2973,Z7419,Z2973,Z2973⟩⟩,⟨⟨Z360,(R (R Z4700 u48 48) u112 112),Z360,Z360⟩,⟨(R u22 Z1527 22),(R (R Z5693 u48 48) u112 112),(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨(R u109 Z2363 109),Z6813,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3169,Z7563,Z3169,Z3169⟩⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4895 u48 48) u72 72) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1756,(R (R Z5864 u48 48) u112 112),Z1756,Z1756⟩,⟨Z2645,Z6957,Z2645,Z2645⟩,⟨Z3308,Z7732,Z3308,Z3308⟩⟩,⟨⟨Z1042,(R (R (R Z5122 u48 48) u78 78) u112 112),Z1042,Z1042⟩,⟨Z1987,Z6214,Z1987,Z1987⟩,⟨Z2809,(R Z7098 u94 94),Z2809,Z2809⟩,⟨Z3582,Z7836,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3639,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1159,(R Z5169 u78 78),Z1159,Z1159⟩,⟨Z2035,(R Z6366 u94 94),Z2035,Z2035⟩,⟨Z2845,Z7150,Z2845,Z2845⟩⟩,⟨⟨(R u1 Z195 1),Z3889,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1369,(R (R (R Z5567 u48 48) u87 87) u112 112),Z1369,Z1369⟩,⟨(R u107 Z2240 107),Z6696,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2997,(R Z7457 u94 94),Z2997,Z2997⟩⟩,⟨⟨Z484,(R (R Z4764 u72 72) u78 78),Z484,Z484⟩,⟨Z1578,(R (R (R Z5746 u48 48) u93 93) u112 112),Z1578,Z1578⟩,⟨(R u113 Z2513 113),Z6863,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3208 u94 94),(R Z7600 u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u16 Z779 16),(R (R (R Z4974 u48 48) u87 87) u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1840,Z6002,Z1840,Z1840⟩,⟨(R u84 Z2673 84),(R Z6997 u92 92),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3359,(R Z7764 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3715,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1267,(R (R (R Z5230 u48 48) u87 87) u112 112),Z1267,Z1267⟩,⟨Z2062,Z6426,Z2062,Z2062⟩,⟨(R u88 Z2873 88),(R Z7238 u92 92),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u22 Z263 22),(R (R Z4234 u48 48) u112 112),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1419,(R (R (R Z5603 u48 48) u93 93) u112 112),Z1419,Z1419⟩,⟨(R u45 Z2301 45),Z6726,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3065,Z7494,Z3065,Z3065⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4824 u72 72) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1594,Z5787,Z1594,Z1594⟩,⟨(R u49 Z2529 49),Z6893,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3255,Z7622,Z3255,Z3255⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5024 u48 48) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1885,(R Z6064 u92 92),Z1885,Z1885⟩,⟨Z2734,Z7013,Z2734,Z2734⟩,⟨Z3465,(R Z7782 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1311,(R (R Z5272 u48 48) u112 112),Z1311,Z1311⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6540 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),(R Z7264 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z341,(R Z4540 u93 93),Z341,Z341⟩,⟨Z1487,(R Z5662 u93 93),Z1487,Z1487⟩,⟨(R u109 Z2325 109),Z6787,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3104 u92 92),(R Z7536 u94 94),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z579,(R Z4872 u72 72),Z579,Z579⟩,⟨(R u16 Z1644 16),(R (R Z5844 u48 48) u112 112),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2579 49),Z6942,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3282,(R Z7697 u94 94),Z3282,Z3282⟩⟩,⟨⟨Z982,(R Z5066 u78 78),Z982,Z982⟩,⟨Z1972,(R Z6132 u92 92),Z1972,Z1972⟩,⟨(R Z2783 u86 86),Z7033,(R Z2783 u86 86),(R Z2783 u86 86)⟩,⟨Z3540,Z7801,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,⟨Z1327,(R Z5522 u87 87),Z1327,Z1327⟩,⟨(R u43 Z2222 43),(R Z6598 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2979,(R Z7435 u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u16 Z368 16),(R (R Z4708 u48 48) u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1531,(R (R Z5701 u48 48) u112 112),Z1531,Z1531⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6830 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3179,(R Z7579 u94 94),Z3179,Z3179⟩⟩,⟨⟨(R u16 Z683 16),(R Z4900 u72 72),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1774,(R (R Z5868 u48 48) u112 112),Z1774,Z1774⟩,⟨(R Z2653 u20 20),(R Z6962 u94 94),(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨(R Z3315 u112 112),(R (R Z7736 u92 92) u94 94),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R Z5130 u78 78),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z1991,Z6298,Z1991,Z1991⟩,⟨Z2816,Z7106,Z2816,Z2816⟩,⟨Z3589,Z7844,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3658,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1163,(R (R (R Z5178 u48 48) u78 78) u112 112),Z1163,Z1163⟩,⟨Z2044,Z6386,Z2044,Z2044⟩,⟨Z2852,Z7162,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4030 u48 48) u72 72) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1383,(R (R (R Z5572 u48 48) u87 87) u112 112),Z1383,Z1383⟩,⟨(R u43 Z2245 43),Z6710,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3018 43),Z7464,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z495,(R (R Z4770 u72 72) u87 87),Z495,Z495⟩,⟨Z1582,(R (R Z5763 u48 48) u112 112),Z1582,Z1582⟩,⟨(R u113 Z2517 113),Z6871,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3220,(R Z7604 u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u16 Z785 16),Z4993,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1853,Z6007,Z1853,Z1853⟩,⟨(R u49 Z2682 49),(R Z7001 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3388,(R Z7770 u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1278,(R (R Z5242 u48 48) u112 112),Z1278,Z1278⟩,⟨Z2078,Z6434,Z2078,Z2078⟩,⟨(R u88 Z2879 88),Z7247,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R (R Z4402 u48 48) u87 87) u112 112),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1426,Z5615,Z1426,Z1426⟩,⟨(R u45 Z2312 45),Z6730,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3075,Z7498,Z3075,Z3075⟩⟩,⟨⟨(R u107 Z545 107),(R Z4841 u72 72),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1617,Z5798,Z1617,Z1617⟩,⟨(R u113 Z2549 113),Z6900,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3262,Z7627,Z3262,Z3262⟩⟩,⟨⟨(R u84 Z923 84),(R (R Z5037 u48 48) u112 112),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1889,Z6074,Z1889,Z1889⟩,⟨(R u22 Z2750 22),Z7019,(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3493,(R Z7787 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z87,Z3825,Z87,Z87⟩,⟨Z1315,(R (R Z5293 u48 48) u112 112),Z1315,Z1315⟩,⟨Z2177,(R Z6562 u92 92),Z2177,Z2177⟩,⟨Z2946,(R Z7401 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4604 u48 48) u112 112),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1491,Z5670,Z1491,Z1491⟩,⟨(R u45 Z2334 45),Z6800,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3121 45),Z7546,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4879 u72 72),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5852,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2604 113),(R Z6949 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3292,(R Z7703 u94 94),Z3292,Z3292⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R Z5105 u78 78) u87 87),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1979,Z6148,Z1979,Z1979⟩,⟨Z2787,Z7078,Z2787,Z2787⟩,⟨Z3566,Z7809,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3873,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1342,(R (R Z5533 u87 87) u93 93),Z1342,Z1342⟩,⟨(R u107 Z2227 107),Z6620,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2985,Z7443,Z2985,Z2985⟩⟩,⟨⟨(R u65 Z437 65),(R Z4742 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1535,(R (R (R Z5712 u48 48) u93 93) u112 112),Z1535,Z1535⟩,⟨(R u49 Z2491 49),(R Z6844 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3183,(R (R Z7588 u92 92) u94 94),Z3183,Z3183⟩⟩,⟨⟨Z724,(R (R Z4910 u78 78) u93 93),Z724,Z724⟩,⟨Z1780,Z5956,Z1780,Z1780⟩,⟨(R u84 Z2661 84),Z6966,(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3319,(R (R Z7740 u92 92) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u22 Z1100 22),(R Z5137 u78 78),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1995,(R Z6314 u94 94),Z1995,Z1995⟩,⟨Z2827,(R (R Z7128 u92 92) u94 94),Z2827,Z2827⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1167,(R (R (R Z5185 u48 48) u78 78) u112 112),Z1167,Z1167⟩,⟨Z2049,Z6406,Z2049,Z2049⟩,⟨(R Z2863 u24 24),(R Z7193 u94 94),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u65 Z232 65),Z4084,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1408 u92 92),(R (R (R Z5580 u48 48) u87 87) u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2270 107),Z6716,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3035 107),Z7478,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z505,(R (R Z4814 u72 72) u87 87),Z505,Z505⟩,⟨Z1586,Z5776,Z1586,Z1586⟩,⟨(R u113 Z2521 113),Z6878,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3236,Z7608,Z3236,Z3236⟩⟩,⟨⟨(R u16 Z794 16),(R Z5003 u93 93),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1864,Z6014,Z1864,Z1864⟩,⟨(R u113 Z2713 113),(R Z7005 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3418,(R Z7774 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1302 u93 93),(R Z5258 u93 93),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R Z2098 u72 72),Z6442,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u88 Z2884 88),(R Z7255 u92 92),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R (R Z4450 u48 48) u112 112),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R Z1435 u20 20),Z5639,(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u109 Z2316 109),Z6744,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3090,Z7518,Z3090,Z3090⟩⟩,⟨⟨(R u107 Z554 107),(R Z4860 u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1623 u87 87),(R (R Z5809 u48 48) u112 112),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2553 113),Z6915,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3266,Z7632,Z3266,Z3266⟩⟩,⟨⟨Z936,(R (R Z5048 u48 48) u112 112),Z936,Z936⟩,⟨(R u109 Z1925 109),Z6088,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2763,Z7023,Z2763,Z2763⟩,⟨Z3500,(R Z7791 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1319,Z5301,Z1319,Z1319⟩,⟨Z2202,(R Z6578 u94 94),Z2202,Z2202⟩,⟨Z2962,(R Z7414 u94 94),Z2962,Z2962⟩⟩,⟨⟨Z354,(R (R Z4676 u48 48) u112 112),Z354,Z354⟩,⟨Z1523,(R (R Z5682 u48 48) u112 112),Z1523,Z1523⟩,⟨(R u45 Z2338 45),(R Z6809 u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 Z3143 109),Z7555,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z618,(R Z4885 u72 72),Z618,Z618⟩,⟨Z1731,(R (R Z5856 u48 48) u112 112),Z1731,Z1731⟩,⟨(R u113 Z2616 113),Z6953,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3299,Z7725,Z3299,Z3299⟩⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R Z5111 u78 78) u87 87),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1983,Z6160,Z1983,Z1983⟩,⟨Z2796,Z7089,Z2796,Z2796⟩,⟨Z3574,Z7822,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z176,Z3878,Z176,Z176⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5541 u87 87) u93 93),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u107 Z2232 107),Z6664,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2989,(R Z7449 u92 92),Z2989,Z2989⟩⟩,⟨⟨Z459,(R Z4747 u72 72),Z459,Z459⟩,⟨(R u22 Z1539 22),(R (R (R Z5720 u48 48) u93 93) u112 112),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u49 Z2505 49),(R Z6850 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3189,(R Z7592 u92 92),Z3189,Z3189⟩⟩,⟨⟨Z764,(R Z4919 u78 78),Z764,Z764⟩,⟨(R u43 Z1789 43),Z5978,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2665,(R Z6983 u94 94),Z2665,Z2665⟩,⟨Z3326,(R Z7745 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u22 Z1104 22),(R (R Z5146 u78 78) u93 93),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2018,Z6336,Z2018,Z2018⟩,⟨(R Z2836 u87 87),(R Z7137 u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3633,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u22 Z1115 22),(R Z5155 u78 78),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2028,Z6352,Z2028,Z2028⟩,⟨Z2841,(R Z7142 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u84 Z187 84),Z3883,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1362,(R Z5552 u87 87),Z1362,Z1362⟩,⟨(R u107 Z2237 107),Z6682,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2994,(R Z7454 u94 94),Z2994,Z2994⟩⟩,⟨⟨Z478,(R (R Z4759 u72 72) u78 78),Z478,Z478⟩,⟨Z1575,(R (R (R Z5743 u48 48) u93 93) u112 112),Z1575,Z1575⟩,⟨(R u113 Z2510 113),(R Z6855 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3205,(R Z7597 u94 94),Z3205,Z3205⟩⟩,⟨⟨(R Z775 u80 80),Z4934,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u107 Z1828 107),(R Z5996 u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u84 Z2670 84),(R Z6994 u92 92),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3352,(R Z7758 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R (R (R Z1251 u72 72) u86 86) u87 87) 88),(R (R Z5224 u87 87) u93 93),(R u88 (R (R (R Z1251 u72 72) u86 86) u87 87) 88),(R u88 (R (R (R Z1251 u72 72) u86 86) u87 87) 88)⟩,⟨Z2056,Z6418,Z2056,Z2056⟩,⟨Z2868,(R Z7217 u92 92),Z2868,Z2868⟩⟩,⟨⟨Z247,(R (R (R Z4170 u48 48) u78 78) u112 112),Z247,Z247⟩,⟨Z1414,(R (R Z5593 u48 48) u112 112),Z1414,Z1414⟩,⟨(R u107 Z2278 107),Z6723,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3045 107),Z7488,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R (R Z4821 u48 48) u72 72) u87 87) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1591,(R (R Z5782 u48 48) u112 112),Z1591,Z1591⟩,⟨(R u49 Z2526 49),Z6888,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3246,Z7617,Z3246,Z3246⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5017,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1879,Z6050,Z1879,Z1879⟩,⟨(R u113 Z2725 113),Z7010,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3458,(R Z7779 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1308,(R Z5265 u93 93),Z1308,Z1308⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6534 u92 92) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2898 49),(R Z7261 u94 94),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z320,(R (R Z4496 u48 48) u112 112),Z320,Z320⟩,⟨Z1468,Z5647,Z1468,Z1468⟩,⟨(R u109 Z2322 109),Z6780,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3101 u92 92),(R Z7533 u94 94),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z565,(R Z4868 u72 72),Z565,Z565⟩,⟨(R u16 Z1631 16),(R (R Z5828 u48 48) u112 112),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2558 113),(R Z6937 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3275,(R Z7694 u92 92),Z3275,Z3275⟩⟩,⟨⟨Z962,(R (R Z5062 u78 78) u93 93),Z962,Z962⟩,⟨Z1956,Z6116,Z1956,Z1956⟩,⟨Z2777,Z7030,Z2777,Z2777⟩,⟨Z3517,(R Z7796 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1324,Z5310,Z1324,Z1324⟩,⟨(R u43 Z2213 43),(R Z6592 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2975,Z7420,Z2975,Z2975⟩⟩,⟨⟨(R u16 Z362 16),(R (R Z4702 u48 48) u112 112),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u22 Z1528 22),(R (R Z5698 u48 48) u112 112),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6814,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3171,Z7564,Z3171,Z3171⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4896 u48 48) u72 72) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1768,(R (R Z5865 u48 48) u112 112),Z1768,Z1768⟩,⟨(R Z2650 u20 20),Z6958,(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨(R Z3311 u112 112),(R (R Z7733 u92 92) u94 94),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨(R u22 Z1044 22),(R (R Z5127 u78 78) u93 93),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1988,Z6218,Z1988,Z1988⟩,⟨Z2810,Z7102,Z2810,Z2810⟩,⟨Z3585,Z7839,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3641,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1160,(R Z5171 u78 78),Z1160,Z1160⟩,⟨Z2038,(R Z6368 u94 94),Z2038,Z2038⟩,⟨Z2846,Z7152,Z2846,Z2846⟩⟩,⟨⟨(R u1 Z200 1),Z3890,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1371,(R Z5568 u87 87),Z1371,Z1371⟩,⟨(R u107 Z2241 107),Z6698,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2998,(R Z7458 u94 94),Z2998,Z2998⟩⟩,⟨⟨Z485,(R (R Z4765 u72 72) u78 78),Z485,Z485⟩,⟨Z1579,(R Z5750 u93 93),Z1579,Z1579⟩,⟨(R u113 Z2514 113),Z6866,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3209 u94 94),(R Z7601 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u16 Z780 16),(R (R Z4986 u48 48) u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1849,Z6004,Z1849,Z1849⟩,⟨(R u84 Z2674 84),(R Z6998 u92 92),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3373,(R Z7765 u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1273,(R Z5231 u87 87),Z1273,Z1273⟩,⟨Z2065,Z6428,Z2065,Z2065⟩,⟨(R u88 Z2875 88),(R Z7239 u94 94),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u22 Z267 22),(R (R Z4236 u48 48) u112 112),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1420,Z5611,Z1420,Z1420⟩,⟨(R u45 Z2309 45),Z6727,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3067,Z7495,Z3067,Z3067⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4825 u72 72) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1604,Z5789,Z1604,Z1604⟩,⟨(R u49 Z2530 49),Z6897,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3258,Z7623,Z3258,Z3258⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5025,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1886,(R Z6066 u94 94),Z1886,Z1886⟩,⟨(R u22 Z2747 22),Z7014,(R u22 Z2747 22),(R u22 Z2747 22)⟩,⟨Z3472,(R Z7783 u94 94),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1312,Z5276,Z1312,Z1312⟩,⟨Z2155,(R Z6548 u92 92),Z2155,Z2155⟩,⟨(R u113 Z2934 113),Z7286,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z344,Z4563,Z344,Z344⟩,⟨Z1488,Z5665,Z1488,Z1488⟩,⟨(R u109 Z2326 109),Z6789,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3105,(R Z7537 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z582 16),(R Z4873 u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1647 u24 24),(R (R Z5845 u48 48) u112 112),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u49 Z2588 49),Z6943,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3286,(R Z7699 u94 94),Z3286,Z3286⟩⟩,⟨⟨(R Z988 u87 87),(R (R (R Z5068 u48 48) u78 78) u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1973,(R Z6134 u94 94),Z1973,Z1973⟩,⟨(R Z2784 u86 86),Z7036,(R Z2784 u86 86),(R Z2784 u86 86)⟩,⟨Z3553,Z7804,Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z159,Z3861,Z159,Z159⟩,⟨Z1330,(R (R (R Z5527 u48 48) u87 87) u112 112),Z1330,Z1330⟩,⟨(R u43 Z2224 43),(R Z6600 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2982,Z7438,Z2982,Z2982⟩⟩,⟨⟨(R u16 Z371 16),Z4716,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1532,Z5705,Z1532,Z1532⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6833,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3180,Z7580,Z3180,Z3180⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4907 u78 78) u87 87),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1775,Z5869,Z1775,Z1775⟩,⟨(R Z2654 u20 20),Z6963,(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨(R Z3316 u112 112),(R (R Z7737 u92 92) u94 94),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R (R Z5133 u48 48) u78 78) u112 112),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1992,Z6300,Z1992,Z1992⟩,⟨Z2818,(R Z7119 u94 94),Z2818,Z2818⟩,⟨Z3591,Z7845,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1164,(R Z5181 u78 78),Z1164,Z1164⟩,⟨Z2046,Z6388,Z2046,Z2046⟩,⟨Z2854,Z7171,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4031 u48 48) u72 72) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1386,(R (R (R Z5577 u48 48) u87 87) u112 112),Z1386,Z1386⟩,⟨(R u43 Z2246 43),Z6712,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3028 107),Z7465,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z499,(R Z4776 u72 72),Z499,Z499⟩,⟨Z1583,(R (R Z5769 u48 48) u112 112),Z1583,Z1583⟩,⟨(R u113 Z2518 113),Z6872,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3232,Z7605,Z3232,Z3232⟩⟩,⟨⟨(R u16 Z788 16),Z4994,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1856,Z6008,Z1856,Z1856⟩,⟨(R u49 Z2694 49),(R Z7002 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3412,(R Z7771 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3763,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1283,(R Z5247 u93 93),Z1283,Z1283⟩,⟨Z2081,Z6436,Z2081,Z2081⟩,⟨(R u88 Z2881 88),(R (R Z7248 u92 92) u94 94),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R (R Z4404 u48 48) u87 87) u112 112),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1429,(R (R Z5620 u48 48) u112 112),Z1429,Z1429⟩,⟨(R u109 Z2313 109),Z6735,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3077,Z7499,Z3077,Z3077⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4844 u48 48) u72 72) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z5802 u48 48) u112 112),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2550 113),(R Z6908 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3263,Z7628,Z3263,Z3263⟩⟩,⟨⟨(R u84 Z924 84),Z5038,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u45 Z1892 45),Z6080,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u22 Z2754 22),Z7020,(R u22 Z2754 22),(R u22 Z2754 22)⟩,⟨Z3495,(R Z7788 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3826,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1316,Z5296,Z1316,Z1316⟩,⟨Z2178,(R Z6566 u92 92),Z2178,Z2178⟩,⟨Z2956,(R Z7402 u94 94),Z2956,Z2956⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4632 u48 48) u112 112),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1520,Z5672,Z1520,Z1520⟩,⟨(R u45 Z2335 45),Z6802,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3134 109),Z7548,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4880 u72 72),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5853 u48 48) u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2612 113),(R Z6950 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3294,(R Z7704 u94 94),Z3294,Z3294⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R Z5107 u78 78) u87 87),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1980,Z6152,Z1980,Z1980⟩,⟨Z2790,Z7079,Z2790,Z2790⟩,⟨Z3569,Z7813,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3874,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1343,(R (R Z5535 u87 87) u93 93),Z1343,Z1343⟩,⟨(R u107 Z2228 107),Z6638,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2986,(R (R Z7444 u92 92) u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z440 65),(R Z4743 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u22 Z1536 22),(R Z5714 u93 93),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u49 Z2496 49),(R Z6846 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3184,(R Z7589 u92 92),Z3184,Z3184⟩⟩,⟨⟨(R u16 Z732 16),(R Z4911 u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1781,Z5960,Z1781,Z1781⟩,⟨Z2662,Z6967,Z2662,Z2662⟩,⟨Z3320,(R Z7742 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u22 Z1101 22),(R (R Z5138 u78 78) u93 93),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1996,(R Z6316 u94 94),Z1996,Z1996⟩,⟨Z2830,(R Z7131 u92 92),Z2830,Z2830⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3683,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1168,(R (R (R Z5186 u48 48) u78 78) u112 112),Z1168,Z1168⟩,⟨Z2050,(R Z6410 u92 92),Z2050,Z2050⟩,⟨(R Z2864 u24 24),Z7196,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4102 u48 48) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1409 u92 92),(R Z5582 u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2271 107),Z6717,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3037 107),Z7479,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4815 u72 72) u87 87) u93 93),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1587,Z5777,Z1587,Z1587⟩,⟨Z2522,Z6879,Z2522,Z2522⟩,⟨Z3237,Z7609,Z3237,Z3237⟩⟩,⟨⟨(R u16 Z798 16),(R (R (R Z5007 u48 48) u93 93) u112 112),(R u16 Z798 16),(R u16 Z798 16)⟩,⟨Z1866,Z6034,Z1866,Z1866⟩,⟨(R u113 Z2714 113),(R Z7006 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3452,(R Z7775 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1304,(R Z5261 u93 93),Z1304,Z1304⟩,⟨(R (R Z2099 u72 72) u112 112),Z6446,(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨(R u88 Z2885 88),(R Z7256 u92 92),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z300,(R (R Z4452 u48 48) u112 112),Z300,Z300⟩,⟨(R Z1437 u20 20),(R (R Z5643 u48 48) u112 112),(R Z1437 u20 20),(R Z1437 u20 20)⟩,⟨(R u109 Z2317 109),Z6751,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3092,(R (R Z7522 u92 92) u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u107 Z556 107),(R Z4861 u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5810 u48 48) u112 112),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2554 113),Z6916,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3268,(R (R Z7688 u92 92) u94 94),Z3268,Z3268⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z5049 u48 48) u112 112),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u109 Z1930 109),Z6094,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2768,Z7024,Z2768,Z2768⟩,⟨Z3501,(R Z7792 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1320,(R (R Z5303 u48 48) u112 112),Z1320,Z1320⟩,⟨Z2203,(R Z6580 u94 94),Z2203,Z2203⟩,⟨Z2965,Z7415,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z355 16),(R (R Z4694 u48 48) u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u22 Z1524 22),Z5685,(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u45 Z2339 45),Z6810,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 Z3145 109),Z7556,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4887 u72 72),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1742,Z5857,Z1742,Z1742⟩,⟨(R u113 Z2617 113),Z6954,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3301,Z7726,Z3301,Z3301⟩⟩,⟨⟨(R u84 Z1031 84),(R (R Z5114 u78 78) u87 87),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1984,Z6168,Z1984,Z1984⟩,⟨Z2797,Z7091,Z2797,Z2797⟩,⟨Z3575,Z7828,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3879,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5544 u87 87),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u107 Z2233 107),Z6672,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2990,(R Z7450 u92 92),Z2990,Z2990⟩⟩,⟨⟨Z469,(R (R Z4751 u72 72) u78 78),Z469,Z469⟩,⟨Z1542,(R Z5722 u93 93),Z1542,Z1542⟩,⟨(R u113 Z2506 113),(R Z6851 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3195,(R Z7593 u92 92),Z3195,Z3195⟩⟩,⟨⟨Z767,(R Z4920 u78 78),Z767,Z767⟩,⟨(R u107 Z1815 107),Z5980,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2666,Z6984,Z2666,Z2666⟩,⟨Z3328,(R Z7746 u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u22 Z1105 22),(R (R Z5147 u78 78) u93 93),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2020,Z6340,Z2020,Z2020⟩,⟨(R Z2837 u87 87),(R Z7138 u94 94),(R Z2837 u87 87),(R Z2837 u87 87)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3635,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u22 Z1116 22) u24 24),(R (R (R Z5160 u48 48) u78 78) u112 112),(R (R u22 Z1116 22) u24 24),(R (R u22 Z1116 22) u24 24)⟩,⟨Z2029,(R Z6362 u92 92),Z2029,Z2029⟩,⟨Z2842,(R Z7143 u94 94),Z2842,Z2842⟩⟩,⟨⟨(R Z189 u72 72),Z3884,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1365,(R (R (R Z5554 u48 48) u87 87) u112 112),Z1365,Z1365⟩,⟨(R u107 Z2238 107),Z6690,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2995,(R Z7455 u94 94),Z2995,Z2995⟩⟩,⟨⟨Z480,(R (R Z4761 u72 72) u78 78),Z480,Z480⟩,⟨Z1576,(R (R (R Z5744 u48 48) u93 93) u112 112),Z1576,Z1576⟩,⟨(R u113 Z2511 113),Z6857,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3206 u94 94),(R Z7598 u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z776,Z4936,Z776,Z776⟩,⟨Z1833,Z5998,Z1833,Z1833⟩,⟨Z2671,(R Z6995 u92 92),Z2671,Z2671⟩,⟨Z3355,(R Z7759 u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1254,(R Z5225 u87 87),Z1254,Z1254⟩,⟨Z2059,Z6420,Z2059,Z2059⟩,⟨Z2869,(R Z7218 u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u22 Z261 22),(R (R (R Z4172 u48 48) u78 78) u112 112),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1416,Z5595,Z1416,Z1416⟩,⟨(R Z2294 u112 112),Z6724,(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3052,(R Z7491 u92 92),Z3052,Z3052⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4822 u72 72) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1592,Z5785,Z1592,Z1592⟩,⟨(R u49 Z2527 49),(R Z6891 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3250,Z7619,Z3250,Z3250⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5018,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1882,Z6058,Z1882,Z1882⟩,⟨(R u113 Z2726 113),Z7011,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3462,(R Z7780 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1309,(R Z5267 u93 93),Z1309,Z1309⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6536 u92 92) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2902 49),(R Z7262 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z321,(R (R (R Z4534 u48 48) u93 93) u112 112),Z321,Z321⟩,⟨Z1471,Z5648,Z1471,Z1471⟩,⟨(R u109 Z2323 109),(R Z6783 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3102 u92 92),(R Z7534 u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4869 u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u16 Z1637 16),(R (R Z5830 u48 48) u112 112),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2575,Z6940,Z2575,Z2575⟩,⟨Z3277,(R Z7695 u92 92),Z3277,Z3277⟩⟩,⟨⟨(R u84 Z970 84),(R Z5063 u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1962,Z6118,Z1962,Z1962⟩,⟨Z2781,Z7031,Z2781,Z2781⟩,⟨Z3519,Z7797,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1325,(R (R (R Z5516 u48 48) u87 87) u112 112),Z1325,Z1325⟩,⟨(R u43 Z2214 43),(R Z6594 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2976,Z7422,Z2976,Z2976⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4704 u48 48) u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1529,(R (R Z5699 u48 48) u112 112),Z1529,Z1529⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6816,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3173,Z7565,Z3173,Z3173⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R Z4897 u48 48) u72 72) u112 112),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1770,(R (R Z5866 u48 48) u112 112),Z1770,Z1770⟩,⟨(R Z2651 u20 20),Z6960,(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨(R Z3313 u112 112),(R (R Z7734 u92 92) u94 94),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨Z1068,(R Z5128 u78 78),Z1068,Z1068⟩,⟨Z1989,Z6226,Z1989,Z1989⟩,⟨Z2813,Z7103,Z2813,Z2813⟩,⟨Z3586,Z7841,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3653,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1161,(R (R (R Z5173 u48 48) u78 78) u112 112),Z1161,Z1161⟩,⟨Z2041,Z6382,Z2041,Z2041⟩,⟨Z2848,Z7158,Z2848,Z2848⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z3980 u72 72) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1381,(R Z5570 u87 87),Z1381,Z1381⟩,⟨Z2242,Z6700,Z2242,Z2242⟩,⟨(R u43 Z3005 43),(R Z7459 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z488,(R (R Z4766 u72 72) u78 78),Z488,Z488⟩,⟨Z1580,(R (R Z5756 u48 48) u112 112),Z1580,Z1580⟩,⟨(R u113 Z2515 113),Z6869,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3210 u94 94),(R Z7602 u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u16 Z782 16),Z4988,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1850,Z6005,Z1850,Z1850⟩,⟨Z2675,(R Z6999 u92 92),Z2675,Z2675⟩,⟨Z3375,(R Z7768 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1275,(R Z5233 u87 87),Z1275,Z1275⟩,⟨Z2068,Z6430,Z2068,Z2068⟩,⟨(R u88 Z2876 88),Z7242,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z269,(R (R Z4378 u87 87) u93 93),Z269,Z269⟩,⟨Z1423,(R (R Z5612 u48 48) u112 112),Z1423,Z1423⟩,⟨(R u45 Z2310 45),Z6728,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3070,Z7496,Z3070,Z3070⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4833 u48 48) u72 72) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1605,(R (R Z5791 u48 48) u112 112),Z1605,Z1605⟩,⟨(R u49 Z2531 49),Z6898,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3260,Z7625,Z3260,Z3260⟩⟩,⟨⟨Z883,Z5032,Z883,Z883⟩,⟨Z1887,(R Z6068 u94 94),Z1887,Z1887⟩,⟨Z2748,Z7016,Z2748,Z2748⟩,⟨Z3488,(R Z7784 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3821,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1313,(R (R Z5280 u48 48) u112 112),Z1313,Z1313⟩,⟨Z2175,(R Z6550 u92 92),Z2175,Z2175⟩,⟨(R u113 Z2937 113),Z7289,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z4570 u48 48) u112 112),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1489,(R (R Z5667 u48 48) u112 112),Z1489,Z1489⟩,⟨(R u109 Z2327 109),Z6793,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3108 45),(R Z7538 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4876 u72 72),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u88 Z1660 88),(R (R Z5846 u48 48) u112 112),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨(R u113 Z2602 113),Z6945,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R Z3290 u48 48),(R Z7701 u94 94),(R Z3290 u48 48),(R Z3290 u48 48)⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R Z5103 u78 78) u87 87),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1975,(R Z6136 u94 94),Z1975,Z1975⟩,⟨(R Z2785 u86 86),Z7069,(R Z2785 u86 86),(R Z2785 u86 86)⟩,⟨Z3555,Z7806,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3866,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1332,(R Z5531 u87 87),Z1332,Z1332⟩,⟨(R u43 Z2225 43),Z6610,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2983,Z7441,Z2983,Z2983⟩⟩,⟨⟨Z406,(R (R Z4733 u72 72) u78 78),Z406,Z406⟩,⟨(R u22 Z1533 22),(R Z5710 u93 93),(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6839 u92 92) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3181,Z7584,Z3181,Z3181⟩⟩,⟨⟨Z688,(R Z4908 u78 78),Z688,Z688⟩,⟨Z1778,Z5870,Z1778,Z1778⟩,⟨Z2659,Z6964,Z2659,Z2659⟩,⟨Z3317,(R (R Z7738 u92 92) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R (R Z1093 u86 86) u93 93),(R Z5135 u78 78),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z1993,Z6306,Z1993,Z1993⟩,⟨Z2819,Z7122,Z2819,Z2819⟩,⟨Z3593,Z7851,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1165,(R (R (R Z5183 u48 48) u78 78) u112 112),Z1165,Z1165⟩,⟨Z2047,Z6392,Z2047,Z2047⟩,⟨Z2857,Z7191,Z2857,Z2857⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4032 u48 48) u72 72) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1397,(R (R (R Z5578 u48 48) u87 87) u112 112),Z1397,Z1397⟩,⟨(R u43 Z2250 43),Z6713,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3031 107),Z7466,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z500,(R (R (R Z4779 u48 48) u72 72) u112 112),Z500,Z500⟩,⟨Z1584,Z5773,Z1584,Z1584⟩,⟨(R u113 Z2519 113),Z6873,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3234,Z7606,Z3234,Z3234⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4997 u48 48) u112 112),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1862,Z6010,Z1862,Z1862⟩,⟨(R u113 Z2708 113),(R Z7003 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3413,(R Z7772 u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1284,(R (R Z5253 u48 48) u112 112),Z1284,Z1284⟩,⟨Z2087,Z6438,Z2087,Z2087⟩,⟨(R u88 Z2882 88),(R Z7251 u92 92),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R Z4406 u87 87),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1432,Z5622,Z1432,Z1432⟩,⟨(R u109 Z2314 109),(R Z6739 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3079,Z7500,Z3079,Z3079⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R (R Z4854 u48 48) u72 72) u93 93) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5807 u48 48) u112 112),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2551 113),Z6912,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3264,Z7629,Z3264,Z3264⟩⟩,⟨⟨(R u84 Z925 84),(R (R Z5042 u48 48) u112 112),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u109 Z1918 109),Z6082,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2755,Z7021,Z2755,Z2755⟩,⟨Z3496,(R Z7789 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3829,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1317,(R (R Z5298 u48 48) u112 112),Z1317,Z1317⟩,⟨Z2196,(R Z6572 u94 94),Z2196,Z2196⟩,⟨Z2958,Z7412,Z2958,Z2958⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4656 u48 48) u112 112),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u22 Z1521 22),(R (R Z5675 u48 48) u112 112),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 Z2336 45),Z6807,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 Z3137 109),Z7550,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4882 u72 72),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5854 u48 48) u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2613 113),Z6951,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3295,Z7708,Z3295,Z3295⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z5108 u78 78) u87 87),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1981,Z6154,Z1981,Z1981⟩,⟨Z2791,Z7082,Z2791,Z2791⟩,⟨Z3570,Z7815,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3875,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1353,(R (R (R (R Z5537 u48 48) u87 87) u93 93) u112 112),Z1353,Z1353⟩,⟨(R u107 Z2229 107),Z6650,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2987,(R Z7445 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z449 65),(R Z4744 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u22 Z1537 22),(R Z5715 u93 93),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u49 Z2499 49),(R Z6848 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3185,(R Z7590 u92 92),Z3185,Z3185⟩⟩,⟨⟨Z750,(R Z4913 u78 78),Z750,Z750⟩,⟨Z1782,Z5974,Z1782,Z1782⟩,⟨(R u84 Z2663 84),Z6968,(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3322,(R Z7743 u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u22 Z1102 22),(R (R (R (R Z5143 u48 48) u78 78) u93 93) u112 112),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2006,Z6326,Z2006,Z2006⟩,⟨Z2834,(R Z7133 u92 92),Z2834,Z2834⟩,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3684,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1172 u24 24),(R Z5189 u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2052,(R Z6412 u92 92),Z2052,Z2052⟩,⟨(R Z2865 u24 24),Z7200,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4104 u48 48) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1410 u92 92),(R Z5583 u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2272 107),Z6718,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3041 107),Z7483,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4816 u72 72) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1588,(R (R Z5779 u48 48) u112 112),Z1588,Z1588⟩,⟨(R u49 Z2523 49),Z6880,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3238,Z7610,Z3238,Z3238⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5009 u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1875,Z6042,Z1875,Z1875⟩,⟨(R u113 Z2718 113),(R Z7007 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3454,(R Z7776 u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1305 u93 93),(R Z5262 u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R (R Z2100 u72 72) u112 112),Z6448,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨(R u88 Z2886 88),(R Z7257 u94 94),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z308,(R Z4470 u93 93),Z308,Z308⟩,⟨(R Z1438 u20 20),(R (R Z5644 u48 48) u112 112),(R Z1438 u20 20),(R Z1438 u20 20)⟩,⟨(R u109 Z2319 109),(R Z6755 u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3095,(R Z7527 u92 92),Z3095,Z3095⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4863 u48 48) u72 72) u112 112),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1625,(R (R Z5818 u48 48) u112 112),Z1625,Z1625⟩,⟨(R u113 Z2555 113),Z6933,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3269,(R Z7689 u92 92),Z3269,Z3269⟩⟩,⟨⟨(R Z958 u20 20),(R (R Z5050 u48 48) u112 112),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u109 Z1931 109),Z6098,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2771,Z7026,Z2771,Z2771⟩,⟨Z3503,(R Z7793 u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3843,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1321,(R (R Z5304 u48 48) u112 112),Z1321,Z1321⟩,⟨Z2204,(R Z6582 u94 94),Z2204,Z2204⟩,⟨Z2968,Z7417,Z2968,Z2968⟩⟩,⟨⟨Z357,(R (R Z4696 u48 48) u112 112),Z357,Z357⟩,⟨Z1525,(R (R Z5688 u48 48) u112 112),Z1525,Z1525⟩,⟨(R u109 Z2360 109),Z6811,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3153 u93 93),Z7557,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4889 u48 48) u72 72) u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1754,Z5858,Z1754,Z1754⟩,⟨Z2626,Z6955,Z2626,Z2626⟩,⟨Z3303,Z7728,Z3303,Z3303⟩⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (R Z5116 u78 78) u93 93),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1985,Z6182,Z1985,Z1985⟩,⟨Z2807,Z7092,Z2807,Z2807⟩,⟨Z3579,Z7829,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3880,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R (R Z5546 u48 48) u87 87) u112 112),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u107 Z2234 107),Z6674,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2991,(R Z7451 u92 92),Z2991,Z2991⟩⟩,⟨⟨Z471,(R (R (R Z4754 u72 72) u78 78) u87 87),Z471,Z471⟩,⟨Z1572,(R (R (R Z5727 u48 48) u93 93) u112 112),Z1572,Z1572⟩,⟨(R u113 Z2507 113),(R Z6852 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3196,(R Z7594 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R Z772 u80 80),Z4928,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u107 Z1818 107),(R Z5990 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u84 Z2667 84),Z6991,(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3333,(R Z7748 u92 92),Z3333,Z3333⟩⟩,⟨⟨(R u22 Z1112 22),(R Z5150 u78 78),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2021,Z6346,Z2021,Z2021⟩,⟨(R Z2838 u87 87),(R Z7139 u94 94),(R Z2838 u87 87),(R Z2838 u87 87)⟩,Z3615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29784 ok29784)
