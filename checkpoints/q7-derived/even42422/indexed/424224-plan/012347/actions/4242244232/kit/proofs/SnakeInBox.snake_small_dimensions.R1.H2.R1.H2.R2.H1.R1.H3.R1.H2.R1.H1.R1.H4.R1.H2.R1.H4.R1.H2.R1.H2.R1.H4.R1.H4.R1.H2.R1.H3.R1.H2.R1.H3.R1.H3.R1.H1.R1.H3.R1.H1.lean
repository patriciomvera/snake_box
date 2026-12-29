import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
set_option maxRecDepth 524288 in
private def s37100 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 217429) (lf 11291507836948) (lf 3589)) (node (lf 5299825684777029154) (lf 14595952257100) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17071663) (lf 14177439082526) (lf 17071663) (lf 17071663)) (node (lf 118467) (lf 8738942876680246) (lf 118467) (lf 118467))) (node (node (lf 4758336132710927364) (lf 42756112) (lf 23932729394) (lf 4758336132710927364)) (node (lf 14642600461) (lf 14591636559888) (lf 14642600461) (lf 14642600461)) (node (lf 101959) (lf 25786607656) (lf 101959) (lf 101959)) (node (lf 29679183) (lf 8458432386473032) (lf 29679183) (lf 29679183))) (node (node (lf 10884489737) (lf 14594742986782) (lf 14315691221028) (lf 10884489737)) (node (lf 6589012497) (lf 6062590089247768) (lf 6589012497) (lf 6589012497)) (node (lf 14919441935) (lf 8456779360922668) (lf 14919441935) (lf 14919441935)) (node (lf 65393337) (lf 11425702497288) (lf 65393337) (lf 65393337))) (node (node (lf 29173822089) (lf 27691621428) (lf 15966568216624) (lf 29173822089)) (node (lf 25684176535) (lf 17062862812184) (lf 25684176535) (lf 25684176535)) (node (lf 45639) (lf 8738941802938414) (lf 45639) (lf 45639)) (node (lf 202023) (lf 7329638200133644) (lf 202023) (lf 202023)))) (node (node (node (lf 83595) (lf 220075) (lf 11427313110036) (lf 83595)) (node (lf 7663276583) (lf 17074673999907) (lf 7663276583) (lf 7663276583)) (node (lf 25819966638) (lf 7050089782607902) (lf 25819966638) (lf 25819966638)) (node (lf 60132005) (lf 16518473613370) (lf 60132005) (lf 60132005))) (node (node (lf 44898955) (lf 30089971216) (lf 14319999819844) (lf 44898955)) (node (lf 8468586027) (lf 15230992) (lf 8468586027) (lf 8468586027)) (node (lf 14112033289) (lf 33317483560) (lf 14112033289) (lf 14112033289)) (node (lf 15195757161) (lf 8742244364378188) (lf 15195757161) (lf 15195757161))) (node (node (lf 11415071237) (lf 30107549736) (lf 12254362756134) (lf 11415071237)) (node (lf 5480321169996402704) (lf 20416319512) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 10892384841) (lf 8738941534502956) (lf 10892384841) (lf 10892384841)) (node (lf 26404414603328) (lf 7330462296989704) (lf 26404414603328) (lf 26404414603328))) (node (node (lf 81439) (lf 14592999467062) (lf 13080607619122) (lf 81439)) (node (lf 7664855593) (lf 8739763483875352) (lf 7664855593) (lf 7664855593)) (node (lf 23374409) (lf 8742240337846318) (lf 23374409) (lf 23374409)) (node (lf 197939) (lf 16374054811660) (lf 197939) (lf 197939)))) (node (node (node (lf 43324037) (lf 209263) (lf 15962810120212) (lf 43324037)) (node (lf 5335924988247821320) (lf 21216902160) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 25954185889) (lf 8458289310373918) (lf 25954185889) (lf 25954185889)) (node (lf 16267922985) (lf 17070915889210) (lf 16267922985) (lf 16267922985))) (node (node (lf 73231) (lf 13424765463576) (lf 11704351085604) (lf 73231)) (node (lf 14910508559) (lf 26862449680) (lf 14910508559) (lf 14910508559)) (node (lf 31325522569) (lf 16520352668712) (lf 31325522569) (lf 31325522569)) (node (lf 29663793) (lf 5991119685426184) (lf 29663793) (lf 29663793))) (node (node (lf 41759383) (lf 15416273438252) (lf 15965227110438) (lf 41759383)) (node (lf 5516420680164066322) (lf 7470927055968280) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 15192072777) (lf 7895890987624492) (lf 15192072777) (lf 15192072777)) (node (lf 208137) (lf 18281953288) (lf 208137) (lf 208137))) (node (node (lf 59064991) (lf 30115938362) (lf 16379960391736) (lf 59064991)) (node (lf 16255308313) (lf 13215362732062) (lf 16255308313) (lf 16255308313)) (node (lf 65385161) (lf 14594320924724) (lf 65385161) (lf 65385161)) (node (lf 209815) (lf 5992769758186510) (lf 209815) (lf 209815)))) (node (node (node (lf 52236935) (lf 213375) (lf 12666705834022) (lf 52236935)) (node (lf 88621) (lf 25786601488) (lf 88621) (lf 88621)) (node (lf 11427678725) (lf 14179318126632) (lf 11427678725) (lf 11427678725)) (node (lf 33483510473) (lf 7895481355115584) (lf 33483510473) (lf 33483510473))) (node (node (lf 27829018247) (lf 17068642594840) (lf 6697697108586532) (lf 27829018247)) (node (lf 23533014671) (lf 16519547359248) (lf 23533014671) (lf 23533014671)) (node (lf 14651005509) (lf 8456229605104684) (lf 14651005509) (lf 14651005509)) (node (lf 126583) (lf 13490527963144) (lf 126583) (lf 126583))) (node (node (lf 5047131659050690568) (lf 14044991363118) (lf 16378081343530) (lf 5047131659050690568)) (node (lf 8201194005) (lf 14588952209432) (lf 8201194005) (lf 8201194005)) (node (lf 16520780028104) (lf 12530313882670) (lf 16520780028104) (lf 16520780028104)) (node (lf 217369) (lf 5780013988191244) (lf 217369) (lf 217369))) (node (node (lf 91811) (lf 15419385626688) (lf 16383181627452) (lf 91811)) (node (lf 11052161512006682) (lf 8456090287101982) (lf 11052161512006682) (lf 11052161512006682)) (node (lf 59093200) (lf 16520352668724) (lf 59093200) (lf 59093200)) (node (lf 209227) (lf 8386131711779854) (lf 209227) (lf 209227))))) (node (node (node (node (lf 9735) (lf 214359) (lf 12665897381908) (lf 9735)) (node (lf 24607805063) (lf 16520106008652) (lf 24607805063) (lf 24607805063)) (node (lf 16545335) (lf 17063668115486) (lf 16545335) (lf 16545335)) (node (lf 117349) (lf 8458429970553910) (lf 117349) (lf 117349))) (node (node (lf 27017941637) (lf 42759184) (lf 16379168218162) (lf 27017941637)) (node (lf 14645746189) (lf 23367539728) (lf 14645746189) (lf 14645746189)) (node (lf 60658375) (lf 30089963560) (lf 60658375) (lf 60658375)) (node (lf 29138479) (lf 8459669337063496) (lf 29138479) (lf 29138479))) (node (node (lf 9575653213215752) (lf 16518888349726) (lf 16377276061732) (lf 9575653213215752)) (node (lf 15179472401) (lf 6766277536267288) (lf 15179472401) (lf 15179472401)) (node (lf 11759150178276366) (lf 14041878656044) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 61039) (lf 11425715080200) (lf 61039) (lf 61039))) (node (node (lf 7612489329617032) (lf 30115938356) (lf 13080351243312) (lf 7612489329617032)) (node (lf 25683650215) (lf 7472301445513240) (lf 25683650215) (lf 25683650215)) (node (lf 36375) (lf 8739491558756398) (lf 36375) (lf 36375)) (node (lf 216361) (lf 11701117277196) (lf 216361) (lf 216361)))) (node (node (node (lf 6836920372497540) (lf 201065) (lf 6486038971179028) (lf 6836920372497540)) (node (lf 14107824679) (lf 11840162639888) (lf 14107824679) (lf 14107824679)) (node (lf 98881) (lf 7894514719031326) (lf 98881) (lf 98881)) (node (lf 29150759) (lf 15420031537210) (lf 29150759) (lf 29150759))) (node (node (lf 9432437527680004) (lf 32263430160) (lf 11429460593700) (lf 9432437527680004)) (node (lf 14911036967) (lf 27669325840) (lf 14911036967) (lf 14911036967)) (node (lf 5912387943877871624) (lf 14594320924712) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29679209) (lf 8741145121177678) (lf 29679209) (lf 29679209))) (node (node (lf 40184453) (lf 11980317154348) (lf 7331016079339558) (lf 40184453)) (node (lf 32392961709) (lf 14588952203288) (lf 32392961709) (lf 32392961709)) (node (lf 13040393801) (lf 7895066353897516) (lf 13040393801) (lf 13040393801)) (node (lf 201987) (lf 6697281033626632) (lf 201987) (lf 201987))) (node (node (lf 19662099983374) (lf 16518894641206) (lf 6909217538604082) (lf 19662099983374)) (node (lf 7664849433) (lf 8739900922829848) (lf 7664849433) (lf 7664849433)) (node (lf 31769177) (lf 15417615608884) (lf 31769177) (lf 31769177)) (node (lf 213303) (lf 14312469995532) (lf 213303) (lf 213303)))) (node (node (node (lf 51714693) (lf 211321) (lf 11704364717092) (lf 51714693)) (node (lf 7931188747) (lf 13215362726928) (lf 7931188747) (lf 7931188747)) (node (lf 25953923248) (lf 7895889108576286) (lf 25953923248) (lf 25953923248)) (node (lf 16270021161) (lf 7191381591232576) (lf 16270021161) (lf 16270021161))) (node (node (lf 10611335695) (lf 13426107645976) (lf 6697147352768548) (lf 10611335695)) (node (lf 5444222897720151054) (lf 33317483536) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 31329718921) (lf 16522768597032) (lf 31329718921) (lf 31329718921)) (node (lf 32407659185) (lf 8383657005292552) (lf 32407659185) (lf 32407659185))) (node (node (lf 48049811) (lf 17065558470700) (lf 6697148158074922) (lf 48049811)) (node (lf 24474633362) (lf 11977603701784) (lf 24474633362) (lf 24474633362)) (node (lf 6056784125626454032) (lf 8741140557774892) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 206093) (lf 8175849306094600) (lf 206093) (lf 206093))) (node (node (lf 50676377) (lf 33337176122) (lf 15967643029560) (lf 50676377)) (node (lf 33470902967) (lf 16513910198302) (lf 33470902967) (lf 33470902967)) (node (lf 47691) (lf 14045636759604) (lf 47691) (lf 47691)) (node (lf 217409) (lf 6204150870201358) (lf 217409) (lf 217409)))) (node (node (node (lf 43855495) (lf 221567) (lf 12254925841450) (lf 43855495)) (node (lf 14642600491) (lf 28476198928) (lf 14642600491) (lf 14642600491)) (node (lf 5840189336398889988) (lf 17065547159592) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 17073763371208) (lf 8458843629594688) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 14179603649670) (lf 12528863702046) (lf 8386546981433380) (lf 14179603649670)) (node (lf 32123999887) (lf 16520084232208) (lf 32123999887) (lf 32123999887)) (node (lf 14649952781) (lf 13217241786412) (lf 14649952781) (lf 14649952781)) (node (lf 65400551) (lf 5992631513925640) (lf 65400551) (lf 65400551))) (node (node (lf 20574972553) (lf 15416559452206) (lf 8389846321647658) (lf 20574972553)) (node (lf 7664854567) (lf 6767926803721240) (lf 7664854567) (lf 7664854567)) (node (lf 43603) (lf 8456779629358126) (lf 43603) (lf 43603)) (node (lf 213279) (lf 11291505739788) (lf 213279) (lf 213279))) (node (node (lf 5262036981152760836) (lf 17068653080640) (lf 7331843934292030) (lf 5262036981152760836)) (node (lf 8740173357) (lf 11978410581022) (lf 8740173357) (lf 8740173357)) (node (lf 30255718560) (lf 17070915889204) (lf 30255718560) (lf 30255718560)) (node (lf 216397) (lf 8386544028643342) (lf 216397) (lf 216397))))) (node (node (node (node (lf 75397) (lf 210267) (lf 5992633124538388) (lf 75397)) (node (lf 15829952974498) (lf 16520374444110) (lf 15829952974498) (lf 15829952974498)) (node (lf 8470158879) (lf 8456777481874462) (lf 8470158879) (lf 8470158879)) (node (lf 28625477) (lf 8459666921144374) (lf 28625477) (lf 28625477))) (node (node (lf 13764332424324) (lf 25812566032) (lf 27959271484) (lf 13764332424324)) (node (lf 23801973389) (lf 13767268129808) (lf 23801973389) (lf 23801973389)) (node (lf 60657287) (lf 13218583964712) (lf 60657287) (lf 60657287)) (node (lf 32409231023) (lf 7895482965728332) (lf 32409231023) (lf 32409231023))) (node (node (lf 47000211) (lf 26217568296) (lf 8174478943081510) (lf 47000211)) (node (lf 15183667757) (lf 7469964983286808) (lf 15183667757) (lf 15183667757)) (node (lf 32132931215) (lf 16515789255724) (lf 32132931215) (lf 32132931215)) (node (lf 62049) (lf 6696731277808648) (lf 62049) (lf 62049))) (node (node (lf 15480339) (lf 33337176116) (lf 8389847126954032) (lf 15480339)) (node (lf 6697699689188502) (lf 7261744967225368) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 126681) (lf 8739766436665390) (lf 126681) (lf 126681)) (node (lf 207147) (lf 12113446723596) (lf 207147) (lf 207147)))) (node (node (node (lf 18092549) (lf 199021) (lf 6697282644239380) (lf 18092549)) (node (lf 14105727525) (lf 13214557417488) (lf 14105727525) (lf 14105727525)) (node (lf 8740696625) (lf 7261745772531742) (lf 8740696625) (lf 8740696625)) (node (lf 61197991) (lf 15420568410170) (lf 61197991) (lf 61197991))) (node (node (lf 9434640309031940) (lf 13421544225816) (lf 11429473176612) (lf 9434640309031940)) (node (lf 8468059687) (lf 33317480464) (lf 8468059687) (lf 8468059687)) (node (lf 31327621831) (lf 14183076237352) (lf 31327621831) (lf 31327621831)) (node (lf 29679153) (lf 8742247048732768) (lf 29679153) (lf 29679153))) (node (node (lf 14588969297028) (lf 26217575468) (lf 13491315439654) (lf 14588969297028)) (node (lf 32258743468) (lf 6133920906631192) (lf 32258743468) (lf 32258743468)) (node (lf 13040393745) (lf 7473128763594796) (lf 13040393745) (lf 13040393745)) (node (lf 209815) (lf 6908799584595976) (lf 209815) (lf 209815))) (node (node (lf 25677344399) (lf 26894700602) (lf 7331842323679282) (lf 25677344399)) (node (lf 8739121689) (lf 8459662894612504) (lf 8739121689) (lf 8739121689)) (node (lf 31765017) (lf 27400369204) (lf 31765017) (lf 31765017)) (node (lf 201017) (lf 21512091662) (lf 201017) (lf 201017)))) (node (node (node (lf 69127) (lf 217465) (lf 22053681188) (lf 69127)) (node (lf 5372024290913567754) (lf 15414394371088) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 25952346272) (lf 8741138678726686) (lf 25952346272) (lf 25952346272)) (node (lf 6489131342348980264) (lf 8458018995867712) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 10615537167) (lf 14182424550424) (lf 6486178557617188) (lf 10615537167)) (node (lf 32124526251) (lf 14594320924688) (lf 32124526251) (lf 32124526251)) (node (lf 8177644761352328) (lf 6415536008748076) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 32408969392) (lf 11291504691208) (lf 32408969392) (lf 32408969392))) (node (node (lf 6414433838244998) (lf 23396643886) (lf 12254912209962) (lf 6414433838244998)) (node (lf 7664330277) (lf 7259958260816920) (lf 7664330277) (lf 7664330277)) (node (lf 30253883081) (lf 13217510221870) (lf 30253883081) (lf 30253883081)) (node (lf 211217) (lf 8176261622958088) (lf 211217) (lf 211217))) (node (node (lf 15418974878872) (lf 13770118172736) (lf 25529711676) (lf 15418974878872)) (node (lf 33336423094) (lf 6415396690745374) (lf 33336423094) (lf 33336423094)) (node (lf 38427) (lf 17069305270324) (lf 38427) (lf 38427)) (node (lf 202053) (lf 8174475721856014) (lf 202053) (lf 202053)))) (node (node (node (lf 5507387911) (lf 21917347856) (lf 22859012138) (lf 5507387911)) (node (lf 8199099917) (lf 11980286482448) (lf 8199099917) (lf 8199099917)) (node (lf 27567426181) (lf 13217510218792) (lf 27567426181) (lf 27567426181)) (node (lf 28628523) (lf 8742242753765440) (lf 28628523) (lf 28628523))) (node (node (lf 6581132813) (lf 13216058474526) (lf 15964957603876) (lf 6581132813)) (node (lf 32128196239) (lf 17070110579728) (lf 32128196239) (lf 32128196239)) (node (lf 5984586550283110412) (lf 14591636564012) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 127609) (lf 6696318960945160) (lf 127609) (lf 127609))) (node (node (lf 24870465161) (lf 17068648362030) (lf 12255717516336) (lf 24870465161)) (node (lf 5588619561984091174) (lf 8738251655375896) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 11969020535546948) (lf 15416541869102) (lf 11969020535546948) (lf 11969020535546948)) (node (lf 220447) (lf 13490529011724) (lf 220447) (lf 220447))) (node (node (lf 5263726381305709572) (lf 14595423774792) (lf 15968448335934) (lf 5263726381305709572)) (node (lf 11122667829094444) (lf 7471065300229150) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 54887) (lf 13218583966774) (lf 54887) (lf 54887)) (node (lf 215375) (lf 15962004813838) (lf 215375) (lf 215375))))) (node (node (node (node (lf 75399) (lf 211297) (lf 6696320571557908) (lf 75399)) (node (lf 6587436581) (lf 17070927179860) (lf 6587436581) (lf 6587436581)) (node (lf 25954184879) (lf 14039999607838) (lf 25954184879) (lf 25954184879)) (node (lf 61196997) (lf 14044563013690) (lf 61196997) (lf 61196997))) (node (node (lf 3938827) (lf 27691621392) (lf 13494560786494) (lf 3938827)) (node (lf 23264315532) (lf 15416541862928) (lf 23264315532) (lf 23264315532)) (node (lf 9816541705) (lf 25786610728) (lf 9816541705) (lf 9816541705)) (node (lf 16524812852398) (lf 8458845240207436) (lf 16524812852398) (lf 16524812852398))) (node (node (lf 7120103955) (lf 25812566056) (lf 7330466323521574) (lf 7120103955)) (node (lf 15179469329) (lf 11840162648088) (lf 15179469329) (lf 15179469329)) (node (lf 31998451342) (lf 7261197895761964) (lf 31998451342) (lf 31998451342)) (node (lf 49729) (lf 11700592989192) (lf 49729) (lf 49729))) (node (node (lf 82068) (lf 13426115510326) (lf 6908805221740594) (lf 82068)) (node (lf 8668436978551958) (lf 8739488605966360) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 126615) (lf 8458841213675566) (lf 126615) (lf 126615)) (node (lf 198961) (lf 13075507345420) (lf 198961) (lf 198961)))) (node (node (node (lf 18098693) (lf 209261) (lf 7331013663420436) (lf 18098693)) (node (lf 7663276553) (lf 14588952195088) (lf 7663276553) (lf 7663276553)) (node (lf 17070641) (lf 8739489411272734) (lf 17070641) (lf 17070641)) (node (lf 64868007) (lf 16520352668730) (lf 64868007) (lf 64868007))) (node (node (lf 45423237) (lf 11979106311192) (lf 6485628801799204) (lf 45423237)) (node (lf 14914706987) (lf 15417615608848) (lf 14914706987) (lf 14914706987)) (node (lf 31327621829) (lf 17069305270312) (lf 31327621829) (lf 31327621829)) (node (lf 29678161) (lf 9638996088840) (lf 29678161) (lf 29678161))) (node (node (lf 8138259) (lf 13770112929836) (lf 16377544472614) (lf 8138259)) (node (lf 91699) (lf 6767239608948760) (lf 91699) (lf 91699)) (node (lf 10891858449) (lf 7473266202549292) (lf 10891858449) (lf 10891858449)) (node (lf 198921) (lf 13074970474504) (lf 198921) (lf 198921))) (node (node (lf 13078217174158) (lf 27700010042) (lf 13493731358776) (lf 13078217174158)) (node (lf 16255314457) (lf 11978407432222) (lf 16255314457) (lf 16255314457)) (node (lf 56994457) (lf 33317483572) (lf 56994457) (lf 56994457)) (node (lf 220475) (lf 5992632319232014) (lf 220475) (lf 220475)))) (node (node (node (lf 18619911) (lf 201607) (lf 15964972306468) (lf 18619911)) (node (lf 23399061154) (lf 23365963792) (lf 23399061154) (lf 23399061154)) (node (lf 101059) (lf 12530044393512) (lf 101059) (lf 101059)) (node (lf 32407670473) (lf 7895343916161088) (lf 32407670473) (lf 32407670473))) (node (node (lf 27824823947) (lf 16514591809560) (lf 7330603494040612) (lf 27824823947)) (node (lf 25682075279) (lf 14045636759568) (lf 25682075279) (lf 25682075279)) (node (lf 5948486421909898250) (lf 7189592200469548) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 127717) (lf 12253577372680) (lf 127717) (lf 127717))) (node (node (lf 7656974857) (lf 13426113413166) (lf 13491852310570) (lf 7656974857)) (node (lf 7126927893) (lf 8737701899557912) (lf 7126927893) (lf 7126927893)) (node (lf 32401365705) (lf 14591904999470) (lf 32401365705) (lf 32401365705)) (node (lf 220433) (lf 8388192490790920) (lf 220433) (lf 220433))) (node (node (lf 26147) (lf 14182435036224) (lf 26335021116) (lf 26147)) (node (lf 8471737907) (lf 7189452882466846) (lf 8471737907) (lf 8471737907)) (node (lf 24422989) (lf 16520084232244) (lf 24422989) (lf 24422989)) (node (lf 213321) (lf 7330463102296078) (lf 213321) (lf 213321)))) (node (node (node (lf 9804456457) (lf 21223980048) (lf 13080364874800) (lf 9804456457)) (node (lf 6588484109) (lf 13217241782288) (lf 6588484109) (lf 6588484109)) (node (lf 7473132551373956) (lf 15416541862952) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 12814822679300172) (lf 8458294947518536) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 10884489743) (lf 14040692201502) (lf 8175853064191012) (lf 10884489743)) (node (lf 8386960790473870) (lf 16522768597008) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 54631052) (lf 12530045447212) (lf 54631052) (lf 54631052)) (node (lf 65400553) (lf 8385168833792008) (lf 65400553) (lf 65400553))) (node (node (lf 29173822101) (lf 25812566068) (lf 8175442357940272) (lf 29173822101)) (node (lf 24878343847) (lf 14176633779224) (lf 24878343847) (lf 24878343847)) (node (lf 56994453) (lf 7190829419495470) (lf 56994453) (lf 56994453)) (node (lf 207141) (lf 6203738284902412) (lf 207141) (lf 207141))) (node (node (lf 30644978820) (lf 17069316567112) (lf 16386402867304) (lf 30644978820)) (node (lf 8740697631) (lf 21221632030) (lf 8740697631) (lf 8740697631)) (node (lf 6381115388755739682) (lf 7050093003833398) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 203089) (lf 8175850111400974) (lf 203089) (lf 203089)))))) (node (node (node (node (node (lf 5637) (lf 218453) (lf 11428946791444) (lf 5637)) (node (lf 5299825134215644166) (lf 14595960645708) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17071647) (lf 14589757515806) (lf 17071647) (lf 17071647)) (node (lf 118435) (lf 8458017653690422) (lf 118435) (lf 118435))) (node (node (lf 4758337232222555140) (lf 17590288) (lf 13080633310258) (lf 4758337232222555140)) (node (lf 8199096845) (lf 15416273426448) (lf 8199096845) (lf 8199096845)) (node (lf 20746823) (lf 26862446632) (lf 20746823) (lf 20746823)) (node (lf 29679151) (lf 8739907365280840) (lf 29679151) (lf 29679151))) (node (node (lf 9575649051678728) (lf 15415081746462) (lf 8388196248887332) (lf 9575649051678728)) (node (lf 8737021481) (lf 6132958833949720) (lf 8737021481) (lf 8737021481)) (node (lf 14918913551) (lf 8738254339730476) (lf 14918913551) (lf 14918913551)) (node (lf 65385145) (lf 6696456399899656) (lf 65385145) (lf 65385145))) (node (node (lf 6484940155332744) (lf 27700010036) (lf 23650662448) (lf 6484940155332744)) (node (lf 33201943223) (lf 7050088977301528) (lf 33201943223) (lf 33201943223)) (node (lf 45591) (lf 7472854154121262) (lf 45591) (lf 45591)) (node (lf 204071) (lf 11288812996620) (lf 204071) (lf 204071)))) (node (node (node (lf 99979) (lf 221537) (lf 6204151675507732) (lf 99979)) (node (lf 6587436553) (lf 17074673999939) (lf 6587436553) (lf 6587436553)) (node (lf 25819966622) (lf 7190827272011806) (lf 25819966622) (lf 25819966622)) (node (lf 118375) (lf 17068231524410) (lf 118375) (lf 118375))) (node (node (lf 44899979) (lf 30115938320) (lf 5992772710976548) (lf 44899979)) (node (lf 14911036971) (lf 25786607632) (lf 14911036971) (lf 14911036971)) (node (lf 14114132489) (lf 13769684058152) (lf 14114132489) (lf 14114132489)) (node (lf 29679213) (lf 8458845508642894) (lf 29679213) (lf 29679213))) (node (node (lf 11422413333) (lf 30115938344) (lf 6697285060158502) (lf 11422413333)) (node (lf 5480322201191733264) (lf 13214557425688) (lf 5480322201191733264) (lf 5480322201191733264)) (node (lf 13040393805) (lf 7191378906877996) (lf 13040393805) (lf 13040393805)) (node (lf 197891) (lf 8174887233413128) (lf 197891) (lf 197891))) (node (node (lf 19657937923086) (lf 15417633194038) (lf 14317562918962) (lf 19657937923086)) (node (lf 7664855577) (lf 7473263518194712) (lf 7664855577) (lf 7664855577)) (node (lf 31765077) (lf 24442858548) (lf 31765077) (lf 31765077)) (node (lf 202035) (lf 8175849842965516) (lf 202035) (lf 202035)))) (node (node (node (lf 51712645) (lf 218023) (lf 19892566036) (lf 51712645)) (node (lf 5335924988247820296) (lf 11840967949328) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 25954181793) (lf 8739764289181726) (lf 25954181793) (lf 25954181793)) (node (lf 16267921993) (lf 16522768597050) (lf 16267921993) (lf 16267921993))) (node (node (lf 4165213707) (lf 21917365272) (lf 6274934884556836) (lf 4165213707)) (node (lf 14914706959) (lf 28476208144) (lf 14914706959) (lf 14914706959)) (node (lf 31329723081) (lf 17070110579752) (lf 31329723081) (lf 31329723081)) (node (lf 32409244369) (lf 6483700898339848) (lf 32409244369) (lf 32409244369))) (node (node (lf 40185479) (lf 15419380383788) (lf 8389845784776742) (lf 40185479)) (node (lf 5516420955041973266) (lf 7893139524179992) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 13040390673) (lf 8458840945240108) (lf 13040390673) (lf 13040390673)) (node (lf 198925) (lf 16373517940744) (lf 198925) (lf 198925))) (node (node (lf 25946308249) (lf 32255041594) (lf 7331430812122168) (lf 25946308249)) (node (lf 5624718865320142888) (lf 13765120643102) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 56988313) (lf 15418957791284) (lf 56988313) (lf 56988313)) (node (lf 211265) (lf 11426507803662) (lf 211265) (lf 211265)))) (node (node (node (lf 39657095) (lf 215423) (lf 22322116646) (lf 39657095)) (node (lf 6588487205) (lf 26862440464) (lf 6588487205) (lf 6588487205)) (node (lf 13578312261) (lf 14591636559912) (lf 13578312261) (lf 13578312261)) (node (lf 8742248285587656) (lf 8458431312731200) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 27829026447) (lf 26213896222) (lf 7331015810904100) (lf 27829026447)) (node (lf 32123999911) (lf 17069305270288) (lf 32123999911) (lf 32123999911)) (node (lf 10891856397) (lf 8737704583912492) (lf 10891856397) (lf 10891856397)) (node (lf 62071) (lf 14315161690120) (lf 62071) (lf 62071))) (node (node (lf 9857679021583368) (lf 14179608861742) (lf 6909216464862250) (lf 9857679021583368)) (node (lf 10840917302076436) (lf 15413589075992) (lf 10840917302076436) (lf 10840917302076436)) (node (lf 16522794081484) (lf 6767929756511278) (lf 16522794081484) (lf 16522794081484)) (node (lf 218393) (lf 9776971914252) (lf 218393) (lf 218393))) (node (node (lf 84517) (lf 16518487007296) (lf 31166877756) (lf 84517)) (node (lf 11052161512002586) (lf 8737565265909790) (lf 11052161512002586) (lf 11052161512002586)) (node (lf 30255718560) (lf 17070110579764) (lf 30255718560) (lf 30255718560)) (node (lf 211277) (lf 12663458394126) (lf 211277) (lf 211277))))) (node (node (node (node (lf 4650039322884967428) (lf 217431) (lf 21513664532) (lf 4650039322884967428)) (node (lf 31052357287) (lf 17069861826636) (lf 31052357287) (lf 31052357287)) (node (lf 8471207455) (lf 12528166399006) (lf 8471207455) (lf 8471207455)) (node (lf 28627557) (lf 8739904949361718) (lf 28627557) (lf 28627557))) (node (node (lf 20437077124) (lf 17593360) (lf 24738035768) (lf 20437077124)) (node (lf 23801976485) (lf 12530312829968) (lf 23801976485) (lf 23801976485)) (node (lf 52792967) (lf 32241641512) (lf 52792967) (lf 52792967)) (node (lf 6597218146260130862) (lf 8741144315871304) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 9575653213214728) (lf 17064349200414) (lf 6485629070234662) (lf 9575653213214728)) (node (lf 8737020457) (lf 7047752515075096) (lf 8737020457) (lf 8737020457)) (node (lf 11759150178274318) (lf 14179318133804) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 56895) (lf 8385306272746504) (lf 56895) (lf 56895))) (node (node (lf 7612490269928584) (lf 32255041588) (lf 8177091625394224) (lf 7612490269928584)) (node (lf 25683650199) (lf 7894513913724952) (lf 25683650199) (lf 25683650199)) (node (lf 60951) (lf 7262022797924398) (lf 60951) (lf 60951)) (node (lf 197931) (lf 6696731814679564) (lf 197931) (lf 197931)))) (node (node (node (lf 68101) (lf 202089) (lf 12114507882516) (lf 68101)) (node (lf 14103629321) (lf 11977602117648) (lf 14103629321) (lf 14103629321)) (node (lf 8740698681) (lf 8457464676646942) (lf 8740698681) (lf 8740698681)) (node (lf 62771943) (lf 16519547359290) (lf 62771943) (lf 62771943))) (node (node (lf 9434636550935556) (lf 33317488144) (lf 6696460157996068) (lf 9434636550935556)) (node (lf 8468585999) (lf 28476205072) (lf 8468585999) (lf 8468585999)) (node (lf 28104298181) (lf 15418957791272) (lf 28104298181) (lf 28104298181)) (node (lf 15195755089) (lf 8742244632813646) (lf 15195755089) (lf 15195755089))) (node (node (lf 55915157) (lf 12530072972332) (lf 8175441015762982) (lf 55915157)) (node (lf 32397157039) (lf 15413589069848) (lf 32397157039) (lf 32397157039)) (node (lf 15187877449) (lf 8458016311513132) (lf 15187877449) (lf 15187877449)) (node (lf 203659) (lf 7330599735944200) (lf 203659) (lf 203659))) (node (node (lf 10066995192540174) (lf 25812566074) (lf 7331430006815794) (lf 10066995192540174)) (node (lf 16255315497) (lf 7895888303269912) (lf 16255315497) (lf 16255315497)) (node (lf 25473561) (lf 16517131430964) (lf 25473561) (lf 25473561)) (node (lf 214327) (lf 6273007786403854) (lf 214327) (lf 214327)))) (node (node (node (lf 43330181) (lf 213369) (lf 12116681580580) (lf 43330181)) (node (lf 5370334616419582986) (lf 13765120637968) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 25953923232) (lf 8458839066191902) (lf 25953923232) (lf 25953923232)) (node (lf 15194165801) (lf 7261750335934528) (lf 15194165801) (lf 15194165801))) (node (node (lf 10615529999) (lf 14040690628632) (lf 7330466055086116) (lf 10615529999)) (node (lf 23802500775) (lf 13769684058128) (lf 23802500775) (lf 23802500775)) (node (lf 8177645701663940) (lf 17072526508072) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 32408981712) (lf 10188751906824) (lf 32408981712) (lf 32408981712))) (node (node (lf 41758343) (lf 17068647837740) (lf 12117473255466) (lf 41758343)) (node (lf 47006866) (lf 6415533324393496) (lf 47006866) (lf 47006866)) (node (lf 28105874121) (lf 8742240069410860) (lf 28105874121) (lf 28105874121)) (node (lf 197903) (lf 13074982534152) (lf 197903) (lf 197903))) (node (node (lf 59064985) (lf 13769684058147) (lf 13494536666172) (lf 59064985)) (node (lf 33468804761) (lf 17063668109342) (lf 33468804761) (lf 33468804761)) (node (lf 47643) (lf 14183076237364) (lf 47643) (lf 47643)) (node (lf 219457) (lf 6485625849009166) (lf 219457) (lf 219457)))) (node (node (node (lf 52252295) (lf 199041) (lf 12667242704938) (lf 52252295)) (node (lf 8199099941) (lf 30089957392) (lf 8199099941) (lf 8199099941)) (node (lf 5840189336935760900) (lf 23367539752) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 17074703682760) (lf 8740318608402496) (lf 17074703682760) (lf 17074703682760))) (node (node (lf 14179607584394) (lf 13424767036446) (lf 13078728570916) (lf 14179607584394)) (node (lf 25681546895) (lf 17069842143248) (lf 25681546895) (lf 25681546895)) (node (lf 5984022775292528652) (lf 13766999697452) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 65400503) (lf 6203737748031496) (lf 65400503) (lf 65400503))) (node (node (lf 24870465173) (lf 15419380908078) (lf 6486180168229936) (lf 24870465173)) (node (lf 8470687271) (lf 7260508016634904) (lf 8470687271) (lf 8470687271)) (node (lf 58963) (lf 8738254608165934) (lf 58963) (lf 58963)) (node (lf 215327) (lf 11703822603276) (lf 215327) (lf 215327))) (node (node (lf 5263726381306497570) (lf 14045667956808) (lf 8176268870715454) (lf 5263726381306497570)) (node (lf 8202775085) (lf 6767377853209630) (lf 8202775085) (lf 8202775085)) (node (lf 52837) (lf 16522768597044) (lf 52837) (lf 52837)) (node (lf 221517) (lf 13075775780878) (lf 221517) (lf 221517))))) (node (node (node (node (lf 83589) (lf 212315) (lf 6274108103346196) (lf 83589)) (node (lf 15828877395078) (lf 17070130262094) (lf 15828877395078) (lf 15828877395078)) (node (lf 16543279) (lf 8738252460682270) (lf 16543279) (lf 16543279)) (node (lf 28625445) (lf 8741141899952182) (lf 28625445) (lf 28625445))) (node (node (lf 26883461766) (lf 25787400208) (lf 31180509244) (lf 26883461766)) (node (lf 12117892221068) (lf 14042147085328) (lf 12117892221068) (lf 12117892221068)) (node (lf 8106588688450694) (lf 15417615608872) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 32138698415) (lf 8458432923343948) (lf 32138698415) (lf 32138698415))) (node (node (lf 47001235) (lf 42756136) (lf 6274935152992294) (lf 47001235)) (node (lf 15179471377) (lf 7892177451498520) (lf 15179471377) (lf 15179471377)) (node (lf 32132402831) (lf 17065547166764) (lf 32132402831) (lf 32132402831)) (node (lf 62017) (lf 6907837511914504) (lf 62017) (lf 62017))) (node (node (lf 15480331) (lf 24470385718) (lf 16378886674480) (lf 15480331)) (node (lf 8668436978558118) (lf 7472851201331224) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 111255) (lf 8458428896812078) (lf 111255) (lf 111255)) (node (lf 208171) (lf 12663189958668) (lf 208171) (lf 208171)))) (node (node (node (lf 9705989) (lf 200045) (lf 7330601346556948) (lf 9705989)) (node (lf 7661177353) (lf 13764315328528) (lf 7661177353) (lf 7661177353)) (node (lf 17071673) (lf 7472852006637598) (lf 17071673) (lf 17071673)) (node (lf 64872167) (lf 16520084232250) (lf 64872167) (lf 64872167))) (node (node (lf 9434640309819908) (lf 21917356056) (lf 8385310030842916) (lf 9434640309819908)) (node (lf 6319525391) (lf 24442858512) (lf 6319525391) (lf 6319525391)) (node (lf 28104298121) (lf 14595394670632) (lf 28104298121) (lf 28104298121)) (node (lf 15195742769) (lf 13074975980552) (lf 15195742769) (lf 15195742769))) (node (node (lf 77335) (lf 13217267744812) (lf 14315952306214) (lf 77335)) (node (lf 16518490709164) (lf 11840164747288) (lf 16518490709164) (lf 16518490709164)) (node (lf 15187877393) (lf 7895341231806508) (lf 15187877393) (lf 15187877393)) (node (lf 218023) (lf 7331012052807688) (lf 218023) (lf 218023))) (node (node (lf 21516594318) (lf 27423184954) (lf 8176267260102706) (lf 21516594318)) (node (lf 16257413685) (lf 8741137873420312) (lf 16257413685) (lf 16257413685)) (node (lf 59093717) (lf 27669328948) (lf 59093717) (lf 59093717)) (node (lf 205113) (lf 13078212672526) (lf 205113) (lf 205113)))) (node (node (node (lf 3936775) (lf 219513) (lf 13078754262052) (lf 3936775)) (node (lf 5372024291182003210) (lf 16513910193168) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 99907) (lf 8742238190362654) (lf 99907) (lf 99907)) (node (lf 6489413298765205544) (lf 8739493974675520) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 4865508142411944966) (lf 14594741413912) (lf 12254094320676) (lf 4865508142411944966)) (node (lf 25682075303) (lf 15418957791248) (lf 25682075303) (lf 25682075303)) (node (lf 8177645701663880) (lf 11980289629228) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 16593398636720) (lf 11428943645704) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 78361) (lf 23371478062) (lf 12667216490538) (lf 78361)) (node (lf 7664330261) (lf 7471064494922776) (lf 7664330261) (lf 7664330261)) (node (lf 32401366729) (lf 13767268132910) (lf 32401366729) (lf 32401366729)) (node (lf 213265) (lf 8387367857063944) (lf 213265) (lf 213265))) (node (node (lf 18979) (lf 14044585826368) (lf 16380765699132) (lf 18979)) (node (lf 33334586520) (lf 11840971626526) (lf 33334586520) (lf 33334586520)) (node (lf 23789308515354) (lf 14183613110324) (lf 23789308515354) (lf 23789308515354)) (node (lf 206149) (lf 11701398295566) (lf 206149) (lf 206149)))) (node (node (node (lf 9802355205) (lf 20418670608) (lf 12255731147824) (lf 9802355205)) (node (lf 14645746219) (lf 23099103248) (lf 14645746219) (lf 14645746219)) (node (lf 28641168005) (lf 13767268129832) (lf 28641168005) (lf 28641168005)) (node (lf 29152843) (lf 7262026287585352) (lf 29152843) (lf 29152843))) (node (node (lf 10876100109) (lf 13426109218846) (lf 22040049700) (lf 10876100109)) (node (lf 8385998717799566) (lf 15421642156048) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 28105345677) (lf 15416273430572) (lf 28105345677) (lf 28105345677)) (node (lf 31780457) (lf 7329637663262728) (lf 31780457) (lf 31780457))) (node (node (lf 21649238665) (lf 24470383668) (lf 12668021796912) (lf 21649238665)) (node (lf 5588619561984091158) (lf 13214557434904) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 6128138514200037396) (lf 16516057691182) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 198949) (lf 21511591948) (lf 198949) (lf 198949))) (node (node (lf 23128786052) (lf 15420057501768) (lf 8389849006002238) (lf 23128786052)) (node (lf 21723960600620) (lf 7893277768440862) (lf 21723960600620) (lf 21723960600620)) (node (lf 52803) (lf 15417615610934) (lf 52803) (lf 52803)) (node (lf 216399) (lf 19087259662) (lf 216399) (lf 216399))))) (node (node (node (node (lf 83591) (lf 213345) (lf 7329639273875476) (lf 83591)) (node (lf 7661178405) (lf 17070935568468) (lf 7661178405) (lf 7661178405)) (node (lf 25954184863) (lf 15414394385438) (lf 25954184863) (lf 25954184863)) (node (lf 61196965) (lf 14182002491450) (lf 61196965) (lf 61196965))) (node (node (lf 11278859) (lf 27700010000) (lf 15968461967422) (lf 11278859)) (node (lf 23667755148) (lf 16516057685008) (lf 23667755148) (lf 23667755148)) (node (lf 14112034313) (lf 26862449704) (lf 14112034313) (lf 14112034313)) (node (lf 32275012782) (lf 8740320219015244) (lf 32275012782) (lf 32275012782))) (node (node (lf 11415071251) (lf 26222821416) (lf 8174891259944998) (lf 11415071251)) (node (lf 15183667729) (lf 11977602125848) (lf 15183667729) (lf 15183667729)) (node (lf 16383207115918) (lf 7472304129867820) (lf 16383207115918) (lf 16383207115918)) (node (lf 31777377) (lf 6486037360566280) (lf 31777377) (lf 31777377))) (node (node (lf 82060) (lf 13770115551286) (lf 7331017689952306) (lf 82060)) (node (lf 8668436843023510) (lf 7473126079240216) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 33074285718) (lf 8740316192483374) (lf 33074285718) (lf 33074285718)) (node (lf 201009) (lf 14312462645260) (lf 201009) (lf 201009)))) (node (node (node (lf 18106885) (lf 197999) (lf 13076581087252) (lf 18106885)) (node (lf 14107828777) (lf 15413589061648) (lf 14107828777) (lf 14107828777)) (node (lf 17068593) (lf 7262020650440734) (lf 17068593) (lf 17068593)) (node (lf 60657319) (lf 17070110579770) (lf 60657319) (lf 60657319))) (node (node (lf 53811845) (lf 13423691717656) (lf 11704338502692) (lf 53811845)) (node (lf 14910510607) (lf 16517131430928) (lf 14910510607) (lf 14910510607)) (node (lf 28104297097) (lf 14595931543592) (lf 28104297097) (lf 28104297097)) (node (lf 29678129) (lf 7327988395808776) (lf 29678129) (lf 29678129))) (node (node (lf 8138247) (lf 14591657289772) (lf 7331428396203046) (lf 8138247)) (node (lf 7933291059) (lf 7048714587756568) (lf 7933291059) (lf 7933291059)) (node (lf 15192072781) (lf 7895478670761004) (lf 15192072781) (lf 15192072781)) (node (lf 200969) (lf 13487288907784) (lf 200969) (lf 200969))) (node (node (lf 25543126158) (lf 28496930874) (lf 14318368225336) (lf 25543126158)) (node (lf 8739115545) (lf 21220053022) (lf 8739115545) (lf 8739115545)) (node (lf 59093705) (lf 13769684058164) (lf 59093705) (lf 59093705)) (node (lf 198973) (lf 11289068849166) (lf 198973) (lf 198973)))) (node (node (node (lf 37556871) (lf 213919) (lf 22053705764) (lf 37556871)) (node (lf 11980319310986) (lf 13651984) (lf 11980319310986) (lf 11980319310986)) (node (lf 102083) (lf 23100676136) (lf 102083) (lf 102083)) (node (lf 33481412297) (lf 8458293873776704) (lf 33481412297) (lf 33481412297))) (node (node (lf 27829018251) (lf 16513104905752) (lf 12254106903588) (lf 27829018251)) (node (lf 32128197295) (lf 14183076237328) (lf 32128197295) (lf 32128197295)) (node (lf 105037) (lf 7259960945171500) (lf 105037) (lf 105037)) (node (lf 127701) (lf 12665894236168) (lf 127701) (lf 127701))) (node (node (lf 9855475836790792) (lf 13767291998254) (lf 14316489177130) (lf 9855475836790792)) (node (lf 8202250789) (lf 13214557431832) (lf 8202250789) (lf 8202250789)) (node (lf 32405562061) (lf 15416541866030) (lf 32405562061) (lf 32405562061)) (node (lf 211225) (lf 15961200578568) (lf 211225) (lf 211225))) (node (node (lf 84643) (lf 14594341644352) (lf 16381571008572) (lf 84643)) (node (lf 8471737899) (lf 7259821627168798) (lf 8471737899) (lf 8471737899)) (node (lf 115297) (lf 17069842143284) (lf 115297) (lf 115297)) (node (lf 214345) (lf 6486175604827150) (lf 214345) (lf 214345)))) (node (node (node (lf 9808650761) (lf 26213891088) (lf 15966582919216) (lf 9808650761)) (node (lf 14642600485) (lf 13766999693328) (lf 14642600485) (lf 14642600485)) (node (lf 8036082504795268) (lf 16516057685032) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 12814822679300140) (lf 8739769926326344) (lf 12814822679300140) (lf 12814822679300140))) (node (node (lf 6581131785) (lf 14044987168798) (lf 13078740630564) (lf 6581131785)) (node (lf 90673) (lf 17072526508048) (lf 90673) (lf 90673)) (node (lf 53840012) (lf 6767929488075820) (lf 53840012) (lf 53840012)) (node (lf 65400505) (lf 5992768952880136) (lf 65400505) (lf 65400505))) (node (node (lf 24872563337) (lf 26222821428) (lf 13080339183664) (lf 24872563337)) (node (lf 24878343831) (lf 14588952212504) (lf 24878343831) (lf 24878343831)) (node (lf 55937685) (lf 7261198164197422) (lf 55937685) (lf 55937685)) (node (lf 208165) (lf 6485213263710220) (lf 208165) (lf 208165))) (node (node (lf 15691169481860) (lf 17069305270339) (lf 15691169481860) (lf 15691169481860)) (node (lf 17071675) (lf 13215362738206) (lf 17071675) (lf 17071675)) (node (lf 118501) (lf 7261199237939254) (lf 118501) (lf 118501)) (node (lf 211285) (lf 13075787840526) (lf 211285) (lf 211285)))))) (node (node (node (node (node (lf 9733) (lf 221525) (lf 12116141563924) (lf 9733)) (node (lf 5299825683971458054) (lf 15420594372684) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8471211567) (lf 15414394382366) (lf 8471211567) (lf 8471211567)) (node (lf 100003) (lf 7473130105772086) (lf 100003) (lf 100003))) (node (node (lf 4758337233296296964) (lf 51144720) (lf 15966851354674) (lf 4758337233296296964)) (node (lf 14645746213) (lf 16515789248528) (lf 14645746213) (lf 14645746213)) (node (lf 20745735) (lf 27400366120) (lf 20745735) (lf 20745735)) (node (lf 29152847) (lf 8458844703336520) (lf 29152847) (lf 29152847))) (node (node (lf 4902734445166467080) (lf 15419376713758) (lf 15964958674980) (lf 4902734445166467080)) (node (lf 6589010449) (lf 10878092065816) (lf 6589010449) (lf 6589010449)) (node (lf 11759150178276422) (lf 13217241789484) (lf 11759150178276422) (lf 11759150178276422)) (node (lf 33481405113) (lf 7329775102217224) (lf 33481405113) (lf 33481405113))) (node (node (lf 7610840062175368) (lf 28496930868) (lf 16378886649904) (lf 7610840062175368)) (node (lf 24878337687) (lf 7190826466705432) (lf 24878337687) (lf 24878337687)) (node (lf 42567) (lf 7895066622332974) (lf 42567) (lf 42567)) (node (lf 207143) (lf 11426239368204) (lf 207143) (lf 207143)))) (node (node (node (lf 83603) (lf 209251) (lf 11702191019028) (lf 83603)) (node (lf 14105727527) (lf 17074693664880) (lf 14105727527) (lf 14105727527)) (node (lf 25819962526) (lf 7261196016713758) (lf 25819962526) (lf 25819962526)) (node (lf 29151847) (lf 14183076237370) (lf 29151847) (lf 29151847))) (node (node (lf 72205) (lf 32255041552) (lf 6203878945082404) (lf 72205)) (node (lf 8468586023) (lf 26862446608) (lf 8468586023) (lf 8468586023)) (node (lf 5911824443228325896) (lf 14044563013672) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 15195757137) (lf 8740320487450702) (lf 15195757137) (lf 15195757137))) (node (node (lf 40184467) (lf 32255041576) (lf 12666679619622) (lf 40184467)) (node (lf 5480322201191206928) (lf 13764315336728) (lf 5480322201191206928) (lf 5480322201191206928)) (node (lf 15187877453) (lf 7261747651579948) (lf 15187877453) (lf 15187877453)) (node (lf 199555) (lf 12112909852680) (lf 199555) (lf 199555))) (node (node (lf 19662099985430) (lf 15419383005238) (lf 23919097906) (lf 19662099985430)) (node (lf 16255315509) (lf 7895475986406424) (lf 16255315509) (lf 16255315509)) (node (lf 23374361) (lf 13218583964724) (lf 23374361) (lf 23374361)) (node (lf 219445) (lf 13075519405068) (lf 219445) (lf 219445)))) (node (node (node (lf 39131781) (lf 212339) (lf 7331425980283924) (lf 39131781)) (node (lf 87595) (lf 21220047888) (lf 87595) (lf 87595)) (node (lf 25952608929) (lf 7473264323501086) (lf 25952608929) (lf 25952608929)) (node (lf 16267921961) (lf 17072526508090) (lf 16267921961) (lf 16267921961))) (node (node (lf 4165213703) (lf 26212332568) (lf 6486041118662692) (lf 4165213703)) (node (lf 5444222897855681550) (lf 30089966608) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 29180138121) (lf 15421642156072) (lf 29180138121) (lf 29180138121)) (node (lf 32409244337) (lf 9776435043336) (lf 32409244337) (lf 32409244337))) (node (node (lf 48050839) (lf 16515802652716) (lf 6274935689863210) (lf 48050839)) (node (lf 24474633362) (lf 8456089481795608) (lf 24474633362) (lf 24474633362)) (node (lf 15187874321) (lf 8740315924047916) (lf 15187874321) (lf 15187874321)) (node (lf 199949) (lf 6909211901459464) (lf 199949) (lf 199949))) (node (node (lf 30241275545) (lf 32263430202) (lf 8177092699136056) (lf 30241275545)) (node (lf 5624718383880622104) (lf 14039999598622) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 65385113) (lf 16518473613364) (lf 65385113) (lf 65385113)) (node (lf 213313) (lf 6696457205206030) (lf 213313) (lf 213313)))) (node (node (node (lf 43851399) (lf 217471) (lf 13079022697510) (lf 43851399)) (node (lf 8200149547) (lf 27400359952) (lf 8200149547) (lf 8200149547)) (node (lf 11428727301) (lf 15416273426472) (lf 11428727301) (lf 11428727301)) (node (lf 17074703682788) (lf 8739906291539008) (lf 17074703682788) (lf 17074703682788))) (node (node (lf 11978432910470) (lf 21918935070) (lf 8175440747327524) (lf 11978432910470)) (node (lf 25681548943) (lf 14183613110288) (lf 25681548943) (lf 25681548943)) (node (lf 14651005453) (lf 12530044397612) (lf 14651005453) (lf 14651005453)) (node (lf 31780407) (lf 15964429144072) (lf 31780407) (lf 31780407))) (node (node (lf 9857679021582344) (lf 14591925725230) (lf 8175853869497386) (lf 9857679021582344)) (node (lf 93751) (lf 16513104898072) (lf 93751) (lf 93751)) (node (lf 16522794081480) (lf 7471617203530798) (lf 16522794081480) (lf 16522794081480)) (node (lf 220441) (lf 7328126371634188) (lf 220441) (lf 220441))) (node (node (lf 7125357093) (lf 16518897262656) (lf 16386402865212) (lf 7125357093)) (node (lf 11052161375425562) (lf 11978409008158) (lf 11052161375425562) (lf 11052161375425562)) (node (lf 59093152) (lf 15421642156084) (lf 59093152) (lf 59093152)) (node (lf 212301) (lf 6697694155796494) (lf 212301) (lf 212301))))) (node (node (node (node (lf 69253) (lf 218455) (lf 13078214245396) (lf 69253)) (node (lf 31052353159) (lf 14596229081166) (lf 31052353159) (lf 31052353159)) (node (lf 16545327) (lf 6767927609027614) (lf 16545327) (lf 16545327)) (node (lf 27576901) (lf 7895892329801782) (lf 27576901) (lf 27576901))) (node (node (lf 13764332424324) (lf 51147792) (lf 25543343164) (lf 13764332424324)) (node (lf 23801976461) (lf 23369112592) (lf 23801976461) (lf 23801976461)) (node (lf 60661447) (lf 33317480488) (lf 60661447) (lf 60661447)) (node (lf 32409243343) (lf 8742243827507272) (lf 32409243343) (lf 32409243343))) (node (node (lf 13380115) (lf 17068644167710) (lf 11704606938150) (lf 13380115)) (node (lf 6588486161) (lf 7188490004479000) (lf 6588486161) (lf 6588486161)) (node (lf 11759150042745870) (lf 14591636567084) (lf 11759150042745870) (lf 11759150042745870)) (node (lf 51302161470) (lf 6204150064894984) (lf 51302161470) (lf 51302161470))) (node (node (lf 7612490269927560) (lf 32263430196) (lf 8388197859500080) (lf 7612490269927560)) (node (lf 33201942195) (lf 8457463871340568) (lf 33201942195) (lf 33201942195)) (node (lf 12041175985327126) (lf 7895341500241966) (lf 12041175985327126) (lf 12041175985327126)) (node (lf 199979) (lf 11701129860108) (lf 199979) (lf 199979)))) (node (node (node (lf 3412485) (lf 207209) (lf 6486176410133524) (lf 3412485)) (node (lf 7663276581) (lf 20414738448) (lf 7663276581) (lf 7663276581)) (node (lf 8740698673) (lf 8738939655454750) (lf 8740698673) (lf 8740698673)) (node (lf 64869095) (lf 17069305270330) (lf 64869095) (lf 64869095))) (node (node (lf 4830535838627795972) (lf 33337176080) (lf 7329778860313636) (lf 4830535838627795972)) (node (lf 14914708015) (lf 30089963536) (lf 14914708015) (lf 14914708015)) (node (lf 31325523653) (lf 16518473613352) (lf 31325523653) (lf 31325523653)) (node (lf 15195755057) (lf 8741145926484052) (lf 15195755057) (lf 15195755057))) (node (node (lf 28628560517) (lf 13424770706476) (lf 12666692202534) (lf 28628560517)) (node (lf 32397157037) (lf 16513104891928) (lf 32397157037) (lf 32397157037)) (node (lf 10892382737) (lf 8739491290320940) (lf 10892382737) (lf 10892382737)) (node (lf 206083) (lf 12662653087752) (lf 206083) (lf 206083))) (node (node (lf 21650812559) (lf 26222821434) (lf 8175854943239218) (lf 21650812559)) (node (lf 16255315481) (lf 8458838260885528) (lf 16255315481) (lf 16255315481)) (node (lf 31765065) (lf 17066889342004) (lf 31765065) (lf 31765065)) (node (lf 219447) (lf 10189557213198) (lf 219447) (lf 219447)))) (node (node (node (lf 51718789) (lf 214393) (lf 12254120535076) (lf 51718789)) (node (lf 5372024291182269986) (lf 14039999593488) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 25953919136) (lf 8740314044999710) (lf 25953919136) (lf 25953919136)) (node (lf 16267907625) (lf 7472856570040384) (lf 16267907625) (lf 16267907625))) (node (node (lf 10611334667) (lf 14044985595928) (lf 8174890991509540) (lf 10611334667)) (node (lf 25682075307) (lf 14044563013648) (lf 25682075307) (lf 25682075307)) (node (lf 7614145052117128) (lf 17074673999912) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 32408981680) (lf 6695219449309192) (lf 32408981680) (lf 32408981680))) (node (node (lf 48053911) (lf 23396640814) (lf 12254899627050) (lf 48053911)) (node (lf 24474633362) (lf 11977605274648) (lf 24474633362) (lf 24474633362)) (node (lf 30253883085) (lf 12530312833070) (lf 30253883085) (lf 30253883085)) (node (lf 200975) (lf 8386955540200456) (lf 200975) (lf 200975))) (node (node (lf 59081377) (lf 13769707917376) (lf 14319173532732) (lf 59081377)) (node (lf 33470902937) (lf 6133921711937566) (lf 33470902937) (lf 33470902937)) (node (lf 42571) (lf 15420031537204) (lf 42571) (lf 42571)) (node (lf 222127) (lf 11701385712654) (lf 222127) (lf 222127)))) (node (node (node (lf 6977933276680327) (lf 201089) (lf 22858987562) (lf 6977933276680327)) (node (lf 6051088909) (lf 32241635344) (lf 6051088909) (lf 6051088909)) (node (lf 28642218693) (lf 12530312829992) (lf 28642218693) (lf 28642218693)) (node (lf 17074703681736) (lf 8459668263321664) (lf 17074703681736) (lf 17074703681736))) (node (node (lf 14179607584390) (lf 21918938142) (lf 13491047004196) (lf 14179607584390)) (node (lf 32128196263) (lf 15420836846608) (lf 32128196263) (lf 32128196263)) (node (lf 5984585725245949964) (lf 14041878652972) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 64868023) (lf 6485212726839304) (lf 64868023) (lf 64868023))) (node (node (lf 21649239689) (lf 16516071088174) (lf 12255704933424) (lf 21649239689)) (node (lf 8470687255) (lf 7893826718952472) (lf 8470687255) (lf 8470687255)) (node (lf 109141) (lf 13217510224942) (lf 109141) (lf 109141)) (node (lf 217375) (lf 12665895284748) (lf 217375) (lf 217375))) (node (node (lf 5263725831013024772) (lf 14183106911304) (lf 8177093504442430) (lf 5263725831013024772)) (node (lf 8740170285) (lf 7048852832017438) (lf 8740170285) (lf 8740170285)) (node (lf 54885) (lf 17072526508084) (lf 54885) (lf 54885)) (node (lf 210255) (lf 13488094214158) (lf 210255) (lf 210255))))) (node (node (node (node (lf 99973) (lf 218459) (lf 6485214337452052) (lf 99973)) (node (lf 15829951136902) (lf 15421668114516) (lf 15829951136902) (lf 15829951136902)) (node (lf 16543263) (lf 13215362741278) (lf 16543263) (lf 16543263)) (node (lf 26511909) (lf 8742241411588150) (lf 26511909) (lf 26511909))) (node (node (lf 26883461764) (lf 26222821392) (lf 41998396) (lf 26883461764)) (node (lf 23667758244) (lf 14179586563088) (lf 23667758244) (lf 23667758244)) (node (lf 102985) (lf 16517131430952) (lf 102985) (lf 102985)) (node (lf 32275025102) (lf 8739907902151756) (lf 32275025102) (lf 32275025102))) (node (node (lf 23930153107) (lf 26220194856) (lf 6486041387098150) (lf 23930153107)) (node (lf 8737018385) (lf 8455127409114136) (lf 8737018385) (lf 8737018385)) (node (lf 31998451398) (lf 7050091661656108) (lf 31998451398) (lf 31998451398)) (node (lf 57953) (lf 7330049980126216) (lf 57953) (lf 57953))) (node (node (lf 42281613) (lf 26220196918) (lf 12668290232370) (lf 42281613)) (node (lf 8668436978558102) (lf 7895063669542936) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 126663) (lf 8739903875619886) (lf 126663) (lf 126663)) (node (lf 210223) (lf 7331012589678604) (lf 210223) (lf 210223)))) (node (node (node (lf 18094597) (lf 203117) (lf 12664263700500) (lf 18094597)) (node (lf 14107824677) (lf 14039194284048) (lf 14107824677) (lf 14107824677)) (node (lf 17071665) (lf 7895064474849310) (lf 17071665) (lf 17071665)) (node (lf 62770887) (lf 17069842143290) (lf 62770887) (lf 62770887))) (node (node (lf 45423243) (lf 11841667356696) (lf 6204153822991396) (lf 45423243)) (node (lf 14910510631) (lf 13218583964688) (lf 14910510631) (lf 14910510631)) (node (lf 31325523593) (lf 15420031537192) (lf 31325523593) (lf 31325523593)) (node (lf 29678185) (lf 24717850680) (lf 29678185) (lf 29678185))) (node (node (lf 8139287) (lf 13426112888876) (lf 15965226039334) (lf 8139287)) (node (lf 32262677166) (lf 6415395885439000) (lf 32262677166) (lf 32262677166)) (node (lf 13040392777) (lf 8458291189422124) (lf 13040392777) (lf 13040392777)) (node (lf 220075) (lf 8175436989231112) (lf 220075) (lf 220075))) (node (node (lf 25543392918) (lf 27431573562) (lf 15966837723186) (lf 25543392918)) (node (lf 7664325145) (lf 8742237385056280) (lf 7664325145) (lf 7664325145)) (node (lf 56994505) (lf 30089966644) (lf 56994505) (lf 56994505)) (node (lf 210235) (lf 14315163262990) (lf 210235) (lf 210235)))) (node (node (node (lf 10228231) (lf 221561) (lf 13491071125540) (lf 10228231)) (node (lf 23533541003) (lf 17063668104208) (lf 23533541003) (lf 23533541003)) (node (lf 35395) (lf 11980286482472) (lf 35395) (lf 35395)) (node (lf 6489413298764681256) (lf 7262025213843520) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 4866635141830415366) (lf 15419375140888) (lf 6697284791723044) (lf 4866635141830415366)) (node (lf 23802498703) (lf 16518473613328) (lf 23802498703) (lf 23802498703)) (node (lf 8177645701662856) (lf 6767379732257836) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 32407396528) (lf 11703821554696) (lf 32407396528) (lf 32407396528))) (node (node (lf 3361483273) (lf 26218099758) (lf 12667229073450) (lf 3361483273)) (node (lf 8201201189) (lf 7893276963134488) (lf 8201201189) (lf 8201201189)) (node (lf 32405562063) (lf 14042147088430) (lf 32405562063) (lf 32405562063)) (node (lf 215313) (lf 8177086256685064) (lf 215313) (lf 215313))) (node (node (lf 20003) (lf 14044996081728) (lf 14319978842172) (lf 20003)) (node (lf 17068248624280) (lf 6767240414255134) (lf 17068248624280) (lf 17068248624280)) (node (lf 25475669) (lf 14595931543604) (lf 25475669) (lf 25475669)) (node (lf 209221) (lf 6486038165872654) (lf 209221) (lf 209221)))) (node (node (node (lf 9804452357) (lf 26212315152) (lf 12668048011312) (lf 9804452357)) (node (lf 14641550861) (lf 12530044393488) (lf 14641550861) (lf 14641550861)) (node (lf 30791801541) (lf 14179586563112) (lf 30791801541) (lf 30791801541)) (node (lf 29152811) (lf 7473132521691208) (lf 29152811) (lf 29152811))) (node (node (lf 6581132809) (lf 13765814292510) (lf 16377276037156) (lf 6581132809)) (node (lf 8386960926004366) (lf 16521157978128) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 54631108) (lf 16515789252652) (lf 54631108) (lf 54631108)) (node (lf 31773241) (lf 8174062599686152) (lf 31773241) (lf 31773241))) (node (node (lf 24872563349) (lf 42759220) (lf 6697698719199280) (lf 24872563349)) (node (lf 5588619561984085014) (lf 13764315345944) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 11969020535546900) (lf 17065815602222) (lf 11969020535546900) (lf 11969020535546900)) (node (lf 199973) (lf 5851894561392652) (lf 199973) (lf 199973))) (node (node (lf 30646815394) (lf 16519569137736) (lf 16380765722686) (lf 30646815394)) (node (lf 97855) (lf 8737702704864286) (lf 97855) (lf 97855)) (node (lf 58987) (lf 16517131433014) (lf 58987) (lf 58987)) (node (lf 221519) (lf 16374323247118) (lf 221519) (lf 221519))))) (node (node (node (node (lf 99975) (lf 215393) (lf 11289886738452) (lf 99975)) (node (lf 5513169417) (lf 16522790363232) (lf 5513169417) (lf 5513169417)) (node (lf 25954180767) (lf 16513910207518) (lf 25954180767) (lf 25954180767)) (node (lf 117445) (lf 14594320924730) (lf 117445) (lf 117445))) (node (node (lf 11279883) (lf 28496930832) (lf 25543366718) (lf 11279883)) (node (lf 89647) (lf 17065815596048) (lf 89647) (lf 89647)) (node (lf 14114132549) (lf 30089966632) (lf 14114132549) (lf 14114132549)) (node (lf 32138435758) (lf 8459669873934412) (lf 32138435758) (lf 32138435758))) (node (node (lf 11422411283) (lf 26894700584) (lf 8385997494050854) (lf 11422411283)) (node (lf 5478632320136138768) (lf 20414746648) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 31998184590) (lf 7894516598079532) (lf 31998184590) (lf 31998184590)) (node (lf 31777345) (lf 12112897269768) (lf 31777345) (lf 31777345))) (node (node (lf 75916) (lf 14044993460278) (lf 12668302815282) (lf 75916)) (node (lf 94777) (lf 7895338547451928) (lf 94777) (lf 94777)) (node (lf 111193) (lf 8459665847402542) (lf 111193) (lf 111193)) (node (lf 203057) (lf 15961736378380) (lf 203057) (lf 203057)))) (node (node (node (lf 37032581) (lf 203119) (lf 13488899520532) (lf 37032581)) (node (lf 14105727497) (lf 16513104883728) (lf 14105727497) (lf 14105727497)) (node (lf 11263474171670576) (lf 7473126884546590) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 8671741968485542) (lf 15421642156090) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 53828237) (lf 21917362200) (lf 6696735035905060) (lf 53828237)) (node (lf 8468057615) (lf 17066889341968) (lf 8468057615) (lf 8468057615)) (node (lf 31329718981) (lf 15420568410152) (lf 31329718981) (lf 31329718981)) (node (lf 29676113) (lf 9639008671752) (lf 29676113) (lf 29676113))) (node (node (lf 14433815) (lf 15416273426467) (lf 8175853332626470) (lf 14433815)) (node (lf 5514450355327091730) (lf 7189452077160472) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 13040392721) (lf 8458428628376620) (lf 13040392721) (lf 13040392721)) (node (lf 201993) (lf 14311925774344) (lf 201993) (lf 201993))) (node (node (lf 42286745) (lf 28505319482) (lf 15967641958456) (lf 42286745)) (node (lf 16257413673) (lf 12528165343262) (lf 16257413673) (lf 16257413673)) (node (lf 65389273) (lf 14044563013684) (lf 65389273) (lf 65389273)) (node (lf 203069) (lf 7329638468569102) (lf 203069) (lf 203069)))) (node (node (node (lf 39654023) (lf 210303) (lf 12116950016038) (lf 39654023)) (node (lf 23130358922) (lf 24441802768) (lf 23130358922) (lf 23130358922)) (node (lf 100933) (lf 13217241782312) (lf 100933) (lf 100933)) (node (lf 32407669449) (lf 8739768852584512) (lf 32407669449) (lf 32407669449))) (node (node (lf 23529856647) (lf 16518886776856) (lf 8386134664569892) (lf 23529856647)) (node (lf 32124526223) (lf 14595394670608) (lf 32124526223) (lf 32124526223)) (node (lf 14649955909) (lf 7471067179277356) (lf 14649955909) (lf 14649955909)) (node (lf 117461) (lf 21510518792) (lf 117461) (lf 117461))) (node (node (lf 9857674860046344) (lf 13770113454126) (lf 15965762910250) (lf 9857674860046344)) (node (lf 8202250773) (lf 14039194298392) (lf 8202250773) (lf 8202250773)) (node (lf 32405562057) (lf 16516057688110) (lf 32405562057) (lf 32405562057)) (node (lf 213273) (lf 8389841758244872) (lf 213273) (lf 213273))) (node (node (lf 85667) (lf 14594751899712) (lf 15970863194172) (lf 85667)) (node (lf 8202774059) (lf 7470927861274654) (lf 8202774059) (lf 8202774059)) (node (lf 24202299093072) (lf 14596199980084) (lf 24202299093072) (lf 24202299093072)) (node (lf 216393) (lf 12251141530638) (lf 216393) (lf 216393)))) (node (node (node (lf 9808654857) (lf 23396637712) (lf 23664318512) (lf 9808654857)) (node (lf 8200149517) (lf 14041878648848) (lf 8200149517) (lf 8200149517)) (node (lf 8036632260609156) (lf 17065815596072) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 6561189211801688108) (lf 7473269960645704) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 10876099081) (lf 14182426123294) (lf 7331840444631076) (lf 10876099081)) (node (lf 6589012521) (lf 17074673999888) (lf 6589012521) (lf 6589012521)) (node (lf 27971127436) (lf 7471616935095340) (lf 27971127436) (lf 27971127436)) (node (lf 33485083321) (lf 6203875186985992) (lf 33485083321) (lf 33485083321))) (node (node (lf 29167530633) (lf 26886311988) (lf 13492657616944) (lf 29167530633)) (node (lf 33200369331) (lf 15413589079064) (lf 33200369331) (lf 33200369331)) (node (lf 29046966420) (lf 7894516866514990) (lf 29046966420) (lf 29046966420)) (node (lf 197927) (lf 11288800413708) (lf 197927) (lf 197927))) (node (node (lf 7394316839) (lf 17069324955720) (lf 7394316839) (lf 7394316839)) (node (lf 8740695583) (lf 13765120649246) (lf 8740695583) (lf 8740695583)) (node (lf 117443) (lf 7894517940256822) (lf 117443) (lf 117443)) (node (lf 212309) (lf 8386956345506830) (lf 212309) (lf 212309)))))) (node (node (node (node (node (lf 5639) (lf 210263) (lf 12253580518420) (lf 5639)) (node (lf 5299825684776764422) (lf 16520097620044) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8471211551) (lf 16513910204446) (lf 8471211551) (lf 8471211551)) (node (lf 30929945762) (lf 8458292531599414) (lf 30929945762) (lf 30929945762))) (node (node (lf 27017941639) (lf 26220194832) (lf 23932753970) (lf 27017941639)) (node (lf 14641547789) (lf 17065547159568) (lf 14641547789) (lf 14641547789)) (node (lf 54366919) (lf 27669325864) (lf 54366919) (lf 54366919)) (node (lf 29150799) (lf 8740319682144328) (lf 29150799) (lf 29150799))) (node (node (lf 9575653213215756) (lf 16514593382430) (lf 8389845516341284) (lf 9575653213215756)) (node (lf 8737021457) (lf 10878093638680) (lf 8737021457) (lf 8737021457)) (node (lf 11757088458443790) (lf 13766999700524) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 17144228196536) (lf 8174200038640648) (lf 17144228196536) (lf 17144228196536))) (node (node (lf 7612490269928596) (lf 30107549748) (lf 7331429738380336) (lf 7612490269928596)) (node (lf 33200369319) (lf 7261195211407384) (lf 33200369319) (lf 33200369319)) (node (lf 60999) (lf 8458016579948590) (lf 60999) (lf 60999)) (node (lf 208167) (lf 6204150601765900) (lf 208167) (lf 208167)))) (node (node (node (lf 99987) (lf 199017) (lf 6274932737073172) (lf 99987)) (node (lf 7661178377) (lf 10878086295568) (lf 7661178377) (lf 7661178377)) (node (lf 25683385502) (lf 7472302250819614) (lf 25683385502) (lf 25683385502)) (node (lf 27577895) (lf 14595394670650) (lf 27577895) (lf 27577895))) (node (node (lf 10346570253) (lf 32241649168) (lf 6485353923890212) (lf 10346570253)) (node (lf 6589009423) (lf 27400366096) (lf 6589009423) (lf 6589009423)) (node (lf 5912387943877872648) (lf 14182002491432) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 15195757105) (lf 8459670142369870) (lf 15195757105) (lf 15195757105))) (node (node (lf 55913107) (lf 32263430184) (lf 6697697377021990) (lf 55913107)) (node (lf 25950510765) (lf 14039194292248) (lf 25950510765) (lf 25950510765)) (node (lf 10892384785) (lf 7472853885685804) (lf 10892384785) (lf 10892384785)) (node (lf 199939) (lf 6486174799520776) (lf 199939) (lf 199939))) (node (node (lf 19662099985422) (lf 16517144830006) (lf 16379155085362) (lf 19662099985422)) (node (lf 8739122713) (lf 8458425944022040) (lf 8739122713) (lf 8739122713)) (node (lf 25473609) (lf 14043220831284) (lf 25473609) (lf 25473609)) (node (lf 210231) (lf 8386956077071372) (lf 210231) (lf 210231)))) (node (node (node (lf 43326085) (lf 203659) (lf 11429486808100) (lf 43326085)) (node (lf 7931189803) (lf 21221620752) (lf 7931189803) (lf 7931189803)) (node (lf 13288408703136) (lf 8739901728136222) (lf 13288408703136) (lf 13288408703136)) (node (lf 16270021193) (lf 17074673999930) (lf 16270021193) (lf 16270021193))) (node (node (lf 6316368399) (lf 13216056901656) (lf 12116655366180) (lf 6316368399)) (node (lf 5444222897855679502) (lf 32241644560) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 31327621769) (lf 16521157978152) (lf 31327621769) (lf 31327621769)) (node (lf 32409232049) (lf 7328125834763272) (lf 32409232049) (lf 32409232049))) (node (node (lf 41758355) (lf 16518892019756) (lf 12117460672554) (lf 41758355)) (node (lf 47802018) (lf 8737564460603416) (lf 47802018) (lf 47802018)) (node (lf 15192072721) (lf 8459665578967084) (lf 15192072721) (lf 15192072721)) (node (lf 203021) (lf 7331424369671176) (lf 203021) (lf 203021))) (node (node (lf 30249665183) (lf 33328787514) (lf 14318375575608) (lf 30249665183)) (node (lf 25952611993) (lf 15414394376222) (lf 25952611993) (lf 25952611993)) (node (lf 8741146621743256) (lf 17068231524404) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 215361) (lf 8385307078052878) (lf 215361) (lf 215361)))) (node (node (node (lf 52240007) (lf 219519) (lf 12117486886954) (lf 52240007)) (node (lf 6588487181) (lf 27669319696) (lf 6588487181) (lf 6588487181)) (node (lf 5840188786643076100) (lf 16515789248552) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 16524007557320) (lf 7895893671979072) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 14177456166022) (lf 26213902366) (lf 12666423767076) (lf 14177456166022)) (node (lf 32128196267) (lf 15420568410128) (lf 32128196267) (lf 32128196267)) (node (lf 14654151237) (lf 23100680236) (lf 14654151237) (lf 14654151237)) (node (lf 60983) (lf 5851894024521736) (lf 60983) (lf 60983))) (node (node (lf 21649239701) (lf 14594747181102) (lf 13079545936938) (lf 21649239701)) (node (lf 8470687283) (lf 17062862809112) (lf 8470687283) (lf 8470687283)) (node (lf 16522794080456) (lf 7893829671742510) (lf 16522794080456) (lf 16522794080456)) (node (lf 210207) (lf 9776984497164) (lf 210207) (lf 210207))) (node (node (lf 13569905189) (lf 17068242825280) (lf 31972710460) (lf 13569905189)) (node (lf 8740173365) (lf 6415534129699870) (lf 8740173365) (lf 8740173365)) (node (lf 59089056) (lf 16521157978164) (lf 59089056) (lf 59089056)) (node (lf 215373) (lf 7331012858114062) (lf 215373) (lf 215373))))) (node (node (node (node (lf 71301) (lf 221527) (lf 15964432289812) (lf 71301)) (node (lf 12530342511750) (lf 15420862808142) (lf 12530342511750) (lf 12530342511750)) (node (lf 16545311) (lf 7893827524258846) (lf 16545311) (lf 16545311)) (node (lf 27576869) (lf 8458842287417398) (lf 27576869) (lf 27576869))) (node (node (lf 26879528068) (lf 25786598928) (lf 26348652604) (lf 26879528068)) (node (lf 23264578189) (lf 13217510218768) (lf 23264578189) (lf 23264578189)) (node (lf 54365831) (lf 24442858536) (lf 54365831) (lf 54365831)) (node (lf 32409243311) (lf 7473270497516620) (lf 32409243311) (lf 32409243311))) (node (node (lf 39660179) (lf 23128201256) (lf 7330054006658086) (lf 39660179)) (node (lf 8737020433) (lf 7258858749180952) (lf 8737020433) (lf 8737020433)) (node (lf 28105870991) (lf 15416273433644) (lf 28105870991) (lf 28105870991)) (node (lf 62065) (lf 11700580406280) (lf 62065) (lf 62065))) (node (node (lf 15482395) (lf 33328787508) (lf 15966569287728) (lf 15482395)) (node (lf 33199842983) (lf 8738938850148376) (lf 33199842983) (lf 33199842983)) (node (lf 111303) (lf 8458291457857582) (lf 111303) (lf 111303)) (node (lf 203051) (lf 12113434140684) (lf 203051) (lf 203051)))) (node (node (node (lf 9703941) (lf 209257) (lf 12251946837012) (lf 9703941)) (node (lf 6587435529) (lf 20416311312) (lf 6587435529) (lf 6587435529)) (node (lf 17071677) (lf 7191377027829790) (lf 17071677) (lf 17071677)) (node (lf 61198023) (lf 14595931543610) (lf 61198023) (lf 61198023))) (node (node (lf 9434640309819914) (lf 11222520970264) (lf 8174203796737060) (lf 9434640309819914)) (node (lf 14911036943) (lf 32241641488) (lf 14911036943) (lf 14911036943)) (node (lf 27030030985) (lf 17068231524392) (lf 27030030985) (lf 27030030985)) (node (lf 29679185) (lf 8742245438120020) (lf 29679185) (lf 29679185))) (node (node (lf 55913093) (lf 23128208428) (lf 13078997006374) (lf 55913093)) (node (lf 25816292524) (lf 17062862802968) (lf 25816292524) (lf 25816292524)) (node (lf 15192072783) (lf 7262022529488940) (lf 15192072783) (lf 15192072783)) (node (lf 208131) (lf 6697693350490120) (lf 208131) (lf 208131))) (node (node (lf 25677872783) (lf 26886311994) (lf 13080619678770) (lf 25677872783)) (node (lf 8739121705) (lf 8740313239693336) (lf 8739121705) (lf 8739121705)) (node (lf 23368217) (lf 25786610740) (lf 23368217) (lf 23368217)) (node (lf 220471) (lf 12665895809038) (lf 220471) (lf 220471)))) (node (node (node (lf 51726981) (lf 215971) (lf 12666437398564) (lf 51726981)) (node (lf 5372023466279846922) (lf 14589757504528) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 13288408703136) (lf 8459663699918878) (lf 13288408703136) (lf 13288408703136)) (node (lf 6489413298765219880) (lf 7895069038252096) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 10611334663) (lf 14178129583128) (lf 12116667949092) (lf 10611334663)) (node (lf 23802500751) (lf 14182002491408) (lf 23802500751) (lf 23802500751)) (node (lf 8177095005538440) (lf 11980288056364) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16593398636720) (lf 7328538151626760) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 48049799) (lf 12530341407790) (lf 6697285597029418) (lf 48049799)) (node (lf 8202250803) (lf 7048852026711064) (lf 8202250803) (lf 8202250803)) (node (lf 32401366733) (lf 23369115694) (lf 32401366733) (lf 32401366733)) (node (lf 206095) (lf 7331836686534664) (lf 206095) (lf 206095))) (node (node (lf 30249665177) (lf 13769684059712) (lf 15968447265852) (lf 30249665177)) (node (lf 25818393752) (lf 11840970053662) (lf 25818393752) (lf 25818393752)) (node (lf 42523) (lf 16519547359284) (lf 42523) (lf 42523)) (node (lf 200005) (lf 6696732083115022) (lf 200005) (lf 200005)))) (node (node (node (lf 70153) (lf 32263430179) (lf 13079559568426) (lf 70153)) (node (lf 14641550885) (lf 33317474320) (lf 14641550885) (lf 14641550885)) (node (lf 30789702341) (lf 23369112616) (lf 30789702341) (lf 30789702341)) (node (lf 29153899) (lf 8741143242129472) (lf 29153899) (lf 29153899))) (node (node (lf 2285640201) (lf 26213905438) (lf 14315683870756) (lf 2285640201)) (node (lf 32123997839) (lf 16520352668688) (lf 32123997839) (lf 32123997839)) (node (lf 5984586550283113484) (lf 14179318130732) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 33350864054) (lf 11288263542792) (lf 33350864054) (lf 33350864054))) (node (node (lf 24872563351) (lf 16518892544046) (lf 7330605104653360) (lf 24872563351)) (node (lf 8470160935) (lf 8456776676568088) (lf 8470160935) (lf 8470160935)) (node (lf 12504566293) (lf 14591905002542) (lf 12504566293) (lf 12504566293)) (node (lf 218399) (lf 21511567372) (lf 218399) (lf 218399))) (node (node (lf 5263726380768838660) (lf 14595415386184) (lf 8388199738548286) (lf 5263726380768838660)) (node (lf 11122667829094444) (lf 7189590321421342) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 58981) (lf 17074673999924) (lf 58981) (lf 58981)) (node (lf 213327) (lf 14312731080718) (lf 213327) (lf 213327))))) (node (node (node (node (lf 71303) (lf 207763) (lf 11289874155540) (lf 71303)) (node (lf 8104935922943110) (lf 16521179750484) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 16539167) (lf 13765120652318) (lf 16539167) (lf 16539167)) (node (lf 119525) (lf 13769684058170) (lf 119525) (lf 119525))) (node (node (lf 71179) (lf 27431573520) (lf 31985818684) (lf 71179)) (node (lf 23667758220) (lf 14591904996368) (lf 23667758220) (lf 23667758220)) (node (lf 14112034373) (lf 17066889341992) (lf 14112034373) (lf 14112034373)) (node (lf 32275025070) (lf 7895895282591820) (lf 32275025070) (lf 32275025070))) (node (node (lf 76309) (lf 42759208) (lf 12116923801638) (lf 76309)) (node (lf 15183667753) (lf 8736602387921944) (lf 15183667753) (lf 15183667753)) (node (lf 27971652750) (lf 7190829151060012) (lf 27971652750) (lf 27971652750)) (node (lf 57921) (lf 8174474916549640) (lf 57921) (lf 57921))) (node (node (lf 42018956) (lf 13218609922102) (lf 6697698987634738) (lf 42018956)) (node (lf 8668024526163094) (lf 8458013627158552) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 102039) (lf 7895891256059950) (lf 102039) (lf 102039)) (node (lf 216367) (lf 12663202541580) (lf 216367) (lf 216367)))) (node (node (node (lf 9710085) (lf 207213) (lf 6697694961102868) (lf 9710085)) (node (lf 14103628297) (lf 14176633761808) (lf 14103628297) (lf 14103628297)) (node (lf 17070649) (lf 8458014432464926) (lf 17070649) (lf 17070649)) (node (lf 62770855) (lf 14596199980090) (lf 62770855) (lf 62770855))) (node (node (lf 53811851) (lf 13423423281176) (lf 6274522567693348) (lf 53811851)) (node (lf 8468059663) (lf 14592978742288) (lf 8468059663) (lf 8468059663)) (node (lf 29180138181) (lf 16519547359272) (lf 29180138181) (lf 29180138181)) (node (lf 15195230801) (lf 5779876012365832) (lf 15195230801) (lf 15195230801))) (node (node (lf 14430743) (lf 13767023562796) (lf 22308485158) (lf 14430743)) (node (lf 32262677164) (lf 11840166320152) (lf 32262677164) (lf 32262677164)) (node (lf 15187876425) (lf 8739766168229932) (lf 15187876425) (lf 15187876425)) (node (lf 222127) (lf 12662665670664) (lf 222127) (lf 222127))) (node (node (lf 25543392910) (lf 27691621434) (lf 13081412925496) (lf 25543392910)) (node (lf 16255314473) (lf 11840967954462) (lf 16255314473) (lf 16255314473)) (node (lf 65385173) (lf 32241644596) (lf 65385173) (lf 65385173)) (node (lf 212283) (lf 16376747580430) (lf 212283) (lf 212283)))) (node (node (node (lf 10231303) (lf 199555) (lf 14315704852516) (lf 10231303)) (node (lf 11980319310986) (lf 23097004048) (lf 11980319310986) (lf 11980319310986)) (node (lf 38467) (lf 23099103272) (lf 38467) (lf 38467)) (node (lf 33483510503) (lf 7473131447949376) (lf 33483510503) (lf 33483510503))) (node (node (lf 23529856651) (lf 16513104889368) (lf 6908391025828900) (lf 23529856651)) (node (lf 32124526247) (lf 17068231524368) (lf 32124526247) (lf 32124526247)) (node (lf 20748875) (lf 7048854711065644) (lf 20748875) (lf 20748875)) (node (lf 25442074272818) (lf 12116138418184) (lf 25442074272818) (lf 25442074272818))) (node (node (lf 7656975893) (lf 13217536180270) (lf 13079533877290) (lf 7656975893)) (node (lf 8201201173) (lf 8456226920750104) (lf 8201201173) (lf 8201201173)) (node (lf 30253882057) (lf 14179586566190) (lf 30253882057) (lf 30253882057)) (node (lf 216337) (lf 14311933124616) (lf 216337) (lf 216337))) (node (node (lf 22051) (lf 14182024780864) (lf 15969252575292) (lf 22051)) (node (lf 33336423064) (lf 7048715393062942) (lf 33336423064) (lf 33336423064)) (node (lf 25475661) (lf 15420568410164) (lf 25475661) (lf 25475661)) (node (lf 211273) (lf 12113702576142) (lf 211273) (lf 211273)))) (node (node (node (lf 5509489161) (lf 21918923792) (lf 23664293936) (lf 5509489161)) (node (lf 8200149541) (lf 23100676112) (lf 8200149541) (lf 8200149541)) (node (lf 8036632798268098) (lf 14591904996392) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 15195216429) (lf 7895344989902920) (lf 15195216429) (lf 15195216429))) (node (node (lf 10876100105) (lf 13770109259806) (lf 7331428127767588) (lf 10876100105)) (node (lf 8386960926002318) (lf 17070915889168) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 27971127436) (lf 17065547163692) (lf 27971127436) (lf 27971127436)) (node (lf 13237654827085880) (lf 11288276125704) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 24870464137) (lf 51147828) (lf 7331017421516848) (lf 24870464137)) (node (lf 25684176563) (lf 14039194301464) (lf 25684176563) (lf 25684176563)) (node (lf 11968745254193172) (lf 7050091930091566) (lf 11968745254193172) (lf 11968745254193172)) (node (lf 202021) (lf 5992632050796556) (lf 202021) (lf 202021))) (node (node (lf 15691169481860) (lf 17069305270307) (lf 14319986188356) (lf 15691169481860)) (node (lf 8740697655) (lf 12528165349406) (lf 8740697655) (lf 8740697655)) (node (lf 58947) (lf 17066889344054) (lf 58947) (lf 58947)) (node (lf 201041) (lf 6909212706765838) (lf 201041) (lf 201041))))) (node (node (node (node (lf 75403) (lf 217441) (lf 6274245542300692) (lf 75403)) (node (lf 14103629349) (lf 17072546181216) (lf 14103629349) (lf 14103629349)) (node (lf 25683648159) (lf 17063668118558) (lf 25683648159) (lf 25683648159)) (node (lf 117413) (lf 15418957791290) (lf 117413) (lf 117413))) (node (node (lf 37558923) (lf 28505319440) (lf 16380778830910) (lf 37558923)) (node (lf 6589011495) (lf 24441808912) (lf 6589011495) (lf 6589011495)) (node (lf 10890807817) (lf 32241644584) (lf 10890807817) (lf 10890807817)) (node (lf 123505) (lf 8741144852742220) (lf 123505) (lf 123505))) (node (node (lf 7120103941) (lf 27700010024) (lf 6486178826052646) (lf 7120103941)) (node (lf 5480322201191733288) (lf 12527360036888) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 107089) (lf 8457466555695148) (lf 107089) (lf 107089)) (node (lf 29672001) (lf 6908249828777992) (lf 29672001) (lf 29672001))) (node (node (lf 42018956) (lf 14182432414774) (lf 8386548860481586) (lf 42018956)) (node (lf 8739122741) (lf 8458288505067544) (lf 8739122741) (lf 8739122741)) (node (lf 25473621) (lf 8741140826210350) (lf 25473621) (lf 25473621)) (node (lf 208177) (lf 18818824204) (lf 208177) (lf 208177)))) (node (node (node (lf 39129733) (lf 205711) (lf 14313536387092) (lf 39129733)) (node (lf 14107824649) (lf 17062862794768) (lf 14107824649) (lf 14107824649)) (node (lf 25954185905) (lf 7895339352758302) (lf 25954185905) (lf 25954185905)) (node (lf 119401) (lf 16521157978170) (lf 119401) (lf 119401))) (node (node (lf 14041895736452) (lf 12528862129176) (lf 8174478674646052) (lf 14041895736452)) (node (lf 14914706983) (lf 25786610704) (lf 14914706983) (lf 14914706983)) (node (lf 29178038921) (lf 16520084232232) (lf 29178038921) (lf 29178038921)) (node (lf 29676081) (lf 11014210853896) (lf 29676081) (lf 29676081))) (node (node (lf 40185491) (lf 15416291016748) (lf 8177090283216934) (lf 40185491)) (node (lf 5516420955310679586) (lf 7259820821862424) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 15187876369) (lf 8739903607184428) (lf 15187876369) (lf 15187876369)) (node (lf 206089) (lf 15961199507464) (lf 206089) (lf 206089))) (node (node (lf 50676383) (lf 30107549754) (lf 24724404280) (lf 50676383)) (node (lf 16257413657) (lf 21221625886) (lf 16257413657) (lf 16257413657)) (node (lf 59093657) (lf 14182002491444) (lf 59093657) (lf 59093657)) (node (lf 208189) (lf 11289081432078) (lf 208189) (lf 208189)))) (node (node (node (lf 43848327) (lf 211867) (lf 12254388970534) (lf 43848327)) (node (lf 23398794378) (lf 15224848) (lf 23398794378) (lf 23398794378)) (node (lf 11428729413) (lf 13766999693352) (lf 11428729413) (lf 11428729413)) (node (lf 33481411273) (lf 7473268886903872) (lf 33481411273) (lf 33481411273))) (node (node (lf 27824823943) (lf 17064347627544) (lf 12666411184164) (lf 27824823943)) (node (lf 25681548967) (lf 15420031537168) (lf 25681548967) (lf 25681548967)) (node (lf 10354461197) (lf 7893279647489068) (lf 10354461197) (lf 10354461197)) (node (lf 65128660) (lf 13078211099656) (lf 65128660) (lf 65128660))) (node (node (lf 9857679021583380) (lf 14042169907246) (lf 22845356074) (lf 9857679021583380)) (node (lf 7664323093) (lf 14176633776152) (lf 7664323093) (lf 7664323093)) (node (lf 15421268400328) (lf 17065815599150) (lf 15421268400328) (lf 15421268400328)) (node (lf 214297) (lf 16373517965320) (lf 214297) (lf 214297))) (node (node (lf 87715) (lf 15418975371328) (lf 27945639996) (lf 87715)) (node (lf 8471209515) (lf 7893140329486366) (lf 8471209515) (lf 8471209515)) (node (lf 30255981217) (lf 15420836846644) (lf 30255981217) (lf 30255981217)) (node (lf 221513) (lf 6697281838933006) (lf 221513) (lf 221513)))) (node (node (node (lf 4757210232804084740) (lf 26218093584) (lf 12668316446770) (lf 4757210232804084740)) (node (lf 14645748269) (lf 14179318126608) (lf 14645748269) (lf 14645748269)) (node (lf 8036632797480068) (lf 15231016) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 122479) (lf 7895482428857416) (lf 122479) (lf 122479))) (node (node (lf 10884489741) (lf 14590448019486) (lf 8177090014781476) (lf 10884489741)) (node (lf 8737021485) (lf 10878088920088) (lf 8737021485) (lf 8737021485)) (node (lf 106063) (lf 7893829403307052) (lf 106063) (lf 106063)) (node (lf 65393369) (lf 6485350165793800) (lf 65393369) (lf 65393369))) (node (node (lf 29173826201) (lf 27423184948) (lf 14317294483504) (lf 29173826201)) (node (lf 25684176551) (lf 16513104901144) (lf 25684176551) (lf 25684176551)) (node (lf 45651) (lf 8457466824130606) (lf 45651) (lf 45651)) (node (lf 200999) (lf 6696319497816076) (lf 200999) (lf 200999))) (node (node (lf 5298136284355380230) (lf 14183643782220) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 17071671) (lf 14039999604766) (lf 17071671) (lf 17071671)) (node (lf 117411) (lf 8457467897872438) (lf 117411) (lf 117411)) (node (lf 214357) (lf 7331837491841038) (lf 214357) (lf 214357)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19868a7999e7a1ad83e23bb908e3dea4821f965d30e9843615f8401964c14696465cf92f8ee53e9d02e3e9659316784b593ee5163b946930f086911bec43e782468b1a286fa22283c21a582220cc46fb97083c26d89de60e9868e1b286ee1bc9e8e782a4fa1be9eaa3078c4e10f83da3b990ae3be840a10080ae14e8562763a50278a46fb1a386fa1bd83c21a58e0230b822236f87ae2dca5922be64fb0f09b62779806e93e65cb9249ead971c4d679e65c379ea5bf6d89de61429ead96ecc5a30365b714684b9952cd42966468b7909b62779a54a10c9e0a1bc83c21189eaa318868a10a65b30f0868994cc13a94c654b95286f21a363ff7ac9e8e33aa3fd1a6c3c21a665336d89de613b83a6127a59e33a87b694c9eb11a6c03e1a665971a2842d952de420f09e0a952853a153a50691a654b790a54a42b8ee679e83c26d89de60e984ee9659eae30983d60f69ce60158076019a3fa0889e9e75d8c3a2bd826236f832a90c654b7829e42952868d96bdeae7aca402966ccde33d654b3c58efa0f09b6277983a61b2a59a0ff8be2314800e02b9eb2763a5aa127a54a78a65ab6d89de6969c4ee79e468f0f0868d968ceee1f7d08e3de87dd967c3a61318495966db6277983a61b286f27828432100468b00c8689965c6f60898691964c95a2cd8c5e334658f2da8b35962ce02799658730b8ccd960db62779a57f3099ead95ce5727a7657b035842995dcc762cd65736d89de61ac9d9e95bc09a91850573ce908e415656b35f863d959c3ae3be8f16101a563003849d3a2d0b23a2655f18f8d767ab655b7ac85e276364db936849d955cf1e943a489954ccea7ac4e473918015953c55a18f654314ea53e02b9e8e9508405393ce4e005654b05185d212f43630d881c9951c3aa14e840210186de02b9e8e1729d8d950cc521739eb194fc53a0ea86d610083fe31480ae7ac85d2763653b3568c9d94dd08e41a4ecb42b8f4139bce6e3b265331769e8d94bc0ce2cd48ff22c88fd946c0d62cd650b3158ccd929cc563324e573958f7a1f964a333d863e94890656d8de7a946a48e1479b62946a48e1479d767ab8c3e928a4a679083b6942a5120fc9e9e27e8022274869679587b27a385ca76381e2553650b942a51a923851e75d9eae928a5127a789fa2749aa994ac0ca10965273a2a52342c8f35942e51a0ed853a9429e0a948842600b84bd942c53a9299e420eda509948c53a9299e420ed8c6e12f9eb2051855e7635b6330f83b66d883f1947cc627aa5b6375d9eae928809e7a789fa2749b610fac3b60fa651b30f83b60fa8c3e92983b614b808e0fc4e633989071945d0ae3be65130ed809e31083f1928c3b630f83f200880967679e7a1aba4a1392cefa392906233d650f3958f01412cf262fccbf23989049942c54e941dd8e940c14612f4a2722d80ce2898c6a24964ff1a79e7993edd9e93dc2221a564f3338849993bc63e93acefa42b8f31106cc0e014841a3038052376829e1cc64e73cc8641938cefe932d0b23c643ef0ed859693283ee2fda4b9937c59612c64db3389ead935ce167ac64cf0ed8c3e93364a7929a48d934c7de125a4be3dd43f70ed83f5933c3f60eda4cb00784b5931d8aa19598b9930c8b20278c4223d64bf42b8f15771dd760ca9dc592ec42600b84b592dc8b227c88fd92cc03224582622e189a53a4d02e3a464af4238fa1929c52275d9eae79e851678aa4a692ac3b630f83f1929c13633883ae13083b600880560279e9e27481623a18e4a3c584a21eea4a31a59e55923c3b692344af16684ad0f9c3b60f9649f0ed809e31083ed926d06a925d08e3bb6493309806e0f8648f30f83e9922c3ae02b8566101647f3a881db42f8ecd075c1d600b81d9739dde679e86c27674a57739a47e2958a6e29095dd739dce629595c229295b5739dce673c8a4e7405ce729f8a667396487921a386217a375921c86621ba399920de7a21b9e6591fca8a29c8a5a7494a5757295d229595b191ec0aa313840591dd8d23259a5939ad662667824666e4cdb336978661c8c9261b4e6742890a63998e6a3ee8ec6253a4732c482c191bd0863ee646b7829e4214f9e29336ccda5e58c8e5e44cdb3258c9a6294cd73368bf63355deb112843277a64672de8bc934cca9a28b497b1718d31256c97a2568b3526acdde2cd499f26a8b1e267646322c8af630e88fd917c53a0639606065961d916cb860c54cab42d8ff9329ccaa2f58ca5915c9ae27564532dda44f2a88bc1912c90e2a58a2d911c90e28d64432ab8bc190fddfa78d8452791643b0b1a4373b390be3ad64331e58b8a0c5642f3b79042433431b3768c0d0c1c31a2c983053fbcf9e42c8fed90acce233d64273128cea345642330b8cc5907c73e1fba41b19d86e5905c26e09182c1904d3224c78c0d903cd56352a3c5902e40e9029c021d19b8d903d71e5b8873e5b3640b1d8874e6d6640709e8349900deb27ab8d4e79063ff0eb85721ed84998fec2221a463f70e983d9) (ReplayFast.packedGroup 6 0xf3463b19f9e426d89de610c854279580567a386de1a2853a0e9a4823b990ae3be8f420ff801219e43cf1a2867e79080567a3853a1509e566d89de60e9868676383ce78285de1709eb278a8cea1268f1a42c8f3635886450f3c6de10c863a3ce908e0f388551a1c67e79080567a3853a1509e566d89de60e9868678286de10c80ae18ea4ea0ff46873bb86867994eef19f9e4214e85427959b6277986a2116863a948a4811a1c68a19f9e420159e8e14e9b627798e167ac85c678a813a9678f1a42c8f363bb400b0f8800a1a14eef19f9e4214e9b62779863a19184321188d3e3589e0a7aa9eb231b8e022f7cc2e33246cf3bb908e41a8cf51a2c0567a3854279587b279e467f1b386890f3cbde2f583a63c08f4610083ce19f46cf2f886ce7ac9d767ab46cf3379ead1a2c0567a385427959e9e311868a1b286de1b39e0a79985ae7ac8c4a7aa8c2e3808cca19590711a2cc460159e8e14e85427959b6277983a61a29eb216885ae16e9e2a7829d8e1ef8c4e02b813a7aa84a630b8d8a3c7908e3c083fe10da58a3325e9f7ab9d761a29eb175dc0567a3853a1509e566d89de60e985a216b85ba78a9e0a7639d761b780ae3c7a50e1035d770e987be137a4f11a2c0563859e8d176caf636f40576d89de60159e2a97185d9015c0566d89de616685be790843278245db0159b6277983a61a2908e3c7a51e790843278285da175a3fd1a2c05614e9b6277983a63c0868a16985b216d9e0a7639eb210d843e02b8c527999eaa103887e1b2907338087a11a2e5820159b6277983a6790843278285da1759eb27638e563c98f8241ca5ad015db6277983a61a29e0a16985be17685d67909e2a7ac9d8e1318cea3958f1e3c9908e3e08eee41ca57e1509e566d89de692086b276783a60f6805601d9e9e7aba40291889b633e468b1a29e79215c3a63bb8f020f680020ff468b1a29e2a1509e566d89de61aa84d61a29e2a6d89de6920a5ce3b99d8e42b85e29349eb11a2c5427959b62779859a1739e427ac8c529518efa42b90623b9a5a67ac85427959b6277983a69209eae9008c263378cfa0f689b601da571150db6277983a61a29e662159e42116a566941a5963b990ae3be85427829d7691a9e8e9359e2a172a54276364d791a9e8e75d8542782a566941a5963b990ae1a29e666d89de62159e42116a4d2973a55991add7614e8542782a566941a5963b990ae3c58efa1a29e666d89de62159e4211683a61b5a53e10083fe78a8be29585d771a29e666d89de62159e42116854275da46a95998d575ddd769409d8d75dc542782a566941868a7999b627798856790845a0f0854e9739e2a12f814275d887694c4543959a5069658ee642b8f160f09b6277983a61509e8e1c4a5aa1a6a55e12f9d8e78a8e5693565ab1509e8e959a5069658ee642b8f166d89de60e985be17685d68ff9e29957c0ca1076507215a5aa79045431a29e662159e42218a5666d89de611683a6150853a9419e2a1719eae9008c2613d863e94883d594ce5661a29e666d89de62159e42116a5d1941c54214e868a799885679088629599b62779845a131a5963b98eea42b90b23c58f3618fa4021779d8e94c9e79150c68a7999b627798856790845a9419e2a1508862131a5669658eea42c8f3695765071a29e662159e42218a5666d89de6116a5069409d8e970814275da5d313c81e2965a52218e65c30f084bd940c3c294065239488ee9941c85679083c2155a50596fc6d6314a5d1965c68a7999b627798856790845a920655337a8c9d215de7a96f885697544af05084ad947c5b69549b6277983a614e85b2127813a76364d77ac8c6e9654857215868a7999b62779843611a9e0a9479ea992ecb822cd48577a388561a29e660f09b62779a5c210d846a92e9e0a7aa9e2a9369d8e15b9e7a96f87b693565c3970a5d7959885662b64bb215868a79983c26d89de610d846a7829eaa318a4b9935d9a616ba4d592ec59692e65671a29e666d89de61afa4f6767651f0f0871231885a610864f70f0a4f5934ccea95963ff7ac9d8e395ccea15d813a12748573959e0a21580ca16aa5d678a84c279ea4d21a29e666d89de61ada4823b990ae3c583c2109841e31b87128ff64db16a8c6294a64d31a29e660f09b62779846a9478425215ce56782a5d678a9d8e215856e15d9e8e7ac8c6e97748579759e2a04e84c21a29e666d89de60e99e7a1ad88569208ee642b8f1693664836d89de60e9a481215c68a7999b627799e7a1ad8e56782a5d678a84c20e9846a7aa8c629779e8e21587b693465cf02b85660e9a5e61018bd62f883d6973a5e1979c3a63be8efe42b90b23b98f1a0f58bda978648395f83d5395c68a7999b627798436130868a7999b6277983a679ea4821ad9eae30983d63958eed3d8c1ca0318b351e1c3a63078dea0f587863ba90b23d865e304e8566127656715a8c5295965df0f085a61c48421975c51a75d84c29759ead976c0d610965d76d89de60e98c26)) (q (ReplayFast.packedGroup 6 0x9acc26a5ea4ae799f8ae668e66af2448b359aac24667466a70a383659a8c3469a7cba2283669b40da69742d8ffa2b8cad22b8412301f81229a4c032098668f09ba5759a2e63a25265772d582c695d87e12b9c73a59c87269a29a2a03e99d29a38db668d8baa2b48b560ad8eba3af90b64278ffa40e8ae61f888ba22f8a3e27a9a2d9a2c73a59c99d238aa68a68f656309aa5619a3c246990668b2e0926649a8cc236da68668d8ffa2ea824642d8eba40d82b61f880de28f89a62448eed9a1cb5636d9a3662bcad22ea98ad9a0c07a045667f68ea67b3889a4199dc2463d166733168cd199bc90e2cd666b2989a31999c456854496b25a8b3594dc75209b8f452f1caae2f14fa333ea5363e85d77241a4562529d763f265eb97a8ded998ca9a27a665f09a8349996c22e0ad665795c82c53e5d09e3ed4edf3b78f9621e665303e94f5993c83e1ea6637348a635992ce2638c9a91991cdd61e58e0d990cdb668d663f32680f622f895198ed8d23eb6637071a44598ccad22b9662b389a62998bcc923269a5598ace2e6a56627241894d988d8d23a8661f28fa5c62aa8ab69869a2a68c9a2e3eb8192241a43f26b90be90f661b9718aaa68a98ba68c66170649a31984ce0e3178b3566ac82e66a660f9129a31396c01640b8e59982c26a0af660703b82c5980c82a90165ff0c1830a0a287a197ee46e3b0500741090053accf9a3ac65f70ad9e1795c8ea977cdeba77c843e785643f3f68a0d634d0be3f6462f18b862a54258cf1c9812678d82cb03b80f659d42b70b28b060ad58cb20986e9631c38a97558c32ac89f962fe5723e358bb3268b5a03d8906296894d62cccae36658ab3d390315dbe23611fa43d1bac3fa1ba56332a9a4453cbd0863cb472763287260e698b952bc656224507305282051c9d8ba62ca51e5db98ca41c98d22f28b3a2dd8b662df8bce62f98c658c8ad209a8726225873a37198c11c9d8b262e883262a88365db98ca41c98d238794ae633818e2f2a5c62df8bce62f812658c8aaa03c81d675f47231c88b321c965cb09a8f45632e5ca63265f3095828a2dc830d97bca2207565eb32a9095979c31e977c6e61f08f523dbd0b63db65db2b488be2b84f4f42f8f4d975cb7e2f258b362e907263498b2372a5ca632839a2f38bca2ce8b762d98b7e62f98c658c8ad209b875a630d0726348e1e52b98ce03c8aaa0b198c23ada5d3241900f42f900e2c665cb41c8e2263465c72aea5c32dd8bc196bc6aa82765ab4328fe74218fe5969c0f20b165a3372874a90658bb41c98d238998b9967c2460ae65973188ccd962cab62f0658303c82b9850c8be850657f2d38a862ee4ee33e68ee195eced61b98f574278f5595dd03a95cd09e3af656b3748c0d959c26e203a56194cc31e2ee903242f826a205a531950e5423b365632d5831e957e4c60d264f308b82bd931e4360af491709a9e9d04ac2962458b35049c12600681297accc7e1ce8e0d62dc0f225258af0918ae9487c6768d0507362d8db663198ae93c921e9199071487d8b6487976e0c7881e36d98c662ba4f27ac8ad262ea4826328b3e48896321e688a293190b63fe8aea956c22e0cc64c73b494ae0d3818e38aa4c663352232cf8ad209a82460d28f1a2ba521f36d98c662d98ae93c9eb22b4921e488a4660cc8336632822e2cf8aea3fe90b63d48e3262ea51e62c8676373881294f963209ba5471d186e594fcb8a1e682820d9831604f80b68ff64f393c976e0df838241c98b993cc81e94f98ca2ea8e3262e839258c94ae09a824693c873a3d1654342f903194fc39a94198ba940963194ccece0d2651f20d829a0da4f032e28f01940c7629404f472d28ad23d14f5f3e68f5d3e5d0423e565070e5a465940cad22d2826a09182be3ad8eba42f90b63b38ffa0d28b962ba64f32ea8b3e2b482462ba8ffa42d8eba0af82ba1d180f238a98b262f98ce935cdd6934cb823308e0d3ddcf763fe64832dea40142ed0be42e646b0958331918c2c61ae82b9900c39a2f263ff094824a0145eb32eaa4666325eaf24389a57a7c7f20c783491b1c6761b15dc72549d9f3fe9d7742d8fb13ffd09e3ff507338c98c93ddd0b64304f472ba82be3d0cffa42d8eb93c6cffa42d8ed13c5c2820c34f030a2830d3bec1920844eef36c8c0d2fad0423b7485b0378211215cece42f8f851f8cb562ee43db01d83d91f7cb6a2be468b2368af919fc77e2d882c518ec1063be90ae39c449b31d8c722cd43cf0ee8c7695e40570ee80561c38b3631da5d9015c3ba10887a2374a575002db62779867e790a5a619f9e420f388563bb80567a39e7a216863a782868a14e85427959b6277983a63c09d9e1f7800a1f88f7642b8f161269e2a1709d8e0789dc5002c3a62f68bea00247df19f9e4221580567a39e7a216868a1f78f453c0c8563bb9b6277983a69724eef21580567a3867e7909e7a216868a9684ec74108ec5215c5427959b6277986aa79e468721aa5690f3c67e79080567a3886a) (ReplayFast.packedGroup 6 0x27e675b499926a934a75736ca569985cb320c565ff33f8d9542bc2820c5509b68d8baa2cf8726985909a42b822e674a5fe28fa63d9d4e63232a90362ee66972c48a0d97fc22e68d8baa2cfa696690876e2ba8caa425a5fe31fa4dd9a5ccc297fe56e26750af68d8b3e2eaa6164269a2e2b98b860c282825eaa69653c509b1c99a362b9926649a8ab297f822e674909a31f8cc2690876e2ba8caa425a4dd426c99e42688de42b816e8ff65ff2ac8b860c28b2e2698cc297f66172b99a360de97aa53ca61668ba69729e8b3e2ea8bba40c98d2076a6962a99a3226b81922838b120d1831e682669729e8b3e2ea8bba40c98d242c90362b98b8626688ba9a558cb06498c9985d4f268d8ab2985a67999ac8ba2b866172b98b862ea8b3e330a7522698bba243a66942cc90e98590b19d4ccc226788ba9a6674f203831e901674b05b89f134cc28634c67472e883459d0c90e2b15dc722f8bb2771a6319cfc81e997673b09b87460b0673702488f52dbc14a2db66eb9ba90c99ccc26a06482ba9cbe5729b7672b06f83659c9c13e05f67232a9a6cd991caba991671724181929c5a6dd952e54a2ba671f0a683659c6cc7e9c5cf9625367132dd8bc99c3c8ba08b8af99c2cb120b1670702d81199c0c26a9bfc1929a866fb3f98ed99bdc9f227a809223e66f33d082b52c6cb1a91b894d983c182064a60d9bbd02a41466eb3f98a119b9c07e04666e32549d9e2b866df3b58fe29a866db36da6799b5cb1225266d301e817e00b81199b3c90e28b50b3240890e42c661b2418a0d42ce61a68c429f0a790b19b2cb7a2f066c72c78bc19b0c1da0d166bb96a8a099accfd24004ba72e990a59aacb662f2668f0a380519a1cb260d9667f3f090c638666472dd8bd1990cc3a23d64ff93f8ff998fcbba98dd036987ccaa2ba464b8fda522192661b26b8a0d978cc1e8fd65b70a38229964cc3223d654b3d082b994ccb662f0652b37a8951937cdc637b64db26b8a0992dcb2a38364b302688f5924cf4298c647b30c88ed905e6c268e5deb2438995739c7529a358cb28b9a31488c07e0218af942fc29e42dc0c22cd50b30a4805142bc09a92d509f2ea92211e1c46a1e14e672d78e65426c01a92c508f37398c9422cb5694c50876d89ce5420cb4a905462f185862d0f6cc2a0f6507f305a54912bc51a12b50770efa5b5419c3aa978505f1119de9410c45691e502f0eea4dd3e6c3a692443ff0ea83fd1a0c3b21a0467b0ec8679101c3aa101440f0ea840d100c3aa100449f0eb849d125c3ae12544a30eb84a1129c3ae12948cf22a88cd234c8aa23448d722a88d52bbcad22bb43d70e983d50f8c3a60f84aeb2b48ae90f7c3a60f743d30e983d13dccf9a3dc4ba74108ba5397d0423974e534238e5139ed08e39e4e4f42c8e4d3e7d0b23e74eeb42c8ee940ad0b24194fd34218fd13abd0863ab4f134218f113f0d09e3f0501b427909936bd0b636b501742d90153f2d0b63f24f8342f90193dad0be3da4f2b42f8f2926ccf8226c50273e09081408cf824174fab3e08fa93a7d02e3a74e7f40b8e7d3d9d07e3d94e4742b8e45407d0ae41d4e9742b8e9536bd08a36b4ba740a8ba5406d0222e950174098ba52c6d0162c650134078b193f0d0122c64e5f4068b1926ccfc226c40173978015394ce520056443313840b0ea84091bdc2261bd869190cc37a8fec2820da5e572e2a645779caa698d4f031e58f01395c3ae3955a3f0efa59166ac3ba94a58cf30f8dbd25ecc6e25e43f30ed83f123bc8b223b48fb22c88f910ac3ba10a442f0ee842d109c3ba10944230ee8421107c3ba10748f322c88f123dc8b223d492722d892512fc3be12f44b30ef84b112ec3be12e44b70ef84b559cdb627794ffb1509e551a5c3c21a54fdb0f0a3f93eec28a90c4bc72dd8bc53edc37e9474ecf0eea4d90fbc5160fb4ebf2dda44134cc0528ff827e0c24ae71c996722b98fb66908ffa9719a2a53c8d322f28bce2c98a3e9868aaa2ada61e3eb9a3268b97aa42f890626b83663f681822834d3353ca5c668a80fa2d887820e08ebe5ea8eb63b0826a98790be4218bc23b38fba2c78b6662e9a3668c8d3268b8a7298f4d3334c818228a835234899a93fecfb66908e1e68f4fb759c87262de8bca2f094f20e08a3e03b97aa3eda5c69628aaa68a9a2e68c8b5e24189ae0648a0e3f690be3eb8ea23ad894e08484763af4fb759c87269ae87262de94f268f863259c80ee19b8bc22f283825ea826a3ed812668a8c967918e026334fb728fa4422a89a2e68c89ae06482123a890be3b38fda0d48e162844ebf0e0a6b20b14b6f08b832d2b9cae699f96721c9a6ba68ea6c259c872653c80ee3fe9a2a2a18b6e37599f609ba64295d4b6f3fe9a2a2d5a64295d87e22c4903a4278fb63af894e0ad8c7e3838b6e9aa9a35990cbaa9904ffb2d58b823308e0e37599f609b82c63ae90b66748ffa9a166c338a9a3d9afc29a20f8375630c8ba05289d26309a2d9aec76a67466b730e8c0d))) (q (q (ReplayFast.packedGroup 6 0x2aa8bcd401c08a0984f4b4018f499facab62f367e7204a5a19f8c39a2f364cb9328f35239c90e2a989a51f7c8e609787dd9bde5c62ada6f59f7ccfe36664d71e4a4d59f6e5429e767d71e0a7cb03b82b5994c0ee994679b2e08cc2265678f00781199e1c832224677f241a7319d9c14601467630718a399d6c61208459e3044839a6785ce72aa8d2236959e39d88112690837e6789ce65a195065ef9a9209a9a1e8cc8ed695ca7ce1c95ce79f4a76699e9ce607690329e7a7ca28f89ea30e8dbd739ce229d659e3739837e690879237599e26a396866a095065efa4d209aa78e69467473b5a5720ae59e37398dd61e4837e6789682514968a5808baa934967659ba57e0c7881e40c81da0d3818e598a1af20c94ad678dce637587920df9a4286b95025ee9a8609aa4d26789a4e68680f28cc831e2078ed23b58f6e95ca6970aea4620b1a6371a987c186bcdd61e4837e2eaa696934a74686b97ae5e7a57e091a6359d1c792375a4d22ea826a9d1a77e07690329e7a57e9e699d69e0c31e207909d9dfc26a1e48dd6934a7869df94ae2a180f29e0872695d881e1da99cd9d1cbaa9d194e653d8ed23b581da0918caa95c90320aea63224fa79d9a5d7c2688831e207909e67a5ce70df9a4273996865ef826a67f9a826909a1e8cc8ed695c99e609187460af5ce70df9ce69a596019f4ce225a3669759a882a373827a5a08baa59b96660c7a74e19d8ed23b58f6e32a8f561f086e61ae8ae9739c37e739a6965ee67673889a899a5d9fa20a8dce09a9a1a678a3321d1867695e5ce7739a67a9a5826a9f4903240e81da95ca73e9d982461dc82bd9f4cbaa9e7a7ca28f89ea22e8ae23fd81da388a7659f3c7829816697388a6959f2e79e29ea7c73889a6d9f0ce2267167b705084b599ece225435ce70df9ce699e97a609b8dce204979e091a7b31d1a7ab19d82be1b9a24f3d38eb5739c37e9eca7b673987ea213a24e2eaa7aa3b481da32a90322b8a79e22e8a3e27a67ab09a83529eaa7bb0608d222a78a31893e24e997831e67c8f46673624f2ea8ed20768caa40c8aea9eea79d739e7b29ed826a2ea9ce652b872603ba54a08b824639a833a672882e0fe8752797a24e9efc0be9a05ce72229ce63808a3e36a67bb29e824667667b753a94ee539882a091874695867b309a8ad25429a026888dce20aa3323b581da2fa8fc240c90ce240a79e3868a3e2988cfe28a9a799ebcfda1a4833a00f802205f678309aa7819eac26a99783520c78192685492f24b8ded9e9c0f6084677320ba7719e8c196285679f2ea8bb99e6da0e2a19a1d9e5c1da9e4d03295f6763044839a0449a429d88e2a5a19a825419a520df97be09aa78f03c9a1e8cc8ed695c82ba09199e59e2c61206382119e1c26a1fa88329e0e65e0d4831e06399a59dfe332683677b22fa3a99ddc8229dcc18e0d45ce71ce9ce61c9676f203831e40c81da90167639d88b8238a8e1e6a4676b205834d9d9e6966819a260c7880e9976763690811238a92865a19a8249f837e5ef8e1e6a4a76267f87923758e0e32d8cbe30367636798f4709a82461d182be3d18eb62e581da980675f02383f59d6e6968cc9a259d1e1ae8cc94ed9cfce2267b66db064a74628466970df97c5739c0ee95d9ce609aa67b0df97a1905c192081636706483458ccc31e9cf61af0df9485690da425a08b566a05a432d28b3e5a15a3b03b9ce52b9cfaa3bd41130448ae62df8bca2b983960445a3706c836568bc9262cd5a2b064a619682cae29ac89e167dcbb2915a6b22b859d39a583455eac1da0d3526730e88ed044c1129b69a391b8c90e28a41131b8811268e9a362ea822e2cf8aea32a90364998bb953cc9ae3e0526768a8a8653c46e30449a3a5eaa67a68d9a2a4999a2e22f8baa2cf8ae23fd8f4e1c99a0a2b98f0267499f61d0867636c868e0fa88ee8cca1ae2048dce38086e210fa36549ac09223c526799e9a0a2b9926649a8b8a3c099d267d86761a39a420a083660c2822a0cb80b604f817601457ab68d811268a9a3a90597aa68ba69b22f8baa2cf8a6a9a68bb95eada2a5ea9a3568ccc3a23e57ab2ea8b3e2b9837a5ea94f22a1a57e40c903607698d232a8ae222e90b268c89060648a0e2858ba2385834d9d2c1920d366ff241a4d999ac1ae06e8051983c9069bf50b32a789e9426e5422ee4c4331088fd044e41668e9a3642690b2044a6798e3ca7a2ee58c32aca749044cae6044810e63082ee9d658c33308ae679599f649a9266674832e6828676630817e00f813e1a49a427cac2820d95a4367d9a0a204884684158c33309e5605b805209f868e08a50b32b98112043872653c80de2ea8b3e0de82e60bd97aa9d69a429839a2e29e8bba40c903641198d232a8eb242c98c22a99a3206498cb081814a0ce58c363299d21db8ae27ca98c28e358cb53c814a05f820604f98c9983d7aa53c8ab2983a66a2989a32243a44a28a89f2348816e072666b2ea8b3e2ee90364118caa3ac8206052a66a) (ReplayFast.packedGroup 6 0x1ada34d80fcc0e387943e00a804e00e88a21e4879a1a483f2491842a4d291aa4c4802a0138db650a8262091a03e19d938180fe04e809843280f6a9b4ea88be4ee6a9713d84de143a2e68a99f2641dc14241d5deb2a99de92bdcaf623e6a933158c0daa3ea8e66d818e53f6a8f0688192538686f051a86daa2c01a00b817daa1d5a672c8a727276a833478c0da9fd3c2a9ece224f46a777338e227356a7338a958da9bce2a6886a6b70f8e227116a67a989b3e3879b39a98ce2238a9b41a59c0aea5950430ea9041a97c0be0456a5ba2f8c9da95cc369d76a531bfaa4f3188421a92ce326656a470c7a65da90cc3602083f5a8fce7e3bc6a3b263811da8dc81e6f86a3331880be10a6a2f6be8e226c06a2b31b8421a89c0ca1075af76bd81925476a233378cf96b1c80620a9ac5909ca029096a1f01f811da86cc62a7a6a1702f8425a84c0be1076a0f02faa0b3188425a81c1de0546a0307780a603f69ff20b88265de69fb63c8e2263e69f793ea9b5a7ccb4e72669ef20187fe1fd9815a79e9e63bc69eb109803a30369e73a48151a78ce3249169df38c9939a76c82a2049829a75c0aaa6a69d331b8425a73c6d610069cb02a8409a71e4fa0f569c333a849da6fcd5aa6ecc4a32869b702b8582a6a69b33378d4633d69af637881e5dc69ab3148405a69c13a93269a304f81cda67c14612f699b40ca79f2cfa79da65c406a64cca2a63d0223c3698b02d81cda61cc6e66a698301983d1a5fcb8a38368530b4a851a5ec05e8fd697703580ca28b6973019a3f5a5bc97693064cb33a8546190a4ca127696b02ba969949c6429498159a5acc4ea59c54e190a4ea10161a32f58be233e602b80aa05a1b0a1a180ac6ae1aaa029a58c3920cf695f02e82d29b9695b346891a28a69572608c3202188f9905ca4e9055a0b2d09a09a54cb022c48bba9508349a53c17a0ce694b3728c9a37b69477c7a18e143a305a50c4b212f814214d693f0218c3226088f5a4ee93a1d08746597693b5b38752646662f1d19c258b8c2562be5dfb6458c8e6415dcf77e8462112847a7735dfb8b8846e10f9df98b8e2e277564771c9a62e91d9a95a4de09a82f843e842690ba4da90a7c484de7be690b13aa909a4ddf3e87984da8af6933a4c84e2141a181a4cdf1a1359f05a4be1aa1eda16da4ac43e112a18da49e926a4aa2ce1389f49a4ac4e61449f15a49e3a28ab84ea7cc62930b98115864e29286484d68bd63138c4a92687d84fe875692713b84f68e86313864a312142a2f5a48e25e15b9f8598fcb3e98f691f085a91b3ac9045a45c3860da67db2cfa7d9a44ca9a2f0690f7b584d67b458ff550861a63f690b143a175a41c08e0f9690367b867668968ff203880a5f268fb16884b18b8c456852628b6f69c8a19d9c25861e28a861a2e2131a1b5861c4d2137a1858a2e2a28a284f685b68f71d0a1a1a3ce8f229e8a8e5cf68f351e8a7651a68ef0df8335a3ace226044a13284a8e72e48bb9a38c37e22668df3889b59a36cdaa2888d99a35c0960278af92e6cab236a4b6b3b68fe63b581922418fc22e68a0d1a2cb6a1a268d3209a6b9a33c08a0248af99aecd1224189ae9ae8e19a32c36a0a38b260a5836e0cb8afa04f809201468c704f81d199fca8699f68c3328a8bf4088ef5a2ee0e683b87ba83368b7023833da2cc0221a46873a2ca8721ac86ae82868b3803a1021b0a0992b9cae623368af8a6a8ab131a2d9a29c80e09ea5a20c78f5a2fa83553d2c37e0cc428f0a383691b1caea3d286c5a28ce2a5da689f3288106416ce7e416689b2888ac5a25c9ae28468933879761a23ce1e57c688b968a887a1da74da20c26e09a97ed9a3c2969a3687f1aaa0617dbcd127db4b1b2418b1997acb4697a8ae9a1ec1c60db65a309ea5a1a1dcbea3d65a0b2ec88be682687380586aa80065a3203a5a1931c27a931a4058a7c6768a7686f17484b5a1ae4963a3629f202848e8a768672c98bc9a18ce226b86857a15a866a18a28e1419f0da19c4c613c84ee7c4686313584da7c76857a15a18e7bc84e285a6857a159eee13ea175a17c4c613d84ee8af685b13584de8c1685713384ca7be685308782a19a4c01a9a4684f02583e55f3d7ce20b881a60557cf5f3881e6b0684b209881220a97d1a11e8466fb881a6b568472099aea20397e9a10ce1e61b683f007803e098683b3879c85a0cc67684165cb2eaa5c924dcb52a0c492f2b4892e3fd900a32a900e39b90960b0893637b655f09aa55da0dc09a23f667f03ca57524cc90699f492f2b48aee24c82c23ad8e6e40390aa24b493324c8942403909237b68332d18b625d5682f2ec8ae9258c9862588b35a0acc5e3168b35a05e81628b68272ea8ae91b1c7d61b1682329b9dc5a07cb3e2d28b425ca681b5d78b5675668171788a29a04cc2e36f680f30b8c0d9accbb2277a6b22ba680b709a8073879c219ffe7fea00e7fa38a9bdd9ffdbd63879bd99fece223879bd59fdc26e96867f309b82bd98cc8be98c67ef)) (q (ReplayFast.packedGroup 6 0xca89edb2ac6021238589b29c3469b68b9663490321f86aff3b681da3f99032284676b063a769972c246972627f1dcaafd87fdeaa87f843a89f6ca32468b35b27e42e0d56b3b29dab39985cb229856c9bb2696461db96b5b26c7721e09901b25ce226556c93828ac8f137a0d9b22c9f62bdc09a2bd6bb34098f0d5bbebb25bb477b1d9877a1df9639b21c3c20ee8735b20c446a756c7f30e88fdb1ec90629089491bac27a20886e997ec2c297ea625b1dc26a90e8345b1ce47e0846bfbafe834db1bcbfa0146c6b2a18215b19c31e9d243e330a83e1b18c0ca0726bef22fabee9bfca429bf6c5f236a2e1ab4ca9aab48a29b16ca9a2f46c5705e8335b14c17a27c57ab5ea8f85b01c8bab016c4f3488d99b12c906b0a6a3720aaa35afbebeeb106c4726bac19b10cb462ec8ae1ae7e2e2abc8256ae76c3f376a6adb0ac19226bac29b0ec51eadb6c374888311b0cc18e06496a1b0bcaaa94c4fd79438e8d277ca7e0538fd62776c2b0d4a6fab066c27293a455b08c18a3916c1f064820db06ca4e2836c1729c89ae68a6c132dd890e2a88999b03ca720854fd70838eb23f56c0b3a88211b01c22eab06c032d9a8ceae56b93037ab91affc16a0a749df29f814e33b89ddafee47e0834b0b26b8192293ab060d18b0aafdd0163b46bf326baad995ed8f217f8725931e6faa25640709aa4c690186ae95e6bef3f99001afac81e2019c3daf9c08e92a602b80aa1be8ca86b281a6be31268429af7cbfa3008cc98a1cc0222da285af6c89622886562136bd703d8a723269dc5af4cbfe3018cc9a0dcbf6a0d6bcf64487566d46bcb006817daf1c13eaef6bc309f8051aefc0b60726bbb59480f651c4c430278c41aedc8f249a809a0cf6bb322f96f5aebc39a2285e177858211aeac0960fc6ba72638cd5ae8c13e0726b9f0248339ae6c41e10880d21266b97990aac1ae4cb6209a82c1278c3b60ef8525276c9da2e489e1ae3c81e20a9be5ae2e88a5b662d78b986ae8b56b8734f8c9277e659325ca591ae0c65a2286b7f2c88b261ca6b7b20c84bdaddc81e20a9565adcc0b6045675f30f85229d76b63ad896c61db96550a4c7221cc82921a5471b30e809223f47171c687162cd6b6f050817dadaced2a916b67207882e6b86b631dc87826446b5f3b5a5729f36b5b2478a39070c1c20146b571968da1ad4c816a916b4f091a82dad2c91231e6b471968891ad0c18e180820dacfc6562266ad72a9aad5aceca467316b370da836e04fa9e9accd34e4d480519d0c9a29d0899dacbc0be0476b2b28c8a3a2438acdac9d4da03c996dac8ca6a57058cb08b82b26326b1f1f5848e1f16b1bac6875a1dc9b55ac6d6ca1d296ddac5d2220c26b133238c925316b0f006801e0726b0b2dd8aa27ab6b0726b81920d1a6fa2836b031a58735abfcbb299d424f093825e014467f1fc826aa91a43619f50070cc90060cd6afb867a81a8a55fa77f99f7e1359fa58d7c16a0cd62a38a8a2ce8d787ba8e862a3abea2be1eca2a1abec7be1eda349abdc8b62cd6af3990a2e134ccb2634c6aef16685961cc422b09f8229036c2860366aeb0f083ba1cb6ae71a5872dab8c9a62668c3223f6adf02d807a04755db29f8a7629295d9ab6cad22ec9015ab5cd221b851d706d8a39474d1d24758051a19e8660dc6ad32c78bd1ab3c29a20f8369a86cb1e28b66332eca631a7ac2960878051a76c3baa7a696b0eeaa19a52c756a52685b112a9699f3cb629f368232d0a821771cb4277167db2d8a7d9a12c7fea765ac720b9ac58a4c07e8a4663f2eaa63da06c4c6a16677724da8195f3c27a9dd4dafa1297cd26ccad636b48af22b89b1420c7464204af730e8af5a45c282a45685302ea851ab2c0820f943db0e983d912bc3be12b6ac7076a65d9d4cb3e2eaa751ab0cb662be6abf0e5a5d5aaec37a0cc4f170de8f159f6cdca1d68ded9d6c0f29d666638df9f26274a371859c3929755ebb22ca66177cdeba77c845611ba1658a1cd2e28e620f2fe8dbd7aedeba8a1843a883505f773a7da417a15e1179e0daadc8b222d8b862686ab322d8e0637d8b35aabc64e9e16aab03ba575aa9c3c6a42850aa4c5a0b29c9a09aa8e94214a68aba2aa1a59d2c81e9d253ff2a7aa9d4f6ca3e9e6aa9e4ff8a4629a93d94ffd3fe29493d5aa7c8b227a62e32dca2e1a9ece32a9e68f722c89f59deca429de67db7739e46866843a88d679b22c88b69e667470c7a1d180fce2a80f634f2e288b6375828a2cd61d39f6834980fcc0e8748c0e80f9382387943e0e491aa4c48db650a8b4a091837e482914609aa3329d180ee491603f303a03e874ce2e4f0603f303931280fa1d2303633f19da8f5874c04e1a5938200a83f2387943e34fa33e21fa34e4d288324b58d2e341a1bb86eaa9e87486aa8e06a9f1a8869e87a634f4e086768d392861f5a32a1d092458d3c6ca00e864e491842a4b587420fea23d8cfc02a0fc88961e4879a4d2867600a804e204a34286a8db61b0826281861bb86ea33e) (ReplayFast.packedGroup 6 0xc783422ed83a22148e2a20782ba45c8db603981865d68b3e2ea82765d3a44ab31890e2a5acc20608cfe678834e3b68ee23cb90d2b2a8e1a5ab8dceb45a8161a296dd09dc81e0c7819229893f1061c2ba03983422ed83a20d18e2a45c8db6207831e214826a2d5a3323b48ed63b68ee23dba5723cb90d209da44ab31890e2a5acc20608cfe678acaa3868dce061a7826ae9b56b45a8161a2c792224427709d8a62751a7826f042778cc8ed695c8ed23db8b5609a881e0c7a1d2061dbce9a580ee66340e70d18e2a0ae917236d881e0c789b645f91b646b975a5cb8ad22cf8baa2a1868a95fa952874903240e8b1609d827207690ba3e08f96386834e339818622b801623080e6252517f2078e2a0c7826a2d5a3323b48ed63dba57245f8a8603ca1d29a59bcd45fdd0a9e09b9d45cc3422ed83a20ae83462148db6b2e8db205b817a05d99e212e93de50c8ab2330a4d69e68b9a1a396f2221865645e917e8a7917150cc81e0c788fa42c89ea28f94321a29746874a79e09e90325b581da1e4a76a86b96a150cc81e0c797265c88b3e2ea81924fce74aa54a8e54f7c81e8cc8ee243493de2ac8cc22e68d962228cfe9348dc238653df8cc81da40c8eda3ab8ed695c8ed23db8b5609aacba05d814a36c8db6207831e23e90b227a8a3e9e7ab424f780f2632a6966ee53df4f893de6c18c0e195aa8262c468b2d3831e5bda7490aece2a0d18e220ae91c246f976a9adad565d481da298acba40ca79e0ca975e1a29732421cb4e5bd42bb0d08bb60e8834638a8e2209a8b568cc8ed63b681da95c8f2e40c90860ae9d5e2eaa79e95f8a3e2989d1a755a44ab31890eb30818233f9a96b2aaa62b45a816224999a1cea6050aece2a388a3323b5a5722d582ba746868a08b9bde982876a66642bb8cc8ed695c8ed23db8b5609a881e38a831e03c96f60b182ba755acc26a59bde1f5a635421c3468cc8ed232a8b5609a83422ed83a2207831e388acba052832a05b817a05d84ba42193f22acaceeaa788ba237acea50ca6b63039d4a32c8192298a5feabf53f34fc9a3242c53f307690324fc8a865bda1d275253f37439d06298a79d421c68a36e83f67058a9ea5693fe9048c0e00d93f20468a8603c9085705e3323b68eae3b5a5722d5826a7128a8603c96f60b182066f1873a1d1ad4e86b9c15712e33207690323b48f6e207831e6969ba274187d6b0787c6a1784d287958af2c38e195bdca86064ad415bccb822acad3a3bb43473888e2a0d1970246291865bfa6b636d96f25bd88db0648a629e79032634a6da9cc8b12b4f434738a83422ed83a209a8b560d188da36d9c4a71f9c4e3fd8b5662b9b6d713ce2a076a6da9dc9c726b9a44ab31ad1606085e20d4889220a87926fa5c4b0d08bb60e8834609a8b562368b822ac8cc29e68b9ab4e8d9627c86563bb817634e803604588e5236ce2a38893927238ab2b56a6da236acee3fdad1e72043472d5826a38aad66b5a8346715ad6271f80f29e7903a95c82ba0919b6d0d1cdb2b2e817623e90b271283469e79c4e6329c6d0d1c34640c6d6b36dad6738a8e224e49c8e71698cab56593703b9935b08c186b086d632a38a8671564b71daa6056d9cb1e92d4347712834671ba67e6d96d5f1e4a1ad712ca622a19c490d1c26a63481da983834664d6d5b4e3a6b671d6d57b19a3325d46d5338c8e2a56a6d4f064818e6ca6d4b31b8d2db51ce2a7319cd2a66ca629cca999b17dcd6b179ca5b50c906a396d3f3858a159ccca62b42667f091a63d2bec33a2798af993fe4fe79958cb2418a522d5826a03c81929b6a67e9cc8ea2632667f2d5826a03ca67e0648b96b1d66a329881922d3a57e2419032a3998d29a86d3b32b8dd2383888a36a6d371409ef9b4cc04e00a8261659d4d203c99657ecccb63835ecb7b281f67ec6d2f53780f265c6d2b6d08d026ca6d2738a9ce1b48ceb60b166db29881da634ad0a385a6d9b47c8bab3a6d1b1d4908db45e44a16eacc5755ce2a7556c1f2d5826a2988192b078bba9b0cea22e5a6c1b34c0eeb3468272cfa82503ac0ea09082b9b34c7520b143470648a6240c81da09aacd22e58345b44cc3a27a6cd32d5826a4118eb240ea57203bacd2aaa6d0f00e804622d81ca28b6d0b63481da064a69f0d4834e2c4a69db41c26a0d44ddf3198dddb40ccbab406c3b023ac39b40ccb23036cff187820db3ec91a3036cf72989c95b3cecf25658a8e7286cf32a18a8256a6cef2ac89e9b3acbaa2b86ce72a38a627046c1f298ac1db38c61e18a8725b37c0de0c441c308ba63d06dc1b607045ef10585edb36cf9e41466db298a6d9b35c1929b68b122856cd363282b9b33c0f2002676b0c7a769b32c0f62536cc72a586e1b30c17a27c8a96b2d6cbf03c8211a39ceda0768fe640ca8e628366b72a790b2a56a6b5b2ac816b2a6cbb27c8ab2b2dec8a0ce6cb30d3858a3cb8ed9674ca622eb8bba40c81da63499d18e3cbae8e36caf2e58bb9674c9ae27bc19267448db236868a)))) (q (q (q (ReplayFast.packedGroup 6 0x2a98cd2a0a8b7236f674718295599b6c14612d65ff3ed80ca10785d690c5dfbae19dfa3269b9d2dbcb72096ab15275c8be45c8b6e27565f30c7827a20383558e4ca9eb145ef30caab35705e4320df8f4a0a3a5fd4ddc0a601681de041534730690422338f9e3bf53430bd811513cc4f27bc4b072c18b1225352730e38e1e49c99c14c2c8420da52739fa82ad49bc13e045822a0144f77110a9cd2e6e7c266f44af0e4aabe36d879a22888961fa928a12b865a1958db249b927624aa4d29b68f4a0a0a8ee0d9a33e3708dd2043a8c64ff9c1642c8c0e33f88ba3dd8b9a4df93464b4927249f4b9b08b8dc22e68e1a4308caaa0993424dd92ca49cc67649c4f774c2930e3868f7645f52770e4879a228865649d88958dac27a9d1633f0e48f4a0a082523ca528b20c900d49cc3be0f087d6123a29912bc3921e688962288b8aaaf8db20cc8336094824a93d83f212b864e8d7900e49dab9a0a083660c580b6ab7a8c699b8dd237c8d2e49cab324a2a33e3bb92da4e1928e492633f49392de4e2928f1d083fa19da23d4a2d31a4c58eed49ce03e49c8e2a4c3527386e8d46354a3c68e4869e8da44af0e4879a2288db20cc82520fc88960cd84ae93d822e36daabe4a292721e68896228927616d85b220c879a4a3a33e97c9b6a6f9993a86e83ca1d08d4687365f31e6a5f2649991219da1ba1f58d468d265f31e6a5f24c39bca6d4980a556a03e2b4827a3738dd266c8c7e3178cb628e9b9a6ef8b422a280f62c665f386e87d60f28d46879633f72199926f59c220f2a33d4a3ce2a97ca8164a368d31f586760f2a1a54a3d28e5e46817a0587d6b24a129a05db566f3a74e3c6a8259d5c3ca1f5a0a197cdb6e6fa993e0f28742827528f60398220f287d61d0a1bd4a2c3921e688a236c833209483f293d88962e28db6aaf927249d85b616c883216987264a3928a38a8b2e6a19a2254297c228e8baa2cf827669e528f6799a8e68799fe86e86761d08d468ce528b38a928a4a399ea6889a023bb8676a0aa93549dd00e213527320e866149bc3921e688962288b8a195900e21383360a08366ab78315494c3921e3a5f13cae8ee9c983652e6cb222ca8dd6374926e3309dea2a989a622c88ba0218c3a303925636d88fe49d9c169128b9a2ea8b3e2b88cfe348925e06085f63fd925220287263ca858f0fe858d49bd26e49ca7559e9ca2a28c891e072675b020a1cb30d83f1862c0ae15384057c1e18a872844a85344f37c1a75a13b84f27cf675b7c19f22141a9457c1c50a14384f67c75ef37c1a75a7bc8512a51675b13fad357c1e19e7c184fa8795a2f1269a2d9d2c37e83666e3194aa8236666db0a0838691666bb63481da27b665b2a2a75998dca86b2f663329e909a5f3660f37287561ba65ff401a8ee097ab35952c38299164130d4834e2c48b162e88a1a96a8e198a7d0325c85d770e08369713c6fe7135d5725088cd713c5d61075c4bb3c9c9e2a29cd966cc79aa5f500f1e6828a3ee8f023759e5693d8fb3a83872d0abcdc62d899b25388bca9718b6666ba7ee66e8a7222f80f266d8ad22ecac7a2418fae3ec900e32a91720ab890603c8346252814a3ef8e6e996832d6fdce1e67058cb0e488952a5c31e1fc834d039dbf64fc8e220d080e60e498ca713831e36dacc20448a9671ca79e2a3acf2912acc6207818233f834e3b68ee23cb90d2b2a8e1a6bf8dc23739d560a29c4971cce2a7344a972a79d46a568bfe00990b223eaad62a55c4f4d58e2a7519c41712c79671258cb0e498c96fdc0e60e49bf640c81da713a74e71c8b8a40e8f964fc8db67519d560a287967958c7e8a7acf275d629f375a66d75dce2a0c79cd2728881e2cf8baa98fa95208bacde2535d5738a9bfd751d3fe9ad5c734cb9bbb0a28dd66ee5c4f03983924d5935a4fc8e2a9ad9c41712e44ab3185de17887316fdc0e60e493f238898cb4f393d29adad254fcd3f203998ca2988a862a38e320e49c367259cc63309e566fda74e3b890d22038dce3868cfe7055bbb1e5aae9632c0e60e493f26329bba9e78e3236d9cbd6eec0e60e498ca6c193f240c903a0768f966ee831e0d28b062c48e32076a74e6fd8e2a7959cc631f8cc2653acca7255bbb03983926328e3270d5b07207880670d58cb03983924fc819236d98ca9e79b062079722421943233f9bba7058e32b515c172ac8cc23655bbb38c9c996c1ce3270e58cb40c98b3b428e165bd57473409c415c8c3520d38b06b2b56f763481dab3556d718aa7a55a8c806a8d54333b6aafe3f98b0228553f3039839238894325a88a624fc56a338880e60e48e3273253f338883924fcac6640ca79e4218e32b17543338c9c454fcc1dab194a979128a96b438eee4f7c03601081c946dc2a603951af2d6a94945fcb3eb3a51732d0a6311a6c71216f869a12f492f2d7892d2daca5a2da4f83290a6b93d1cdcea344ce7296a60d230cb429b848af2d28f451a2cb4a95243472909d750aec0f29a541870498009039c346) (ReplayFast.packedGroup 6 0x6c2c4866cf887e1b2884e36d9ab61a3867663c87428ca87d666f84ae3d296aa9a4a8ee54c817203b811679355ef03b8b4a90eaa45121c4865aa95ee221887e3879b3a19698f266f953284580ee76da07a12da0d613884d67b6a75e8274dcb08b8f49121c4865f99ae257b887e3879b3a19698f266f9ab60f287d63d2a84e86f448757b888621f84863729b3a19698f266f83326ad83ca66fa84e86f87d66b84dcb32498f1121c4866b38dca57b888691a9b2e2d18dee4248f4e968448757b8dc61218dee2d192526cb448757b8e1e6ce865a66f98f20a2888621f85f64288f128fb9b0a91680de12163ef4288f1219699be63c953257b85f603d848712183ca6ad61fb119844e85456f3899843687755ef6ad876e63c55eb29c88c322f88c10bfc38a19e42df0bf82de2cd55bb0bb95b9579c05ea72a4fa8fd55bb01fab71015eb9a1c28055568cc26143a971561d5868808c2287e558730a8c268fb4b1b2418b622c6901237a8e6e96955570a0837a0d981ae06ea3feaae552f1e48dd61ca55030e3a8ee0cc94d30229ef1527c28a1ca547320eab3d44fed6692095a1223c83a0df888d3b2ceca44f95eab59a65e568513b0e3a4653b2ed66568913a44f87925559586935950220c8656227952e51c94d23b281260df876a527881e797552f375828a2e287321ca869693d8412008811e0c4550344ead6656895023ed949d540d52e44f913a5559586b5995a2205831e93595ba540947209a8b5ea918ed23b58f6e95cad6d540ed66568834249d513f57b8e22579958644f949eb5995a28599472207ab6a44e95ee38895e6b5995a238795ea971913e5279586207a1660c795563db8bee049950220c839a76f5503561ad66568952eac7950219698ceaa8556f196abad44fd13ab598fb6568513b44ead66568913e85995e544fd13e38895ed44fed6612b95a144ed58644e949e55b880e0c7947209b95561d1867637386e63d68bea980513b55b947209b95561d1958619dad66568837e2048dce1b98f5a3b1913a579a48290095ee2c98e1e0da836657a883a9fba946401513bb5995a20df9472555913e44e8b563888e2a57b95ea5bc8f4a7058336401822e9a4a83e20e808a087a73a05f83662fb865aa318cc2a366d67b59ad5738995ee9198e2eb5595e9b60caaa9b26d7f0358425b5ecb7ab5dc3822f26757aeea3fd5bcd6f257aa75638b95a1b5cc29a75d6b8720fab85aeec286043a4599d5d6f257aad725bc95ea997e48238a95e55bcd13e44ea756561abba568837e0e4839a5279472579881e388831e09aa65e2d595ee3b48ed65bc8f6e95c9556b5bceca9a56bbb9d5abbab59ce325796757b5995020cca84e56195569d594d1b59d13a44fad6eb5995ee9bd8e225796d6f57aad6eb5cce1e57b6d6f44f913ab596d6b0b3ad11b59c17a0ce8db2b2d8c0e27d89f20cd8b8225c88e22558dd23838b360baad1308782619bdcab6b44a6f5aeed58697195ba0e08396aee949db58ce5a3c86d570e083960e6949e568ad565616d5b2418b5e09a8eb639b81da634a65e9bf8b9e3849011b55e5c656eabbb51c8b5e09a9e9e3b5a57255587622fb82c5955c73a2285223488ab95659c2461d1a6f15c9e5564194f9b1708c6266a4bef2fb8ecb65980fa03b95b92fbebba5c94b7f30c88f91a0c9c224f88cd19ecb7e2f44493352ad550ecc6b208683b23e68ee63b2867a1a084922fb8e45b55ca022a46d47364896233569f72c9870aa7d6d43b4ea11a1ec87be83668e77318e3275367fb9fe8e1ea396d3f0a28b86b0f6d3b1ec87ba83744a333884a1a7dc3ce10a80d22cd43dfa7d83dd3e6c4de3e66a2300b801e047693383b8432831690b388962d81ec02e00781157bbe90aa4c85121399eed353cd4ea88407301c806e01da07901ce02e01ca1d9b4deb7202da4320736d270bb82f60cc49930c089920496d1f382898633565ff018a5fe0416ceb04e8e5606a8e9e3c86cdf30783ddb35cf0e3c9accb101800e12767f31d3a7f1b2fc27a0d46caf30c8cd1969cb5e9696cab2eb8a7a1f86c9305ea8eda1ec83aa1e6c6f3488da1b17c0b6a3149d73f28caa2756c53804ac1f3f6a0fdaf3c836a456b870a681c60dd6b4326d8ada22fabb67706b3776b8d7e77266f39bc91719d0e94a9d08acdac5c9122686aff011802a05f6a3f010802605f6a3730ea735a52cb822de8acda51c03200f81d19fee7fa38b8e3275868e73898e2273667fbb499cdd627d8a2387989d9d1c14614b65ffa8f83d9968dae29689ab595ee23a6668e2a665623b3888e1e6644617a46820d181e57a181861666f62170edac6e0fc459390ca5fe3ed883a9fe859221f865a9b6a23aa39a2163889b529d19ab5a39ce22af36217892a216139a25988ece22679459320e87ea0608fb688e8cfe3718e226da9b526ad8e1a4328f2e9d18592122848e679a81714babe614a67470fe991188ee7fa20ea5fe3ed82823889b526ad99120fea74688e8d126ef8d9a3688c2e)) (q (ReplayFast.packedGroup 6 0x913c51213aa0d9912c92a0465c2b70aa44a83884ca84a644b13f84d28365c2b833a0fa139a0ed62fd8be21e56df1fc831e5b75c23abc88f1707c5aab18467b0e586796ffcfde3b4a69d6f4cdb6401432f9b9811a01e832d555d9aea87528b03c8a5a0814f2f9a38b35294e586795458f90c837a0a083661fa8182aaf9bfe55582520928a524c4930e6efa66a6ad955a4a29b863ed9b523738d1238690ca3cb858e6445b5b2418a5a285528b2149556aaf8a524c4930e0de82820d9824a094a66a90c9c0638b9bd62108fba1e58dd602d9289294ca52555824a0949bfe0de82820d9a43238c9c2a6d692f66dda66a3888e2a6e39b8a3309e562105b5b90c883a3ed9c1e555825608b87ea38884ae6f49c226d68dce3869dc64305c2b4bc883a8355c1f6ff9c1e6ff9c29294dbfe2948e326df9c2b38884ae6f14a53555824a094837a0a0836638c8e222949c2a4bc92f699a9aa170ae43220e84ae6af4a5370a8a52241955608b837a0a083660608d122858fde771ccaaa095c2b555825638c8e226e084ae6f45c233449abd555cf4aaaf95567089beb6fa9b85708d556aaf9c05555c37a3c0a4325558841707ce326df555770792f24bd9555707ce320de8f02aafa4324c4930e704d5567045bffaafa4320de82820d981c68ca81b26ff9c1e4c4930e8ff9c11707c37a0a0836606ca32a38c8e227079c2212b92f24bda3fd708d3224c7a3fd707dbfe0de82820d981c690c9c133d28841703c256aae5bffaaf9bfe7038e324c35c0f6ff837a0a0836606ca32aaaf8e3270193128ff8f01701ce323899bd96ffc37a90c88360a0836606ca32aaaf92f64bc9b868ff8f026face226e3430b0c2aade0cb526f02d807a49b5b572d9a44d6b4c38e2f2592b063834f20b834d426e76a29e9099215c87a2158915608c0f29698876084535303cac69162d352708858a38c9bfd5b7c76255dc24695753536d59576608858a6ff88065b79c1e38993515b7c58a6ffaabe94096dd55dc3821629bfe9198e2670a550309a877657b535336d9c29162d5761629822b3296de5408ed695cacca5b79352708839a9c49c069209c2a162982209a99294d4d3521fa858a608acca5b7826a6fa884e0c7a33238881da70a9032b2a9c0e7049c0636d9ad2707ace68745c132a1a79e36d9c1d6b4ecc6178a449680e63696985f6955592bac6a5a54d4c58a608acca5b7826a214935270aa4827088b56680992a46d88961cea606a63592b4d49c2a9209c221629822b3296de703acaa64a9031680c58a608acca5b78eb664ac1da540e3326fa5353b3296de3788e22708839a2f38bca9c4889a2c88b2670180f264aad460498c9a772534f0e6a6a9162d5764d4934e5409a020df889664a858a7089c1e2ea873a226836a099acca5b7aaaab398a7aa1e9c0eb248661680c37ea3294d2a3b55031629c22b3296de7049c0e55dacaa4118eb229e837e214934e4d48e2270a8f4aa3b814a0229502680816a9a38366060820608380ee17da98e22855033d2a8ee0229c1220e9ad26fa84c2123ab6e540a749704c83a6b49beab249a02123837ea3b816e12da0da540c7d66d5458b0dfacca5b7934e4d4a48270a8dc66fa9dc6703ac922f19a02701a8ee0cc9502052817605b95761fa883aa7a80f26b48366180848e060858a432ab6a7048e19162cbc67018eae3cb820a1628a5a704ccfeab49c11771c37e9c495763d29c067718b26b5d5dc708bacca5b780f229ca48270a8b62371837e4d393520d9836a1fa883a6b48f8270481b206f824e70788be45c9dc6400a46e2528dea2c4892db32e16670884ae3889c29adac81aac7cd12386647322f8a6a45c9002402a46e39ba472252698f64a879265668db2e089a5a06ca2234d672b206882e5df670330faba97e8c3c20ee8721755cc1a7555f8310d846a1199f827e8aa0e760648b3148cea15aacc9419e51692fa48a2f89065997e2ba89a85667f843c70f1a15a115a1fd0f1c3c611ba1fd980c37a0d965a3101a98e32764bb201826ab0a643b05eacb9163c60a163640f99a85ca0a363ef03285c2107632b0a1a729835c03601081d1670d7fa22f980566fc61e45441033ea8e8204059b732595c566bc28642d492725980c2249579b3418d1269e42af66f979a59883960ab579b66f82ae0e0979a09a94e266d8112667876266987f27a787ce3b581da95c8f86969887a66b863697199c16fdcb5e9fc59b766da48267159b70ab92730e68e26044467f03c867d0abe5d659882ae2f199ae2d79bf66708bca2f394e22de8a3e2a680f267199b632389069898fae07698d29c0979a49c8e3a0445bf79fa82af8359bf697582ae5985bf79199bf667160d791999c57b6ccce3328dd692e4d6f35ba40e8ee8d428ef4d6f8f0a3ca35ba3cd6c2db0aa17a81a8a35b0b863a1e6134a175121c4866b8528b934811d121d8f26c29ace20d97e61219b3e221928a5aa826a0c787ea54c80eea918ed23b58db63dba5726ad9b2e2d2a695) (ReplayFast.packedGroup 6 0x2e08cc2239527b373873a423999e669925f204a419412cb56324c26eb344c83320883a1ea8e2a324a8e21959509324c83a1e68c9245b916a7054c9320e872603b837e0db8f4a56e9dbd322c0ee4204c831ea879220e8c82498925e7054c83204925a4959c152e6c7aa1e499fe2e688126874b9b1ea879267f879a5a1826e37399e61cead9668786761b98f5a3b1ad9a0af49b319da8851eac726683adda2e6a4368919a9267f928249e8c8a3208de67bc9a1e20487aa20e97be09e831e67986769f9a8a63d48f563db89b243187ca3868cea4128e551eae246b7687aa90d9ef21c98b9a6a48c92acf9a8d7bcc726b769a0e89199fe6a482ae7bc97be9838f5a2fa9506063a5f26875ef31c9a246b769a0e2e69a923249a8e4a1927e7bca435891edda68387261ceadaa3888dce543a24667186ea97797c51bac6eaa1d97cd977edda90da2464a59292683ada21c99ef33d2a8ee022adfa7bc62473889a0eb76adaa90d87aa689a246204883a0a38692a40a105891ce22b769a26683adaa373873a5f1827a20aa74e3b58f56a4086e52e6da0e1e8adda2e692864a5ce224a54b9bb769292683adaab7ca5de1ea87262e682aeb7983fa891adfa84d6247a938726b7ea0c92e6c7aa0ccadda1c99a0e977adf24a4adfab6a87a670582f20928b9ab6986920fe8822b80aa4e8916e03ae6a279b7ec87eb7e87a692382560bbae02b81e8123666e03a8a905eb7fcc2eaa46dfb3d2884db7dc2f20b58b35b7ceddab6865dfb76ada21ea8656226883a1faadda683adaa1cea5de5f19a26a40adef373827aa21e8861b965df683883ab768e2297799e5b69e4765f15293b699291891c3fa3888826a40a245202c80a8916deb2a986e1b79c7ea209889a19582adb6aedaa67f6de359a827a58067d39f49685b77c0f657a6ddb683aabe1e94f2ba3b8f2ab75c08a0cc6b933879a699dfce1e69565fb3879a8597ac8be0499ea1773c8be7a85b570e681111eada0e6d581121ea83969925b5768383921e95a4729e9a39683c7261ce9b5690d878e3eda5ea683839a91d8e225419a525a180ee2d68c9a371826a0b18e6e42a8ded683db56388a5ea90d878e6d5872668396765a18e1e326a6aa5a296829fa945259e82ca57acbb257a5a0f956a4369238fb61e39b561c99a0e691ada291d889a195adc9683db5697aa4363ed87261ce8bce97e8a3e773826a1c9873a371892e683881e57b94f5773cb627735a476d58b6297aa4363ed87261ce86fe21fa77e2f38a3e97e9a46773d7ae3718c9a03e8e673998ded691c26a1c9873a3878dc6773892e691a7ea69565fb2f38a3e9aa8b621c9873a69397ba3878c9a03e826a6a1a5fa9fb9a719dfe43620c8fb61e39b561c9adca91d65eb90d8fb61e39b561c9a77e9c4a476b758832b76adc9773cb622eca82e97a900a7738e6eae46ddb3889b55b75db5690d8fb69dfa71291dada21e387262268656388adcb5a195060ab826aad7a7719dfe4363ed878e6d587260e6a4763889686541826a9f38eb6076a332687647738897bd90dc7ae91d81115ead7aa21e5b576d5811290d968e91deabe99264376d582a61eb5b5791d99c61e3968e6d59a922d587261ce950e03b8fb65f1826a0b1a4369dc64776d5ada219588321e3968e1c9873a54380eeb7288522269a925a3950e2d5826a0b180e695c9a6e40eaca96d5c78e5a388521c9a77e69f950e03ba476678ac2e6d586326a564772f2a7ee2f3a712b47a4760499dc99dfd68e67b872654380ee3ed97c60e6a6aa2f28bce9c49a8a2ce8a3e69682469df6dd306496f6b025b579aaa5326d5888a2aa8126335a47679142c33d082c1b73c0eeb1d6dcb3ed97c5b71cfb65ef6c770c7ac75284cb5603b860a29881960848ea23ab98d240f8a11487cab694c47ef1fb921db70cb4a5b76dbf373827a1fe87ce979c6769796dbb3899a95b6de5de6a46db3b6aa7d209b8b563889a26a4097c637388129016daf3889a25b6ace226816da7388927db68eda26a48e2a6a56da33878e226a35e1703c9e169696d9f2eb8bb9b66cdb6690641f3ad8f4e9079a1db65c24636d9a81b64ce3204465df67f97bea229a1d901c31e901a5dd9e9e7a60755aff6bf8e326ce6593279a5919cdcc329cd6d8f313845202b85669686d8b16ba9d1b61cb361c3abe1b5bcc4a328904e945856a41041030298062308893e1a081ee0406d47130aa55a64c456a646ad301e813eab785baab4acc605f699331389420188c224d1904233ba991b32e0e2b32a8c9b4dc08eb39c4c20f96ccb130a9067b56c8f130a49db1ae0e2913a091102c0aa31384561026acb130aac9ac6c0ba0b88115ab4c5b2b4d699710f8c4e02ba995a87c976a7adc22046698f38087ad913c4c29235ed79139ede7b584e67b968cb824a0b6139a0a1838e0e2142ac8d838e0e2135a129a1eeabe2b3674b313a5a19a7c2ee1eb43eb13083e9981c9c607e95b1955e5568248506836655713884da828644f913a0e2138a129))) (q (q (ReplayFast.packedGroup 6 0x694875e54180f61979e368baaa1621295560c2430732083920c18672687853a320828a0a5966e286ada23759e563ec8fb9286d7be0c79506063881a320829649484ae6a09a922d18726679a48e1dba02a08b909643090ca4338caa3f98bea2ba8aee0d58b9269d8b123448a19425cdc62d1881a386ab6a33f9a762bb8caa4258dee326adea6944aefa0b8aee69988ba42c43070c19505580c4aeb68430714e8c820a28296580966e5ef818e12b9a921c999e61db96829168306694824a03d869679356830cc833693dabc67ed566faf38c81555c0f65558e6959ac28a93d872d599c112580c392320508706490869cca29d53dcdd232b8e0d538c832a85527b49ea2ee8948432871527b49ea196110a15949ec436116a231497c26eb46525b1d189b1423c37e2274e6b78d9dfe10c9dd9227c65620e889d320cc82044a64a423968638b9a8e0a599e6b65876239a9a42496a4d26949a1e1f3a06a9a4a6e654180f2796525b99299e6b658dc237599fe09ba41e9fc508f320ad9139acdb69924c832148e6a6788db639a837e21499e232086ca9f4908eb6d99e5423c6ca4238746b6c508f36da73d39acc821b282962258e6a423927a4968e2a67a8746a9b884e19dac1e3d2525b49e8c8220e8726a9b87522d58e2a5f089b267a508f496829632086ca5a199e61d1ad966878676b144e6b49682962288c8219587269238db639a968667995060ab9a8209b875203b94e24234e6b1c986ca39a966259983fa1d0868e59ba02a19da692107a23d39ac72649799ba39a94ef2eaa535497c26e1c9925e03b8eca539ad1a09194eb7718f51497c7260fe87521b2925d538e24e420525b0a588a232086cab68a7d219587261d4925a99ea7c203b83fa497525b1c9826e19599e66a495060ab8b6249680eeb4697be3d68ec6372a739497ddb6a84a0c1320cc82b6a8db621499e259a99ca0a58726923868e1da908b83fa5ae8454c83497908a3eda4765808e2a5f197c236da4d65e797ba5eb94863208a8698f472b1a58729497d08ab7199fd422d08a5a199fe4978db66a09a1e679881e09a8726541876a57b528391fa659497da92b68829686b925bb728725422d25a4228e2249792820a5a1ae9f0882e689a7d209a8e220c7a3323b48ed63dba5722d5950e1c980ee9a599ed4a0c8520a58db693599e25a09a4e09a9a1a8cc8ed63b6a5723aba1ae66e8eca0639a01497eda236d8e2a6a1508b2148ada678908a497927b38a9689497c29622587eaa9b831e4278e2a67a508b0a588522b699e2422a7d286ba7c2b6bab523b48caa956a825422e4d60a58baa86b8726422966259b9676514a7969da508b2ea8ada09aa6521a28e6a09199ce53999d62a19089496edaa36d99fa0d08e2a16288520a58ada678abd9495e49a0f6516f2eba63145ac06275542a300e804e0a8aaf5202c0f2241819629682129888a151eae256118a22918be1fa780434722f83450d4c3fa20242cb01f82610a5c7aa0b2811292082950b2c296aaf82961eaa46638b83522de87261ce838218ba58a36d82ca5ec97ae58097ba03e979e44fc2469bc42cb1ea829691983521ce8b7a38ba6ca28f838218ba58a36d8aaa1c988060b2913e51494fe53e94f62d0826a03ead5a0b142cb1c9ace20b2916a59d9a4a693826ab428b4ab48516b45a967e064ad0a3a896d545ac26a78581926979a729bc8246677462f69597c25a2950a09aa5a63ad81da2459a210d4c29645a87aa1c98e2e0d4a4669b2a5c628f8aa25f0839669e862e54288065a28192b4280eeb02516b0a587aa281e4820444353b5e87a90a5c2960448e320d4829604487aa1ce927e4a196861e599e667f8a063e3d7beb6f9a1d2e6c2ee95b89a1281e43270488e70a0837a0d9a432092825299a88410c2c2820de830a0d943530a5835204487aa679ad961ce872668787ce1fd88e621e8f8e95c82b603b9505239ece25414353b6482971ea873a1e687922e682960d497a2672966a2d588e69828eb6076a33267c48e70918db667e43530a58b9a1ea879a23994522e6829623983521ea49b320a8dce09b867690143531e688521ce94860d4822e26c435320a8dce09b8b56959a60a9578eb695c8e6e2e58b9e07690ba40e90120d48e1a1f889020608a0633f8a3e28d9a15320c24636d97b926ccdb66788331239c7261ce88e609b904a3ad81da3d389b2320ad1a6694c83239826e1c9904a3ada57240eacaa1ce81da3d389b207697a66848e2a20aa73268883529ee9a1526ce74e5e78dce49748e71ea87921e6873ab7896025998dce20a89b259b42972e687aa1e4879a1c98c82239966245b966a45a96660fe966e19d837e7058f4a21f8fda514860a889aa2610782960d948e71ea8726239925609b904a8939279495c7261e4925a49599a2672860a0df9c163d2887e923a0ee3f6a0961aaa0e5239c7aa1e494ea2d58e2a1ea8726373826e49e8f5a3d58ec643194e2539950a3d294ee08bab6a9ce94fe037a652) (ReplayFast.packedGroup 3 0xb68829619c88a2195a7c217d88963888bae320828a20d9a26b69831e063992a4268eda2ce8eae216831519ce64a59946070e48331164ca7a8744307320860658086060c18c820a585920e4abd9164da1e19c9a92181830667f8c820a582820e1889e0ab8f4a0d98fda1648726a89928d19cc60612b8c81181c1120c199fe9928c82679873e0a5927e4a1860690c8f8d181cb8a21188e63c543074a1927e32082960c181129928e2e2e29a8e0c2d4f63bb43070c182ae320829620c98c90c1c53a3208296687881a0c181129928e2e2e28dd67959a8e53d8cc267987269238606)) (q (ReplayFast.packedGroup 2 0x9d546730c1a67a0c18e22b6886729f1a64a04492964a48c820a58392228acba195a46a0cc816e9f09a8a36f822e8ff8c3aa09abba42c8ff66969a7e6348906344a7a119cc9b699281120c1a73eb688c820a58e2219c88a2195a7c21c9885ab6a8dce1d086ea8cf97c5216c3069928112) (ReplayFast.packedGroup 1 0x97197ad1bae51a68b4673920830719c830632084aeb6446730c18c820a5a64ab6892924a5811219c8e220e4a67a29e8a869f19a5a0cc98c2))))) (ReplayFast.packedGroup 0 0x216d7c2))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,14317174956040),(5,7316170302288301060),(21,14869225364647),(28,13491067975685),(54,6977933679333511),(57,7223873149877777),(58,5047133658358754309),(64,3840672102620681),(68,25814925356),(72,14595412535945),(73,52506761),(74,16934035078791),(97,7332116817813512),(109,3735818307338051204),(112,20023913040),(117,27694546063),(118,211743),(138,23930939539),(147,7507624615810182),(157,1750639675584560657),(163,25543392915),(164,16930540973734),(165,48584748),(167,6838365632402564),(168,8670225161075864),(171,11980299590700),(173,19248976242696),(174,389390587037269222106507521041),(176,6146009968129091592),(178,14588969297033),(183,16931614966425),(191,30253596313),(193,58808364),(194,8777499085992098),(198,17004363345570),(203,13765410099846),(209,850138490570293909512),(211,19660086719502),(212,1755653094604706176553),(216,6732192562353286),(236,515236929113730867006468),(241,2143575159334315774473),(243,52260007),(244,10277415978813956),(245,10280715588489253),(246,20075359784997),(247,1025597568283200200196),(248,10278585284708868),(249,45173380),(250,59853357),(251,23801450149),(252,59853444),(253,30646815364),(255,10347922430381574),(256,10351222040580135),(257,10351220965264902),(258,20217633197577),(259,10351222040579590),(262,1078492321491667647009924),(263,24473325190),(264,30917876903),(265,30915776134),(266,30917873286),(267,15829952974470),(289,4042028999159365678),(292,3101056443290811899919),(293,10488934797694474),(294,31061003926),(295,10492233332577802),(296,10492441101620746),(297,10492234943714826),(299,65372825),(300,45701291),(301,23399061130),(302,45176458),(303,45700746),(316,23665383469),(336,14317711826952),(354,32260022326),(355,41759284),(356,896201024909645196305),(374,33345866389),(379,4295567516517883534),(385,50672276),(389,12425587352411148),(395,2996169743513440806),(398,5316783586016496644),(402,529828537933653616107524),(412,33470896172),(414,59089049),(415,2182315153502777873),(416,5840507096467247620),(417,5480075841867634728),(418,3242806748915720),(419,93363),(420,47802002),(421,91794),(422,25682597543),(433,435270906466857525729812),(435,10316732260993068),(440,31998451401),(442,8670226642194070),(445,48588439),(446,1921456566119264700936),(453,14870032248499),(454,28507736717),(456,13081444705446),(457,45111336),(458,8668436978543762),(478,20432847417),(481,1893767567580878885),(490,2143143165740500405285),(503,55939717),(504,24202299088921),(507,3429003009867935285),(514,1984368424414622225),(533,600638190227451559449),(534,4059302249361332254),(547,13287601299103),(551,8492721274437791),(555,5848551407129),(560,1876740259131462152),(563,11406618723912196),(564,11406619797654020),(565,11406619798702596),(566,6677218475537),(571,15696548434117),(572,14595962014340),(573,15695473642116),(574,15696547383940),(575,15696548432516),(581,19662509981209),(585,15833585258121),(587,1118156711179218856980),(588,1090342586055269841942),(589,15421656855129),(598,16936316799638),(600,16936318898838),(602,8671396215729289),(606,16524806543015),(612,31329710729),(615,15970888681608),(618,8741558800706710),(620,1587346802474237465),(629,3849031685944103965769),(630,11688643994617868),(631,1043901079115808383502),(632,23667754636),(635,3085761198471752987665),(641,17141393817644),(644,1985002155293291025),(649,32130567823),(660,8777432247135897),(661,16520376848465),(677,19662509981198),(696,23376993233476),(697,10315903189158404),(698,23376993233428),(701,52529813),(702,14872050244244),(705,11547631627283976),(706,1660109523834645521),(710,293118045352162366542324232),(730,2649236575264828042257),(731,14658763566213),(735,16040144767620),(742,2143720614079500726933),(745,25919612294170),(753,30252831392),(759,33349030630),(762,219935),(763,14595412502537),(764,7335878509758284834),(784,28507736741),(800,30109937708),(802,5047026040978027025),(804,9857678891561489),(809,12674635349135400),(810,213845),(821,33349030600),(822,8742243837465118),(825,6026877271229082641),(844,1792258147742279864452),(851,6561154026617987628),(859,16386428559932),(875,24473320511),(882,50675221),(887,33350868662),(913,7009925527627107332),(914,10387101005170732),(915,7081983121665035268),(916,7154040715702963204),(917,20493313791503),(918,7298155903778819076),(919,15102216357055510),(920,208749),(921,293118248410497553956874248),(922,1700276840812976820744),(923,221977),(926,203529),(927,207625),(930,201485),(932,207629),(933,199439),(935,207631),(939,217873),(940,221969),(943,59087561),(945,219929),(946,55617552),(947,31319215759),(951,10102389892739120),(952,221983),(954,201509),(955,33480606882),(958,4902736579635454472),(960,17135753573012),(964,217897),(966,174879),(970,7190897892605590),(971,2272847611003360056452),(976,174873),(977,2820188959698479),(978,50675348),(979,211767),(981,215863),(983,222007),(984,4439155487555526282),(985,204601),(986,211771),(987,213819),(988,222011),(989,5299826304731077671),(992,4157195099077679),(997,215881),(998,31317642895),(999,201541),(1000,5858627669931890732),(1001,207685),(1002,208709),(1005,50687647),(1006,17135753573000),(1008,14820741380344854),(1010,213837),(1012,217933),(1013,151309),(1014,47802005),(1017,217935),(1019,172869),(1022,14311925769224),(1023,215893),(1025,28496179346),(1027,8774196116668569),(1028,15207769473322006),(1029,28668391363610),(1030,215929),(1031,199535),(1032,208745),(1033,208751),(1034,201581),(1035,23801714343),(1040,20217631100425),(1042,9858297366852113),(1045,185137),(1046,185097),(1047,8174891275718697),(1049,13689750181400079),(1052,9579849396263944),(1053,46487181),(1055,25028816327212),(1056,9857472736277000),(1057,1750216843839684113),(1058,6486178584883253),(1059,16587346239135),(1062,896327513761860304401),(1063,1750391594776540185),(1067,7612490271502984),(1068,32400841412),(1069,16934021698183),(1070,211839),(1071,16934030348935),(1102,33479295647),(1103,1533938094008709640),(1114,22279223282185),(1115,1750498178957590033),(1116,23376050819604),(1119,45659499076),(1131,25854782762537),(1133,7223873141223953),(1140,1681505132091699915806),(1141,16383070527115),(1159,32405564109),(1160,4060854153686100105),(1172,28639063705),(1173,25091881586725),(1174,3100286588829209),(1175,21310432104985),(1177,28507738309),(1178,14595962014349),(1179,3501067281528330889),(1180,15485009981996),(1181,17143546854553),(1182,3753480931387678761),(1184,5174113229103964686),(1186,4902700979855825932),(1218,6767929781730966),(1232,12734748232836),(1233,969825696179090625028),(1235,59091649),(1236,4903334301642531340),(1245,9293627406424585),(1270,8777497744032337),(1271,23396695183),(1276,7262089777528337),(1279,32400841411),(1292,10105486972067342),(1308,16587343872159),(1319,8668436978558105),(1323,16587347816623),(1332,6838846670842509),(1336,8105694123085449),(1338,41767184916),(1339,3418732640875028),(1340,14537478891149850),(1341,17143556845752),(1344,785159744526801973777),(1355,8774197058561174),(1371,16591643570349),(1373,813190148403008123929),(1377,14320000879184),(1384,20080727443981),(1390,24869412489),(1398,15420841304653),(1401,942587290595264055817),(1402,3665026206671368),(1403,401974064932863401536529),(1420,16593392079502),(1434,8668024523010709),(1436,14311925762056),(1448,25817546271),(1461,4902736169602916878),(1463,1588262215160708633),(1467,3826240551092778008),(1468,3752846776486359593),(1469,14538715573272081),(1480,6351137682297994766),(1481,1913118077396995599),(1489,8457458359763002),(1499,1097289300864635915751974),(1510,8458428628098604),(1514,600638190020214928398),(1523,19661164658193),(1544,1324772816122335207105038),(1575,8742247058685982),(1578,181047),(1579,51300044350),(1580,28391902035473),(1581,3026854114932902867473),(1582,11548799724179985),(1583,9891283660206128),(1585,59063961),(1586,25953923225),(1587,65120421),(1588,211791),(1599,7798284845),(1613,7041830011281929),(1625,1533938093874491912),(1642,30915776143),(1643,16934022484615),(1644,17144228184729),(1645,4474615966300656144),(1647,8457664648733229),(1648,3826100226458150942),(1652,1750498319345136657),(1656,7470928281763884),(1661,1588263248643524620),(1666,3805763695026700),(1674,6019629290724015633),(1676,28506688132),(1677,14246448278667),(1678,1750639122602799633),(1679,23801714319),(1681,1750638916444369425),(1713,13218612805151),(1716,30255710879),(1725,3717733458185305615),(1727,8459668279582766),(1729,14182002490911),(1730,12117487941677),(1749,15485009952812),(1750,11759150042456590),(1752,14315832778760),(1753,33481133752),(1774,33468270233),(1780,33462235282),(1786,17072545366068),(1789,9856649445257748),(1791,14642206966562318),(1793,33344750132),(1795,55918233),(1797,13357532398751),(1799,12185803234954),(1800,14045668520580),(1802,23666966573),(1810,4331350711309991953),(1811,13150294187654),(1820,8458843625662528),(1849,8495406845354159),(1873,32400841378),(1885,30248877718),(1895,174921),(1907,2143357926891024847368),(1913,16589229743775),(1914,8495405637407428),(1916,4295601049061874729),(1918,16519549735476),(1941,33481125529),(1959,19662509981206),(1963,8177645703238280),(1964,17144223945273),(1966,30253357763),(1970,1921636923615767436297),(1973,22859028525),(1974,4331669437105663638),(1979,11704359475748),(1985,2143143165754999853604),(1994,21516595854),(2011,8384894753070606),(2016,1607934182262837627406),(2024,25549696675),(2025,5992632336538126),(2028,8777844702417592),(2058,6486178581737525),(2063,15836140094577),(2078,39917193),(2101,27694548623),(2104,22858979877),(2128,3753902033447459401),(2137,59081369),(2145,6274935719748653),(2146,10351221367918095),(2148,3428939870628241453),(2152,12814822678501420),(2155,16587346243247),(2158,8386548874665013),(2162,61164164),(2164,1750392832935080982),(2174,5851883828957705),(2175,2143575159334322085929),(2179,65120451),(2181,11358345694340),(2190,32271036968),(2195,159513),(2207,4263160526942742),(2209,16520508693646),(2210,8741141899952179),(2212,21648183942),(2216,13080635955259),(2229,3320924246134513685),(2232,55937177),(2244,13080365923373),(2250,14246448280199),(2252,38401752601),(2259,33471426201),(2263,45432971),(2265,10068163423644689),(2266,1750392832942435871),(2275,24202298038801),(2276,32400841389),(2299,24472538767),(2301,10280714513697284),(2302,25543392921),(2303,6836921314907270),(2304,59093185),(2306,8738942885097529),(2307,1792492722570684866180),(2308,10070300179316238),(2309,4902701255539038216),(2312,17074703682760),(2313,3377775690813640562191),(2314,12814822677698603),(2315,196383),(2316,49888921),(2318,63281837),(2319,14536653854247950),(2320,10351428197436934),(2321,16383207117454),(2322,10463783487561),(2323,84525),(2324,59088585),(2325,5984022775561750540),(2327,3716535675418321423),(2328,5047132006406958088),(2329,65389216),(2330,55918745),(2331,217929),(2332,458882739515692807366664),(2334,16040145817797),(2336,65389249),(2337,14319200804929),(2338,5378642594998538279),(2339,88229),(2340,9893142582298644),(2341,203557),(2342,187173),(2343,51730597),(2344,529912306682501283731496),(2345,17074705257188),(2346,84612),(2347,203589),(2348,15695473642133),(2349,5047131455040531473),(2350,1425851497995579921),(2351,199467),(2352,27432946341),(2353,10105484690102798),(2354,1035018993425958576138),(2355,23399061157),(2356,17144230548152),(2357,17143548969655),(2358,11759150178277958),(2359,25854790905912),(2360,153383),(2361,6993530644792889360),(2362,156455),(2363,5318192614606395432),(2364,9861875212759574),(2365,91797),(2366,151333),(2367,7331012052806152),(2368,2995146728947225),(2369,65389209),(2370,16524813650120),(2371,203559),(2372,101029),(2373,199463),(2375,25952075935),(2376,156453),(2377,271158736221818028792484868),(2378,3027448872040131490312),(2379,16934021701255),(2380,59091664),(2381,3242810780430868),(2382,3322579573783420494376),(2383,1177662070899488590211725),(2384,181023),(2385,2861373215666866762262),(2386,32405557919),(2387,2805926621708730783784),(2388,6489131342348972584),(2389,11704364718605),(2390,81941),(2391,1587452352362197524),(2392,1749582148462719508),(2394,17144361354402),(2395,53578389),(2396,215833),(2397,1750639122732821512),(2398,33349025832),(2399,24202299085329),(2400,5047132827281795089),(2401,32273452232),(2402,32405565645),(2403,16933632445590),(2404,16039741299332),(2405,16524007018663),(2406,12814822948522028),(2407,5047133655674399752),(2408,567718890720012741398022),(2409,9856648229432337),(2410,196431),(2412,47801991),(2413,23932512403),(2414,17005043352738),(2415,10351841726713381),(2416,59089097),(2417,63292105),(2418,3418732778241561),(2419,938299795181423119),(2420,7444104398663094806),(2421,59064473),(2422,11969020535544393),(2424,10281058111080964),(2425,557812176988547340058134),(2426,1097437234610419315020296),(2427,16452052139151),(2428,19661703626254),(2429,18767939905544),(2430,8458840947599404),(2431,665327331016819347974),(2432,21380803726),(2433,3681979746311477769),(2434,9857679023157780),(2436,8777844702408854),(2437,16998448837256),(2438,11757088458445326),(2439,28668392942100),(2440,171793),(2441,5912387943879447048),(2442,17074687607340),(2443,2291437902221065611801),(2445,4903334301642531342),(2446,171849),(2447,13041442836),(2448,27432946308),(2449,32405557920),(2451,4474339380088880792),(2453,14818675486108680),(2455,4185333223974271023),(2456,6908800123828280),(2457,2996167613205465097),(2458,3500961729889246852),(2459,16934036673174),(2460,17075643205832),(2461,3242810917794326),(2463,6677218748953),(2464,20438127238),(2465,29167271566),(2466,6037925232794699784),(2467,6836922120737924),(2468,28494080647),(2469,760528490108902096765201416),(2470,13041441353),(2471,17068248607369),(2472,1750639056296619025),(2473,21516592782),(2474,59091616),(2475,16936052298390),(2476,997712443228690065420),(2477,16589230802082),(2478,7442766772962079761),(2479,24607800974),(2480,18772907535374),(2481,59089095),(2482,65389264),(2483,27971654286),(2484,7191378926836361),(2485,5911824443227778568),(2486,23399061135),(2487,7568867561991580686),(2488,4349648509234666146),(2489,13764335571590),(2490,13483184410629134),(2491,187241),(2492,1533938094001367048),(2493,32405563597),(2494,171807),(2495,22967089928777),(2496,84629),(2497,13764333998724),(2498,9857681042977288),(2499,29046901269),(2500,59085472),(2501,491939214894153164399112),(2502,7592265789259156488),(2503,24603868814),(2504,32400839310),(2505,14041896262276),(2506,21222940200),(2507,5064866169173584910),(2508,14537822081400337),(2509,16039071025805),(2512,2300951271014707333256),(2513,12117885130891),(2514,1108825958292836601350),(2515,38401764895),(2516,6677218756628),(2518,61164169),(2519,46484109),(2520,16383070527135),(2521,3500820990655270020),(2522,19661701529105),(2523,47394352671),(2524,19660086717457),(2525,8741145934869076),(2526,3753896878680609340),(2527,8458016313872428),(2528,3418733180894745),(2529,13287603134639),(2530,4903897732499644936),(2531,13764332950150),(2532,28325467689489),(2534,17143550808771),(2535,47270111824),(2537,8388197603679882),(2538,285722634593434922593299476),(2539,27428218540),(2540,558052020690233587936276),(2541,23399061133),(2543,22454278793),(2546,9855477985060881),(2547,9859944751049745),(2549,9859944751048721),(2550,25854790888985),(2551,32407380079),(2552,59089089),(2554,32405559968),(2555,32405560992),(2557,5588725115503012377),(2558,33349025984),(2559,33349025844),(2560,17074701255220),(2561,8459666923503670),(2562,8742247064977462),(2563,31333123234),(2564,65131220),(2565,46226090),(2566,16524807330959),(2567,15420046226005),(2568,2039292057778137096),(2569,45659499028),(2570,31333396630),(2571,23376455571988),(2572,3429009538486660661),(2573,15902706862741),(2574,16522770956346),(2575,28494080651),(2576,8458014434824222),(2577,8738254618161215),(2578,25811254839),(2579,45173397),(2580,12528190827145),(2581,12117487982637),(2582,2021310365301481487),(2583,22829881893),(2584,15416548422702),(2585,15487425658510),(2586,150285),(2587,32123213455),(2588,12254120585269),(2590,16520779501721),(2591,1755652461492973095444),(2592,12528164811287),(2594,8322989976095),(2595,16522770956304),(2596,8459662896971800),(2597,11759150178277902),(2598,8460703375923343),(2599,271296174662301883736263684),(2600,8742237385048600),(2602,3212766662235806251),(2603,3212767074552666661),(2604,47801989),(2605,22187944069),(2606,6274935718704688),(2607,185125),(2608,5282166642213687336),(2609,14179603651206),(2610,11704364718628),(2611,29046938245),(2612,3212337233555380777),(2613,29046950533),(2614,8776879538801800),(2615,17066883312692),(2616,25953919135),(2617,8459670163349582),(2618,17063662086174),(2619,50675340),(2620,8458288501137944),(2621,53839500),(2622,32124524715),(2623,6132946891992628),(2625,45173389),(2626,8736602381892632),(2627,3068228997557279244),(2628,30255718093),(2629,25953910425),(2630,181009),(2631,12425587352410120),(2632,3428586088799426086),(2633,13079554325549),(2634,6203733590430247),(2635,1755653242558547256356),(2636,6203878411358757),(2637,4185614701918446633),(2638,17062862811703),(2639,31326309001),(2640,23668020900),(2641,27694540431),(2642,17143418954444),(2643,53828244),(2644,1750639124755791386),(2645,31328406153),(2646,32407134415),(2647,26883205769),(2648,25944205452),(2649,1034856863838970322959),(2650,31332588711),(2651,14389802781321),(2652,10280714513697293),(2653,27971636871),(2654,10280714513697289),(2655,17144228180121),(2656,10277415978813965),(2657,32123735695),(2658,14177456166025),(2659,31323157144),(2660,1967268544432590345),(2661,1034912703362425965071),(2662,3418735867608593),(2663,45700751),(2664,14177456167558),(2665,1035018993425958576143),(2666,10351839440555526),(2667,11978411891752),(2668,25028816324652),(2669,20218434833935),(2670,6489131755068493864),(2671,6489096157701104168),(2672,10492576929961482),(2673,10386268704755749),(2674,10351222039006729),(2675,5299826304730288167),(2676,32123735686),(2677,10351839440555529),(2678,30929935527),(2679,30081840168),(2680,30115922472),(2681,10312046829900804),(2682,7191382278343812),(2683,24469078591),(2684,3826102565609973824),(2685,16935909936791),(2686,17072540638248),(2687,12528167706152),(2688,4757210232670917124),(2689,4829407945452687876),(2690,31318429318),(2691,31318429321),(2692,24473325193),(2693,30915776137),(2694,29179879054),(2695,7367579016694916),(2696,52500105),(2697,24473325199),(2698,32125836455),(2699,8741143256268846),(2700,31320526473),(2701,27432946317),(2702,16039725567108),(2703,27425588877),(2704,31317904009),(2705,19662107328025),(2706,17072526492200),(2707,31320530087),(2708,16037322251431),(2709,31317904013),(2710,5282448598629926952),(2711,22454276740),(2712,17074688148014),(2713,17074701294638),(2714,17072545366074),(2716,32237712400),(2717,8741145945352256),(2718,33337213025),(2719,17072546218048),(2720,8495888280936098),(2721,4042416647720444480),(2722,27425577607),(2723,7259960936250895),(2724,16455287538850),(2725,6481422955076133),(2726,3826243522003241536),(2727,54631107),(2728,23668021924),(2729,22853736997),(2730,896327230841352891409),(2731,13287603134125),(2732,33471427222),(2733,15969947562632),(2734,41759380),(2735,115353),(2736,30254925972),(2737,28389473530905),(2738,43323949),(2739,24607801503),(2740,6239682891160201),(2741,32400839343),(2742,28667450528794),(2743,26881104521),(2744,1996074744839839223940),(2745,8668024523009170),(2746,16929735394966),(2747,4438028557263656598),(2748,14664681468548),(2749,33074284182),(2750,6204153838723117),(2751,27431622797),(2752,8668436839869586),(2753,739295614441812929553),(2754,15973171958408),(2755,23395376773),(2756,13760165368336),(2757,8178677567555720),(2758,24869933700),(2759,26266698546223),(2760,4330500226315229712),(2761,8458008239550985),(2762,8460634655922318),(2763,26887393924),(2764,2216893055793504510006),(2765,8174890463060488),(2766,4330716830105901632),(2768,3608518558708175368),(2769,16587347816621),(2770,8671741968487078),(2771,11968745252874777),(2773,16593392337581),(2774,31998155911),(2775,10106235355671569),(2776,15413595652153),(2777,15416541871647),(2778,26266698544687),(2779,14041903602308),(2780,20438651524),(2781,24444157456),(2782,13288542656138),(2783,14937676148402),(2784,16587346238112),(2785,27831131807),(2786,1059491488325995563597336),(2787,15417615613471),(2788,8458291191781420),(2789,7931148401453188),(2790,29038828711),(2791,28641955993),(2792,11978432912006),(2793,17074703671945),(2794,59853461),(2795,30249676976),(2796,188199),(2797,14595962014368),(2798,13837352907399),(2799,11978432910473),(2800,3500503713500957828),(2801,11978432912009),(2802,14041895736455),(2804,33349030563),(2805,2182738192483231761),(2807,33349030595),(2808,14867878456454),(2809,84621),(2810,15418957790751),(2811,4264879594445385),(2812,28667451054618),(2813,19734859387930),(2814,738988346639628114956),(2815,3501243961184164484),(2816,7931148401453197),(2817,30254860821),(2818,14501465305652232),(2819,4902630614198654984),(2820,15489718126728),(2821,11757019470249489),(2822,6019593968912179726),(2824,3589081871039508782596),(2825,5984022706571452940),(2826,1425851497592925201),(2827,32405564111),(2828,3717098623224259087),(2829,3898617014261459077),(2830,27425327757),(2831,15903242940054),(2832,23380884757060),(2833,11757019469455886),(2834,1425851703751355409),(2835,16592586760367),(2837,53828256),(2838,15490927663776),(2839,14179603651209),(2840,11979644804746),(2841,19664389029393),(2842,22858979882),(2843,16589365534895),(2844,10103418794548232),(2845,1587346799245663240),(2846,5911824375046506504),(2847,28507736708),(2848,10351839844781577),(2849,16930540701334),(2850,27567139468),(2851,51726893),(2852,27565316767),(2853,15418964344872),(2854,13214572380217),(2855,13479879285156878),(2856,16936052301462),(2857,692025925243704703637266958),(2858,24202295128593),(2859,17073763356869),(2860,1015689508846934176782),(2861,53842060),(2862,63281804),(2863,19662106279438),(2864,54368941),(2865,31998188233),(2866,44646445),(2867,3753161511693201937),(2869,3746602165178009931815),(2870,185157),(2871,10281059184822788),(2873,43321389),(2874,1025201040685168336390),(2875,32400315076),(2876,8458018991940160),(2877,1903624281370101055505),(2878,15695876031650),(2879,4902735617156455436),(2880,16592719414434),(2881,19662099984910),(2882,14536653850295825),(2883,14321485438110),(2884,14588969822852),(2885,14252499100335),(2887,16524004139705),(2889,48575113),(2890,4476029259250458158),(2891,8739484290003465),(2892,28505354389),(2893,43325997),(2894,6696734498780723),(2895,31057079961),(2896,13079559566899),(2897,31316056621),(2898,32274996391),(2899,4474830784305046031),(2900,32262636048),(2901,15490358477328),(2903,17143546867375),(2904,5388629661773728772),(2905,28476211728),(2906,14590177782404),(2907,529930735412725432733193),(2908,30248890015),(2909,59093151),(2910,65389215),(2911,30922333351),(2912,33483506383),(2913,7613455701716102),(2914,32124522118),(2915,1108825958294313782799),(2919,24202298040397),(2926,8742240067289644),(2928,2995146326294041),(2931,812721561901782540814),(2932,1984404021099373064),(2933,42015365),(2935,3665026206683665),(2938,32408968905),(2939,2185493049271327),(2941,16931614962325),(2943,32139216034),(2945,17074839201968)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s37100,get4 s37100 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s37100 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d2822ea4e82c1514e4666b552979aa86c620e9b32387a4666cd42c32d082c245c46c71b1838e9fb86c60e392960d992ab2c9a4014a5c83aa5186c6aaf838e9aa900549cddaa76c87ba76e508f04fabcaa314f4724188be26bac7a98e8a0d3c5cf1658d80f26394f1703b80f65a746c70df883a1b18f461b18f16423858e0a0a602703883620e8f4aa3b8fda022824a04f98ce8838dbe2fd8bfe30b805206f8d3a366865a3889ad663ea8d2671508f3c582829809c0e1b1883620e84863d288a20bb98ce63caa26a04905d3c5c6c620d883a1fa8f4a3c59ace5aa826e6cf875a2d88dce08ba7aa6ad4f173d2822e20d883a1fa8f16423826e2d58dce388a7b26af508f38896b11b1d08e1b1883620e9ac24aa92a26378db63d29ade08ba8ee2eaa53e94d96991b1c4ae20d883a49c969658d96923d28db61d0822ea0f96a62ea8b3e9c086c612f9662196852949cc7ea20e883649c95165448db63738f4a3b2885a08b94e949ccb5620e883649c98da6a68db63d280ee1da9aca08b8baa0ada61e3ae52732d5883a373826e49c904a6358f4a1d1a4f149cc83a1fa8eb63ae8f4e32a885a3d28db608ba8266ac508f20e848642390975aa879a228508f20e9ae220d9ace6ad8dce54c87ea2168f5a3b198f203b908236d9b2d3ecce226af4f47a189ae93c5ce226b54d0777784468544a1b20fad71281c0f258048e710da2f1216c26e19da54519cc8be62d430716e86650abc28298042970a583062ed86722818e2638781128598f1623989fe2868ab63ec8bca2c9abae3ca8656363885a0ab81d6aa39f6d286c30628186723898112433a77d281c67238983066d58a1a0c1aabe2f38d062f28b2624a86720a58e260448a069faa7ee53fabae03c8f2a19597b6075aa8e0499d7d281c6723878a1a0c1aabe2f38d069aa892a542a5fa69e80f22a68a06049ab41341c6720c1967e3878aaa5a24a1b19c83062ed8296aaf8d062868f463898dc638781125a2abae0e69095341c30628f8fb22f34a1b0c186722ed82962868fb242381123718e1e542abae341909722586561fa8f820ab508f38986713ecc67249c8305286c6720c18de649c8a19379c0f22d6826a9c58dea49f4a1b0c1a6aa03c890619c8b5a3788fb23f88fe63e590ca253894a3798c8e286908e97eadba2b481123f08fb609b8589423c3062f28b2675d87ea4238e19286c3069aa892a19c8de25ee8a1a22fa7ea5ec4fb324186720c18bb60a58fb23898e1e04497c2aeba7ea19597b20ab8d129bf4fb30c18bca2c986723788bb675d83660608a1642390960ab883a3ec509727f9799423c6720c18bb60a58e26344811242382ad3ece62a0444f4719c83063ec967a3898e1e3c58ab65a24d070c1a7ea53e4a07ae486730c186720e086720c198c619c8d060c1a6aa6a2968e2818e2e6a5a7129fa950e6969a6e03c960267b4a0719c8d065a383060448f466a58f169c49a5a5438a3e03c867234183062f28b262ed82963ed9d760d9abae68187ea20e8182a3b85f637382ae0528a053d1c67234183069719a5a54383062ed829619c811222782ae341a7ea69b8a723eda7ee6818f4669f4d07b5e8305281cd060828e1a42e8ea119cd09619c8a064a597c1281c6720c18b7a962a5c65eb97b29b28db628f8aaa5ee94865ed8bb222f8b4226b89062b899f63fd9002634a46eb0681deb1e46730c18b7a28194529628672044880636d9a62676a502aaf9679514ca06514929738b9295514cfb20c18b7a0a5968a69a826a3afa9122f09a5669e8a3e2d7890654280f2064a7169b78c7e3838dc22da8fc22e7a365281ca060c192962018fb25148db6b55a50253952832e78fc1281cdb628183062dea6ca900811238b955623980f20c1a6ca2dea4020448e2e23992826a199ea580c76244f52830c18b7a9008112201a6ca2aa9a7294099dd239c3064a088e5555c3062dea40204488069b28a3e92e928eb428b023ad9556693a50267555570c18b7a900811238ba5c66a199ea541c762091a6094a0e5c62aa9a49281c3064a0a5c6281830638baabe5a252830c19282aaf96754a0d2820c18b7a9b2aabe900967e0448aaa38b96894a0ca72b058fea3ac92824a5c672044528306496d61c950970c197c64a09a8a9aaa5324a59a969718aaa2ad9a5a5439a7e69b90964a39b554a5c3064a09a8a9aa8e2e6d552932d7a5814a0c3062b692826a58e2e044a1665a399e23c5826a2d2a71228f9a5a4a49a6e2a6950e69f80f29c58d0235fadd14a4d2826a583062b68e2e044a166678a712696968e26d88beaed950e03c812677052830c192829719a5a2d0aabe5a39a265b799ed4a3c90692e52835438306044aabe900839a5a3a5c69fb8bce2cea7ea6969a7e28f9a6e03c8906b0588be9a2527f0648a5a241826a9cba5a5433cb7690050c309a818e4a08355425eabe5a34fb3aaf83053e3e8d60f94f170c1a5326788bcd2bbcb5e03ca715286d7c25f18c8e5eb48e70c19a569149a79) (ReplayFast.packedGroup 6 0x47490ea43d848643f912e195a8e144bca1644b50eb43a826a207831e2858c0a3008bfa451a03e4f550eb0c590e9474d22a47490f548aca16451831643a881a0c78e2a09a93d5474cfb60c590ea20682be4438dceada90c63d5885a44251377f09fd21b49f8d44bcc0a3008bfa80f9151227c2961caeaa67bb442b80f93190c5c4ae10a8b8a285874e0af8c0a0118c022fe803a44a872a4798282abda6020dea43207485b2178a03e4f28d9a2e2802a00e8dfa330811e0c5472b4f08a6222c831e09e880e874a2e24ee442b1d3842a8d3933110ac79a013912e44d83721ca8c0200e922a10a91d10dcc04600e83860a0889e0748371474d10e285934a0af802a013804600e81ce474881e0648a627f29f8a9cc844e110ac0944dd12e1e68a160af802a013804600e87ea44d934a4438a625068b320a0a4d247490864cd541b44b91364438a164d287ea0af802a013804600e941a047a79a2ac933a2bf91d22c2c3862c24aff2eb89ae298831e0649bfe6748afe405541b298879a2e2802a013804600e83160e191d24219336330aab544dc79a2e2802a300803a0a28dd69358832047842659a831144bca163028c022fe912e44d879a013872b0a28dd61ca512f3028c022fe912e44de03e162512f1e6804e300803a0a28dd620c8426ab950d37e09f953d7e03e4f24a17aaf8a152c2c04600ea9160a0883a0748365285c74e285a482b5e91e5285c74e0af8a16920919244a8db64ee8bb20c78b09320c9ae0c791a643aaada3b4ac652c2c26a2c24a170c7874e0af8f5e0648c8248fa48246493ca09a8a668d98eda3f98eae3af8a153d7e48244a4c8392093a9285d3a224180f22858d6208449d73b890d23b68fe6340881e62b8a151d3c2be1d389d63208f5e506912e4608db644d91a60999e9e3b494525099199514c31eafc5427508941f38b91b9506c2be1d389d63208f5eaaf831e36d91a69d38ed238b91ba48fabf2466512faaf8f5f2758c8238c82be3d791fa26b831eab68ed2b1991453d7ce322758c820c787f20af940a4518192a3daa9e052817a28fabfa1879285275ce321d382be38b8f5e0dea34eb5e934a01386920a0885200a8bfa90ca602210931217285b219d89d6502a8f605e92860fda185275ed7a0a0a6028d3885290c884245185b2178943a29388b28b8942a2ec89ae0a0a602060941a2838fde275912d506c90644bd3e63308d993d7ed7a46a4c8338c920a1d3aabe458474f38c912eb5e91fa3028bfa300912eb5ea03e50e8ad22d2874e0af93e624187f60a9802a00e8f5e4d291460468a5a03c941a20f800a2afa8f605e8c821f49e71506d1460af8046300803a4b58d3a0748d120659d913d7c7f609b8dce4048f5e506474f1fd88b222d8b8233094fa268934a037826e1d38dce0b18eb63d3941b21693114f8cdb650b53db91bac794eccaba9e6537336d937250493b2501537336d93724f5cdb64548eca4ecd3da87453730af804600e8a6206490864fc81ce9e79f6a4f88ab250b533f291ad9d44bc2be38c8e2e4cf89160c78ed23b58eda95c8eae44b91fa2d296de4c4512f38ba6ca28f912e4548db64ec942e4fa8ebeafc941144be5c648f93724ec912e26b8db6ab6ad654ecc26a06498214dcd3d636d89aeab693e14cfd20a4848db6508a5c648090f647d91ee28191cd48fcb7a96251fb36d9429468c0f23d1513737595090afc2be4ec913638c941d44dd33e46882be4ec8e26509a46636d91360e0937250691fa1fd950248f54232adaa9d4cfd33e0af8e324ec53070e69d76a3b836620ea8c50afd30650682be4d3941d0afc2be38894254cfeabe50753070af8ada88342bf36d941a4c182be4cf945247e950e0a291a24dc831e207909e508550f36d941a0af933e375950a507945247e93068d391a29e09371542cb7aabd54530af8fb64cf42bf0af9423920941d0afcdb64c182be12b91a10afd41a2cf8bb6091826e1d182be95c903a508945153fe0e2a32542338a93da50854fb375829aabd54e73028bfa300a03d521c78e2245453506a79e50752db3378c2633da49aa5e46171858bb94a5e91a98d509709a8dcb1dca675322dfce7de84667634aef09a8aed2c6c5aa66a431b1a386960a4804e0c648370d785caaef475b2799c21121c37e12146c733fab29121c75a1b1883a121883624cce226ce48373878487121875a1b1883a36daa626cf44871d686c620e84866ce9b322cf8e226d0883a1b188361628dce4b792da6b987ea3d2833608ba53e6ae96ae09ba7b1121ce2a387875a20d883a1fa9ace6b8848654c9b2e6cf8dce4259ab66b3885a3d68ec632298f11d6e71224c875a1b1883a3879b0d24cc83a1d6a4826c48b766b4475b4a58ad21b1883620e89321629536373a4826d0a1665ab8bce09b80f21d68a3e3729b1e2a68b1a6c94dcb03c8dca0b0493320e8836387945237392962d08ad21b187ea919a1665ac8bce09b94862a6ad2a24c9b29521c83a387953a5ac80f209b9b22)) (q (ReplayFast.packedGroup 6 0x7ae82bd4a1d3fe0af441b7e88419277c6262775263293ab05491c50aaa540eb2d280e947ded0e0af477b1deac99235c07623551ef96a9b59474cc62538aa31471cdd2318a97d40fcea23ab81da40f9721462c4f214d8295460c86a9535163307806ea3083d12b9cc2a2b983d9443c0beb62508721084862134a17177a985272cc268fd415b056a86a568415b01989ca0798159239c8e6285976e11d84727834a172399dfe88a847a89548e72398a16111844a79a4a172399e36115a2f1239c442114844e79147ab1ea88e67c18442114a1991eaca161ea845a11aa235285e14e852847685748e710c843e23948e329195dd1fee8f251d976229f97391b6cc26a5e439f88e99990e1c9f22b288e227d4373174a99d0c5c79a2e2838642b42bf1b683720c582be0e7935a1fe938238e938a97190850e7c3720c5839e38893810e7ca160e786da0dc83160af9087aaf93624468a5a3799189285c3164e28e1e0dc46db0dc83161b68e264d646db1b683161fe93064e047fb38883711b6c316477439f2dd88b200a88b600ea6462ae899a0e781150dcc6da0c591de1fe91620dc831692093591fed1620dc87fa0c58e2e8d3918a4e28db648f93b24de92ee4da936228191191fed1620dc82be00a804e011803a1fe8a1638bab31285d23e4ce93b24cd910e241a4baaaf91811fec37245883160af827a1fe8a1648f93b24da9362b129119285c31638b93891b6d162b5e83730c593821b691620dc91c600e804607390862ed83160af88b222d8a162af8b8233089a203791d206491dd474d1de36d8a624dea79e40c90465bd8eb233f821217d8d99285c8b236d8a629e691de0649ffe4da937a22f93610dcd1620c58db600a804e0dc8e324dc93590dcc3164719086013a34e1a4932a0dc8e324d643738d3879a2858371469cb8226851a30688d1220b943290450870c591192c2ce324ac46db4588bb60c58c0a3008bfa4688316446802a011803a4749362469926212e8e324d686da462811a03c8b0a0dfacc92c2c31644682be011803a07391de06493f275f46db0af83164468a6222c804600e879a2c2a2e20e481ce477937a06490862eaa34e7d7a6a21b69329474cab29e651c70c58bb63028c022fe91a380f93890d3c1a20d3519b38c93c9458c3164e44c8309a81922989432b2943173028c022fe8316320916251291c680f516332083160af91a246691d2470916250f8b5622c881e8cc81da40c933e505aa9eb3b915a28f90864fe51d322ca16650fa2e250d915a2ea8b3e09d519b32083165459219458d1a20e68c820c582be514a5c69fa950a4fe50f709a95ed320d0f646891ee38891620af91d246a839a4d3a7ea3209199474d1a247b91620c5802a0118c022fe91f6474839a49184be34e928619682960fd94fd4a1cc022fe950d491c39a195abae480c89a20c87a547dd0f638882be45181924d2924547bd41a471d1a20c5934e8835163468a16643d82be4588e22207a1660e488b28b8831e011942a471940a46984bab329285471c19226b8a4eab69bfd458ce2245150f754c90f6468a16645850f754c9422468831643d9163388920943dd0f645888b23008bfa474839a4d3a7ea47b920247d80f24718cd2326a5e954cd422545d1a20df8c0251ca8ee34e9516aa7ab56abf5517468837e51c804612fa8ee3d288b22fe9516b3baafe196abaa14a551746880460df947212f8f4a5148abe469a84e53f8295543ccd2366545346893070df803a4c15423468803a506839a50893072f28b264c154233879211506cc0a3008bfa80f93d738894394dcc2623d2522b8b88dbd468d37246851d322c802a22d803a2dd8aba4f551a30c5922a4748316468a5c638b9449468d1a247483165068e26512541b38b91d1468d1d250694525088316468aabe38991c1468c3160af91a2389950b2419416456921a2909135468cb5e0c582be0e0ad762f3a6aa2c98a3e0d98182389941645691a250d54530c593724fe54270a68375506c31648a937338991d148aea7a50f51d30c582be22c802a3008bfa00e93d248d912a47493724e8811e3348a5a32680f662e9eaa7a88fbe39b922aa9f88b22adaa9a9aaaac20e2822e46487820ad53d704589994dcc31648aaa7a97193c1474d1e60c5aa7e0c593d248d912a0af8192474934b2d88782b73522b4f2831638793d1474eabe46451a722c817a27d51370c7826aac1512f3028c022fe8f5d43ae11ab4ea105285c2be0118c0200e848620e81963448d3a074842e44d474f0648a6627542bb2d782b90c5c04e1a58a160c5802a44b931247e8ada098831628591aa0918b4a1d393c243a82be011803a3d281ce482831e207819255d9f561a79f5944bc2be43a83161d3802a0138db6098912e46491a62cf8baa09d8f4a458512f2d590ea0c5804e00a8db609882be298874e44b93ba3d292020c7881eb19826a06499d2b4289d640c937144bcb562ea827644b92f63d291cd44bca6299f50eb1d3912a) (ReplayFast.packedGroup 6 0x389aa49686ce323899b3d685dc066fa5a1380a9a0f1dea409542c77a5b3950a6e35a07b25995d680d9126418a6a64259ff13295ed67ec05e67cc0aa313a89d67bd9ee1aca8ad67be056131a0492f6c4d613b86c28114b232c78b2231e4bd72f58bda34559eb22d8a2a0af59e70a584cb6c299e667a84ca13fa18167ae19e139a169679db0aa17850aabe59e31338295677eb8e607881260d54332ec9431676c01e92a59d30ef953212f56ef5bb96e95f9cda23158da954ccd220afaa81140d9d2ad9881a5f944fb14084fa81445038b584fb13e86ba1a9a2d913ee0561a7a04d138e95a30344cf138850213e84ce54c44fb140a2be13e9f19140c4fe14084d27c459d7376ab01474d1d21cb430b2e2830954bc28a3c0a4f654b59d3ad99835673e66a0db529f7e8929d3e3cb723e359cb29b88be27659c7a379b5166ee6da0d959a75648e2256259a33758731667ce2a6db592ba0a8cd1647c14212e58fb32b8eed5bdd8fa5bda06163ec6a21a9a031637c8be29aa7511c9c8ee1c9578703c9785636c9722bd536339f9361635c49aa85582338794d923bc8ee196976e60858c39aaaabe098576f422976e93d97c55dbd76e422d08a635a10263086b69c0a099635c6a21a786a6828a702805508b845a0fe42286ae9c0a011630e0fe84086ba80358b738a858962ac85a62aaca9608d9166089912387a466646582338a99155f1d7c6845a0a21afa0155f1d7c682786c280457c71ad86ba80054cb5f194da29d94c95f1ca8e29e997d5dbc696008a4a943ad0eab50976e1eda0d15eee36e87597ba1afa4f681d57bb8dba1d61a8a34123bc8ee919887e23b865a193aabe9aa87a69c48bca2f3a51e2c78b222c997b95f0e72aa6b57bf63d8e1e63e57bb4018332b15803208892c22b08736a748a3923bc64e19688ee63d89b338a98f123bc8ee26c87925edc81a209991d26cc65a95e48ef19689b21e4a57a26c87921e3887e193865a5eea6aa9c48bce0498cd676fa1365ed8cda5388d36a068a9a7d988ee84c8942639818e53157bba19a7122f38cd6a0697b7049a13e76fa1363549653ac9965926cc9b259498c692087a5594c87e26c828e5949bd21e9565319697b526cc9b2196965292097b9594d79238a978d26cc73a193865a5ee879a92089b25948e2a64998f259594d664e97ce3738ed63d5885926cc58a5969916664993e2d589b15eec7a6aafa5795edc79a95e568fa7f968e636565338aa466644564f59388be5944f733dc900913aca2a28b8cfe060ac9e386415b1438159136c4da5eda17a13a9efd5edc50e1379f15136df4a87d84da8b357b32d78f9695ca70a25257af05181d1269cd8a36389a55e9ca222b057a3307846e8fd579f33a856a127579b1d797a90d8c0c60d849379dd89362cf8b4a5d95723a3f97225fb576fb50a1015c8c80e2059a992dacb6a8d9569b5a69e015bdc6be86a56df008811d430c81643056d702b8c4e153a5a15a6d69a89a56b330384160a4438b0a0838a0da56af159857689c4527149a8560a556a714a9b0a0a5569f13c82955a6c46e8545697170a6d95a3c82a5dc568b0bd81255a1c1e25a0c55e190566f1549681391c44a59b4be702b83aa9458e462f9a1893ddc54a3dd568311086d2314840159fc546a70567b020934159decda328566f313a18959acc1e10f8c4e328566724a8125598c00e0545637154ac810b2c2ee0b25347250934557bc52a0a54fef3bd90229544a932338fee2a4449307b89c212455e7314a9b6568ebb234555572808e9fa6d8f0a3a781a954cc4ca7cf44e313895327c384e67c7553314484ea8a344e37c8a296138a305545cc4a017846e251950fa30a3f5542c77664654e32fd8d2d514ca862a39cf150dc03a01181c950ccb4297647031c087062cd542b50a8a7e29d95bd50ad5b22a39ced508c93e981541b05181c94b8c35e22185b221252d729e92cf40f820d4b0c03200f81c94aecc5257952b30f689ca8ec4ff333a856aa75a4e212744931a0893e92b8ff212451777d0a1ea143a3cd257c7121a34927244895e24989e943fd0fe8c88d6a8c950ff3518d528c74b0b2c294224b84b0b4ac92d60af91762c28a9e4b08bae43f8aa64ae8db64b388be95f903632a917d2c2d2b24b5941a2c254234ac8e224b5541b43f941a45d92b24b588b238892e2aa78db69e692c24b392ba29ea141506c37e47d52b345d92b24fced820af52b34fc91764b8941a38992b1506c2be2aa838e47d53f30afa7ee45d52df03c9ea145dd3f250692b292082be4fc88b63008d2e28a8aa24ae90fe508917603c803a00a811a0119336072941a4ac838e4b78bfa4b88cc63239dc9508d3f2506a1664ac541b38b92dd4fcd4e64b753b33058c4a41fa6ee328537b363a8992cccb32a7d537315dace94d1c0624d1536b04fa7452b9c0762b95363016aa0120dc14620d533f2eb9a45488cb6648846833088681235cc2a235533b0dea3294cde2860af532b020a4a94c1c522a9552ef))) (q (q (ReplayFast.packedGroup 6 0x172aaa1867e306966a309861c1ea861619b7fa92da7f96183017a3b28dca2fa7f68c2621da181861c3da3ba8f3630a805e5a0864a21da381860c1ea192616b5a081ea8e9886a192615f5a985c2a50614f01eab19852c5ba850cd8ea06613326089f9838c992838472719a888a1c96117168a1013f5c05a0778fd559dd67645a610716a80b6a31acc6ab76103146a7b583fcc62165aa15838c98e805aba60498dfa66b60db41390529458f9e10180022334fd7a6d8fd605560c330f9531827c0b6047609b02fa01581ac05ea7997a1818cc1e313966a41390529458eea10180028fd60571c38b35814cef6408a011813cd922638acd811eb1a0478966262ad85805c07aa8e4ae72708ae52a0ca82514ca7a51448e323895d114fc53e3138ca2408acd55a0c1ea5a06013350a9b9416d3764168ca1803cdfa256600310f9fff4198ee60f64a832a08a76ac855b304982f60bb833d2a0d5d22a095b173cc132a815b3373c9b317f4cc329cda4b20ce5fc724a8abd7f0cb4a5415fb750c9b997e5c07a0ce5f8f72c9cce22f9c9d7e2e5169395f830df94717dec4c205f596b03b99697dbc07aadc412b2e081297dac4c219b4a6f29b95cd560d58203e94bd5e1d4625c180f659155ff5e1961603d95fd7d7d61a29c96157d5d52203e94b151bd456068946d7c9c18e3c5578703b97856bddf266bd818e068959d7c9d49261281965f5596b03c99697c8c0fa56f5f1b51d80f65ca5acb6219aca6265f170918b4aa0b5f1320c87922255a876a188a17c3d61a58888be5855f071fd948d27bc9ae27b5ef37bc98561fd98397bcc8062079c417bbdeba60c87f66115ebb201881e70c5e0f0c7abf53f7c0f22d78f9695c9e0d27bd0163b48fde27b44cf13084ba1335b2384a9b228285eab7c9a1be143a37d79ae1e61a8a349793db7a22f9b75184c61218299916a2cd026a25e4778594c203e9595785c0f203b99455d1d74670d5e0f9b5929177fc1820825ddb84b856a8365dc733f8a39770de3a0779fad120cc9a03d84814d8d3623bc5ceb73a8ed976ac0f203d96414eccd424ec492724389251d6c0921d6509b2eb9099688c8526885a573759a55124c062124415b04c815974bcd5674b5b2b22d9b295e8c05e5e846830188681713c0ca7135d93024a591763c80e9794f2b0df8f2975fc92aad05d77115ad6d2e6c2f22e65d572cfa47174dcb4a55d43b301b83b144dca4e44d5d33307a99574bc57690943c703783c5747c3be90355031fc95012bbca5a2bb5cf31d9877e5825cef28085825795ceb3f99be9623ce2e5da57ebb5397ea065988d72bdbea988928971cc7620ad5a8f3449a8d717cddab284a1f2878b356fac9ae6fa5c139699d156cacbfa6ca564f22d964d702c0ee76d5bff2a1accd6faca429865bd338b91b16eace2e4e15b5b03b87760b15b5728b82bd369ccae3695b3738588793d1cb422908f456ccd8121d8962d6cbc8768db5ad32aaac6d1ccdad21cc5b2b54ca7620af5b231439edd6c2ccc277a5aeb8eea1de10fa2656b9c5f69f75adf330949f2e09de9343c8021fd9ae12fccd0a3438bf1294cdd6527441779587960a28dd61cc84162588a51670d9c25ff5ad72a68a296b4cb36126ad7d6b3c906290a43d254cc962545acb22f98716b0c4b600783f5040de5a8dfa3728dd81027f15abba5096a568dc94667c41bf68d81be0145a9b2969cbd6a5e5f60815a93a9d8e2638c9d596a3c1966d65a8b292a8956a1c896193884d1b1c1821b15a83b05a6fab195a7f373885969ecac22f05a773718f8320b8f8169cceae0855a6f1daa7c969aeb2a2b15a67324a24e4975a630c7881e13a59b32a28b5e03c819266c8aed47beb6a344819647b59b33548a8a2419b5a3f88fea3e58eb22538d7e084552f3158e0d474c28a1e38fba3758f0266ca4f6474952d697c01e12f59771939975696c78e86b59bb0a599ba694c48eb1a59771e4a78561ece2a3889d5d5cdc65a226564f28e82bd501ce3271c540327985350c5da5265d987a0df997661e9a5e5cd82ae0a0964e74b94065008f4a3caa35e8ff80b60c59a59697d97661e8fb67028f4a08b9baa09b9c5e2048dce5939d2e2d5a7b165dd9765939d2e38884ae74d59775939d2e717831e20797368cc8ed695c8ed23db826a2d58eca65d80ee9a59ba9696ce2274d5a4f0e08bcd593d64e72b9a4e6974de72968de5693d64e72b839a6969736693987a6989d323b2a5c673aa7ee2f39d1e28f8de5698d64e72b8e1e697e48274d5a4f6939a5e3899cad697da5a3879d320e38fb66b48b2637887a655b8f29696e166694da5272b5a570a28796abb5a535938e3274b564f3b29a5261e964e18a9975694ce26693ed7a74d564f5938e2674d564f201a6ca28f8e2e74ca5c62aa9cea65d9d1e03d8192b42ac09592d64e5925a4b1c3870a1ba5a471daa029690c08e8725a23688950968bda2e1d8873e58f5a2f64887465915a271ff873e81ba1c21aca32d688c77a1d8875e5975a1f) (ReplayFast.packedGroup 6 0x54d8a7a6ce461353294da18498f5415c93a2b94ca73098cde154a239155cc124628ef215548f723d906241aa51692583da272a2620008687154a9a9155e18619296a646290568f3a1ea88d9e86309807a85a9fea8668d9a8f2855689c8e463bf8eea488455702faa1e8ed83da3bd8eea4088f361a1853a155a3a6860892a3288ca63118dea10b86fe8e046871a1a3a616f98f5866dd92826898e8eda2720f6854e3ba8f3618f887684b968a8e0616b462864a4159e865a9807a88d829687aa18685aa2728baa19a24a898e25da3ca8eda22a59a62eb19290567a180b6462a2978058d99415c64a5a9918a4159c230a5ab6e01e9dde13d9e81415e186192918a1308172708a1e67778cde8ba9f76157a3228788c16415a1be8caa152a6da2963bf632b02fa32704582f68286323157a09a263a15257989fe2afa31faaf81258badc225a9aaa28b6c5ca8a7ce168755c23130a186192918a5a99c228a78d9a8b69d968ba9fe689ba3c6a6d9d323bfa12a24a8eea0caaa3601c92b18bacc261b39221765c5521579f85488c3da272806e765a2ea25d926a2b392220caa6a98c4cc4a314a2698b6d6a646284c28a781728b69e827f9a3c602f855e30790568df81168bbc2f684a50573128dea21da53a415863d8b6c1721308c261b383da272806e8ba9d9602faa1d765dd960ca9db98a7dd928a7a2da8bb9fe68eca2f3a6da4fa0f662ef7648c261b383da272a2eb01c832a84762db780a2627e1898e0f6855e3ba8f3618f8876892968a831629f764a09a79d9d8a0f6855e3ba8f36460863e79c887616faa527965c235a99c22aa885ca8a3ce168e85c235a9918a1928172130a1863378c2685aaaa214e85ca7f788ba708a23b1b389ca0008e4aa6a5fdf3099fdd88ae8be0f65c238989e0225d9c229c1619b02da183a1e811985ac5c2aa85fdf7f786ce0f689ca8e58002460a4eaa6a46cf33786cd7f7e26285aa25d67cc6ce0f64ef305e8295192d18a1928d4f05ea181304c4c28a348f73098d4d192c64a8a346db24a88f5192cc12130a29e861a19a7f7a3ce8f0a3ca87a8c261b68202251805e3bc8ef63ba864a67c8e7e4088f3621a887689c810632886428e9a3820288c4614e86fe10b5fdf1309fde879a1e287789464ec5fdf86184c27f7a3be8f1894630797a2a2fa9bd889c5c2b18619b30484c28a7a18636696a688e94da07aa19a8f39fea87a86da8898eea8e98f3688a619b8619636154a19a3bfa51663d8eea3cc85ca460a39e5e8a1d58a7e18e8c1a30a43f92d988ec4c23048d9a462a23a866a3ca7faa1ea5e880a607a805e3bca12e39f810624a894205c832a2b3a3b6ae59269866e186866a1e67f9a3c65a0a5225e8619b861a19a8789f765a08f368a5d02a41f619b86186da3ba8f365a0a19988ed6a688ea272895c5c2a67623b86184c2304918a88e9fde8f18c1e5e88ef6408a9be24a8942a8da3b188ed18a3048d9a5a9814285485c203281ca828a1865a9a2260e0837e875855a6bf5fdf13092d9352ed7a57e4c135a9918a0508c127f7a2960a5a23a8bfa3068c28d4a3379cee8959fad88ed18a3049fde8a5829602aa18688d96363c28e7e8a784f6337a1de73ba23a7dd629f8efa1e6080805e041892a24fa7368ec623b0a5918a5a9a23a9ed629746284c28a7a2fe863a3068a5a3098a7c0aa861a29e8f3a3c287a820201786da3bc8fa639f8682041a3b624aa7358a7d6361548efe9458eea3cc8642080a1de1b6a3bd7f7d18a30496a67f7a18e8c1a29e8b5c4c2647629f8c2a2fe8a5cd4a4b65fdf7f7a28f86091897f7e1864628c12368a28e536820207a9fdd8a3d6a68a38f9a89c628f4628c125a984c2861a28e85492da89b628f67a83be8a1cc62a03625788e84b588de3ce13da1e9304cc1288da18188ec5ca385a311568cc52568a9d588dc0aa76496a6130a236863a30a01792b23b9a516a6da9aa7eb857e889a2f588dc4c28958d76130a25688ea2867faa1ea153a236017a5224ac628758d8efe9458eea3cc86da5a09f75895e3ce8799636017a4fa4ac623b130a23a876a1ea3088cde3929635891d02a33d623b13096a601792b23b98eea9458f3658da22a889a3a588ac86a152863d304e182304a22a130a24688ea18d891e18613094da07aa19a7dd622b5a98f9a88aa22e35da26d88fc32a7d6623b8c1a30a35192d9861cd76358a3cd304cc12860d91e5a94c1334f84c288a8c1288ba15289ba2727e186da9489681304c4c234f9d925a98c1214e85be860a18e879a1da87aa1d63378c2221aa4a1860c53a017a1824ac8eea3cda18688dc1ea19062330f6a3b1861e3064b6a309860dfda7eb9fea7f5a16b0f6a5224604c13304a18e87a9f7607a855e52c4c131308d3e017a182a94a186304a97a8668ef63ba8e623cda16a8676187a93870e318842603480d68618e0233461872618b35860dd928608c2a0f68ef6398a19a861a19d88ac4c25a98f9a88ba15289ba2721b68eea3cd9182897a227)) (q (ReplayFast.packedGroup 6 0x6b5ea7a4f08e2650f41676b58b1ea44415f05780060595b2f07380c694b5b2763a9b0f05ea90566fd9be4f259f309e9d8d678e69204558ef051a225637dcb67349ca26379cd9152d4de38894d508ac22a15298eb9c083395dcdd727a089d279d55e775c81fe6d854875219d720789d8914bc52e67855372c78a39521c1ea07d9ec5495cb4a2ec80f20d1518321a9b2d41eeabe433812524cc9326d04d4f3bba56a3838b1e31e4d0704781262e299ad33ee50e1a140c703181cd332d5f238895f9304c9424ec48cf950aca920dcaa60afad01192e4be922455707a9db9152ebe608a44935dc94b263c98eaa6698ed110c8be79d422b08a8d4e462422b110864a8bf8da21248556130918a01ea3068c28d46337a18e309854a08aa22ea4a84368c0a2e6a4f8992ac6a2faa0a80762708cfa41aa4ae233892a961422b462849201e96a6050864a67a8442863854a0ef80be20d811604780528c08b868ff822a09f846aaf886f28b9464b1248442152918a192a22ea4aa30280580b641e464b1108492863854a46288362b9a30211aa2e5191cef246244931109e3a11096a6863854a10ea22e11ba302119a2e68c28ca6385a2f5110cc12462829605ea186152918a1248646879864a854a92a110a1e286fa93e8768cca7dd907a36891828774ccb01e80b68c9464b124864687a918a01ea18615296a602f8836366a1e211da1be2b9a1de1928cca7dd4647861854a5a9918a11884321918d067e1a26a89ba93e898907a368a266460c1f227095d141ee01626380c2049aabe415ca3a2af4d075a9918a152a186191845a118807a02f8836366a3ca7f8a37a2b9a3ba332ca0207c811e91195dd2b9c0be01ea04520dc0be46296a60efa09aa8c8c6267a8da2a8585be01e8116aaf94863bba7f9191c432116846201e814202d8116191a24a0bda931191cf9a8fba2268de86fe90c4493152849287a845e7a14493152861220d8c625a98f9a46286463688d06879a1de7779f7611c849286fa1da2cc8c329cda00e332483720d9dde11ea1e120dc4621179e7d191c54a184a18646296a620d8ae68799dde7dd8cde11e847207a855e878a1be7648ca6876a1d630886452b9c54a18496a6118845e1168ae679f464721a86468918f35341c45e1168ae77968ae6329c5bea944ae73859e7120dc54a8578611192c14217084bd184cd061178432780454b3048549155d18a01eab6e5a9454b152864a78e918a0a58556368a2fe05ea3068c28d46863918a184a302a4fa2fa270997d184e3068c28c26415a2fa184905280486cf24aaa35184e3068c28d46309902a8674557462864a1529e3a01ea3068c28d46337a18e18485567eb86ce366a30220d80be88b8582579a06227f89cb24a8ac120dcc26a87a1828be892a81483d91b3dd92826a2fa8bca22d184cc2626d89e633e92568be4557192854a78e80b6462807a8c1a30a351a18e309aa1e8be83da3bd8e62867454b304918a3bc864a5a9918a15284c2708454b1558da2861864a46296a6152a1e6777807a87a8cde87781421849f7607c8a0273b95d2577a152270a44602fa9ea87646138778612460a2da1a6461387785c21a6855a8758836828454b1558da28618ca615286128f0907a7fa46131558ca6152918a86186121b3a3be89b9fe631481f2a5946cf7658cde309953667ca93e8c486ce272800201b8ae61908f3a3cca50e407a9aa3458a027e159f333799f28989cee7f6553730986ce0f689ca8ea806e7f74613152918a368a1865a986128ef9fe641ec1f253646130ef814267a807a1848c261b389ca01b94da2b9c1f288f9f6123ddb1e54d8a4e29c9b269119b0d184cc2602f86ce272806e81fa3fe045454b462807a368a1865a98142184a3ce8f088f689c8ae68eda93e8f2907a24aa062152a3a620da12d41ec07a8204ae72708ae6574892a2a1a706aaf9d3923de3c2170a16a8894613462807a5a999ea368a186050861223da93e460907a8f1a26e818892a820e706ae79269460c552156a25e20da0c541ecc26337a93e8c480b605083be1b389ca000806e7f7869a172a08207389fe345907a407a50e3cca9aa460a25d820c1c65348a56810a08224aa0611a6ebbe1a69b1d7f7e56e81f48f723da3b20f68eea3cd91826cee3a2458c83684a48f723d99f2898a3aa1549fde172abbe1a6da4e48846134628da267aa1865a981423e6a226693a22a15686128668c2a0f699f23bda3be8f1902224ea9bd184d18a5a981428899a4e170807a0ef80b6014869a6ce86128e6469b46296a6050a2260ef807a3e680b6014a23631291621a6a56e96d516301ea432534a36e046a07624a86be45862378e78836849622b17098f5866c5c2184a3a967ccc2633799f1329c556861864a79e9e827a18ca6762855e07c8a021908f3a3cca4963a589ca000800606a4ca7192a1861559e827a18ca67808da246296a6050a2261709e7a85ada4e1845b3b17080ca0ef869a1bfa5b610b824ea0d5223) (ReplayFast.packedGroup 6 0x28c96ae4ad522b68696ae15f92e221083620cca56e93d92be1cb922aa6352bf67a8b2a96e8a2a83541030a58102227917612c859a385a2e94add2b64b192ca9de92bd040d91e0a5aafe197aa3e8a78c2e364ad0263e8c0e138a73699c9a063178c628c885f28cf81020ab883e8be9a11491e1be491a37d684da161a39a11040c22a861a2fa0a9833288e810210da1fa777633f8cf82ae993633f861ab9e36f6323318aa3e197aa8aabf813e16c81ce05fa43253480220cc835a685a98e6758692684629fa8f865eabf8d3e365a32216aa29e36d8eee1c68c767cda7be2b983098a7c65e169a29e0a5632f8aba1d6137a3a18cac3ca777629f6819a160f2a29e87a6323a8faa8aabf991e0a5a322681a32736c8c7b31e8eed8c8c22a197853a5a6aad201e811e04585f2891892a259898a0aba2b2211a2da1c09a1f114843e86f5a076879a056c6db1a7c26313a13888a0cf630b15f92e277662fb0caacc9762e2f611b9e86762858679c62f787a9f76161a1d5863cc4e3078c9ea2fa9715a6e18e5a662f31e4a4d66d99055143dfe67b1850e7dd62eb875a3a28b9c50e7cc422b08aa26d8b6e1e2137a2b98ace3c68799d3289b618f863843e1159ddd75de3ce8f1a1e68af9e8289b8c1e75d626b222acc90dbcfb60df841e0db96ae12162637faa18e114845679662477f9a23f7dd84de7e66237307846ea9697a188bde1e3959d8988ade1e7a18576762618f8789e7e10ea269776ddda831457f863857e89c85628b0618f8aba3a615aa25d804eade2a9ac5d7fae26a854846a892457f15f85728864cdf3378cf641f8c268785f3728e91a62af4c7b95a8c7a244891a2af5b1b7d085827b1489f14c889d6c5e3be877850e7cd5abb221acc95abd6ae89ca21a15d9f855abdaba5ab856a7fa5abb8b085827e655276c595262989b195a9e1da52bc4de8ac4ab78ad84de8774407aa2a8c604f81ca28a8b2e3ca422b85484de886401308a80123e78ab61018ebeb2d817a52b5183a138331101d1828c09c228c18d6a5a9a18e6ae85d2171840614e9fae88b892a74c5183aafa22a3158c2eaa48d2a013a452908ad7a9208db63809182b4c869613e8e2e4bd4ab73e7801208aa22a8048daa2ada22a804a3029718d3e70884071019ab9804cd8630baa92693a011101c53aaafa30630596a6462a18e17185d2814926a88b9fae8bea92a31380ae74c807610189423bf9e3a3baa6d2130a3f57f1cb8a2cd4f5f3d78c0d3e7c22a0048f9e7089fc5866c0ae9d25fc7378a30688a96a68638c266ae853a17185ce174a22e7eb80ae8669fc68c08c5636c8eee38088923d75fc735a9fc5866daba88a8d1e34882be3bb5fc7a4aa7493e7c01208a8f9e70896a66ae85c688ba18e95e843e830a301770ddc27c74e530868e513e7c22a88d80127f19c2234882be14e8d3e88a96a6462a18e17385c6174889a88b9fae0e480ae866a30236a843e3139d32101892a3bf8abe0498f9e26d89e678e916a8be619b8638d868bfa19a78e81ee10e8549866ed020495fc734f801288a822a88d853a3478d226d08c2e708a19a0dca30236a918a86385c67eb991e88b9d3205e9fc5697e4aa697a81588ec2fa0b68b3588ac3b60ef96a5848e12a84789c2848619b5a9a083a05a48d7eec3be3bb55e77ee95e5004c01208a600fa0f84bd460d3e24e293ca4c691bab7092113d7e03e803401370880112f9ce264f2401300496a64629aba64785ce171817a8208db63d7a48212b8892380a19a2f9998e664965a64594ca99f4f5f8208db246296a664781726ae85c617381420dc83be0048f5e8668be6536924e6568c0e661886a34997927f581926604f5f315a50aaa48e0234a91829148f5d820daba5a985c61738012820889a0e6a57a2f9a0c33158bdd820e7fa820a19a2f9995a666ce2666660833158d2a914a421004c012b2ea43a52bd91ea4196a5004c01236c9c225a9918a05099d1004c012184d8ea462401334fa23614ea0625a986120ef991e0dc85ce171885254c84c252b973630b8c3a0e4832a1e980721b280122f9cbe610c844a8784be7854846289a401318f8f3a3cca49688e92b200380128548be67dd60630eda0c1184e236348853a34f8cfe5a983be64785ce17195321308c2e36e8daa818a5c6aaf81261eb861282060632af892a88aa0621ebad261846063681886a818622b1eaa22988ee49694392b20ffa15188ddc226ae5a1b686aa2d88ad182681622789989c28986063875a39e818a25d867e34687786b281f619b35d8d7e8f161870e8acc9860c3f69278bf642c8d39027e4aa0278b824caab1585ac5d297b615f9a38365661e68e0dd4c835978c82661612f0e683357eec20207d9f357d8c3829c75f5b7dd9fba1ac9f59155c5567d86083460994a6549946657abee65360539aaa0470caac01804d53247d600f4f28e3250e5fdf020aa5d780ecaa03ba91d765c9428be5d8f0a7872d73bdd423889d393f5c1323f55c23af998e96d0cc0e)))) (q (q (q (ReplayFast.packedGroup 6 0x42fc4b6101507f0048f9e364907e415ea9e05b817630b89ea2df8b7236d9056b2b828609f8c06014507f0048f9e364817a05d89ea2df93060a5a98e36d92466858e8e681505736d99293c5cf9e4c1801205e82966478405161dd8a8f29fe2161a39d337cf167d59455327cc7a41f8c9e8f3a3c6879a2be7f9894211b85766394c9f3088ab531ed06241aa4be9258c7a327a1768ae846e0f64c9f32797a287a8e567dd4c9f8f28e567f84c7b88b9e85304c0caa314be35a68c122f8a3b28ed92da79d4be35a683da30a8ef6398907e2ada3c62509d752adccde90aa2c10ecc6a608a83b275d89427a043b3a6483b27774a275a9a3b1124c8867b5407301ca3ae2519e75040c4922f8407324e893e79f40130048072040456708a86a61c4a246159a1991cac6a689a8a45056d69a1ca815a8eea1de289a2651cadec67e19fe28639f75056d69a1ca87120569efa8549dde079805a68d415b289a26e0569f09289e18e313a23675c472b8f1a1e20569f391c4cc16307a1e51a9e2da8f1456708aa2469978ab61598c1e78781ee25199f915ee3ba877846e79e412b04a82f6a5f412b045812604a83a115bc2eea5f412f39890223278c4e889a1a101cc12e01c44931249f861589f99124c57a15ba21901cc07219686560a5a8fa1caaa8aa74865a0a5a8fa1caaa8a36381621958d8a1248db612b86a69a096991a9c72a1c4817e008808a1a9471300fa83e1a9d0063d288865f0a32d124c2961ca8492891aa8a152807a04781169c8839291a8d3a2fd8dbd152d69a15281ee101ddde7a083b31379e1d01ccd8a01c83360ce889e16884be00ba2920db9a06a7496990dbc04600783be36c8db67eea56aa0fad6a31a9fc50d8c2d686986a680b42d71a886be8174073363836e19484060db816a05c86523628d8e01c83b236c8db61c687125a6899e48a8a260d882d60cc8c7a3818df60b78b360d683a131ecc7a0c6c3c20c642d793d8c7a3818df62cd821e0b5826131ec7225eda39a5ee9a010d8d2e221083620cc8dd693d8b36381872d1c4eade527ac5d0ecdad6681969aaf180b6adc837aaaea46a8ff8bfe36f40730db817219484c28458d8a34f83b236d871a01c871248a8be25ed94265f04be37f5a25e159a2ad1c4e116362969a1c4a65e2ad843ea48a2191c4cdb22c2871295a8eee31a8be2381a14e2cd4be3934830a049407337888422129e560a683660ca807231c969a48aa65e2ad92b23078ef639890223278be23138cf689b4c7337581160498b8242f43b36819a1a5a6a65e2918ab6853843e8869f8615ba25e210884a1b286ee0ab8366045832a02883b12ade17685485667dd43b310fa21a89ba2420eca041291da1e7fa440731b8d3aa5d84250dbe11636382960588d8a197aafeaa2aa3e16d85ba16b8d1e54ca32e3bb8c3a6819a165a683ca01ea1e6876811627082ae7bb4103004810204be75e63a4103004810219686560a584b21caaa8a1018d96124836e04b841e109a2f22fd8c7231d8a3a2af9aba8cb97c2291870a9638dbd291c8962e388d70e4a7bd04bc65a19584b21ca8492365aa3eabfa32604b4493aa2813eae8817e0228f4904bc65a1ca812e365aa8a195a2460db84928cb97c25a6807a04583920cc82ee225449308a865a1caaa8a1958d3e1fa887e22192460cc808a95b88d6047811624a8aa68b8a2b212484528b648d7898a9f9101c65a0a5865612c872aa8faa8aabf8c2e364aa0a138840604b836e05895266aea32e1408a4629e9529058cab68ef412f5ab857e04f92e2b75817d040c012040865204b8d9605883360ce889e95b83be12fa99e00b801e00f80468a488d61098c767cd9a064158b8e2e687ad235d69a6818db236d8d4e0ba8261058cd9604086521308d3e41d817205a81623788db236d871a31e83ba235a9da3008c463748c767cd9c1e3cb8e062e3922a304929e53480724ac8ef6398907e88da3ca8ae85728e7507f7a09e8641f9e7d4a7d2e24a74c13879a1ea8789dde304a1d94a7ddba88da3ca4b6a3c52e3cb8e8789dde11fa1bd2e3cb8e119846a79f4c7b0408652365907605c816a0588c7a804969a8c2922b6388e3263c4c7b36c964e5ab8c7a1c4d2d238c92ad058da0668681622358712a8980ca66a9c1ea31829a2fd9c5e36f9a162dc87ae3a38b8e86f4e8f1de9a221da971d2e3e37a11b9e591c4da1a1c49d8a8f2a2ba15d9fe1235e7bea84aa1602f811e0a2898ab0f47130ee9a1a6b5884221286fe1c482ae857a7be0caa22a6859f5a86ea02a15d846685d41635a6a0125ab412f004810219484c230b8d92a5a99ea48a83360ce889e0ef84bea67ad0263e801e04baa226869b1a2e3a2f605882eaa6341630199a060cea4f695b87224a781623a3a4ae36f8ada235a372abc9a0d4a7d77287ea6612e3c842212829a0ab992a2bc8b8d48acd9267a865241d817205a922a36d98fa3308df23808b7e0f092b683593de28a8b2eaba884215f836a4a7929a4ab832a68952b7) (ReplayFast.packedGroup 6 0x2b386e241d87ee5ef8d265a68a46262888a85383320bb95ba1e99a6a7178d2d349c0123e7a04e30ba4a626a4987249a0c22ca454b3e7907604b801215286e224c87ef2b18ace2438662349816a05c898630babd22f7abde9298c5a1fb9a691b8cac62b3890e193aa8a1b8a57a5a68a4601e81162228b9a0cc46e3193aafea8f8ac62b3890e813adfe475817e95e808a18b888a0cc454b3e7907604b801215289321b88d27198816a05c8cba95e81025a68cf302d811690cabbd32ec87e2218a4623b46e330b8662335a4a61b8857e5ab887e221ac5e18b88ed152cf9e41d812e004864e0a5aa3eabfaa8a0588cba33ca24615294fe01e83920454cf3193aad25a6a57932ed0761938296b7f8cd61b88be204f85b207394d23d24be341585f104bc0123e7812e19a456715981611fbcf2e3d844172a2942904bc0123e7812e2b38ac632f8be2a52866e05c8db636c871a9d08cba69a85b63498f5e00d81161058d721fb8a4633c4cbb16cab7207184161a38d72291a97e32e8dd233ca03d35cc2e237da66d32fc0122b38f9e8138be232d8cbe37c8e0235c85b63d782921fb8cf218bcd7a18ba24935ecd7a10ea1fa86f4d7b777843679647ef0f0858a4f193861fb931535ccac669a85b207182921a38cba80f89aa33cd24238f923132edef2162a36e89786d28d04be3004a7f926ac9aa351a1e689b843a7a049ab89ca1ea10e9e8504bcf9e004907604b89aa27a4b2b285a3be35aa3b9285cd7235ea3c527ae7fa2e08db61c6899e265807a2ca80c26d9812a04582ee0cc49ab3e790761c0812d249c9268f08d468ef47030048f9e9fe8cb61c085ba9b38d291c0c0129fe8cb638086e267aa80e1c0a3c28efa37635196f249247031c089273578d728f34703a39914a293940d04bc926109817213080129feaa3636c870204b969a2918126047830237d99ad04bc0129fe8de214e812e3498f5e48c8e2e492412f34a8a56311a2668ef95868eea2b635a812e338acd51c0cd6e2f88126ab79e560ab8701249c42605c816a0048cd630b8e0237c8dfe333a50a9848c023018c5e9a3829e28a80c61c0c84617c4427004866e3e7401310980121c08ab227c4703004acb6109c9260ee80121098ab2aa78f9e1c0865626a8f1636549ab00484262ac89260eeaa9eb404927004817a05d83e6004817a6478f9e004817605b870219584262ac89ea2858d962acaa9eb3b892625f8cb232e8d3a00da72207281163ed828212b89a932ccc063198b3602eabc20454a17004817a0a5822a27a86a63138712109892a3e78702195816e34f90be5a68ca2413a516a7286ca004817a0a58f9e1c0865653f88860df968e8cb49eb00484262ac817a0a58f9e1c0865605b8a1642f898227a4a1700484263e78d8ab318cb22ac817a0a58162aa78702195a80e835a2465ab81ee43e4427004817605e83e60048f9e1c08faa05e907e647817a05b829605dab2e19590be1a98cf23638c6ea8a8a1605884263eda24625181eea5d952256d81a25254cf31a9871219589b634f8d962a789e63048a26891916a2508fa641b913211b8cf144cd8e665881965314cf3879a1763388cf141fc0123e78faa0ee8d92318aa9ea034fab3e78702195801205d817a3eaa1823e78faa8458d8e3628702004817a0a5865627a8af63d28332221888a8cb8a465f04fab3e780123ea8701415c88653f4fab195817a0a5816e34f991e9d7905636589e63ea8126ab783920cc82ee291907d3eac9b65a68faa42f50579d7817a64786560a5816e364905627a81262bd90be0cc8cde237c88615f47030048f9e1c08d8eaa788de0ee8c6e16b8cb923ac32a53f48df004817a05d83e600488ea3e7870236389ea237a11605e829608a865e36286a6363816224a8d3e14e85baab585b654ca2468cb83c274ca1a685d87be444936e298937d3c5cc6e32ee6b634e48eb004817605e83e61c0801205e8f9e19785ae34785ba84582968918f9e8458d8e004817a0a58162aa78d8a05d89ea68c88ea36d8c0e1528036047470300487022ac8d9632e8cb233091323c583ba6d051330ef9b413c5c01205e8f9e1c08ab236593060a5822a3e780121c08ab2365930605e8296058865e3308cb232eaa9eb318c0e68189ea2608f1610ea1ea44c9f7616c8e168cb513307b8a0244c507f05e8296647907e89180ae08a507f05e829634f991e49186a608a96ae37a87129d24fab1a9822a2898712313894259d4703004907e36589e605e829605d89b63e7865e4a782a61c085a616585aaacb83e6018e32e89186a6289840601880a6250916a3ea8e82042922b11b8e1687a47034a7801241f817648a811eab780c21c04a477fa8a468de843687847030ab801205e8f9e197829664785f29d788461a99e566818a460c0870148ad22a004529f004817a3e7865e41f8d962a782be0a5816e05d929e0ee85a616585aa661a1854a7c012049922b05e8f9e197853a41f8d962798d3e0ecc296647a75e0ec8a25)) (q (ReplayFast.packedGroup 6 0x153a4ee39143b337c8dfe0ec442737e8e0aac683b325a8d050e7ce2a6be436f72d8e3274e430f72c8e2272e415b56b8e22569412b2af8d95034d95a38a9955018c0d27b640130188012040d8ea22740c7ad68ac9004c06200480c63e7859604a40c701898ea018889e0318012109806222780c60048f9e19385a20ec40c70408012018889e031812b0c38159031c06222783be00480c63e785a2167822a249964ea038cbe32dacb5004c06263a8f9e004a7fa04a806222785960dba57904ac0129fe80c60188f9e63a83360ce8886222898695e8a4604a8d25031c06263a806222780c63e78596004866a0e784270ce8db612ba00d0e7c0123e780c6018889e165866a0e7836f0cda99e0e4888a4cd84be1a6a07a2e340c7031810301898e9031c0623e7889e03185a2040830f0cd833a0db84bd040cf9e018889e03185a2040412b18b88960b98a4618b8126263a131031c06222780c604a815b0ef83360ce8db636ca99e12f964e0c3412b031806222783be3e7859e5938db23bba56a04aacb632dab4904acf9e018889e167964e03183be10980121938db295a83360ce84c23789a6a1528e02056807e04a454b3e78062227859e0318426004859a193ab2a69a8db236d833a08b964e0ef8d4e1c08a5692198dd109cf9e018889e0ecc59e59383be0cd833a36d8db212e830fa0f8c0e95a8b8a0b382ea98440c70318103004a7fa018889e3e783360e7839222284be81e862d031c0129fe80622278f9e193859a0a5a2ea3859175018c0626c38101018cf9e004810205e80c60c38f9e031806208a8ece5938699018c10205e991e031810205e80123e780620c3c5ae198406303183ba040816e05e80123e780629efa10602f964e19ba3fe181406303181020048f9e018817a0a5840605b817619883ba16985aa8cba24659399861a68eee1a98c7628e922a0ec4063040817a0048f9e19880120408cca05e8296101830e03189b63e785a616a839e891964e03b857e1a68062279857908ac16208a43b366094da064979108ae3c6351a3c9031c10205e80123e78662040817a0a5991e08a830e05b817626d8f9e14e80c637884ae36c83b2152840616186a610993462ca89e628945873e7810205e817605b991e0c380c612b8db20ec854a0a5a32e08a88523808df215988960a4862e1b5837e52e977a0399925152ead29a0812617c803600e80c22e08cb230344271a9871208a969a10180aa9d243b30c38f9e040817a64790560a540c7040817a0a5991e08a80120ec80c61a98d6a879843e95e40c73e780120c381020ec898605e991e0a5816e05dabd230b8bde335abde9298c5ab4589629a380c62f843b30c38f9e040817a0a5991e004839e1ca8012040830e3e7839e05e991e0a58c2e9298be2ab487ed0c3c10205e8425040cf9e9d78101058cd5235aa3cd040c0120c38102b52830e3e7816200483b2040866205a86e269a430f3e78162004854a040416304083b23e780120588f163e7801204083b2058ad4a0c38f9e00481020ec8162198816a05c851a1b8858612ba7bd161cf9e004866213099ea36d8db21a688fe28c899e2958c9e8ea430f67a8f9e00481020ec81620ee80123e7866205a81721b885869ef80bea84811e2e183928ff878e0a7830d1b8ea263ed9c1d161c0123e789321a6839e161887e2e3469b0eea285058c64e16b859616a82962498162891857e57c88e29118a8115fc1ee10188d653f43b304080123e783b219a854b16b85aa69a43b30048f9e19a80129fe81020ee8f9e16b859616a99ea2498db636c871a3038a3231889ea295a3be05895868ea8ab631e812f01eab2d040c0123e7812e15283b226281721b8810215fa94a2b3898e32e869a38388963748392adc93369a080363bb469b1a68f9d15fc0123c541031b8812e3e7898a14681720ec854a004810215f8ace2638a461a6c88a237410323b98f60e48886adc810115fc6e204b8f9e262851a05c816a0ec801215f88f61a68cf2040469b6c7869a6ba89aaa4f888a84848f735e8cb91a6d2226c7457f1b8812e3e7898a146816a0ec854a00488f615f869a6ba8e0226a48f721f888626a9dda1a6c69a23d49ab5bca375237c4ae36d83329a4a6811b8c12e3e7898a14683b21528d7223789aa23b88861b8937a04089b11b8c6e226c49ab285812d237cf9e00488de4de89aa23b98f6221810135cc3b20048d723c5c9262ca8d7b3158d2d35cc12e3e7898a0048a1623b99920e4832a22294ca596a07e79e82b28dd4a171fb8f9d237cf9e00488de26ac62e3809699237c8ee23798f5262cf9e0ec801219845678a9a37e137a1bd0eccf9e04b864eaa2aafea8f8296152801212b8db66478eee1c6a68215981620ec8a163158925159cace32da7410ecceee647829614e8de205883b2b7f85ba5a685650ecd91e0a58a260ec84063808cb624f862e65b46e315f89aa1b847ef18b888a8319dba10ea0a11b8c88623b454b3e7801204b854a2618ac6) (ReplayFast.packedGroup 6 0x7a89aca387a84262088be6254e371f7989e53187df0e183523c487de0e6a6aa2f28bce2ce8b76b47907a38d96f223b965238798ea5975653663965265f56f3499873a5bc8ab65ef9d427579d7e74657bf638ac76772ab3606397bd638d7425d797323259dcd5bcce1e5de96af5cf975a5cb80f63269dcd38dce3664f8e1e6504e3738d8e1e6394e375bf9c7e7199c5603b9d7d1f7e57a0d48f120e198aa38d873a5ab9d625d99d3e207863209aa33203b8a7e43d8ed63b69d5a95c8eae969a78a0859d166cf814a1f7864e5bc56af0d48f1262a977a1c04e370e1873a95e87131c48e2a5da9676750471338d871259d9ced0e1ec560e683853c4c3521b8839a9aa8bca2f3ac563b28b76b478a3e41e92663c496ad61ececa3c4cf1257e8ab65034f1338798e251e438705eac56222acc20e196f1203d77e3c4960d0d4c79a1e383920d4865a5cda816213a46a173ae050d4c3928d7878e637a1661e6880e21f864e23b98aa9ff987aa02850219d86e2627aa6606383527079fbd61ed87aa11a83262d587b64998b5203e1661e6a7fe1e6878e0e4a16662a98de203a80a19d987a75895f66658632839587ba02a88a627480f1e6878e0e4a16662a98de0cc82ee09598b619d86e2531987a0c7827a203a0e676c82028745927a2294c562ad242623d88e721583305c8252a58581737398a9537e76eb2a4c833888c8253751af09a8a4eb42ac2a3ad8b020b14f1360d98164cf98310fed1ae4288f120fe58f73889701639dc822ad98e55edc67637397b621658f3719933e56356db38a96d963aed2eacd540f3b295d6571940e77358e77169d7e71a56535949d7e65b58e357495c232680fa23058df3f68331623ce1e722582337399f15f5c4be676a9415efc64e3259b11549d52677257b73d4979b3db87c95dee33209aab5d5dcd77251f47031c487015dcce1e51e56f392a85355b7d2d255656d72ddaae15a9d6a652956af60894dd5a9ce1e52a56a32d28ae94dad36aaef568f96c841d59dc26a579563303b8205579cbae29eaaa954ae1d61aca3414cdd4364cd552777e991a6f78c966e8552393d86961d58311541d372386475700c96dd120ce2a58a43fb1d5860a0fe8481531ce2238a98a552ece2a5294f733dca825254c0f62544827298a79e40c90ba209549f29881961828615521dde66df4a272a38a2550aca62731542738895910a3c83a0a3540fac499b54f7cdd29ab524338a92414dece226ed530738895614b6cbb6a0052d338a955d4b2caa626752c73468eed209cdce209ab1d0dbcbb638a836d4afce225c751d72ed8011292ca7a4754a133448a11230cbb223049df29289dd452ca4e452498b02d898932fccbe2f8454b11285494aec086a8742d71ad82d54adc05a73c4c1316a8c11032c5d60324a531e58a514accc0a6ca529f14e99b92f6cbda67b525f374a611492c44a5b5524710e92b9071c1c60afa669490ce22723522b3889cc9202cd122025223204881e6074d731fd8d7147bcb3ea7c4c5b298821117ec65e17e8c59475cbae053861545dca8629e9c91277c626053819226b820e2778ea22e5a6b9215c7f22154f1b3c6943145adace3f147531d480fa497a24e0b14fa73e994790d1cb420d1514b064ad0a3a8814eb3f5133893885942dcb5e42d50fb064979942fd88e5c750b72ec824622fa492541507f2c4a5a53f7cfde3aa907703cac0d415cc7e9b84a379b18a353eacdd60a287961cb4fa7563955eb7094a53e7ce1e7294f6349f9eb22bb4f5f742adc27154cf3a7b8cf13c5ce267464efb38796fd382cdc647b49632d2a59d0cbc96200e832d258c32e258801a00d80b68574dfb2998ef937cdcca1dc9b7d35ed71a73887726e24d73207881a5f54d4f5e0881e64c49d70c789d60d54be32f89491349d84e2079c3933cd6a233c4ccb332962d0a3c28e6734cf3a129819332c81e5c04cbf2019f0532eca8a03c800a1999e4132cc0f25fe4c9f5b2980e8cc9b6d31ecb62ad343472ec8345316c48e7864be3207957d24bc24624b4b8f1268b192cac3829a18bd12adcab603b80f65cc4ab757180fa51f4a47b4b965d289ca765664a175319632533498b0a6828aac3811501cc072262470b1c2a05527ac8e257c49b33889ca526aca4e29e9cc1089c2261a4439f0e79afd262e3ba79e89428ea43f302083f1030c0c226549870ca889925ac8b66d548df237ad5238b95a50c3c30e3898e3274f496300ba78d056c15a3898e3257d4933330811d249d5e678e9f1e07ea2fd1c0e8925d946e31c086e123dc0260128261237ed5257c48d72d59259073ecc607347ef9559edd1cac07e6784713388a8a11c0ce2a33246e3a2395f50e7ce2e0e740d30348e2e38c99911a9c98e0494063018aa4d032c0ca0d7aba1035c98e020ab2d018cc62a8280d6018469b02080be7f7ad3e04746075219dc117cdfe61349f99161c0f276e4557155a0ed124c492a49457f15892e28e8457b8e8854f4b8a12902ec0ba42d454b))) (q (q (ReplayFast.packedGroup 6 0x27956eae0837e1b18b620a3aaae1768e221c08392196a816ad883be122868a36e89ba24d470355694a255c925a56246c706f809eae0837e0e4956e176828eaab870251f97665c0974258b96e22eb86c69d3aad6076a7925cc470338896fa5b1ab8a589428f06f865a1e641bf176809e06f839a8598bce4d3a71202c8a3eaed828e0498cd61c08ab61c49c0a1da95251c4ccd650395f91c0c126335878270298790a3c12633597722bf8e1e5ab41bf027a7fe06f864eaab888e2288f120e487020a38e36235a62d176c17aa5389f630e85d90a3ce222d8a83a496a80506fe7fe06f88ee220837e0a386e2a998f120638702027885295e90a203b876a22190a61a5ab7e1c887121409e5e7f2898a63547130398711429c03200892c20459d850a3c6e2a998f120638702027884ea11a57a03b828d23bc392220c8ee9ff41bf9ff81be0df88ed06fc1be1c0aa661b88f120638e22a0e934a95e41bf9ff809e0e4983202cac568d7876e42982823ed83363d282ae70398de092aa26a04a20e36f8bfe8ff81be220abba2b18a5622b50a702783928d7ac56225aa661b88f12213818e49493360cc8dbe2ff94e28ffabba2b384169e99fcd428c6e23c4aa66063a7fe95e860a1da80ee7ea936a78d5083487a6f52b2c17ab308aca27c5057a0a8c0d3d4cdb230398fa0d48d9a3468abd3d0c96a5f98eed397e8d6a33853537bc09e213ab45105d4521054ccbb1cad05061c2a603b8185105c4167448a7274e4c830a9996a0614beb05cabfd2e9dfa25ac4b4f0c79b9a4309ab52c1c1926a24aff5da8ab663849cf32a96a123bc09e5db488f027864e22348af894a38a1159e65220c0b68ff926d20dde0ea91480f22d88b226547ab239932a1ea479b697aaa1120cb824f743533748b827ec428f1da9fca797ab0eadc40b323b88a2027c09e0df83368d7817202c879a3d2837e36d8e0637d8db2401ad32012828e8578f2eb3ea9450bbd642592963a58f86768d840b3027837e8d780b219694720a8c4bea0540b30278fb61e9809e3d28fb690c9c0e85982ae0bb887e20e98cea89a812417a579027c35202c865a90e84821e4a4823808e0637d8db2a058daa36682a20ef95324b18eeeaa8809e2af47cb2d5957a4969425120c0b290e865a0d4873a20387ca12098a2589987e5e39206528920aa05980a17b989236e8c0e5f988369b897d520dca3e03b8b624818c7e20da4de61a90a2429a46e3b18b069f345ef0919f163d0a7d5120c35202c880e1f2a43a1968482a0583be22b8882a4289ce36e8e225e594aa621921a60480ee29eacaa303903a411a5723ac9a6e08b833a052816a08199d212f818217b49cf36f8c2e36a8a3e388989a99f9811203c65a0e687a622ba8151f2c0b290e865a0d4873a120a8160ef848a22b88821f2880e09a89ce1a28dba24d89ba6659d3e50f80ee207a33230391ae3b597e6754a5722a99c1126ec31e2d8977a207a33226e991124dc26a722993a4e08dc62d8a7ce3ad8e6e07690aa9dc8dee4159ae11a2c26a24d8afe2d399967569d3e6f680ee0918bb21a24b4f0c7977a207998a55d99112bfdc7a7189c8a89f9b69273d5f6556958a2d8831e207a33226ec0122d3a55d203e81612283be90e873a59596fa5d994765ce91aa207831e2038dba30397e626ea6e236696aa33f818e182acb126ed73a5958c7e20d86a67f4972a7c68b5a7a59d667a2a4de27389ba2e9480f5be831e6338dbe5d5aaa230b8ad22ec8daa3668a3e34889ee5d247cb02c865aa05848a0efa43a0d4873a2038dba3888afe09a8b562fa8c820c7881e8cc80129578ed20768f6e40c87cab2a86ae6ed4c8371a95e66504beb55895920c7881e8cca5620048b4f3b486ae5e64aff63d86c6470965e332947e5d0831e1388aa63038a7a2eb97322ad8d1aa548b4e95f8d9a9c6903922be35eade9735203c0b2196a81690e83521ce98ce36faaa230b8daa3668a3e33f8d221718e22320905e03786c609aa5761f7cbae2ea83151b1d8f6332975251f8afe5d044830d487a50e1dc6a650933e6fb40b30d4873a1f78792920838602c8db61b18482589978e528981e602989248880ee3739132420448312094ba62d826e38a979257998811b1c80e52340b31f7838692087920d4873a1308db602c8e5eae388ae0c786c68cc8ed63d58bea74d9a7e7064beb6f290f664446c70c7ab8e5d8973a5d596da5b1827a37386761b98f523d68f56afc8bea431974a97c86c638648af71e96fa6f988ae6da4e5f3978e2a207858a09e8dce9d38ed63d586e619d9bb25b2933e6454e5f3978e2a64f98f21624e5f38a96fd02ccecaadd8ad249095ce562947655c955a0c7826a2d28dce5ed885a3d48f5a3d5abf22fa8e5e431a5f202c9505490eb76a9c831e4909d364b4524338a94793c4d4c66274e3738d88d6623a80aae3a28ab7b48d74908e2a5da88d61624e37388988ea22a8091f7c3520e187de38d839a9aa8bca2f38b76b47907a4998cda5a995fe) (ReplayFast.packedGroup 5 0x57fab0e0639ec90a8c1be0bb99764cd8dd636d84ae920809e0a89c2236c831a9a4a83e23d872a93d81ca303835212f8aca2b3838693f8cde105a96a383ab7e2219089105c1be375809e1c8872e2218b2602c8712322a1ba160857688743871058a8256f8a6e57c431b06f809e0a88db270882ee65d933636da48200484aea5382d60f08696303803200892c20cc835204688862b3831a31d8a2e29585422fb8386822a63e14043871b086ba87142a306f82ee65d933636d84ae920809e22882a2a0f832a12fa70214942a3004a94e36c82a213e82d60ed8c0e0d48ace1f284162a08d8257c42a31a5803e0a842ef06f84ae0bb864e70885be36d838516fc1be920a94e02784ae1a385be0bb86c61fe83522b3878236d9266130885200487e63df8e62708864e0ce958621396de146888266786d25c8a2a2a8aa9b28f748835b19b6a6028b4e6f546d321398b666797228d5a3861b4a2751b1d1024b9930e45e92fe4cf922516fc2ee708864e06f868e920801212b809e36d82d60e1e83e12f83850f5e1fe0f188ae1149e090e1c5320ca83850bbc1be92084ae02788820bb87025b783d608b8db61fea6920d4a6e62b287822b3800a16f8bee98f86c50f5c1be92088820bb8702130885200487e63dea50e925809e224868e1fe9c220f545bf58e991252d9bfe64143d7a5383522b3878236d9266130852a56185be173927a0f5a1c6865a15a86c966e88147fb36c84291c0d30e38a931510ac42a30342ef220809e228889206f868e12ba482223822e0ca89e236d8db2b4ca69230383522b292669b98ace9c0852616f82ee2fb8eca10580090bbcacea0787faa07927a98f82ee3208701223c68e0049c220b547fb1fe84162a08701220c09e21388911f2c7ca1ae86ae8cd47cb819869e81c42d780a82d61ae869e80947831058a825564713374952d1b1cdb24c3931203d9b9a0d48c0d1a2c74ea9143870279a850d3eb6a90b834d0a3cbce9c48ac106fc09e06f865a55bab46ae087ea0df86c61a2828e6f69c8a628aa463b58f561e6aaae69f9c250a3c68a1b1809e06fab820dfab461fa956e19685da0a3aaae1c4838660f9886609981660443871768386671937a5379b710e1c68e2d585da708838614d925a0ca9a4664b47134c187ca52a468b1b181be027ab820dfab461fa956e1308b620a3aaae1a38e2237187021a2980a60d981e1dca7f609b86763d68f4e3d5a33a3b19092431a7ce969a7da4ec8e191a2c1be)) (q (ReplayFast.packedGroup 3 0x1c096de105a692a0f81ca0c69c221ca8db293d8c0e0d484be2b287822b3888266784fa22180b2322854278a87ba3fe45437c995fd13ecdd6adf8292a5a8e0d0c6c1be92082ee0a896de1c099764cd84ae0278db230383522b28319105c1be92082ee0a896de1c099764cd8dd636d84ae027a94e10585f636c8c0e0d487822b388821f784fa150a96a383ab7e2218331150c09e1c8872e2218bea0cf44fb04985420ce8cde2fb95fe052818ea078615105e94e06fa4820bb82a25b7870265d933612b809e36c8c0e0d4831b1e08ace36c93363038352049aaa26d8a4aaaf98cde) (ReplayFast.packedGroup 2 0xa8c1be02c809ead1865a9208dee90ea8160ef85ca1738f425938f5102cc1be0a8913a02782ee193837e12b8fb6b2483363d29c2202c817236d8db2098a69223dad321ca821e303841e0d4925e2b3838637f83d50bbc2a2027837e22842a306fa48200484ae02782ee65d8db64cd82a2))))) (ReplayFast.packedGroup 1 0x6fc26e1d440b347291ce014409f02780b2ae0837e06f80b219682a265d8799))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(4,114748),(24,16524007005351),(28,8177094318133820),(39,98989),(44,2851421384130717726),(46,33074254471),(48,4186954599251382919),(49,4331844944099613831),(50,13147876695693),(52,32271073320),(53,16039733447305),(58,9857475144854533),(64,87180),(74,4349859894379780296),(75,26887395977),(86,33344815120),(87,18427031855117),(88,31973495356),(89,32002907853),(97,3754043801046626833),(111,3101248659935769),(113,6168419049741956),(115,4294653475393705094),(137,47802007),(138,32004694588),(163,16522927511712),(165,88108),(171,41759374),(174,760528351758321543943564305),(175,105667),(176,785376304128700459016),(178,14593398482057),(181,6486178581740085),(193,8460699072551055),(194,8777496130569369),(195,17072548577356),(197,28507678796),(203,13765411942537),(209,2996110820120584),(211,4157192676326938),(212,33480872632),(216,6274108105978421),(219,16520105214540),(220,62740111),(225,16522792767569),(226,30248877721),(231,16522789608494),(236,17142461829764),(241,4186670233060135433),(252,59853449),(254,4262332938867217),(257,5992631518648840),(262,2106430315413409174660),(265,17142471004804),(266,8460085441414196),(272,3535613033972004872),(288,33480872598),(289,25954172462),(292,6802770014272557),(306,23666968621),(307,23659090989),(310,6696735056362541),(312,8495129685755042),(314,1922197338780157621270),(320,15416558141503),(323,5780013994498574),(329,23666968716),(331,46224524),(335,271300924698901486188122151),(338,2021311396766043663),(339,13149214136380),(341,6203463698511889),(345,6485628802854957),(347,8777844820093577),(350,12182568860732),(351,1635442207478299514407),(353,5638855196684817),(374,65116845),(379,2182738189798879761),(380,5991109486729742),(382,465050795987264142360990216),(385,6202226479495185),(388,90252),(389,896327513966534466572),(395,6485353944873001),(401,27560855596),(402,7017952859361398823),(412,1549749397164411139404305),(416,22279761463817),(417,10351839843208710),(418,2038410865501024785),(422,15898804832905),(425,31327596681),(435,27432131145),(438,15695472822345),(440,33349025808),(450,14870030675623),(457,8456986206689320),(458,28494080649),(460,4439154939148459158),(467,10105690709048849),(469,52504201),(470,14389265904269),(478,25809711673),(486,46226605),(490,15967660887081),(503,28507685469),(507,5992634760853549),(514,2784588371603985),(515,15971964261059),(521,3418735865781777),(525,1660214874961886745),(533,1173051027419577881),(534,5588619562386745881),(551,44648588),(560,3665026610401800),(563,19735529140753),(567,32271073296),(568,4330717656757084688),(569,8175442374234153),(570,11704361884205),(573,28496965781),(585,3753198696999712785),(587,1118156711179226198550),(588,8777501352725636),(596,3027304756852055626257),(599,50161319),(600,9857472460499976),(602,54625934),(609,13288406592141),(617,4349893976151122568),(618,4042486451805650961),(620,8739493968646208),(626,16520780027977),(627,28668392124948),(629,1043684975879277784078),(631,3981273231277585),(634,4331351125245600272),(635,850030228257365570577),(641,1533938095216669201),(644,3418319250272785),(645,4349853689995874320),(646,30247050911),(647,8670227046673551),(649,7190821237727808),(653,16385489084046),(657,8739488605949961),(658,1750498178017534478),(660,17136699139225),(676,529828845200978394488836),(685,8739488605950473),(697,14387244767881),(699,3664613341934097),(705,11759356201942545),(706,51207214),(710,30916562575),(712,16386434642598),(714,30253596302),(716,30918659735),(730,1089945952003782355985),(739,14867207367823),(742,4186531905344451221),(745,4439577427297005231),(757,12885191690591278),(758,3212767086364613157),(760,13215362743824),(761,16518897267312),(762,6838367111687821),(764,7335878853081728034),(772,14180012596877),(790,4903334713957293064),(796,17135751467652),(798,11971012995607065),(807,10079244338126900),(809,16037322249895),(812,3608442410132316681),(814,581268419634159359526711825),(815,25811254800),(818,738988346639493897224),(823,13767289101321),(828,25817594943),(830,13975830168358406),(833,17144219767428),(835,15416541872703),(841,7472302250819647),(850,8459732555718672),(851,13215362743848),(860,13217534869051),(862,4476028294222872633),(873,8777502048493744),(882,4263642637021718),(889,4262747667444241),(892,4474832015627153945),(894,4903897663914385928),(898,4262747674795537),(913,20217631886863),(916,3662869445675231742980),(919,14872041577093),(931,8738938833627689),(935,524902932689793821971462),(956,53811756),(958,16513107260440),(965,8742243825389633),(966,38542809673),(970,14044722445974),(977,2996110820121608),(983,1135326917585836174491161),(984,2301058784473187627537),(988,42304055828),(989,10351223251427879),(992,4157195099069983),(995,28633549465),(999,8739493972840512),(1001,4329025233480876560),(1002,17135758298265),(1004,17065809569838),(1013,2002275000848751113),(1015,378500835723339824636428),(1019,5282166642213679656),(1020,2001149307240846345),(1039,9612010123181582),(1045,8213655779361942),(1046,529875341137308366412297),(1053,4902630614200754700),(1054,59081353),(1055,9856650250826257),(1056,63292109),(1057,25683385390),(1058,24742805557),(1059,7262022822600333),(1061,4263642637024793),(1062,1750498179494460945),(1069,1533938095216672281),(1071,8742242762158104),(1075,59085505),(1076,1700240951228997323278),(1082,13080635981883),(1086,191317806252296207874143249),(1087,16386420171312),(1091,32124522121),(1099,16522790404160),(1101,1425851497190273553),(1106,1425851153999216145),(1112,6731985328592956),(1114,22894209176078),(1117,3681987377532010513),(1120,45173408),(1122,46221452),(1126,16518897262689),(1128,6676547395103),(1129,8776878598490248),(1137,17142202322585),(1140,17137101783193),(1141,49724),(1147,7472856573456960),(1149,27968494750),(1150,17141265645652),(1152,4474374150936150168),(1162,8739906285509696),(1167,33483506381),(1169,2003120388528949769),(1170,2165675699791482383),(1173,1534008739905151500),(1176,1425851493430864913),(1180,6274522053375496),(1183,2784589441151505),(1184,14820741377177110),(1185,63281859),(1187,1425851704154010129),(1188,9856644067895313),(1189,6362500580910572046),(1191,6062728495527471),(1194,59081367),(1196,32397680287),(1197,18422729284105),(1198,14389802766982),(1199,8738938844119064),(1201,8777502176412834),(1202,8495404427872392),(1203,896110424189441416204),(1205,896056380993912970252),(1206,33348960820),(1207,2143357926889411850769),(1208,25682068111),(1211,59087555),(1217,33311451152),(1226,84617),(1229,32263462046),(1230,27824829063),(1231,3418182885061137),(1233,3699591022661129),(1240,10311773026261513),(1244,2002345645007969798),(1246,17069836113972),(1269,16522790367856),(1270,7659221030466258952),(1272,17143413137492),(1276,33483506371),(1280,7367647746415268),(1281,16521178956372),(1286,11980181675654),(1287,16518886752792),(1288,7191366691199497),(1290,2217327018047162318865),(1292,45656349257),(1293,26218151055),(1307,3717098623224258575),(1313,2226460322429117431860),(1319,896327513897687065100),(1323,3536810950679091749),(1330,16520080302632),(1337,58820209),(1342,17140191948447),(1343,22860087341),(1344,1533514917451936273),(1346,17068239909428),(1347,529875341137308909849092),(1349,1035020967604187580937),(1352,7613593009599126),(1354,3429009813364828693),(1356,16593531788962),(1357,32000810638),(1365,524930602805904386298886),(1376,13751686537225),(1384,1035021001272032513545),(1388,26892114057),(1403,23666968620),(1408,1533938095216669192),(1420,4902733965204659212),(1421,20218437193225),(1426,3826243860230852632),(1427,62490254),(1432,9432437527678468),(1433,39916105),(1434,12674084645129765),(1437,1750109705872355857),(1438,12735291396742),(1439,10492577332614666),(1440,2805926620675386121737),(1441,2805926620675386121741),(1442,26892124809),(1443,24474639527),(1445,23130361487),(1446,8174203805136937),(1447,23667493004),(1448,23376992416276),(1461,2079085093171532206212),(1463,32271001616),(1467,3826243860230861848),(1469,3429009824908079669),(1480,6415534132065844),(1489,8458431312461882),(1499,48316469),(1502,4261368982942225),(1505,7050088975183881),(1511,10492576661261834),(1512,20080191621641),(1513,8460701361344655),(1515,14179610992262),(1516,7586881547922321928),(1518,6697697108588597),(1520,23395335720),(1521,12666437445685),(1530,4474830789428650511),(1544,2115124305095199),(1578,33349025850),(1584,15483396236420),(1589,14866804714633),(1590,31327619733),(1591,47802016),(1595,22995090575),(1598,17143557358754),(1607,45176461),(1610,8741766574477462),(1626,7895056134709769),(1633,3501489495469528196),(1638,17074671878696),(1639,32237712436),(1640,8773990094818454),(1641,33344746512),(1644,3981272690733585),(1647,8457675398472237),(1648,3826243861036165150),(1650,5984763572326273548),(1653,8140671258537106),(1655,15417631883327),(1657,23667496100),(1658,62496963),(1663,46224548),(1665,33344815144),(1669,33344815156),(1670,17072545422382),(1672,33325875769),(1675,6767926801885736),(1680,61164173),(1682,7614007475531431),(1683,59089055),(1684,11703801372205),(1685,8773508116862617),(1686,16587345976985),(1688,3754291677304208918),(1689,3100010634031633),(1691,9855271826630673),(1692,14958862142806024),(1693,4262748215336479),(1694,8459740228720840),(1695,10911423888386585),(1696,2784866608102929),(1699,22962927590929),(1700,17072550674516),(1701,738879450250890188808),(1702,1959072599088933666833),(1712,15691439756965),(1716,16591647236271),(1717,33344816832),(1719,17143550546628),(1721,32407346737),(1725,7261198185168911),(1730,8777499089408708),(1733,7329638200145965),(1736,11291505752109),(1737,105125),(1739,8670226631171722),(1740,8736602373517854),(1741,11266635670253616),(1742,6026372928535612),(1750,5047132279674252305),(1770,32255017530),(1780,16514591785496),(1786,22962928652814),(1800,165),(1811,25684168335),(1815,15903244512918),(1820,9856098070964232),(1835,1425851698781625356),(1850,19733113246222),(1863,3500962348502163076),(1867,12885122160547343),(1868,2021311946117892623),(1869,1533409159787852825),(1877,896201025668914620424),(1887,5638856811778568),(1891,1163494810061402775557252),(1892,31327619725),(1893,3537021782704807945),(1898,10455173571081),(1905,27835047023),(1919,4904953263792855048),(1920,896110951956367024652),(1925,7050077153796617),(1937,13769681941001),(1939,3681987375918252084),(1946,6274102737269301),(1962,6485213264769069),(1966,14044563013151),(1980,16518485696575),(1987,1959036856861661084696),(1988,17137101790880),(1989,23376050809369),(1990,4042272598797856777),(1992,4042268743120986121),(2007,1885176344807300673553),(2008,30247042702),(2010,32262677037),(2011,20438653577),(2014,14037734197293),(2016,32397155999),(2018,5318191583411064848),(2019,2069861580121076435520),(2021,38867589),(2029,6132790549374343732),(2032,9857474078457369),(2036,31326310597),(2039,22457692297),(2047,1244544569842616847),(2048,1893942594608318991),(2052,8493819435489929),(2053,16039726617222),(2065,7931148401459853),(2068,15490524221581),(2072,32409214629),(2074,1893062500639052809),(2080,46224549),(2086,16039733435017),(2087,26881102468),(2102,1705716888382521411653671),(2104,8460289039473289),(2111,16035439529609),(2112,23802238605),(2117,32124524173),(2123,59081356),(2128,16452052933775),(2130,32132915855),(2135,3500504195612087428),(2138,16452051352719),(2151,3753268998083475509),(2188,5267107931466256421),(2191,3068227756445686286),(2197,44912271),(2211,25530521660),(2213,4349858307372290694),(2229,44898861),(2233,3427669027654228517),(2235,12733674477628),(2244,6803320718051980),(2247,59084937),(2250,2959150560453087752),(2251,6696735035914285)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb0b82bd011c3820cd403b00e82be011a7ee2aa838267a8d2247d404701180b30139ad5011c03a00ad28600a80462fe809e05f84baa3b80b219583b102cc2be22d828100ec2be02c803a504acc24e2829609080121f59319090d38a0af9152013944a2a68ebeaaf817a69393ea46e93ca19f921100ecc023028bfa80f82be914804e00a803aaaf811a05e8242b308a9a0a5842638793fa4568cba4704243013941638e93a905ec2be00a8046027839a2f38a9a09040b301382be00a8c0a0118c022fe89b602ca03e9148cc6aaf8e2e05e809e0e6824305f833505ec02a00e811a01388b24f493ba4e8919244a8c8e22f92dd02cc0b20af943a50ba4524fa88be2fe8c020138cc65128b4622c802a00eaabe454811a46e8a7203c9ea237aac42400900a91b8e6e41f867102cc04e3028c022fe8bb680f8e22512404f0af817a4ff817a09b80b212593e60b4940a090804e4f091fa2819311125d3f205e42d302c817a0afad8245140b338c80b109bc2be22c9add02cc26e0908b5605e804e02c804644a91e64ac8db64a18b0a4ee93aa29ea38e4d684be40c903a20690ba3e582d233f8e1a2c38dce4cc94fa2e086724e842d344a8b568e390463ac82be22c802a00e964eb7a818204693a203c88be98d9e261519ea509bc2422d5817a0138e3244a92864eaa38e40c81da8cc9359090c17a01380b20af9192b608e3246a417b02c817a013941e464418b0638cc905ec2d22dead7605e88b20af82d212dac120139336062912a4e880f22a2800a2a691e609a88b20afac124e88b5e36daa9a4d69e768cc8ed695ca4624bd418b38b817b22c82be0b484b6b04817a130804e22993ca43791524fa80f2493a6ca18a877628f8a9a50493e222f9d7e9bc9e3e5ec8382090823619a826e3b58eaa484853a789a332085821204d8496062ad61136c93a7a444b702c802a00e811510ac24671c42d3539943a013919905ec2d22fe802a05e42d30138296abf92ee0b4912e1f484d90b4eafe4bb80110a0d1f650d8a3a363828105ec3f605e4283027829600a8bfa0b4404f027804612e828201382e30278296a4184c9013c8b20af809e0a0aafe42c804e36da48202c8c0a3008bfaa418012b4c8696401842a22282d50a0cdb602cad320ce40b312b84b68d380b20a082e24c244db38c938112dc37a0e480b110bc87200440b310b80b20af88b60118c0200e81ca47d84be28e8d2e363852d10bc02a013804600ea21612da34e02c853610b44b702c804e00a804600e826e885889d10bc02a0118bfa0a583f612e8cf221184d90ecc2960b4c3f6a15417b0a5804622784f209b84b502ccbfa02c817a00a83f664782d20a5842e0b8a34e12b8cf2211a11a82984d683742d30af8b8a02c82d210b82e222ca2e28d383920ec442766f862618891290ecc2be05e8296aa78a3e2a783b24bd931238f93190ecccf200487da10942d30e5ac5902ceabe0ec842e0b882d2593818267a8a3e011802a05f814a013803a02c85de4c48012442885e21c92cd177c09e4bd43b310b82e20b499ea28f804600a817e02788b28b8814a8d3a50633c84260ec8011109d3c247993324eea36a4d643b3593818267a8a3e21c866e1f3820e4e0903e47742e300a804e30281c60ab42d310b82be34882d225a83b222caab2380aabe0b8a7410ece506011802a05f809e8d3884633c804e1a4865a011804e00e802a88597ba0b5832a5db42d310b804600a817e22c809e0af8a2219e865a17885de16e8d222e2a34e00a804e0118c022fe803a33c82d288583b2333811e0e1a3da417800a8f4894248e43b322c802a22d880e10989990b4e34e01386922e288b200a88b61b18386203899a0ec82d29d682d65ee46c78e6a3561a7a385196d31238c92f510bc42e00a80462fe865a05e84b60a583f6132465b10b928605e84ae199442f011802a05f8b8a0af88b222d803a1969b0a047842e1b191f519bd10a1f3911910bc2be2e288b2011802a05f865a6c2aabe0278c0200ea34e10b804e22da216047866e1b1c2820de8b3637da61519bc03a00a811e0af88b601181ca28e8d8e361905ea789235196c09e8d39336210a431193c64e5f488066b6464f20b880260a4543373827a69845330e491d114ac17a14c4113132852a04444fb2998a5a72842570958b720a2ac3d096cd46354a3e1095c54249484fa1978c062fd866e54c828a300825a2dc90563658b720958afaabc45bf8a0843a7ad44fb09684f9150c5423e3969e1508f8e64799e5150c25a2dc828ab0f84fb095a94eabc449b3588d768fc425b36e802a0098c0e2dc828a009802aa33a8d636e825a1268022007853614c99d616684bd126c49a30343c70f1a1fe1be9671096c2960a2825a2db839636d878e13e80121f69a1513ec01268587d6a9a44171399f710f5c3d67b085127df43d714285067b3431b0c6850a1419ee50c6ded2144a0b5096cb7209642ef13ca7b613242a3955a90e1fb426f168859e593425b096ac35) (ReplayFast.packedGroup 6 0x857477700a99851dbc02a63e44e300a84e10c2c02a0c2475300aa5691d1c02a9a3474300a9d1d1cdc02a49b472300aa6e11c4c02ab40470300a94d11bec02a34c424f00a824d0a7c02a0a746d300aa3fd1b1c02a3bb46a300a8c0d014c02a014467f92789f519bd08a3f697c5198c512873a1621139ded196c50a1969e6e10d9e11196c46610ea259188c6221429d7a1199f2d188dd6e7ba844e7bd45fb1f598a90c6db160c6850a1449f010bbc09e0bb8295178c7421db9c01137c50a1449ef5109da2e1d0875e1da96d1106c77a688995d0f0ecf271295a50efc02a9a383690c6e2021419f51072c31a6c8417f05f803e1a5404b072804a0ef8a4e2989d390efc9ea072d5da0728a5e29995cd072d5da5728a8e748404b75388e229e9d25010e4020e695360a3403700a84823bb4027072804a10693ce01084de0ef91e20f0a4320ab884217885b238a93c60098e02366402701281ca0ee841a4f383c20ef91e2010a4320ab84de21085b238a93c648c837a2e2802600d90ae24c87a90f0c1ca01284264ed84de4cb92f24d586760f0918e23d8746091879e8164427072804a1068db64f343bf01281ca137841a4f392f201084264d5881e0c7932e19d85fa0ef8f721f043bf17e932e09e9356207834219d83be0ed83c22118dcea4b86b653a86e517ec3424cb935619d83be0ed83c208b85fa1b08846a4b45fb4d5881e0d0932e0ed83c221196f660844df072804a4d5804a072841a4f39bba4638dd64bc80420ef80260ee83c200d84de478829a1cd883e48c92ae448811638a8a1203b93c64eb85fa8e48db64e993b629ea67d17ec5fa0a544df0c7881e01281ca10693ce6ee8db601281ca46380424bc909e4ed441b3888041012ce32010c1ca137804210692f201291e2aaf918e4d591220c7826a8cc8ed23b58f6e95c82ba4e6a5c691493c61d393ad109cdb64ed441b137804a1068426188aabe45746231888e2e48346231888e26485462397191ea43b83be0ed923e91991f2281889e81191fd109c41a137804212585f6109862238985de4e3923eb60a6ca4d9936e2ae91124a3935d188c5f6aaf918643887ce0c78e2646fad8245990fa4674427106849617d84266ea85df1d887ce2154427137aabe6f4441b137841a389931d106c04a47284b648fad829b2a5062ae92fe4c0917a4be928e440404b0128026109404300a84de1fa81ca01280260108bfe1779356204881e4cb91e2106829ab218dd663187ad177c80220187fe1fd92a24768a1a4c944df4c381ca4ef937e132c7ce00443630b5836112dce2e02c44970ed83be67f44270af838263041cb072809e0a584261f58496004442710981ca132888613784b64df8e2a4e144df2ffa4669aa8dbd132c09e0a583be0ed84c912dc09e0a583be0ed84ca12d801202782960ef83b621f84de1a786aa85c8537139a1cd137c09e0a583b60f0922e4df83ca13784c7139a1b512dc09e0ef83b6420aa3e227442707284b61318426125937d131c09e0a58bb605e91d613184df444809e0a583be0ed80362278e2248b938e0f284ae461a68203b9dd1131c3be02782960ed83ba13984d6132a1f6858865615892a112dc4264e1849638a937d125cbfe920934e36f4427072809e0a583be0ed83c21f5842612584b686984de8a844b712581ca02782961f583b601280261ef97ba875888a1ac8012630a075125c1ca02782961f583be0ed804a00983c28a6a1761a886b28a9a04a22298c20044427072809e0a587d60ef83b60f0a856109a1762618bd9109c3be0ed84261efa192131a1d5109c3b60f0a8a9072c1ca02c8e2a4c38e1e920931d072d2ea02782960ef83b6072929a19584c9072d10202782960ef83b6010803614e848e180842647281ca06388167e79f927dc887e4349225109c09e0a583be0ed83e70df94fd0b4cf4a00a9c1600a8fb6421858e0b4a7fe0f9a68e027929d0f9cdb6a0f42d3163838d090e35e0a540b3090980e09b9bd60b49b8ab5d8b7a02c42d30b48242603826e6f593160e3c38e9aa802a0e38bca2c98bce0279c160d9900620e8f2a2a6a945090c3e60909b890f9c26e6f5839a10996ca0f9814a0cd442709ba1666f543e7557826e6f5839a9aa9bce4339b9e2f382a69209bde02780f23799bc22a69bb2aed88be75fa6d27b843b309aad063328ed621da655090c3b209b82410ecc26e6f583965b2955e6db8e266f78db66f3950264542d309baabe6f542bf0e0833109bc26e38c9b8909bc26e12b92d90a0c02a705426f09b980e00a9b6e0df809e0a593167058336121991e694426f5b2826e5579b6e162a74e3b5a572412991509bc34255796ca02788522eda7fe32787920769032b2a9bb20399f1219888a1090dbd691980b33899bdd013c02a0efa76500ec3e6023852d00ac03a013802a4e4932202c809e0a5817b1f5801102cc0b200ec04e00a803a05e944a38b93d100ac02a00e817a3878be500acc0a3008bfa80f93d600a80b100ec03a)) (q (ReplayFast.packedGroup 6 0x2f298c69fba6aa2c98b3a27797120c59cbe72683660da80f224189ae06087ea2838fe23fa8fe63e58eb2432894e0828e1a31f9ae5044cb462b480ea0af8046022814a08ba54a0e0908234f8112724939e4e58bb22f2a7ee2f38b267258a3e0d989ae060899a70b8323a0b99f69ac8ff623288c663494f2b11a8960c883262428d0a396906e33d411303a82be08b8382420a7ee0449caaaf5994d044c3822f28b260da80460d98bce28f8ada0af808a052a4664208a6670c8e0a6bc874216c98ce0444a672d18a6322f99f503ac0460528382919a54a420959a56b95962d698c69fba6aa518959e03a8ec9297c60e2024a576b6819670d4a2f10f9e05249c08e0208925277da9a726498b917ac325814567791978514dc56614da172142a2a914dc4d614d48172aa8d222058a3513fe6e67e5811913dc41a54244ef13b84f62629dd513dc4f613f9ddd13bde4a77b84ee7a049db0e6a7ed262c50a78e48171679ad118ec0aa18e96351ccc28a1e58dd62e28731106ce8e106421730b9929059c26a0a99ce218989de72999b2732821672e8166a448a9a2c7898a28ba706205830605d808214942172a280f21898cee05382163a98eaa3f2a57267289da4a4ac0673549df9148ebe73289de72e4a5337e8ea207698d23394a4724e806a30689c62a44a433b2959622f9599289d57e206951d27acd7219345eb1bc968d179c5e617a47e31bf879d071c1c61de43c327a87e20f049eb27a95a629f880d27aca7a29d95a91f8c9ea1f8acc62899cb51f8c7e250a95a927ac80e72cacc61f848130b783a11f8c7e27308a6656947e32a38a5e56747c30a29e5629487962e28cc254845e71bf85e51e3ce2e6e1467f38a80b1097c58e5ada57e1f89b762989485093d29695f40cf097824e1de80ce1e044432cf8b565b0417b01783d1010c0425c68e265da8e322038db65d6a6ca0a3817a58a96fe0c7880602c87ce19f873a596862a5ea81925d38aa22a6972e049973e49980f6110467f010971a389976a46c8e320a38db21a883525cb812659680f61d79e5905ec0425c68e322038382010971a389a4665da40435bf80422ed8179164c6961e34543aaf826d130c7da1f59c4109bc26e130880e38ca7fa36d9cd1130c80e09b8e32710a7fa00484c215087d66e24543710858a20485924f1824223b9cb606e98560c7827a2048dce2cf8ad29d3a1d23b58a3eace8fc2240854106ee3fa0abaaba21081ba1b445930de95aa61580e609e831e1649cb5130cb8a4f1828a7958db21f0426f00484ae027880e17e826d00ec4c200e417f130817d0a5c4c219f402b00a8295278ce5e0a5479b1e68295176c5da0a549bb5008295027c09e0a5499b130a725262c4c232e4987130aa8925ac4c28c449371309ac123de8160a548efb158295238c4c29ed48d7130969522dc4c242348b3130aad122bc4c23ca43071308305229e43a0a544b313084b11c8c7220a5488fb308295220c4c2adb4877130aa41215e94e0a54817130a86d1f9c4c29eb4667130a6d1197c4c268f4653130902d147c51e0a54523148829505cc1720a545171458295146c51a0a544ab12a829505ac16a0a543f713083f512ec4c2197438f13086650d5c6520a5434b13084b90aac73a99d428f010880e0a395aa5298e26352428f56a8e2657e8236aaf83423e9423736d8ec903acdc629088be2ec8ad20d1a4563f18fce9748ffe0aa9171010c80e433a166920838e01080ea5cb9d1a715977a65b40eb20380420e3934e859a48203a975a7579c7e5de998d03ac80e010838e0e68bce28fa16692088520a3976a3909442511826a03c90d6723a3323b58eda95c8eae4a480ea08b8236b0890720cf428f010838e205834a0a3826a37280b10a3c38e01088160d290ba0e68bca2ce8356371900291b88560e68bca2c7a166920809e26d828e1f983360cc881e0228e1a9c99dc50d2d8d2076839a2f38a3e8598b962e48bb20d2973e2a69a2a5d3434b0e68bce28f90ce859809e0a5826a03c834a1fa8896226873a46085f696981267688ec276e850669c4817010838e0e68bce28f8bca2ce8fae3ad88162ec885609a80f24a4a5a62b7a529215c0420e68bce859973e2a6974e62e9659205cff60e68bca2ce83579568ae9010c38e0e68bce2f28b3a433934e859a48251e95fa3b295c2371826a20595d2563831e20780423fd8c7a02c404307690ba0d58e1a0608cfe01048172b4826a3718a9a577958e2418fc23b5a3310e3c39a2f38a3e2f28b3a433934e859a48200980b20e394a658a98a6625986e371877209180f23368e6519ccc7a767867105ec09e0a5817a02c480f02c880e027829605e9c85203c0b273684ca72147f31fc8ede7a7452b14a8295200c4c2a1347ff6448e2264647fb517964203d96e91fbcab629147e73be97011f2c09e923464b94586490bbc09e0bba4ce00e402b00a8be91f0c02a41547bf00a8ba506dc02a06d47ab00a92c51e3c02a763478300a8f2d1dec02a) (ReplayFast.packedGroup 6 0x8599aa65a480f209a8a526ab8a9a9f844b70a59aa219f82826aa839aaaf90ce9aa96926a986660da9ab10a8c2966a8867eaaf90ce92089da5a49aa66af8de66ab429719f823612d428319f82a20a59aa218782826aa814e7c782360e342a30a59aa21f49a9d0a5c2826aa814e12c839a0cf822e14b85f6aaf90ce9aa96926a99ab222f85e50a0c4b20a09ab64208296149838e12c839a0a8467f6ad828320d802619f97ca121828119fc0260d0867e3ec8db65449ab22cf8baa49d969209a9a9e0c7881e09da1d26ab8a7a7519aa920dce326a847f321b80110b8c2e214b434f0c7834d1f1ca8a25441bf2d781bd1d0e94267f46eb00982810f8c0760f845ff0d2809d179ca723f7453f29389ed122c44a14f43cb20789d50ecc96a027434729388be0d181f607a916a91543273859df10b1d0024f690023f48ff663488be2ecac260779be908dce2608d83ca0b183260ec891656443b3389823620183ca0b183260ec811297195c642095d6578842a1d081822418b5e09a8ed23b68ee23db8fe69bf8cfe38490122e79562564876249685de1f39d6a55e85f61f1848a179442b73aad050ecd082575a5c6571ac2e3b290b655843270b182360f28806389a5c60c983b2b0b88c6743ad063b5a5727f09ba10ecce260b1a5c60c9908273d82360f2826a2019d06293ad0a92e8eb62c09b5a65c43270b182360f2880638990822d780f20c9842a74a819229683b110ad0820b18e260c983ca03c8236201ac2e0c588c6b418ed695c842a6ed43270f280f22d782c608d826a2018e2629c928e0ec81820c99bc61d8a5a63ad81da2459c750b1c2c60f28236201908236d8eca17fa50255345ff420a5c608d83cab6082c636d8eca17f8ad22018bb226b883636d8eca940954117fd5b657290b655442c79b28a3eb6083ca08d880697190820b18db60c585fe9409ba517fcb4a064ad0a0ec8eb603c9fc26e442c708d83ca20185fe1ba802636d80f22d78b7ab60826a36c86a253d873a0b18eb63ae81da32a891650c9c6d1baed829718db673ea5026e545ff9b28a3e08d83ca201a5c6aaf819292e914ab418b023b683b23f9a89634480261db8db21c88cdd0f2ce26aaf83ca51fa5c65cc90825d08a7208d88525c09a825d48aaa049965e1eb9a222ad9e650f2c236201a5c6044aabe2149082b60a6ca36d8a3e49983ca009876e36c8722075884a1ba946e17f9fed1bac98a7fd9fee7f596ee21c831e1f3abfa27496b90f2ed8208d8806aaf90820f29196438914a46745ff3b2946a22f94650f2d082aaf8236201ad821ba87da9718db649981122148db21b1876e1d485fe0f288ad1bad45a5ae914a5af45ff17d861e17f8d9a34794550f2c236971908236daabe5bb831e2de94f61cead8220187f221e82663e186ea2cd8f6a24887c613f848a592a44e0f28406999a1e122bcdb28e5a3b221295329138d9a876859a52b4237389a5c6044aabe42088ca08d944e5869f5e58bad8236d961e5889f0e2d088ae05399f522beabe04482364578e2658b960a971908236d92667c38852583876e1fd87ce36c8722212a39508dce2604488ae242823652a490b22b88ca3898112242894a62691feb60876e36c988a1c88a5e5f8494b9718112aaf8852420a05236e8db60ce9b32621983e604a4b21f387ae998490b23280f2389a5c60449082242894a8148db6621983e05387d275c494b18788ae2328e2604490826268316b60814e62290766018ea23ab87621f698d23e49b369bf490b971a31d22bcada2328e269718112aaf9082499890a22b80f2187894a2538a7222f814e41d8fde3aa822e5ec833a21b866679d494f42097fd252c90a0448e2623288ae03ca5c6aaf908228187da049978a913a329242c8ca389811224288af52a88ae03e9481242e5c64208ada49988ca2d78112aaf80f224297fe29c88be50c9002402a46e39b894a2c482c621b812679d490b23280f238981124208a0610a80266218eb6b608db21db98d261d87226a397dd232ce269718112aaf9082525961661791ea61cad8236d986261997fa2d28bb21d8824660b87f61f388ca36c876e7c5a6761c88ff62c597da42eab69232cbb2187887a9878f890d1cf460788345231c1820c948af420949a36d8eca58094891dfca7233247435fa95e252a81a254e44f3ab0ac02ae5a4c213c89e10c9caaaa868bc10c8c0f21df9a95044c3220448e2603a432342082be01183822f28b260d98182952a5d60cb8bce28f8b3a9fba6aa04480ea052822e91983260c887425758a6257847431d0974203c8586081886e97d4323420a54a0e0a4669fb8046052a6aa9758bca2c9836606083262b482be022899a2f38a3e2ce822e34f9cf657193ee4fd9d062ec89ae0c89c591d0d1723fd98d26fa97520dac0f275f43273b2975e743831672b9d49044d08202792aa22b40eb011814a0e0a46695280ea0449ca64209cba631a7ee9aa971e732925673541130448dc603a8046052a54a0e09082))) (q (q (ReplayFast.packedGroup 6 0x3e96c66f6826a9dc8ed695ca7ce644424f03e818e068809e14e8486009824d06fc18a068809e03e8486009ad5e05f818e92081be093dd46b2e84b207582e2b4dacca7e980e6221801213985027e741bf06280fa068a482b57817e063809e180a4d60098db60b481be09396c620b9b9a03c877d093c1a202780fa1108a4906fc1a202780fa6e49bae09396b9062c1a2062980a92081a2062980a433818a60281a25fe934e5dd80fa03d9812326818a60290825ff8a722309805062c1a20628792a3a418b06881be19582ee0628886582900ea3a42ef068818a632960906fc1a222488320bb418ba3a81a203ea4d632c81a23ed80fa027a4d6b5797fa05f860220281a206281be7e0848e0689f82a20865603e8a8624a82a6027812600285e616391b62a79dae186990d179c1a219580fa2a1809e2ebacaa053a57640c90461ce81da3ac88924d487eaa9198fd163db4e642904a68e882a3ad8b96ab1448f03e8a8624a82a65fb98020499776002933e2a797fd06fc1a203e809e05f824e05f81a202781be0df825fa3b88e2b3241bf5fb81be5dd418b068818a03e892a0a9809e3edad5e05f824e60081a2027ad5e05f80265fc848e36d84b275192666708126789418b03e81a2027818a163824e05f865620c825e226424f09a8602063824e9b0a635163c1a23eda8e9062c1a2062858e7e0a8e9163c18a24a82a6068809e38898120dfa8ee6dc98de0cb88e249c418ba3782a61e980fa2a181a2027818a05f8656228825f03e84860398e226dc9bb6233a331062c6022088189068c4861639b761339b860689b7e097802636d9d466e0a69a6de458f12181a26df825e0099ade3308aa62e09eae0218db6751ac7d068c48616396b61339b86068817e03e8a12640458f068817e03e848616397f606385e66de84ce6e1825e00982d20399d462129ac60759f65179c48609785e636d9b81179c4861339b8609781a205f80fa0098b3e16397f645b82d26d244cf12190826de825e2de81a203e8112b60a6ca94197f66bda5c66df8a3e5ad9b7609a89062d78f629b792623709281097c0fa1219b8e0979b861339b7e17997f6aafa5c65ad8de66dd44cf12181a217997f621284cd179c4860979b8612180e9133c1a205f84860979b8620b8aaa4209b7a03ea5329719b826dd92667938a728f4425f2ed9a15068c0fa12181a26e19082044aabe6de97f697196b66dd80f229c825e6df890644d9b5d097e5c6aaf8aaa348800a0a58a35068c48606897f603e8bb66858db66e0825e2369b7d097cb3e03e84860099d466dea38e40d8caaab594326dd41a316380fa2ed848600981a26858db66e08baa09784ce36c86a254c8da5133d0463ac903a95c84865ad8b5603e85f664080ee3249b4aae1a6be6df818231641a32ed9a1628f848616396b62d580fa36d9b829e7903a411a5723ac81a217d990232480ee6d28212060a6bd068c02636d84fe16381a20cea83e13341a3121858e06896b5149e2d667f41a328f848636d9b829e790463ac8baa03e81a29af9b4a68e9901068c14a03e8486060963264040fb03e948a04480fa5228486551809e009837e7e081a200c803e008a6a6074a8ee7518999068c48655180fa522837e16390065568db64c140fb121954603e953e37381a25569082971954e5528586276817e3e09551068c0fa00981a25538e225588db63b2a69a55285261219546009809e1d4a4d291385e667f87e6222887e43a9541179c48655180261d4a4d2179888a195a1020cd45e7121954614cc09e913834f027a2d646241a312195460099d46554954203e953e373834e4c1817e1db8db2195953236640fb12195460d0809e00985e6556860e5539d465509552b2ea2d6b4d817667f93061958532935817e07594b631c945a552848e06880fa760460f1219546179955a0d0860e51692764c1460f179955a1219546183954a9359305183c5e65568b562eb8a6a2ee9032076a33255045e71219546420a5c6553954a161a482276817e5589a765544587195a1660e6a48248088a1149cbf61b1448738c82a10b4c7960c242a308d848608d85866d4955a14982d260282a22148db66f29b6a21287c25b195026444587149817e08d82d260282a255680265f38dce3b48caa36d9bca6da834e36c88a66ef84e26eb8aa67ed45270a884b700984fd0b4c2a200982d212d84ff36c876e1c842d308d80120b4823616396c600982a236d9bca2d2817e55699126999b520a680ee1fc860e36c88a61a89bae00d9b9a499812620288be6ef9e623819c5d12dc236121c0120b4c7d26da42a308d9c050a5c0b613f42832d58b525b3417f544817e027828220d9ab50a0c17e0279aa20a0823602c428305f809e38b9aa105fc2965f29a9e19f828212c802604482be0e082a202c87020228626121817e0e3a8b90a8c67e42082965f29a9e0a08026163838205d816e5a4877a2f182d29c19aa66a887d216142970a880b218982966a8867e12d8ebe) (ReplayFast.packedGroup 6 0x195831a20f837616a851200983d60c9867e15980e609c853600d87ad056c30e17e81590c9c59e22c81c90c6c14e0d59082aaf89869a08656971817e07282ef08d8565072c4060bb850a1359e3105fc60e053c1caaaf80160728236072889e205859e16685a204490820d586569718126159817e0c6814e1b986750c6dcaa06498450b9dc922939c95072c89e1b8835619586220c681ca0b983390c6c59a0d5845219586e2188859616887020c68d920689e560c99a051c0c356004859e05f801607b81e61b9dd7a1429d6d1b8c4ce9af81a119fc85e00446777cc8e167d04663375865b2de8e0d030c08204981162ae8b7603046230e881c908fe26e8af9fe6b63a3c5068c23e19581a22fd8bfe1b187a1186c456851460f8b5835508fc65608f87a206845fb2938a7a26a8e2675445e7179a22210e9e2d179c46e10f9df5178c5e289e843a7a445e311b8a2d13fc4fe87c4513166859e0dd44cf167889d08fc3560fa8656068879e941801208f84cd13fe1561159de1133ccf221184928b58451126d0820044453114849a144850a7bf449b8b9a1d5068c0260d5849a91381a28b58535132c7da039449b19580e6132849a1d787661cf992d132c30a109449b178995e1d29921106c12615980090d8d176aa142a32a1acf509ec24669b42731ce8426106829a668423f90c85b20ab42338f193468ec41bb262801506bc39a22541a70d8a029067d0fe35f8499066c7fa5609daa64d418b0cd87020cc40eb02d8051005c18a00580ea38c88de0a884ca56240eb0628016237815a44880ea0b4818a03a9122066837a7caa43221081ae06e419b062956a03a95460059122237815a524957e09e882a37386769d38ed63d586e61ce830903ac18a005815a36d818a51895463b2824600595a62ea96a24028e6e0568db203a91221a88352159819e51895463b282460ad40eb06294625518eca09180165698baa44888de056873a36c8e0697296a25248ff63d380121a880ea13f957e28988a6566819a69f9569066c73a518829ab0f95961599d5503ad5461f5957d005c18a03a8bb60a38e2e066818a2ed80ea0a38e2e55180162dead762ed80ea0a38e2e06294920058db63b2957e2f8831e74d819f1da94c103ac2360629082566911e34f80163788bb6179a6ca9718db63908a3e2aa95963b28a4243590da5678b4250c99f62b48e963fd9002634a46e6faa6feb1e80a604c8e12344805a39381a609ca5d1005cbb606280ea0a38236005819baaf946103ac18a38b8e1e56b401706284ce08d818a03a949209a95ae371a5c65658772005892e3b240171dc818a03a949209a8b62371a5c65659082566911e179a532b0b8a3e567957e2f8890626b842a0c7a332067819a9578ed63b6823208f901a3f08fe6005a4de2b58a0a3218bf1062c5fa027818a920801218687921838db60398eca1f5945e56294be559824653b461b1f2861a0d3c34e67f461b1f2818a920801217e809e18380e619587d612c945e52f876a14d460f5b787d65638e2a562418b06286e217fc39a02783360cca2d620094fd062c18a027801217f848e56245ff004809e38895921f5956117ec09eaaf84ae1b8801203987d666945e71798bb638c9126027801244187d644545e745085fa4558b7a179ad7643c45e745085e644985fa455a5064398db63b29116b70910517ec5e63899125179d14292091560628e1e453458f16b8669161c58618a863273445876548636663450f3bc89f5141c01217ea7fd137ce2a602448f1f580e511fc39a00442d703986960b5445387d9f4a141a3a1012ca3e012a4460e14417532880e65e8a7e53543f710583f5110e37e114a26d105c096a2d43d7124a32d0b8dfa688f850a0b842ef77484e677b42e31059fa5093e3c67a0847e8df412f04bab2e020889d068c1a27aa418b0e6a6aa420809e1f2a166062889e06fc1be0cc418b062834d068c4de7cb8506873418b195825d03ec24e18b40e7068809e03e80e6b39ad3600785fe7b540e706880e603e809e0b8858623881890b8c1a202780fa072417f0f5850d03ec1a20e680e500fc03e0089f79039c2e203e80e6068809e0bb8442123817eb4d8012124c49213984d687d449385e850a8b3448f0b881a20278656121c03a67f44430bb82e2068844219599fe02381a2b39809d110c0fa039884d0bbc2e203e80e6068809e14b8656124817f05f97225fc88226d142e3068809e8b581a21f282e219591890b8c1a2097c4b2027424f188865a19841bf022a83e7de40fb06880fa7e0825e02740fb0df81a1039c1a23ed80e603e839a06840fb03980fa068809e06fa6aa12c98ce062c28206840fb0688586039c1be06281a203e8486093817e195883286b9a5a226873a1ff82e20398e225b396766ed42e303e81a2093817e06f87fe696818a5b19bda5de9b69093c1a206f818a027853a093925263384b2068824e0e4828353f809d093c0fa06381a2027860209382e20a08a4a4de42e3)) (q (ReplayFast.packedGroup 6 0x2f5a979050dfe601280767a0a1e601899fe050834a8c1845e0298eea3cd8d625a040a75e883da8f19d928ec4077012a306018a1e601d80a60f880a202fa26e10c86863bf8eea0e9807a67f81421269f790f8c0a601d80620128cfe8a540af2b9a37d029c04a33f8da201dc04a8c19fe633f80768ef81f22808d6628c95dd01dc062012a3067f9a1e601da26e02b84321a18efe3ba80a60e9c3da8ec89761d68125029c04a149806101dc06201e804a8c1a1e6826ab2e8f1892a25d8c1e118a9be8ec905201d8eea101a3f5012c0627f9a1e60299e8201e83a6146a2be3958f1e925a50e012a3be0f8858289ba09aacb8ae68f189768df8c1e8ec846a01da3f5160e9b6132c43610fa37e838a3c50f8c0122aea31d012c3a67f98062146a2be3958f26409857633a80a67a08a0274ba3c60128d3e0538d16a838c5289b404b0299e8201883a63579fe6280851a8af8e563c9902615d8cea33f8d16314a26e3bca7beaaf80490e9c0a67a0877e0c643031af9e6a93da085029c0de029423b38084c9029dfe6018a1e67a0805e02983a600581ee8efa12a0caa0860ac851a8af813a3958f1e3c8a49692b97a28f19d928ec88aa30a83da0f88e5a03d823a23442b30c681ab004839a84a40637f9a1e67cf918a227806206a82b27a0830284b80110c0cd9219a80a6077806604c859689b843a1d9a9b627f8f0a39f810624a8ac226d8fd50acd18a06a8d92227a1e6263a0fe0498756ae9877e89b82a6378866a02b8582314859a695a3a21a4a34a1b7840e3c18f6656ca37e79a84361e241ab227918a879a3c606a846a11b843e8df9e8289b877e165aa16a84866a31d80121c28aba0c041ab06aa3b28f18c4a8798c1e7cf889e46282b27a081de02989424dda5fe39c8e8294590221b9a9b6328a26e34f85960e342b38f18c4a8799f3e019889e46282b2165aa121df866a1dc80128df8aba2aa9a4a0c0c302049477f41e80111dccc1e0c6866a9788d3e3fb42b3879a3c67cf8066462a26ea6d8efe3ba870e97841ab8f181aa0ac9e8225d875f5a2a1291c3c31a1b9c5fe00442b37cf81de8798132462a12a222831a81a41ab879a3c63079f3e019a37e11a81aa7a081de02982b282186e60f781051b9e1e68df846a7cf806639d8eeab37a4f679a42b311a80661af82b24d8acdd0f7c92a2bd41ab8dfa1e60218976acba26e0f786be055caf682140637f99f3e33fa3be0798a020189e82055a3c635b8a468ec81aa8df846a119ca3253341ab021ab1a28c94ce577843e053a26e635897eacb41570189e827f99f3e8ef81e6280806604ca0fe89b80ae16081aa3a68e8a119a3b22718155119c6e2a5540637f9a3be2809f3e079813233f87728f1846630c806224a86e6126a59689b843a1d744677f99f3e8ef81e68ec89fa50889c691195c9018e3be30c8062119843a8dfa26e1658c62a93aa0a2cc870e00686e22568b7d018dfe62808cfe1d7a26e1658a1601847733078c4a355846e25190591dbcbd2004476702b85823a7475f02b8582555474b0caa0851cfc0421d880b11c0c55294986420038cfa3ce46e791e86e394c801119de26e1549f8a58d4657111847a188e26e3e6a3c5104c41286745f317c9fad163cd8e16342cb313a0da32840fb462888a8a480f903ac07a04f80e9098c2620b2809a4694097025a1c9183c9e60248881007c5fe183834a0078142b39831a462460f17f860eb4d831a67f460f14b85fe0c645fb22788020ce42932128291178c2921a342eb0baa97d136c4da7a3a3d2250a3d9136c4da7a289468f544db24f84d9164e3068f18d5a8f345137c680ee7c8450b3439afa2069c3d00cc032ab3a8c69a944ff1fd977d13ecd8a19a44d71738775132c14e2f744bb4af971502cc0e602c44533158d29104c41281986c286c44131ab86aa80d41a706980b1101c5f60dac52646243576c0881a711432f3518d52882431b12e814e7da41cb1598e261fb416734fa7fa3878166aaf90bd059cd3e9fe8e1e0a9831a38b9cba3af8f9e00580f2072985a05999b22239cc9072cebe0af80460e0832e3bc816e0d281c90c6ce2e34fa7fa38782a6005831a61683829aaa7127358f9e0cb83690c6c4062e88d3e9fe8e1e0d59cca9148f9e03c8b5e09a9c46207a3323b48ed63dba5729a58319101cd3e9fe8e1e0d59cca9148f9e09a89b61019c468cc8ed23b5aada95c9cd64a4822e34fa7fa8148339101c31e711435729f826a06483ca71143273bc8ebeb228855072c802072431b3878e2e6e343138b19e22250a2c909cc63200541b717884fd068df4e7d18d427d2417f13e9cc62a29c95014c1b6ad68051053c14e0d588029d78339023c08e266414f06883560c6827205f8312101814e01e86560c99e566ee8796375893200b80321048591101c7f253f82f614d43130c6835600486560c484ca0c9c012123aa690c4c272068828a0538b8a1e58fba0ca831109cc14e195831a09c83560e8860e53f4273068814e0d5829a) (ReplayFast.packedGroup 6 0x218015038c01a84a847e0c685227cf813633a8022038a26e314856a5c9979e7f98f1e02d92e2943967a8e884021b5a37d038c01a00483967f74087006a12a11f831a1489f3e02881de89b9fe616a8b8e021835a07540c71f28019028c02200685223fc81367cf4023008a12901ac152057806a26da96e8ec40230089fe603881421df831a00680a67cf85168af80c68ef812e05380a1031ce563c88e9204c8a0207981520009371028c0e2050877e0c680227f9801a145a2be3958f1e94385760298cfe05580a202fa26e314840e1b280c61a9a3c61e78441031eabe04380c5055e2920ce412f1df866a36480128f18aba04b968a1104143038801a050815605885168af416300680e20089fe605081567a09f3e3958f223a492b5055c31a11f83b20fd8c3609341430ac8521038c01aaf9a30600680e27a081428df84769d6a3c5050c01a0389e820fc801a0089fe68c19f3e07880e27a0aaca33f8c368f18592a16a26e02f810b59ea129038c0227f9a3067cf81e214b801a11c847a111a37e8f1a26e30d8c6232983ea8e88b32008809e0dd8cbd008c01a02b9e8204280228c1865614b402300680ae7a0810a0388ece89b844e8df801a0ec831a7a08ece89b80aa01b9f3e008853a16785b28afa3a233a81361278f1e943840e1b286de8d2a8b287240230068c367a08ece89b80aa7cf805a050a2be33a813615a854e008414324d8515008cc36aeaa0863b3a26e0ea814287280221a541438afa34a8a8821a12992a6b5840e302b9e82006810a7cf805a8f1824e115a26e16a83ee2c69c4e17aa2be2fda3a28d2a2a20eb8cea04dabaa15c951a12992a682180e23948f1d042c10a8c1870e148410b11e80ff690a3c502bc01a020ab72aaf8011029c77e018c31a148404b17098d5006e1e6012806200680a67a080b602b918a227877e051859e02181d102be0168f1843e11a80ae89b40a711b845e10e8141006c04a018801a67f918a84a80a67a0a2d602d810a172a3a203fa26e314a3068798ef24aea3b230a83da3b98ef694590223dda37e0bd829624a898ea6fa3c5029c0fe89b801a0da80a5042c04a006a99e67f40ff012801a89599fd029c01a462a306018a1e658da4fa029401b0128162227806e197801901bcc5231280fd006c1627cf8156018804a879801a8f18d923b3872689ba37e01b8efe3baa9820f686be8ec98da821406f8df804a042a1e5006c06e7a0a1e65e88ef64088c1e012816222781460558062004822234f8aaa4208aba32881d2250801a990a3b1088c09e0558669058c15601b9e82018804a879816202780a61468ee68af864a89b8c12021c08619a41631b9838e00490822aa88b5055c04a16ca28d01dc9e6024899901bc04a01ba37e032807602c40872aa801101dc77e01280b60188d3e01da3c680584ce19a407733f816101bc77e018804a87995ba0c6a08601b807634f866a16a859e89ba2be227864a8388ee6978a3c501de1e601295ba821806e1df831a018875e24a898e8f18c1e312950d018c04a8798cfe8ef80627a080b601d82220bf877e56e81560c6a0868f18d6e01b8c1e312a5e23bd9022328892a24e811e021a3b10bfc04a0189e8201d918a8bb9f6d088e1e6088a30667f846210c8621088e1e656e81568f1843e89b83ba16aaa261bc8736a67889d055c0b62648156227807a4d0876d055c0b6051859e5ebabbe004a4520bf812501dc04a879a37e01d845a11a8436050e30603fe3c63b3a26d01dc04a0189e828dfa1e603fa08601b81420518156088834a01d42230189e820128f9a89ba1e63b9a51696f9b39055c04a0189e828df80ca33f8155050e1e603fa08601b804a0189e828df80ca33f8142055cd6e02c414367f877e0508ee60c6807503fe37e01280627a080b6879807e03fa3c60558ee608899fe1df811e0c6898288c42230189e8201280ca8ef82228c18d6602c42231df859e0398669055c0fe8f180627a0804a8df80ca8efa1e694581423e6a26e96fa3a217280b20398d668c1877e19a414392fa516012a2be67f877e3b3a26e0c6a48903fc04a0189e828df80ca8ef8d5602c40cb02da1e679a86be009a08601f822201380ea22740778dfa1e60f6a5e20f4a3b28f186be2608155018c04a87980de01780628c1807603f8ece032a26e8df862e05083020f44143879804a3b9a516042e5be15e40ff8ef8cfe8f18d6e3079515032c076018a3068ef804a8798cfe3b3a26e03280fe8af40cb10e809e01780ca0a9a98d03fc51a051859e9e9804600440cb15aa9d63c28e7e33a80aa04280fe2968a8a568407701882b28c140638efa1e633f85f60808d66117806236794d9018c06201285f667f8076235a26d01dc5f6462a1e6117a3be080805e18e892a24fa3b230c80921b888f9018c5f646299fe879845e8ef8d66080804a19da3be08085c252c855a8e880ca84a404b8799fe6018804a8c199fe15780767a0845e050a3be2808d668b596823ce8f32925901e)))) (q (q (q (ReplayFast.packedGroup 6 0xed4fe14a40231a786b6131a16d006c01a54aa075006c01a80c86ae86a401b1b0a87d001c7a219b4003005801200680068c180028f3aabe0089fe607a81e27a0a12a7cf807a2ef832a00e8d3e3619082971a3c613c866649a811a8ec80be02e8c1a89b924a1528de237a886a377a37e1c1a3a100ec03a0089fe684a801a2efaabe001a3060789f3e07a9e8201e801a000a3ce34a84523118c6e319a3c689b80ba391844a35f811a3c3892a25d90228ec8c1a328403b001a3060089fe607a9e82aafa4520494023008838284a402300680028f38a22001a5ee85a99fe14b813e84a8bbe6cb8c668188d29006c0068c1a3be07f81f20809f3e7f99e82004aabe7db400706a80028f3804a7f9801a7a0803a001a3c5006c0028f3804a7f985ba0069f3e07ea1428ef40070129fe6000a3ce852804a7f980b6001a26e3138022000a3ce16e831a0069f3e84a92e2016a1e62278066307a5e25068ef6408866a34f8ca2004892a0e28125016c08204582fa2f08011008c0028f3804a7f985ba0069f3e001a26e008866a8798d8e362849a8efa3c600486e207e84423109e8284a82f6030404b0069f3e07981de8ef9e824ca80028f38d8e22785a219a401b84a801a7a0804a0c6800689ba37e11380aa000a3ce845a2be148a1e6016a3c60179fe64b8a3a215886d60ff8efe3ba817a1af8749017dffe07ba3b2764a3bd012c0028f3804a3628c5608e8669012c01a7a08062879805e84a80028f3a1168af800689ba3c6115805a01a803e012832a34fa0860e3853a4108efe3baacde1ac86968d2406b0069e82001a26e000a3ce26d849a0e3830614e9fe608c81ee279a3bd016c4565e88ee69459066410857e7f9404b001a26e0069e82115a12a000a3ce845a2be012a3be363805a5e88ee63bd90664089fe659a892a5e9405b000a3ce84a801a7a0804a8ef8d8e001a26e0e3830614e9fe674c892a03c8ace013eabe010404b000a3ce845a2be001a26e07b89467f992e28e885624108f0e408966a879808e148401b84a8006000a3ce0068d3e3628012420804a9719689012c0a68f1a37e37aa3c6110a37e89b8c4e01e80028f3a1168afa1e6307823e4b8899a013a3a1006e12a001a26e0c68012000a3ce845a2be148801a012a5c25a2404b87980028f3a37e016a3a2219804a1b59fe600e80ca1e1a3c5016c0028f385b619a404f8dfa1e6158804a1b59fe610080caa71404b879a37e10d8302973403b16e84f9008c0028f3843e19a8d8a8f1401b148a1e6000a3ce845a2be363801a7f98022049875a8ec84ca7ff402326389768f1a0028ec401b02d85ba288a8c5001c1aa0018002163a3cd001c0028f3910e7a08c6e8ef81ee2c69fe5000c006005a306000803a8ef801a33f81fe07c820218789267cf9fe67a0a12a04f808e02d88760128d9e0f0867a0e081ce9c1400700080c60c6400300ea3be008801a0019f3e013800207f81fa8c19e8284a851601b808202d967a4b8a2beadc811e8dfa3a233a81362e182da15c849e2e38f1e89ba50ea734003013801a0169e82020800289b806a7f7ab2e8c18b1a2e185aa1a6ab99000c01a0169e82020804e0019f3e00ea3be0088002145a2beadc856a19294b23a1815e053867a26d8415000c0067cf803a8ef80228c18d6615486423ce8f369438e8a1a18002598405b0019f3e00ea3be008801a016808689b80a28c18d6618e870224a893e26da4c28ec40a30068516028a2bd021c04e008806a8c185aa2c694b231d8d1200e802233f8a2a533406b013800600885f614b98ee17094b2156a3a20d7a129013c0067cf803a8ef802233f9fe628081e6119400700ea3be008801a148851e8c1a2be35980067f981f2a69400700180ae7a0400700685228c1851e8af854600ea3be3598022080a4ca19080060038f3a39e810625180fd00ec01a00e9e82021a30600581f6af99f3d00ec1aa00e404b02780820ed80ea04f808eab7acc6a62a94620e837e0ef403b013a26e00e80b6021a306012a2be1518cea14b801a020802233fa09e805892a25da3c6164a3b230682ca12289b6023404f00683b6021804a14b803a03a80b6020a3060089fdeacb8ae62e1827e259a37eaf898d62cd85d61c7a3a28a8886264c403b021804a8af801a020a3060089fe604e803a89bab2e035892a25da3c68ec8c1aa6f904e92faaca59f403b7f9a2be33a80220068c5200e9725012c0868c1802200680e21479f3e012a26e314810e0139fe686281e204c8efe3a28069013c0b6042404b006851e7cf8082021a3060088cfe02f9fdeacb80d62e1892a25da3c6164a3b2306a9be4088f3e5a19fe6013827e012410f00680e21479f3e021a3060438efe3a2812e7f981e204c806904bc08600680e2043a5163cca306154a37e020802233f80b6458a3a2218863ea8e8591043e306314a37e0088f76a6da3a24589fe5038eaca006408784a801a021851611f8319021c0868af406b01a8019021e12a0048bbe0389e82) (ReplayFast.packedGroup 6 0x89b81055c02221241530088841050c0226b6413f008985904ec0226144137008985504cc022606412f008984d048c02260a411f00897f5046c02258441170089ce1043c022737410b0089cd1041c02271041030089bf903fe5c6040814e03e908293080fd040c0fa2aa8da903fc08e2aaaabe2ca812603540fb9718c362aaa6caa568cd103ac14e73940e33468b21035c02221289ea136403b00e8a31034c52a14689f1032c08e03d8015030c0220bb40bf0218db602f833aa0f84be04040bf009830a3808df60cd82ea0ce40bb0dc84d612f40ab2f1808d028de9279f87b678b409f0088165023c08e38b80e2027808e3899d1a91980a1027c09e02f808e02c8636552409f023809e02a80a1027c09e032808e03080ba08d8db63d740cb02380ca02f808e18d801502fc08e02f808e034809e035986d034c08e03880d2023800a38b80c617780b1038c08e035c23602840d338b9c55032c0a2031c23601340c302380ba02782363c540bf0e080a102ec0a202340ab02382360e08e2e61b409f38b808f008808e72680aa0278db626c408f0089b76008939a02a809e00289b256580ae0219aee023a67e5c140af00882a27519175023c02202a809e26c800a02b939a0b480a66fc808e209959502bc02270b802202a800a6109596027939a26c881e36d9c9a47ba99a0239d46724909a0219aed02ac022565802202f80ae72480ba023aabe5c180aa610826a0b980c26bb808602e80ae02f8b7a69e40c3064a772344a4c502fc02202b80ba023aabe5c180aa610826a72995960b998b23ada7ce65140bb008aabe5c180aa610826a5659c2e0c7a3322078ed23b58f6e95c80be72880ba36d9c9a2d29b76785a69502fc022aaf970602a984209aad822aa9ca62f08dc62c784e902ec0223e740af00880ae4209ca20088a9a9b2816502bc02256580aa610808e064908205faabe5c19ca209a83ca70b40abb5e8022044816672840a70ab933aaae81b21b440a338c809f714802272780121f39b99023c022725808e73f823638b9d01023c02238c9c95021c4b6913814e46284b60538525020c0220e8976d01bc0261b1406b17199fd016c05a1aa86c210fa9363f6a01d016e08e1aa86c282f8fda801404b008879d00fe08267f400b008a7fa002806e00988ee2158db61438af6026ad6a00d400b002803e38b880d00fce32002c02200fa7fa36d9406008800a9fe8b8200f806a0098db21a88cb60d48912016ab3a9e7903632a917e22e8ac6265403f008800a4ef9cb29fe808200f837a5c5804a36c8266021403f0088082002a7fa4ef803e0cc8336022824236c8746021c4821a840830089852020971609a800a9fe9cb2012c0224ef8db236d9cce01286a22ec82aa0d44083008800a9fe8b824ef804a36c86a20208cb60d4891201682f62b1a8d9020c02236c86a232d83522449e562e6884633c868e006abe60cf407b00898524259715002cace70880229fe806e01280d201e83860208c2e3338c5e0098752021a4f63808dfe002a82a008a95e93f808e109a25210ea1c5023c2ce09482421be400b00880d29fe8faa1cb829a0a4800a2374087104868e1048e0237f871617840830099c220f18db236d8752020833a05c8d05020c56e048407b008807a034804a9fe801223783862b38082708866a169800a90c9e5633c868e8d586aa87b408300880269fe86c6008807a034804a9fe8c6e020808609b82728c68d528c5408700888de0348012049800a1f8839e17a860a8b7a30e79087b2066408300891c6049a4fe1448e32159407b30ba595002c0220498186106800a0108e3e144406f008801201b87da012406f008803f00f804901ac0220db405b008804a00f8db6016403f008803e004405b0088df60098e0224380361bd805a05c816a1c6802a1e089a22118cf2018d32aa148019016c90e016adf60b7833d016c90e0ce821e098403f01884c1008c03e02780228b5a12d00fc03e1f2809e67f888a53f403f008839a1f28282097abae16681ad00ec1469e9402f7fe8d527fc40231f2834e1f280120088f4a0168026027833a8b5833200e803e22288860b5849214185026778db21d487bd008c09e00b80220cda2d600e850636d84ae06f4023027814e01a88e2039805a004a4f6008853621f86ea140849101ac14e02784b2227402f0ca889e0e4809e00b8349016c09e01a805a0d2a2d60cd833a0e4802fa0f8db600b405b02787ca0f9809e1f2889e23a87ca017809e004889e01a8332222888600f85360b583d61a5805a06984de207999d01ac09e14c848500bc09e12c834a8b58652053802e0cd833a1f280fa95e4067353880613f40631f58e2a70f405f14a99fe00e8319012c0b238a878e02c403b17f802614a889e67f801200e8886222837e0ca83d614d804a14186c63748db201680b21378e2aad987beae3405b1ae86b680e84e6808404b14a99fe00e888a14d88860f5837e0e4802605380e675197c2075876a06e82e1)) (q (ReplayFast.packedGroup 6 0xb6824a1b481c237180ea04e82b20c78e1a53c8cfe07b8d96014891e0558a3a0b5a01266a81b503ac18a02981c61fa81eeac782f902ec2a202e80cb00288a61c48c2e7f486a236fa2e231882d670881ca04981620dd9e663648e6902ec00a0b6801622982fe0438bae0a880ea0ce816a05c80ca05387223668dba30f8d220e295ee08c8b3e02e827604f40cb052800a00580e622982fe0438bae0a882fa0d5814636e838a0b58b3e99f80ca527839204f80a60c6414705c816a05282a2043800a22982fe1a88dbe05185f60b580ca04f9c0e78081b9051c2a2043800a3668daa3468c6a3198abe08ca58e468874604f40eb0028016039810e22982fe08ba56e98f838a8b881bab2a903a95c9a6e0b540cb0528016063860a4b540c329e8bae185407706c81fa1a281cd01cc35a0d440030a48001015cdb6027403f268808d000c0ca01c8146b51800201d8056023803e03aac3901dec8e05140030328146b518072005800201d89e618385f207a80c1051c52603240eb2ab801101cc36a032ad46b238071032c016181852e01fc1460d2400301f8002134a2d678740c300084ee134ac3a78740972ac808d01fc62601f801202580c23af808e03c804d030c986266aabe02280420af80f2a68a452023409701f801207a862618780721559fda7f88bbe250808e3afab0a268824e0808902aaf8382010813644d810501fc1ea18780721268986004803a2aeaabe044808e814a9a203c80ea7f688be078405b76ea126250a11d015de3a765a301012e5c60304007004800a03987da012801605387ce009800ea7780be148851a017800605480121f6800a1f3800e02f8db61fc82d200a8e325be80367189c7a03b8055001c006002801203987da01287ce00380be0098db61468522017832a053867e1fc801a05c816a1a38e320a7873200d9c6271e96fa066805744f808d012c01200280e61f687ce00380861e6400f3898e327224007004800a03987da34f867e1fc842e001800e0128335003c01200280e61f687ce001800e015867e0168286148833d016c00a00480e61f3800e0018056a77867e016807e0329dbe1bb9db21aaa702768407f002801203987da016800e0098cc22e0a70202f8db636c851a022805eb1fab161a8405b0038006004800a03987ce015879636d8729015cdd61fc800a934808ea77801603d9db60498d0601f8f01003c336001801200280e61f387da34f867e1fc842e0128522146976e003a13a82d86ee1aaa10d003c14e1b280e634f81620a2805a33882860b382f200380963648d8a01586fe1c186ee0ab9da282b821608e895a82a42af1aa8c2676ca0be491a111015ddbe829a13e0158c26491a0c90a1e8721bba0a61b0a019025e0b284d86aa1bba109016e0de82486ee1aaa0d1003cc161b2a42a418906a945a4be92584a2003805a02597a282986fe823409776986fe76f405b102a44210f9da1012c6ca83aa0f21bb86fe839a0ba1ab86aa802a096025851e4caa0f6833a0fa76b8ce23058e4a1024007002867e1fc842e001a0ea83c82ae0218151001c006004800a03987da148a7020cf4007004800a03987ce19f842e0a1814e001804aa77866e380805a054a0a50a1e0961b086aa8028fda839404b039866e00183ce01280862e2841e10882863748b3508ecc222708fa21a04073267807202340ff0e680b103ecb7602340eb08e80f206f403b00e80d7971808d00ec92a8c780fa205811203f808eb0b8aaa420803a49980d500ec03a03e881603a8d8a1d040ff00eac2e03a8aaa420890e2ddac12ab889a6024918900ec0fa2058aaa044803903ecaaa94c80ea2278aaa42080fa49a809224396d5030eabe03040fb2aa8bc22c79a4eb04808e03a99fe05380d63628a2903ac112aaf80fe03e8aaa420a53203aa452310ab0e023a706035402300883610e6c022130400700880050e5c022142439300884b90e3c022161415b0088159072c022072435700883550e2c0226a443870088a550dfc022159437700884f50dbc022204435b0088d710d4c022193434f00891ed0c6c02248a430f0088cf1019c022019430b0088d790c1c02237c43030088d250bfc0220c342fb008aa2d0bdc0227bc42ef0089af50bac02268642e70089eb90b8c0227e342df00897450b6c022a9a42d70089a050b3c0229a7405700880550b2c0226c142b3008abe90abc0221e842ab00893c50a8c0224f3429700893bd0a4c0220c64283008866909fc0220e3427300883a109bc02265242670089ca9098c0226de425f0089845094c02272e424f0089cb508fc02272c423b008959908cc02273242230089cbd086c0226df42030089cc507fc0225c341fb008994d07dc02270d41f3008984907bc02273041e70089c39078c0225c441d70089ccd074c02265641cf008978106fc0225c241bb008971d06cc02259141af0089c4506ac02264c41a70089b5d061c0226f8417f0089c3105ec0225b941670089c3d058c0221eb415f) (ReplayFast.packedGroup 6 0x7a6409b94489ba1b39189025c14e000408b0218001017de72250a39500cc0e600c9b260078ef227d80e20078ef20ce801e3bc805e00983de026808202580ca033828212a859e16685961dd808a03686d1022c2720cd405f6c9805d00ec03a000407f067805101ecdaa00040533668001010c04200540470138005010c0060138006014a6ca01f802a014804605f804222f8db60794043010807a061805237581aa2de807e00a803a000808a048826a2d787c63ef8e6e92d81a5022df620a68a1d01fca3e014804206a80ee07d807e02180020b78632b74ad7a048407f07d80522de804601e8186375804227281123d88121011c04206a80ee001908200086320078ef2011812209a807e0208a9a29481f501fc0069b28051013c2360134023008800101ec07a01f8112001407f01f81221b2830e001807e01e8042420803a00580d605f81f6064842901fc02201ec04e01e8052041812101ec006005800238b80529b280420d086ca0c380ba36d817e079807a07d802a03c9966069407b0648b069beacbd014c00601481ae01e809e000407b010811200e80d604881f63798015014c006027823600040430188041013ce2e000404300180420318179010ce2e05e401b3bc86d9000c006013800200680520e082be011ad76693ad7a9aa822e0528b2603e8a3e0d980f206082060c88ea63aa9d5e32aa57245c9bf6750858a23b8a1a01f827e70a4003001800209380520af822eaaf80420e080b2006808a03cad7a9aa811601e810a0288b120b0408b03e8bc9000c05201182be022aabe0e082aa23b816e03f877a00080b691280a9041ed7a00140a329c80a1040cb420b140eb2ec8345039c01e17640370248035038c01e19140d324a88f1023c97202340cf25d808d032c95602340c332d808d02bc96e02340a7244808d028cb5e19c4053014801b006828d014c062014804209a80a6028800604182f60c7aa463b48f6e02b8db604280ba093abf2080a45202382ba02c40bb007832502bc05201080a204580a609aa7ce07440a73ad81da029854201040a7028805204182f6a9140a30148006aaf80420bd80a201480062ed828eaaf80422458ed695c80a636d80b27f0838e17740a70148006aaf80422ed828e02c85de18a9999028ce267238db671fa50202c40530148db6625813638c828e150804260e82f602c87621f3979209e862a62f40872ae808d020caae023407b1cf8309018eabe00140536298e2604d401f007800500dc9e623f40339b2800500acaa2023402308d8005006cbb6001401317d814e0bb8211003e5725eca70e0ad400b8d49e52250a359001c00e002801600980e6021800636d801202f814a36c8ef205a81721a8871a3748cae00887de00680ae0d3803200a878238180362e281260df879a93f8abe36380e228e895e0d7908900dc4be00980161dd818218585f623d402b00c800e00280e636c80261a88dd200a8b363818b8a0204033003800a039808600480be36c80261a88db63bc871a32b801a2468c6a04a402b00380120028db200986a237480be05c8db62c98b2e53d836e0ccadf6b44401b05c816a0098b82120ab1600a8746089a8524ca815236b8019008c00e002801236c80261a88cae02f8db63bc871a02180e60e5802205580322e08482ac5802a089806100cc00a003808600480220558de234f800639090da40a802636d81d60e580be3bc823e05a8db212f86a232b871a052801602382e2682a3d68b18c1690a4023001800a003802636d81d600480be3bc823e36c86a232b817205a814a005874600d808e0b880222d0943267d900207b8eae1ea891a0298d9a28e837e17d9dfd004c00a03980121f5800e36d8006021801612c816607985fa03987d605086022cf814a00c817e030a69a06083869c8808d00cc05e05dace5003c032004800a003848e0b6400f00c80121f4800d00cc00600c8a3e00280522fd8c2e30e8c3e36a8d96005814e0348d3a008a7224b29dea0dc80b62e1a682227405328f800a22982fe005815a29e82961384033001801602e8052032800a02e805201e86a20b680323888dc622982fe1c882ea03381ee34680a236640cf26b8d12ada81969ba40a30b582ea01482da00284e2346891a2a98a3a02392e2a6780f632683fa02895ea0408126095838901ec00a0b680ba014803238888a60bf8c2e36e8c3e0e28ad22ec807a0e4837a04e82b20c7853e07b80ce0ba8742063a76a17d8ed2afe8caa40589beb1040cf053ac4d01ec00a22982fe36e838a03985ee0b54053388829500cc0ca002833293d82420b680321a8872212f805205590e9014c33206281523768dbe2bc80cd00cc33208b833605280ba00282da22982fe36e80e60e28bb22d18aea3fd900232a8f4e42e8eae40d80520e49006b2a821e01e8366371818a06087ea386885a33f8102366803217dadea65a8209014c00a36e838a0cc822e22982fe2ec80ba2d18aea3fd90ba2b48c3e2fd83360228242))) (q (ReplayFast.packedGroup 5 0x3ac8012184404f00c825e005812e2ec88be0408ae1012c00a023403700c8006000802e241801600880362d7826a49f8aee379873a31f80420c791362da8252370865900dc032008802e0018002aaf801606f9a82010402f0028006000aabe00e802e02380420ce831e0b2802208b81fe2d78306957402f001808600e8049002c006021803a00b8036002804b00881f100dc03200b800600e8022099400b001800200b800a0ca804aab0aabe00e80420b2802207f82223c6aa4500bc00a0ca8006000804aab0814aaaf8016296802e064804e00dac1603c8fea3b88eb208380ea0788a96010404f00c801600b81920018002296814aaaf82e6b428ea24a2804e06f402f00c814a0018002021802e015802209740572d080162968a6100bc02200b404b00c86cd00bc02e002832a0018002021812e007a532026aac100dec16988a41500bc006000aabe005800a007966614880960ca8086055807200b80367669de21b080b100dc006aaf80f603c804e06c402f0129e71002c006000aabe2f3a6aa00780a2002802e01a9666016402f001a4669aa98ce1d08dbe30b802d002c006919a6aaa04800a007805e00bc07e01584960018002aaf9666007a4669aa8bce1a898ce05888f600b88e600d405f09084be23d400b00180029aa801e0288bceaaf808601a851a0259666055807201083320c487ba93d800900dc07a17485ce12a80960178612125801605c851e1dd8066001808aaaf966600d80b60ca8db20dd80b287086c281b407b025801a0208c3201e4083025849602040030358001004c012000404b0128001023c0be00040870448001020d532000406b3648001017cd860004057347800100dc05e8e7402f16b8069006c0ba0068006021800200a808e033a51200b80360208092169859608a80aa0158d6a7af846e88440578f980568b440ab3858259024ddf23548d4616f832d020c03616b85b6168969a06d80aa015c7b60104037000819e67f897a417402f00680060218002020a51200b8056462402f02e800600680aeb5d8086000801602380ce9448036024889e167859a019802d024c01a00180860008082015c092015ac7d00dc0ba168801a001802a944889e021800234a8bf6015803502ec00600680aeb5d8086000808e031815601c825a02e40c70068006021802a34d40bb8f98d6a8fa40b783c9dbe07a9f6502ac5e6774861a85f401b30e83de0ce809200640a30248ef2034402f068802e09681de) (ReplayFast.packedGroup 4 0x1180620048002003800636d81e29b280320058ad20e0811a010831e2ec853e07f802a00881b1000c0060038042004a6ca36d8032005838200d8bb2002811e091801a00a8002019827a2738eb9006c01209180f29bc8052659873a31f866204c400300480320e0800a047a6ca36d8036005802e07c804e0008eb663490ba62ba4d9000c2a609e8001002e6ca007801a36d80360098b7a005826a8cc8ed23b5805632aa57200e802a002821a037896100ed432004403700c80160e0812e0c0815e09aa3320c78ed23b580563dba57208882ba00a4033001a46600340130058012001ad7a00340130118062004803e00e803609a803203b805a2588049016c04601880123ad81da8cc804100fcdb60034023008addd002c00a00f80a601b400301d8001015c74e0004053a088001013cd02000403300c826d012c032098403b00c831500dc032097402f29f8001008cc96000401300c81bd003c09e000400b30b80c21a8400300880320018002aaf8036021811a2d7801603c825e00b8a5a00e804a04f804e2d9800a9898c7e37a800e3f88eaa9bf801233f8051002c006021800200b8036aaf811a00580f2296800a00e8fbe))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z462:=zu 9 0 [8,11,25] (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z473:=zu 9 0 [11,1,25] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1366:=zu 26 0 [27,30,10] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2643:=zu 51 0 [49,59,19] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3512:=zb 19 3 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3536:=zb 22 0 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3604:=zb 29 5 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3660:=zb 35 5 (by decide)
  have Z3670:=zb 36 5 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3679:=zb 37 5 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3690:=zb 39 1 (by decide)
  have Z3691:=zb 39 2 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  intro h16 h63 h64 h72 h78 h84 h90 h94 h118 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 (zu 46 0 [44,42,62] (by decide)) 43) 45) 63)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have u125 := (R (R u126 (R (R (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) u110 110) u118 118) 126) u128 128)
  have u122 := (R (R u126 (R (R (R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94) u110 110) u118 118) 126) u128 128)
  have u111 := (R u125 (R u109 (zu 44 1 [46,60] (by decide)) 109) 125)
  have u105 := (R u125 (R u109 (zu 44 1 [40,60] (by decide)) 109) 125)
  have u101 := (R u125 (R u109 (zu 44 1 [36,60] (by decide)) 109) 125)
  have u77 := (R u125 (R u109 (zu 44 1 [60,12] (by decide)) 109) 125)
  have u121 := (R u125 (R u122 (R u113 (zu 56 1 [57,60,48] (by decide)) 113) 122) 125)
  have u58 := (R u122 (m.sepC 57 (by decide)) 122)
  have u61 := (R u125 (m.sepC 60 (by decide)) 125)
  have u117 := (R u126 (R u125 (R u109 (zu 60 1 [61,52,44] (by decide)) 109) 125) 126)
  have u93 := (R u126 (R u125 (R u109 (zu 60 1 [61,44,28] (by decide)) 109) 125) 126)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s37100 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 41 3 (by decide)),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk1.1.1.1.1.2.1⟩,⟨Z958,(zp true [37,41] [16] 1 0 (by decide)),Z958,Z958⟩,⟨(R u63 Z1581 63),(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨bk113.1.1.2.1.2.1,(zp true [26,31,59] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z163,(R (R (zp true [7,25] [16] 1 0 (by decide)) u72 72) u90 90),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),Z163⟩,⟨Z1111,(R (zp true [7,21,41] [] 0 0 (by decide)) u72 72),Z1111,Z1111⟩,⟨Z1784,(R (R (zp true [19,25,31] [] 0 0 (by decide)) u84 84) u90 90),Z1784,Z1784⟩,⟨(R u63 Z2795 63),(zp true [35,38,55] [] 0 0 (by decide)),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨Z372,(zp true [14,41] [32] 0 1 (by decide)),(R (zp false [17,39,53] [] 0 0 (by decide)) u118 118),Z372⟩,⟨Z1204,(zp true [11,14,21] [] 0 0 (by decide)),Z1204,Z1204⟩,⟨Z2006,(zp true [21,26,55] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R u122 Z3093 122),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z611,(R (zp true [25,38] [16] 1 0 (by decide)) u90 90),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z611⟩,⟨Z1392,(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),Z1392,Z1392⟩,⟨bk43.1.2.2.2.1.2,(zp true [22,31,59] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3501,(zp false [5,17,39] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(m.conC 10 (by decide)),(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.1⟩,⟨Z994,(zp true [55,59] [16] 0 0 (by decide)),Z994,Z994⟩,⟨(R (R Z1620 u93 93) u127 127),(zp true [14,31,35] [] 0 0 (by decide)),(R (R Z1620 u93 93) u127 127),(R (R Z1620 u93 93) u127 127)⟩,⟨bk113.1.2.1.2.1,(R (zp true [28,31,55] [] 0 0 (by decide)) u93 93),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [7,47] [32] 0 0 (by decide)) u72 72),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),bk65.2.2.1.1.2.2⟩,⟨Z1150,(R (R (R (zp true [7,25,28] [] 0 0 (by decide)) u72 72) u90 90) u93 93),Z1150,Z1150⟩,⟨Z1853,(R (R (zp true [19,28,59] [] 0 0 (by decide)) u84 84) u93 93),Z1853,Z1853⟩,⟨Z2841,(zp true [37,55,59] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨Z474,(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z474⟩,⟨Z1224,(R (R (zp true [11,19,28] [] 0 0 (by decide)) u84 84) u93 93),Z1224,Z1224⟩,⟨Z2050,(zp true [21,31,59] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R u64 (R Z3290 u62 62) 64),(zp false [3,23,39] [] 0 0 (by decide)),(R u64 (R Z3290 u62 62) 64),(R u64 (R Z3290 u62 62) 64)⟩⟩,⟨⟨Z724,(zp true [26,41] [16] 1 0 (by decide)),(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),Z724⟩,⟨Z1415,(zp true [11,37,59] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨bk43.2.1.2.1.2.1,(zp true [22,55,59] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3553,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 54 5 (by decide)),(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.2⟩,⟨Z1014,(R (R (zp true [7,14,19] [] 0 0 (by decide)) u72 72) u84 84),Z1014,Z1014⟩,⟨Z1657,(zp true [14,37,55] [] 0 0 (by decide)),Z1657,Z1657⟩,⟨Z2637,(R (zp true [28,41,59] [] 0 0 (by decide)) u93 93),Z2637,Z2637⟩⟩,⟨⟨Z300,(zp true [11,26] [32] 0 1 (by decide)),(R (zp false [17,20,53] [] 0 0 (by decide)) u118 118),Z300⟩,⟨Z1167,(R (R (zp true [7,28,35] [] 0 0 (by decide)) u72 72) u93 93),Z1167,Z1167⟩,⟨Z1879,(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),Z1879,Z1879⟩,⟨(R u64 Z2860 64),(zp false [3,6,20] [] 0 0 (by decide)),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [21,47] [32] 0 0 (by decide)),(R (zp false [18,51,53] [] 0 0 (by decide)) u118 118),bk107.1.1.1.1.1⟩,⟨Z1278,(zp true [11,21,41] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z2066,(zp true [21,41,47] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨Z3359,(R (R (zp false [3,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z807 78),(R (zp true [28,47] [32] 0 1 (by decide)) u93 93),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),(R u78 Z807 78)⟩,⟨Z1433,(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),Z1433,Z1433⟩,⟨bk107.2.1.1.2.2.2,(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3613,(zp false [6,18,20] [] 0 0 (by decide)),Z3613,Z3613⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 62 1 (by decide)),(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),bk65.2.1.2.1.2.1⟩,⟨Z1095,(R (R (zp true [7,19,31] [] 0 0 (by decide)) u72 72) u84 84),Z1095,Z1095⟩,⟨Z1746,(R (zp true [19,21,38] [] 0 0 (by decide)) u84 84),Z1746,Z1746⟩,⟨Z2671,(zp true [31,38,47] [] 0 0 (by decide)),Z2671,Z2671⟩⟩,⟨⟨Z345,(zp true [11,59] [32] 0 1 (by decide)),(zp false [17,27,30] [] 0 0 (by decide)),Z345⟩,⟨Z1186,(R (zp true [7,35,55] [] 0 0 (by decide)) u72 72),Z1186,Z1186⟩,⟨Z1955,(zp true [21,22,55] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2999,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z2999,Z2999⟩⟩,⟨⟨Z589,(zp true [22,37] [32] 0 1 (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z589⟩,⟨Z1324,(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),Z1324,Z1324⟩,⟨(R Z2098 u72 72),(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z3436,(zp false [5,6,17] [] 0 0 (by decide)),Z3436,Z3436⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [31,47] [32] 0 1 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R Z1489 u61 61),(zp true [14,21,55] [] 0 0 (by decide)),(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),(R (zp true [25,38,55] [] 0 0 (by decide)) u90 90),(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩,⟨Z3670,(zp false [6,24,54] [] 0 0 (by decide)),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 42 2 (by decide)),(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),bk1.1.1.2.1.2.2⟩,⟨Z979,(zp true [37,55] [32] 0 1 (by decide)),Z979,Z979⟩,⟨(R u63 Z1585 63),(R (zp true [14,25,59] [] 0 0 (by decide)) u90 90),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨Z2522,(zp true [26,38,55] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z182,(R (R (zp true [7,28] [16] 1 0 (by decide)) u72 72) u93 93),(R (zp false [15,24,54] [] 0 0 (by decide)) u16 16),Z182⟩,⟨Z1115,(R (R (zp true [7,22,25] [] 0 0 (by decide)) u72 72) u90 90),Z1115,Z1115⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u84 84) u90 90),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u63 Z2807 63),(zp true [35,47,55] [] 0 0 (by decide)),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z378 u16 16),(zp true [14,55] [32] 0 1 (by decide)),(R (zp false [17,53,54] [] 0 0 (by decide)) u118 118),(R Z378 u16 16)⟩,⟨Z1211,(zp true [11,14,31] [] 0 0 (by decide)),Z1211,Z1211⟩,⟨(R Z2020 u47 47),(R (zp true [21,28,37] [] 0 0 (by decide)) u93 93),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u64 (R u63 Z3216 63) 64),(R (zp false [3,18,53] [] 0 0 (by decide)) u118 118),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨Z615,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),(R (zp false [23,30,53] [] 0 0 (by decide)) u118 118),Z615⟩,⟨Z1397,(zp true [11,31,41] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk43.1.2.1.2.2.1,(zp true [22,35,59] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3512,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 51 1 (by decide)),(zp false [9,23,27] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z998,(R (zp true [7,11,21] [] 0 0 (by decide)) u72 72),Z998,Z998⟩,⟨Z1625,(zp true [14,31,47] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk49.2.1.1.1.2.1,(R (zp true [28,35,47] [] 0 0 (by decide)) u93 93),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R Z268 u14 14),(R (zp true [7,55] [32] 0 1 (by decide)) u72 72),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R Z268 u14 14)⟩,⟨Z1155,(R (R (zp true [7,25,38] [] 0 0 (by decide)) u72 72) u90 90),Z1155,Z1155⟩,⟨Z1863,(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),Z1863,Z1863⟩,⟨(R u64 Z2845 64),(zp true [38,47,59] [] 0 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u78 Z496 78),(zp true [21,22] [16] 1 0 (by decide)),(zp false [18,27,39] [] 0 0 (by decide)),(R u78 Z496 78)⟩,⟨Z1231,(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),Z1231,Z1231⟩,⟨Z2054,(zp true [21,35,47] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z3321,(zp false [3,24,30] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(zp true [26,55] [32] 0 1 (by decide)),(zp false [24,30,33] [] 0 0 (by decide)),(R (R Z749 u16 16) u47 47)⟩,⟨Z1421,(zp true [11,38,59] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk43.2.1.2.2.2.2,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3574,(R (zp false [5,39,53] [] 0 0 (by decide)) u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 59 0 (by decide)),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk65.1.2.2.1.1⟩,⟨Z1056,(R (zp true [7,14,31] [] 0 0 (by decide)) u72 72),Z1056,Z1056⟩,⟨(R (R Z1673 u94 94) u128 128),(zp true [14,41,47] [] 0 0 (by decide)),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨Z2646,(zp true [31,35,37] [] 0 0 (by decide)),Z2646,Z2646⟩⟩,⟨⟨Z309,(zp true [11,31] [32] 0 1 (by decide)),(zp false [17,23,30] [] 0 0 (by decide)),Z309⟩,⟨Z1174,(R (R (zp true [7,28,59] [] 0 0 (by decide)) u72 72) u93 93),Z1174,Z1174⟩,⟨Z1883,(R (zp true [19,47,55] [] 0 0 (by decide)) u84 84),Z1883,Z1883⟩,⟨Z2885,(zp false [3,6,54] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [21,59] [16] 1 0 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),bk107.1.1.2.1.2.1⟩,⟨(R (R Z1304 u90 90) u121 121),(R (zp true [11,22,25] [] 0 0 (by decide)) u90 90),(R (R Z1304 u90 90) u121 121),(R (R Z1304 u90 90) u121 121)⟩,⟨Z2072,(zp true [21,47,59] [] 0 0 (by decide)),Z2072,Z2072⟩,⟨Z3378,(zp false [3,30,51] [] 0 0 (by decide)),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z815 78),(R (zp true [28,59] [32] 0 1 (by decide)) u93 93),(R (zp false [27,51,53] [] 0 0 (by decide)) u118 118),(R u78 Z815 78)⟩,⟨Z1446,(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),Z1446,Z1446⟩,⟨bk45.1.2.2.2.1,(R (zp true [25,35,37] [] 0 0 (by decide)) u90 90),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3617,(zp false [6,20,23] [] 0 0 (by decide)),Z3617,Z3617⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 62 5 (by decide)),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk65.2.1.1.1.2.1⟩,⟨Z1099,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u72 72) u84 84),Z1099,Z1099⟩,⟨Z1755,(R (zp true [19,21,59] [] 0 0 (by decide)) u84 84),Z1755,Z1755⟩,⟨(R Z2678 u84 84),(zp true [31,41,55] [] 0 0 (by decide)),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z349 u72 72),(zp true [14,26] [16] 1 0 (by decide)),(zp false [17,27,54] [] 0 0 (by decide)),(R Z349 u72 72)⟩,⟨Z1190,(R (zp true [7,37,55] [] 0 0 (by decide)) u72 72),Z1190,Z1190⟩,⟨Z1962,(R (zp true [21,25,31] [] 0 0 (by decide)) u90 90),Z1962,Z1962⟩,⟨bk107.2.2.2.1.2.2,(zp false [3,17,20] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z593,(zp true [22,47] [16] 1 0 (by decide)),(zp false [20,51,54] [] 0 0 (by decide)),Z593⟩,⟨Z1362,(zp true [11,26,31] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [22,26,55] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3462,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z3462,Z3462⟩⟩,⟨⟨Z904,(zp true [31,59] [32] 0 1 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),Z904⟩,⟨Z1521,(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),Z1521,Z1521⟩,⟨(R (R Z2486 u111 111) u128 128),(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,⟨Z3675,(zp false [6,27,54] [] 0 0 (by decide)),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 44 0 (by decide)),(zp false [9,17,20] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R Z984 u84 84),(zp true [38,55] [32] 0 1 (by decide)),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1589,(zp true [14,26,55] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.2.2.1.2.2,(zp true [26,47,55] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R Z191 u84 84),(R (zp true [7,31] [16] 1 0 (by decide)) u72 72),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),(R Z191 u84 84)⟩,⟨Z1133,(R (zp true [7,22,35] [] 0 0 (by decide)) u72 72),Z1133,Z1133⟩,⟨bk107.1.2.1.1.1,(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2823,(zp true [37,38,47] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [19,21] [32] 0 1 (by decide)) u84 84),(zp false [18,20,51] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨Z1216,(zp true [11,14,41] [] 0 0 (by decide)),Z1216,Z1216⟩,⟨Z2032,(R (zp true [21,28,55] [] 0 0 (by decide)) u93 93),Z2032,Z2032⟩,⟨(R u64 (R u63 Z3270 63) 64),(zp false [3,20,30] [] 0 0 (by decide)),(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(R (zp true [25,59] [32] 0 1 (by decide)) u90 90),(zp false [23,51,54] [] 0 0 (by decide)),bk45.1.1.2.1.2.2⟩,⟨Z1407,(zp true [11,35,38] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk107.2.1.1.1.1,(zp true [22,37,59] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3524,(R (zp false [5,23,53] [] 0 0 (by decide)) u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 53 0 (by decide)),(zp false [9,24,30] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1002,(R (zp true [7,11,31] [] 0 0 (by decide)) u72 72),Z1002,Z1002⟩,⟨Z1630,(zp true [14,35,38] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk113.2.1.2.1.1,(R (zp true [28,37,47] [] 0 0 (by decide)) u93 93),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R Z272 u14 14),(zp true [11,14] [32] 0 1 (by decide)),(R (zp false [17,18,53] [] 0 0 (by decide)) u118 118),(R Z272 u14 14)⟩,⟨Z1159,(R (R (zp true [7,25,59] [] 0 0 (by decide)) u72 72) u90 90),Z1159,Z1159⟩,⟨Z1869,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),Z1869,Z1869⟩,⟨(R u64 Z2849 64),(zp true [47,55,59] [] 0 0 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [21,28] [32] 0 1 (by decide)) u93 93),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R Z509 u90 90)⟩,⟨(R (R Z1250 u72 72) u84 84),(zp true [11,21,22] [] 0 0 (by decide)),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2058,(zp true [21,37,41] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨Z3328,(zp false [3,27,33] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨Z767,(R (zp true [28,35] [32] 0 1 (by decide)) u93 93),(zp false [24,33,39] [] 0 0 (by decide)),Z767⟩,⟨Z1425,(zp true [11,47,55] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨bk43.2.2.1.1.1,(R (R (zp true [25,28,37] [] 0 0 (by decide)) u90 90) u93 93),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3582,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z88,(zb 59 3 (by decide)),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),Z88⟩,⟨Z1067,(R (zp true [7,14,47] [] 0 0 (by decide)) u72 72),Z1067,Z1067⟩,⟨(R (R Z1677 u94 94) u128 128),(zp true [14,47,59] [] 0 0 (by decide)),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨Z2651,(zp true [31,35,55] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z320,(zp true [11,38] [32] 0 1 (by decide)),(zp false [17,24,27] [] 0 0 (by decide)),Z320⟩,⟨Z1178,(R (zp true [7,31,41] [] 0 0 (by decide)) u72 72),Z1178,Z1178⟩,⟨Z1887,(zp true [21,22,26] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R (R Z2890 u118 118) u128 128),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨Z559,(R (zp true [22,28] [16] 1 0 (by decide)) u93 93),(R (zp false [20,24,53] [] 0 0 (by decide)) u118 118),Z559⟩,⟨Z1309,(zp true [11,22,38] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨Z2080,(R (zp true [22,25,31] [] 0 0 (by decide)) u90 90),Z2080,Z2080⟩,⟨Z3392,(zp false [3,33,51] [] 0 0 (by decide)),Z3392,Z3392⟩⟩,⟨⟨(R Z828 u72 72),(zp true [31,35] [32] 0 1 (by decide)),(R (R (zp false [29,30,53] [] 0 0 (by decide)) u94 94) u118 118),(R Z828 u72 72)⟩,⟨(R (R Z1461 u84 84) u90 90),(zp true [14,21,26] [] 0 0 (by decide)),(R (R Z1461 u84 84) u90 90),(R (R Z1461 u84 84) u90 90)⟩,⟨bk45.1.2.1.2.1,(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3635,(zp false [6,20,51] [] 0 0 (by decide)),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z147,(R (zp true [7,11] [16] 1 0 (by decide)) u72 72),(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u118 118),Z147⟩,⟨Z1103,(R (zp true [7,21,22] [] 0 0 (by decide)) u72 72),Z1103,Z1103⟩,⟨Z1770,(R (zp true [19,22,31] [] 0 0 (by decide)) u84 84),Z1770,Z1770⟩,⟨bk49.2.1.2.2.2.2,(zp true [31,55,59] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z356,(zp true [14,31] [16] 1 0 (by decide)),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z356⟩,⟨Z1194,(R (zp true [7,38,59] [] 0 0 (by decide)) u72 72),Z1194,Z1194⟩,⟨Z1969,(R (zp true [21,25,41] [] 0 0 (by decide)) u90 90),Z1969,Z1969⟩,⟨Z3052,(zp false [3,17,30] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨Z599,(zp true [22,59] [32] 0 1 (by decide)),(R (zp false [23,24,53] [] 0 0 (by decide)) u118 118),Z599⟩,⟨Z1382,(zp true [11,26,59] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨(R Z2176 u58 58),(R (zp true [22,28,47] [] 0 0 (by decide)) u93 93),(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨Z3467,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),Z3467,Z3467⟩⟩,⟨⟨Z908,(zp true [35,41] [32] 0 1 (by decide)),(R (zp false [30,51,53] [] 0 0 (by decide)) u118 118),Z908⟩,⟨(R Z1541 u62 62),(zp true [14,22,41] [] 0 0 (by decide)),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨bk49.1.1.2.1.2.1,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3683,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 47 0 (by decide)),(zp false [9,17,30] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z990,(zp true [41,59] [16] 1 0 (by decide)),Z990,Z990⟩,⟨Z1603,(R (zp true [14,28,37] [] 0 0 (by decide)) u93 93),Z1603,Z1603⟩,⟨bk113.1.2.1.2.2.2,(R (zp true [28,31,37] [] 0 0 (by decide)) u93 93),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (zp true [7,38] [16] 1 0 (by decide)) u72 72),(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),bk1.2.2.1.2.1.2⟩,⟨(R (R Z1146 u94 94) u118 118),(R (zp true [7,22,47] [] 0 0 (by decide)) u72 72),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z1841,(R (R (zp true [19,28,31] [] 0 0 (by decide)) u84 84) u93 93),Z1841,Z1841⟩,⟨(R Z2836 u117 117),(zp true [37,41,55] [] 0 0 (by decide)),(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z462,(R (zp true [19,31] [16] 1 0 (by decide)) u84 84),(zp false [18,23,39] [] 0 0 (by decide)),Z462⟩,⟨Z1220,(R (zp true [11,19,21] [] 0 0 (by decide)) u84 84),Z1220,Z1220⟩,⟨(R (R Z2046 u101 101) u111 111),(zp true [21,31,38] [] 0 0 (by decide)),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨(R u64 (R u63 Z3274 63) 64),(R (zp false [3,20,53] [] 0 0 (by decide)) u118 118),(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110),(zp true [26,31] [32] 0 1 (by decide)),(zp false [24,27,33] [] 0 0 (by decide)),(R (R (R u78 (R Z720 u77 77) 78) u94 94) u110 110)⟩,⟨Z1411,(zp true [11,35,59] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨bk107.2.1.1.2.1.2,(zp true [22,41,55] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3545,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),Z3545,Z3545⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 53 5 (by decide)),(zp false [9,27,39] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1006,(R (zp true [7,11,41] [] 0 0 (by decide)) u72 72),Z1006,Z1006⟩,⟨(R u64 Z1640 64),(zp true [14,35,59] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.2.1.1.2.2.2,(R (zp true [28,38,55] [] 0 0 (by decide)) u93 93),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u78 Z290 78),(zp true [11,22] [16] 1 0 (by decide)),(zp false [17,20,27] [] 0 0 (by decide)),(R u78 Z290 78)⟩,⟨Z1163,(R (zp true [7,26,47] [] 0 0 (by decide)) u72 72),Z1163,Z1163⟩,⟨Z1875,(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),Z1875,Z1875⟩,⟨(R u64 Z2854 64),(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨bk43.1.1.2.1.1,(zp true [21,35] [32] 0 1 (by decide)),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk43.1.1.2.1.1⟩,⟨Z1254,(zp true [11,21,31] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2062,(zp true [21,38,41] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨Z3351,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R Z775 u111 111),(R (zp true [28,38] [32] 0 1 (by decide)) u93 93),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),(R Z775 u111 111)⟩,⟨Z1429,(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),Z1429,Z1429⟩,⟨bk107.2.1.2.1.1,(R (R (zp true [25,28,59] [] 0 0 (by decide)) u90 90) u93 93),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3596,(zp false [6,17,20] [] 0 0 (by decide)),Z3596,Z3596⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(m.conC 1 (by decide)),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),bk1.2.1.1.2.2.1⟩,⟨(R (R Z1090 u93 93) u117 117),(R (R (zp true [7,19,22] [] 0 0 (by decide)) u72 72) u84 84),(R (R Z1090 u93 93) u117 117),(R (R Z1090 u93 93) u117 117)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [19,21,26] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2660,(zp true [31,37,47] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨Z341,(zp true [11,55] [16] 1 0 (by decide)),(zp false [17,24,39] [] 0 0 (by decide)),Z341⟩,⟨Z1182,(R (zp true [7,35,37] [] 0 0 (by decide)) u72 72),Z1182,Z1182⟩,⟨Z1913,(zp true [21,22,37] [] 0 0 (by decide)),Z1913,Z1913⟩,⟨(R u126 (R u122 Z2983 122) 126),(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),(R u126 (R u122 Z2983 122) 126),(R u126 (R u122 Z2983 122) 126)⟩⟩,⟨⟨Z579,(zp true [22,31] [32] 0 1 (by decide)),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z579⟩,⟨Z1315,(zp true [11,22,59] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨Z2087,(R (zp true [22,25,41] [] 0 0 (by decide)) u90 90),Z2087,Z2087⟩,⟨Z3399,(zp false [3,39,54] [] 0 0 (by decide)),Z3399,Z3399⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [31,38] [32] 0 1 (by decide)),(R (R (zp false [29,33,53] [] 0 0 (by decide)) u94 94) u118 118),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1467,(zp true [14,21,37] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk45.2.1.2.2.1,(R (zp true [25,37,55] [] 0 0 (by decide)) u90 90),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3653,(zp false [6,23,39] [] 0 0 (by decide)),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z159,(R (zp true [7,14] [32] 0 0 (by decide)) u72 72),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z159⟩,⟨Z1107,(R (zp true [7,21,31] [] 0 0 (by decide)) u72 72),Z1107,Z1107⟩,⟨Z1779,(R (zp true [19,22,47] [] 0 0 (by decide)) u84 84),Z1779,Z1779⟩,⟨(R Z2755 u62 62),(zp true [35,37,55] [] 0 0 (by decide)),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z363,(zp true [14,37] [16] 1 0 (by decide)),(zp false [17,30,51] [] 0 0 (by decide)),Z363⟩,⟨Z1200,(R (zp true [7,47,55] [] 0 0 (by decide)) u72 72),Z1200,Z1200⟩,⟨(R (R (R Z1993 u101 101) u110 110) u118 118),(R (zp true [21,26,28] [] 0 0 (by decide)) u93 93),(R (R (R Z1993 u101 101) u110 110) u118 118),(R (R (R Z1993 u101 101) u110 110) u118 118)⟩,⟨(R u122 Z3080 122),(zp false [3,17,54] [] 0 0 (by decide)),(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨Z607,(R (zp true [25,31] [16] 1 0 (by decide)) u90 90),(zp false [23,27,51] [] 0 0 (by decide)),Z607⟩,⟨Z1388,(R (zp true [11,28,38] [] 0 0 (by decide)) u93 93),Z1388,Z1388⟩,⟨(R u122 Z2197 122),(zp true [22,31,37] [] 0 0 (by decide)),(R u122 Z2197 122),(R u122 Z2197 122)⟩,⟨Z3495,(zp false [5,17,23] [] 0 0 (by decide)),Z3495,Z3495⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),(zp true [35,59] [16] 1 0 (by decide)),(R (zp false [51,53,54] [] 0 0 (by decide)) u118 118),(R (R Z933 u84 84) u90 90)⟩,⟨Z1575,(R (R (zp true [14,25,28] [] 0 0 (by decide)) u90 90) u93 93),Z1575,Z1575⟩,⟨(R u49 Z2505 49),(zp true [26,31,35] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3691,(zp false [6,30,51] [] 0 0 (by decide)),Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 41 4 (by decide)),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),bk1.1.1.1.2.1⟩,⟨Z959,(zp true [37,41] [32] 0 1 (by decide)),Z959,Z959⟩,⟨(R u63 Z1582 63),(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨bk113.1.1.2.1.1,(zp true [26,35,55] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z164,(R (R (zp true [7,25] [32] 0 0 (by decide)) u72 72) u90 90),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),Z164⟩,⟨Z1112,(R (zp true [7,21,47] [] 0 0 (by decide)) u72 72),Z1112,Z1112⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [19,25,35] [] 0 0 (by decide)) u84 84) u90 90),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R u63 Z2796 63),(zp true [35,38,59] [] 0 0 (by decide)),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z375 u16 16),(zp true [14,47] [16] 1 0 (by decide)),(zp false [17,39,54] [] 0 0 (by decide)),(R Z375 u16 16)⟩,⟨Z1206,(zp true [11,14,22] [] 0 0 (by decide)),Z1206,Z1206⟩,⟨Z2015,(zp true [21,26,59] [] 0 0 (by decide)),Z2015,Z2015⟩,⟨(R u122 Z3094 122),(zp false [3,18,30] [] 0 0 (by decide)),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z612,(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),(R (R (zp false [23,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z612⟩,⟨Z1393,(zp true [11,31,35] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨bk43.1.2.2.2.1.1,(zp true [22,35,41] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3503,(R (zp false [5,17,53] [] 0 0 (by decide)) u118 118),Z3503,Z3503⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 47 5 (by decide)),(zp false [9,20,23] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z995,(zp true [55,59] [32] 0 0 (by decide)),Z995,Z995⟩,⟨(R (R Z1621 u93 93) u127 127),(zp true [14,31,37] [] 0 0 (by decide)),(R (R Z1621 u93 93) u127 127),(R (R Z1621 u93 93) u127 127)⟩,⟨Z2575,(R (zp true [28,31,59] [] 0 0 (by decide)) u93 93),Z2575,Z2575⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [7,47] [32] 0 1 (by decide)) u72 72),(zp false [17,18,20] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1152,(R (R (zp true [7,25,31] [] 0 0 (by decide)) u72 72) u90 90),Z1152,Z1152⟩,⟨Z1856,(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),Z1856,Z1856⟩,⟨(R u64 Z2842 64),(zp true [38,41,55] [] 0 0 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z475,(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),(zp false [18,24,30] [] 0 0 (by decide)),Z475⟩,⟨Z1225,(R (zp true [11,19,31] [] 0 0 (by decide)) u84 84),Z1225,Z1225⟩,⟨Z2051,(zp true [21,35,37] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z3317,(zp false [3,23,51] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(zp true [26,47] [16] 1 0 (by decide)),(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),(R (R Z746 u16 16) u47 47)⟩,⟨Z1416,(zp true [11,38,41] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp true [25,26,28] [] 0 0 (by decide)) u90 90) u93 93),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3557,(zp false [5,30,51] [] 0 0 (by decide)),Z3557,Z3557⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(m.conC 9 (by decide)),(R (R (zp false [9,29,53] [] 0 0 (by decide)) u94 94) u118 118),bk65.1.2.1.2.1.1⟩,⟨Z1015,(R (zp true [7,14,21] [] 0 0 (by decide)) u72 72),Z1015,Z1015⟩,⟨Z1659,(zp true [14,37,59] [] 0 0 (by decide)),Z1659,Z1659⟩,⟨Z2642,(R (zp true [28,47,55] [] 0 0 (by decide)) u93 93),Z2642,Z2642⟩⟩,⟨⟨Z302,(R (zp true [11,28] [16] 1 0 (by decide)) u93 93),(zp false [17,23,24] [] 0 0 (by decide)),Z302⟩,⟨Z1168,(R (R (zp true [7,28,41] [] 0 0 (by decide)) u72 72) u93 93),Z1168,Z1168⟩,⟨Z1880,(R (zp true [19,38,59] [] 0 0 (by decide)) u84 84),Z1880,Z1880⟩,⟨Z2872,(zp false [3,6,27] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [21,47] [32] 0 1 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),bk107.1.1.1.1.2.1⟩,⟨Z1279,(zp true [11,21,47] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨Z2067,(zp true [21,41,55] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨Z3372,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z3372,Z3372⟩⟩,⟨⟨Z809,(R (zp true [28,55] [16] 1 0 (by decide)) u93 93),(zp false [27,30,39] [] 0 0 (by decide)),Z809⟩,⟨Z1435,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z1435,Z1435⟩,⟨bk107.2.1.1.2.2.1,(R (zp true [25,31,47] [] 0 0 (by decide)) u90 90),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3614,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 62 2 (by decide)),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),bk65.2.1.1.2.1.1⟩,⟨Z1096,(R (R (zp true [7,19,35] [] 0 0 (by decide)) u72 72) u84 84),Z1096,Z1096⟩,⟨Z1748,(R (zp true [19,21,41] [] 0 0 (by decide)) u84 84),Z1748,Z1748⟩,⟨Z2675,(zp true [31,38,55] [] 0 0 (by decide)),Z2675,Z2675⟩⟩,⟨⟨Z346,(R (zp true [14,19] [32] 0 1 (by decide)) u84 84),(zp false [17,27,39] [] 0 0 (by decide)),Z346⟩,⟨Z1187,(R (zp true [7,35,59] [] 0 0 (by decide)) u72 72),Z1187,Z1187⟩,⟨Z1956,(zp true [21,22,59] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R u63 bk43.2.2.2.2.1.2 63),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R u63 bk43.2.2.2.2.1.2 63),(R u63 bk43.2.2.2.2.1.2 63)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [22,38] [16] 1 0 (by decide)),(zp false [20,30,33] [] 0 0 (by decide)),(R Z590 u16 16)⟩,⟨(R Z1330 u58 58),(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R Z2099 u72 72),(zp true [22,26,31] [] 0 0 (by decide)),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z3437,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),Z3437,Z3437⟩⟩,⟨⟨Z883,(zp true [31,55] [16] 1 0 (by decide)),(R (R (zp false [29,51,53] [] 0 0 (by decide)) u94 94) u118 118),Z883⟩,⟨(R Z1490 u61 61),(zp true [14,21,59] [] 0 0 (by decide)),(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R (R Z2483 u110 110) u111 111),(R (zp true [25,38,59] [] 0 0 (by decide)) u90 90),(R (R Z2483 u110 110) u111 111),(R (R Z2483 u110 110) u111 111)⟩,⟨Z3671,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 42 3 (by decide)),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u1 Z18 1)⟩,⟨Z980,(zp true [37,59] [32] 0 1 (by decide)),Z980,Z980⟩,⟨Z1586,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1586,Z1586⟩,⟨bk49.1.2.1.2.2.2,(zp true [26,38,59] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R (zp true [7,28] [32] 0 0 (by decide)) u72 72) u93 93),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z188 u72 72) u84 84)⟩,⟨Z1122,(R (zp true [7,22,26] [] 0 0 (by decide)) u72 72),Z1122,Z1122⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u84 84) u90 90),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2810,(zp true [35,47,59] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨(R Z379 u16 16),(zp true [14,59] [16] 1 0 (by decide)),(zp false [18,20,27] [] 0 0 (by decide)),(R Z379 u16 16)⟩,⟨Z1212,(zp true [11,14,35] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨(R Z2021 u47 47),(R (zp true [21,28,38] [] 0 0 (by decide)) u93 93),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u64 (R u63 Z3220 63) 64),(zp false [3,18,54] [] 0 0 (by decide)),(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨Z616,(R (zp true [25,55] [16] 1 0 (by decide)) u90 90),(zp false [23,39,51] [] 0 0 (by decide)),Z616⟩,⟨Z1398,(zp true [11,31,47] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk43.2.1.1.2.1.2,(zp true [22,37,38] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3517,(zp false [5,20,30] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z35,(zb 51 2 (by decide)),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z35⟩,⟨Z999,(R (zp true [7,11,22] [] 0 0 (by decide)) u72 72),Z999,Z999⟩,⟨Z1626,(zp true [14,31,55] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk113.2.1.2.1.2.2,(R (zp true [28,35,55] [] 0 0 (by decide)) u93 93),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z269 u14 14),(R (zp true [7,59] [32] 0 0 (by decide)) u72 72),(zp false [17,18,30] [] 0 0 (by decide)),(R Z269 u14 14)⟩,⟨Z1156,(R (R (zp true [7,25,41] [] 0 0 (by decide)) u72 72) u90 90),Z1156,Z1156⟩,⟨Z1864,(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),Z1864,Z1864⟩,⟨Z2846,(zp true [38,55,59] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R u78 Z498 78),(zp true [21,26] [16] 1 0 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),(R u78 Z498 78)⟩,⟨Z1236,(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),Z1236,Z1236⟩,⟨Z2055,(zp true [21,35,55] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z3322,(zp false [3,24,39] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨(R Z750 u47 47),(R (zp true [28,31] [16] 1 0 (by decide)) u93 93),(zp false [24,30,39] [] 0 0 (by decide)),(R Z750 u47 47)⟩,⟨Z1422,(zp true [11,41,47] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk43.2.1.2.2.1.2,(R (zp true [25,26,55] [] 0 0 (by decide)) u90 90),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3575,(zp false [6,9,24] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 59 1 (by decide)),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),bk65.1.2.2.1.2.2⟩,⟨Z1063,(R (zp true [7,14,35] [] 0 0 (by decide)) u72 72),Z1063,Z1063⟩,⟨(R (R Z1674 u94 94) u128 128),(zp true [14,41,55] [] 0 0 (by decide)),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨Z2647,(zp true [31,35,38] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z310,(zp true [11,37] [16] 1 0 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),Z310⟩,⟨Z1175,(R (zp true [7,31,35] [] 0 0 (by decide)) u72 72),Z1175,Z1175⟩,⟨Z1884,(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),Z1884,Z1884⟩,⟨(R (R Z2887 u118 118) u128 128),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [21,59] [32] 0 1 (by decide)),(R (zp false [20,23,53] [] 0 0 (by decide)) u118 118),bk107.1.1.1.2.1.2⟩,⟨(R (R (R Z1305 u90 90) u93 93) u121 121),(zp true [11,22,26] [] 0 0 (by decide)),(R (R (R Z1305 u90 90) u93 93) u121 121),(R (R (R Z1305 u90 90) u93 93) u121 121)⟩,⟨Z2076,(zp true [21,55,59] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨Z3382,(R (zp false [3,30,53] [] 0 0 (by decide)) u118 118),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z816 78),(zp true [31,35] [16] 0 0 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),(R u78 Z816 78)⟩,⟨Z1449,(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),Z1449,Z1449⟩,⟨bk45.1.2.2.1.2.2,(R (zp true [25,35,38] [] 0 0 (by decide)) u90 90),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3618,(zp false [6,20,27] [] 0 0 (by decide)),Z3618,Z3618⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 63 0 (by decide)),(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),bk65.2.1.1.1.2.2⟩,⟨Z1100,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u72 72) u84 84),Z1100,Z1100⟩,⟨Z1756,(R (R (zp true [19,22,25] [] 0 0 (by decide)) u84 84) u90 90),Z1756,Z1756⟩,⟨(R Z2679 u84 84),(zp true [31,41,59] [] 0 0 (by decide)),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R Z350 u72 72),(zp true [14,26] [32] 0 1 (by decide)),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R Z350 u72 72)⟩,⟨Z1191,(R (zp true [7,37,59] [] 0 0 (by decide)) u72 72),Z1191,Z1191⟩,⟨Z1965,(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),Z1965,Z1965⟩,⟨bk107.2.2.2.1.2.1,(zp false [3,17,23] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z594,(zp true [22,47] [32] 0 1 (by decide)),(zp false [23,24,27] [] 0 0 (by decide)),Z594⟩,⟨Z1365,(zp true [11,26,38] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp true [22,26,59] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z3463,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z3463,Z3463⟩⟩,⟨⟨Z905,(zp true [35,37] [32] 0 1 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),Z905⟩,⟨Z1524,(zp true [14,22,31] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk49.1.1.1.1.2.2,(R (zp true [25,47,55] [] 0 0 (by decide)) u90 90),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3679,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 44 1 (by decide)),(zp false [9,17,24] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R Z985 u84 84),(zp true [38,59] [32] 0 1 (by decide)),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u63 Z1590 63),(zp true [14,26,59] [] 0 0 (by decide)),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨bk49.1.2.2.1.2.1,(zp true [26,47,59] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R (zp true [7,31] [32] 0 0 (by decide)) u72 72),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1142 u94 94),(R (zp true [7,22,37] [] 0 0 (by decide)) u72 72),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1833,(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),Z1833,Z1833⟩,⟨Z2832,(zp true [37,38,55] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [19,25] [16] 1 0 (by decide)) u84 84) u90 90),(zp false [18,23,24] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨Z1217,(zp true [11,14,47] [] 0 0 (by decide)),Z1217,Z1217⟩,⟨Z2041,(R (zp true [21,28,59] [] 0 0 (by decide)) u93 93),Z2041,Z2041⟩,⟨(R u64 (R u63 Z3271 63) 64),(zp false [3,20,33] [] 0 0 (by decide)),(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(R (zp true [26,28] [16] 1 0 (by decide)) u93 93),(R (zp false [23,53,54] [] 0 0 (by decide)) u118 118),bk45.1.1.2.1.2.1⟩,⟨Z1408,(zp true [11,35,41] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk107.1.2.2.2.1.1,(zp true [22,38,55] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3525,(R (zp false [5,27,29] [] 0 0 (by decide)) u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 53 1 (by decide)),(zp false [9,24,39] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1003,(R (zp true [7,11,35] [] 0 0 (by decide)) u72 72),Z1003,Z1003⟩,⟨(R u64 Z1632 64),(zp true [14,35,41] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.2.1.1.2.2.1,(R (zp true [28,37,55] [] 0 0 (by decide)) u93 93),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R Z273 u14 14),(R (zp true [11,19] [16] 1 0 (by decide)) u84 84),(zp false [17,18,54] [] 0 0 (by decide)),(R Z273 u14 14)⟩,⟨Z1160,(R (R (zp true [7,26,28] [] 0 0 (by decide)) u72 72) u93 93),Z1160,Z1160⟩,⟨Z1870,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1870,Z1870⟩,⟨Z2850,(zp false [3,30] [40] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨Z512,(zp true [21,31] [16] 1 0 (by decide)),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z512⟩,⟨(R Z1251 u72 72),(R (zp true [11,21,25] [] 0 0 (by decide)) u90 90),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2059,(zp true [21,37,47] [] 0 0 (by decide)),Z2059,Z2059⟩,⟨Z3335,(zp false [3,27,39] [] 0 0 (by decide)),Z3335,Z3335⟩⟩,⟨⟨(R (R Z772 u77 77) u111 111),(R (zp true [28,37] [16] 1 0 (by decide)) u93 93),(zp false [24,33,51] [] 0 0 (by decide)),(R (R Z772 u77 77) u111 111)⟩,⟨Z1426,(zp true [11,47,59] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp true [25,28,38] [] 0 0 (by decide)) u90 90) u93 93),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3585,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),Z3585,Z3585⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 59 4 (by decide)),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),bk1.2.1.2.1.2.2⟩,⟨Z1068,(R (zp true [7,14,55] [] 0 0 (by decide)) u72 72),Z1068,Z1068⟩,⟨Z1678,(zp true [14,55,59] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨Z2653,(zp true [31,35,59] [] 0 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨Z321,(zp true [11,41] [32] 0 1 (by decide)),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z321⟩,⟨Z1179,(R (zp true [7,31,47] [] 0 0 (by decide)) u72 72),Z1179,Z1179⟩,⟨Z1888,(R (zp true [21,22,28] [] 0 0 (by decide)) u93 93),Z1888,Z1888⟩,⟨(R Z2891 u128 128),(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z565,(R (zp true [22,28] [32] 0 0 (by decide)) u93 93),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z565⟩,⟨Z1310,(zp true [11,22,41] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨Z2081,(R (zp true [22,25,35] [] 0 0 (by decide)) u90 90),Z2081,Z2081⟩,⟨Z3393,(zp false [3,33,54] [] 0 0 (by decide)),Z3393,Z3393⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [31,37] [16] 1 0 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R Z1463 u84 84) u90 90),(R (zp true [14,21,28] [] 0 0 (by decide)) u93 93),(R (R Z1463 u84 84) u90 90),(R (R Z1463 u84 84) u90 90)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R (zp true [25,37,38] [] 0 0 (by decide)) u90 90),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3639,(R (zp false [6,20,53] [] 0 0 (by decide)) u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z154,(R (zp true [7,11] [32] 0 0 (by decide)) u72 72),(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z154⟩,⟨Z1104,(R (R (zp true [7,21,25] [] 0 0 (by decide)) u72 72) u90 90),Z1104,Z1104⟩,⟨Z1772,(R (zp true [19,22,35] [] 0 0 (by decide)) u84 84),Z1772,Z1772⟩,⟨bk49.2.2.1.2.2.1,(zp true [35,37,38] [] 0 0 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨Z357,(zp true [14,31] [32] 0 1 (by decide)),(R (R (zp false [17,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z357⟩,⟨Z1197,(R (zp true [7,41,47] [] 0 0 (by decide)) u72 72),Z1197,Z1197⟩,⟨Z1982,(R (zp true [21,25,47] [] 0 0 (by decide)) u90 90),Z1982,Z1982⟩,⟨(R u64 Z3057 64),(zp false [3,17,39] [] 0 0 (by decide)),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z602,(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z602⟩,⟨Z1383,(R (zp true [11,28,31] [] 0 0 (by decide)) u93 93),Z1383,Z1383⟩,⟨Z2177,(R (zp true [22,28,55] [] 0 0 (by decide)) u93 93),Z2177,Z2177⟩,⟨Z3488,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),(zp true [35,47] [32] 0 1 (by decide)),(zp false [30,51,54] [] 0 0 (by decide)),(R (R Z930 u84 84) u90 90)⟩,⟨(R (R Z1545 u14 14) u62 62),(zp true [14,22,47] [] 0 0 (by decide)),(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨bk49.1.1.2.1.1,(R (zp true [26,28,47] [] 0 0 (by decide)) u93 93),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,⟨Z3684,(R (R (zp false [6,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 47 1 (by decide)),(zp false [9,17,39] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z991,(zp true [41,59] [32] 0 1 (by decide)),Z991,Z991⟩,⟨Z1604,(R (zp true [14,28,47] [] 0 0 (by decide)) u93 93),Z1604,Z1604⟩,⟨bk113.1.2.1.2.2.1,(R (zp true [28,31,38] [] 0 0 (by decide)) u93 93),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (zp true [7,38] [32] 0 1 (by decide)) u72 72),(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),bk1.2.2.1.1.2.2⟩,⟨(R (R Z1147 u94 94) u118 118),(R (zp true [7,22,55] [] 0 0 (by decide)) u72 72),(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨Z1847,(R (R (zp true [19,28,35] [] 0 0 (by decide)) u84 84) u93 93),Z1847,Z1847⟩,⟨(R (R Z2837 u117 117) u127 127),(zp true [37,41,59] [] 0 0 (by decide)),(R (R Z2837 u117 117) u127 127),(R (R Z2837 u117 117) u127 127)⟩⟩,⟨⟨Z463,(R (zp true [19,31] [32] 0 1 (by decide)) u84 84),(zp false [18,23,51] [] 0 0 (by decide)),Z463⟩,⟨Z1221,(R (zp true [11,19,22] [] 0 0 (by decide)) u84 84),Z1221,Z1221⟩,⟨(R Z2047 u111 111),(zp true [21,31,41] [] 0 0 (by decide)),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u64 Z3281 64),(zp false [3,23,27] [] 0 0 (by decide)),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110),(zp true [26,35] [32] 0 1 (by decide)),(zp false [24,27,39] [] 0 0 (by decide)),(R (R (R u78 (R Z721 u77 77) 78) u94 94) u110 110)⟩,⟨Z1412,(zp true [11,37,41] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(zp true [22,41,59] [] 0 0 (by decide)),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,⟨Z3546,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 54 0 (by decide)),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.1⟩,⟨Z1007,(R (zp true [7,11,47] [] 0 0 (by decide)) u72 72),Z1007,Z1007⟩,⟨(R u64 Z1643 64),(zp true [14,37,38] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.2.1.1.1.2.1,(R (zp true [28,38,59] [] 0 0 (by decide)) u93 93),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u78 Z291 78),(zp true [11,22] [32] 0 1 (by decide)),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R u78 Z291 78)⟩,⟨Z1164,(R (zp true [7,26,55] [] 0 0 (by decide)) u72 72),Z1164,Z1164⟩,⟨Z1876,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Z1876,Z1876⟩,⟨(R u64 Z2855 64),(zp false [3,5,39] [] 0 0 (by decide)),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(zp true [21,41] [16] 1 0 (by decide)),(zp false [18,30,39] [] 0 0 (by decide)),bk43.1.1.1.2.1.2⟩,⟨Z1255,(zp true [11,21,35] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z2063,(zp true [21,38,47] [] 0 0 (by decide)),Z2063,Z2063⟩,⟨Z3352,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R (zp true [28,41] [16] 1 0 (by decide)) u93 93),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),(R (R Z776 u77 77) u111 111)⟩,⟨Z1430,(R (R (zp true [14,19,25] [] 0 0 (by decide)) u84 84) u90 90),Z1430,Z1430⟩,⟨bk107.2.1.2.2.2.1,(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3598,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(m.conC 7 (by decide)),(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u118 118),bk65.2.1.2.1.2.2⟩,⟨(R Z1091 u117 117),(R (R (R (zp true [7,19,25] [] 0 0 (by decide)) u72 72) u84 84) u90 90),(R Z1091 u117 117),(R Z1091 u117 117)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [19,21,28] [] 0 0 (by decide)) u84 84) u93 93),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2662,(zp true [31,37,55] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z342,(zp true [11,55] [32] 0 0 (by decide)),(R (zp false [17,24,53] [] 0 0 (by decide)) u118 118),Z342⟩,⟨Z1183,(R (zp true [7,35,38] [] 0 0 (by decide)) u72 72),Z1183,Z1183⟩,⟨Z1943,(zp true [21,22,38] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨(R u126 (R u122 Z2984 122) 126),(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),(R u126 (R u122 Z2984 122) 126),(R u126 (R u122 Z2984 122) 126)⟩⟩,⟨⟨(R Z586 u16 16),(zp true [22,35] [16] 1 0 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R Z586 u16 16)⟩,⟨Z1318,(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),Z1318,Z1318⟩,⟨Z2089,(R (zp true [22,25,47] [] 0 0 (by decide)) u90 90),Z2089,Z2089⟩,⟨Z3432,(R (zp false [3,51,53] [] 0 0 (by decide)) u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [31,41] [16] 1 0 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1468,(zp true [14,21,38] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨Z2435,(R (zp true [25,37,59] [] 0 0 (by decide)) u90 90),Z2435,Z2435⟩,⟨Z3654,(zp false [6,24,27] [] 0 0 (by decide)),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z160,(R (zp true [7,14] [32] 0 1 (by decide)) u72 72),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),Z160⟩,⟨Z1108,(R (zp true [7,21,35] [] 0 0 (by decide)) u72 72),Z1108,Z1108⟩,⟨Z1780,(R (zp true [19,22,55] [] 0 0 (by decide)) u84 84),Z1780,Z1780⟩,⟨(R Z2756 u62 62),(zp true [35,37,59] [] 0 0 (by decide)),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z365,(zp true [14,37] [32] 0 1 (by decide)),(R (zp false [17,30,53] [] 0 0 (by decide)) u118 118),Z365⟩,⟨Z1201,(R (zp true [7,47,59] [] 0 0 (by decide)) u72 72),Z1201,Z1201⟩,⟨(R (R (R Z1994 u101 101) u110 110) u118 118),(zp true [21,26,31] [] 0 0 (by decide)),(R (R (R Z1994 u101 101) u110 110) u118 118),(R (R (R Z1994 u101 101) u110 110) u118 118)⟩,⟨(R u122 Z3082 122),(zp false [3,18,20] [] 0 0 (by decide)),(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨Z608,(R (zp true [25,31] [32] 0 1 (by decide)) u90 90),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z608⟩,⟨Z1389,(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),Z1389,Z1389⟩,⟨(R u122 Z2201 122),(zp true [22,31,38] [] 0 0 (by decide)),(R u122 Z2201 122),(R u122 Z2201 122)⟩,⟨Z3496,(zp false [5,17,27] [] 0 0 (by decide)),Z3496,Z3496⟩⟩,⟨⟨(R Z934 u90 90),(zp true [35,59] [32] 0 0 (by decide)),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u63 Z1576 63),(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨bk113.1.1.1.2.1,(zp true [26,31,38] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3707,(R (zp false [6,30,53] [] 0 0 (by decide)) u118 118),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 41 5 (by decide)),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk1.1.1.1.2.2.1⟩,⟨Z960,(zp true [37,47] [32] 0 1 (by decide)),Z960,Z960⟩,⟨Z1583,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1583,Z1583⟩,⟨bk113.1.1.1.1.1,(zp true [26,37,41] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z165,(R (R (zp true [7,25] [32] 0 1 (by decide)) u72 72) u90 90),(R (zp false [15,24,51] [] 0 0 (by decide)) u16 16),Z165⟩,⟨Z1113,(R (zp true [7,21,55] [] 0 0 (by decide)) u72 72),Z1113,Z1113⟩,⟨bk43.1.1.2.2.2.1,(R (R (zp true [19,25,37] [] 0 0 (by decide)) u84 84) u90 90),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨(R u63 Z2801 63),(zp true [35,41,55] [] 0 0 (by decide)),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z376,(zp true [14,47] [32] 0 1 (by decide)),(R (zp false [17,51,53] [] 0 0 (by decide)) u118 118),Z376⟩,⟨Z1207,(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),Z1207,Z1207⟩,⟨(R Z2017 u47 47),(R (zp true [21,28,31] [] 0 0 (by decide)) u93 93),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z3098,(zp false [3,18,39] [] 0 0 (by decide)),Z3098,Z3098⟩⟩,⟨⟨Z613,(R (zp true [25,41] [16] 1 0 (by decide)) u90 90),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z613⟩,⟨Z1394,(zp true [11,31,37] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk43.1.2.2.1.2.1,(zp true [22,35,47] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3505,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 48 5 (by decide)),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.2⟩,⟨Z996,(zp true [55,59] [32] 0 1 (by decide)),Z996,Z996⟩,⟨(R (R Z1622 u93 93) u127 127),(zp true [14,31,38] [] 0 0 (by decide)),(R (R Z1622 u93 93) u127 127),(R (R Z1622 u93 93) u127 127)⟩,⟨bk49.2.1.2.1.2.1,(R (zp true [28,35,38] [] 0 0 (by decide)) u93 93),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z247,(R (zp true [7,55] [16] 1 0 (by decide)) u72 72),(zp false [17,18,23] [] 0 0 (by decide)),Z247⟩,⟨Z1153,(R (R (zp true [7,25,35] [] 0 0 (by decide)) u72 72) u90 90),Z1153,Z1153⟩,⟨Z1859,(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),Z1859,Z1859⟩,⟨Z2843,(zp true [38,41,59] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z486 78),(R (zp true [19,55] [16] 1 0 (by decide)) u84 84),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R u78 Z486 78)⟩,⟨Z1227,(R (zp true [11,19,35] [] 0 0 (by decide)) u84 84),Z1227,Z1227⟩,⟨Z2052,(zp true [21,35,38] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z3318,(R (zp false [3,23,53] [] 0 0 (by decide)) u118 118),Z3318,Z3318⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(zp true [26,47] [32] 0 1 (by decide)),(R (R (zp false [24,29,53] [] 0 0 (by decide)) u94 94) u118 118),(R (R Z747 u16 16) u47 47)⟩,⟨Z1417,(zp true [11,38,47] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨bk43.2.1.2.1.1,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3569,(R (zp false [5,30,53] [] 0 0 (by decide)) u118 118),Z3569,Z3569⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 56 1 (by decide)),(zp false [9,30,39] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z1042,(R (R (zp true [7,14,25] [] 0 0 (by decide)) u72 72) u90 90),Z1042,Z1042⟩,⟨Z1668,(zp true [14,38,41] [] 0 0 (by decide)),Z1668,Z1668⟩,⟨Z2643,(R (zp true [28,47,59] [] 0 0 (by decide)) u93 93),Z2643,Z2643⟩⟩,⟨⟨Z305,(R (zp true [11,28] [32] 0 1 (by decide)) u93 93),(zp false [17,23,27] [] 0 0 (by decide)),Z305⟩,⟨Z1172,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u72 72) u93 93),Z1172,Z1172⟩,⟨Z1881,(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),Z1881,Z1881⟩,⟨Z2873,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z2873,Z2873⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [21,55] [16] 1 0 (by decide)),(zp false [20,23,24] [] 0 0 (by decide)),bk107.1.1.1.1.2.2⟩,⟨(R (R Z1301 u90 90) u93 93),(zp true [11,21,55] [] 0 0 (by decide)),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2068,(zp true [21,41,59] [] 0 0 (by decide)),Z2068,Z2068⟩,⟨Z3373,(zp false [3,30,33] [] 0 0 (by decide)),Z3373,Z3373⟩⟩,⟨⟨Z810,(R (zp true [28,55] [32] 0 1 (by decide)) u93 93),(zp false [27,39,51] [] 0 0 (by decide)),Z810⟩,⟨Z1437,(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),Z1437,Z1437⟩,⟨bk107.2.2.1.1.1,(R (zp true [25,31,55] [] 0 0 (by decide)) u90 90),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3615,(zp false [6,18,30] [] 0 0 (by decide)),Z3615,Z3615⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 62 3 (by decide)),(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),bk65.2.1.1.2.1.2⟩,⟨Z1097,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u72 72) u84 84),Z1097,Z1097⟩,⟨Z1749,(R (zp true [19,21,47] [] 0 0 (by decide)) u84 84),Z1749,Z1749⟩,⟨(R Z2676 u84 84),(zp true [31,38,59] [] 0 0 (by decide)),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨(R Z347 u72 72),(R (zp true [14,25] [16] 1 0 (by decide)) u90 90),(zp false [17,27,51] [] 0 0 (by decide)),(R Z347 u72 72)⟩,⟨Z1188,(R (zp true [7,37,38] [] 0 0 (by decide)) u72 72),Z1188,Z1188⟩,⟨Z1959,(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),Z1959,Z1959⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z591 u16 16),(zp true [22,41] [16] 1 0 (by decide)),(zp false [20,30,51] [] 0 0 (by decide)),(R Z591 u16 16)⟩,⟨Z1360,(R (zp true [11,25,55] [] 0 0 (by decide)) u90 90),Z1360,Z1360⟩,⟨(R Z2100 u72 72),(zp true [22,26,41] [] 0 0 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z3439,(zp false [5,6,39] [] 0 0 (by decide)),Z3439,Z3439⟩⟩,⟨⟨Z894,(zp true [31,55] [32] 0 1 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z894⟩,⟨(R Z1492 u61 61),(R (zp true [14,22,25] [] 0 0 (by decide)) u90 90),(R Z1492 u61 61),(R Z1492 u61 61)⟩,⟨(R (R (R Z2484 u110 110) u111 111) u128 128),(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),(R (R (R Z2484 u110 110) u111 111) u128 128),(R (R (R Z2484 u110 110) u111 111) u128 128)⟩,⟨Z3672,(zp false [6,27,30] [] 0 0 (by decide)),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 42 4 (by decide)),(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.2.1⟩,⟨Z982,(zp true [38,41] [32] 0 1 (by decide)),Z982,Z982⟩,⟨(R u63 Z1587 63),(zp true [14,26,31] [] 0 0 (by decide)),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨bk49.1.2.1.2.2.1,(zp true [26,41,47] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R Z189 u72 72),(R (R (zp true [7,28] [32] 0 1 (by decide)) u72 72) u93 93),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),(R Z189 u72 72)⟩,⟨Z1124,(R (R (zp true [7,22,28] [] 0 0 (by decide)) u72 72) u93 93),Z1124,Z1124⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u84 84) u90 90),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2819,(zp true [35,55,59] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [14,59] [32] 0 1 (by decide)),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk1.2.2.2.2.1.2⟩,⟨Z1213,(zp true [11,14,37] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨(R Z2022 u47 47),(R (zp true [21,28,41] [] 0 0 (by decide)) u93 93),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(zp false [3,20,23] [] 0 0 (by decide)),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨Z617,(R (zp true [25,55] [32] 0 1 (by decide)) u90 90),(zp false [23,39,54] [] 0 0 (by decide)),Z617⟩,⟨Z1399,(zp true [11,31,55] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨(R (R u43 Z2225 43) u47 47),(zp true [22,37,47] [] 0 0 (by decide)),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z3519,(R (zp false [5,20,53] [] 0 0 (by decide)) u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 51 4 (by decide)),(zp false [9,24,27] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z1000,(R (R (zp true [7,11,25] [] 0 0 (by decide)) u72 72) u90 90),Z1000,Z1000⟩,⟨Z1627,(zp true [14,31,59] [] 0 0 (by decide)),Z1627,Z1627⟩,⟨bk113.2.1.2.2.1,(R (zp true [28,35,59] [] 0 0 (by decide)) u93 93),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z270,(R (zp true [7,59] [32] 0 1 (by decide)) u72 72),(zp false [17,18,39] [] 0 0 (by decide)),Z270⟩,⟨Z1157,(R (R (zp true [7,25,47] [] 0 0 (by decide)) u72 72) u90 90),Z1157,Z1157⟩,⟨Z1866,(R (zp true [19,31,55] [] 0 0 (by decide)) u84 84),Z1866,Z1866⟩,⟨Z2847,(zp true [41,47,59] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨Z500,(zp true [21,26] [32] 0 1 (by decide)),(R (zp false [18,27,53] [] 0 0 (by decide)) u118 118),Z500⟩,⟨Z1242,(R (zp true [11,19,55] [] 0 0 (by decide)) u84 84),Z1242,Z1242⟩,⟨Z2056,(zp true [21,35,59] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨Z3325,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z3325,Z3325⟩⟩,⟨⟨Z755,(R (zp true [28,31] [32] 0 1 (by decide)) u93 93),(zp false [24,30,51] [] 0 0 (by decide)),Z755⟩,⟨Z1423,(zp true [11,41,55] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk43.2.1.1.2.2.2,(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3578,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 59 2 (by decide)),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),bk65.1.2.2.2.1.1⟩,⟨Z1064,(R (zp true [7,14,37] [] 0 0 (by decide)) u72 72),Z1064,Z1064⟩,⟨(R (R Z1675 u94 94) u128 128),(zp true [14,41,59] [] 0 0 (by decide)),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨Z2648,(zp true [31,35,41] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z315,(zp true [11,37] [32] 0 1 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),Z315⟩,⟨Z1176,(R (zp true [7,31,37] [] 0 0 (by decide)) u72 72),Z1176,Z1176⟩,⟨Z1885,(R (zp true [19,55,59] [] 0 0 (by decide)) u84 84),Z1885,Z1885⟩,⟨(R (R Z2888 u118 118) u128 128),(zp false [3,9,30] [] 0 0 (by decide)),(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [22,25] [16] 1 0 (by decide)) u90 90),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),bk107.1.1.1.2.2.1⟩,⟨(R (R Z1306 u93 93) u121 121),(R (zp true [11,22,28] [] 0 0 (by decide)) u93 93),(R (R Z1306 u93 93) u121 121),(R (R Z1306 u93 93) u121 121)⟩,⟨Z2077,(R (zp true [22,25,26] [] 0 0 (by decide)) u90 90),Z2077,Z2077⟩,⟨Z3384,(zp false [3,30,54] [] 0 0 (by decide)),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z819 78),(zp true [31,35] [16] 1 0 (by decide)),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),(R u78 Z819 78)⟩,⟨Z1458,(zp true [14,21,22] [] 0 0 (by decide)),Z1458,Z1458⟩,⟨bk45.1.2.2.1.1,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3620,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z139,(zb 63 1 (by decide)),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),Z139⟩,⟨Z1101,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u72 72) u84 84),Z1101,Z1101⟩,⟨Z1768,(R (zp true [19,22,26] [] 0 0 (by decide)) u84 84),Z1768,Z1768⟩,⟨(R Z2680 u84 84),(zp true [31,47,55] [] 0 0 (by decide)),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R Z351 u72 72),(R (zp true [14,28] [16] 1 0 (by decide)) u93 93),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R Z351 u72 72)⟩,⟨Z1192,(R (zp true [7,38,47] [] 0 0 (by decide)) u72 72),Z1192,Z1192⟩,⟨Z1966,(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),Z1966,Z1966⟩,⟨bk107.2.2.1.2.2.1,(zp false [3,17,27] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z596,(zp true [22,55] [16] 1 0 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z596⟩,⟨Z1366,(zp true [11,26,47] [] 0 0 (by decide)),Z1366,Z1366⟩,⟨Z2155,(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),Z2155,Z2155⟩,⟨Z3464,(R (zp false [5,15,27] [] 0 0 (by decide)) u16 16),Z3464,Z3464⟩⟩,⟨⟨Z906,(zp true [35,38] [32] 0 1 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),Z906⟩,⟨Z1530,(zp true [14,22,35] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨bk49.1.1.1.2.1,(R (zp true [25,47,59] [] 0 0 (by decide)) u90 90),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3680,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 44 4 (by decide)),(zp false [9,17,27] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R Z986 u84 84),(zp true [41,47] [32] 0 1 (by decide)),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u63 Z1591 63),(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨bk49.1.2.1.1.2.2,(zp true [26,55,59] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (zp true [7,31] [32] 0 1 (by decide)) u72 72),(R (R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94) u118 118),(R (R Z193 u72 72) u84 84)⟩,⟨(R (R Z1143 u94 94) u118 118),(R (zp true [7,22,38] [] 0 0 (by decide)) u72 72),(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨Z1837,(R (zp true [19,26,55] [] 0 0 (by decide)) u84 84),Z1837,Z1837⟩,⟨(R (R Z2834 u117 117) u127 127),(zp true [37,38,59] [] 0 0 (by decide)),(R (R Z2834 u117 117) u127 127),(R (R Z2834 u117 117) u127 127)⟩⟩,⟨⟨(R (R Z455 u77 77) u105 105),(R (zp true [19,26] [32] 0 1 (by decide)) u84 84),(zp false [18,23,27] [] 0 0 (by decide)),(R (R Z455 u77 77) u105 105)⟩,⟨Z1218,(zp true [11,14,55] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨(R (R Z2043 u101 101) u111 111),(zp true [21,31,35] [] 0 0 (by decide)),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨(R u64 (R u63 Z3272 63) 64),(zp false [3,20,39] [] 0 0 (by decide)),(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨(R u78 Z708 78),(R (zp true [26,28] [32] 0 1 (by decide)) u93 93),(R (zp false [24,27,29] [] 0 0 (by decide)) u94 94),(R u78 Z708 78)⟩,⟨Z1409,(zp true [11,35,47] [] 0 0 (by decide)),Z1409,Z1409⟩,⟨bk107.1.2.1.2.2.2,(zp true [22,38,59] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3536,(zp false [5,27,39] [] 0 0 (by decide)),Z3536,Z3536⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 53 2 (by decide)),(R (zp false [9,27,29] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.1⟩,⟨Z1004,(R (zp true [7,11,37] [] 0 0 (by decide)) u72 72),Z1004,Z1004⟩,⟨(R u64 Z1634 64),(zp true [14,35,47] [] 0 0 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.2.1.1.2.1,(R (zp true [28,37,59] [] 0 0 (by decide)) u93 93),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R u78 Z281 78),(zp true [11,21] [16] 1 0 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),(R u78 Z281 78)⟩,⟨Z1161,(R (zp true [7,26,31] [] 0 0 (by decide)) u72 72),Z1161,Z1161⟩,⟨Z1873,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Z1873,Z1873⟩,⟨(R u64 Z2851 64),(R (zp false [27,29] [40] 0 0 (by decide)) u94 94),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [21,31] [32] 0 1 (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),bk43.1.1.1.1.1⟩,⟨(R (R Z1252 u72 72) u84 84),(zp true [11,21,26] [] 0 0 (by decide)),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2060,(zp true [21,37,55] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z3337,(zp false [3,27,51] [] 0 0 (by decide)),Z3337,Z3337⟩⟩,⟨⟨(R (R Z773 u77 77) u111 111),(R (zp true [28,37] [32] 0 1 (by decide)) u93 93),(R (zp false [24,51,53] [] 0 0 (by decide)) u118 118),(R (R Z773 u77 77) u111 111)⟩,⟨Z1427,(zp true [11,55,59] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u90 90) u93 93),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3589,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),Z3589,Z3589⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 59 5 (by decide)),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),bk1.2.1.2.1.1⟩,⟨Z1071,(R (zp true [7,14,59] [] 0 0 (by decide)) u72 72),Z1071,Z1071⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [19,21,22] [] 0 0 (by decide)) u84 84),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2654,(zp true [31,37,38] [] 0 0 (by decide)),Z2654,Z2654⟩⟩,⟨⟨Z323,(zp true [11,47] [32] 0 1 (by decide)),(zp false [17,24,30] [] 0 0 (by decide)),Z323⟩,⟨Z1180,(R (zp true [7,31,55] [] 0 0 (by decide)) u72 72),Z1180,Z1180⟩,⟨Z1889,(zp true [21,22,31] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R (R Z2892 u118 118) u128 128),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨Z567,(R (zp true [22,28] [32] 0 1 (by decide)) u93 93),(R (zp false [20,27,53] [] 0 0 (by decide)) u118 118),Z567⟩,⟨Z1312,(zp true [11,22,47] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z2083,(R (zp true [22,25,37] [] 0 0 (by decide)) u90 90),Z2083,Z2083⟩,⟨Z3394,(zp false [3,39,51] [] 0 0 (by decide)),Z3394,Z3394⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [31,37] [32] 0 1 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1464 u84 84),(zp true [14,21,31] [] 0 0 (by decide)),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨bk45.2.2.1.1.2.1,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3641,(zp false [6,23,27] [] 0 0 (by decide)),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z156,(R (zp true [7,11] [32] 0 1 (by decide)) u72 72),(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),Z156⟩,⟨Z1105,(R (zp true [7,21,26] [] 0 0 (by decide)) u72 72),Z1105,Z1105⟩,⟨Z1774,(R (zp true [19,22,38] [] 0 0 (by decide)) u84 84),Z1774,Z1774⟩,⟨bk49.2.2.1.2.1,(zp true [35,37,41] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z359,(zp true [14,35] [16] 1 0 (by decide)),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z359⟩,⟨Z1198,(R (zp true [7,41,55] [] 0 0 (by decide)) u72 72),Z1198,Z1198⟩,⟨(R (R (R Z1990 u101 101) u110 110) u118 118),(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),(R (R (R Z1990 u101 101) u110 110) u118 118),(R (R (R Z1990 u101 101) u110 110) u118 118)⟩,⟨(R u64 Z3070 64),(zp false [3,17,51] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z603,(R (R (zp true [25,28] [16] 1 0 (by decide)) u90 90) u93 93),(zp false [23,27,30] [] 0 0 (by decide)),Z603⟩,⟨Z1385,(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),Z1385,Z1385⟩,⟨(R Z2178 u58 58),(R (zp true [22,28,59] [] 0 0 (by decide)) u93 93),(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨Z3489,(zp false [5,17,18] [] 0 0 (by decide)),Z3489,Z3489⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),(zp true [35,55] [32] 0 1 (by decide)),(R (zp false [30,53,54] [] 0 0 (by decide)) u118 118),(R (R Z931 u84 84) u90 90)⟩,⟨Z1572,(zp true [14,22,59] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk49.1.1.2.2.2.2,(R (zp true [26,28,55] [] 0 0 (by decide)) u93 93),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3688,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 47 2 (by decide)),(R (zp false [9,17,53] [] 0 0 (by decide)) u118 118),bk65.1.1.2.1.1⟩,⟨Z992,(zp true [47,55] [32] 0 1 (by decide)),Z992,Z992⟩,⟨Z1606,(R (zp true [14,28,55] [] 0 0 (by decide)) u93 93),Z1606,Z1606⟩,⟨(R u122 bk113.2.1.1.1.1 122),(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),(R u122 bk113.2.1.1.1.1 122),(R u122 bk113.2.1.1.1.1 122)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [7,41] [16] 1 0 (by decide)) u72 72),(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u118 118),bk1.2.2.1.2.2.2⟩,⟨Z1148,(R (zp true [7,22,59] [] 0 0 (by decide)) u72 72),Z1148,Z1148⟩,⟨Z1849,(R (R (zp true [19,28,47] [] 0 0 (by decide)) u84 84) u93 93),Z1849,Z1849⟩,⟨(R (R Z2839 u117 117) u127 127),(zp true [37,47,55] [] 0 0 (by decide)),(R (R Z2839 u117 117) u127 127),(R (R Z2839 u117 117) u127 127)⟩⟩,⟨⟨Z469,(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),(zp false [18,23,54] [] 0 0 (by decide)),Z469⟩,⟨Z1222,(R (R (zp true [11,19,25] [] 0 0 (by decide)) u84 84) u90 90),Z1222,Z1222⟩,⟨(R (R Z2048 u101 101) u111 111),(zp true [21,31,47] [] 0 0 (by decide)),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨(R u64 Z3282 64),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(zp true [26,37] [32] 0 1 (by decide)),(R (zp false [24,27,53] [] 0 0 (by decide)) u118 118),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨Z1413,(zp true [11,37,47] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨Z2242,(zp true [22,47,55] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3547,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 54 2 (by decide)),(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.2⟩,⟨Z1008,(R (zp true [7,11,55] [] 0 0 (by decide)) u72 72),Z1008,Z1008⟩,⟨(R Z1646 u16 16),(zp true [14,37,41] [] 0 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2626,(R (zp true [28,41,47] [] 0 0 (by decide)) u93 93),Z2626,Z2626⟩⟩,⟨⟨(R u78 Z293 78),(R (zp true [11,25] [16] 1 0 (by decide)) u90 90),(zp false [17,20,30] [] 0 0 (by decide)),(R u78 Z293 78)⟩,⟨Z1165,(R (zp true [7,26,59] [] 0 0 (by decide)) u72 72),Z1165,Z1165⟩,⟨Z1877,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),Z1877,Z1877⟩,⟨(R u64 Z2857 64),(R (zp false [3,5,53] [] 0 0 (by decide)) u118 118),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [21,47] [16] 0 0 (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨Z1275,(zp true [11,21,37] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨Z2064,(zp true [21,38,55] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨Z3353,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z804 78),(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),(R u78 Z804 78)⟩,⟨Z1431,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z1431,Z1431⟩,⟨bk107.2.1.2.2.2.2,(R (zp true [25,31,37] [] 0 0 (by decide)) u90 90),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3601,(zp false [6,17,39] [] 0 0 (by decide)),Z3601,Z3601⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 62 0 (by decide)),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),bk65.2.1.1.2.2.2⟩,⟨(R (R Z1093 u93 93) u117 117),(R (R (zp true [7,19,26] [] 0 0 (by decide)) u72 72) u84 84),(R (R Z1093 u93 93) u117 117),(R (R Z1093 u93 93) u117 117)⟩,⟨Z1731,(R (zp true [19,21,31] [] 0 0 (by decide)) u84 84),Z1731,Z1731⟩,⟨Z2666,(zp true [31,37,59] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨Z343,(zp true [11,55] [32] 0 1 (by decide)),(zp false [17,24,54] [] 0 0 (by decide)),Z343⟩,⟨Z1184,(R (zp true [7,35,41] [] 0 0 (by decide)) u72 72),Z1184,Z1184⟩,⟨Z1949,(zp true [21,22,41] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨(R u126 (R u122 Z2989 122) 126),(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u126 (R u122 Z2989 122) 126),(R u126 (R u122 Z2989 122) 126)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [22,35] [32] 0 1 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R Z587 u16 16)⟩,⟨Z1319,(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),Z1319,Z1319⟩,⟨Z2092,(R (zp true [22,25,55] [] 0 0 (by decide)) u90 90),Z2092,Z2092⟩,⟨Z3433,(zp false [3,51,54] [] 0 0 (by decide)),Z3433,Z3433⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [31,41] [32] 0 1 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1471,(zp true [14,21,41] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨(R (R Z2457 u16 16) u47 47),(R (zp true [25,38,41] [] 0 0 (by decide)) u90 90),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3656,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z161,(R (zp true [7,22] [16] 1 0 (by decide)) u72 72),(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u118 118),Z161⟩,⟨Z1109,(R (zp true [7,21,37] [] 0 0 (by decide)) u72 72),Z1109,Z1109⟩,⟨Z1781,(R (zp true [19,22,59] [] 0 0 (by decide)) u84 84),Z1781,Z1781⟩,⟨Z2757,(zp true [35,38,41] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨Z366,(zp true [14,38] [32] 0 1 (by decide)),(zp false [17,33,39] [] 0 0 (by decide)),Z366⟩,⟨Z1202,(R (zp true [7,55,59] [] 0 0 (by decide)) u72 72),Z1202,Z1202⟩,⟨(R (R Z1995 u110 110) u118 118),(zp true [21,26,41] [] 0 0 (by decide)),(R (R Z1995 u110 110) u118 118),(R (R Z1995 u110 110) u118 118)⟩,⟨Z3087,(zp false [3,18,23] [] 0 0 (by decide)),Z3087,Z3087⟩⟩,⟨⟨Z609,(R (zp true [25,35] [16] 1 0 (by decide)) u90 90),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z609⟩,⟨Z1390,(R (zp true [11,28,47] [] 0 0 (by decide)) u93 93),Z1390,Z1390⟩,⟨(R (R Z2203 u105 105) u110 110),(zp true [22,31,47] [] 0 0 (by decide)),(R (R Z2203 u105 105) u110 110),(R (R Z2203 u105 105) u110 110)⟩,⟨Z3498,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),Z3498,Z3498⟩⟩,⟨⟨Z941,(zp true [35,59] [32] 0 1 (by decide)),Z941,Z941⟩,⟨Z1578,(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),Z1578,Z1578⟩,⟨bk113.1.1.1.1.2.2,(zp true [26,31,47] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3708,(zp false [6,30,54] [] 0 0 (by decide)),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 42 0 (by decide)),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk1.1.1.2.1.2.1⟩,⟨Z962,(zp true [37,55] [16] 1 0 (by decide)),Z962,Z962⟩,⟨Z1584,(R (zp true [14,25,55] [] 0 0 (by decide)) u90 90),Z1584,Z1584⟩,⟨(R (R (R u113 Z2521 113) u117 117) u121 121),(zp true [26,37,55] [] 0 0 (by decide)),(R (R (R u113 Z2521 113) u117 117) u121 121),(R (R (R u113 Z2521 113) u117 117) u121 121)⟩⟩,⟨⟨Z176,(R (zp true [7,26] [32] 0 1 (by decide)) u72 72),(R (R (zp false [15,24,53] [] 0 0 (by decide)) u16 16) u118 118),Z176⟩,⟨Z1114,(R (zp true [7,21,59] [] 0 0 (by decide)) u72 72),Z1114,Z1114⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [19,25,38] [] 0 0 (by decide)) u84 84) u90 90),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u63 Z2804 63),(zp true [35,41,59] [] 0 0 (by decide)),(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R Z377 u16 16),(zp true [14,55] [16] 1 0 (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),(R Z377 u16 16)⟩,⟨Z1209,(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),Z1209,Z1209⟩,⟨(R Z2018 u47 47),(R (zp true [21,28,35] [] 0 0 (by decide)) u93 93),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R Z3103 u128 128),(zp false [3,18,51] [] 0 0 (by decide)),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z614,(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),(zp false [23,30,39] [] 0 0 (by decide)),Z614⟩,⟨Z1395,(zp true [11,31,38] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk43.1.2.1.2.2.2,(zp true [22,35,55] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3506,(zp false [5,20,23] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 51 0 (by decide)),(zp false [9,23,24] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z997,(R (zp true [7,11,14] [] 0 0 (by decide)) u72 72),Z997,Z997⟩,⟨(R (R Z1624 u93 93) u127 127),(zp true [14,31,41] [] 0 0 (by decide)),(R (R Z1624 u93 93) u127 127),(R (R Z1624 u93 93) u127 127)⟩,⟨bk49.2.1.1.2.2.2,(R (zp true [28,35,41] [] 0 0 (by decide)) u93 93),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z263,(R (zp true [7,55] [32] 0 0 (by decide)) u72 72),(zp false [17,18,27] [] 0 0 (by decide)),Z263⟩,⟨Z1154,(R (R (zp true [7,25,37] [] 0 0 (by decide)) u72 72) u90 90),Z1154,Z1154⟩,⟨Z1862,(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),Z1862,Z1862⟩,⟨Z2844,(zp true [38,47,55] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R u78 Z492 78),(R (zp true [19,55] [32] 0 1 (by decide)) u84 84),(zp false [18,27,30] [] 0 0 (by decide)),(R u78 Z492 78)⟩,⟨Z1229,(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),Z1229,Z1229⟩,⟨Z2053,(zp true [21,35,41] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨Z3319,(zp false [3,24,27] [] 0 0 (by decide)),Z3319,Z3319⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(zp true [26,55] [16] 1 0 (by decide)),(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),(R (R Z748 u16 16) u47 47)⟩,⟨Z1419,(zp true [11,38,55] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [25,26,37] [] 0 0 (by decide)) u90 90),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3572,(zp false [5,30,54] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(m.conC 2 (by decide)),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk65.1.2.1.2.2.2⟩,⟨Z1044,(R (R (zp true [7,14,28] [] 0 0 (by decide)) u72 72) u93 93),Z1044,Z1044⟩,⟨(R Z1672 u94 94),(zp true [14,38,59] [] 0 0 (by decide)),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2645,(R (zp true [28,55,59] [] 0 0 (by decide)) u93 93),Z2645,Z2645⟩⟩,⟨⟨Z308,(zp true [11,31] [16] 1 0 (by decide)),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z308⟩,⟨Z1173,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u72 72) u93 93),Z1173,Z1173⟩,⟨Z1882,(R (zp true [19,41,55] [] 0 0 (by decide)) u84 84),Z1882,Z1882⟩,⟨Z2876,(zp false [3,6,39] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [21,55] [32] 0 1 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk107.1.1.2.1.1⟩,⟨(R (R (R Z1302 u90 90) u93 93) u121 121),(zp true [11,21,59] [] 0 0 (by decide)),(R (R (R Z1302 u90 90) u93 93) u121 121),(R (R (R Z1302 u90 90) u93 93) u121 121)⟩,⟨Z2069,(zp true [21,47,55] [] 0 0 (by decide)),Z2069,Z2069⟩,⟨Z3375,(zp false [3,30,39] [] 0 0 (by decide)),Z3375,Z3375⟩⟩,⟨⟨Z813,(R (zp true [28,59] [16] 1 0 (by decide)) u93 93),(R (zp false [27,39,53] [] 0 0 (by decide)) u118 118),Z813⟩,⟨Z1445,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Z1445,Z1445⟩,⟨Z2294,(R (zp true [25,31,59] [] 0 0 (by decide)) u90 90),Z2294,Z2294⟩,⟨Z3616,(zp false [6,18,54] [] 0 0 (by decide)),Z3616,Z3616⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 62 4 (by decide)),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk65.2.1.1.2.2.1⟩,⟨Z1098,(R (R (zp true [7,19,38] [] 0 0 (by decide)) u72 72) u84 84),Z1098,Z1098⟩,⟨Z1754,(R (zp true [19,21,55] [] 0 0 (by decide)) u84 84),Z1754,Z1754⟩,⟨(R Z2677 u84 84),(zp true [31,41,47] [] 0 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z348 u72 72),(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),(R (zp false [17,27,53] [] 0 0 (by decide)) u118 118),(R Z348 u72 72)⟩,⟨Z1189,(R (zp true [7,37,47] [] 0 0 (by decide)) u72 72),Z1189,Z1189⟩,⟨Z1960,(R (R (zp true [21,25,28] [] 0 0 (by decide)) u90 90) u93 93),Z1960,Z1960⟩,⟨(R u63 bk43.2.2.2.2.2.1 63),(zp false [3,17,18] [] 0 0 (by decide)),(R u63 bk43.2.2.2.2.2.1 63),(R u63 bk43.2.2.2.2.2.1 63)⟩⟩,⟨⟨Z592,(zp true [22,41] [32] 0 1 (by decide)),(R (zp false [20,30,53] [] 0 0 (by decide)) u118 118),Z592⟩,⟨Z1361,(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),Z1361,Z1361⟩,⟨(R Z2101 u72 72),(zp true [22,26,47] [] 0 0 (by decide)),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z3460,(R (zp false [5,6,53] [] 0 0 (by decide)) u118 118),Z3460,Z3460⟩⟩,⟨⟨Z898,(zp true [31,59] [16] 1 0 (by decide)),(R (R (zp false [29,53,54] [] 0 0 (by decide)) u94 94) u118 118),Z898⟩,⟨Z1520,(zp true [14,22,26] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨(R (R (R Z2485 u110 110) u111 111) u128 128),(R (zp true [25,41,55] [] 0 0 (by decide)) u90 90),(R (R (R Z2485 u110 110) u111 111) u128 128),(R (R (R Z2485 u110 110) u111 111) u128 128)⟩,⟨Z3674,(zp false [6,27,39] [] 0 0 (by decide)),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 42 5 (by decide)),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.1⟩,⟨(R Z983 u84 84),(zp true [38,47] [32] 0 1 (by decide)),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u63 Z1588 63),(zp true [14,26,47] [] 0 0 (by decide)),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨bk49.1.2.1.2.1,(zp true [26,41,55] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R (zp true [7,31] [16] 0 0 (by decide)) u72 72),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),(R (R Z190 u72 72) u84 84)⟩,⟨Z1127,(R (zp true [7,22,31] [] 0 0 (by decide)) u72 72),Z1127,Z1127⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [19,26,28] [] 0 0 (by decide)) u84 84) u93 93),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2820,(zp true [37,38,41] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [19,21] [16] 1 0 (by decide)) u84 84),(zp false [18,20,39] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨Z1215,(zp true [11,14,38] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z2029,(R (zp true [21,28,47] [] 0 0 (by decide)) u93 93),Z2029,Z2029⟩,⟨(R u64 (R u63 Z3269 63) 64),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [25,59] [16] 1 0 (by decide)) u90 90),(R (zp false [23,51,53] [] 0 0 (by decide)) u118 118),bk45.1.1.1.2.2.1⟩,⟨Z1401,(zp true [11,31,59] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk107.1.2.2.2.1.2,(zp true [22,37,55] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3521,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 51 5 (by decide)),(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.2⟩,⟨Z1001,(R (R (zp true [7,11,28] [] 0 0 (by decide)) u72 72) u93 93),Z1001,Z1001⟩,⟨(R u64 Z1629 64),(zp true [14,35,37] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.2.1.2.1.2.1,(R (zp true [28,37,41] [] 0 0 (by decide)) u93 93),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R Z271 u14 14),(zp true [11,14] [16] 1 0 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),(R Z271 u14 14)⟩,⟨Z1158,(R (R (zp true [7,25,55] [] 0 0 (by decide)) u72 72) u90 90),Z1158,Z1158⟩,⟨Z1867,(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),Z1867,Z1867⟩,⟨(R u64 Z2848 64),(zp true [41,55,59] [] 0 0 (by decide)),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [21,28] [16] 1 0 (by decide)) u93 93),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R u78 Z503 78)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2057,(zp true [21,37,38] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z3327,(zp false [3,27,30] [] 0 0 (by decide)),Z3327,Z3327⟩⟩,⟨⟨Z758,(R (zp true [28,35] [16] 1 0 (by decide)) u93 93),(R (zp false [24,30,53] [] 0 0 (by decide)) u118 118),Z758⟩,⟨Z1424,(zp true [11,41,59] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨bk43.2.1.1.2.2.1,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u90 90) u93 93),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3579,(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),Z3579,Z3579⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 8 (by decide)),(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.2.1⟩,⟨Z1065,(R (zp true [7,14,41] [] 0 0 (by decide)) u72 72),Z1065,Z1065⟩,⟨(R Z1676 u128 128),(zp true [14,47,55] [] 0 0 (by decide)),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨Z2650,(zp true [31,35,47] [] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨Z318,(zp true [11,38] [16] 1 0 (by decide)),(R (zp false [17,23,53] [] 0 0 (by decide)) u118 118),Z318⟩,⟨Z1177,(R (zp true [7,31,38] [] 0 0 (by decide)) u72 72),Z1177,Z1177⟩,⟨Z1886,(R (zp true [21,22,25] [] 0 0 (by decide)) u90 90),Z1886,Z1886⟩,⟨(R Z2889 u118 118),(zp false [3,9,39] [] 0 0 (by decide)),(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [22,26] [16] 1 0 (by decide)),(zp false [20,24,30] [] 0 0 (by decide)),bk107.1.1.1.2.2.2⟩,⟨Z1308,(zp true [11,22,35] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨Z2078,(R (R (zp true [22,25,28] [] 0 0 (by decide)) u90 90) u93 93),Z2078,Z2078⟩,⟨Z3388,(zp false [3,33,39] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨Z822,(zp true [31,35] [32] 0 0 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z822⟩,⟨(R (R Z1460 u84 84) u90 90),(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),(R (R Z1460 u84 84) u90 90),(R (R Z1460 u84 84) u90 90)⟩,⟨bk45.1.2.1.2.2.2,(R (zp true [25,35,55] [] 0 0 (by decide)) u90 90),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3633,(zp false [6,20,30] [] 0 0 (by decide)),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,(zp true [55] [16,32] 0 1 (by decide)),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),Z141⟩,⟨Z1102,(R (R (zp true [7,19,59] [] 0 0 (by decide)) u72 72) u84 84),Z1102,Z1102⟩,⟨Z1769,(R (R (zp true [19,22,28] [] 0 0 (by decide)) u84 84) u93 93),Z1769,Z1769⟩,⟨bk49.2.2.1.1.2.2,(zp true [31,47,59] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z354,(R (zp true [14,28] [32] 0 1 (by decide)) u93 93),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z354⟩,⟨Z1193,(R (zp true [7,38,55] [] 0 0 (by decide)) u72 72),Z1193,Z1193⟩,⟨Z1967,(R (zp true [21,25,38] [] 0 0 (by decide)) u90 90),Z1967,Z1967⟩,⟨(R (R Z3047 u121 121) u127 127),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R (R Z3047 u121 121) u127 127),(R (R Z3047 u121 121) u127 127)⟩⟩,⟨⟨Z597,(zp true [22,55] [32] 0 1 (by decide)),(zp false [23,24,39] [] 0 0 (by decide)),Z597⟩,⟨Z1371,(zp true [11,26,55] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2173,(R (zp true [22,28,41] [] 0 0 (by decide)) u93 93),Z2173,Z2173⟩,⟨Z3465,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z3465,Z3465⟩⟩,⟨⟨Z907,(zp true [35,41] [16] 1 0 (by decide)),(zp false [30,39,54] [] 0 0 (by decide)),Z907⟩,⟨(R Z1540 u14 14),(zp true [14,22,37] [] 0 0 (by decide)),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨bk49.1.1.1.2.2.1,(R (zp true [25,55,59] [] 0 0 (by decide)) u90 90),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3682,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.conC 4 (by decide)),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),bk65.1.1.2.1.2.1⟩,⟨Z988,(zp true [41,55] [32] 0 1 (by decide)),Z988,Z988⟩,⟨(R u63 Z1592 63),(R (zp true [14,28,35] [] 0 0 (by decide)) u93 93),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u122 bk113.1.2.2.1.2.1 122),(R (zp true [28,31,35] [] 0 0 (by decide)) u93 93),(R u122 bk113.1.2.2.1.2.1 122),(R u122 bk113.1.2.2.1.2.1 122)⟩⟩,⟨⟨Z194,(R (zp true [7,37] [32] 0 1 (by decide)) u72 72),(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),Z194⟩,⟨(R (R Z1145 u94 94) u118 118),(R (zp true [7,22,41] [] 0 0 (by decide)) u72 72),(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨Z1840,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),Z1840,Z1840⟩,⟨(R (R Z2835 u117 117) u127 127),(zp true [37,41,47] [] 0 0 (by decide)),(R (R Z2835 u117 117) u127 127),(R (R Z2835 u117 117) u127 127)⟩⟩,⟨⟨Z459,(R (R (zp true [19,28] [16] 1 0 (by decide)) u84 84) u93 93),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z459⟩,⟨Z1219,(zp true [11,14,59] [] 0 0 (by decide)),Z1219,Z1219⟩,⟨(R (R Z2044 u101 101) u111 111),(zp true [21,31,37] [] 0 0 (by decide)),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨(R u64 (R u63 Z3273 63) 64),(zp false [3,20,51] [] 0 0 (by decide)),(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u110 110),(zp true [26,31] [16] 1 0 (by decide)),(zp false [24,27,30] [] 0 0 (by decide)),(R (R u78 (R Z719 u77 77) 78) u110 110)⟩,⟨Z1410,(zp true [11,35,55] [] 0 0 (by decide)),Z1410,Z1410⟩,⟨bk107.1.2.1.2.2.1,(zp true [22,41,47] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3540,(R (zp false [5,27,53] [] 0 0 (by decide)) u118 118),Z3540,Z3540⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 53 4 (by decide)),(zp false [9,27,30] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1005,(R (zp true [7,11,38] [] 0 0 (by decide)) u72 72),Z1005,Z1005⟩,⟨(R u64 Z1638 64),(zp true [14,35,55] [] 0 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.2.1.1.1.2.2,(R (zp true [28,38,41] [] 0 0 (by decide)) u93 93),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R u78 Z282 78),(zp true [11,21] [32] 0 1 (by decide)),(zp false [17,20,24] [] 0 0 (by decide)),(R u78 Z282 78)⟩,⟨Z1162,(R (zp true [7,26,41] [] 0 0 (by decide)) u72 72),Z1162,Z1162⟩,⟨Z1874,(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),Z1874,Z1874⟩,⟨Z2852,(zp false [3,5,17] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [21,35] [16] 1 0 (by decide)),(R (R (zp false [18,29,53] [] 0 0 (by decide)) u94 94) u118 118),bk43.1.1.1.1.2.2⟩,⟨(R (R Z1253 u72 72) u84 84),(R (zp true [11,21,28] [] 0 0 (by decide)) u93 93),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2061,(zp true [21,37,59] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨Z3339,(R (zp false [3,27,53] [] 0 0 (by decide)) u118 118),Z3339,Z3339⟩⟩,⟨⟨(R (R Z774 u77 77) u111 111),(R (zp true [28,38] [16] 1 0 (by decide)) u93 93),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),(R (R Z774 u77 77) u111 111)⟩,⟨Z1428,(R (zp true [14,19,21] [] 0 0 (by decide)) u84 84),Z1428,Z1428⟩,⟨bk107.2.1.2.2.1.1,(R (R (zp true [25,28,55] [] 0 0 (by decide)) u90 90) u93 93),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3591,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z3591,Z3591⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 0 (by decide)),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),bk1.2.1.1.2.1.2⟩,⟨(R Z1089 u93 93),(R (R (zp true [7,19,21] [] 0 0 (by decide)) u72 72) u84 84),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (R (zp true [19,21,25] [] 0 0 (by decide)) u84 84) u90 90),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨Z2659,(zp true [31,37,41] [] 0 0 (by decide)),Z2659,Z2659⟩⟩,⟨⟨Z340,(zp true [11,55] [16] 0 0 (by decide)),(zp false [17,24,33] [] 0 0 (by decide)),Z340⟩,⟨Z1181,(R (zp true [7,31,59] [] 0 0 (by decide)) u72 72),Z1181,Z1181⟩,⟨bk45.1.1.2.2.1,(zp true [21,22,35] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R (R Z2916 u58 58) u61 61),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R (R Z2916 u58 58) u61 61),(R (R Z2916 u58 58) u61 61)⟩⟩,⟨⟨Z568,(zp true [22,31] [16] 1 0 (by decide)),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z568⟩,⟨Z1313,(zp true [11,22,55] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨Z2086,(R (zp true [22,25,38] [] 0 0 (by decide)) u90 90),Z2086,Z2086⟩,⟨Z3395,(R (zp false [3,39,53] [] 0 0 (by decide)) u118 118),Z3395,Z3395⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [31,38] [16] 1 0 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R Z1465 u84 84) u90 90),(zp true [14,21,35] [] 0 0 (by decide)),(R (R Z1465 u84 84) u90 90),(R (R Z1465 u84 84) u90 90)⟩,⟨bk45.2.2.1.1.1,(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3652,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z158,(R (zp true [7,14] [16] 1 0 (by decide)) u72 72),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),Z158⟩,⟨Z1106,(R (R (zp true [7,21,28] [] 0 0 (by decide)) u72 72) u93 93),Z1106,Z1106⟩,⟨Z1778,(R (zp true [19,22,41] [] 0 0 (by decide)) u84 84),Z1778,Z1778⟩,⟨Z2750,(zp true [35,37,47] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨Z360,(zp true [14,35] [32] 0 1 (by decide)),(zp false [17,30,39] [] 0 0 (by decide)),Z360⟩,⟨Z1199,(R (zp true [7,41,59] [] 0 0 (by decide)) u72 72),Z1199,Z1199⟩,⟨(R (R Z1991 u101 101) u110 110),(R (zp true [21,25,59] [] 0 0 (by decide)) u90 90),(R (R Z1991 u101 101) u110 110),(R (R Z1991 u101 101) u110 110)⟩,⟨(R Z3076 u58 58),(R (zp false [3,17,53] [] 0 0 (by decide)) u118 118),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨Z605,(R (R (zp true [25,28] [32] 0 1 (by decide)) u90 90) u93 93),(zp false [23,27,39] [] 0 0 (by decide)),Z605⟩,⟨Z1387,(R (zp true [11,28,37] [] 0 0 (by decide)) u93 93),Z1387,Z1387⟩,⟨(R Z2179 u58 58),(zp true [22,31,35] [] 0 0 (by decide)),(R Z2179 u58 58),(R Z2179 u58 58)⟩,⟨Z3491,(zp false [5,17,20] [] 0 0 (by decide)),Z3491,Z3491⟩⟩,⟨⟨(R Z932 u84 84),(zp true [35,59] [16] 0 0 (by decide)),(R (zp false [33,39,53] [] 0 0 (by decide)) u118 118),(R Z932 u84 84)⟩,⟨Z1573,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z1573,Z1573⟩,⟨bk49.1.2.1.1.2.1,(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨Z3690,(zp false [6,30,33] [] 0 0 (by decide)),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 47 3 (by decide)),(zp false [9,18,24] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z993,(zp true [47,59] [32] 0 1 (by decide)),Z993,Z993⟩,⟨Z1615,(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),Z1615,Z1615⟩,⟨(R u122 bk113.1.2.2.2.2.2 122),(R (zp true [28,31,47] [] 0 0 (by decide)) u93 93),(R u122 bk113.1.2.2.2.2.2 122),(R u122 bk113.1.2.2.2.2.2 122)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [7,41] [32] 0 1 (by decide)) u72 72),(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.1.2⟩,⟨Z1149,(R (R (zp true [7,25,26] [] 0 0 (by decide)) u72 72) u90 90),Z1149,Z1149⟩,⟨Z1850,(R (R (zp true [19,28,55] [] 0 0 (by decide)) u84 84) u93 93),Z1850,Z1850⟩,⟨Z2840,(zp true [37,47,59] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨Z473,(R (zp true [19,38] [32] 0 1 (by decide)) u84 84),(zp false [18,24,27] [] 0 0 (by decide)),Z473⟩,⟨Z1223,(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),Z1223,Z1223⟩,⟨Z2049,(zp true [21,31,55] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R u64 Z3284 64),(zp false [3,23,33] [] 0 0 (by decide)),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u94 94) u110 110),(zp true [26,38] [32] 0 1 (by decide)),(zp false [24,27,54] [] 0 0 (by decide)),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1414,(zp true [11,37,55] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨bk43.2.1.2.1.2.2,(zp true [22,47,59] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3551,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z3551,Z3551⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 3 (by decide)),(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.2.1⟩,⟨Z1009,(R (zp true [7,11,59] [] 0 0 (by decide)) u72 72),Z1009,Z1009⟩,⟨Z1656,(zp true [14,37,47] [] 0 0 (by decide)),Z1656,Z1656⟩,⟨Z2628,(R (zp true [28,41,55] [] 0 0 (by decide)) u93 93),Z2628,Z2628⟩⟩,⟨⟨(R Z296 u72 72),(zp true [11,26] [16] 1 0 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),(R Z296 u72 72)⟩,⟨Z1166,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u72 72) u93 93),Z1166,Z1166⟩,⟨Z1878,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),Z1878,Z1878⟩,⟨(R u64 Z2858 64),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [21,47] [16] 1 0 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),bk107.1.1.1.2.1.1⟩,⟨Z1276,(zp true [11,21,38] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨Z2065,(zp true [21,38,59] [] 0 0 (by decide)),Z2065,Z2065⟩,⟨Z3357,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z806 78),(R (zp true [28,47] [16] 1 0 (by decide)) u93 93),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u94 94) u118 118),(R u78 Z806 78)⟩,⟨Z1432,(R (R (zp true [14,19,28] [] 0 0 (by decide)) u84 84) u93 93),Z1432,Z1432⟩,⟨bk107.2.1.2.2.1.2,(R (zp true [25,31,38] [] 0 0 (by decide)) u90 90),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3604,(R (zp false [6,17,53] [] 0 0 (by decide)) u118 118),Z3604,Z3604⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(m.conC 6 (by decide)),(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),bk65.2.1.2.1.1⟩,⟨(R (R Z1094 u93 93) u117 117),(R (R (R (zp true [7,19,28] [] 0 0 (by decide)) u72 72) u84 84) u93 93),(R (R Z1094 u93 93) u117 117),(R (R Z1094 u93 93) u117 117)⟩,⟨Z1742,(R (zp true [19,21,35] [] 0 0 (by decide)) u84 84),Z1742,Z1742⟩,⟨Z2668,(zp true [31,38,41] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨Z344,(zp true [11,59] [16] 1 0 (by decide)),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z344⟩,⟨Z1185,(R (zp true [7,35,47] [] 0 0 (by decide)) u72 72),Z1185,Z1185⟩,⟨Z1950,(zp true [21,22,47] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨(R u122 (R (R Z2996 u90 90) u121 121) 122),(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),(R u122 (R (R Z2996 u90 90) u121 121) 122),(R u122 (R (R Z2996 u90 90) u121 121) 122)⟩⟩,⟨⟨(R Z588 u16 16),(zp true [22,37] [16] 1 0 (by decide)),(R (R (zp false [20,29,53] [] 0 0 (by decide)) u94 94) u118 118),(R Z588 u16 16)⟩,⟨Z1321,(R (zp true [11,25,38] [] 0 0 (by decide)) u90 90),Z1321,Z1321⟩,⟨(R Z2097 u72 72),(R (zp true [22,25,59] [] 0 0 (by decide)) u90 90),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z3434,(R (zp false [3,53,54] [] 0 0 (by decide)) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [31,47] [16] 1 0 (by decide)),(R (R (zp false [29,39,53] [] 0 0 (by decide)) u94 94) u118 118),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1477,(zp true [14,21,47] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨Z2479,(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),Z2479,Z2479⟩,⟨Z3660,(zp false [6,24,30] [] 0 0 (by decide)),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z162,(R (zp true [7,22] [32] 0 1 (by decide)) u72 72),(R (zp false [15,24,27] [] 0 0 (by decide)) u16 16),Z162⟩,⟨Z1110,(R (zp true [7,21,38] [] 0 0 (by decide)) u72 72),Z1110,Z1110⟩,⟨Z1782,(R (R (R (zp true [19,25,28] [] 0 0 (by decide)) u84 84) u90 90) u93 93),Z1782,Z1782⟩,⟨Z2787,(zp true [35,38,47] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z369,(zp true [14,41] [16] 1 0 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),Z369⟩,⟨Z1203,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),Z1203,Z1203⟩,⟨Z1996,(zp true [21,26,47] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R u122 Z3092 122),(zp false [3,18,27] [] 0 0 (by decide)),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z610,(R (zp true [25,37] [16] 1 0 (by decide)) u90 90),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z610⟩,⟨Z1391,(R (zp true [11,28,55] [] 0 0 (by decide)) u93 93),Z1391,Z1391⟩,⟨bk43.1.2.2.2.2.1,(zp true [22,31,55] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z3500,(zp false [5,17,30] [] 0 0 (by decide)),Z3500,Z3500⟩⟩,⟨⟨Z957,(zp true [37,38] [32] 0 1 (by decide)),Z957,Z957⟩,⟨(R u63 Z1579 63),(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨bk113.1.1.1.1.2.1,(zp true [26,31,55] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3710,(zp false [6,33,39] [] 0 0 (by decide)),Z3710,Z3710⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
