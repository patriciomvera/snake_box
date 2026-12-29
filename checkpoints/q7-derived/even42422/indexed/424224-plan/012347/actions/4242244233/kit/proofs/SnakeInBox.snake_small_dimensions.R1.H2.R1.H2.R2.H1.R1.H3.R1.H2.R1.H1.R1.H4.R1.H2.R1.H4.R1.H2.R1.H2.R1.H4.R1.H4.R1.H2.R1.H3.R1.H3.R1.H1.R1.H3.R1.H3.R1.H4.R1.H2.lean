import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s32428 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 214357) (lf 3589) (lf 3589)) (node (lf 31451858058) (lf 17070110579740) (lf 31451858058) (lf 31451858058)) (node (lf 8318658068976836) (lf 15352409923644) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 33872465) (lf 12941289091108) (lf 33872465) (lf 33872465))) (node (node (lf 52761223) (lf 14044985595928) (lf 52761223) (lf 52761223)) (node (lf 32932981427) (lf 12531129150516) (lf 32932981427) (lf 32932981427)) (node (lf 126681) (lf 8315762161771528) (lf 126681) (lf 126681)) (node (lf 6777925770114281528) (lf 7331291494119466) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 7400970914441363) (lf 51167296) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 17205417301146) (lf 17070110589006) (lf 17205417301146) (lf 17205417301146)) (node (lf 58043085) (lf 12250872046604) (lf 58043085) (lf 58043085)) (node (lf 9024756340350174) (lf 17624163474488) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 5155429569463331854) (lf 14039199553560) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 54366919) (lf 15348377084964) (lf 54366919) (lf 54366919)) (node (lf 62770855) (lf 6274108103346196) (lf 62770855) (lf 62770855)) (lf 218397))) (node (node (node (lf 83595) (lf 221537) (lf 83595) (lf 83595)) (node (lf 8468059663) (lf 17475986545694) (lf 8468059663) (lf 8468059663)) (node (lf 7825252091006094) (lf 16246167885892) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 125557) (lf 8316590553594916) (lf 125557) (lf 125557))) (node (node (lf 40704651) (lf 27423184924) (lf 40704651) (lf 40704651)) (node (lf 8470687271) (lf 17478939361332) (lf 8470687271) (lf 8470687271)) (node (lf 23374361) (lf 9020686559381512) (lf 23374361) (lf 23374361)) (node (lf 66451187) (lf 8390121199556650) (lf 66451187) (lf 66451187))) (node (node (lf 28635900549) (lf 28505325652) (lf 28635900549) (lf 28635900549)) (node (lf 8740695599) (lf 14311926571016) (lf 8740695599) (lf 8740695599)) (node (lf 6381115388755739682) (lf 8175712404011020) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 33880697) (lf 8319479992864828) (lf 33880697) (lf 33880697))) (node (node (lf 17054233) (lf 17338547059740) (lf 17054233) (lf 17054233)) (node (lf 28104298181) (lf 16795915315236) (lf 28104298181) (lf 28104298181)) (node (lf 120427) (lf 8315763772384276) (lf 120427) (lf 120427)) (lf 202023))) (node (node (node (lf 37032581) (lf 219505) (lf 37032581) (lf 37032581)) (node (lf 47539859) (lf 13765126950942) (lf 47539859) (lf 47539859)) (node (lf 54894285) (lf 9638995040264) (lf 54894285) (lf 54894285)) (node (lf 33484557013) (lf 8601226628356132) (lf 33484557013) (lf 33484557013))) (node (node (lf 53811845) (lf 13765814292510) (lf 53811845) (lf 53811845)) (node (lf 16255315509) (lf 14595394670656) (lf 16255315509) (lf 16255315509)) (node (lf 42571) (lf 5780426305054732) (lf 42571) (lf 42571)) (node (lf 34560407285) (lf 9020142440708146) (lf 34560407285) (lf 34560407285))) (node (node (lf 41758343) (lf 14039194286104) (lf 41758343) (lf 41758343)) (node (lf 17071677) (lf 14523737072652) (lf 17071677) (lf 17071677)) (node (lf 8530729332999330) (lf 8601223407130636) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 197891) (lf 9023580830489668) (lf 197891) (lf 197891))) (node (node (lf 13912581) (lf 14042952394780) (lf 13912581) (lf 13912581)) (node (lf 53843595) (lf 15352405205034) (lf 53843595) (lf 53843595)) (node (lf 32823885) (lf 9020275853130772) (lf 32823885) (lf 32823885)) (lf 198969))) (node (node (node (lf 39654023) (lf 212349) (lf 39654023) (lf 39654023)) (node (lf 15717393957) (lf 28476211246) (lf 15717393957) (lf 15717393957)) (node (lf 29718055573) (lf 6625950216243208) (lf 29718055573) (lf 29718055573)) (node (lf 66974455) (lf 8597928361883686) (lf 66974455) (lf 66974455))) (node (node (lf 73357) (lf 26220199990) (lf 73357) (lf 73357)) (node (lf 65896125) (lf 17345794844736) (lf 65896125) (lf 65896125)) (node (lf 108187) (lf 8385169370662924) (lf 108187) (lf 108187)) (node (lf 9024618900871388) (lf 16380497262648) (lf 9024618900871388) (lf 9024618900871388))) (node (node (lf 29031213192) (lf 6415945641256984) (lf 29031213192) (lf 29031213192)) (node (lf 5840189336935760900) (lf 15346492262414) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64346853) (lf 13075775778830) (lf 64346853) (lf 64346853)) (lf 208137)) (node (node (lf 15829951136902) (lf 28476211228) (lf 15829951136902) (lf 15829951136902)) (node (lf 5984586550283110412) (lf 17620552712242) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 6597710727469374510) (lf 6626366291203108) (lf 6597710727469374510) (lf 6597710727469374510)) (lf 209221)))) (node (node (node (node (lf 9739) (lf 210263) (lf 9739) (lf 9739)) (node (lf 16012813) (lf 17070915889180) (lf 16012813) (lf 16012813)) (node (lf 8318657665534092) (lf 16247776401468) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 25303559753808) (lf 15964957601828) (lf 25303559753808) (lf 25303559753808))) (node (node (lf 40178309) (lf 17480959458328) (lf 40178309) (lf 40178309)) (node (lf 25414683285) (lf 14592710311988) (lf 25414683285) (lf 25414683285)) (node (lf 108183) (lf 6697968228399112) (lf 108183) (lf 108183)) (node (lf 34559355609) (lf 8597928898754602) (lf 34559355609) (lf 34559355609))) (node (node (lf 11422413333) (lf 33874049088) (lf 11422413333) (lf 11422413333)) (node (lf 16794286645) (lf 17350626701408) (lf 16794286645) (lf 16794286645)) (node (lf 49759) (lf 8597237677450252) (lf 49759) (lf 49759)) (node (lf 8989227831901374) (lf 8316593774820412) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 25677344399) (lf 17337741787160) (lf 25677344399) (lf 25677344399)) (node (lf 54365831) (lf 15349719267364) (lf 54365831) (lf 54365831)) (node (lf 119401) (lf 8314801699702804) (lf 119401) (lf 119401)) (lf 215327))) (node (node (node (lf 6836920372497540) (lf 199017) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 14914706983) (lf 12528176360478) (lf 14914706983) (lf 14914706983)) (node (lf 107089) (lf 16247781644368) (lf 107089) (lf 107089)) (node (lf 16271059509) (lf 8176265381054500) (lf 16271059509) (lf 16271059509))) (node (node (lf 44899979) (lf 28505319452) (lf 44899979) (lf 44899979)) (node (lf 5588619561984085014) (lf 14592978747446) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 31765065) (lf 8599298724896776) (lf 31765065) (lf 31765065)) (node (lf 66975467) (lf 9023989657692202) (lf 66975467) (lf 66975467))) (node (node (lf 14592727393412) (lf 33874049120) (lf 14592727393412) (lf 14592727393412)) (node (lf 17062723119) (lf 15971274248200) (lf 17062723119) (lf 17062723119)) (node (lf 117443) (lf 9020137340434444) (lf 117443) (lf 117443)) (node (lf 33880641) (lf 8390123615475772) (lf 33880641) (lf 33880641))) (node (node (lf 19799807113240) (lf 16800796) (lf 19799807113240) (lf 19799807113240)) (node (lf 31329718981) (lf 14522670142502) (lf 31329718981) (lf 31329718981)) (node (lf 65919723) (lf 13076581085204) (lf 65919723) (lf 65919723)) (lf 199979))) (node (node (node (lf 39131781) (lf 207221) (lf 39131781) (lf 39131781)) (node (lf 63794867) (lf 14589760677918) (lf 63794867) (lf 63794867)) (node (lf 43603) (lf 8313150821636104) (lf 43603) (lf 43603)) (node (lf 34021427893) (lf 9023988852385828) (lf 34021427893) (lf 34021427893))) (node (node (lf 10615537167) (lf 26220194862) (lf 10615537167) (lf 10615537167)) (node (lf 8739121689) (lf 14595931543616) (lf 8739121689) (lf 8739121689)) (node (lf 6237280849675981850) (lf 7328538688497676) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 34023008957) (lf 8319478650687538) (lf 34023008957) (lf 34023008957))) (node (node (lf 78361) (lf 17062862796824) (lf 78361) (lf 78361)) (node (lf 17331157561) (lf 15349712975884) (lf 17331157561) (lf 17331157561)) (node (lf 27576901) (lf 5992632319232014) (lf 27576901) (lf 27576901)) (node (lf 203659) (lf 8390126299830352) (lf 203659) (lf 203659))) (node (node (lf 60123813) (lf 17066620905500) (lf 60123813) (lf 60123813)) (node (lf 8247326714725514) (lf 16383600024618) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 34019333837) (lf 9021512803721236) (lf 34019333837) (lf 34019333837)) (lf 209815))) (node (node (node (lf 43855495) (lf 210303) (lf 43855495) (lf 43855495)) (node (lf 15719494197) (lf 34124365870) (lf 15719494197) (lf 15719494197)) (node (lf 7755433910044820) (lf 8314800089090056) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 64874167) (lf 6626916852327466) (lf 64874167) (lf 64874167))) (node (node (lf 107151) (lf 17343528368182) (lf 107151) (lf 107151)) (node (lf 65895083) (lf 34124382272) (lf 65895083) (lf 65895083)) (node (lf 8811378329097370) (lf 6626088192068620) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 8918858818762940) (lf 17617720998968) (lf 8918858818762940) (lf 8918858818762940))) (node (node (lf 41760395) (lf 12527362665496) (lf 41760395) (lf 41760395)) (node (lf 30791799493) (lf 17622153887758) (lf 30791799493) (lf 30791799493)) (node (lf 64342693) (lf 6909075267811342) (lf 64342693) (lf 64342693)) (lf 197903)) (node (node (lf 119463) (lf 34124365852) (lf 119463) (lf 119463)) (node (lf 31863445189) (lf 29980392504) (lf 31863445189) (lf 31863445189)) (node (lf 32139496654) (lf 8315216164049956) (lf 32139496654) (lf 32139496654)) (lf 211277)))) (node (node (node (node (lf 75397) (lf 210267) (lf 75397) (lf 75397)) (node (lf 28604965) (lf 33855422492) (lf 28604965) (lf 28604965)) (node (lf 6020685853485732934) (lf 16797532219452) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 32303731) (lf 6697971986495524) (lf 32303731) (lf 32303731))) (node (node (lf 52769417) (lf 51141660) (lf 52769417) (lf 52769417)) (node (lf 12943601780884) (lf 7261748725321780) (lf 12943601780884) (lf 12943601780884)) (node (lf 126663) (lf 8316449356544008) (lf 126663) (lf 126663)) (node (lf 17625670871256) (lf 8176266186360874) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 4974933053048890372) (lf 17344202864712) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 16017949) (lf 14518635730952) (lf 16017949) (lf 16017949)) (node (lf 114383) (lf 13487825776652) (lf 114383) (lf 114383)) (node (lf 17347443297) (lf 8317006091683900) (lf 17347443297) (lf 17347443297))) (node (node (lf 15281266961550) (lf 12528165338140) (lf 15281266961550) (lf 15281266961550)) (node (lf 14112034373) (lf 14527769911332) (lf 14112034373) (lf 14112034373)) (node (lf 33481412297) (lf 6274520420209684) (lf 33481412297) (lf 33481412297)) (lf 205089))) (node (node (node (lf 9703941) (lf 209257) (lf 9703941) (lf 9703941)) (node (lf 91699) (lf 14039999610910) (lf 91699) (lf 91699)) (node (lf 13040393801) (lf 16799283079276) (lf 13040393801) (lf 13040393801)) (node (lf 6705727369733253172) (lf 8388196248887332) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 7118946179815563) (lf 33337176092) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 25683644055) (lf 14043226085430) (lf 25683644055) (lf 25683644055)) (node (lf 56994457) (lf 8601222870259720) (lf 56994457) (lf 56994457)) (node (lf 129661) (lf 16241715605554) (lf 129661) (lf 129661))) (node (node (lf 14433815) (lf 17488084270200) (lf 14433815) (lf 14433815)) (node (lf 17062194719) (lf 17622152314888) (lf 17062194719) (lf 17062194719)) (node (lf 118467) (lf 8177086793555980) (lf 118467) (lf 118467)) (node (lf 17345856065) (lf 9023992073611324) (lf 17345856065) (lf 17345856065))) (node (node (lf 20003) (lf 28476202012) (lf 20003) (lf 20003)) (node (lf 8177095005538440) (lf 14523744937002) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62772939) (lf 16375128551444) (lf 62772939) (lf 62772939)) (lf 197939))) (node (node (node (lf 51718789) (lf 214393) (lf 51718789) (lf 51718789)) (node (lf 8202250803) (lf 12531118139438) (lf 8202250803) (lf 8202250803)) (node (lf 108179) (lf 6624850704607240) (lf 108179) (lf 108179)) (node (lf 8883537143507124) (lf 12941557526566) (lf 8883537143507124) (lf 8883537143507124))) (node (node (lf 41754251) (lf 51167278) (lf 41754251) (lf 41754251)) (node (lf 10981929802819608) (lf 17482160576576) (lf 10981929802819608) (lf 10981929802819608)) (node (lf 128733) (lf 6274107029604364) (lf 128733) (lf 128733)) (node (lf 34560404157) (lf 9023440975616050) (lf 34560404157) (lf 34560404157))) (node (node (lf 14955017) (lf 10878095211544) (lf 14955017) (lf 14955017)) (node (lf 35395) (lf 16246153205772) (lf 35395) (lf 35395)) (node (lf 28625445) (lf 8314800894396430) (lf 28625445) (lf 28625445)) (node (lf 209815) (lf 8601235755161704) (lf 209815) (lf 209815))) (node (node (lf 13838868007) (lf 14043220831260) (lf 13838868007) (lf 13838868007)) (node (lf 14651005453) (lf 28366630962) (lf 14651005453) (lf 14651005453)) (node (lf 31871060172) (lf 9023436949084180) (lf 31871060172) (lf 31871060172)) (lf 217409))) (node (node (node (lf 18145165446148) (lf 217471) (lf 18145165446148) (lf 18145165446148)) (node (lf 8201194005) (lf 27674057774) (lf 8201194005) (lf 8201194005)) (node (lf 45639) (lf 11700579357704) (lf 45639) (lf 45639)) (node (lf 127609) (lf 12942094397482) (lf 127609) (lf 127609))) (node (node (lf 27954583688) (lf 27431573568) (lf 27954583688) (lf 27954583688)) (node (lf 65896107) (lf 7262026287585352) (lf 65896107) (lf 65896107)) (node (lf 32817757) (lf 6626363069977612) (lf 32817757) (lf 32817757)) (node (lf 6886012574028577854) (lf 15970863194168) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 16005659) (lf 14039194304536) (lf 16005659) (lf 16005659)) (node (lf 30789700229) (lf 28358766612) (lf 30789700229) (lf 30789700229)) (node (lf 27577895) (lf 8386818906552334) (lf 27577895) (lf 27577895)) (lf 199957)) (node (node (lf 61164169) (lf 26868748316) (lf 61164169) (lf 61164169)) (node (lf 31864494789) (lf 32804497464) (lf 31864494789) (lf 31864494789)) (node (lf 29153897) (lf 12254093272100) (lf 29153897) (lf 29153897)) (lf 210255)))) (node (node (node (node (lf 75399) (lf 215393) (lf 75399) (lf 75399)) (node (lf 20630354282508) (lf 17488603052060) (lf 20630354282508) (lf 20630354282508)) (node (lf 6020685853350202382) (lf 16247776925758) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 64349875) (lf 8316453114640420) (lf 64349875) (lf 64349875))) (node (node (lf 3938827) (lf 42762268) (lf 3938827) (lf 3938827)) (node (lf 8597930391455892) (lf 14180396604468) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 111193) (lf 7331424369671176) (lf 111193) (lf 111193)) (node (lf 128635) (lf 8388197054193706) (lf 128635) (lf 128635))) (node (node (lf 28635900563) (lf 17482178690124) (lf 28635900563) (lf 28635900563)) (node (lf 11126791401138204) (lf 14525078206472) (lf 11126791401138204) (lf 11126791401138204)) (node (lf 6345578553394901072) (lf 17611010109452) (lf 6345578553394901072) (lf 6345578553394901072)) (node (lf 17347441217) (lf 8317830725410876) (lf 17347441217) (lf 17347441217))) (node (node (lf 25443869) (lf 14177439071260) (lf 25443869) (lf 25443869)) (node (lf 14112033289) (lf 16246159497252) (lf 14112033289) (lf 14112033289)) (node (lf 65393381) (lf 9018901463585812) (lf 65393381) (lf 65393381)) (lf 207141))) (node (node (node (lf 18094597) (lf 213361) (lf 18094597) (lf 18094597)) (node (lf 10774259140945442) (lf 17063668121630) (lf 10774259140945442) (lf 10774259140945442)) (node (lf 21273161) (lf 17624185241710) (lf 21273161) (lf 21273161)) (node (lf 34021435061) (lf 8389845516341284) (lf 34021435061) (lf 34021435061))) (node (node (lf 7608837) (lf 34142485532) (lf 7608837) (lf 7608837)) (node (lf 16929599868054) (lf 17341768319030) (lf 16929599868054) (lf 16929599868054)) (node (lf 17071611154584) (lf 5780013988191244) (lf 17071611154584) (lf 17071611154584)) (node (lf 6849983639570143292) (lf 7331292567861298) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 40185479) (lf 12389920552984) (lf 40185479) (lf 40185479)) (node (lf 66944671) (lf 15346491738124) (lf 66944671) (lf 66944671)) (node (lf 120483) (lf 8319473550413836) (lf 120483) (lf 120483)) (node (lf 34560669944) (lf 9021519246172228) (lf 34560669944) (lf 34560669944))) (node (node (lf 85667) (lf 34124356636) (lf 85667) (lf 85667)) (node (lf 104011) (lf 15349720840234) (lf 104011) (lf 104011)) (node (lf 8812479994762410) (lf 8175713477752852) (lf 8812479994762410) (lf 8812479994762410)) (lf 220469))) (node (node (node (lf 3936775) (lf 221561) (lf 3936775) (lf 3936775)) (node (lf 8201201189) (lf 24452820014) (lf 8201201189) (lf 8201201189)) (node (lf 6128138514200037396) (lf 9017388024473608) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 33354359) (lf 7331290957248550) (lf 33354359) (lf 33354359))) (node (node (lf 54345359) (lf 24201953332) (lf 54345359) (lf 54345359)) (node (lf 10985779033827352) (lf 17344989535296) (lf 10985779033827352) (lf 10985779033827352)) (node (lf 128735) (lf 6907425731921932) (lf 128735) (lf 128735)) (node (lf 34021432029) (lf 13494268229688) (lf 34021432029) (lf 34021432029))) (node (node (lf 14863981684872) (lf 8877339877325848) (lf 14863981684872) (lf 14863981684872)) (node (lf 100933) (lf 16795909023756) (lf 100933) (lf 100933)) (node (lf 62247653) (lf 6626363338413070) (lf 62247653) (lf 62247653)) (node (lf 200969) (lf 9023586199198828) (lf 200969) (lf 200969))) (node (node (lf 10351222038742022) (lf 17341768297500) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 5984022775292528652) (lf 16246163167282) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 33349199) (lf 8596416264948772) (lf 33349199) (lf 33349199)) (lf 200005))) (node (node (node (lf 18151611830790) (lf 26212326424) (lf 18151611830790) (lf 18151611830790)) (node (lf 5552520258781471764) (lf 33855422510) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 6165082517612825622) (lf 8174474916549640) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 17345860153) (lf 16790399774762) (lf 17345860153) (lf 17345860153))) (node (node (lf 47000211) (lf 28505319488) (lf 47000211) (lf 47000211)) (node (lf 17205419926698) (lf 14595934693452) (lf 17205419926698) (lf 17205419926698)) (node (lf 24422941) (lf 8315212942824460) (lf 24422941) (lf 24422941)) (node (lf 34560931519) (lf 16248963387448) (lf 34560931519) (lf 34560931519))) (node (node (lf 8194894349) (lf 17062862815256) (lf 8194894349) (lf 8194894349)) (node (lf 8036632260609156) (lf 17622155460628) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64869095) (lf 8317824551395342) (lf 64869095) (lf 64869095)) (lf 211229)) (node (node (lf 12342795) (lf 27405621276) (lf 12342795) (lf 12342795)) (node (lf 31867640517) (lf 15349993995324) (lf 31867640517) (lf 31867640517)) (node (lf 29151825) (lf 7330603494040612) (lf 29151825) (lf 29151825)) (lf 218447))))) (node (node (node (node (node (lf 5637) (lf 217429) (lf 5637) (lf 5637)) (node (lf 16012837) (lf 17344989535260) (lf 16012837) (lf 16012837)) (node (lf 7754883078391948) (lf 15971287879740) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 33870417) (lf 13078728568868) (lf 33870417) (lf 33870417))) (node (node (lf 40178311) (lf 21917384728) (lf 40178311) (lf 40178311)) (node (lf 24340417173) (lf 8738255413472308) (lf 24340417173) (lf 24340417173)) (node (lf 111255) (lf 12937530994696) (lf 111255) (lf 111255)) (node (lf 6777925769845846072) (lf 8175716430542890) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 76309) (lf 33328787520) (lf 76309) (lf 76309)) (node (lf 96829) (lf 17482429022286) (lf 96829) (lf 96829)) (node (lf 66435797) (lf 6626912825795596) (lf 66435797) (lf 66435797)) (node (lf 9024756340341950) (lf 17624968783928) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 21381328527) (lf 14176638508056) (lf 21381328527) (lf 21381328527)) (node (lf 60658375) (lf 28362960932) (lf 60658375) (lf 60658375)) (node (lf 64868007) (lf 11289873106964) (lf 64868007) (lf 64868007)) (lf 220445))) (node (node (node (lf 99979) (lf 197987) (lf 99979) (lf 99979)) (node (lf 14914706987) (lf 12390729017374) (lf 14914706987) (lf 14914706987)) (node (lf 8389164252632206) (lf 17620557430852) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 16271074869) (lf 8598065532402724) (lf 16271074869) (lf 16271074869))) (node (node (lf 44898955) (lf 27431573532) (lf 44898955) (lf 44898955)) (node (lf 7664848407) (lf 13768341880886) (lf 7664848407) (lf 7664848407)) (node (lf 25473609) (lf 8177086256685064) (lf 25473609) (lf 25473609)) (node (lf 66451179) (lf 8601227433662506) (lf 66451179) (lf 66451179))) (node (node (lf 12389946041476) (lf 33328787552) (lf 12389946041476) (lf 12389946041476)) (node (lf 8740695583) (lf 14527762571272) (lf 8740695583) (lf 8740695583)) (node (lf 118501) (lf 8316449893414924) (lf 118501) (lf 118501)) (node (lf 17346916961) (lf 8389848737566780) (lf 17346916961) (lf 17346916961))) (node (node (lf 25442841) (lf 17475986537500) (lf 25442841) (lf 25442841)) (node (lf 31325523653) (lf 16797525927972) (lf 31325523653) (lf 31325523653)) (node (lf 28628523) (lf 8597238751192084) (lf 28628523) (lf 28628523)) (lf 204071))) (node (node (node (lf 39129733) (lf 199029) (lf 39129733) (lf 39129733)) (node (lf 63793843) (lf 14040004859934) (lf 63793843) (lf 63793843)) (node (lf 54894281) (lf 6624300948789256) (lf 54894281) (lf 54894281)) (node (lf 33484556981) (lf 9023439096567844) (lf 33484556981) (lf 33484556981))) (node (node (lf 27417449604) (lf 21231584798) (lf 27417449604) (lf 27417449604)) (node (lf 8739122713) (lf 26868748352) (lf 8739122713) (lf 8739122713)) (node (lf 63059) (lf 6273007517968396) (lf 63059) (lf 63059)) (node (lf 34560407277) (lf 8317004749506610) (lf 34560407277) (lf 34560407277))) (node (node (lf 48053911) (lf 14176633763864) (lf 48053911) (lf 48053911)) (node (lf 17071673) (lf 28356669452) (lf 17071673) (lf 17071673)) (node (lf 117349) (lf 9023435875342348) (lf 117349) (lf 117349)) (node (lf 199555) (lf 9023993147353156) (lf 199555) (lf 199555))) (node (node (lf 26503717) (lf 14180391872540) (lf 26503717) (lf 26503717)) (node (lf 61710027) (lf 15971283161130) (lf 61710027) (lf 61710027)) (node (lf 64109) (lf 8387369467676692) (lf 64109) (lf 64109)) (lf 201017))) (node (node (node (lf 39657095) (lf 213919) (lf 39657095) (lf 39657095)) (node (lf 15717393941) (lf 25198638) (lf 15717393941) (lf 15717393941)) (node (lf 32941386389) (lf 6907425195051016) (lf 32941386389) (lf 32941386389)) (node (lf 65400551) (lf 9020140830095398) (lf 65400551) (lf 65400551))) (node (node (lf 54861453) (lf 14044993460278) (lf 54861453) (lf 54861453)) (node (lf 49637035) (lf 17483234322496) (lf 49637035) (lf 49637035)) (node (lf 128715) (lf 8596275604768780) (lf 128715) (lf 128715)) (node (lf 9024618900871356) (lf 16792815695928) (lf 9024618900871356) (lf 9024618900871356))) (node (node (lf 79387) (lf 12389923711000) (lf 79387) (lf 79387)) (node (lf 28642218693) (lf 14522663851022) (lf 28642218693) (lf 28642218693)) (node (lf 62245573) (lf 16374323245070) (lf 62245573) (lf 62245573)) (lf 199949)) (node (node (lf 85669) (lf 25198620) (lf 85669) (lf 85669)) (node (lf 28105348805) (lf 17622163324978) (lf 28105348805) (lf 28105348805)) (node (lf 34288293583) (lf 6696735035905060) (lf 34288293583) (lf 34288293583)) (lf 213321)))) (node (node (node (node (lf 4650039322884967428) (lf 213335) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 28604971) (lf 17345794844700) (lf 28604971) (lf 28604971)) (node (lf 8318658068973708) (lf 16383604743228) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 25305976199248) (lf 16239836557348) (lf 25305976199248) (lf 25305976199248))) (node (node (lf 70277) (lf 21918923804) (lf 70277) (lf 70277)) (node (lf 32932981413) (lf 24184389684) (lf 32932981413) (lf 32932981413)) (node (lf 114375) (lf 6909074462504968) (lf 114375) (lf 114375)) (node (lf 34559349465) (lf 9020141366966314) (lf 34559349465) (lf 34559349465))) (node (node (lf 11422415381) (lf 34142485568) (lf 11422415381) (lf 11422415381)) (node (lf 17070621) (lf 17488066179168) (lf 17070621) (lf 17070621)) (node (lf 48719) (lf 9019450145661964) (lf 48719) (lf 48719)) (node (lf 131713) (lf 9020281221839932) (lf 131713) (lf 131713))) (node (node (lf 15277104901262) (lf 17475181264920) (lf 15277104901262) (lf 15277104901262)) (node (lf 60657287) (lf 14525353983012) (lf 60657287) (lf 60657287)) (node (lf 27576905) (lf 8596276678510612) (lf 27576905) (lf 27576905)) (lf 217375))) (node (node (node (lf 68101) (lf 201065) (lf 68101) (lf 68101)) (node (lf 14910508559) (lf 8738252460682270) (lf 14910508559) (lf 14910508559)) (node (lf 10892384841) (lf 16383609986128) (lf 10892384841) (lf 10892384841)) (node (lf 16807930421) (lf 9020690317477924) (lf 16807930421) (lf 16807930421))) (node (node (lf 53288587) (lf 42778652) (lf 53288587) (lf 53288587)) (node (lf 25683650215) (lf 24452825142) (lf 25683650215) (lf 25683650215)) (node (lf 31765017) (lf 9021511193108488) (lf 31765017) (lf 31765017)) (node (lf 130811) (lf 12943168139314) (lf 130811) (lf 130811))) (node (node (lf 14592728181380) (lf 34124382243) (lf 14592728181380) (lf 14592728181380)) (node (lf 17062723103) (lf 16246152157192) (lf 17062723103) (lf 17062723103)) (node (lf 117411) (lf 8316587332369420) (lf 117411) (lf 117411)) (node (lf 17346904641) (lf 8601229849581628) (lf 17346904641) (lf 17346904641))) (node (node (lf 19804102080536) (lf 26862443548) (lf 19804102080536) (lf 19804102080536)) (node (lf 31325522569) (lf 14525086070822) (lf 31325522569) (lf 31325522569)) (node (lf 62248651) (lf 13488899518484) (lf 62248651) (lf 62248651)) (lf 207147))) (node (node (node (lf 43326085) (lf 203659) (lf 43326085) (lf 43326085)) (node (lf 63792787) (lf 17063668138014) (lf 63792787) (lf 63792787)) (node (lf 109267) (lf 6624438387743752) (lf 109267) (lf 109267)) (node (lf 34021419701) (lf 11704605889574) (lf 34021419701) (lf 34021419701))) (node (node (lf 9502945590383622) (lf 51150894) (lf 9502945590383622) (lf 9502945590383622)) (node (lf 16257413685) (lf 27405621312) (lf 16257413685) (lf 16257413685)) (node (lf 114397) (lf 8595176093132812) (lf 114397) (lf 114397)) (node (lf 34023004861) (lf 8600953629495346) (lf 34023004861) (lf 34023004861))) (node (node (lf 6564361) (lf 17337741752344) (lf 6564361) (lf 6564361)) (node (lf 33849917) (lf 14526153000972) (lf 33849917) (lf 33849917)) (node (lf 27576869) (lf 6274107298039822) (lf 27576869) (lf 27576869)) (node (lf 205711) (lf 9023445002147920) (lf 205711) (lf 205711))) (node (node (lf 15692243223684) (lf 17478939338780) (lf 15692243223684) (lf 15692243223684)) (node (lf 105037) (lf 16795916888106) (lf 105037) (lf 105037)) (node (lf 34019330765) (lf 8319474624155668) (lf 34019330765) (lf 34019330765)) (lf 211265))) (node (node (node (lf 52252295) (lf 211867) (lf 52252295) (lf 52252295)) (node (lf 7664323093) (lf 26868748334) (lf 7664323093) (lf 7664323093)) (node (lf 8600134121530516) (lf 9018487536109576) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 66973415) (lf 8315766725174314) (lf 66973415) (lf 66973415))) (node (node (lf 72329) (lf 26886312000) (lf 72329) (lf 72329)) (node (lf 50161323) (lf 17350626701376) (lf 50161323) (lf 50161323)) (node (lf 113245) (lf 7329775639088140) (lf 113245) (lf 113245)) (node (lf 9024618093459644) (lf 14319978842168) (lf 9024618093459644) (lf 9024618093459644))) (node (node (lf 81563) (lf 12527371054104) (lf 81563) (lf 81563)) (node (lf 28641168005) (lf 14521860114452) (lf 28641168005) (lf 28641168005)) (node (lf 60132005) (lf 7331287736023054) (lf 60132005) (lf 60132005)) (lf 203023)) (node (node (lf 61165193) (lf 14045636759580) (lf 61165193) (lf 61165193)) (node (lf 27567950477) (lf 28374507576) (lf 27567950477) (lf 27567950477)) (node (lf 34154075342) (lf 8385584908751908) (lf 34154075342) (lf 34154075342)) (lf 212301)))) (node (node (node (node (lf 83589) (lf 207763) (lf 83589) (lf 83589)) (node (lf 28592653) (lf 34124382236) (lf 28592653) (lf 28592653)) (node (lf 6020121941324106766) (lf 17620555333692) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 30729779) (lf 6909078220601380) (lf 30729779) (lf 30729779))) (node (node (lf 103049) (lf 24201947164) (lf 103049) (lf 103049)) (node (lf 16792832795812) (lf 13768079740980) (lf 16792832795812) (lf 16792832795812)) (node (lf 102039) (lf 8386818101245960) (lf 102039) (lf 102039)) (node (lf 17144231350488) (lf 8317003675764778) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 4974933053049678340) (lf 27423195212) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 32799285) (lf 14521856968712) (lf 32799285) (lf 32799285)) (node (lf 130783) (lf 15961736376332) (lf 130783) (lf 130783)) (node (lf 17347443265) (lf 8387374836385852) (lf 17347443265) (lf 17347443265))) (node (node (lf 7824008685366414) (lf 21223193628) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 14114132549) (lf 15352403632164) (lf 14114132549) (lf 14114132549)) (node (lf 65393383) (lf 11702189970452) (lf 65393383) (lf 65393383)) (lf 198949))) (node (node (node (lf 18092549) (lf 197999) (lf 18092549) (lf 18092549)) (node (lf 7395894803) (lf 14177439088670) (lf 7395894803) (lf 7395894803)) (node (lf 21274185) (lf 16799286225004) (lf 21274185) (lf 21274185)) (node (lf 34022484723) (lf 8599302482993188) (lf 34022484723) (lf 34022484723))) (node (node (lf 72205) (lf 33865660444) (lf 72205) (lf 72205)) (node (lf 13081309170838) (lf 8739904949361718) (lf 13081309170838) (lf 13081309170838)) (node (lf 65385161) (lf 9023435338471432) (lf 65385161) (lf 65385161)) (node (lf 17346914877) (lf 16791473516594) (lf 17346914877) (lf 17346914877))) (node (node (lf 14429703) (lf 17488621141116) (lf 14429703) (lf 14429703)) (node (lf 17062190623) (lf 14519710525452) (lf 17062190623) (lf 17062190623)) (node (lf 118435) (lf 8317824282959884) (lf 118435) (lf 118435)) (node (lf 33866305) (lf 9023992342046782) (lf 33866305) (lf 33866305))) (node (node (lf 22051) (lf 25189404) (lf 22051) (lf 22051)) (node (lf 8177644761352328) (lf 28364533802) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62772907) (lf 16787446984724) (lf 62772907) (lf 62772907)) (lf 199987))) (node (node (node (lf 51726981) (lf 215971) (lf 51726981) (lf 51726981)) (node (lf 7664330277) (lf 24175994926) (lf 7664330277) (lf 7664330277)) (node (lf 109141) (lf 7328538151626760) (lf 109141) (lf 109141)) (node (lf 8742593090398388) (lf 16240104992806) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 54337163) (lf 33865660462) (lf 54337163) (lf 54337163)) (node (lf 10985779033828404) (lf 14596199980096) (lf 10985779033828404) (lf 10985779033828404)) (node (lf 113307) (lf 11288799365132) (lf 113307) (lf 113307)) (node (lf 34560400093) (lf 8601365946358834) (lf 34560400093) (lf 34560400093))) (node (node (lf 20574972553) (lf 7188490004479000) (lf 20574972553) (lf 20574972553)) (node (lf 101059) (lf 16247763818508) (lf 101059) (lf 101059)) (node (lf 30722629) (lf 8385169639098382) (lf 30722629) (lf 30722629)) (node (lf 215971) (lf 9023448223373416) (lf 215971) (lf 215971))) (node (node (lf 10347922430116870) (lf 14592978742300) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 12502469133) (lf 29977243698) (lf 12502469133) (lf 12502469133)) (node (lf 33885115596) (lf 9023986704902164) (lf 33885115596) (lf 33885115596)) (lf 220481))) (node (node (node (lf 9293625257364484) (lf 219519) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 15719492133) (lf 28479367214) (lf 15719492133) (lf 15719492133)) (node (lf 61017) (lf 6626362533106696) (lf 61017) (lf 61017)) (node (lf 17345866345) (lf 13491852308522) (lf 17345866345) (lf 17345866345))) (node (node (lf 13380115) (lf 27691621440) (lf 13380115) (lf 13380115)) (node (lf 47011483) (lf 14045642004552) (lf 47011483) (lf 47011483)) (node (lf 25475613) (lf 6696731814679564) (lf 25475613) (lf 25475613)) (node (lf 6886012574026480702) (lf 16245742149688) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 7612941) (lf 14176633782296) (lf 7612941) (lf 7612941)) (node (lf 8036632798268098) (lf 14525081352212) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 29150759) (lf 9020137608869902) (lf 29150759) (lf 29150759)) (lf 205077)) (node (node (lf 119433) (lf 17481623703580) (lf 119433) (lf 119433)) (node (lf 28105345677) (lf 32807643192) (lf 28105345677) (lf 28105345677)) (node (lf 33873517) (lf 6626916047021092) (lf 33873517) (lf 33873517)) (lf 213327)))) (node (node (node (node (lf 83591) (lf 217441) (lf 83591) (lf 83591)) (node (lf 8468059687) (lf 12528165346334) (lf 8468059687) (lf 8468059687)) (node (lf 32132931215) (lf 17622166470718) (lf 32132931215) (lf 32132931215)) (node (lf 64874163) (lf 8386821859342372) (lf 64874163) (lf 64874163))) (node (node (lf 11278859) (lf 51150876) (lf 11278859) (lf 11278859)) (node (lf 16792832788628) (lf 14592713467956) (lf 16792832788628) (lf 16792832788628)) (node (lf 25473621) (lf 7331836686534664) (lf 25473621) (lf 25473621)) (node (lf 33356411) (lf 9021515756511274) (lf 33356411) (lf 33356411))) (node (node (lf 24333593221) (lf 27691630670) (lf 24333593221) (lf 24333593221)) (node (lf 66419381) (lf 15349711927304) (lf 66419381) (lf 66419381)) (node (lf 52837) (lf 6697968765270028) (lf 52837) (lf 52837)) (node (lf 33881697) (lf 8388199470112828) (lf 33881697) (lf 33881697))) (node (node (lf 17055257) (lf 14589757504540) (lf 17055257) (lf 17055257)) (node (lf 14114132489) (lf 16247770109988) (lf 14114132489) (lf 14114132489)) (node (lf 61197001) (lf 12251945788436) (lf 61197001) (lf 61197001)) (lf 208165))) (node (node (node (lf 9710085) (lf 215409) (lf 9710085) (lf 9710085)) (node (lf 5516420680164066322) (lf 17338547077150) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 25469517) (lf 17624188387438) (lf 25469517) (lf 25469517)) (node (lf 34022484709) (lf 8600951750447140) (lf 34022484709) (lf 34022484709))) (node (node (lf 20199949) (lf 12391424747550) (lf 20199949) (lf 20199949)) (node (lf 16930540702870) (lf 17479207796790) (lf 16930540702870) (lf 16930540702870)) (node (lf 47699) (lf 5991120222297100) (lf 47699) (lf 47699)) (node (lf 6849983639570135100) (lf 8175717504284722) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 48050839) (lf 12527360030744) (lf 48050839) (lf 48050839)) (node (lf 34275683999) (lf 14522126453772) (lf 34275683999) (lf 34275683999)) (node (lf 124611) (lf 8600948529221644) (lf 124611) (lf 124611)) (node (lf 67501308) (lf 8319481066606660) (lf 67501308) (lf 67501308))) (node (node (lf 87715) (lf 12531118139420) (lf 87715) (lf 87715)) (node (lf 20748875) (lf 14525355555882) (lf 20748875) (lf 20748875)) (node (lf 121453) (lf 8316450967156756) (lf 121453) (lf 121453)) (lf 210231))) (node (node (node (lf 10228231) (lf 199555) (lf 10228231) (lf 10228231)) (node (lf 8201201173) (lf 26862452782) (lf 8201201173) (lf 8201201173)) (node (lf 6128983214411523092) (lf 5992631513925640) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 31780407) (lf 8175715893671974) (lf 31780407) (lf 31780407))) (node (node (lf 27824823947) (lf 26219675700) (lf 27824823947) (lf 27824823947)) (node (lf 50166451) (lf 17482429013056) (lf 50166451) (lf 50166451)) (node (lf 114331) (lf 7329638200133644) (lf 114331) (lf 114331)) (node (lf 34021431997) (lf 14318905096248) (lf 34021431997) (lf 34021431997))) (node (node (lf 29031214228) (lf 12527360039960) (lf 29031214228) (lf 29031214228)) (node (lf 11428729413) (lf 17620542750732) (lf 11428729413) (lf 11428729413)) (node (lf 64344805) (lf 8315213211259918) (lf 64344805) (lf 64344805)) (node (lf 201993) (lf 9023998516062316) (lf 201993) (lf 201993))) (node (node (lf 48057991) (lf 26862452764) (lf 48057991) (lf 48057991)) (node (lf 5984585725245949964) (lf 16247773780018) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 33349167) (lf 9018628733160484) (lf 33349167) (lf 33349167)) (lf 202053))) (node (node (node (lf 18151611830788) (lf 13424765463576) (lf 18151611830788) (lf 18151611830788)) (node (lf 5552520258781464596) (lf 34124382254) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 111315) (lf 8315212405953544) (lf 111315) (lf 111315)) (node (lf 6777925770117435480) (lf 17615036641322) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 40709779) (lf 25198627) (lf 40709779) (lf 40709779)) (node (lf 17205419926682) (lf 17344721109068) (lf 17205419926682) (lf 17205419926682)) (node (lf 32815693) (lf 8385581687526412) (lf 32815693) (lf 32815693)) (node (lf 34560929519) (lf 16798721298488) (lf 34560929519) (lf 34560929519))) (node (node (lf 5119330265992800268) (lf 17337741770776) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 8036632797480068) (lf 14522669618212) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 61198023) (lf 8388193296097294) (lf 61198023) (lf 61198023)) (lf 212253)) (node (node (lf 28073515) (lf 17344721098780) (lf 28073515) (lf 28073515)) (node (lf 29715958413) (lf 14526165583932) (lf 29715958413) (lf 29715958413)) (node (lf 33873489) (lf 8315765919867940) (lf 33873489) (lf 33873489)) (lf 221519))))) (node (node (node (node (node (lf 9733) (lf 218453) (lf 9733) (lf 9733)) (node (lf 11291149) (lf 17482429013020) (lf 11291149) (lf 11291149)) (node (lf 8317833031813260) (lf 15972898492476) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 12956659814027344) (lf 13491047002148) (lf 12956659814027344) (lf 12956659814027344))) (node (node (lf 27017941639) (lf 26212352024) (lf 27017941639) (lf 27017941639)) (node (lf 32930883237) (lf 13768073445428) (lf 32930883237) (lf 32930883237)) (node (lf 108231) (lf 14311925772296) (lf 108231) (lf 108231)) (node (lf 34559356649) (lf 8316453919946794) (lf 34559356649) (lf 34559356649))) (node (node (lf 7121154581) (lf 33337176128) (lf 7121154581) (lf 7121154581)) (node (lf 17070645) (lf 17070915895380) (lf 17070645) (lf 17070645)) (node (lf 66435789) (lf 7330600272815116) (lf 66435789) (lf 66435789)) (node (lf 9024756338244798) (lf 6909218880781372) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 25677346455) (lf 14588955371544) (lf 25677346455) (lf 25677346455)) (node (lf 52792967) (lf 29973573668) (lf 52792967) (lf 52792967)) (node (lf 60657319) (lf 6625951826855956) (lf 60657319) (lf 60657319)) (lf 210207))) (node (node (node (lf 83603) (lf 207203) (lf 83603) (lf 83603)) (node (lf 14910510607) (lf 12390737405982) (lf 14910510607) (lf 14910510607)) (node (lf 8389164252630158) (lf 15971293122640) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 16808995413) (lf 9020278000614436) (lf 16808995413) (lf 16808995413))) (node (node (lf 53287563) (lf 27700010012) (lf 53287563) (lf 53287563)) (node (lf 15986880039) (lf 14043220836406) (lf 15986880039) (lf 15986880039)) (node (lf 31769177) (lf 8317823746088968) (lf 31769177) (lf 31769177)) (node (lf 129787) (lf 9023439901874218) (lf 129787) (lf 129787))) (node (node (lf 14588969297028) (lf 33337176160) (lf 14588969297028) (lf 14588969297028)) (node (lf 17062723127) (lf 14311929716744) (lf 17062723127) (lf 17062723127)) (node (lf 120549) (lf 8386818638116876) (lf 120549) (lf 120549)) (node (lf 17346916929) (lf 8600954971672636) (lf 17346916929) (lf 17346916929))) (node (node (lf 25461277) (lf 24172846108) (lf 25461277) (lf 25461277)) (node (lf 31327621829) (lf 17620549042212) (lf 31327621829) (lf 31327621829)) (node (lf 29152811) (lf 9019451219403796) (lf 29152811) (lf 29152811)) (lf 207143))) (node (node (node (lf 43324037) (lf 200053) (lf 43324037) (lf 43324037)) (node (lf 32662447763) (lf 8880501778585630) (lf 32662447763) (lf 32662447763)) (node (lf 54893257) (lf 6905775927597064) (lf 54893257) (lf 54893257)) (node (lf 33484548789) (lf 8601364067310628) (lf 33484548789) (lf 33484548789))) (node (node (lf 73231) (lf 21918957598) (lf 73231) (lf 73231)) (node (lf 16257413687) (lf 17069305270336) (lf 16257413687) (lf 16257413687)) (node (lf 63051) (lf 10189287729164) (lf 63051) (lf 63051)) (node (lf 34560407229) (lf 8317829383233586) (lf 34560407229) (lf 34560407229))) (node (node (lf 48049799) (lf 14588952197144) (lf 48049799) (lf 48049799)) (node (lf 33849919) (lf 29967282188) (lf 33849919) (lf 33849919)) (node (lf 28627557) (lf 9023573314296844) (lf 28627557) (lf 28627557)) (node (lf 199939) (lf 8319482677219408) (lf 199939) (lf 199939))) (node (node (lf 10280715586651140) (lf 14592710305820) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 54367883) (lf 16246161070122) (lf 54367883) (lf 54367883)) (node (lf 55885) (lf 8317825356701716) (lf 55885) (lf 55885)) (lf 205113))) (node (node (node (lf 43851399) (lf 215421) (lf 43851399) (lf 43851399)) (node (lf 8202250789) (lf 33317486638) (lf 8202250789) (lf 8202250789)) (node (lf 32939281045) (lf 7329637663262728) (lf 32939281045) (lf 32939281045)) (node (lf 65400503) (lf 8317827772620838) (lf 65400503) (lf 65400503))) (node (node (lf 73353) (lf 24470405174) (lf 73353) (lf 73353)) (node (lf 49637019) (lf 33317503040) (lf 49637019) (lf 49637019)) (node (lf 104091) (lf 9018488072980492) (lf 104091) (lf 104091)) (node (lf 9024618900863164) (lf 17617452562488) (lf 9024618900863164) (lf 9024618900863164))) (node (node (lf 8141339) (lf 12389932099608) (lf 8141339) (lf 8141339)) (node (lf 30789702341) (lf 14525079779342) (lf 30789702341) (lf 30789702341)) (node (lf 62245541) (lf 16786641678350) (lf 62245541) (lf 62245541)) (lf 203021)) (node (node (lf 61165221) (lf 33317486620) (lf 61165221) (lf 61165221)) (node (lf 31864494795) (lf 28369254456) (lf 31864494795) (lf 31864494795)) (node (lf 34288291535) (lf 7330053738222628) (lf 34288291535) (lf 34288291535)) (lf 214345)))) (node (node (node (node (lf 69253) (lf 214359) (lf 69253) (lf 69253)) (node (lf 28595725) (lf 17483234322460) (lf 28595725) (lf 28595725)) (node (lf 106063) (lf 16385215355964) (lf 106063) (lf 106063)) (node (lf 25305976197200) (lf 16789594468388) (lf 25305976197200) (lf 25305976197200))) (node (node (lf 40178309) (lf 26213891100) (lf 40178309) (lf 40178309)) (node (lf 32932981397) (lf 17066620911668) (lf 32932981397) (lf 32932981397)) (node (lf 126687) (lf 7331286930716680) (lf 126687) (lf 126687)) (node (lf 9024343486091480) (lf 8316591358901290) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 4973805503337735172) (lf 14595423774792) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 32801341) (lf 17488603052128) (lf 32801341) (lf 32801341)) (node (lf 65119) (lf 12938067865612) (lf 65119) (lf 65119)) (node (lf 17347443321) (lf 7331843665856572) (lf 17347443321) (lf 17347443321))) (node (node (lf 15281266963606) (lf 21218475036) (lf 15281266963606) (lf 15281266963606)) (node (lf 8106588688450694) (lf 15349987703844) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 31773257) (lf 9018489146722324) (lf 31773257) (lf 31773257)) (lf 218399))) (node (node (node (lf 3412485) (lf 204137) (lf 3412485) (lf 3412485)) (node (lf 14914706959) (lf 8949358694788126) (lf 14914706959) (lf 14914706959)) (node (lf 13040393805) (lf 17620560576592) (lf 13040393805) (lf 13040393805)) (node (lf 6705727369736931380) (lf 8177090014781476) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 44906123) (lf 51167260) (lf 44906123) (lf 44906123)) (node (lf 25683650199) (lf 17066889347126) (lf 25683650199) (lf 25683650199)) (node (lf 56994505) (lf 8319473013542920) (lf 56994505) (lf 56994505)) (node (lf 128755) (lf 13492926050354) (lf 128755) (lf 128755))) (node (node (lf 77335) (lf 34134096992) (lf 77335) (lf 77335)) (node (lf 8470158879) (lf 16247762769928) (lf 8470158879) (lf 8470158879)) (node (lf 120551) (lf 7331837223405580) (lf 120551) (lf 120551)) (node (lf 33878625) (lf 9023442317793340) (lf 33878625) (lf 33878625))) (node (node (lf 19804110994456) (lf 27400363036) (lf 19804110994456) (lf 19804110994456)) (node (lf 8177645701663940) (lf 14527770435622) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62248619) (lf 14313536385044) (lf 62248619) (lf 62248619)) (lf 212269))) (node (node (node (lf 51714693) (lf 211321) (lf 51714693) (lf 51714693)) (node (lf 8527149196461202) (lf 17338547093534) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 108227) (lf 7328125834763272) (lf 108227) (lf 108227)) (node (lf 8883537143515348) (lf 6626366559638566) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 9505144613639174) (lf 27431573550) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 16255314457) (lf 17069842143296) (lf 16255314457) (lf 16255314457)) (node (lf 113363) (lf 9017388561344524) (lf 113363) (lf 113363)) (node (lf 34560404205) (lf 9023166097707058) (lf 34560404205) (lf 34560404205))) (node (node (lf 14955029) (lf 17475181230104) (lf 14955029) (lf 14955029)) (node (lf 33849913) (lf 14527763619852) (lf 33849913) (lf 33849913)) (node (lf 30726757) (lf 11289067800590) (lf 30726757) (lf 30726757)) (node (lf 206083) (lf 9023582441102416) (lf 206083) (lf 206083))) (node (node (lf 85543) (lf 24444431388) (lf 85543) (lf 85543)) (node (lf 14651005509) (lf 17620550615082) (lf 14651005509) (lf 14651005509)) (node (lf 17349179197644) (lf 8389843368857620) (lf 17349179197644) (lf 17349179197644)) (lf 213313))) (node (node (node (lf 6977933276680327) (lf 213375) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 15718443557) (lf 27405621294) (lf 15718443557) (lf 15718443557)) (node (lf 8599858840176788) (lf 6626087655197704) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 66973367) (lf 8597241703982122) (lf 66973367) (lf 66973367))) (node (node (lf 107149) (lf 26894700608) (lf 107149) (lf 107149)) (node (lf 50161307) (lf 17488066179136) (lf 50161307) (lf 50161307)) (node (lf 25475669) (lf 6274519346467852) (lf 25475669) (lf 25475669)) (node (lf 130687) (lf 16244131530808) (lf 130687) (lf 130687))) (node (node (lf 79507) (lf 8738251655375896) (lf 79507) (lf 79507)) (node (lf 30791801541) (lf 14522128550932) (lf 30791801541) (lf 30791801541)) (node (lf 118375) (lf 8175712672446478) (lf 118375) (lf 118375)) (lf 206095)) (node (node (lf 84617) (lf 14183076237340) (lf 84617) (lf 84617)) (node (lf 31863445133) (lf 31730751544) (lf 31863445133) (lf 31863445133)) (node (lf 34154073294) (lf 8596691142857764) (lf 34154073294) (lf 34154073294)) (lf 216397)))) (node (node (node (node (lf 99973) (lf 211297) (lf 99973) (lf 99973)) (node (lf 28604941) (lf 17350626701340) (lf 28604941) (lf 28604941)) (node (lf 6020685853485732878) (lf 17622165946428) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 64875251) (lf 7331290688813092) (lf 64875251) (lf 64875251))) (node (node (lf 52769417) (lf 24470383644) (lf 52769417) (lf 52769417)) (node (lf 16792832795796) (lf 8739492364062772) (lf 16792832795796) (lf 16792832795796)) (node (lf 126615) (lf 8597924335351816) (lf 126615) (lf 126615)) (node (lf 17625670865112) (lf 8177090820087850) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 24333593235) (lf 27431583820) (lf 24333593235) (lf 24333593235)) (node (lf 16793233949) (lf 15346490689544) (lf 16793233949) (lf 16793233949)) (node (lf 114335) (lf 16236615331852) (lf 114335) (lf 114335)) (node (lf 33881721) (lf 9020693538703420) (lf 33881721) (lf 33881721))) (node (node (lf 8141337) (lf 13765120637980) (lf 8141337) (lf 8141337)) (node (lf 10890807817) (lf 15971281588260) (lf 10890807817) (lf 10890807817)) (node (lf 61198025) (lf 6626364143719444) (lf 61198025) (lf 61198025)) (lf 199973))) (node (node (node (lf 5511685) (lf 205711) (lf 5511685) (lf 5511685)) (node (lf 15449483827) (lf 14589757521950) (lf 15449483827) (lf 15449483827)) (node (lf 25469519) (lf 17623916806252) (lf 25469519) (lf 25469519)) (node (lf 33484564149) (lf 9021514951204900) (lf 33484564149) (lf 33484564149))) (node (node (lf 7608843) (lf 33874049052) (lf 7608843) (lf 7608843)) (node (lf 16930540709030) (lf 14592981903414) (lf 16930540709030) (lf 16930540709030)) (node (lf 56988313) (lf 9023572777425928) (lf 56988313) (lf 56988313)) (node (lf 16807942717) (lf 17616110383154) (lf 16807942717) (lf 16807942717))) (node (node (lf 40185491) (lf 10878086297624) (lf 40185491) (lf 40185491)) (node (lf 50163359) (lf 15344344246284) (lf 50163359) (lf 50163359)) (node (lf 124651) (lf 8388193027661836) (lf 124651) (lf 124651)) (node (lf 34560932601) (lf 8317831799152708) (lf 34560932601) (lf 34560932601))) (node (node (lf 26147) (lf 33317477404) (lf 26147) (lf 26147)) (node (lf 8177645701663880) (lf 29975146538) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 65918635) (lf 17612083851284) (lf 65918635) (lf 65918635)) (lf 212277))) (node (node (node (lf 6907426824589445) (lf 217465) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 7664330261) (lf 24184383534) (lf 7664330261) (lf 7664330261)) (node (lf 15725791765) (lf 8313700577454088) (lf 15725791765) (lf 15725791765)) (node (lf 8883330578753716) (lf 6697972254930982) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 41754247) (lf 33874049070) (lf 41754247) (lf 41754247)) (node (lf 10985778093516824) (lf 27674057792) (lf 10985778093516824) (lf 10985778093516824)) (node (lf 114387) (lf 6625950753114124) (lf 114387) (lf 114387)) (node (lf 34560400061) (lf 9023990731434034) (lf 34560400061) (lf 34560400061))) (node (node (lf 29165431433) (lf 7258858749180952) (lf 29165431433) (lf 29165431433)) (node (lf 102083) (lf 16383592160268) (lf 102083) (lf 102083)) (node (lf 30722597) (lf 9018488341415950) (lf 30722597) (lf 30722597)) (node (lf 220075) (lf 9023585662327912) (lf 220075) (lf 220075))) (node (node (lf 10351222040579618) (lf 24452819996) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 14649952781) (lf 15349722937394) (lf 14649952781) (lf 14649952781)) (node (lf 33885112524) (lf 11429459545124) (lf 33885112524) (lf 33885112524)) (lf 222127))) (node (node (node (lf 18151607897092) (lf 221567) (lf 18151607897092) (lf 18151607897092)) (node (lf 15719492117) (lf 17483234322478) (lf 15719492117) (lf 15719492117)) (node (lf 45591) (lf 6907837511914504) (lf 45591) (lf 45591)) (node (lf 17345866297) (lf 15965762908202) (lf 17345866297) (lf 17345866297))) (node (node (lf 39660179) (lf 27700010048) (lf 39660179) (lf 39660179)) (node (lf 65889963) (lf 14183080959048) (lf 65889963) (lf 65889963)) (node (lf 24422989) (lf 7330050516997132) (lf 24422989) (lf 24422989)) (node (lf 6886012573489609790) (lf 16795500060728) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 16005653) (lf 14588952215576) (lf 16005653) (lf 16005653)) (node (lf 7473132551373956) (lf 16246155302932) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 27037223) (lf 7331837491841038) (lf 27037223) (lf 27037223)) (lf 206101)) (node (node (lf 31182112904) (lf 14183613110300) (lf 31182112904) (lf 31182112904)) (node (lf 31867642573) (lf 34415116344) (lf 31867642573) (lf 31867642573)) (node (lf 29153873) (lf 6697284791723044) (lf 29153873) (lf 29153873)) (lf 215375)))) (node (node (node (node (lf 99975) (lf 218465) (lf 99975) (lf 99975)) (node (lf 6319525391) (lf 21223201822) (lf 6319525391) (lf 6319525391)) (node (lf 32132404879) (lf 14527778299972) (lf 32132404879) (lf 32132404879)) (node (lf 65922739) (lf 8597928093448228) (lf 65922739) (lf 65922739))) (node (node (lf 11279883) (lf 26886311964) (lf 11279883) (lf 11279883)) (node (lf 93751) (lf 17066620928052) (lf 93751) (lf 93751)) (node (lf 23374409) (lf 8316999112361992) (lf 23374409) (lf 23374409)) (node (lf 33355371) (lf 8319477576945706) (lf 33355371) (lf 33355371))) (node (node (lf 28628560517) (lf 27700019278) (lf 28628560517) (lf 28628560517)) (node (lf 66157236) (lf 14525346642952) (lf 66157236) (lf 66157236)) (node (lf 58983) (lf 6909074999375884) (lf 58983) (lf 58983)) (node (lf 33881665) (lf 8599305704218684) (lf 33881665) (lf 33881665))) (node (node (lf 25443865) (lf 21231582236) (lf 25443865) (lf 25443865)) (node (lf 5912387943877872708) (lf 16383598451748) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 65393353) (lf 6626913899537428) (lf 65393353) (lf 65393353)) (lf 197927))) (node (node (node (lf 18098693) (lf 216433) (lf 18098693) (lf 18098693)) (node (lf 48065203) (lf 17475986554910) (lf 48065203) (lf 48065203)) (node (lf 25469513) (lf 17624990548084) (lf 25469513) (lf 25469513)) (node (lf 34022484693) (lf 9023164218658852) (lf 34022484693) (lf 34022484693))) (node (node (lf 9434638161548292) (lf 21918941214) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 8739122741) (lf 14045636759616) (lf 8739122741) (lf 8739122741)) (node (lf 47691) (lf 6624438924614668) (lf 47691) (lf 47691)) (node (lf 6849983639568037948) (lf 8316454993688626) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 41758355) (lf 20417886232) (lf 41758355) (lf 41758355)) (node (lf 34141465758) (lf 14522663326732) (lf 34141465758) (lf 34141465758)) (node (lf 124579) (lf 9023160997433356) (lf 124579) (lf 124579)) (node (lf 67501304) (lf 8601230923323460) (lf 67501304) (lf 67501304))) (node (node (lf 91811) (lf 24175994908) (lf 91811) (lf 91811)) (node (lf 54368971) (lf 14526160865322) (lf 54368971) (lf 54368971)) (node (lf 32823915) (lf 8597925945964564) (lf 32823915) (lf 32823915)) (lf 214327))) (node (node (node (lf 10231303) (lf 201607) (lf 10231303) (lf 10231303)) (node (lf 15719492147) (lf 27400372270) (lf 15719492147) (lf 15719492147)) (node (lf 6128983214008076308) (lf 6274106492733448) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 33353271) (lf 8316453383075878) (lf 33353271) (lf 33353271))) (node (node (lf 27824823943) (lf 24201969716) (lf 27824823943) (lf 27824823943)) (node (lf 50166443) (lf 28479367232) (lf 50166443) (lf 50166443)) (node (lf 108235) (lf 8174063136557068) (lf 108235) (lf 108235)) (node (lf 34021423805) (lf 15968178829368) (lf 34021423805) (lf 34021423805))) (node (node (lf 14863981684872) (lf 20417895448) (lf 14863981684872) (lf 14863981684872)) (node (lf 5840188786643076100) (lf 17622153363468) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 61196997) (lf 8385581955961870) (lf 61196997) (lf 61196997)) (node (lf 204041) (lf 9023998784497774) (lf 204041) (lf 204041))) (node (node (lf 60649127) (lf 27400372252) (lf 60649127) (lf 60649127)) (node (lf 5984586550283113484) (lf 16795918985266) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 29138479) (lf 6274522567693348) (lf 29138479) (lf 29138479)) (lf 204101))) (node (node (node (lf 40178311) (lf 21917368344) (lf 40178311) (lf 40178311)) (node (lf 25414690469) (lf 12531120761908) (lf 25414690469) (lf 25414690469)) (node (lf 114393) (lf 6626912288924680) (lf 114393) (lf 114393)) (node (lf 6777925770117435448) (lf 6697972791801898) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 47001235) (lf 42778688) (lf 47001235) (lf 47001235)) (node (lf 17205419922586) (lf 14596203128910) (lf 17205419922586) (lf 17205419922586)) (node (lf 24418845) (lf 8596687921632268) (lf 24418845) (lf 24418845)) (node (lf 34560929471) (lf 16799258171448) (lf 34560929471) (lf 34560929471))) (node (node (lf 81439) (lf 17475181248536) (lf 81439) (lf 81439)) (node (lf 101959) (lf 15347303339044) (lf 101959) (lf 101959)) (node (lf 64872167) (lf 9023573582732302) (lf 64872167) (lf 64872167)) (lf 215325)) (node (node (lf 10492233332311050) (lf 14596199980060) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 31863442061) (lf 15350799304764) (lf 31863442061) (lf 31863442061)) (node (lf 33872489) (lf 8597240898675748) (lf 33872489) (lf 33872489)) (lf 211285))))) (node (node (node (node (node (lf 9735) (lf 221525) (lf 9735) (lf 9735)) (node (lf 28595749) (lf 28479367196) (lf 28595749) (lf 28595749)) (node (lf 8318658068976780) (lf 16246165788732) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 25305976199272) (lf 14315683868708) (lf 25305976199272) (lf 25305976199272))) (node (node (lf 52761223) (lf 17343520503832) (lf 52761223) (lf 52761223)) (node (lf 32930883221) (lf 14180391878708) (lf 32930883221) (lf 32930883221)) (node (lf 126675) (lf 16236078460936) (lf 126675) (lf 126675)) (node (lf 34559355625) (lf 8386822664648746) (lf 34559355625) (lf 34559355625))) (node (node (lf 11416121877) (lf 33865660480) (lf 11416121877) (lf 11416121877)) (node (lf 8740170269) (lf 17483234328660) (lf 8740170269) (lf 8740170269)) (node (lf 33880910028) (lf 8315762698642444) (lf 33880910028) (lf 33880910028)) (node (lf 9024755801373886) (lf 8175856285416508) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 25677346447) (lf 17062862831640) (lf 25677346447) (lf 25677346447)) (node (lf 60661447) (lf 14525085546532) (lf 60661447) (lf 60661447)) (node (lf 8671741968485542) (lf 7329639273875476) (lf 8671741968485542) (lf 8671741968485542)) (lf 213279))) (node (node (node (lf 99987) (lf 209251) (lf 99987) (lf 99987)) (node (lf 8468057615) (lf 12528167971870) (lf 8468057615) (lf 8468057615)) (node (lf 8389164117101710) (lf 16246171031632) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 16808995381) (lf 7331840444631076) (lf 16808995381) (lf 16808995381))) (node (node (lf 40705675) (lf 28496930844) (lf 40705675) (lf 40705675)) (node (lf 5588619561984091158) (lf 14180660314166) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 25473561) (lf 8388192490790920) (lf 25473561) (lf 25473561)) (node (lf 66975475) (lf 9023577340828714) (lf 66975475) (lf 66975475))) (node (node (lf 14592728181394) (lf 33865660512) (lf 14592728181394) (lf 14592728181394)) (node (lf 8740691487) (lf 15352396292104) (lf 8740691487) (lf 8740691487)) (node (lf 124645) (lf 8597924872222732) (lf 124645) (lf 124645)) (node (lf 33880673) (lf 9023167439884348) (lf 33880673) (lf 33880673))) (node (node (lf 25461273) (lf 24441805852) (lf 25461273) (lf 25461273)) (node (lf 28104297097) (lf 17622159654948) (lf 28104297097) (lf 28104297097)) (node (lf 62773995) (lf 12939141607444) (lf 62773995) (lf 62773995)) (lf 197931))) (node (node (node (lf 51712645) (lf 205173) (lf 51712645) (lf 51712645)) (node (lf 48064147) (lf 14177443814430) (lf 48064147) (lf 48064147)) (node (lf 28105611464) (lf 7327988395808776) (lf 28105611464) (lf 28105611464)) (node (lf 34021427925) (lf 9023576535522340) (lf 34021427925) (lf 34021427925))) (node (node (lf 10615528971) (lf 26213924894) (lf 10615528971) (lf 10615528971)) (node (lf 16255315481) (lf 14183613110336) (lf 16255315481) (lf 16255315481)) (node (lf 63003) (lf 6624851241478156) (lf 63003) (lf 63003)) (node (lf 34023009005) (lf 8599304362041394) (lf 34023009005) (lf 34023009005))) (node (node (lf 6414433838244998) (lf 20426274840) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 17070649) (lf 14525079255052) (lf 17070649) (lf 17070649)) (node (lf 30724709) (lf 9023985631160332) (lf 30724709) (lf 30724709)) (node (lf 201607) (lf 9023170124238928) (lf 201607) (lf 201607))) (node (node (lf 47532677) (lf 24184383516) (lf 47532677) (lf 47532677)) (node (lf 61707915) (lf 16247771682858) (lf 61707915) (lf 61707915)) (node (lf 32823885) (lf 8599300335509524) (lf 32823885) (lf 32823885)) (lf 199997))) (node (node (node (lf 52240007) (lf 219517) (lf 52240007) (lf 52240007)) (node (lf 8202250773) (lf 33855406126) (lf 8202250773) (lf 8202250773)) (node (lf 8600134121530564) (lf 8174062599686152) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 66973427) (lf 12254898578474) (lf 66973427) (lf 66973427))) (node (node (lf 54861449) (lf 26220216374) (lf 54861449) (lf 54861449)) (node (lf 49632923) (lf 33855422528) (lf 49632923) (lf 49632923)) (node (lf 128667) (lf 11426238319628) (lf 128667) (lf 128667)) (node (lf 9024618898766012) (lf 16793084132408) (lf 9024618898766012) (lf 9024618898766012))) (node (node (lf 41760403) (lf 8738114216421400) (lf 41760403) (lf 41760403)) (node (lf 27567426181) (lf 16247764342798) (lf 27567426181) (lf 27567426181)) (node (lf 64342725) (lf 17611278544910) (lf 64342725) (lf 64342725)) (lf 208141)) (node (node (lf 85641) (lf 33855406108) (lf 85641) (lf 85641)) (node (lf 28105348749) (lf 29979867192) (lf 28105348749) (lf 28105348749)) (node (lf 34154075366) (lf 8174478674646052) (lf 34154075366) (lf 34154075366)) (lf 216393)))) (node (node (node (node (lf 71301) (lf 218455) (lf 71301) (lf 71301)) (node (lf 16009741) (lf 33317503004) (lf 16009741) (lf 16009741)) (node (lf 14919441935) (lf 16795921606716) (lf 14919441935) (lf 14919441935)) (node (lf 25305975672912) (lf 17614231334948) (lf 25305975672912) (lf 25305975672912))) (node (node (lf 78473) (lf 42753052) (lf 78473) (lf 78473)) (node (lf 32930876053) (lf 17341499867188) (lf 32930876053) (lf 32930876053)) (node (lf 114327) (lf 8175711867140104) (lf 114327) (lf 114327)) (node (lf 17625670871272) (lf 7331841249937450) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 4974933052512019460) (lf 26894712904) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 16794286621) (lf 8954181137791096) (lf 16794286621) (lf 16794286621)) (node (lf 48671) (lf 13075507343372) (lf 48671) (lf 48671)) (node (lf 33881725) (lf 8176268602279996) (lf 33881725) (lf 33881725))) (node (node (lf 15281266963598) (lf 12390725860380) (lf 15281266963598) (lf 15281266963598)) (node (lf 102985) (lf 14526159292452) (lf 102985) (lf 102985)) (node (lf 12674634408839240) (lf 6626089265810452) (lf 12674634408839240) (lf 12674634408839240)) (lf 203041))) (node (node (node (lf 5509637) (lf 207209) (lf 5509637) (lf 5509637)) (node (lf 10633247847107598) (lf 13765120655390) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 21274189) (lf 16248993536104) (lf 21274189) (lf 21274189)) (node (lf 6705586425683814452) (lf 8317827504185380) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 53302923) (lf 33328787484) (lf 53302923) (lf 53302923)) (node (lf 24608853655) (lf 17341768302646) (lf 24608853655) (lf 24608853655)) (node (lf 65385173) (lf 8390116636153864) (lf 65385173) (lf 65385173)) (node (lf 128747) (lf 15966836650034) (lf 128747) (lf 128747))) (node (node (lf 14430743) (lf 34142485600) (lf 14430743) (lf 14430743)) (node (lf 17062194735) (lf 17620541702152) (lf 17062194735) (lf 17062194735)) (node (lf 124647) (lf 8316999649232908) (lf 124647) (lf 124647)) (node (lf 33878593) (lf 9023579756747836) (lf 33878593) (lf 33878593))) (node (node (lf 18979) (lf 27669322780) (lf 18979) (lf 18979)) (node (lf 7614145052117128) (lf 15971282112550) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 65920747) (lf 16237689073684) (lf 65920747) (lf 65920747)) (lf 216367))) (node (node (node (lf 43330181) (lf 213369) (lf 43330181) (lf 43330181)) (node (lf 92725) (lf 17475986571294) (lf 92725) (lf 92725)) (node (lf 124627) (lf 5991532002289672) (lf 124627) (lf 124627)) (node (lf 8883537143515316) (lf 8315216432485414) (lf 8883537143515316) (lf 8883537143515316))) (node (node (lf 9505146761122822) (lf 42778670) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 16257413657) (lf 17344721098816) (lf 16257413657) (lf 16257413657)) (node (lf 113355) (lf 5992632050796556) (lf 113355) (lf 113355)) (node (lf 34560404189) (lf 8601228507404338) (lf 34560404189) (lf 34560404189))) (node (node (lf 7656974857) (lf 6344065068055576) (lf 7656974857) (lf 7656974857)) (node (lf 11267803901884472) (lf 15971275296780) (lf 11267803901884472) (lf 11267803901884472)) (node (lf 28625477) (lf 6625951021549582) (lf 28625477) (lf 28625477)) (node (lf 207763) (lf 9023994757965904) (lf 207763) (lf 207763))) (node (node (lf 7394315783) (lf 13768341875740) (lf 7394315783) (lf 7394315783)) (node (lf 10891856397) (lf 17622161227818) (lf 10891856397) (lf 10891856397)) (node (lf 33885115620) (lf 8601224480872468) (lf 33885115620) (lf 33885115620)) (lf 215361))) (node (node (node (lf 70153) (lf 215423) (lf 70153) (lf 70153)) (node (lf 15718443541) (lf 14596199980078) (lf 15718443541) (lf 15718443541)) (node (lf 8600133718083732) (lf 7329775102217224) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 8953906156129462) (lf 9019454172193834) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 107145) (lf 27423184960) (lf 107145) (lf 107145)) (node (lf 50157211) (lf 17488603052096) (lf 50157211) (lf 50157211)) (node (lf 25475661) (lf 11701116228620) (lf 25475661) (lf 25475661)) (node (lf 6886012574028586078) (lf 16793889441848) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 79499) (lf 13764315349016) (lf 79499) (lf 79499)) (node (lf 28642216581) (lf 14522665423892) (lf 28642216581) (lf 28642216581)) (node (lf 29151847) (lf 8316450161850382) (lf 29151847) (lf 29151847)) (lf 198933)) (node (node (lf 119461) (lf 14595394670620) (lf 119461) (lf 119461)) (node (lf 29717011141) (lf 31733897272) (lf 29717011141) (lf 29717011141)) (node (lf 17486886587598) (lf 9018903611069476) (lf 17486886587598) (lf 17486886587598)) (lf 218445)))) (node (node (node (node (lf 71303) (lf 213345) (lf 71303) (lf 71303)) (node (lf 20630354285604) (lf 17488066179100) (lf 20630354285604) (lf 20630354285604)) (node (lf 6020685853485730830) (lf 14526166108222) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 65923827) (lf 8175715625236516) (lf 65923827) (lf 65923827))) (node (node (lf 71179) (lf 26220194844) (lf 71179) (lf 71179)) (node (lf 16791892478100) (lf 8739767241971764) (lf 16791892478100) (lf 16791892478100)) (node (lf 8670640303869078) (lf 9020136803563528) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 17625670340824) (lf 8317828309491754) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 28628560531) (lf 17344739735628) (lf 28628560531) (lf 28628560531)) (node (lf 32799261) (lf 14522662278152) (lf 32799261) (lf 32799261)) (node (lf 33866321) (lf 16786373242892) (lf 33866321) (lf 33866321)) (node (lf 17347441249) (lf 8177093236006972) (lf 17347441249) (lf 17347441249))) (node (node (lf 17055261) (lf 14039999593500) (lf 17055261) (lf 17055261)) (node (lf 14116229701) (lf 15972892200996) (lf 14116229701) (lf 14116229701)) (node (lf 33481411273) (lf 7330051590738964) (lf 33481411273) (lf 33481411273)) (lf 204069))) (node (node (node (lf 9705989) (lf 211313) (lf 9705989) (lf 9705989)) (node (lf 10770135703634962) (lf 21231599646) (lf 10770135703634962) (lf 10770135703634962)) (node (lf 13040392777) (lf 17623919951980) (lf 13040392777) (lf 13040392777)) (node (lf 34021435093) (lf 8319476771639332) (lf 34021435093) (lf 34021435093))) (node (node (lf 20191755) (lf 34134096924) (lf 20191755) (lf 20191755)) (node (lf 16930540709014) (lf 17066889363510) (lf 16930540709014) (lf 16930540709014)) (node (lf 65385113) (lf 9023985094289416) (lf 65385113) (lf 65385113)) (node (lf 6849983639570143324) (lf 6909080099649586) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 41759383) (lf 20413167640) (lf 41759383) (lf 41759383)) (node (lf 66944695) (lf 14521858017292) (lf 66944695) (lf 66944695)) (node (lf 120515) (lf 9021511729979404) (lf 120515) (lf 120515)) (node (lf 34560669944) (lf 8388200543854660) (lf 34560669944) (lf 34560669944))) (node (node (lf 84643) (lf 33855396892) (lf 84643) (lf 84643)) (node (lf 8177645701662856) (lf 14525087119402) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 61707947) (lf 6909076073117716) (lf 61707947) (lf 61707947)) (lf 219445))) (node (node (node (lf 69127) (lf 219513) (lf 69127) (lf 69127)) (node (lf 15718443571) (lf 24444431406) (lf 15718443571) (lf 15718443571)) (node (lf 6128983214411523140) (lf 8384069322156040) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 8883537139837108) (lf 6909078489036838) (lf 8883537139837108) (lf 8883537139837108))) (node (node (lf 54337159) (lf 12531146714164) (lf 54337159) (lf 54337159)) (node (lf 10985779033828376) (lf 17070110579776) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 114379) (lf 6696319497816076) (lf 114379) (lf 114379)) (node (lf 34560391869) (lf 13081949796408) (lf 34560391869) (lf 34560391869))) (node (node (lf 20574709896) (lf 10878103600152) (lf 20574709896) (lf 20574709896)) (node (lf 104131) (lf 16385202773004) (lf 104131) (lf 104131)) (node (lf 26511909) (lf 6626088460504078) (lf 26511909) (lf 26511909)) (node (lf 198921) (lf 8601373730987116) (lf 198921) (lf 198921))) (node (node (lf 10351220965000198) (lf 17066889341980) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 5984586550283113540) (lf 14527773581362) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 122479) (lf 6626091413294116) (lf 122479) (lf 122479)) (lf 198981))) (node (node (node (lf 9293625257364484) (lf 26212317208) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 15717386773) (lf 33317503022) (lf 15717386773) (lf 15717386773)) (node (lf 60999) (lf 7330049980126216) (lf 60999) (lf 60999)) (node (lf 16271069753) (lf 16240641863722) (lf 16271069753) (lf 16271069753))) (node (node (lf 40708755) (lf 28496930880) (lf 40708755) (lf 40708755)) (node (lf 13081980261530) (lf 14183617829964) (lf 13081980261530) (lf 13081980261530)) (node (lf 32815701) (lf 8174475453420556) (lf 32815701) (lf 32815701)) (node (lf 6885977045520137278) (lf 17620136927288) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 16005645) (lf 20426293272) (lf 16005645) (lf 16005645)) (node (lf 8036082504795268) (lf 17620544847892) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62771943) (lf 8177087061991438) (lf 62771943) (lf 62771943)) (lf 208149)) (node (node (lf 87595) (lf 14595931543580) (lf 87595) (lf 87595)) (node (lf 31864494733) (lf 34418262072) (lf 31864494733) (lf 31864494733)) (node (lf 33873513) (lf 6908391025828900) (lf 33873513) (lf 33873513)) (lf 216399)))) (node (node (node (node (lf 75403) (lf 220075) (lf 75403) (lf 75403)) (node (lf 14910510631) (lf 21231590430) (lf 14910510631) (lf 14910510631)) (node (lf 8389164252632262) (lf 15971289976900) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 8813030826419378) (lf 9020140561659940) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 37558923) (lf 26894700572) (lf 37558923) (lf 37558923)) (node (lf 7664854567) (lf 17341499883572) (lf 7664854567) (lf 7664854567)) (node (lf 31765077) (lf 8387367857063944) (lf 31765077) (lf 31765077)) (node (lf 66976507) (lf 9023165023965226) (lf 66976507) (lf 66976507))) (node (node (lf 28635902613) (lf 28496937044) (lf 28635902613) (lf 28635902613)) (node (lf 97855) (lf 14526151952392) (lf 97855) (lf 97855)) (node (lf 58947) (lf 7331287467587596) (lf 58947) (lf 58947)) (node (lf 17347428929) (lf 9021518172430396) (lf 17347428929) (lf 17347428929))) (node (node (lf 25461279) (lf 17063668104220) (lf 25461279) (lf 25461279)) (node (lf 5912387943877872648) (lf 16385209064484) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 17073763371208) (lf 7330601346556948) (lf 17073763371208) (lf 17073763371208)) (lf 200999))) (node (node (node (lf 18106885) (lf 218023) (lf 18106885) (lf 18106885)) (node (lf 32662973107) (lf 7261745772531742) (lf 32662973107) (lf 32662973107)) (node (lf 28105874121) (lf 17624993693812) (lf 28105874121) (lf 28105874121)) (node (lf 34022484661) (lf 8390120394250276) (lf 34022484661) (lf 34022484661))) (node (node (lf 53811851) (lf 26213908510) (lf 53811851) (lf 53811851)) (node (lf 7664855577) (lf 14183076237376) (lf 7664855577) (lf 7664855577)) (node (lf 63069) (lf 8313288797461516) (lf 63069) (lf 63069)) (node (lf 6849983638762731580) (lf 8597929972496434) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 48049811) (lf 13764315330584) (lf 48049811) (lf 48049811)) (node (lf 8740698681) (lf 15347297047564) (lf 8740698681) (lf 8740698681)) (node (lf 100003) (lf 8390117173024780) (lf 100003) (lf 100003)) (node (lf 67500280) (lf 9023443391535172) (lf 67500280) (lf 67500280))) (node (node (lf 84517) (lf 13768073439260) (lf 84517) (lf 84517)) (node (lf 61709003) (lf 14527771484202) (lf 61709003) (lf 61709003)) (node (lf 32823909) (lf 9020138414176276) (lf 32823909) (lf 32823909)) (lf 220471))) (node (node (node (lf 37556871) (lf 211325) (lf 37556871) (lf 37556871)) (node (lf 7126927893) (lf 27669332014) (lf 7126927893) (lf 7126927893)) (node (lf 29181184661) (lf 11288262494216) (lf 29181184661) (lf 29181184661)) (node (lf 65400563) (lf 8386822127777830) (lf 65400563) (lf 65400563))) (node (node (lf 14177456166022) (lf 24470388790) (lf 14177456166022) (lf 14177456166022)) (node (lf 50166427) (lf 17070915889216) (lf 50166427) (lf 50166427)) (node (lf 128723) (lf 8314800625960972) (lf 128723) (lf 128723)) (node (lf 34019326653) (lf 16243057784888) (lf 34019326653) (lf 34019326653))) (node (node (lf 29031214216) (lf 20426284056) (lf 29031214216) (lf 29031214216)) (node (lf 5840189336398889988) (lf 14521858541582) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61196965) (lf 12938336301070) (lf 61196965) (lf 61196965)) (lf 206089)) (node (node (lf 60640903) (lf 27669331996) (lf 60640903) (lf 60640903)) (node (lf 5984586549879670796) (lf 16797529598002) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 17074789935) (lf 11704337454116) (lf 17074789935) (lf 17074789935)) (lf 206149))) (node (node (node (lf 70279) (lf 26212335640) (lf 70279) (lf 70279)) (node (lf 25414690453) (lf 7190143030029364) (lf 25414690453) (lf 25414690453)) (node (lf 111303) (lf 7330599735944200) (lf 111303) (lf 111303)) (node (lf 6777925770117427256) (lf 6909079025907754) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 47003283) (lf 25200192) (lf 47003283) (lf 47003283)) (node (lf 17205148865690) (lf 8951426721556558) (lf 17205148865690) (lf 17205148865690)) (node (lf 32815645) (lf 9018900389843980) (lf 32815645) (lf 32815645)) (node (lf 34560925375) (lf 17623895038008) (lf 34560925375) (lf 34560925375))) (node (node (lf 16530959) (lf 13764321644568) (lf 16530959) (lf 16530959)) (node (lf 20746823) (lf 14523743364132) (lf 20746823) (lf 20746823)) (node (lf 62770887) (lf 5992633124538388) (lf 62770887) (lf 62770887)) (lf 217373)) (node (node (lf 61691531) (lf 27674057756) (lf 61691531) (lf 61691531)) (node (lf 31867640461) (lf 14527776202812) (lf 31867640461) (lf 31867640461)) (node (lf 28627537) (lf 9019453366887460) (lf 28627537) (lf 28627537)) (lf 212309))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1008b66653421f7d5846d02bc012654821e65285a664680ae10598ed02bc012654821e169991a2b498de0d88a9a629990a0db867e0e583de142994663f81e614f80ae04b8152051989a62380ba01a876e3cf8e8e3a28f660058a3e11d40af62998fe0798ae20d89646593840229b8b6e2d985de653846e3d98e8e3cf83aa1db845602b989a0148202249831220f81bd19fd94a025842a62345a76528ad20db85160e58096623841a16e98ed087c012654821e6468516152cdb618e421f00499522b4836e591964e08798ee089c012654836e2b4841262380960e5850a63f98de0d8990a14f8a9a62981e611b8f663a38f3e0f799462b882267cf45473d890b63e0421f2d68b9e1008db236385de7c94013637821e00483de65140137d698fe642854264c85b664683622b880123588d6a6528aca2e78b422d38b5a65398ee10f8226626813a7cd8f3e3a38f520fe4227070841262340136428ae233b8a8e7d698fe150993216d8a9a62980122c7871e1698c624218e863ce990a33b8a8e2a698a62b880122c7871e1698c624248e9e3ba908e3a58fba15285461508c42089869219f99351a4c6a60298ad61bb467f2a698a61c785a62a3964a59086a21ac807a1cb87221b088f24068ea63fa90de19f8b8a652467f41990462b88a8e0d8964a2b28ba22d08b4e2d68a4265398ee64f8c222fb9f363788bc21dd8825089ca9a629879608999361a8807a1b04227646990a15099322a698a659186a60298ad61bc8a02235895e19f994a1fe988e01a82f27b0822519fcbfa2f89956653863337f8e79169c8a622a993613ec6a60298ad61bc40136428cee2a3854264c9f5a63f8a9a629836e4158e8e3b18ee23e3908a31888a622a99361a980a62b586f60e584fa6468012652841617598ed004d91a1e587fa62382f218c991a0bc806a6428586086801205e421f6378a9a629990a0f799462a38cee2b8821e22988aa64d86a60298ad61bc871e2c7905a3a58f8a316421f63783de6518ae26428cee2a39f5a63f8c420d88a9a629836e5919f6664d86a60298ad60e584fa6469f6a2c7871e1bc86ee28088d623f8902257867e1698f823e18e863a38f3a3b8876e000800e087467f64686a663799462b8990a33b8a8e3108362593869219f8e7e39e99323588df237f8c62374994e2c390861f49ed23a1883e11f8f3a5598bba0ea5f6b33b8a8e0d89052415905a3a18e8e3a58f3a3b8908a3e2876e31885a6000800e18782217d9ca9a629807a1ac86a20f799462b8990a33b8a8e0d89f663a18f3a0ea8c5a3e18e8e3ec908a1af9f6a3184c5b31699097dacd627da8b866525f6b2b28b9e2d38b5a64f5f671a88a8e3eb90861b08c621e58b823588ba6652421f7b0821d3d3d0b63d35f632d68ba17d7c42a6525f5b642853e0d88c262a698a607984763d88e863e083de6518cee316dec216a4a9b642836e0278a9a6528aca0e583c60f7849e141851e637994663f99520d88ae214f8a8e3098c5a3588b9e2d38b5a65398ee10f83aa11c9f573cf94ff42e8f652a6d4fe1278512141851e64698fe6548d6a2a68c5b309836a316990953fd4fe623809e642836e0e58a4e2af8ad20f1994665498de7d598ee7d684ae63f81f266c8252091827625882bd7d6cae2070989a04e843a02e9f364d294a63d0832e3a48ed60655f570db9ebe53f988e54bc14610054ff2dd809e0db816610698ee7d683967d18abe2b58ad20f1842a64d880a64687aa1719952642994633b952e63798fe14f9f5653f5f5b144842a6464c5b0f183de637994614f8cee31690863a18f3a3d8876e00384757d5ccca15c8906349481700b8401202c81626788097d4c96a1da5f4b3b28fb74258fb57d1df4a6299f466425f4f17199197d1c4ce12a9f457d2c09e0e58ad2642995213484ae7d1d91a7d0c5c663f5f3f7cd98997ced89a6538bab0548b661004ba72e98a4a2ea5f370d980ba10e83ad3c2d0d63c25f332ae8b3d7cbcac6370469364699561a499097cac0b62b883ad7c9c15e2745f2342890a63e74fcf41f8fcd64fdf2210f994e1c9993d7c8d8ee1c998e97b8ca227b847531d4874624b5f1f2d98bd12dacb6a1005f1b3578d5a2a05f177b683267c4c2d2014476f2b883b11d8c76e23f87617c3c6a62328ace1bd5f0b37e8e797c1cb622d789d17c0c96a0ae5eff25a82bd7bed02e7bdd0c63ff5ef30b481617bbd0024298ef91ecc7761ec5eeb1e2884d3fcc36e0dc83e93aaceaa3fc5ee728887021de887e2105ee31c088497b7cd563824bdb3528dd12f5cbda2968bd517cc96e0af42c32db89d10abc2c224182ad17bc5f227385ed7b6c27a0b383257b5cab62cf5ed32e48b962a05ecf0b583197b2c922240812a1d95ec71a8887a21d86b9541c9561638cfd4b6cbf22fa9e414b3d2ce541955a15f95194b3d2f24b6857a4b3550716485865415ec3629829a6424143050814a2745ebf29c8a4a027839566cc1f2126588b66c806e018988966cd9b201698c5) (ReplayFast.packedGroup 6 0x82bc9a62738dd13f2d0a63f24f073ea8f0582ac26e04882b1434d0d628690d237860a731f8d21828ccca34a609f31f8d1d7ebcc0a2088b767eb5fc728a87022219fc5826ccb634048d725888d5593ca2a19d964d233c18201448b322488b11b4c8ce7ee86d22e85fdf2579fdd7e9dfa6316609739a8e9b3308d21005c0164098e99655c66e65548d732588d5824c2de823c78227458a728998a5822c75e821c9260ac607b81e90a9402d03e4024fe34358fe1820cd4a18d8c7e3725f9b35286367e640af0dd80ad7f7c8967f748eb23a88e6154607f224893e0858c5227c88b57eec8967ee58ff22598fd81ecc1a41ed07e41e6077241892a34860732828dc1655c47a655606f1b488cd81aca2639a8cc23814dd72258a063258dd52eaccda2ea9fc964fc672289993d7f7cc7a7f7606728a993d7b3ca2a7b348d72258a06235605f09b8a2a0c582be0ad81a281760632828dcd817c22a8094f5f41f8f5d816c89623550c333f856b15a90c1815df5e3e64bab355866e0b5a04a2ea85f9814e02a33f604f0908232014604b28a82860b58325811c77a274604308b80513ffc9ee3ff456b431909d159c56624a85693ffcd3632c889224f8c4a3ff473f1cf8cf580fc27680ec9620ad60372248c4a22d58a719b98a580cc66e7de602f0489efd3ffc8b63ff900a431903e42790da4338cf63778be235b602b7bd909d809c11203e8051808cc5233f5f5728a9f55807ccb2654601b34d9f6d3ddd0d63dd60177e09099804c6fe404d0d640488f1803ccce3358a813e9cfaa3e9600b4388fef41f8fed801cc962818dc9800c93e27f88923128d760ba88b57ffca2a19c9ecd235c23e2355ffb2549ff72c68d017e4ca1a1999f917fcc94621e8a317fbc1b27b95feb22789d17f9c142014473f23b873d7f8ccca3485fdf28188d53ded0a63de5fdb3318cbe2a05fd743190c235e5fd33528dc97b0dec24345fcf024824600f8185353c89e3538c3d7f2ca2635586723845fc706c88417f0c89628088d57efc8962355fbb1b188cd7edc8821de88057eccab22e75faf1dc88117eac896233503b40f90397e9ca0a7e8cb4e5905f9f31a8c862a05f9b11e85f57e5c96e0ad5f932ed8de57e3c96e7d05f8b0b481a20c54f7f3ea8f7d7e1d02a7e0d0d64345f7f33282867dec47a15b5f772868cba1928de17dcc2d628a9ece17d827a0a184997dbca1a32e86623785f6b32e864a6545f671c087697d7d0c64305f5b432900222d4fc73ff90c63f1500342990017d5c66a0a19ecd654ca1a34d8e266548de27d3d0c243190d97d1caee3805f4309d82b57cfdf062a05f3b3198c762a04f1b40f8f193bdd0c63bd5f0f40e903e42b5ec34358f95655c276336856d654ce26651cd3635d593f09b9ecd64dcc8a64cc95e34858ff28086c62344f3b03a8b0b3ce90b63ab4b072c28b0624b58df2d98bcd629cd56593ccda381564b0248185590cab22e844531508ae611455672c08bcd424cb02423caee0fa467f19f801263285d616d98ee101991919fc37a00498ca19f988e424908e6465093424867e623993217198ee11081c2626509319f988e64c990a593909264685ca070831e626952f1a194a30bf9439424c67e623837a00498ca423c422101994a63b8b5a54b508725b82b9205cb022d988160f050673308d25416caee2f3504f2598b3a34944530d784520ea501b05484013a2c0920618e8a18e47d727481421f581853efd0263ef467f00498ca102841e19f4feb28f8f253eec1863e3c7da1ff89d13e1c7061da4f674c792720ce938d3d8c1f23d4c0920914f431c28051230c8c20944f23256892d3bac0a2232825134bc0a27c34d1f347890234b4ee32d38b9d3b1c2de0b680513a9d0ba3b14ea32828dc93a7ca6a2f34e833a080153a5caee2a64e9315094a111cc36214f84713a3caca2e74e8b36f8d9605046f71a987fa1bd4e871a88aa622a86c137cc36e02785120e54dd725688d5371c7f21f489d135ad0b63d84c63271880d316cdc62688dd5308c6a61bd4bc3035892d2a6cdfe2f34a3f42d8f391dbce923d0472f2908ea2413472341a8f2119fdf4e63b45a72d48b5627443130a28575089c36e2b48c320e58022126421f3688d0e32740130db990a2a698a6004849e12a9f4613384de63f98ee64699520f183de30c83662b498de65183962b88022025849a62385b614e993208983aa0c48f3e42e8f51004c3c600440af2d68401004ca9a629990a0db98de0d880126548ad202b9932150821e64685160e583de02599466238ae208983aa3cf8e8e3d48f660c498ee7d081e611b431304d83fa2d08b466528db62e7422710d85a663b421f08998ee0c4988e19f98de64280ae64c854200499522b483622a698a60db801e054839662683de14280ba65198fe1db81e6087467f0db84022d69f5d169c4521139f390c4d8de64280ae64c854200499522b483622a698a60db809605183960f7850a65198fe2b881e611b8f663a38f3e0ea8452)) (q (ReplayFast.packedGroup 6 0x8afcc4a33f62bb124847a32a62b72ed8de98accab23165f5b34d9f593a3cb5a3a362af87488298aac14610062a71ab89d17e6c2d67e662a302583952cdcb2a2cd8a818a7cb4e2a0501f4078fbe1ae629b2cd86ca1d6629735585f58a4cd3632c8d6e33d8be2377628f2ce8d298a2cbca2f18a818a1cac61bb62830b481b60c561f37e0a1f2379818a18f832189fc71a24b4fd33f487b989ec8ae80ae02a33d50af33d88f323c90ad89dc7822044c2f30b8c9d89cc58233f626f3558e1189ac9221da6267221a2631c0883d897c2760af625b7e28ffd895ded282d8dc1041c10609c82b1894ca027f088d231086b27eb624f26287b9892c1220ab62471dd8991890ccbe30f623f02686e988ec9ca2036237026a2332b386f188bc6fe7c5616f276893621b86b685b622b06b8051889c6f22b1880d888c0ca0f0621f3528636374621b04782ad885ce6a34fa2133308e011cfc73e08180de0ab620f04782bd882c49230f608723fa085856ccba85662072cc8a811cfcfca408873d880cad630861ff24a82bd87ecfee40d61f709b82bd87cdf823f88d362ec8dde23b882987bc6b23109fa987ac6760c6605381488b5879c09a1bb61e32718811877c7ba3f68efd876c672875cd5638161d33fb8f15873e0b627461cb2ed8de5871e1be1d961c32ce8d1d86fc92234a61bb7b4877e200447f334847e30f61b72628ddd831c956166a0c586ccd3632c8ddd86bc5ea2745017224876a1d886fa1ac90167bd88ad86ac03e09161a735589d1868cb66100619f7c1883a1e4609b163a099866c702210619782d8dc9864c782201618f02386e91cfcc4a2c6873d862c9060c961872b08b9d860c77e274617f04f818509fc28a09f60f77ee86c683d5efb7be88ad85ec1262598b3a84147af1ad88b21eba1773f6900585cc29664361332768c5284c616f22c9ef640b8a113f1c9ea1ad8fc622c616b2088c0a3aaceaa420616707b8315858c27a014615f32ca15b34d8de1855c2d60c561532598b3a853d0ba1d9614b2c48d25851cace1bb61433858d1d84fc18a078613b1de883d32bcbba20a4ca332b8a4e32861372768e46312a133284a12f7be88b584ac27a08061272c083c1848df062f44e0b34f8e097fdce5a7fd4017005901d19fc67e0048525847caba1bb43130ed8311846c1460615faf7eb8cf5845cb823024e833a08edd839c0a62b58395838cd3e3815faf23b87397e4cd3e3805f171dd8821435c5060f28571431cb3a1da90bb2488d2542dc98a35e50a702886ed428c77a21050972ed865e37a508b1f289d141fcb3a1d8506b34d9f91418caba1b9504b021808e23446db1b69fa9411cac22b18d1a248875909fc27e0144fd33f88fd140fca167eb4fff258a0e11b4c8961b44fab2d38ba137bca2a7c54a3338a8ffd205c4ea83944770dd88150e9c3620e9436b0da847511bc36a11b43af0d883ad0eac3620ea43fb0d983f91aec6a21ae46bf1a886bd1b0c6a21b04827285882522dc89222d48af22488ad22ec89222e4a132848a31378ca1a37843032878301379ca1a3794ddf2868ddd20cca1a37b482f285883120aca1620b482328588210e2ca1620a435f0d783893dccfaa3dc48f340f88f13c0d03e3c04eb74258eb5409d0ba4224fb342e8fb13cad0ba3ca4fdb41f8fd9408d0a64284fd74318fd53dad0c63da4f5b4318f59264d0d62644f933e490613f0cf923f04edb4098ed93afd0263af4f8b41a8f893b9d06a3b94a4342d8a413a0d0b63a04ed342d8ed1290d046290501f4128a41264d02226448f340788f1405d01623c60ab2b883b30d883b17fcca127fc421f2ad821d7eec95a2809fb937aca1a37a550732d950581bca0681b5f472899f45828c96e8284e8725aa0a901ec07a3a1501b0dd9019089c50a0894b6b0dd8b697b7ca267b75eeb2889ee90e5c36e0e546e71a986e51bcc6a61bc4c3f2278c3d080c8a208043c30dc83c1237c89623748d322588d1236c89623647931ab87911bac6a61ba46ef1a986ed210ca22210471b1aa8719100c3761004847288884520fca2220f484b2888849213ca222134e132898e11380ca263804e0b2898e09632c012632449b0de849966cc37a66c611309d85f10c8ca2a0c8431728a83150c6ca2a0c64e072898e05383ca26383604b19aa04981acd3e81a4d4f3338d4d7b6ca2a7b6610f09a82b10c9ca2a0c9610b21d8b827a561071c088861da61031dd87ad83fc77a20360fb7e280510c7ca2a0c760178058cfd83dcd9a20260f3222875d81bc896323a06d7d1ccd67d160ef24a82b583aca221c0892d839c4de13b9c01838c2b60af822e8095f8b28a9f89837c6b21d760db19a828615b5f5b3159f59835c12209b9efd3f7d03e3f75f5b22489fe18a9f59834d00a4335f5b35d82167d64fc73f18739833c1a206a8051832c9261da60c732c8e1a34d89fe18a8c4e4308d7580fc23e80f5f237c8869d830c87a30660bf3e9869d82edec21a760b73518d422a060b32208801) (ReplayFast.packedGroup 6 0x5f4e482919578f2468a2623e8d9a93f576b2898a2a3898e56509968b0cb949d1a2d68a1a2a4e65fc468b1a297d21a698351a2c6861a297ed59fd76a59f840e5a9576b10284265e356fb59c96fa10697355a2d7f22468a262478a2a19e847a15c85ba18da4e25a2976a0f1974d5dad7f224688fa1a6a46e93797095a2e5061a6968a1029769941d79e10296b95fce44694196925c4a4ee10297725f3869a1a1982a5fca4e236685d614952af0d0834a4ab6507911868e5a2841e5c2644794197ce1a197f22898a2a91165072898a2a1a0868e5f4a4470f1a44619e6503109986d93fcd2639e64ef93b8426107981193ecf323af80e193dc0ea3af8f3193cca5a2e864ef5c4842a5cd64eb26c8996374a4e1939c636938ca2639d64df1458d2159ac2ee0ba966992de4b628aa4de52683464ac64df0ca83324c464db526832a4c464d728aa4aa931e4c651b64d3480a4cf45f833244d64cb4f1833a49e64ab0ca83324bb646f289a46e92a8e563899615931c3464a864c3531833250e64bf573947692ec3324f364b728a92964d0833a50864b34f3a4af0d192f5911c91a247857615c85d691164ab289a4aa91b961e38f961192aca2657795ce38b95d5929c48630f64a32ee9409927c65619894ad926c3464d464970d192b9924d26e2888a2a4a1819249a648f02c80e1922ca3e9184feb3faa461921c91e28a88fa4c9946e0d1a20e4a852ab2898a2a0d292aa5278bbe50f64832898d9a39d647f51ca47b0cc95c991dc0b6915561b3998e3a394961991cc0b60ec646f2898e3291ace623929619919c9b2289899639d8e7a31f8dd1918c0ba115a455911ca2628aa44619e52ab288891e28a88fa523834688392a9917ca222898bd5916c2a203864572b983ad914d5d2913c3324f4644b02e8ae20eb644726d89b211e85fd910c96e34a643f13384d670e63070a9a3057d2c0721ae9f4a05e40d703580ca210643b2d6901990dcb4e2c088362f4643303aa42f3f08ec190acbbe37948271bf8862209642732c8e2a377456324a8e023818b0215883c1908cc32126641f90784d612a9bf5907dc1612f9d61578c876578641b217886657955e321a887a578610b393a109905c95e2818c7a7ea41b706d9ef1857ce1a85761cf282a1cd1d5c7562ae808e1bc614f259a14d904cab22b08d19903c9462188a11902c1ee0538051901c946900c9e228463ff4b79fba4b863fb032a3698fde1fa20863f343890e63fb903a20888e22844113258811208e82b18fbc94621e82558facb3234963e730984711bbc08e2ae87561bb63e32d6a3df2b28ba18f6c09606163d72c6913d8f4d07a40d63cf2818a0a30863cb6fa82fe6a563c72b18ace31663c32d9a2a9734ca0a2e58dcd676e3c28f19cd210799d98f1c4061029a058f0dbba6f9841266863bf248890222187598eee3ba70a840a68f63bb104840666d5f2f74099ea1079bc9762dd8a7cb99e210399a97cbc41a7cb5d8b6919c321029d0966fd9be104841e6f459bf67c840666f5a0b75c9a0a10a9d898edc41a78c63b307081da21063af007803e09263ab006803209263a725288768e563a38e8a3a6746841269563a7105842a67963a37849cfa1069a358e7c39232485258e6c03600ea00d8e5ce5a8b36393314a3917cbc4266f05bab6ea9ca68d099cd323ca063239f2e7ea639381f82164038f7213d5cd71309ba5608d8223405a0f735a392103840a68363936fd841a6685cd77359bba10999d9766c03e0945b376cd9d9a6fe84de6c05d9b13684d66d15b377599b3613b9be1757dd5e75a9daa33b9d99757e3927658cea757639333c8ce6759638f02482518e2c9fa05d82f5888cb02888638702880518e0c9de284637f2778876284637b277886e28441bb06e81b6014637702780a623463732988a6e2f4636f2928bd18dac3c23358b02384498326088218d9c98a208635f7eaa35e7ef63637ef9faa07ca35f02882453dfcf7e3fd635b1e2805163fc95a63f63572d587918d4ca5a2cf634f024809a23460cf8c8a0cd8d2cb362cf60cf8339f138c883220c782827c4634704580fe0146343025a2e58cfc9c6200633b0b5831d8cdc90624987658ccc88a1d8632f1c4a32b06b88418c9ca6a32963230b3827a0c6631f12e854d84ac2ce84a456b33f856a35f631b3af905d8c5c2ce2746313216a1631dd838957fc28285854eb57f8bba53a48f323c8d01804ca16804630f29a8ba18abc1928ab83013dbc8b63db84f18c2cb8e35e630707a828d8c0c09e8bfcad20e562fb0288c218bdcdea7e18a118bccaf62bc892d8bbc9da22d62eb24d894224e92fd8accab68ac42570958a118b9caca0e562e306c83158b7c9da81462db31489ea81462d71ad88b1834e0d265162d3313a01734da01637862cf33f98237c38a115eae2ce608971213097a98b3e2ce5ef84e65c062cf12e84b25d162cb24f8c4a27ba0513dbd00a3db62c704a90d309d9efd095d0d240a424f095802209362c387e8829))) (q (q (ReplayFast.packedGroup 6 0x313861295aa69a0cb833e509669b0cfa67e338832e9a193aa191861231385962e0a05599fc33e99f66972c68952408873a23b9ff922bc87222b66930cd928d9a3c6b21d8668b509a68739f98a59a0c1f2180667f0cb94214b0c58a165859e4b0667b1ad8b1a79d48af27a86b62c688ad99dc6129666673214a0dd99bccda19ba26d99acac61b948af25488ad999c276540627b1c0888695c4c933248c722a05faf24fa2793f3c76e3b248af22b90067bd8fce4279fad998cb6e1e4665f195a15d996cb1a82666572918bd13d0c6aa3d054fb166858e53e66531ac87b5993cb761ed61ef27a8b1a8b58fc67bd88ee4279ff9341cea63ac473b4088fca341a1ee1ce664b2e287b9991ccda3804cff32d858a33f66432ac8b3d98fc656191957598edf2a02d8f3903fc0fe014646717fa46617e66372219ee198ccb1a21c8c19967c85e064a59d03fc27e0ed80fe06b871203661d321781920c0a1d2967662f2c48b1a5618886256870298ac1261da662729e8c9d988ddc61389c19987e3360ac4cdf2988a76337a591986ca562998b3d8bce2f22cf651329886aa29b86ae944661724fa051984c27615d660f5d396f212f97c5880c0a6880660b2b09f61981c09e8b9630f2958a722e861731c28f211f0ca4e8c347b71ed897a1f058ab62aa171980c9022418571847c74a84765ff07c85f597ec93e80d65f728f83a597ccac62d58b9996dc906240857295da5b597bca4a29a8c9962ac29a0a898a997acace0268c21979c4a66d065e323e89d1977cac22b188dd976ca4e29a8b9985ce1726d765d71dd885a2efa5d38fc8de9973c70a1da65cb216a381971def680d65c3069a2298b4ccb28b465bf34f8dcd96ec8fe03665b70ed80517bec94a2778c527be65b33129ef996bde3e74d84167a565ab34d82558becac68be65a71c0a49189cccb689c5efb21b86b67be8a117c9ca263559f2617e6327292a325148c36e14846d325686d135dc6123138d75815c69e8158d71968cbba9678eaa305659f2eea161893c97e893659b3138b8235c65977519e561019c816addade6a884066ad65931aa889a24b658f2e28c15962d11a0cf9159843c96208ba10d961d1560cf9115080c482080658323d89120ac420309a820195fc8f624482b583bc90283b657b09c80d995dc37a0dc8571619c27661982bd95cc76a1d7a0232ae8c21454c93e808514f4539152014512f44b912a01440f708fa21903cc0f200080f533eccfa2398d0595bc276883656b32c8656654619b221a199333ccda3338499959cbb22178c1594ec9ea8b55ff72519ff5867c99e8676133252a1313f1c93a3f150472ac904592ac32e92a649f199a49d906c86a90663e712ba3e5425ccba425648709e831590fc4de90f506b3879069826c9568266483289a5398c1c9da92162072b3a481158cd3688140d30348561030c0c28c141b71e281b58f6c1468f661eb0a1a1e97e6c66a7e64c3730d8a6a2978bd230e8e11958ca1a28c6303147a30181bc95a81b655f352a55b18da005955c48635363672eca3663794de332c8de18d6c84a21187128d665537fc887a40d907a3074f232258f21953c8621bf8821952c9d2867c1568676033336a031430ccb24309945951c5361488c3232665430b58a2a3528a0a274653f09b82be7e2a02594ec89a1aa896e94dccc224b65271a986aa256a52594ccc7e31657b75eda53213484e6705653376f9e561369c31619c90215c57b777e9c821329e555cdd7b65cd84c2619652f24689d194ad0da7d79945949c1261d764e3222a4e1948c6a629d8a5225888d27ea823e327651f0a9892d946db366d984a66c5651724782bd944cbce21363a7277a3a58eee3367bf5f2f8ee9f2d943c3e60ab64ef0df9d8a10899bd177c5de27464e31a986aa048896a1d752639388e6238f9261938d20a38b921592de4e238d8e662a0a4b693b650b25b889a1aa8cca09d892d93bd20a485a4ea289889a33086aa25b892e09ba4cd93ad0fe0d19135939c28615d64e32a0a4b6492920238e925e3308a26480889a1aaa4e225b892e09ba46d938d10a0d09159937cc7e25ba09591be46e45664d70f78d1d92dce5a3979201924c1a61e28841921c936284648323286f1881ce267dd4d7f2c9a20535ccd7225f8d7d913cb863056137252a135911c1528685f872849f8637946f70268ac61bd58775c997835e0840660057d391394795f3ca2228a973f006801e06f51ab28b928d469d1a646a8a815abd6ae107973d5dac3c20fa468b1a296a724788fa883567393b969259c84225a952ab29a84011a2c68a935a4ca921468b4aa97ce5f492aa5da97ce1a2a4ea149847a26d89b22898a2a19e85fa5e3c14602b576b4aaa4455b4d78e93856630de837617f52ab93986361a28a22289891e23e81d607082be92d976a5fb96625b482a22f5a49261d832e4aa646f0cb918d7cac3627ca646711e867960dc91e23e82b15fcc02606157cf5f386961a397ed5f3d7ce1a69829) (ReplayFast.packedGroup 6 0x1dea32d87bc87a21d95793fce61a3fc615f2b18c21837c0fe9326037258810623486de01450b307c809e09440ff0cb80fd3dfdf469909ed63704647162859e4b540ff8b4833e15a8f7e2c680fe4e3859680d93aa32d86467fe90b23e98a321a760374e3859695b89624d9940e1938c5228ca6ad03fcb1a455915a2548a1e235a21a046822a503820622480fe4ea826232d858a23ca1ee1be86fe4fc93fe220877a92489eb88a884103fcb1a455915a254a56e23f936680da6e24ff80fe83081a64fc9eea27aa2d62eb900641ea631830e69203f6037455915a21488664ffa49203f6003028a2057ebc3b60365dd3162859e49d5ac3240a1fd42bcb1a83050172ed93653dfe6aa405833e3df9ac242ba2c698f82fa8b18ce26b3c67a6b1ce7a7745ac30cba02e09c8202046856a18d88d68b1a63e25a812235282fa45691564ea80523b1858a7eb93fe4d9867a91981920549ac1454c0523b181422748156078420308a82013dfc32e0cfa6aa405856a8b193aa32d858a3df938e4d99ac6503915242c8fa628ca6a56b1d366455915a28981223528896281a10e412a02e09c8ec601489d21e287824ff93f2064885e2e2a5a13dfe2c64ea858a1918cb6455915a289896a04888d618da24a046822a80b891209c8ec601493667eb93fe0648bba3df9ac26b38dfe6b14f7f0988d4a055815227485fe28284624fc854e3dfa59d7ebe27a0699ee5434c58a1659375412c96a08e9049432c32e4f850af1628596999a02d405c32e0cf93e128cc60a4e3473f0de837617b456b8b2856a92e95cd15ae2ca28790ca15a8892312893e966873e7eb8a32555826232d9016220888a56a95861bf8b1a42b501724f8c4a27b90165618b1a80d501724f8c4a27b812225a901528ce2ca7eb8ce239f873e15a8a1e28c90d25454a330858a328945faf0cc873d434e2ca15a873e0cca59a43490da85750d37bd9f5e65595d234da001405d0162c48cf60ab909e081a5c51cfd0ca966856a24f89ee8b2a6d243493b621e9ff284d873e40c50d324f8c4a27b8a1e222812225a90d24e6826232d90162c4a02e7eb8926837603733d909e7bd9f5e2e1a0360ba8d7115ae2ca966856a3f2d5ba30bc3324f0456b432a2ca3388c2e3f289fe9a8a6d625480f60cc95165558c4e18a858232d8b8615a625362995d13f2cce24328c2e258a2ca9b4894a278a62640c90223f2a6a24e68cb64ed8b1a21e9ff6894858208f937930bc88a30b66272849ff221493b630bd8fe08e823e30b61a71e082de8694c2f7eea33230b8ab698966d70cc958599fe32e3b14c2f2588a0222598fe1b1812230b822e1d789163d081421e0a67d8a4d0da7bd9f5e80050cb9b5a2ca432a2924bba6d256595ba27f8c4a24f88ae561812225aa6fa5558cb60ab820680d8ffa7bd8fe242794c633da59e2c4a10656a66fb31288ae96ce2c6561615f65595d2857866653162938b2a62e9b590ca8a4a2ca0cc93c296c812221da1369bbc2060ab662f0cc93b996cc9e225293c296c93b5966e6d68a4e2ca92a9279432e6d68b2a6ee8a492ee9b49596545896218a8c4e96690be4328fe2408a56e555858233ea62e56aa59e53162939bba2ca338894a0cc89e24ee937a3138e7e21d8a1240a902e40c9f827d790228a4a2724f498a64e666f784380519bbe6ee03da4a99bce19a56a66ef9b5a2ca03d92799bacac62b09fa99b9c8669b8c6fe3aac1922ee8ea99b7c09209266db2b18b9d9b5c33a0caa6d1255c9561638cb623c66d38b293c5428c88242866cf0cc93799b2c33a4b866c70cc93b59b0ca5a2e766bf09883019adca722e74caf1bf8cad88bc62688b668f2148c1999fc88a1b18805997e68e22c61ef21ca1ed02fc0be01462cb261a67d8afc96a222876935dc93e8af49878b2a65e4369ef60cd833e0cb89864a3a21a08f8d758b2e6aa9ad833e0cb93aa32d858a9af940e8b2820688666bf03d89859adc9869aa833e0cba6b59aecb1a49f66b765594259acc44a0fe669b018835d080c2da08062278898805046c11a08d82ad9a4c8829244d770818d76503668b1de888220365fb24982bd88bcb8635c504b1b5904a8d3a37602a4857215a22d261c9869a6656b0818d7727ba5f9261e67e9aa859695a8c4e0cb833e261a65e35d90de4088cfa2c4895224f940e4fc93e28ccc6c6048a331261c33e0cb898650962d30cfa69135dc596195a2d1261e69a0cf832e2619421328c866306498716589863138ce239f8ca1261e56a0cb833e4fca68a9aa89621848c4e165833e0cb8a1e4ea8cb619182622619f2233e9ffa2c493e204786c61d849872808596214888222293fe26193e1328cca278149872548b1a1bfa69623c90ca261897635d668b0cf832e338a6899abdf2233e668b376a6899aac3360cf832e4a366a7193869d9a8c96295b608f3b1a08d30bc9c62689fba1b18c2e2b088018fdc6fe218a3f59a7c9e28b3c94a8b34eab3068eaa20a656b95aa69b0cb833e4e3656b99f89f6)) (q (ReplayFast.packedGroup 6 0x34a629b8c0a606374627335b84d235e624b34d8d79881c8a22278499830cdea23ba365823c732954605339395d5811ce36576603738d8e4e577602b1c38841587ce4e38d961d6b3c87a6b35feb2e18d79765c95e7f054fb53e92c616092d15ffc88696951b325aa61d42ac7820585057226a2a540fcafe2f44fc72c68c093c4d7fe101977d3bddbde721841a6724eab2278ca5148c37a1484cfb2208b2b1de884527acb867964977288a04523cc6de23448af7b98b3d1ebc922036456b90c86b90edcfb241541071de887e89840ff2a09f1a7fa40cb837811e03fa0de1eb80ca0ed951604195ba31488ae2c689521c7856a282a21a08193c60b289f281f8b2a3fe90064039ef623b8fe241e8f064278cfa531873a23c80a21bc82528818aba2b581f271d84a676548f323c9fb656a48f32198bba40f473b05986220bd410722ba0de1eb80fe0ed8b1a032951647e920215a8a0a287896284393c60b2a56e555826232d85827fe909a42790aa3c28f763bd907a3528106081823a1ce94c61968302154818a115a68e078473b47e9202254816605f805218882f625d88f21bf95aa220a1fd041c96222588d20ad810680d86de247a08d0edc0ca22b80fe1ce83b68e0473b27a80ca22b856a1eb8a0a83780fe258a10e886823a21e833244d91321ce88821dea32e014817e3aa473b2548a1e4e6937a4ef826232d8b1a16086fe1ce88f240c89767fc4eab06981e127ac0ca22ba0de03fa56e88689620edc2060cc937a4f0887a84c40cb837811e15aa0de1eb88d622b8a0a03f80ca2c6a21a046822a0ed91fa480871e3f182720af88fe531a6e656a877a8ca40cb0cc80ca15aa0de1eb88d622b895203f8a1e44d939a4f091320988cb622489da7fc902a40486fa1bf93be886811a220877a924822a27a40cb837811e837856a22b87ae03f8f122c680ca214888256a88ae1bf80fe2c68ea90edc88256a885246c40cb0ab8236235871e28280ca80aa225032d2020ab823608a82766b0a57689788fe05f805203283b695e602b1de96a756a886646ce6e25314f130cc8f11454cb1a9544f1383782ae08d822a09d9ac289788fe1eb88ae03f93c62c6887a44da57683093be9b893512cae02a22d40cb032847a61948af83780fe3c488ae0488b2a45496a6545955656e8c5224fa2724279ef681f91b15a9d1522ca88ae83781223c480fe0cc91b12cac7ae22b888a837a4e225a812203f856a97196a647e8b2a892a0dd5a9c33283788ae048896a971856a1eb888a93880fe44ca21a2cac2365a9a02e244892609c876a8a680522ca878205fa1ce7f9c14e0785acf21a957d46cd37a4e693c24f18c521608cb624f89da9bba051454e0de09da02e22b4fc7014878205fa2253c4e0de1eb80fe15a88d6258915222b8122938888a7ee86c6310875e31b870247e91b246f91e644c894a32d858221a89e68e54c2f0cc913122bc0fe9b195851ebc0fe30b95963f18f1230b80fe1eb951656e8c5222b507724482727f94f1330b80fe5658c2e3f1915215a80fe8379ace2588a064f195560b28872160a6963c490765318cb62548b1a340909a3dd82621968302154845698c5efb188a3896b3c8d65454c2f03fa62e6b3a2ca3f180fe7be8c2d8b2c0fe98b894a2778fc621b8a126b380fe45490320cc90224e68cb61609ff56b3c0fe1eba6cd454e6a28374fc703f8fc645495d21eb951633882fa8b2955616086626b362cb83780fe3f1a5b185cc0a21d7606f277a5d5454c7ae03f8fc6565958654593c68b2955632d858245495ba24f82168b6515303f856a83795964f1a2ca55582ca0488a06843a06e41291520988a26531865a87495aa06ba19a09ca1721e1a399454ca06225826247e920234f8a2645488869994eab3aa94c58b2e2c68374fc703fa0de3f181229b14fc73f180fe98b4fc78b283321eb80fe21da3820818fc64f06383886a0dd8b2c0fe83787ae8b2a6c60cca0de25889de25287ae03f939a4de887632d8582284902a40c8fe24088d022c4a10696662cb8b1a56e886950a258820687ba1325604fc784c93791ebe2ca03fa382565a0de15a88d656e86b64f187ae254871e3388e7a21c88ae310a21a04682061baa53a4018fda18d9e2a31682ee99347af03fa0de15a88d68e095ba8b2959622b8c4221c8b1a4f1a69209882ca27e8952886820694e8fc63fe90061be86fe3c2907a56a94c61968302062a6a6213899e1dca21e2dd87ad9a9cbae98c669365595558e0c3328b2a0de15a88d603fa21a08193ba85b93c18b2e2ca0b2a0de15a88d603fa382048896a89783325659556098811a89ea66756a94c6196a1d1971c26a08a82b18e0e2ca03fa6d58b2e0de15a80fe8b2893e4ee93c64ed88768e0902a3f8a5c5989cbb24ef65c703f856a837812225a93ba235811a89ea59b4efa59e4d462d7310a3a58b2c8d64f0625308388b588ac0260128245837e4aa83761bb050818531bca0a22281267ee86c631b87622caa1ba2cd61ff) (ReplayFast.packedGroup 6 0x8f9d95995caba3476563083a5618ddcb4e9958fa92f0e3768bf4b072f08b058c5c8a28c542c30b08601a02c9eea02671330ca7117c0c92a7b2812a34b9f01a00ca06225a41631e9fde34799321a98aba028a22a2468cc632fa68e2a0a0b6a0063870f785253a8cd423a887c1042c12280b810a0ab826a8e1662f019a62da02c93a22d6807222880da00c5a637067ff16f85c23e367fb10e80ba7cda7f70658eda3d261872d3a1859fcceb603867ef1f9a11d1f5c09a1f54f572aea1e50fecf560fe67eb3ab80e19d7c0b20198a9e1caa75e1e667e72589fa99f8e0ee9104e833a082199f7cf922c767db28f905e3b0a4722c7858e03b67d71cc80662e2a6cd9bbc1e69bb67d302da0a90dac53e0da67cf2898e79317c8a631767cb023a2859f1cdaa2e9631b2c7a31a03b67c3145a2fd79bc11e17c594f653873279b61c7259a1c59efce5e03267bb57f892d977ccc28258d3e8858e6a3198d2a3738b4e35f60bf977a305410e0be41067b732ea7b1209ce2e25288629ed88263f88fee40a90e2284897e37867b72528cb2262897a09560173128cb2805447f350847d8c2c9fe18ba3099ece40e2ef902a3f89f8286de1b695367af08388b19eaca062259fde31ea41637080a2371a2859e9ccc287567377ff8672355892a9cd831d9e8c2d627461af179a1ad894c9f2894679f330a1d9765cc8a765677f2cea77d9e6ccc241367978139fbd9e4ca06274605f25ba05d759cc8a759678f04782b99e2ce3e194a06d9e1c63e1a760eb259a0e99cec9de216a7399e0c9ca269888a1b38182201677f259876998bca9298b5d1f0b58d5619c85f96bbdd0672d843a6b6589b6269aed6bad96a7aa87327a0589b62687326ba58ef747873263b5c4f1cc9c4d622c066622677b19ca0699ddde5e745843e731436b12b8369985cc52985601f27b8c4a80744b735884b59dce20666c8c3a274676f09a822a7e56053396a0519dacc52166a6159d9c4a6767676309b83159d7cfc23b080e59d6c7327d267571ea9f499b0ca469b065ef97ba1859a6caaa9a6503f24b9f0640f507709a90757dfc66a7df52db9d592da78b8be278c675778d9e462ff9e519d4c1c20c5616709b82be94f81ca859674f0b48315792e74e33c8cea792674f7988cee79366232bb9b672d3a4b5205db66205a621755c4e66f844bb12e84a116ac5aa12b84da6f945ab70084c2755454725ba28d0dac5aa15183690edc05e2a3873222a86be0ed8b1d9d2cfe27e09f1623b8ddd7c3ce3632c9f0d9d1ccca15b5feb27f862e7fa67437e3a11202182518abc6fe8ab673f2c48c0d872cd36872673b2ef87768fca42987ad64e273a1e9860e1822a067379528e117deccca7de65df8029029811dd8270f84a6772410b09c810a7bf5d8b7969c3e75fc40e7455c3b8039f916fec47a1805b472ac8d1d1cfcd363878ddd0c4c73e3558cda17e83123b1501f1a8901d6ceccc23835b0397788de7ef87fa256a1e566fcdfe2f54feb80d95d238795cd38acaba1bc479b1e6872a1ae49871d286e513ae0463978e5a38a95d1138cfea0d744b7392898512cc4b613899be13984b26d144b76c084b670e84c66f944b712d84ea6fe5b036c09b0a12e9b1566fc4e26ce84c26de44e313b84e212f9d7d667dd8a66f842a105999d0dacc260da67332aa84ee01d835d3d5c19e3b68f559cbca960d766ef14fa6ed9cac9ce0c96727389a249830df823f88bb280282fe83067230bb869d9c7c27206a8315864c12225a8a021b198fe222904a1d7822e3d0817e864671b9c684d612f9d699c6db6a1299b49086c1e6086671764b873278a671314399b19c3c07e3ec8b8a1ae670b1e1884d811e04638e8e66585604781195c99bfc2629bf67072eca0099c0c9da27789e64fb669f391a69d608c94a608669f313a69d9bfc2ca87466fb19c82d68759ede24aa4460c966ef28f8d6a91c8a3a0da66e32a4873203ca42e1ae5f0f2528b1a7fc9f0e33d5bab7289c9610584061049ba99b6c8a222582519b5c0b29b4c05a03a66cf2a49f2a9abc6ba3ec8f3d8fec2d63559fca91185f9816e36a8fe82820c95d67258a059128c4a26fe9d7e1329d65128c4a270e84a677144a312884b2706600b3f89f8280266a725b8d216c1db061319c192c1cb0689f52c34b092cd9a4ccba38f82556e9dba678184d6724668f07b824532ac8962278ca98adc6528ad666709ba155802c82a0e288ee86d482f37aa00a20b664f3558e0198cd37a5458332511662f1cc86b96d9db4e6d984e66c1661f0858622663605f81782ce94f65f32db8401975ce3657154cf39394cd557ce4e5574c8309d8cca95d46db320895e1b6619f272a19d411c96641162ef24da2ed882ccd288265c71f4a5f194ec93a94e65b30b3a4858fbce368fb62df24fa2dd7dcc73e7dc65a79b68805966c77e2dc639b31e9fb98e5c50a30c8ca986fc8fe86f63832c098dd8cacb221c187598b6ce66570581b3318d295abd6ae60662cb02783958a9cb22)))) (q (q (q (ReplayFast.packedGroup 6 0x2918a4a2f35b171e89841386cce291a85aa38b8e1a5734e2712e85b66c1481725a812a7d945ab91a8e3e38c8e2658444bb2059b1690f9b0a1369b79128c4ba16a84a112ec4ba7555b17205a43e13284d26c545e33328cc219e45df17885dd867da4a70d8426794616339e8e763438dd182fc1f2092606f0b5a295474e28a88551a37e09269465d1a24749195652c73265246bf1cc86bd805c6728fe5f6b019a6cd7c9c0669b85ebb2aba70d706c05a9235c13250a7ad1e6ca9e1e6599738ea2b51b0caae1b059872d39fb1622c0de62252af250a25149ace1a86c52639448829494c9ba8675233057a66148bc15e97c46db28086d948ac85e96851533969151488ce4299d521f0b79f25144c51202782451b0c07e1b04c1b306a3d28c1521b09b811283351f3356a209473c29e03b51c71729f0546ddc1e7048ce6706519b12f84c672448f328088f1464ca2a27489120c6514b0dd801e01181527c4512f662999612b9985448da6e7a5842671a50f751d90f351a8c4a51c4e7339ca4aa8b4a4c939cce724c9926a0d3933939cd2ae9314cdf39486528724bdf094805209c8ffd20acbde20a912e4804bdf20a82fa0cba58920acbde20a910a4568342480482b39c90f609b8bde28a882a338914a1ab889a480925e32c8e327d5a0664738cde468863e1628932258896a4858bbe490921e438a0163fb925221590f139cd93e43d48d37ea851e2344bdf43d882a28a8ce24668bde4488e7293a51232f7919a28a882a338a86a39cc26e2589f563374c9b28190552f7d19a464882a338914a00a8a6e29d804e0118a62294803a46d8e7232691c647c834a45a914e31291222ef8bde7ae52172ef865237a51f3452882a464919a46d91c629d8ce22948c9a39c8a6e29891f24848c4a2f791962ef9eb946dd19a464882a252914a1ab889a950921a478913647c92169728cb240b9ef681f91b67e691c2a069195486c6ae226a542466a86e93b882a32c914a9e291d30d29121471e86e485519b20a8ce246691a77ff892a39fa1d9466c6ae226a542466a4ee478519b19ca33a464914a20a894a972902a3f8885a062a1622eb91034409fc9464c82a3388e164989113876910324a9ffd43dd11a474918d43bc61e7da482b20a920220a90ee91b50f3950922943bc82a480a73a20a915a0d0a826442482b9ce922220a91a643b834ea09911143bd1a6485482b9ce90ee488882a452910e21689de1dd90f243d8cba2eca5d143dd0f67d5919143cc63e43d885a277a33a81990f2062894e284a70640a50f721689de2efa36634d88ee81ba7b218f865e8ce818a802a0be40a921a9728966253a86281990f523bc85a27788e623b8a1287e9f1520ad14a92d9f5647191a646692322ef865e32ea4e248b8dea43890e63fb903a28488e2253882a440a693062a665938ce3e47864b721a91498fcc18a802522f275897e278905648b637340aa3058d9c9de1dda3f29d28dde40a88e628461b7259876543bd0ee9ce526732e8bb286d523b192a36543bd0ee488d12e44691d30d2917d44bc3320cf9135443ca7629fca7e2948a6e298a4b543bd14a1ab889a95091a6a209f5643b91c243b9136485919632ea8669ec834643fa4e247650ef7d5a8661ab889a950802a013804600e910e0d2886a45c912e448864a32e8d369eca69244f894e93890ed469ccc28dc9fc9443e86629b8a762988a5245a91d2469923a443a48293892669ed9221a20e88238f8e5649968834848e22485673b458924a0d2920948bd25248ba73a499686b0d3a869a1fe37e87e8855a1ec8120768801255c25e255672b33b869d948dc866a1840a752651b103979d93bc34a4515b37280a521593c67659382869ca5b079469b3612b84c26c1599f93b999d755c4a2a1c9d5616a687312884d216a6867a1c915a27f89f2a19521b1a9921a9059221a1dc96e95b687327889e6276a745a1bc34a45c686b0d290ed920c26e92068671a9925290592419d1c6a600a804e011803a453a41645a523b0d19251415cd4a415514b452923947acc8a9d1514b47a834a452505728a82d64156747258a745946db3694684aa12f9c19a18ccca28a8286964685f26f89b224b685b66999de1039a29a15c33251e685356d8bba534646b91a961e5856847246890e2db85ce274646b91aa845a13ca067ea684b68b8cf269d68475778e4657468433328cda39e683f1699fb19a6c4da9a6683b1cd80f1832defe25aa0c98e5cad28e5603b08fa039a0dcffe539472f0d88ae61cb68339079b5da0be82e6d382a2628682f0a68296641682b06c9fc6272831da09c26e79b682328289758b0e40e1bfa2c1a07c86a2eca0bd810c9627e282d60ada71e810681b197a06da05c3162729fc520bc6fe20b4f7f34f8f7d9dac76a1d886ce3d05bfb0939b69334c20a27ca76911fcc7211f4bab81282d699b8d562eaa4466fe8639124ccd2124856d9d1c23e236448f9d0848e9d162df3148cb6160a2dda04ccba9e2680f) (ReplayFast.packedGroup 6 0x1d79f6a58e8872072963e1cd983e0f481c207489ba266880621ea41a565922657b81a620f81b2536839a52198421938c0260b855a611563b072879e1ca872659483d207081d226e899a20181ca21ea41a565922657b81a620f81b2536839a52196561938c0258e855a597569707081d226e899a20181ca1d7969a58896961ca9f6983edb7a3ea5f6b55e8876561a41a57a90cb06c90ca520557b55e95e7579834a4f55def3198c3d755ca0a2035b17016a6395e5d7965318e5e53b54f325786f1122c48a30f54cf53394c639494f15e6c95e24b4a731bc85e3280a0fd156cdfe3a585e218c8e7619e8a722d38b5e3438d16905a1120f7979a156827e02a824e18da3855e6c92e15c899a16d8dd15e5ce5a39994c95e4ca0a201578b1a39ded5e1c9661d754cf39994cd5dfdd2e699840a717577b8d7824d4a7d29e0ca83324b2529f4a7834651257770858f6d45dc33245d576f70784aa6ff57670cc944d5d8c7325615753085820a4ba56f7007a1a95b7c33251c56c709ba71e83e567b032932558bce4e4f1561f08493c1558c33a4d04f472418f4681d552b0cc92b1525c33257353a30cf931d473c32e51250534c7834a5124f472ad8d293ccc32e0d294953cbc4b64ce4f2780982b13b9c2124a34e6f10e844a72f4e2b0d2832e5264e1b9698ba52a6ca9a755984d37ce21a39c49872ae898535ac29239c406b01b806a5b54cab225890a23da15e99a808e1da4a9b1e79b1528ed3a20d295610edc2be22640ef24488f60af400328e962e00096f603ba3025b7805e0f183de5d497665e180b62b883b65de87324738eae28f83b214e853e08997610edc0b600096f68c096de017889613ea0e61c7849e14291ce872976103bca3a00096f6225890a24388f65e583b60f183de5d497665e18d262a38cee03ba20213e8ad61da8df21f887e65db978a10a967903bd7862b8962e02d80025bd890a23d977a1d980661cc8b1e414905e28f8ebe0ec80ee15f853e54a85065d843b75d98a3a58b96de01780025bd88960a783c60f797525e180b62b88a8e33b83b65de84fa1c7a31928ec0020f696f5226c89622882490e6caee0e64003000976516ace1a16a961e57247571cc9f6911bc2b239c439b227889a2aca29d003cb4e2f44003000800e0248896228824a24488f607582bd003c002270891295fa75239c4003003967a01b839a00097869cb8f323af978658b83aa5b182a2a0e81d25df400300083d25d443ab0a89c190e6c0020f39751003c49e13284d6136976e5b7979602f800e59e40bf024a6d9003c00e01dcdb632a400f1099789000c00200384ca129976e16d9761003c89601d8f323af800e2ab8aa22aa8a965de978a5e597861bd875659e962e01b80b603a80e21c7829e80096dd003c0763cc8ebe0e6977a01f8a3a59e800e14f97620de846e02f83a911bca3a59e81d601d839a5de807e5b180ba3cc8ebe916962d003ca3a59e80760e6977a01f8f323af8f2635a8a3e00383e658b80b607680ea1ca977d003d7862b8a0aa91c800e02e962e5b180be0de846e5d84a3b00080763c98d6a0e6977a01f8a3a3cb8ee6107976e2a6979616d976238a96de0a682e60864e2b021851a9b64a9b5db85b68f9976128ec0760e6977a01f8f323af83ab39b962d0e6c39a59e83aa107976d1d3c9ba225899a28e43ab3cc8ebe0e6967a38a800222583aa3d1962e1d5874e86397861bc87e22918a4a5e28bfa5e68be22a697913d1c06e39bc0b691643ab0e6967a01b83aa38ac08e028962e5b7847302da1f90ead77e3cd8f923cc8ebe26e889626683aa5e18ae211c871e28ee2261ba44732c78c062ff8bf233b979a5e297925e58da286143ab225875638a962e1c783a702d80e90e6cf363e48f323af889602683a65df839a5e1875638a962e1c7806202d82a203b43a702688969fb87e65e1a5ea1ba8ae25e5871e33b8b1d0e6c8961bd8bfe5e2407701d835e018806e58b81d659e40772258075000c89600080772ab8aa22aa8a965de978a5e597861bd967a107976e36d8ba6661a5ee1f89792343977e2fd9799000c0023d18f8a3cf8f2a24389120e685760ea97761508896228835e01580765b786861688292092400324389120e685760ea977615088960e98d6a3c9800282a83b25e18a360d7807e018977a1d5962d000c89600080b60d7a72e58b8aae5e187565de43ab12784a688197610e9d77615083a60eaa472113962e07296c50e9ce6e5db8a3a0e984725d843a72b8978628d97761149792150890e244839a15d889e228837a12684fe14086365b79796661a7325e28f323efa2960e9844e5b181ca87e962d8a5c89602e80b65b1962e1d580be5de967a1ea807939bc9c226f860617e413f37f8e6d02fc08222688a204f80bd46bc53e46b6253894973210596f5894c4221019789882c8f697861fb01884d60a7a4fa0d761cb9bb8ead86cc81e7d9e4623d28eda0675f0b136a765178c5e27c25d571ea983932acac232a5b7b)) (q (ReplayFast.packedGroup 6 0xcba4b5931cd3e39f64b738b95b942dc6728ce4983305906e41c8fe27d790b60e249572858cb61638b1a2199ffa1bf909a2558fe2260627389c95ba0d0930989ee7823b154eb25a812289e54df53a8bb22ed94dd923c99e2718dc95d4c17699255c70d39289560c1b220a4c8328a8c82942a05d38bce2e5d495824d893c2399833e4cda66664f81b25068e7a4fe8bd62ed95a721a81d27a655834f0833ea099335554c19232b54c338d909538bd7520cc8e2e0d29f5651a4e2f923834a530946a38b993e5714e2f27995be38b955232da66606c95a69eca0d6560648f0d2a82651a5f7b2138829123c2767de848d91bd0da7d79fe98b6ce1662984e9802c86a80257538b6975191accc238462db0d1a2d9233c17e233631f24483218b6c34e4f062730d197534a2834a4ba55f39be9d1d564ce4e8b653ef56493ee0d295f15b9c1225b950d7332896e09d847a18d8c7e14a85264358d253decf7a5d49c2e10a99b95d4c4221099a413deda7271b841e7904d6f34d8cba09886627db90da4379f5e3de8d6e35ea2728c751af12991ad30eca2a126a20630ea7a1587d752587927990fd98e6dd841a6ca63fb6949e5a8d9c41a745631b7ce8c598b4dce210e9abd8adc41a643629f8cb877a863521f4879ceea16840a705629781ba38d87ec9a617f61cb32d9821781c8968d3a1b975ac14659256575959d6a6ff84da76a56ff5b596fe1319741595d65670784c278161ab8b9a2fe316618f006802e061611735285fd83fc99e269816182cc6aa1ab883e20a60a701f8aae13857f301097f181bc03e00881853d9d29e3d95fe3225a7917bbdeee7be42ab0aaa6da9475f6b00c801a0945ecb02480966c1589f2589ba51edc8721ad87b50a6d89e0a5829a638589f62782a26c95d9b2528a116e9ca068398bc2a1348df28188dd679cbc27ea505b2d390593eec02207f8fb961ae5e6a0c576f9c6976e6c6585b0079d99615c4ae5bf584f0218245612dba6611d84613684de6c658476da84ee70758432b4a2a160fc96e7f8583b08f82ad3a7ca5e3a74de334da52a378575f3308e055d6ca022579fa95b9c96a84156db27289a6060888206c880602381e15a6c77a82c569721da1155a1c126854567734f8e6a373565f35586012c1cb0615c565712984ae72456537b28e7158fe7be4ce563b093a0be1495623100922e0b789d1535c1ee18d825152dc92a24081de0af530f4c394b66f1841a66b54b7109840e679530f6959c421029d19487e85a10684266ef4cab4c383425074b0b0509649266d21e100489b73c9cf63399ce9203cd7e347474f25ba0a5156c67281b43b72a780721ae431b023874d01ac92e22581d207281c2156806a0c694b659b431b0c683b607081ca58881d200980a25998296203889a5a8899a5a68bfe5a7499b2a883d259d80b687e9685226c89a32a480f07081ca58880a259982962668026074969a26e880e1b3889a5a7873649f92fe0d292dd226e43a00080620f4839a59d96aa140c0b610f80e22c2a4750edc1c2072962201881d226e899a1d394d61c7876a20383d290e967600080b603a8eae3ac8f2a22696669cc96b20ed84065a343b701d968612785029bb96810c6c1ca0af406b156892e072831a01a80a20ed406b22581d207294b60ac806952dc4fa0f7876901ac99a07081d226e880e90e8002072806a0f4876a52d965e594840a5c8963a0a5963d594d84a0a582e64a3887a49f406b26681c207489ba203a43a00081ca01a94b7102962501ac99a07081d226e880e90e800207294b601a874e1da8aee00381b239c406b01aa43a00081361e580261b3839a59480b6595965f10296d5595c2960b9817a9fc8ec9594d6da5d6975e0a582e658fc73649f54b784e94b610296525b582964a3886a4a1431b156892e07481c207294d6006801e028831a58f5653102963946ac8764a350cb49b8bba4a1431b0ac8896880899a27089baa17817646a800290ea446406883e29281be1b9831a7f2876a16ea1629df84ea43251ab106840a489972258997325b5a7c60a591aa5d2563f24b81c215681d207294d602882b2225a202591963a58f840a00056474ee93f20d3928158fc9c239c82e60bb831a16e96e558ec2e65b554d7225a5721d354b71029721489c40a104970d432d86a10997492a6ca4693c47a710f9b15156c1ca074892e156964660e969607089ba26688061d787a655e873261281d2432984e0f78a99432e43a000840a0f797212a6c4265c847a707281d224b855a591983a5a581c226e899a201875ea178a9a1e9922656194b6432a37552dc9ba20f985657a8bba535522790e800222587321ad984a48f83d20e6975a615843e53947a71e987aa07281d2591889e22592261cc86b6954984a3858e669758ab247ba622380522748993560cf834a4ca53579b1945d489c1d2270831a06c922652d957e2eea3766155227399834a61699be61593da2ee9355156e59224b969607081d226e899a20181ca) (ReplayFast.packedGroup 6 0x41ba5567f28fe22eba28a2159305090c34a0d091064428e72765824219ca0cd47adf1a0b08a8141fc12641f50d74359256510423f25b8c8a08fa80e47a82ae83ba1811bbcc8a1bb48f308e88f185ac89628088821de975a25da32e1a98ec5328cbba3285fd718e9dad302cc0a85a90722629fd51bbe0761bb632b1c09785887c95e322a7951bbcc8a08f91eaa0390861bb8d1d860c6ee349566322586da280956f7c6a18138ace7664d4c9b326863632282d62258a2a3528e2a281a4163718bd92c1d24248f8b064c248ef2ef88ee9e246d331e8a062258a2a0b58d4a55b8dc216986d138acd4a0b586365988a2a28182d62259fde90580a231e895e38aa21e8a185a69ba9fda2a08b22349624702987617b0ce6639495f5580c84220a55832e0a4c955bca2a0b58d4a9ea553b394953d53bc95e31ea09552cc88a8ca545b1698b9d285c9060c543a3285a245045c34a0e88f320e8811613a83a2516953a045961652c86521838b7a7d5956e43b8cba15e84f258054b30d283a253b545b0d283a23cc8b7a09b9f8a491924a08082d69c792b70468051496c652195943d435c6524355217194864a52c50ef06ca66513cc69e7b092150e8c1164ad83a2496945a43b834a25b832e512860e13c94371948e3a50d545b496834a9474b0709b8a2a25ba53e2c182ce8b85437425857a82e525ba0992b50e8c34a0e85257193864251650d7192a49e50d43a34ad896e0e881160cba76e496958223a943e38e90d651490964369ef688682064638c7e25b811e91b9ac2521904e495558309b8d4a18d82d68559662560a05d91bce2a31f8a0a8878b967b48b927f68b2634962eb00b83c14adce728ba81160d0834a7d593164af92ca4b592b614b8e3a425860e82e62eb0e881160d0834a4c59f9a1858e3a0d0834a4af92d642590e241e90da7bd8f5a18d8bb631f89f28ba82060b985360df84322dd8b8a8878a0a4c062eb8ba93022e2a53a95992fe85e93058bace2a441910a31f8a0a8878b767b48c163038cc6413a2ea4bf872622c6257282a255497cb3a7c08545496d25a497a53e5275fb709c80fa0af525794e948143bc34a5a24e2b3528cbe1219ded320ca0a7ed4b0709b896e3328c827e3a74283588a207c8b050e8c1160d2832e91b83a27d582767e3a02e08189f239d961a526949e520983e187893a310a0d10e8e46e0cb834a39d961a0e8a82638a43a325b83a243ba666072a1f543bc96e27c945243b8c4281da20d0e8c61e27c9576495949e496925e81794f60e8954191be46e939df5639c52b7194864a4ad646f0d2834258692d64c593121588d3691b60d383488b51b8ca0a7b486e22004117045a4e63cc4c7331ca555939d93e93955532199551939c1162de64c72b187617cfc1ca8ce57eb7b68499473c3d23368676939518736a8e7d407ccda19d8e0d32accaa7f24e0f383a4c63844f6b19c9edd33ee1da32ac67224a83212dfc6720b586012dec34a32a48eb0d2832e462452f4b2857a4b5450f092852d054ca5e33e41170d2811605488ea14349eb2698315143c32e64f98a614389ea2298d56512918a463945215ea21225b8cc23488d2a3198c767d191d2988811e7c782be0ab826a094a38e027921d143d93e1438b7a18391cd2dee7a6355832e629896e512918a463945215ea2123308a263488d2a77297ea3198c767d18dba16f9f3d23ac1520458cc21d3a82604788ea27ac32e93b48eb330a64e1d3a51225b8d2a348874e38a82ae146998627a41530458e1639a815214343a308583a1143e4f225b89f264f832e38a944a50f918608583a213ce56e51443a3315864215e869e8158f963e68b822df8b7a3dd8f6a7bd84f213d88b6a0288ba11a807e23a83a2407415339a8116a09a5120548115058c1de20241530cb8202355993e39a8e1628988a6462918e52681623108b86047a21a17c811a35c8206143851a24482723b1805243385fe17d900a48b815205185dea0281e2283888a520416364f949a463918a50f8202355896e3308a2627c88a6349a5562e1811e4138d7e17c811a520891209c8ec6014878e0ff89d2283817e058818a069948e2ee8866260651f0cb943d944c61e38a5b533308e168764cfb29a8bd1045c34a045431f06c8cf9045ce723308a262298d5619ca77a7f281160b59ece0c7891294441170d0a51e4b592be190867235582d6816a77a3309fca441910a0c7a0ce068818204582164b2a1a2072838e95241170d0910619c910a83381820b5831e94792d64af8642355a05a9de8cc27f29b52911838e045a54b4c399860fa5b53229824e4b2857a6d4652b06c90a1947c6760a19ecd944ca0e952650b399a4ed93ecbba95364f3183861e54f64ef394949955cce663949571932c87630562732e08c0d537d4de56f834a58254df92d834a92d8e5e932956a539832e52486421628cb689ca66664f81b239e960e2f594de66590ea0708fa69c89a89932e4ca92d834a7d59491938c1aa03664cb))) (q (q (ReplayFast.packedGroup 6 0x44e82609b811654595ca13c95ba0448ddd0d2c9fa0458d362e3a30a4338f020d2946e0b28d6e8e2955608180ca7e395c90d2c116472811648091fa0d284f218f921a56e447f0458d764bb847e467946e23c80ca572a87655594c6198826204580ca57282ca42590e68869e6e3c6826a0c082528e381920288c8256a48f304580ca57291fa864958631e88f20b28d4a85a95aa2ec886648895560988662334522347ea1925618c7a23c896e332a14a47e8c7a352a16a5a95217220877a99f8975467c11654592ee35d919e56e84f2472e82657244f30458cb213c519f04592ee23c8ddf045920247e826e810447f04595164bb8d7657389fe377946e46795ba0859f5a11f993624e90be57295867e08122806a112555519f0458dde51b95ce27f863a545920247e92ee35d896223c80ca57286da0e58e7670fa56e3789556694842635b4ddf35d81165738d36545919e56e9f5a11f88e624e90be5619f823778bae04195aa2ef94c5467c1164bb826e48091fa896518f2e88b56898518b70c84a675e518707ca38d412cb862e2959d3e6dc36692840a7434e331698ba1378c17e3ff826a09c88cd35dc1165744d038c09c3d334e2ae5314c4f160a695187c10a1d7461756a8bb22f59b6115bcbb62ec94bd153ccb233444f30d09f56555447f31589fe651439f2ed92690d2cc4e27f8de10d0c582583432f2e092e1045c342045425b32d825e190854d045c34a0cb8115090d0760af411713c856e52681165128636090825a11ea39e352847e0e7918e4628dda047820211ea56e046986696d83ba0b78a820ffa465045c242096839e13c811632c8e32165960e9a8949115bc24209682760e784f2496811632c89fe187a01e6549492313a03a5124243090839e376811613c94521628e3219e925a6b1439f185832e34084f252784f209682760e7a032512439f13c8116397825a33682761658d76524839e81f8462403856e3e9a78535de6a20964d030cb8d7613c949e04584f2514858a32d825a50f86423e688d6524893e50f863676b8e5e1a79dca3e78dfe4089dc27fe8d022ee94822c496e65234f9b13c94520458e5e09684f2512943e19081161628cb634f8a26463918a583869e5248f9e2258a064089ffa5208c6e41284f2521824286e8b8a05d9a3268a91866864d773e6919e35d99560964d770cb8f9a13c825a045949a50f9452392864232d858a1a78f9e4088d7603d94913e6d19e3e682429a14f9b13c825a04593160cb944a526943e5148e4a32d960e52486423138e4a462869e33f8f9a2549f5e520a1924889485467d68a13cc34a55d825a7d592161858116376826e0b595fa0809f8a43b9e029c784f246792b513cccb238c811a01491ca48d858a13c55fb48586160458cb238c8dda09b93167e290ee78095fa13c919e52a960ea0d55fb045931654c92365838ffe57e5e0320a81b249855770d2825a045824264f90ee7d594f658195761628e5e39e8bd62ee9e015ddc1129bd566336d921d0e7c9f2045893e165839d540c01e5985317165858a5404f977f08691096c25a39c464734d9fe9096df560d28616096811632c8e32191960a4af425b7d582590e7cc525dd42670e78265096c34a4c581164b58cb619c86460b58e5e18592be190869e3e58f767ff91028ce825a911854e118965d77bcbb28025c1339f99974448e71099c266154593724f8c4a8344cff1628cfd5d6c63e8194cff7c88cfd598c782889560f27c8216985560b665865282e482f2ef882d4bfcb6a4bf556b82ca35954dcc868fa46bf2a486bd539c4aa9bb4feb5868fe923ac8ea9614b7f3558b7d0edc7aa0ed5443356a4a54c4ccbe77b4f4724a8f454c2c9f2704479b019879923cc96223c525326b9251090cce209053070168f3948ece3a48e4bab19a8ba90c4c66e0c4526738d92654bfe846100410b1a9810941dc91e41d4e8b02f8e89495c946a1f524b04ea7f93a8cea231652476dc82e669052433d0876948fc2de1e080fd442c26e80e4f330b5a73538ac48284a4b7b11ea0d9045c34a0908f322de81160908e2a5824f2709b9f8a3c94b7b0908b7938ad24a491885709ba259183c6aa1ab9f79090c1160cb834a0d08242215896e95b834a0cb823ea09944a183945238a949e50d943d38ae82623a834a0cb918e79b823e886823a09c94ee9428d56289944a514857a1838ec650f86421a78f9a7d7832e942834a526944a183889618e8b8688b9dbe3108ba637197592c1c1b298d4857524924248f8b06817956a54d860e64f960e50d94e5090c34a0d08e724c29f560d283424b582424c58e2a21592c938ac34a0d0860e50d92bd215c34a0d082424c58e3a39c8a2a441910a32282d632692be4c48e7638a8cde2ed8d1e3318cbe4388b12598907a89c930114bd14a86842430d0834a4b58e724af8642090852e4b294ee18386727f542430d0834a39c910a441895e3308c8a64da3ea3858e6a349a79a4c48b124bf82424c08b8221c8c1e) (ReplayFast.packedGroup 6 0x69483ce527de4e05b879664b92361cda7161f89e3d514dc3e2a89e5e05b87960f49cc65149d169dd840a69487ee1fe9e3e78a949e0f9992d527caae01f80b61caa6ae915545305b8aa270f83d27319e5e1e58b5a90e9fb26b99452694847e01b92b5514c16e2828aa290e9ae6797982660a87ee1f69e3e2caa542177881e78582fe4cc519702c819d2a8de5e2a89e5a46583e251451977969c3e10981d66944aa37979e5a2a883de5144aa364b9e5e7969c3e5279cc65149e5e796840e745842669480622a8816e0709ae611584e21278146609982a77284da12984d67989d826df8ab630c99b217985ea0dd922e10091962748a5a8738a028ae549f7969e5e0f49451512c5de78552b79188fcf3f3817948dc05a04ca6d6488cd0605e416f05b83da4ad816e0759a5211f9c3e4889e3e48d9e4e1029d163d59e2a2b19f6148ddc3e4ad816e075949d488c1de05bd2b605b8efa6948aca3ea9e5e64ba3e274583de79392361c79221496e202801a0e548dc16e4ad8aca0f79e4e8f89d163be9a523ea9e5e64b86929c592231e983c67314efb2b28faa79783de0769e4e082cbf278f416f4ad9c3e05b9a520829222793420b3be9e3e05b9a524ad847e3d5925a78a416f3be9e3e4ad81c2082816e79387622b18faa512416f6b99e3e4ad816e7e89e5e7b8881e21d93e9082cefa78f992e05b820a21d93d53bed92e70f92b60769a523be871e10292367458ac290e9e626b9a6d63ac8f2a9a69dc93bed2b60769a5211f992e70f816e22381d22069ae602c840a2e99d167d88efa9b58eae4ed8ed20cf8199527da52488cab248854931029d154adde5a5249e3e4ad83de526549352794920f69c3d524d49252ada521099e592a7ca9e9d5549f5249a520749ae604c949a64b805a79683de7938b4278a86921c7a6d63ac8ea62e28179526d492467da524679e59524de5a0769e3e52483de4ad549370f840e74581468688bea79754532f89e4d512cbf2797543f8f4a37d4c5cbfe78f52b72ff9e4d496cac648ddc3e488c40a7d89d15486c3de1d8519f1099c3d463c7261ae4f571c9879e302ca927d24b432a287aa9d6447f04d81324679d150fecac6879420b1cd872a7938f5678a416f05b81da78f81d607093f2609982a21c885e4f893fe866899e27189ca1e1820a59087d61d8420b7968dce082416f05b83fa22181d26b993fe4d9847e06491124ce43fb4fc9a5278f87a2796879e78a8ac605b885e4ff8faa463416f69493f205b83fa1e8879e796a7ca78a43fb0779e3d05bd92e4f89a524fc887278f888e2068c0a05b8b8a7968efa2e88faa2d09e5e0749ae602c9f62745844a0fe4efb8f18ab23be4543150a0a9472c3da0f78ef9467e43a6b9500356595ba1ad95853c6e63e57486625554f0398993d13bee7167934d6f35b8bb22ed935d38ce41a57a887257b447f2f59e5e38c8bb611f4e335818bba53d4deb03293c9377e6ba4a44d774cf8b1a4ca4d6f9289371340c40a6944cd34f28c4a4f04c0b2e9859a79646db562959a1ad95bd0b1c9f6892420b5088b824fc41732938a6a2e74113045951605c82c60d281120a4820a6df96f61b6809230282451b6da52153a60670f840a1b64c0b86a81f2811454f7968c5a1098d0105cc172045951505cc2c60d28112153817123cc2469a3a5fd153c2920938a062258e7a9058c7a257a0e6028a3629a397aa2f68d8613ccac623c417304581120d282c60828c0a15395ba05c8d9a12ea0e60f783da6db9b726288732854958505cc20a13c8171302dfde153c54e57244f3075a82d05ce61e13c817205da0e60f783da0f19b6e6dc98a26c7873298b80b690c4bc36869c021029ce123ccdc638c482f6869c021099dbd0b1c34a39d82c654f954252a8bb62e19e5e7969b7a3b846db02b9d150b1c1120a4834a39d820a6df824e609982a04595ce57489fe8318d365728b867fa9e5a433a6062e98f0270f8a021b68b9e5168b5a0b19d1610282f5185c6fe302459b2e18b8a57d454f1669b4d13cdb0a6dd8426663434b045834a545447f2ec94e10d2c1120a4a4e618e8112082829204595d2555857e0ca946e11f834a1b49bf90d2c11204595d211f9556082857e0ca946e0a4811618e8dae36a82d628a95d2352834a09396e26d789d22e295961de86150d2c63a36b8da20b58a2a257834a8d785ba8c8447f0459556082857e0ca946e0b58a2a32e863a3528292572854e56e9fe21dc94c648b865e11f9ba60d29b6a73d9c1e102840e68c9dfe1f69fcd0d2c63a3528da236a834911fc9062568316561818a06c882e56a434b28188966e99faa1f5921d0c0c9628398bc29f9411335d81164bb951611f9596044946e0b280ca572834a56e82168e28ef23be8f0a7e0900294e9586048a11255582621988cba0c08dea0628bae98d95aa06494c50d2c11656580ca572896e0b2834a573a4167f78c7a081a38a3bc8efe7e08fda13c95568448cca86044f390586b205d89fa7db898a2e287bd)) (q (ReplayFast.packedGroup 6 0x5eacab270e9fb15e6cb5a5e6416f3fa91ca153a43a18397aa2d6837605b84e96d1d60e2e7416f583816d6cec11656a416f05b8d1d5eac4ea1538ab24728b5a0dda43a2e7860e5a28d7d5e6cd4a58856e32fb9e355a9c11638e8e6650954f788489a22739459472d1ca07494f62a883de2fd96a5472d1ca2a854f753d8aa12fedb3a2fe4bf73018bf6791522700092265a3568b3198ea1583cac26d154f747281c20748f9a2fd9f2d534dc2e690840a741549b7089cfa1029a354addf3a8654aa35e594ce88594d23998e3a53d454f15383c62a89499467c32a0654aa3153919e2a88b0211d98dd467c54e46783c6667519f15381da0f4960d2a8caa25b84bfb3828b0d2a8c3d2153cbfa4ad9a522a8919e7969dca01f81162e182e66dfa3021538d1e79295d5467cbfa46792b72fe8aa27969e4e2ff92b52a8cbfa79683de70f8aa22fe83de70f9e5a1039d168f09e5e2fa92b70769e3d1ebc92a1eb5247380a59a8034bfb4ad960e07681de0fa979a5a2a30288692462fe9a466dd98aa1a682e649e524764792460a8869a49e568b3168d1e2c35607740a3b668f544b14f85d675e52b74ad960672e83de512a3c22f99cbd581c3de3f352b70f7968a66783e64ad97aa074a44658157ab691999e6489c320189dbe54f9c028688aee6379f1e007a6fa35581e2220a11e0a88e727889c1a6b08aae3ac8e063ca85d60d784a65ea5c03691a19e0eae4623d28ebe0ea568b07092b676f9ade0769e321a68a2e58194c68f096896fedad610e9d014adc3de6fe999e0dd8c022f98b8a4ada19e8688aee2d9a4467c7804605788828668e56316a31a7b55bfb6fea3c207696056fec3de30081da4635be702da6d12d0d22e2f598de9118b416dcc95e25984f9318c9a23185b6f268a1e16d8c31639c54d35348e365315b1f0ab8e716b1caee7c74e533918e523999421654c9a688e557353181164d9555f55c955e5555937639992210698855eadd7a68184266f956e35b89e422f99e455e6ddbe2fe9db95b8cbee2fe9e51584dce276f840e7004b432bf88412c3cb422c395ca39496112c3ce5e2c356a772c9d0210f9e35493d6a63948e6649356a747e8e4e483568b10e9d0958bc4da78e560f5839e322fe9e2d583cc023019e41581d60678d8be678c56072fd8c0279440d71de80d557ee1be9df55f757d9e1e1cd991557dc7261ca991d57be2d2728549f5279e4157ad8c2648840e639518f4639e31567de46741844a6b6557773e9c221039e1154fdade65e84266a754e31099a35512d44a72e4fcf3f39cb9527dc2e1039d05524da9e1039ab1514c8965e6544b67484266eb531778c92b770a842668f51cb4729cbe726844a6ab51cb4728e6e10f9ae1472dd0e1159ab1463dd021039c293f3dbae1039c993efd3ce3d5c34e4a54e577b0959e3939595392ce364f44e4758b93cd390caee6374cd31a485e213e476f33493cd086c21a1db8e623929421341caee2be8d292d0ce668144b0f39095cd1f9ca2a9ee4477629847509fc27e15c476f5078e5650a421b4f293c639193cd05bdf3a7f68d2a23f8b0d001c006067412f0a78219037c2a26af407f1db807e0f79e4e0f6992e05b87960379a5211f805a0f19cc602d812e1f89e3e1cd817a34180e904bc16e1e5876e01f83da0f79e4e0379a5211f9e2a9c58c09037c3da64b87961fe83de78a9e4e0f191ca2a4806698b9cc67728fae3ef8fc202d8ae29f6407f70f80de64b87e678f807e74581d6340407f1db807e05b982660a978e02b87de694812e28287f26619e2a3d59e4d1f9c76e01f816e609982a1fb87ea69494921f7cb4e5888d4a3559b7a2e740df70f876e05b80de1f79cc61f99e3e2d09d1634080b601887961fe9e2a2ab872a15a4b431db807e05b982660a837690e978e02b922e6b99a52011815a5278ab22bba1ce66147e70379c3e1db816e1fb9a52524876e05b87ee69487ea01f8b4e609982a90e80ae5889ae60568d4aa0f949d1f7c0de01f876e2d3816e2c0800e2f3877a1f780d662983c11f7c76e01f816e1fba4366949ae60f4949d1dbd2b64639e5a3f39e4e4c58fce79394527318ae205b807e79687e6694805a1e5982660a94e26b981322d0817a78a8eca1f187de1db9f2a7cd844e5129d15538c07e05b9e5a3f39e4e1f99a52911a365514c3c64addc3e05b807e7968fce79387e62a8c42669447e72a89c3e1f9918f0f6992d1f9caa270f83c673193168f09d161e587e678a875610e81c26b94fcf3f383de70f4fcf01f94aa79683de70f8aa38f09d7d01fc16e1e59e5e2a8807e0f6992e4639e4e5149cc654f9a5211f805a4ad9ae690ea7763f3a4754adc05a4ad54530f1807d463c3de01fcaa2797816e70f9452793807e6b9a43a55d407f70f945279394e27318aa2797816e1e5a4623cf8ea63ec807e694847e01b817901fca961e587ee1fe9e3e78a807e46354e379794527939c3e2a8816e5389577745840a694953f1fb8209538d4522a8a43a6b9978e) (ReplayFast.packedGroup 6 0x2ce8d2e8ee4bf723388092fbd4fa4b34bbf43382ae402a569082cbba255407f01f820924fca4a8d4456f15ba8510cbc32e4bd47df7d3a2491efc98a893a6721ef475704590d11aecbb24a14563158864a161a0b90b1cb820b146577d593b1153c54e62045b31959319153e2b6638447f4da942e2ef940111dc9ee312893e430407f01f840e1029a7d082dd4267d84266f5407f71f841a6704007035854e001a43a745807e0f1847501fc0d673180d60829e3e64b80b6001847e7938736035854e90e9d1664b807e04581c24679a5270fa6d20b98eba6df9dca3e2a30298182a2792849e16c447f15380d690e9d160f784774679c3d082c1d2001c0d60019cc60f49e4e11d9e5e08280d60019cc60f49e4e0f19c3e64b9dca01f854e07690a26949d1605d82a27c99e2a2b187e27d84477035800673183d279383c670f992e0189dca6b980b21538b4e2c08bf62f4881a11d9d1604e90a278f873603a8eae3ac8ed23ca819e9cba69a11084d61299e627859b7e76085569c44007035992e6b980b21ae9e4e11f9e5e9188bee1158f4a78f8ebe3b68736207800603a447f0359ae664b847e78f8756745a3c207847571cd8ae202c80d6153843a7cd9b161d58f4a6948efa3af9c3e01880e911fc0d66b9807e045982a609854e0769a5211f8c6610e9d161f787ea05d9f628dd95962b19b7a22183329c58cfa51746bb035992e6b980b20f79dca70f80621ae9e5e918905b3d28ebe91646bb0359ae646b982a609854e2d38aee1ae9d161f7998622b905a7f58bd11aec0d646b9e3e64b83de70f80621538ab202c843a1029a523ea87fa78a872a1ae80e946bc0d60f79c3e1538ab264b982a60981da2fb9a52797840a74587de1fa9f61467c1c234050a303581da3404c67035992e02d854e7ca9b163d2871e9c58eda1f8819e206888d2fbc0d6153807e0769a52016847e11580b691d8f4a3af8eda46780e11aec54e3ab8eb228f8fb20eb8a361ae87963ea47571e5873602d80d61539f2a1d58f4a78a8ebe1fea6d269448af2ac8faa2bb88ae003416f279a551035c0d62c38fea3308a2605b83d21538d2a58388f653d854e0358b0e05b83d28618d1d035d0a2035854e90e816e0f491ae2fb84ea34fa64690d81c275f4bef05b91ae0ee90a2035854e90e83d2347960e3198bee0dc9b6546bc16e42880d6153a43a0f4a2222fbc1c22fb50a30f1816d375d5f65784bf72d395652a8dc366a7844a6f0460f08c8dd5035c16e15383d218381da5e380d62a8959e2fd96e1035c60e076816e0f3854e2d38b022f48bce42887da035a3b20f088fe593a56e39c50a305b854e2e98faa34f8ac2034a48e372a3b226988fe9d482be39c460f05b83d20f1837215391ae18390a22fb8b5a100922e05695ee13a8b0e2e59cf957bd60e3479fda2e78db27808d29428d1ae183816e0f483c615390a22fbcf9a2fb94d1474dab21029a9d428ca9a2e983722d68402428a2da8ba51af05b83d20f1854e2d38b022f48bce11d94d246b88823019f2d472dc2e62151af05b83c60f48b021538b4e2f384765348bc233c8bd22e98faa34f8ac62b0960e372a48e281a19a397959a56f958a4f286b605d9a391afc0661af510786d888d428df3a3474d6b580915507dc116394416f07d816e1538b0e2d39b4507dc1f607081f6075854e05b81f6076a3c235a87961fe90a24419cb278b9bfa6468756786510728b8c066bb9f2253150a34288d3e07d8d6a2828dca15387da2e5816e07691ca0f78aee0039ee68eca64224989225a291d231f85f295da22a46ba82e28b910546bc37a72c9c2a76d91ae75c4d6b153816e076a3c23eaa3767e88ac2923a3b223f892290495ed07dcd6a07281f64288d3e05b854e0fa8aca3ea8a0a37297978c0a21a66555ef7b0979535ad0a235a811e7de4d6b07881f64288d3e289854e05b81de7f0a3761e58a0a1f88dca7fa979657b87de60196325fd95f235a9f2557bdaee0fa95ee8c0869a33ca21aa0b92f17fac1f605b854e7f08b4e2f48afa428a4426655fc307781f605b854e2208faa2b283e94add6de4f241f7153816e2bb800e7f0883690e83de2ac90a234f8a262d39fa24898bc27cb8a0a25d8c8228b869a1a991fa80392b6990a78207d87517f0c54e05b8aee00390a234f9fc17f5c99e36c884223f8e997f0caee2ac8b4e7e88a0a1de9ee62208dca99091ca31e92b6009a225397c1163978e665075f7b57c8e717d2c67239c5f230458e664d95f1b57281165075ec36bb8c066fedbfa72c41f707da5c178eca2617750a313a854e05b8b4e428905a2f58bce6de8afa07281c22e78a9a3208d2a6dc83e9428c16e1538b4e2f38afe4288bd5780cd8e88255e378b991a1cc9e1938cd5e238c5d7f7cb8c0653450a34288a9970bd8e610298c15eadd061029c2d580c11647e51cb1aa86ae580416f05b854e4729cfa2b297a973ee43a1838b5a0dda00e99357ab15391ca0dd8b5a05ba43a18397aa57c9c3b0fa9c030478e71))))) (q (q (ReplayFast.packedGroup 6 0x459339158ce720e7ce1e09595722ed839e15886524f195ca11d8645158cb862ed8e1e34d860637990da43890ea7d7907a3e9864635c85624f1a72a507439fa09839d158cb86303447746890bd0e7c25608686063fa839e4a393c61589f564ea439f095821a3fa811619190be7e084765559f7e572839e531447719190be7e0811642594c5095c47609590c20cfa4b911dc21a0958476146d5de045943111dc256181821a3fa847616a914232c851a045936e582858a195451b095821a3fa8476442a66643b818a14645ab16a8116459916a81745ab484920e817447709584760958fbd146d5c2a0795b111dc11692b42570958476146a4e6095451b0869f8e1468e7660f447716a8e220958606939827619081160cfa03e2dc8616194868611d93612dcdf564cf464309585aa939a03e09d8e2227886420329f5643ca02e7c3945d190d3ca7d596dd185c9e20458d3632ca01e8fba02e4f745ab095821a16a81160cf9f564d145ab393821a4f485aaa1542570868256586861604589e218186422e1a72642f9f82337934d190cd3627886067dd90da7d78b869c94617086825604586420d3929a185811645c916e817464309581160868b86278942e19091524f9a0d627fc34e4a6464304586170cf9345095c21a0958fea27f8d3619089e218186164e68b8689290be7e09f6e4c9461708682563fa89fe190976619190be7e0833218549ff5f4864316a86424e686062788b8689290be7e094c24d4464319089fe46f91c281749ff19190be7e0975a856464319083464b4464319190be7e094c292545ab1908b71161d2e227f92dd095c25608685aa16192b62ea80ca5134bab27886062e1a24a42f80ca7e086175309439161d5da0329479095c21a16a89e21618b721858d364b4955a32c894a81990ee835863e6b38255185c58608685aa27886062dc8b8689290be4339f8240e94c2856863e532894a284a37e81986152dcc9e218192fa2e1a66643ba0d60629ace56d856e2604587161821a16a89e218186422e1a24a42f9f82530a499190c3464f445870d19399086cb7216194fa0864587190858608681162dc8bbe394928e4ce936625b820245691563309e6e54d811a886892609c8052146a556349904e2c493e29b993fe970a28a7ba46430a48e72161c58608681162dc993e4a3458708681162dc8bbe33086064558e522ea8b8619c9fca4ea8bae1619366190a0561a78c423e8907a9cf959d2dccc2e2dc8bbe0868116394934233089e20cf8b8625ba21a1468d264138b129548ef930bce722dccbbea098bbe08681163948b720458f552dcccc27f28bae19c811618189e20d3a33a06281b22e194064a1478f46a928113fc34e4a443ff30b9179086d2b21e395ca086956251b8cc225b91fa5318202480811a79ba21a249827214684fe3b18052955904e9a98d2635f95863858b120ffa6e659795aa37fa5c27ba478f0868bbe1e383720db920e49389e22e1811e0fa8b122cea552475478f558a4ce2ef8cc2086896e35582025588a260469e6e886891209c851a13f8ec6014a556413a6a63498d7e3858b120ff878e59789d237f89d62dc8b76559833295493b5559e552517556364f8219306c37a0dd8b7d2dece4e2de461718592e12dee3068f4a44d185c87a21a86164b749ff284886a185dfee4b9451721a8bba306421b39c821a3368b79086c21a4bb851651b832a4f1451708692b214595c9086ce7208685176d48515086c5164ac92f20d18219145ce7255992b2572861614595e1185d56657393c627f92b25728cc248091fa181904e56186727f2a5562eb8b865678b122cca28a56a8866185552b558952a4a555630d19561559e4b22ef95d657b8cc241395664b7a40640d907a39c8cc27f28bae91355d72ef95d657bc51639c95e3355a79e19c82d6343a05a7cf83e9575c9e22ef8cc2413834639c9ffe4ed89062e18d262c4a551567cd262419ecd559ccc2413887a4b752b333892b151dd4fa5734bbf2ef91424accbbe51d92b2559993e56752b32ef947655991a639880ca0d392b1567c1164d0c33e4d055672ef947653ec11650854772ef95ce4f3947664fa4ad51dcbbe92f4f2f0cc94752efd1a63cb8bbe4cdd3ca507833e4cf4f2f704993e3cb894a70494fa2ef8606655956612d93224c6864233f8c4a03d9335559d4fa2ef96793cbdc1264f8bbe3cb93c553ec21a2efc1167048bbe53e993e51c54fb0458bbe91e4b8f2e3817627f8a1240b8fd67d7a24e8c24bbf704993e2c39c1227f860653e80ca2e191523be812203d811653790f62ef8d7153ecb0e53dc116032946d50ac1b294a89260c8540721a89810d0ccb60d053b32fb921d4cad2c248752cf27e81768e28b8a87751df81297e90b1ce1e0b1519f467927215e927504bc05e04b51af0819fde587519f16185924dd514350a811657550d3501811656c50c351d81164d044e301b84e1428d1de0459141402d46a04593353bed45e0459329319d04e) (ReplayFast.packedGroup 5 0x1619fca2eb86720b592e621a914253b92f618a8d5628a89e68cea0ce062838a0cb89810e2cbae4b9886a2258a021b79f062748bd21dc8f320e292de3f8902a7fc458745082c6279811658792ea24da77a4bd8c5684b8585450c11611d83464b150bf18880d50b1c3460b14933282a52a24289751f7c8868ca42c704591424be84764b189e64ae8bb693990be4b4909643690e243982d67d78fee40e85867fc893225292de4bc82c64bd8a068e68c7a4b8a35e1f7a4850b1c11618a99460b18c428ff510b8b5a35d43cc87a2c69821433ce3656847df06281b28c492e5161dff2161447718d87de43384761f7863643c852f19c852d43cdf9a39ea55e43c44771f7863639f95f21f7834604592ba4bc92f64be8bb611d86451f7c1161f7a77a4428346450ce364be510b1f7a77a3269f7e43cc34642fc9e604592ba4b492fa4ba94c232e8bb6197893642f47df04590f280d87dd43cdf7e18d86721569d1e330a0167f28c1a0c88b6624184020118bbe322a39657847df0d19f7e0b5811618d89e643e90fe4ae92d24bd862e2e187de4be8672355855a7478cc28059fca81684860c88b662418d7e7cf8bbe0fa8c8a8e547df1f794c143acd3e39aa2163729fa634750cf38595f213a50bf439a2f640e887a16150af68c8cee6a3506b7929dc93efc38e14d452f440852e7474fbb39690ad3e8ce3a582454b18d854928cc11628c467f18d867d3a2c6363a24f5738da81d387c1164674bef4b08bed0d2c6360d2464738786450a2c28a7eb4f3325994b1394c1169624e23235989d087c636087453318d853114ac63614a453718d8535149c636149463b18d86390fec7fa0fe4d43350931101dc63601d40bf18d80bd148c6361484bdf2f78245010c04248f46e329186e135ec03e3ee4d73045963d357c6368e142ab02182a90b0cd5e0b0421b086a54530bca2a3cc4c0f39396952efd44235f8d252eace4e56049ef2ce95f9035ce16035463718d82190b3c77a220a32e25d82d20b396da014499326483a21dca6f11bbc9362539289195ce3651e45878df8585190c77a220a68a8cb88cd185d15a0459201158d55604593a90cdc33652144b74d1811651e439f1fd87d5095d9fe1099bdd086c25651d8256086839e5748116509439f0868fea0e7825616a856218593c612d941d185c11653d95c9158c2562e1839e0868e763fa856216a86ee1858d36181940e27b8d7a42f9f8241a9365185c64642f9f8241a957116ad46e)) (q (ReplayFast.packedGroup 2 0xb181164bc92d20d08cb64ba86720e281b20c88cfa7b68906249a52a39f92e228191090e2c1164b982d64509f564b4832e4bc83424ba8cb611d8bee0b18d5628a89e643c886a4b7a69e8b3895a4bd8c422819fe28d89fba48c8b7d0cbc3460b1832e06c90b50cbc2c6330811643e90fe) (ReplayFast.packedGroup 1 0x161c1b2a0544778f48fb90e2c01a00c8bdd0cbc2ea0bb99990b1c2c60cb8e16444432f0d184767d5832e2fb9142))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,34409091132),(3,32140283086),(4,14315832778760),(5,276136600307031751799606276),(16,2162420405603340223627),(26,8670640300698767),(29,32945579709),(30,22280833894933),(31,8390121213728878),(43,62215818),(47,28369562253),(48,12528190827145),(50,33616415),(52,17626477186711),(53,49349180),(55,6624428178021385),(59,55390856),(60,35452366857),(61,55929497),(63,1107159247668909791855770),(65,31998188233),(66,13839098262154),(68,8949217221441565),(69,33309),(70,47526533),(75,4973983078091336201),(79,17694793522879),(80,8811378329066123),(84,63823566),(88,16245362595977),(91,4511035314967069),(92,66184941),(109,14247790450827),(110,3735817413582200452),(125,66126401),(128,47526547),(130,2310105756887440921),(134,4548369845209876628),(135,17693852422845),(137,32931145381),(143,33476143769),(144,1182624660512518715019396),(147,28501422229),(149,4617678650500766250),(150,2861427364484499398169),(153,5588619561984089607),(159,2272450765371596149892),(162,13631055532167),(166,11702210941977),(170,4439366594592057993),(171,40183944),(176,4241209726852490394),(177,21380514333),(179,2309813579856415900831),(192,15146920528537),(196,8985371742131332),(197,21381065870),(198,7438223057164425),(199,31998188191),(200,25543126158),(201,13078081645710),(203,9017388561365533),(205,7188482488304153),(208,4511926107007517),(210,8949835696732189),(215,20079522630148),(218,2165848316537745426),(226,6838159473448071),(229,30648912516),(230,16455825729186),(231,4511425016630686861),(232,7444245411029359130),(233,18151615762948),(234,3909387550464521),(235,20217228447238),(236,20217230544390),(237,22279759104525),(240,30917873286),(254,31862131341),(255,21918958144),(256,61429386),(276,10351841726713381),(283,14864652773512),(284,3522359463258633),(285,24274244518473),(287,8953900621159964),(290,8813030826404499),(291,17139653766809),(292,32664809110),(294,16654588274322),(296,16792832002101),(300,8597929985124405),(301,34132786206),(302,16792828323893),(312,2003120250418372109),(314,66711681),(316,4511953608862435994),(318,28506688165),(319,8736185770082844),(320,3908425480147460),(323,2254328210102042043524),(324,13010166950546),(325,4510759494393391),(326,34157427836),(328,47531668),(329,32796664996),(330,32796664980),(331,66943135),(332,16791892478100),(333,32796657812),(336,10351429409852934),(337,17625670849177),(338,64346813),(339,8315212950171656),(342,34274895007),(344,47759414),(345,25549431974),(346,1804118820292660228),(347,34145361472),(353,27835842198),(358,33876400736),(361,8354875116201114),(362,41467934),(364,5567866904271900),(375,7826077127376555),(376,8318177033165452),(379,25550742698),(380,33460399240),(387,17414668774035),(389,99936),(391,1996002440537633526920),(396,34559090367),(397,96949),(398,129213),(400,4259152862594548882),(401,51036092957),(405,8947705527435294),(415,8599304769937416),(418,114357),(420,27432946341),(430,7258443085527064),(431,22279225379337),(432,22276404709925),(436,17626208512671),(438,4475043962882656832),(440,1196994908828661816312965),(441,15696548434117),(442,14595962014340),(443,14588955636252),(444,15696547383940),(445,31865277069),(454,15833181032070),(456,204577),(459,7335878853892539431),(462,5121056502470423572),(463,26267918593134),(467,9024618767149721),(468,4439755275991616150),(469,12531135709753),(472,15970888681608),(475,8883532681478172),(483,14039195596824),(484,16108059989642),(486,22279761463817),(489,2003297547205745161),(491,16996028190855),(492,5984022775561750540),(493,11688644665709068),(495,803748632853837469677820428),(496,63822540),(501,4511425704496542861),(503,17138985568392),(505,1163698193149439382459524),(514,16245767637132),(515,4620463727171962018),(517,15970890257049),(520,11759150178276422),(521,2292092596138572814),(522,105667),(523,8316453123029048),(524,13449173917031486),(527,16383207118022),(528,14321487285390),(529,16383207117966),(530,16383207115918),(531,16383071587470),(533,14663329332889),(550,4620286970984427562),(555,17074570515086),(556,11969020535539732),(557,11970670340647444),(558,11970670339852308),(560,7789308166874244),(563,7226149638314630),(564,7755433906367141),(565,34013014681),(566,16796599290004),(567,17418832677012),(570,42810433),(571,2310318100881637935),(572,4510297601528113796),(588,8918853844549274),(591,33347719880),(597,2310107888001248793),(605,8811239547181722),(609,16040147130565),(612,511755896107371786368577732634),(614,4601919909507201195),(634,29703875726),(635,17625660887688),(639,8947292807922204),(644,12393708111573072),(645,29167006862),(652,24184390205),(654,14043220836918),(655,199463),(656,7011619336587609122),(668,1116585173073808541948036),(671,63538817),(678,62246604),(679,3840053628377610),(680,2198555244323543211556),(705,31998186143),(706,4511425704498375309),(707,66187393),(714,16383207119502),(717,8530729728574626),(720,34154061995),(730,65885834),(732,17067023547420),(734,8604724013648),(735,34272269471),(739,2310247733346212381),(745,66181836),(746,25305573540429),(751,2301059780306360953506),(752,6626366312183864),(757,66707150),(758,17418838718652),(759,3501137650407511172),(763,17066905120825),(765,2180470021879075775622),(766,17626474052737),(770,1894190812845054474),(771,12956453654544973),(774,66930335),(776,15696548432516),(779,17553049622687),(781,17556135574707),(782,3970287446398942866),(783,17212950832818),(787,1018956456831687855641488949),(790,17626207213756),(791,6708858778852837428),(792,17280318675596),(793,4494254630186068616),(795,8916310954443938),(796,34291967669),(800,17413864523916),(803,9024618896928981),(804,4566279105339288226),(806,17419503757983),(808,12956659001102895),(810,34287992462),(811,11757088458169870),(819,17556665624210),(820,4258730649459182220),(823,26267918565935),(830,34426666638),(831,1182775450380275316791),(832,4618310318302451237),(833,17625669029592),(839,34425137384),(843,32936921749),(848,34022483634),(851,34289608370),(855,32810298034),(858,83552),(859,34145361436),(860,21238169665),(861,8739489407319068),(862,4511953607512106637),(863,8777570231616674),(881,4511953607518947994),(885,4186672297880359484),(887,8739488602011672),(888,7508384828437133),(889,13449243308645438),(890,17059626892828),(891,1792762621681473227908),(892,81044),(896,17626477227246),(897,17626477227198),(898,17626478009534),(899,17556817173694),(900,17557085609150),(902,4547983230514599052),(903,12531143836217),(904,34013006489),(905,16793230977077),(906,24335165587),(907,55624276),(908,27702431825),(912,34154074795),(913,33856716828),(914,17472086638620),(916,51199041),(917,33876410956),(919,65077825),(923,4294052922707957263),(924,81048),(928,81830012032865544211203099652),(929,27019522708),(930,8353979338926733),(931,33885083301),(932,3284958052692810791),(933,17693045019327),(934,17626476964056),(935,66709231),(936,17626207217340),(937,201485),(938,8742591207155380),(941,203529),(943,207625),(945,13353362459780),(948,199439),(950,207631),(952,33885641444),(953,5354633049683989),(954,16862759955090),(957,4620001234599870500),(958,26885001246),(960,17482425073692),(961,221981),(962,211743),(964,7438221439442981),(966,17479199915551),(968,8670639898856598),(969,3897947000169375890),(970,201509),(971,8877336112168989),(972,17142207845060),(974,20281911675908),(976,7085755747341444),(977,34425129623),(979,199467),(980,12389946041485),(981,8740414987790),(982,213805),(983,217903),(984,12393570708109),(985,24200687668),(986,34426707103),(987,548644650502140644844564),(988,222005),(989,211767),(990,8319480007563368),(991,4620675452684843208),(993,8178677569393288),(994,204601),(995,4511953607518925965),(996,208745),(997,4403127724828609172),(998,4294053211568921660),(1000,4476532893446191),(1001,222017),(1002,32140282060),(1004,201541),(1005,203589),(1006,25305036669513),(1007,32796649605),(1008,208709),(1009,6633810580965728329),(1010,28476211231),(1011,4258024414824658982),(1012,6038629745811559436),(1013,213837),(1014,217933),(1015,219981),(1016,211791),(1018,66713729),(1019,217935),(1020,33338508936),(1023,7507624616864906),(1024,7473132524833344),(1026,28495620126),(1028,7444104811786046486),(1029,17074798620),(1030,61429391),(1031,17556815048351),(1032,215929),(1033,201589),(1038,220001),(1039,1163910547654643625309334),(1040,12428888180815928),(1041,9024342274187465),(1042,33876400704),(1043,33484826825),(1044,12390729279518),(1045,34014856863),(1046,20279898409988),(1048,16040145817797),(1049,17556950864088),(1050,4620286973402214972),(1053,2309813013807095421572),(1054,217969),(1055,33474843332),(1057,17131724417160),(1058,2310120247737570400922),(1059,16455002835080),(1060,32138676360),(1061,26268053302831),(1064,53560908),(1065,15695473642133),(1066,7224499296082059),(1067,4620280643155448332),(1068,14592735267477),(1069,66928270),(1070,17143959761095),(1071,25266776605),(1072,33864349726),(1073,8777705248101000),(1074,14176642414616),(1075,8950866623371328),(1076,33876932686),(1077,8949358678801950),(1082,17557489051836),(1083,54345369),(1084,2310108440177971768),(1085,4548368738433663006),(1088,66968735),(1089,2300806345348450191496),(1091,99969),(1092,67239583),(1096,4620003845939986512),(1099,4401786243832358924),(1106,25546276491),(1107,3824198903642761244),(1108,8329577674825),(1117,6344409482553373),(1121,14592735259277),(1122,2180108781720246972981),(1123,4258729339753898044),(1124,8811238468959898),(1125,9505146761122825),(1126,4620282292405036565),(1129,34291708063),(1131,8918777706080789),(1132,8176613286291592),(1133,4620286970179121188),(1137,4313724856513952435),(1138,3392699551858063368),(1139,34286694047),(1140,3392699552106552333),(1143,8527698952273550),(1146,300138674135202012154173146266),(1148,64087735),(1157,2309813579856415900804),(1158,14320680389256),(1159,16240656586808),(1160,9329085045281796),(1161,7436844632447036),(1162,4511031954267662),(1163,104107),(1165,2678963843111433),(1166,3529349401104126345783),(1168,1097585026463819270525060),(1169,620176533234577163348956322),(1170,7015168228367),(1171,66143873),(1172,32131618447),(1173,4511171809679945),(1174,4620604871867201701),(1175,9024343341372057),(1176,66684558),(1177,6893260551313199671),(1178,26267918594670),(1191,12390752086045),(1194,63788682),(1195,23380213643801),(1203,1443866170711356436),(1206,8390129546786876),(1215,17003288286858),(1217,20281912726022),(1218,23376048437785),(1219,8316591373621310),(1221,4258729338942300220),(1226,1173326888517789804468289),(1229,33327476764),(1237,13765127213120),(1256,6344057689499676),(1260,1173326888517789804468288),(1275,28507678796),(1290,27836906655),(1293,4472890088778287),(1295,25374692257869),(1296,33081648821),(1298,1116243546747152713936423),(1300,8777843493670038),(1302,4547982818469323930),(1316,3392699552119420942),(1317,17333967928861),(1318,3429362083113761852),(1319,4259573764684042300),(1320,10866283797519),(1322,4620002468326045733),(1325,64856729),(1328,26267911220783),(1331,66126382),(1332,4185966820512026684),(1333,8916240075401860),(1335,33341614109),(1336,3429360014127036453),(1337,13690644608068105),(1338,7473339247702660),(1339,34291970773),(1340,8776605868591748),(1343,201523),(1344,3970641080187164811),(1345,13238136269205017),(1354,17338554447969),(1355,10866148006927),(1358,8878848611484212),(1359,4258023999280281614),(1364,22962927590943),(1367,33870643766),(1370,4294759441364491396),(1371,586208347920316431466054810),(1372,49198),(1373,4258096021056289852),(1374,27432884296),(1380,17345796162132),(1385,4620069743078457935),(1393,7469545284469276),(1401,14045636759617),(1402,4258024414548883464),(1407,6836922120737924),(1409,4258729339747606588),(1412,8316453934626872),(1415,14588946967061),(1416,8812203233879211),(1419,2254256392050116422181),(1422,4402985264509692548),(1424,31871062732),(1425,27420301340),(1426,27419548298),(1428,17004902058142),(1429,9023990740877365),(1431,17549014684826),(1432,4566276004901886008),(1434,15344344267293),(1436,16247776430220),(1437,8989434392459452),(1438,10874888945692),(1439,16247771699237),(1441,33484280516),(1442,17626208528060),(1446,16247378778820),(1449,66650689),(1451,8389230276450414),(1457,3500504126224409732),(1460,34556203231),(1462,14252488078981),(1463,8736598086942749),(1465,31192879769),(1469,24199113355),(1470,8318859116353572),(1471,4402949392941738532),(1485,4403832096503683125),(1487,27690344069),(1492,11687544482993181),(1495,17626477228734),(1496,7044102865846281),(1498,8178604274946182),(1499,9019453372170293),(1501,1968078747563433988230),(1502,4403268665779235474),(1503,4258728101991733328),(1504,7860433904508965),(1505,8775229331048584),(1506,9021510106776125),(1507,62215821),(1508,8915967357323404),(1509,34426710693),(1510,8917962508575915),(1514,4185966820502566925),(1517,8601229862164533),(1523,58531461),(1532,53560973),(1535,54366859),(1542,17625667194584),(1549,29970737288),(1550,28635902600),(1551,17625670315673),(1552,32930613901),(1553,9018489146763829),(1554,9023988857634869),(1555,12389946041481),(1557,3807312189445138980),(1558,28501420683),(1561,12599598592648),(1562,2179928144054429436436),(1565,7860433904552016),(1570,13491065852421),(1574,2143576213353649967630),(1577,67239607),(1578,16237696440345),(1586,14311925762056),(1591,34154073259),(1595,1921998196476869644842),(1599,28642218644),(1612,17625670871253),(1613,4258024411327657992),(1615,66928281),(1618,2180467588098120782405),(1619,2198916445158978658377),(1620,16245767616140),(1621,34273585817),(1633,33885641449),(1639,16243074091148),(1644,16654588274325),(1647,34556714175),(1654,6626916879636530),(1657,7755433906366629),(1666,4258729340821348402),(1667,8315766739900466),(1709,4258024414550480910),(1712,64828040),(1713,32139222187),(1715,14183081222720),(1722,2365478844541708590153),(1728,8601302889474189),(1729,16791486146613),(1733,3699313055898121),(1735,41494664),(1741,8883532838831769),(1742,27674057757),(1752,20709452942),(1755,17280317884556),(1756,33477200549),(1758,66707173),(1769,17415074572453),(1770,6627054319071270),(1785,18151615765001),(1792,81033),(1798,18145167022601),(1806,31182112926),(1811,1921997983236976035849),(1844,9024618896923324),(1845,2365583970761425308180),(1863,34274890911),(1877,8917891906114700),(1879,9023997992301106),(1881,17140733536921),(1882,27425319565),(1890,4620002472362049596),(1893,17139791915668),(1894,12393711334111312),(1908,6414017338044956),(1915,14539958836829710),(1921,4511425705306069133),(1934,8987161406308011),(1938,4620286973400348729),(1947,65352342),(1966,27021402999333),(1967,31588436629),(1969,11406621544843780),(1970,16791480109621),(1971,49888918),(1972,4566173758384342178),(1973,17075374771400),(1974,25543124622),(1975,34426707134),(1976,16383207117454),(1978,16383070510219),(1979,12003169403155476),(1980,7118946850904203),(1981,213845),(1982,9997660194092052),(1983,27017948296),(1984,8707407369835161),(1985,8425243860378778),(1986,4403828994703911461),(1987,4476745906698313),(1988,6838846670838916),(1989,11759150178277958),(1990,65073248),(1991,32138435755),(1993,7225763704841),(1994,20217631100425),(1995,7331291516180560),(1996,17073763356869),(1997,20217227660815),(1998,4566420599288202402),(1999,49888905),(2000,29039080084),(2001,17626477220583),(2002,66944664),(2004,8177095005516424),(2005,93855),(2006,2310320026237037085),(2007,213885),(2008,31869474987),(2009,2002345781909787654),(2010,28501420679),(2012,8812748686321823),(2016,211839),(2017,605636479689572390838334),(2018,41757835),(2019,33468265108),(2020,17626478013678),(2021,33460399252),(2023,4494221511301360290),(2024,32140284620),(2026,16797136956100),(2028,33885115625),(2029,56701575),(2030,32805067465),(2031,16797136956052),(2033,27836125855),(2034,34290130079),(2035,14042972367501),(2036,17626207205564),(2038,8777913827689634),(2039,34022468244),(2040,8918855859934362),(2041,14314491680392),(2044,24206461155401),(2045,13237654825243192),(2046,13238136269738552),(2047,66928278),(2048,32935873173),(2051,8989020060222626),(2052,7444104398663094806),(2053,17556533493391),(2056,16040145816196),(2057,6836921314120841),(2058,15902170780814),(2059,52769430),(2063,28636441241),(2066,48053902),(2067,3843905110712587398),(2071,8774264564563609),(2072,9024618898758332),(2073,49888921),(2074,34291970750),(2075,53552781),(2076,9024618900871373),(2077,34425137303),(2078,25924451487824),(2080,17626208516277),(2081,26749511816),(2082,3898442266404268168),(2083,2309649599555734025),(2084,8811378329098891),(2085,17557489051864),(2086,13238136266059289),(2087,17626208522421),(2088,17625667169945),(2089,3910213935319567),(2091,17418838702235),(2092,62496963),(2093,8918925657080994),(2094,13484419343480888),(2095,14592593963652),(2096,14539958832373279),(2098,15970888659592),(2099,13357122403972),(2101,52772505),(2103,20434711071),(2104,17626478013630),(2105,51734693),(2106,8777841881485974),(2108,7613938893686920),(2109,4638616728295019148),(2110,34154076876),(2111,15209858668683),(2112,5984586550283639364),(2113,15971963998856),(2114,9023445001355853),(2115,28628559496),(2116,33468265096),(2117,17411307295898),(2118,27425315460),(2120,4313548934653516954),(2121,32125832838),(2122,23932512403),(2124,2310106995455191572),(2125,4406374609231892),(2126,16383207119558),(2127,27954057231),(2128,33484296321),(2129,16863704746628),(2131,8777707393747080),(2133,41757838),(2135,16315023723140),(2136,4638654459053193404),(2137,7613177734705813),(2139,4510276845343252),(2140,3898442266671648901),(2141,174925),(2142,65380041),(2143,27417975428),(2146,14937669579918),(2147,53549703),(2148,14664815953049),(2150,27836125838),(2152,62740106),(2153,8987300189543051),(2155,7826077127370411),(2156,2002451335026054150),(2157,8776878598490248),(2158,4511425704498371204),(2160,34425137353),(2161,9024341595752584),(2162,1182775028789914136631),(2163,612804715951486085588665498),(2164,1425850945823847446),(2165,34426711230),(2166,34426711199),(2170,34426678943),(2171,14045642269248),(2172,999324969088585530919657551),(2173,29032788616),(2174,17209580676266),(2175,27971656327),(2176,28507736741),(2177,28367743155),(2178,17209454072986),(2179,56701590),(2180,17626477228782),(2181,34291970798),(2182,78484),(2183,2300590312476094567558),(2185,2032968233056112547972),(2188,16864778488452),(2189,16864778488461),(2191,14595962014349),(2192,17213353486002),(2193,8177094996856965),(2196,16246161098813),(2197,1211263736783643927217314),(2199,29039080072),(2200,16383207118025),(2201,31998186697),(2202,8706511870202504),(2203,34290130110),(2205,8318657663932555),(2206,7226634973820550),(2207,1163827537165161588665478),(2208,27824827531),(2209,16313948932740),(2210,4602202692574348450),(2211,17625670856905),(2212,6904026835099888157),(2213,14595956746893),(2214,4566454059486235285),(2215,27971623559),(2216,30648912525),(2217,9024343482675401),(2218,61429389),(2220,17626204326588),(2223,8176888847086216),(2224,1182576623770496963086),(2225,52784793),(2226,30648912533),(2230,65105537),(2231,2310106995448637972),(2232,27824829590),(2233,31856872068),(2235,23380216818196),(2236,2291601657314299973782),(2237,605636407631978352910398),(2238,16315023723157),(2239,32930613892),(2240,64309909),(2241,24206461151824),(2243,62232739),(2245,8811378326978195),(2247,28369829518),(2248,49888915),(2249,17075375286452),(2251,27971654791),(2252,15971560821401),(2253,15969947823752),(2254,49888910),(2255,8847524773337796),(2256,31856872077),(2257,13353360102537),(2258,2291763998764915852450),(2259,15147331820165),(2261,16314218419850),(2266,8989220301000326),(2267,32138447566),(2268,28329629755984),(2269,32140270796),(2270,12393708110518857),(2271,24206461153357),(2272,34154043047),(2275,14592727393421),(2276,2182737021973579805),(2277,17350247147173),(2280,8316593791113278),(2281,4265433515727416),(2282,28494080647),(2283,28494080651),(2284,27836124301),(2286,15969947824776),(2287,17004903633604),(2288,62740109),(2289,17626203261628),(2290,3429009824099616799),(2291,17416687291012),(2293,13770099577372),(2294,27425327757),(2295,31871047845),(2296,31863166629),(2297,21043878323751),(2300,7444986762792312911),(2301,12427655529665609),(2302,4620002472355758140),(2304,12393711870980176),(2306,3500503850672786564),(2307,12393708111568457),(2309,34022468292),(2311,8315765919869461),(2312,16860746704530),(2313,26267917808238),(2314,6886012574018337839),(2315,166665),(2316,22343495977988),(2318,62215823),(2319,4258024412402448404),(2321,62740111),(2322,20217631100431),(2324,34124365855),(2325,20218436406790),(2326,18149594631172),(2327,122591),(2328,39489129999),(2330,17557086395582),(2332,20217230544393),(2334,17058553151005),(2335,17063668121629),(2336,17556937981593),(2338,52239814159),(2339,17626207196860),(2340,27971652747),(2346,39861789),(2349,55617600),(2352,21223201821),(2353,8354669894144648),(2355,26213925440),(2356,51199040),(2357,34425137317),(2358,8877339877359645),(2359,17557489019545),(2360,6977934486737031),(2361,93848),(2362,26212352576),(2365,20144472722436),(2366,11758256689549871),(2367,9059871455563992),(2368,9023447015377421),(2369,9022546551832613),(2371,61158036),(2373,29987254920),(2374,9022546548677157),(2376,4620001234599870572),(2377,28643005123),(2378,27836910751),(2379,8813096316015770),(2380,9024618764531893),(2381,4602447813338041494),(2382,23376050819604),(2384,17414267180191),(2387,11759152459977801),(2390,17626208774837),(2392,4477021452515865),(2395,56716953),(2398,6977933679333511),(2400,28360124552),(2403,25305976184909),(2405,4403829690248259692),(2407,22962928639519),(2410,605636534014242895994942),(2411,4620003849169076304),(2412,41756302),(2414,7646436346368135),(2415,9024756740372668),(2416,7296518382493316),(2417,33885099717),(2419,8177645701632135),(2422,33886689996),(2423,2356526288276843755682),(2429,26739136286214),(2430,29043274376),(2432,29173310630),(2433,31856872085),(2434,32945576107),(2435,4619544387520626741),(2436,16930540702873),(2438,33347178659),(2442,15971964261062),(2443,22279223282185),(2444,24200642612),(2445,31998186126),(2448,17074301029576),(2451,34426711278),(2452,11694763786934796),(2453,17625670339269),(2454,13238136257932825),(2455,1607748180564536662731284),(2457,41759374),(2458,16315023724741),(2459,66968759),(2462,2180902045618430843465),(2464,8809172580248211),(2465,34291708087),(2466,16247378778764),(2467,12390349482628),(2468,41759247),(2469,1990149329749390343049784),(2470,20081805642249),(2472,55930521),(2473,17625670871193),(2474,39879199),(2476,10492584982748682),(2477,33885112483),(2479,10066998415078414),(2480,66181863),(2482,7188070305660959),(2485,18151609473545),(2486,28367202948),(2487,14588969297037),(2490,16317309628629),(2495,1425850946901786141),(2496,28507685469),(2497,14539958832373262),(2498,16386830994574),(2500,32931145365),(2503,21381067399),(2507,20080193718788),(2508,39222266389),(2510,65111672),(2513,17137354713116),(2515,21380013195),(2516,21381065869),(2519,3840672102620681),(2520,21381067406),(2522,1097585026607238968054920),(2523,33467740819),(2524,2051558879628159169685),(2526,34291970719),(2527,17139119787144),(2531,29031214228),(2535,34426712735),(2537,34426712766),(2541,1182882868545022357039),(2543,31752735),(2544,32932973188),(2547,67498207),(2548,20217633197577),(2549,3842321375841801),(2551,14328299897014344),(2552,17625667154580),(2553,16797136160921),(2554,26666380561412),(2557,10382554892604422),(2559,4277237836005866125),(2560,9024618758498456),(2561,8318657665536652),(2564,2291246933987323439),(2568,8918854247750298),(2569,65355417),(2570,27835858079),(2571,12939161532441),(2576,67497655),(2578,4403685648710821900),(2579,17418833472196),(2585,65373789),(2586,26212352577),(2588,8597929985077813),(2589,65367705),(2590,16247378252996)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32428,get4 s32428 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32428 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2418252a1392be976510f52590c1356d462045932d23cc02a23094b212783fe12e84a266c8d5a23c81f209c80525588a02241a84e5ed826e16697b6443833e41254b300a849e0ff84ba12881f209c985a01448c300a849e0ff84ba12881f209c805266c8d5a23c94b2230956300a891e24489d241d815e66754b312e849e12899b235688f2247891237184ba12784a21f099b123cc02a0ff85da3b1827223c54ab55884d21329c45529dace561886656a548b04782ba09a827690852c34b097ed50fc33e40253a34c797065f884c25e8531f4c798565d0531f12984da5ee52cb5fb974e12997c54b0d74e136987d498c96e349523f8c89f561268b7d484d21268b84c2680521312984da684520b724840a6a351e31029a31464da7a71e840a74f43078ce91920c19ecd476d9329a9824d46ec8fa2468d21466d19a73c84a6736519b13684c2733517f2c0800d45dd58604593e145be32216da12945adbd610799f5340d16a1018d0145adc3e10499c9458d16270f99ca10a9c85458d4aa108841e6a1515f717841e699510f2e1910d456c7326c5514f616a1a1451d1464539d621319df9453d14613784aa76751476e79b4212b9b5d44fcae255950fb4b290fa49c513713684ee6d751274499afd44ad11e6f651276c4841a660511f720841a671511b44684be135a41e1039ccd446d86a1039b261299b21445d7225c989d1443cb8a52250576fc9c6612b9c0d394c90224887661f88769376dcf677f841a68c4c2b021a1712e6de9274c840e7184a631029c1d0ffca6235a83fe29fc2c644c43ff29883fe35a4a632988d6a2e68a7d2eac65282e8cdd2e6c61204583760de911e0cf91162df916e50d9f5644a4a7f29f81164594a7f23a8a7e04583760de8a6245b82d6352a116180860619a912a50d911d2bec1164574a7f0dd837a2df88e929dc2d68454a6f4669cd66c64a6344991ba0b19175294c02a2d38afa82d8a8230a8dc920aca468db46af268a33d185c11618595151aad34a04594a506bc71206ba5791a9c1164e846170b1a63111dc476045a63111dd4b24c7403700d80fa01382ad0e2d516045938d044c41e6f3404f00a802e0e24047188811100ac04600a811645f82c6185402b011802a0138a064159119011c04644380c9013c04e011910e1a98a6e2988a522e686aa2cf847647692124788b1a2e08e7e7a944770458a521a986aa0138a6e2e6916a4518b8239f84751aac02a48f882911dc04644386a62988a522cfa3d67a9404f18586a600a9b3656840471a9a73900ed43e2ea402b443802a013804600e8a76453915a27695b21a99162252882a1ab86aa94a81b27f1884e4b0913e2eb847529dc11644386a648286160b180ca45f46a720a86a61aaa52a934882a1a986aa94a8e511a9c6a618591363588a76045914629fa74621da30640d907a3768cc239a9f922eba58d376cdda07492611a9c616a19882a1a98a6e2948b9a5698e763fa95c2045914645a8b828429e7e22181de44fa08e65955c3185913744d82c693355a7569a48256cce5293455a718595a3a1aa4e9567c9468de55832ed807d1a5c69603555670bf9249558dc061399dcd43ac63631f90e9556cc425a1554f278a5a90c3d6c60c3a0cd551ccb67fd53b32e293f14cad32a4ec5543762954272184166f75543101842275250ff43f95374fc885e542db3a4ff53f356581164fc50ff21a90fe21d94fb04593e953dc1be07854b30cf937951dd472517e47a4f2540705f878275553d715d85b615c539f0b181114d3d67e5be46674d493d219993254d1e5065d353435d3a5025ae53130eea6014bec4166a452f34bc997210a9aa14bcc422107997d4b7c24e12e429b0a698aa105a82d236c50a23652d783999e53eed37e3ee93914b4e4da50852c37fca37e4f5529f4a7a1314afca029f952bb253a4014adc6c6222907d09fc02201381f209f52b30b2a6bd4a7c87a4e752770649af548fc88694952332aca349480d3960b1954147bd2760b192d5479cbb62ea51d7880a3b9470cb26606410f043a5cd46fc53607c8525331ccc6259a2a50d2c6060d251ab23fa5f91f9c9be82d8afe1f950f339690f1468c842211870e637519f65b994222a98b145ce00e8754f974af833249b48db1418f962365157200978e201514321ea695442e6a6347a2b27f650fb0b1929d3efcbb28bd461f1c097fe18742c7209993e0b14e2f08d8fbd209d10a39e84ea20981160b190ee99995b62f5856e569482738d91422094ddb2988a6e2f3a0b1209c2c643b8dda0b189e60459ace20991e6475a40e999856e8fc9029209c8260b1882a21548270b1811620991e647ba6923d548270b1917244290ee0b1a0d60b189e6045a6668199f56062863e38b915643e8826542834255151730b190ee20a82c608082d645c82365b1517388682c5455d55a56b958a9ed94c9450e0d60b1510ba0982c543fc87621a91e6864958d43ec11654383425534c5718c9429260c37a0db8525) (ReplayFast.packedGroup 6 0x4f184ea05c8d4a0b586d283989325e8a82656a82160938bb22f59b860f683de62ba1c65d89b991bfce66392464b0458e3a50942f3282817248b8d4a0b5a54224c8bd61928dca373967e8c0978e02b801e8b9a08213a98725bb96b60bc8d6d192d22e16e830505ccc9a39d8172029976a0258c8202780222828e160db8e7a3c98ee6181863636a939e2028812214877248e89fe50993fe4f881c64a3938e1bf85922088ff63e9869e1929f5615849ff4e792665b889fe5be52678c195c527fd39e40a8fe29538bb227f523b5e893c64ef93b63c0a3f68c14ee705c8e163b98826045838e011c0465454ee739d817232680a65da80963208e164318ee65e893c64f493be4eda3063d5902a0628fe27e0926681293993b9ce1639d81720298096320976a326916e39e923a3b94f2725b8f2548ec0a60258c82a09838e57190c648ea30640b9ef640a8fe22828c162dd88126db87723748c428bb941a49f82124df541b95396e13b9ce7605c80a65da809e39e940ea09838e28c928e3b9938e1649b4d48ec9fe2ec96e145bd0c641b8fe27e0916e4f194264ff93e21bfa70648e818a812856145bd08240e906e3f8a30650693fa4f78bb27fc897a95350c741f93fe21993e141fc87a21a93d9326c172029808a22287622ce8e791abc86a4fe41c75098bb24ff417339d81722228e7a25981c631f812643141c7839907d05ccc9a39e976a282836e05c86ae8bf81c61e0817e20441c7071a8261ab8a0a5698e2a20489ca12281aa014824e45b4e2b0b5a751071ca0a07146af282863631f81c7374a0ae1ab9b6e071817e122d5a60c541733268e7a5da836e2b281722e48d9a361a2e657797761e095a6122805257581aa0f1a5ba2ef448b0dba2e62b28b925779776568848a35f8e2a58357a34f0882656e57772e48a0a0b5a20a2ef4e2b8b989067e2836e272831606a805248b8e2a82fa1155dae41639e4c9b13e8e7a39d8c9a8395767296877e53d575b05f82d242a574304582c6573572327f94255bec34e49f56e30d39285200e0e62004b6306881aa2d88b5e5a556c7147a39684a569728aa3165a1c36e01488ce0298805236c36e47888da84a567f03598253cbda1666684c66a349ef35693f20cc833e4ee487f57382c63cb412b04a8b3a15189ee347887e7c0564f0359dc958fc1c28ce562f3858fea9e78b0d586e74e014560f5778d25504d4de5048b1a4f7560b72a99127829e0e9f59e11234c8d24b54ee73b9938d11ec47a149560376f8cee79055ff06094a9466d19a6ee9bda12b9bbd449c40a484511b44684aa44955fb0359e5957de4f60d7430f2d98a8100ac02a0c347e700a87e506ec02a06e517300a9171442c02a44242cf00a82cd2efc02a2ef464300a8641491c02a491521700a9215378c02a37855f300a977555bc02a55b404300a804147ac02a47a4f2700a8f25215c02a21546e300a86e157bc02a88755e300aa279233c02a23355df00a9fd9203c02a2034bdf00a8bdd576c02a89555d700aa345570c02a97755b300aa5c1324c02a32455a700a95fd568c02a817507700a90750c4c02a0c4556700aa16503fc02a03f4c6f00a8c6d35fc02a35f54f700aa1cd52cc02a9024ec700a8ec552ac02a833549b00a9f112cdc02a2cd543b00aa2893ffc02a3ff531700aa0b54aac02a7e7528300aa02548cc02a7ce51e300aa04d457c02a8034def00a8ded3bdc02a7b44a8300a8a81014c02a01442579488ef61038255340cd0274599fe1079bdd423d3024a082c60cc92a53a8d91a2fc991d30fc2a276f4a57295a6b52fdcbf671b840674e4bf710884166f345db4c5915e108842a66d424300a81d60608241058c1d605844e700a8bf505bcdfe6de40d3091824e028a84d030c16e1768daa365892a2418d221398ea213a80d23819f928768e2616d80c230f9fa20fa4c3f00a892a30f849e0ff908e7b44ea305b8daa365891e244849e595984a70785ca17199b273d87c23e391e1176c63a05b44e705b863a24a890605b8daa34884e66128e2687584e9139c02a05b849e24a890636a8d222fb826e36f8d960ff80c2139965630f84ea7e480d22d383ea2bb9231139c49e2fb826e030827224799b2172a7721f087ca1e0877a1f694f505ccdaa39d416f12784a212e99b223080a24aa816e09b824e241a84e7ea8a02976416f23084ba0068ea238592aa0288086024849e12899b229a8a5e293891e2e88172320976a558a64239a816e5cf81e105bcb122828b7612784ba12887ca074a7720f485e617684e650e868619990d605b543b52a9499435c332011416f3be946e05b9325139c49e52c84e66ea82fe11390d650e5563249890683c44e76a69aca1399abd3a8d2aa12e849e12899b23a881714aac4ba230849e128809266799b200792a952cd4aa76b40471278045525c62618293cd230c49e12e84a207c88c2091532f108842a66948f3868999d134c4d258b9c29134c4ca1349c65230c4ba12784a266c81f223088f2)) (q (ReplayFast.packedGroup 6 0x387c63a1284df75f984c25c24de725ba21a95b99b135cca267c1a21134cc9629f990a67ef4cdf66884ae6714cd71cc87266424c9b595845d31bdb061174c0b385939d27fc45e36d8daa27f4bab6f79b3213b9d5101dc8f601d8d192d8c8725614b5f045a4b52bfc7ea4224a6f29b9b0e71984de7034a6f29b9b8e1369b5929bc4d613b9de927fca6e6ff89fe76a4a777999c4a13b9b8127ac9ea7199bf21319b0d27ac9ea76384be6e34a5371a9e9e13b9b9127fc4ee6d249eb13084ee6cf49e30b1833235648df21d886a53e88dd24cd4a604590c5237c87621a958d236d46e21a9465209d4a609a88da209886652048db21e886a51f4827523826a56a4823521826a56542830a08df11f9d44e4c9834251c477309a80ca517428318d83fe070a5b2855a6660a088ce1d5cb8a4fc82c659146ff9b295951abc6ae6f3842667b46af103841a66e46ab73a9df21069a2519ec57a165945509ac1160cf867a507826a1aa98a638580c91aac1160cf867a50784ea032467b09aa8769aa426b09a833e158461f08b8051184c12225b82fb221861d09ac33e184863a117857a14e82fa1aa867a16ea6aa1ab8e6a53b863679ba21a09a8f4681da38e8b296611aac6aa1abc2fa0458d7250746ab045a06a5094613117860650d9571117c6361178389139e0e6204445f1398636184845e0b19379192ce3621aa0c28dc46130be86ad139c6120be864a18d81161399391192c61218d86fe4808cb219286063e886a91bfc61218d834e64f90f91abc63611d464b18d87567d586130cf845d139c45e0b184e60b186360d3a82649c44e718d9379117c63641494450e4d5a693880510d2ce1e49e937a15f93990bcce4e4f3418f76584f905cc18e18e80460bc8172282834a0e48b622f48cd6876439333e80450d2c0460bc81d233e42f3063804637f81720548a0a18d8d5628a82d60bc9eda812832212689122df82c30b096210bce44648f418f011818e28282f237d8dfe747a0160c88b6624489990bcc0460638d3e282836e3739cd2294a1d9063c356011818e19c82f1063c04633e804637f818e0d582f306a836e52aa32202981d2139418f0118dfe0db818e0069499063c046063a1a2747418f0db804637f9eda23382d245290a905cc77a220a32e0118a0a34f89320b49695011c04605c888206c877a94aa32e249870e4688bce5d68b5e27a969505ccbd6011c172063811620995d20e480463fa834a0bc862e79743932eb8bb20c795a9063c18e2eb831e35b43572b28ee1063c2f205c80463fa835650993d2063888206c8b2a1dea52a7f18afe4f98bce21e8b4e2e19e95063d3721e58bd6502886a7a681da07481de6a29afa65a818e016834e4889c190d5c2f205c80463fa83564f193520e486122f593be21a845e7a6894622293b5184d3c63fa888206c8b2a1de91a27f19b7a4ed887a18e8ee296b445f2788d3621a8a1287c90290e4c92609b828694a927a4e693be253865e32e886a55343570bc81720118fea0db82d60d5892694a8bd618e86fd0d5cfea0d589e2117902a7fc86129c783167e2818a06c8bd60e4864a41f93de7a681ce57c464b222a1921ab9e99184c45e40a834e2789ff249f888a1618bd61929285117cd367e08de6337863e0c9818a06c9dee4d743573fa936633786524388f5e0d5928e1dc938e18485922ea43574d982fa0a4831606281b21178bd64ff835607081ca0748f1e6a2996a7a68eb601680b621980e51dcc6364f18fea1bfa2e22f546ff1869e5d19adfc64a1464b21a9e990e4cf5683593d90bcc0465d0942250c93ce0bc89a628094160d3929609b831606281b23d590d10bcc36e1f981720118fea5d094324db8bb60bc9a8a18e9e5e10a84127ac8e8e75342f32f59b7a3b8a689011c046045864a0bc81721e5839235282d6208893283983da0f78bd635b9a8a7539e827aa9aea04d8c090e4c1720bc8a0a18d8669011c64a0e493c6011839219293c60d282f2282817219acd4a1bf439319282f205c87960b193d20e4877225f898a34c82d624ca0e64ef886a20888da981a2e6008808a19a88de5e8923a3d5919e1c7888a48d9a6d19ac2d636da11617e866a90848db0b182d624c93be21a93d2282880a370888a31093b648e9f0e1b493c9208d8428d0a0711dcc64a0e482f205c836e83987721f9c17e06095a638a47730b1937a3208f024ef882221a93caa09a41646b824e6669b926cc841a222916e30543930bc8a0a05c839218d8d321bfcdca1428a750e4c2c61bf93ca0bc8a0a05c836e0e38392208888206c8b2a1dea52a8cb88fe24887e606d87711f9e52a23f877a7f188828cb86360db817e1f988ce23684f9208c94a4f48f024efa42621a90e24398fee40ea30628493c225e8c6e95393b51f9ca0a0db888206c8b2a1dea52a8cb969a29488fe1dcc7e65a546ff18d8a0a05c836e31f968a3728d46203464b19282c61bf464b13a8a0a05c864a4f1877282090be5454773192863654595d2) (ReplayFast.packedGroup 6 0xf19ca602d930602d8ae20d9a7d27ca853a0fd82267588c47119846a0054a431049dbe5159dda2a487321049dbe11786a20d983c67298ae24178b1e3148c461af8fae28f8a420fd9f29417c7324178ebe6f9520f2a48a8e2a29e79459d166045920d48ec3da48e52eb4ba889688083de510545718da0e5510c90a23d888a98a543304593f550bd6ea61884c65ec52eb0f7890a23d83da1d9528b4ba81164a2523b03b89c226a890a243891223d806a6d851af46b841248e5427101966d506d41a10284126c2541b6ca841e6bf53ff50b82c658552d35d2974e27451b746d8cea7248cf271d4ceb33b8cea71e529b6f89702013516b54a92d13e6d16a3e641ff07f81ee14a516b45a841210199c11aec6ba4a653db633840663c53976c2829663048038b988014dcca5a29193711ffc7fe169945a2e88d863e347ff36987fe2e952df02895b13d9d2de3d9539321088461c3c70e2f3538f35f83e94e2dae26a984066ae5387028a22546bd1ae686514b7109a561079e110c1d22e4528b6a0c153832ff8bf248d537f76f841a686537b656991e10598f1335c7363359dd54ddc8a207b8dc51e4c1b229a8791139d22e35c84e54dcc95e43153671a297994d2c3da1d8532f4cb886621e95314cbd52621a95214c7d1da79052fb71684227a24fa7244890a2288fa54bcc8fe24180d94a0ddb677984227034e3f38f957548fdab6524842248f518f463927349c84161089bc949cdd2e1019c5d499d8b610598d148fd2fa6ad5213699841274b51d34749211480cd8651651db47699ee10a9d39476c4161049a7120bd1da20b41135348112104920148edbbe677841e738523769f9e521079c7d488d80e5a8841e5cc521365d99721019979480c40666e45df48b85dd42be59610584226f64bf72fd949d339cce669d9a2633a9a79339d0ae339a849476d32e68a841e70551af6778406669506b41a9e4a76e8ce677150e70b39379044c11267b4fbb4bc953d38fce3e10584067104e3f6f18422746408302080920ab4d7302b801e8b946170b3861532bc2c654546171859379216c85a84048ef38f88ed276d4465468e5a03246a794ea1761ed42cf045938e0b386a5161c3fe21542cf04591ae045938e0458cae4e58d56399826e7e283fe276938635c81b2161902e40d831696c937e7bd907a26989c227292823ee82ce2eb9382213a0861c4820657ca53a4e249db0458e6609b934a83590e5145c936276a306145902e2c49ef699750e72ee937e3ee903b41b90823f8903a93e897a7fc4fbb79b8fb932bce66045934a09b9f564dd83fe53090e24398fee40e8d724e1a81221a9382855a306062938a32ba1924df51bb39aa2168258d062f1923135cc26e04585864e38d724df51af49c834e4e34d738a083fe045959e4e081b2220877a0c5a5b28cb96da0144a7b7e2a5b2575464f29e864d354cd5235c519f292976545bc11693050c7260960d00ece4e00e50ab19c923d09fc03e09f466716c86652fece162fe457b1658579429c1228af508b188949532bc86632b412f12a812d1b8ca4e1b8430f0dd830d06bc0fa06b498326083fd148c5220ff507f0de8c322a047bf25f87bd2f7c3fe2f74d7b2288d791b8c0261b849a3268a1f9414d57e04593d93fdc11618b86225474fa703680513e8c5069814f5f1c9873663a84066314f475848f466ef842273b4f4710184167054f278948002603840e5c3464f4aa944116cc11619385b24dc464f193865212d4f1f0459dd13c0cb4a04ea6b13b9cec617f4e3b4f28e1f572839e5b7457b045857a4eb4e0b04593590c3caee0c34cdf31f8535302c59616087a128bce3a2c247a355582c64e6469ba1c86066c1849e18e824e39c9f562fb834a53b8c0aa00404f6c1804e12781ca047869a96c984d1a6dc02013439f57282c64f2404fa1c804e18e8d4a1f38e1e4159b064c78e0a6fd839e36b8b0a3b99a0d0e7e87218e8d4a6c1849e5958e4a1a68a2e33787a2565404f1f38e1e41598ba6c1931ea1c849e0ff863a2828d4a3b98e0a6fd9a0e0e79eca0138ec50e7cb7668381c20e79a966fb82a29d74ee7a1c863a352931e3c04e1f0768ee6387931ea1c863a28285d23c0c5ba0b0c5ce0b04ee7a1c81da33781d21f38e1e16ea33a6faa3ca356868605d9325387ce0a68347cf13684a6a1c9b06387931e127863a3528e0a7c2840e3929cda36b85ce75aa3c227487ce7698bea7634e4b370a07238eca068a54e1f12984da4c7a87233791261099cda7678e1e2d68d9636f962138ace2a13684a65ef4e2b5d184ae5c04cdf4848cdd382db0612893a23878daa5958e3a3828ab236f849e0ff8e2a13a91ba476a07624095de16981ee03483e60af4e2b2ac84a23658daa12783fe3539f462a08e2a2d3a215382cdbe36a849e0ff8ce213a8a263df8d4e2cd85a62d385be3824e3b1288e1e36a965638e9d5e33c8cea1299c7538ec4a23878daa3478e2b1288daa59584ea2898dbe4e8979a39793ca2dfa47d))) (q (q (ReplayFast.packedGroup 6 0x15da50e36ba7e639e845e18d99b26168402597919a5358092683921e44984ae44a45771448552a1082760f48575154c55219b8b3239e45532af8ab611785ba16d919a14482922ae8ab215485c205a921e10381d607081da6a69c0a62fa75e41545c32cc8e7d15fc6360ff8655154c55218d8abe2ad854e7da845e16e85b646685c21448ab20ff843638a804e129857e39e8e763458dae4478657090a29515fc45e2af85b62ad8e2a01384a62918dfe72283c26ec853e10f8b3215e94ad154c5122ae8ab6258a84e18e45132ae8ab62af863639c8512153824e18ea41619c8e79153ce26117451339c851218d8b3239e91ce2fb451318d8e722ad8ab22af8a4e292845e18e82d636285126c186025bd8401144c63617191de070921d13dc6360ff91f24f58a8224491c511acd4e16d8c35119cff642290e510dc4da12b92990fcc3f268484aa68b43f313784c668043e327492d213b96ed0e8c54e10d42c35df82c210983f10e0c7322b8905e2c742f707c809e12785120948e2218e42cb67e840e6a042c366d9a6610399e9099c7327a3407701d826a37a407711785aa402933e8b79321005d6a601d8e3600593d1097c6fe518416b352845e18d97de5f69c163688dae77e91361309d6217181f2172921e1f58a2e8e392be3d4412b16e85c60b040774f1801704a82ca16a9f563fa80760b2811613a8c7e5458c7a56e8c4247f91f657485625318bb600583a24bb40171978cba188821627c889228689424ab825e15f8f6e3fe900e119846a3dd9f824048f723c1826615488322ba84f62638d3a0e183820bd816a00543a30b2812a16aa82613a432b25b91c101dc1160b28e163fa812a16a84ea1b495ba01d90ce05d8b8a27e832a0e8a48e0f88fde1ed87ba56187767f195a90f8c2ca04584ea38580764338b8a0ca95d24208d1e2c48c122ed94c50e8c1160b28e163fa812a16a84ea1b495ba01d90ce05d8b8a11782161a9a1c2561407732f845e04582ca3858fea04a85aa13a86d256e82162828d4a37086360ca804601d87ca1f6a82609389ea6c39992171840a6cb407704a82ca16a84ea3fa8b9235a8b9657782d62828a2a385a54203f8b2601d432b04582ca04a85aa3fa84ea0ca83a2529877a94a890a95043a335a8e162cb432b214812a0b285aa3fa811613a8e164338872217958656a9fc626789c61e18dc24118ba10b2c12a04582c6195412b0cc83a20b28fea04584ea3858d6a56e895e31e8a067f7820604a95aa92a9d665458d4a3238dc21ce90ce2e48cc504ac11604a832a4bb412b13a8e1604a8e163fa81160e895ba13a8a069059fde028889635a83e235292150f8ca069058c7a9958d310e8c2ca3fa811613a832a19890ce0cc92ee0e88c4231f951608587be56a83e25619eee94e43e3288811654582161c083e209d8cca7e3a0ea0aa80ed0f8c9f22298f1a15883e23c39ef604888ba1ac87dd1efc3320458fea13a83a231f9516085866243382ca1cec85e1dd86224b343a3045832a0cc92ee0e8893a56186624338e1613a89f257488e204581762e2873a04a95a90f8d2b206283e11cec7762ec885e3f49f150f8c12222194ea1f7809a07843a304583325748e160ca92ee13a983e1588cba0988f1a25b866243389f222482ca28783a23fe90063c290123f692b21be818a05d8b8a1ed958604887be26443a3045832a0cc92ee19890ce3fa84ea3858116574983e1588cba098896e27c88920b28a1e05d8b8a0f89516085a53a22c9efa56186b23bc8efe4048fda04886fa1ef97860e8888656a43e304589f2229a09e81d83e208188b280b90010f8d0860f88535198c3323fa84ea3488c7e0ca811638595d254592ee198955609d8cca82890be0f493d5198cc7e045951628288a6224826232e86621ce8f0a4ac818a35290be36d88b6561893a80495aa9a2a2365a648b725b83fe048888a09081e11cec21631089f20b281163bc8ffa22d88ba24e86b2561873a42f8db62228809348ccbe0cc81160ca92ee38584ea18d83fe3fa8a0a3528dc22e48b96331d5de9a94cbf3fa8a0a3859fd12cbccc62598d1e3488b2e32f95d9433c11643393f14c1c37a009804a14352e7744840a693520b4829d51499d2e621792e146bcaae02d95f5452dede3818b4e457408b022a2453ebd5ea499842210198f53cbc4226704c4771a841e69b4bc333984122264b4777f842a68c4a8b4528a43290842a10899ad290d4e270846ab46b8bc1153cf2e1069eb676884c66e844377379b321319d510fddc8e753840a6a243f36f2841a66d436348786aa0d883da1534363089921e0d883f210683c672543f30f199cd0d8c22629080661a88a8a0d88ae202da7d60fda7d23eb99de1058b4610d83f26869a1e11785b63119a013ebc22629080b61cc806690c83b5290d21e290841a10a9ce65159ce1290d21e68899de51584164df43f73cf8fb22e2a62d089d21e73b9a2a104813676f845e0f694561539dda1cc805a1a88a922909dfa) (ReplayFast.packedGroup 6 0x4ca8e6a4e7834a705416b08982f616d816908ecda2013858608e42f7047a06608987b236a84364c39bd20139c6e3688e1663485861dc88b61109aa207482c283282f522dd16e4c647b308985c605a469f09a80ca532458704784df6b0926110dc22636a8da210d85861179c826c484de705458736a845e10d9136161467718d83fe39c85b657f45873688daa11784366e784d677e44370898daa3628dae368804e161816b1178daa368973605a87ce10d9c81195c6369a3a7e6535458702f8636461827e3d885ca16d88be81987d660c891661781c207681d65b398521da965a0bf82f71cd8ef909fc636461a7e63d842273628dae0f6923a08985ba173830648b812a39ca20a94542270f1923a0f685860bd86368398daa36b8da20ff804e3858226144a21a3889ac28ee82068b2809e1658bde498827e5048a4e39e90aa01d451318d8606144a4e639c834a30b939d161cda218d8daa0bd85868a88a4e0258d8a36b845e1958676061a06e9398e721268a2a50b814119ec0b63cea7d119dc096047a58260da1b9195c09618d83fe05f8df25698655161c636165964a1e5a0e61619dfa79e85120a4811e7c99961161c63602585962f781f2839845e1619dda12b9d85165d6f63889859161c09618d964a2f7879607a81f2161859639c86577ff8045165c2920479f2664345871e5845e12b85120a4811e7c99901144c6369398e722fba77a01142f73688daa01385123688daa0139ea21179df212b82f676445137a8845e6e584de77c421308486550c9c5120db863633086720b5a0161569d1e0c9850a2d989062ef451318d85122d99d1d144c63674786360dd901a868802e00786721569f3e14484864e3451384986760a18ded08ec51208e8e7e36b8da2144a7e61aca6a218f804e385845e161947616580ca16a944e279894a1608cb643c8efa5b9a33223694663568a1240b8fd605d87b1165d67a51d458739f8dae9a889620138e161178606045826a19e933e16a894a1618efa8cc8d5a410a37d161c6064508f9e1a7451318f8e7e368804e385845e1818512161811609a933e16a900a165894a31488b633f932122de2c635d9df5161ce1638e85121178586537866208585aa1f9a13221ea2c63be45873858e3a59e851364f8e7908ec636161422f49e82c64bb41af06b88fa247a20e39c41af06b863a3648dba36d8ab6013863622d88ba0f984ea8b69f463df932a25a823a08b9ede99385be52d851108ed21e1178636522911a683422f18d88e208b823a2f748e33648dba36d86360ff8ca68c9815245c888616f851122ec63a3648dba18d8ab6224812922dc63a3648dba18d8ab6224812a06b866718e8d9236e8db62ad804e18d81da07584ea7d18f7e39c83fe88680360208ec614441af18e8d9236e8db618d8ab6224804e0ff866622c883207583d26c78e721dc820659280922f79ac2378827e06b48b30b78142274815e09548932258ea920cc12a095466711792ca61b974e171a519187c26a39885a9170ce5a4f145b384881522258ca5144c27a1448a260ff8c2a1d7a6da34ba8228489245144ca262498922242870240f9f9113dc23a187446b18d81f216d8cce38142cb44a82ca1028426751421f0f985f107ec90e04a41af01d9009013c04e06b8c3208741af07e8e7e013863613d85b266c8a5e07c81fa1448e7a2cf863609e846a0f481ad16cc4f636a804e07e83de18d85c616d8e7a16ca50e39c45b364f963e4ca457309e977913dc1fa39e8dae01385122898cda99b8aee13d404f11785b236883de199919a15d93a26c18d8a36b8daa07e8e1618d83fe39e8b7e39c83e60f48572013816a487840e0769eca2c288ba7039efe4858825013ce721179b06081857618d843601387ce20c9bb214f827a25885c1199c45e0f785b236885764e88d8a36b812916cc1fa39f427b25a895a09341fb3458d0e0f78e1618d860622488b618e8daa36b8d8a39a85c607e826e0a1939e09e834a05a828248741fb16d85ca1718e72943863607e8276126891e11788b24c3866616c8e9e45b90d6560947922dc8b618e44f70f484f522dc8923458d0e16d9ece22d863607c9e6e03448932ce8b263458d0e0f7851218d83fe1179b064e8857618e8daa36b8d8a3508d7e23885ce16f883222448e318d83fe274956e2db878638c888e2c282c122ec6360ff845e7b2907522ddf9639c427b09e826e5de48b318d80be46187d690548930ff860248781ee28b82425de4833117919a15d93a218d83fe1a684361f3911e0908a2d091c5aa21d8d5906bd7fe1c088860ff8c2a09181ae01447df8818a260ff943a126803207ea27d1efc05a038473b15e93ca160939915cc276a1085711bfddde6d584c675643f30fc912d15dce2a15d4663032865f0458e1d195c34e50345c3117856217086560b18075195d29e4eb45c353793a501dc45e1dc807604587e515dcdf65e9455377784c275645132ae8ab62ac8abe2938a4a14485522cc8e7e)) (q (ReplayFast.packedGroup 6 0x8924a44f9c4a1e1869d12fc1fa00884be75283da6f7845e1529d521369cf512fc3da07e81662dd802209542c31ec8b0d087c022117987e4b484ee5bc41fb07e854a08741fb08785d217385ba008863648b81fa9f08ad2007a1a21009ede29a82123278ca636ea20a4b541fb48b85d217385ba17186360ff863a36e834a88281fa0b081468aa81d62928a5a29aa32622491ea8d38a2a2478186a1e88ca11b41fb17485ba0088a2607e8e050b0c5ba18e834a36e922e17485ce171863612f9fe28c9840261684ea0b044bf16e80220d284ea4d042c3008845e98382c222c43f317093c9087c5ba0d2863a0fc863608785d20088d7281c43f3087863635c821e18e8636839837e17485c616e80221178dc228183f215f91460f683c60ab85662fb84be1bf87aa591457f087863a18d857d0fcc21e8f6821e18e85c618d845e0fc857f7af859610044bf117860604581764fba392566421f12f85c608744bf12f857e171845e6c185d216e802218d8b0e13a8bfa8758902323914d15fc5ba18d83fe00884ea2fe8b6645c44bf16e834b008a7a608442c3008845e5f0974a12f96ed084c2c200882121b48639084c016084863618182c24e7812a093802215f834a6da421318d86060b0939e04a845e587821218d86060b0939e04a972215f91ee49b845e1819435084c21211746af240a269195c65639986ad238de361089c610b6c03e48b8b6a0b689d122ecb5a2e7483b2f58f9a20cc56e0458d6d209d4de402940e0cf93c1208d606484842a10599e9204dc4e632478716d80221178d1e0f7965515fdf560b0c12a39c421f0088c9904ac12a008a50e9f8412b087812a18e421f0088d1e81d821d04ac96e18d83fe0088c7a36e8db6364857e1e189c226d89ca07b8eea0948812027925e208812a0b0888d208cdba36d87862728c7a25b8d9215f863607b8eea2048022094809e49789b627083fe38c82c346e801620c412b26d89c204a82c11e1cdba31e896e364857e36d80220ca86360ff92321e1877e204a00202885469b6a52d1e1cdba31e896e364857e18d8c7636d80220ca83fe48c845e49788260f783e61e1888e38c883a20891165d78d5216d97ae12997d51e1ca221e180ee274483b008925e2238e320059121208c6362db8821209c0224978dba31e896e364857e31d8db60ca86360ff923234a890e24689d22db87862238e32208e2ca0b047c736f85a51eccfea385a7a51e4c2c64f346af54e9515195d51e39395150bcce660bc46032e4968a31f880d15de3c221144df2d98e95130ddbe6dd9d7a72e9922539805e02da7e9126c50642c44431f487e23719fe24baa22510de6de14d438313d89627ed42f763d99f274e9d2672782ab2a4838109ac45e18d98420a0914508ec25e208826a0d392a5089da666988be269a4023008863905ac2c64f0404f21d8b61008c2f6089816a368804e117863600888f6244890e24289aa270923a01a966e5ca83165af841a39c800217185ba5bf97169b682aa0bf80a258987665c787323be407f402826a3f2402336b802216e8306368804e01f858639c407f0088d8a36ba7ce04a4023008807e3628dae9f38e7a37c86360b58b7e19c90aa44089d28ce883a30d407f05a82f636a8dae18d86063858e6a2e2823a39c939e591a68a0118bd635b807d08ecda20138585008c16a0bd8daa3628dae385802216f843639a8b8a08e86361818e720938a2a4e7895e7f8a4165919ba61f192b69a289320b044370bd8daa013863610da4e62fb836110dc23a008c2060bd8daa3628dae368845e38584360b2844200880a21eca7e6819849a1dc900a01d8c521978b71126c2f63688dae3628daa10d804e110808600884de1ec44433688dae362843618d83fe52a816a39c82f601386ae36a8da238585861dc8b8a2ff89ee0b0888a35d8efa0458b1a51c443718da0e60278596195a6822f742f705a8d8a36b8da218d843683980960bd81c248e82821228442195823a180414b7d586360ff85b630e849a8ce95fe052879110dc2263628dae368804e07081d6076843616da33a6c785ca18d80be09f91861f588be5b0971a0bf84c110dc1da07581c20898d8a36b8da218d83fe117843602f8092122a66641d803615d9efe4158ec628ba822209448b18d83fe39ca68e5bd8489130c9165cb962a1da8efa1cd972510dcda231b422705a840e08984361718002110c5b6172816a3628dae368804e070a33a39c85860a0a7ce1f5827d10dc16a103845e0df8da246682260bdcdae368804e05185ba0c1a3c24bfa26e10d8e71089cdaa0df8da2117822617188b9089cdaa0df8da205a842611782260bd8d8a36b8da201385ba0c1812a39c8a2610dc58639e42275a084c25ac416b36a8d8a36b8da2117822605a84361719736110812910dc45e05a84360898daa36888bb0b284da48747b318da4e609380d24ca88be905444361884c25ec42f768384c20b2416b36a82261ec843618d8606385816a9398e72) (ReplayFast.packedGroup 6 0xe8c02214b434b008891628898029df8e31010e1a22c080410d0c0225c397f65b2981682997550c0c0225d2840660942f307081d64bc42cb0088b562d68b5244582ca5e085a50b2c0223c442bb0088a221a2888e38ca2a261d42830089c6a78f840674d412f0a7853e5398ede3e0812e04585a109ec0661e6a42e916426b3558015095c2f20cc82f20b18e4e430423b56495b906bc0223168fea35580223168b0e3fa8cc20b0924e38081ae2d985d6890880d06bc0223168b0e3fa8cc2035a4d606ba79e359a6a645a421f18b9741084c022488842210a966d06bc02242b4157008869502fc0220f7999d01dc076752842a67f407710484166a1403715e8211008c07600d8d5618d83da008911202f812b9819b1d02fce7204a81ae055829200d863a18d83de0f680220ab80be8c08e4a339a07205d89ed01dc01601d41fb1dfa87906bc076045861e4cd41570fc807502fd4720cc80bd052e77a39c4037052815606b863a00d807607e802218d801687aa77a4ca4213302839d06bc12a00d807664f84e900dce7204a807613a8d5607e814a055921e4d3863a008845e18da2da04780368869ac211aa0e27e49a0e16fa12612b83ea0b28ab606b9f467b58dba5ff85b1055c15601d80224448015055ce7201d812a13a80224448022629863a355812a05286368868e4a07580366b09f9284981d601d81fa19983e9052c63a01d815613a8a260528dbe36d8636117a2da1ce8bee030821216d86721f3a02e008807613a8e5e3df91b691f421336d845e0308d9618d83fe008a0e245289022ac8ac6a13811e0fa82ba7daa369055c14a36d845e04a869a16d8349052c0760058d9636d86360ff80220528d1e8859f460e68b4e7e88bd235fa8221728d41052c0222898d9636d81fa18d83fe117814a2e58b924578e06055821216d9199084c45e16d93a29ff9125055c022365814a2e486360ff8b964578e0238180762898dbe36d845e5c1a2da16f8e260308afe25d903e703827a24c414b00880762898dbe36d845e18d8a9a05281565c1a2da44485be3898e721f1811e5908ba20fa8ac60f0a7e67da415707e845e15385b63a29126466414b2a687c200880763978a2636f8db607e845e7b7a0e22d38bd27e88faa240892a3368ac69baa3be0528156226840a33981da07081d63a283220af8a6e0138239055c1fa1178636572959a56f958a87b86b67779dd61549ce613b81da66c840a662414b46d86da70240bf572812a4bb407f371a15d01dc1fa008845e18d863a01d807e02f8156052821236da6064d1856659584da17285b65d299ca1f1834a5908cea4cd811605d9599084c0be01f863a35284be07e863600882568c083c63708a06093849a619863a352802202f807e07e82568c08dc2281a4d60528156117873a15e8826198865e0d0944d055c0be01f8022117863618191127d582124e7873a052c1fa00886363769a3273da60629840bf01f81fa008863602f85b60d2814a15fa0667d58bee376414b02f85b6052a33a15f414b18e80be1728db636f8d4a18d814a087a2e648e97ce274414b18e807636d8b5649481568d581b28f780be16d834a01f81fa008845e29d8baa0fd877211188b502fc07618e84be02f89fe2b2923a2e882ae39c8a2a0b587c502fc07e07e802211783a2008807e07e825648e863a12f8dba0ab8512376407f01f80be052826a02f86360528076025a17e8a88a4e16d91de37c414b02f807e07e80220c0814a0a09d490c0c02201f81c207680be01d863a35284be117974a5d39c866359aaa6c69c6a0a5a75e715809a86e8dba612414b008807e02f845e1039ba21359dfd02fc07e01da18e18e8d4a07e86360ff802202f809228ba2967f38ec626589ae5e7986e0c0840e4b4407f01d863a008845e18da34236d807e4b08e8901fc3e218e86368d089fe16d834a36d8dbe6c0807681b845e052877201f8c52197933d0f8c63a35286368d08dbe36d89fe172821e2d585b60d29b021bd845e008854a01da06e12f9e860769642294814a1d8872a1dc8ef9087c022117821e27483e261e427f569a15501dc59605f818218e8a0a35284be07e86360ff8022117827e6108db607681c216e976e0818bde122a10e07aa5b204a82427bf807e1dc807616a8efa629931222d84b62eda3262f3887a2e645bb05f818218e8a0a35286360ff867641d82ae3ff918509fca0a0088636370a34209f459718e8d4a07e80221178636165825636d85ba174965611a85cd174ca0a35283fe32080a29b69215173c1fa0088bd620c83f516ec59618e802207e825636d8566611845d165c4be008859616e85c78c09b1d16ec022165863a28286363528dc2981857d165d112011457f12f9b1d09fc7fa09f454b12f802211798d662c84ee65b44bf07583da12f802268c81fa11799ca1369a8e152825509fc022117984a09f9655159c1fa008920912fc3e612f83da05981fa008840a095919215280220729aaa0f39bb610e8ae2)))) (q (q (q (ReplayFast.packedGroup 6 0x12e81f21dea32e320a82202894b24e441f3008861607a999e36684ba12881f22148a0a24ca0f615c825204880a20c4d5627bf41eb352802207a81da463803639e86160ff8a0a374a1623448c7a2fd82423d18bfe093831200241eb00d87fa366976a1f687ee3618b9639e86160ff8a0a075838a0ee8a228cba3b2233890a07a87fd0eecd9a0ff87fa1fb817e06083ba24c8f32259875e3bd8f421258d410eec0221349db50e2c1c205f818218286224f193d24f0827e4c9830219293bd0c0c1828ec890a48540d700886165508d0207681c21f68282035860a18893c621e886a4eda19a4ef40030c080010e0c022000922610494250c4c4ce1329b121059afd07ac02235e81ee12c40372898d3e114846a28283fe0ee831207a80360f241eb28283fe11483ba07a838a0b389d907ac0222898d3e114846a28283fe0ee83121ce811e18880d6122999e07a8d9a0e087e24af448b0ff8de20e0446b00886aa3d181d611a4383008873a15e882642f8e3a03287e507ac48a11483fe28281e207a81a61de8c820ab810a0e09385122c45234f8a2611a447711d838911ac18205f82ae03b8bde07b8f8d07ac0222e483fe2e5915e11483127cb81e20ab91aa03b86aa0ff8a0a0ee81ea25a932e15e94a507acd3e28983fe24b9fb655981ea06f973e09487820539fe10eec0220ee44531118e71035c02203580060758d010c4c4460c48e71111c02274743bb25b95c10c4c02209d83fe11183ba0c4999e3bd866e124431300881820c44447336866e98443f700884b90f5c02218f85ed0f2d0e60b38cad0a9c1ea09290760a98ff10eccafa481435b0088d0202b815a48b8a0a35292d210796ba5ad97990d4dd3e1049a790a2d23a2b288ba4d984e5058c0223f340f300899d21069c99020c29e140406f2079195002c02203c800a0a281e221499220589e42691808270c806e6679ade603981248b9dbe0a89c1a3ac8eba3ca87223e2a72e46284d65ed85d66dd9e129c485ea17982fe1a1853a27485ae0d683522318cf284c8b5d0eac0b211382fe9fd9f290a2c022002808266780f26b79a4604c81de78c83ce72e9dbe0a29e522d0852e0fd836b113952d0aac02203541630088162648836a2ad9e560209c320aa8f2a9a69dbd0aac02203c9ade0029a4605899223ac82a9058c02203c9ade0029a4604c81de0f59e3272e81620a29e51058c02203c9ade0f59cba02e81de78c836a2ae81627888a860029a460209c3201b882a20683aa1139e1205b95f90eac79e04c819e3b58fb67b194d90dac0220028082667837603c9ade0f49cba0f9992276f836a7948b663908aee0c388f24579f1e5ff8b3e19395fa37f8d0e78491f25ed844e3a4436b00880f26b7800a0ea9a450aacc3e706419b02e84567d94083008819a2af83ca0209cb9066c02279082aa00883b20da80f26b783da64880b20029a4604c8ad66de9e221cca6d63ab8ed211481990dac81a0da83b30089e520f699220029a4603c9ade0f19cba02084562b58abe788915a790436b008882a0aac0820f19cb9020c0220029a460f6992201680f26b780b20209b76027a3020e583de795849e1419dbe5809e4275e82aa2b88a8e14f8c2678883b219e8f3e1c7902631784f90a2c0ba115a1b1020c3c600880f26b7808278c81de648800a69182e60a59c1a3ab8a3e0819cba02e83de8869dbe1309e4249b854210e846a784408300280f221483da078400b00881d664881da78c80f26b780b2020828a0f79e42122800a0179b768c0850676f9e5675e83c61118cee0da9cb9122c02203c9ade075992202c81da78c80820f79e421cd80ea3ab8a3e0f19dbe72e867a2b8854214f9f367849d7a11ac5d6742428b00883de7908736610a0e6795920e78883c6580806676fa45a72e8ec22b8a7dd020c02203c9ade075992202c81da78c9c320189dbe9168eb23caa69a795848a127918a13583fe11a8c326dd808246a99b207c828a8b18052233a49238c448b0089dbe075992270c806203c9ade02ca45a3ac8f2a3ab8a3e9cb835e7908a360f49cba9189f36794a3c2742446b00881d66489dbe0a890fa0089dbe70c918a1358f626dd44530bf83f77848dfe57e40f300883f670c80f207299220709a4601681d29119e5211783d272e9dbe02d8ae69168eae28f845291c944a784445f00892d90fdc02203c81d291183de4b640f300881c266781d278c81ca64880f21cd83de79040f300881c266781ca07483f648680220729922070999e11180a607483f60db9e3203ca2021178e7284395b243f445f06a81b206895a657c878e0459265111c02230f40f300881d207083f66919d0a04d999e07299220168796117817a3b28eb603c844639c40f300899220a480f1117c0221b181c20748c62654999e69182e66dd849a17f444700895fa029836e074980e604804605c81a256994aa4b68dfa1d443f7008999e78c83f67888cd224c43f70089a4678c86b21e7880a55e43e31a4a2021ab8f21) (ReplayFast.packedGroup 6 0x881112ccc02248d4b2f0088f252c9c0224de4b230088fad2bec0223ee4af70088d010a6c0220a64a8b0088a8920bc02220b4af300892812bac0224e04ad300891c92afc0224c74ab70088bf52a8c02246349a300889a12a4c0223b94a8f0088f652a1c0228a64a77008a06129bc0225824a6b008916123cc02223c45db00885d9230c0222304a670088ea1298c02241a40070088005297c0225ea4a530089689293c0222a84a370089259037c0220374a2f0088f79287c0228454a1b008a43d27fc02258e499b008899927ac02259d49db0088e6d156c02215649ab008a161265c022a0b4993008a015263c0222f6498300896ad25dc02296b49730089671257c0228f149430089a0924ec0227cb491b008a3a1240c02267648fb0089cd123ac0227dc48cb00899d1231c0226eb48b30089711226c0225a4480f008968d1ffc02269047ef00898091f6c02260147cf0089cb51f1c02269347b30089cc11e3c02260747870088dc91e0c02268d477f00897f91dcc02268e47530089ad11cec02276c47230089e091c5c02264546ff0089cfd1b6c02275b46d30089e1d1aec02272b46af0089e191a7c0225fd469b0088dd11a5c02231646870088dcd19fc0226b5467b0089e2519dc02278d46670089925198c022791465f0089a49193c0226b8464b0089dc118ec02272f46370089b09187c0225c346070089c3517fc0226f045fb00899a917dc02270945ef008999d17ac02263045e7008998d174c0226ca45cf0089a05172c02275d45bf008977116ec02260a45b70089b7d16cc02262845af00898f9168c02258c459700897c915fc022609457b008963515cc02217e456700885f5154c022644454f0089e2d152c02264745430089db914ec02264a45330089cb114bc02268f45230089885144c02270a45070089919134c0226ab44cb0089ca1130c02263644bf0089db512ec0226b644b30089a9d12bc02265e44a300885fd126c02274344970089d01124c0226ac448b0089c99121c022741446b00899e110dc022744438b0089ce10dcc022639431f00898950c0c02268642a700899050a4c022694426b0089e3d094c02264b42432e1800901dc02201da3f9071dd361049a6d036c0224c58ef681840d733b9d5100dc02200d800231f80d62e480da07187fa90591be2608536442a6dd071c02228280360008c7e0368dca09a8d01036c0360008c7e46f8022036800239a81c63208839071c0360008c7e14d80a203683820358d862608a0a4858022036800239a8839040c1161ae834e07140db00d800231f898200080d61fea41600d8c7e2e58b9257780da4988435036c03603580021fea4163618c7e2828d1614d82429b740030358b9600d80023668d8603682a61fb87fa060817e0c082527ee876204881024c18051094c0360358b960008d9a36182a60c08e7a06080da1a282920758e7209480ee0dc43031a288a20c087fd0a4c7fa1fb87960a48932315831d0a4c02207584520ee838a0a4867e7c99e1a1a39dd5114c02278b9d2a1019c590eec4520e7438b04584690a9c0220ee81160e282a6036811211acdde0d393e22c6941d114cb1a0efd5860b193b50eec0220e282a6036811239c822e0e78b1a56183464ed438b036838203580023618d9a00d868a38b825239e91be0dcc3722e58b922828c728248a820ef80510a9c0222229f2e03681120a98bf23e642a7035888a03681261d887d20a9917e0fa42a72059fc639c40db035800236680360368aee990800e22b91be26085361de87028ec92de32040db03580023668036036898214984863bd428f04582c656a40db03580022e48a662978b362bd8e7a0a980da0a342a72bc9fc90a3c036035800236691be233838214d8d862e5868a282847a824805247882360a389728bc40db03583e603683fa1f487e220f82a5036c036035800236685360f983d23618a0a0368c820a9c3d239c802295e81d224c9f2d036c01a07082f20369faa0a9431300893890c0c68a07b8d7a14c400303580020ec830200883123408e5a35a43131fb87fa075876235a8e5a0a080ca21e91820b191390c0c02200083b20128026035803698683e6260852235a8c960928e5a34087fa0c4400300880d62e480361a28a0a3528dca324838a34080021fb87da1fe830206081d63e382823b187160ee83d20bc875e24c43bb0a0876224c438b00884ea44480360358b922828d4a3728c927d18b964579f922c09c39094c11e0fa40d728280d6094838a008877a66781d607081daa1ea19a3eb923e2ca918e07a9f322fd86321cd8e3e50a82fe3be438b00880362828389094c02200d8a0a094838b31f8bd9094c0220358e166678a0a39e8d3e09481da39c918e24c896a09083b223a80ca23642530089d1e39e40d70088036282a5be550a53213a403700d801603541f32598b223e141eb1dea029035c022035803607a81f27cb888220e41f300880d607a999e3618d9a2e4838200d86160ff8852)) (q (ReplayFast.packedGroup 6 0x1cc87cd008c76200882e118fd2a60cf92e118ae5b2586461344c8bae2ee93be98d81b24c98002032804a1848e71182d3be21a93c5170c912588459f1cc82e1163c1926bc45571c082e10c8c5560c843272e18325151ccd6778451f51981164cc450f000a0dd13fd40a04595b5118cb5a100a43a007803e55a421783982161a28dc5035cce629884122f080d60d443f325994f10e7cb222a887362ad421722592ea13e416b036816a0b840f729f8d69013c3b239c85aa4c980f698c839e385804e11882e2085946a258a56e5138a06258839e38582e2567903221b83f231380490fcc2e221b83f20e74217085a16d118ce7203d811e4c983b20e7804e385a63225aa2c6513824613f87e6118946913fc11e8869ac231944632818e164c985aa279804a39e894a1608cb634fa37e8e9a1ca40b8c422c48fd6a13869a84186b22dd885a51940f713f932616a8e720ec80f6046900a53a8936236846113fc5aa39c83b20b8a21a03d8206402800285b447f6b0874d118c9e604694ea00094668df877640b83ff3f59751013c87e16a8e720ec8e1639d8e7e0138cc2047a21a31982e22518b8d0fcc2c62e28176385811e8869ac20818c660b8959e85b902e51a8fd6994a415013c04e21d885e35a861256a43bf4f482c657443b327895950e7c616188811e001437b04882e10c9c61a00242571d882e1012c04a0c98e3a0459f1a0cf834e4cf90ee4a4404b38e804a095432b218a2c1095ce3a045832a4cf881a11f825606e432b38e81164cf832a095c25638e432b7c68e3a045936a0b881ba21889464ff84ea194832a953898a25e9f850cacfe23fb902a438a40e25fa4290c9d40204595ad0bec77a89882e10b3c60a0b3404b0458049096cf1e1e8858e08b416b40086b605a41bb19ca06600081ba0be81160c99f564ea858a0b88cb67fe909a3dd855a118928e55c859e096432764f867206e82fa04582e28ce81b20d3926e4a1820b3988b1a40e8ca106ec326306837a9de839e64f822e0b880022c6820a2eb832a06c81ba81280da1e8804e81ea6590cac2e20828bae000839e64f822e0a389560ca420b000839e64f822e4078caa1e881b2055820a0a3c28e4ef437b1e495cd0c9c55a19c8d560dea46a42d81b230d832623a437b35891a50cadf561e842fb19ca33a0be8cc226442fb045941e64f84fd06ec6720b58d56a08877a42d890e228889e38381ba50e88361b842e30b8832a04593e645d833e0be8ef90b8c2e20cad1760ef93550b8d1760cf82e20458efa44e885699990ee4f7818a3d590510b8c2e245d42fb045834e64f927d0b8c1165be42c339f8005098c14205192ea2cb4257045941e0d3833e4a4a0d64cf423b3308dfe2f18bca2f741f73528a9106bc7aa1cc87fd055d4c60b19351036d3ba0b193f1012c33e507404324e8b9a24c8bf22ce8111009e1ee21d887a579400338580262c3804a13a8d3e2828786000979600d40030368e1600984ea2c3804a34f88fa29d8b92000915e7e48a0a28980424449c3a38580262c3804a13a8d3e29d8b9223e80024578a0a838878648b9e3a224891223d9112147a78e39c40db0098b0e38584ea0128d3e23e8a762e48002457a0e22828a267d180da22785de38580262c3804a13a8d3e29d8b9228287867d1800232480368b9801a23e907e3df95e228740030db8376000402708e81f60098fea3308e16993998605581ad08ec1f68508157321815507dc0260aa908a195415738580263fa8cc2055a64e533962e55781f63918c420b0863e49382aa09585aa573862a1958c6a322943a08e95aa06492b23c38f167bd8fee4ab95524bb854656142570098255055c0260b88fe9009c04a2828ce23858a5200580262cf8ef6444832a39c414b5cb9c5a5ca8afd012c156052402734f837a009804a0db83fe0eca4de31fa55a143414b005826205289663308e168a342e338598a5098ce3a396801638591120aa85c20b8959647e814a51b8e7225a8122897955609894c6196a1d20be95a9052c3f2396814a0558e390fcc14a0558bda0058d3e0aa8e160fc87de4ec815656e959605283f20aa817656195960ba86a51f7e55a1889515052cbda00590ea2f680160528bda005a216385896e2fd8d06885815220a98a6330800e7c787de2688b3d278c9e24ee4bf70ff91ba2f6cfea0b081f62f69f492fbd9d610a9cc92f7d2aa9a94bdb3958fea38598a65578b0e330a64e53382c219c896e18f924e3918bda1958e9a3218c6a50e910e393946e9bf95a92f6ce463fa82c219c82aa18a910d2f3c84e44145bb599841e5b5457f0bb966a0ba9666588435b15f835a16e457f00d979a0d6857d0c6c31a3714bbf2748d8e5164b7f01d88223008c062af4b472d18b7d16dc5b610a9ba1008c02237548e300888e120ec02220e460300886012ecc02264d4bab00891d1290c0222904b9b0088f992dfc0225934b7300894191aac0221aa482300888212dbc0224e54b6300892e52cfc02296f4113) (ReplayFast.packedGroup 6 0xf7802102ec2a616c84aa07981d20c782e626580ba3a0408300f83722b48bb214880423e885b20f7802207482ae0c782e6265843a49b407b010871614e813601c807a3f08ece0b9817900fc03e2d680d20209fb1034c03e010802215e85a202b80822e980e61faa1a5020c57a168805f1f6979900fc522002842617a805e0108082008854a0f184c215e85a2074831e04c8be2199a1a2007803e034844e154816e37f85de17583960398e7a3678a0614a858609240d302e80429128f4a3b6819606782fe20699be29b408310983de17a405f0aa8251010c05e07680420028b8a03483de117a3c2020a3020ab9b1e0a68171020c00601080f20208e7d034c05e00181da02680420028b8a2e180d2218916639f80e603f8aba2ce81ba1bc8de239c40ff002845e8f08aa22ff8ab5034c05e00181c2076809a0108d4a0348d9e03f940600da1a210083761178a5a09f8d0e7cc810a39c40ff001809a0108186851833609840d3026886e1a68186281a3ce80886ea2918a4a11797fe2f4405f010800a2e2805e034869638580fe0128e7a34f886e03283a235640ff010805e03480f21a5800a39a8d4a21b869a4ec899e28180fe28b8be201588f20079b7a8f340ff8088986418801e176874623c883e23740f31a580a62b583de8f3869a34f8d4639e83f243140d300180420028b862e288620178e7e039808203481d222288822be81ba43490c20648791034c5ee00285da2ff8bea28b80562ae8aee23c9f1e00797fe29c40830f79b720d5405f010800a2b3808201785ee03f80562d9800603c8c3241f830e03440f3010805e17b800a0208b862e2886203f805623c815a03c888a04180e503fcbe22f98a2e29a8d0e39f405f010800a2e18b8a020886283983de8c0850a017800606380fe117418f868815a83980f203fce7e222818d03ccc622d08dfe159405f839850a8c083de0f180a6010800a2e18b8a02088620d88bb228680f20a7805e02d82c20389d963aba232539888a2508bfe17240832b38042020a0e602983de1428c968f3a2323088006222a68aa01845e66f922e0f58919020cd4a2b3804200280820018d9e03f80562fa8be21768a2e1d2810780081ba6c740ff17b837625c88f22d9815e056909203f40d32c083e9020c04217b800a0018d9e26a8a2e2f883ea8e08057197842618140430c28ac608c8ba2020805601083fa03480a21b59fde0b8893e0128b1a04440d32b182322e8804222580821f683fa015830a04185a68a1895a0018d9a7ef81ee16f80d287d847680ba25e23045bf23584730b58e710b4c2d20e4cf420e4430b0208ac608ca30e2a693162e88faa1f6804222583fa8398e2228d80a60f183de1a4868a325895a18385a60c281d205392410c2c1e21d0830a24a87ae1d3430b4138f2239e8e0e0c28e7108cc08201580420fe8ac61f886c61b780362e482e20e58e220f78c9611c88be08c90c60128b1a15384ef0db81e256c893111cdfde0018e7a06e8e71020c05601083fa2b18ba69718a563b88b9e1f886c61b78b52020a00222f83560f7810624e937624c843756c88450d5c00639f906603940832e987e22b18ee201583fa0208ad219983de29940830108ba61b182e21b787f21f88ac697180560fe83560f78082017806218d43570d5839676582c10d5c93a1cd8111039ce7600140572b19f621f8a43a0fe81e1010c3fa2b1804213e86f21b9801e01580a21f887f21f480ae020c2e224e80362b487363868ee2044893e2e683d21aa808206f80e60a78b7217941bf122840a23240e714085d211c8aaa18f8435020c63617f808223140430fe8ac61c780421f88faa1d29f62857a2fa880805606f85fe2b48b9a0748baa2db80b20398eae3d38f0106fcba67d88ad20448faa1c78a9606f85e607480062ea8d9a02c8b6213b95f506fcb9a0448ade2e9871e2dc840a06f8436085cd9a00141bf1028a969cc8f363e48b1e33b8389041c89a16f840a22c404322d81060fe8ac61fc80062368216010410706f8ac622d80060fe8043078a43a00d8ee239f810601041bf2b188b600186ce0fe836e0e583de39488ea0d58106078814e39f83f2413810e9da96c606f47a701492f29da44cb0a983020e284ca19287a615048eb0f783c60db800636681fe23a810e4bc81aa1b848eb7f98051236c9be26c89ce480489f242889e2cd876922dc3fa2b18faa2e89f628808b5624ea26222443fb2b187fa0fe86f62568ba62a6a30e1f6931607680060cd9e051d9c7660b848a30248df1224c8de54d463f34380050d2c9ae1a288010cdc34a9f3417305c908d097cb8a0cd825e18f44971bf872a125486f2828699218d43241247ef911922e89847db36980051dfc7ee1df873215e469f168869e1cc87d9217ca0a263485712187321bf483717789991f9c4ba1cc87510cdc3364c047df38294b91e4d57222d916e0cf93511d3c62a39c43370cd9595097c34e09746e325a8e71195c66619e8732198465313086ba))) (q (q (ReplayFast.packedGroup 6 0x18c03e00581da5e3800a010806201b8bea1ab406f019800a07081da0f48bea14c867e02d845602e406300581c2076804219e867619380b25e3864a09e800900fc016010803e01b8666126867a0188aae01681da07086760c4872a02c82e20f48b3a03a95f619289da18e804a3ab858297d406f005804201b80560dc801607681c2141831e207813a0f4819a130406f00f8016010806201b802207080721d486ae1bf881e04e83d206686b901cc016070804200883d201c84d212480de140407302c808202e872a20782e27b8807102ec53212f905a9154083115844a12240734d7811652f406f076801500fc03e181405f0768aa1016c042015801500fc04217d85ea00f8015015c1da008403f00f81da144403f01985fe1ca803e07084b100fc0b2112813a01b8ed63ad80e9005c072078805a017801600f807202084b217f813202c805602e83d21aa88c60a8843a7068eae28f8ed27cda4620678ada041860502ec05a017801600f807202084b204c80b201085f601581121cc82e29b5888a221a3363ab86aa7bfa3763b482a22938f96065405f016808218788b20158b760fb842e3d6907203488520018e163078b1202e805e2e940d30158b5a016808218788b201080220179fb1020c082015805a01080ae48b802e05680d200883ea00196d202e8a9a2e9a60a0f087da352979a11e9f567f880ee2a340d3020805602b815a48b8b5a01c805a0109fb259083d21f68d4a320a20a6b18006366a84e034a092950891e1a282be2a340d30d08596136878d02ecb5a01087ea22282e21df869e5e6883639d4083005803e01c805a2ea805602087962e986aa0a89c1a3ac8f2a9a682162d84083005803e01c805a2ea840a01086fe62280560e28aae0a89f267068a5e3ac8ab23ca8fb29a6835e1b08b6212784d612988a62dc89020938c323798ca501cc05690e801600f8042016988a074802224e83d20208b9a1aa82a202e840a06f80721bf849646b40bb17f850223140730e1840a06f86fe12580b61e78569005c04201c84ae00583d202e401701c84ae010801602ec1d2008401700f805a17e88ca02d805601c84ae90e846a01087722ab988a020865e2b9843e0eb8f3e3ca835e0c0a69a13584a61f185e6173a71299b80e636680162bd40832ac8faa3b88aee320800d01ecfaa00d8ee101cc03e02c80421dc805a17e8aae015988a84f807a1c7888a221807257d80ea2e9a37600187fe3ac8ec21978d9a3ec8f922b787c61af8c522c7407b02c8aae0b887321ff8ab20f488ca0c082a20388eae3ac8a3e3caa4629a6835e19787c61298b4e2bb907e17340730b880b206283d22ce88ca03a88ae3aba48a197405700f8042016988a00280720158022176879a1ca8fc23b0807a0f483a6232407b002879a3f08ec21ca84260f49be62314057016800a17b803e01e808210981d22be80b20f488c620b82a21ef8eae28fa4620158e420e880060da84de2904083010805a002807200f988a17e80821c781d22be80b203a9eba3ac408300f805a17e807a001882e203897217b804262281d22be80b20a880e23ac8f2a9a687c6343893e0b08e7a367883501ec0420168a2e00f800a02080731dc842617d405b01080d2214837e01c8b7601684323d6907200f83c623280b6010877201981d212b83de1ff873203a8eae0aa8a3e9188c15016c03e0f1807201683de010802201e81d21f9407b2b282e2074888a1d484ba1349f623ea915a124843e193405b00f805a01c8aca0f1804204c807a0f7802202e80fe0b8888a00182c23ea8d9a1328136042845610e849904dc7ce1ec8cee012410b04c805a6c5810903fc04201e803e01c83c6215865210e80fe042c54202c810902ec03e01083de04c807a02c805a01c83c602e82e2215865210e80fe150810b0a880e23ab8a3e3b4a4620eb819e1988ada041c81a00340ff02c87329128f4a3af80e20a8873902ec0420f7802201c888a0018ba6366a14d01ec0722b28e8e7d887da0a240730f7804200f83c60028072008800601e80ba1cc87fe07484ba04c81ae019865202d85420a880e23ab8eb228f8ea6918817a195811686883b22e1a276282887d02ec03e0f180420f7800a01c8022001807a19480b61dc86d201681d21d481320ea87221ce82a20388eae28fa7d214f85d61b6407b01e87721ae86d20b881d22219b162f88752113867a66f872101ec2e2074888a221807a0ed8fc23b080ba6f984d102ec7aa04c8a9e04583b101ec4ae1ff88ca9f58be2113865e66f878101cc3de010800a01e803e0088072020c7320b8888a8cda02e1d5825d01ec77210686fd01cc48610687fd00fc03e2b480720f184c101cc03e0dc8bb22b48042148808216b80ba14e807216ca60635782a6008854a0748ae20c79f363cf94fe8f9407314e8c2601087162a98aca1a8807207984c601e88aa1e581760888faa3bb86662d2872d02ec08216b852200f837204d83662b480421c586a201ca30202e80d3) (ReplayFast.packedGroup 6 0xa08877a23d8912243890a01a8841043c03221481d624c8a220c68c81026c04e27089b602683da5e68035026c09a04380ae00d410f02689ca00c8852013810e8d081fe5a1a29e24c410f2728032214979283980a607f84ed026c9b6270804e214814e05081e100cc852026812600580ea059803204380d700d83de1d887d21fe8ad6022923a051804e11094f62ef8d3e23681f213a80d5043c126214809a05980360f7876200c87d248e814695095e21b8810d00cc09a059803604988520f78762839804e501803231899521a6850a1284033026816600d812621483de1d8a0e602283c605181c21e9803212081f5059c09a049801603a8146214804e48b91561b3816623d8912243890a510889e01a83d22d694063e941670268852013922e45586ce352812600580ea05182da5e6864250186869508f42385a77e01280ca147886a16a40eb288868a03a41470db837600d40eb0b3860a188950e21a951502dcba2590a4c5026c04e026889286689ca27189ba1c08a22214812685e81e201287d603a8a161d7409b22481b203aa17a012404f2678a0a013885222480268669fc61c081ca03aa77e01240270b8802621c93f1013ca06282899e026816602d804e05181de07480160bb816a1a3882d05ac0020ec93c24f193528c1903641ea58e2eb8bb62ee93d24ef861206e884e058d1aa39c414702683da005842a01381660008146367a30216d99660cb82968868b461a39279051c3de02d81d2013869602683da005842a2818a0a269a20205182e20588e7227b8586012a67a20941630c581ba241892a93f41478eea3366d8404f02d8146077804d051cda602681660008a06282a2022579f622bd404f02680161078db236980b6059800228289a60518af66359c562d6a43a5909c7a1cc82e2221a3360c596521b88d1a013a3767e441470f78aca0268db236981660008a0a7d880d502dc09a059800228280b6369826a311a3e207140b7026816617683da2818a0a0268166176a202005801210a9e6a02d87621679e8902dc09a05983de176409b2818a0a269816206180b603681da05181d69d4809a24189262e2875e05a9e69051c16206180b607680022818a0a36986f679c814605a82820f7934902dca0a0618002281818e0b8a23e02d81da79c81460a0837e0f783da09998c9051d78e09a9e9625d84228f69c6902dc1860758da62828186281818e88f82e205881da02d81465929b1d02dc01649c83de0ec8b8a02d418f0618a0a0008a0607681d60638da61bd87620f78ab27d88281063c1d600581da02687620f7927205186e239c964a822409b0758016076a202026a11a49c418705880022818a0a275899e06193c24ee93c68c18b8a40b90363f5907a1ee87b630587760b88bae89993bd061c18e0588a06282899e06583b20ba8b5e1a981860b8819a56aa19a7f188861fb8e7224e83de205419b28283b200089d61dd97523f590723058bba531419728281864ec418f00581de14b418728282c602e40d793580d6012417b696988e698876216741632818a0a05881da075801605e818688083de00487621a385460b84187005868e2bc417b05881d600581da0008da65e24163045800228281624ec818605e9a6e6a181d29998cfa5c8a0fa4059a8905eca0a4ec8da605e418704581624ce8a0a4ec8002032804a39c817a3699a6e0a481de11f8a3105ec00a1a39a29058ca06058817a50f416304580022818a0a27589a6061a76206281b2063935a4fa8bba0ca8161063c1162e2818e4d8922a4fe418f2e2a30640b8fd61ed8161061c1160008a0628289d626786ee284902e3f5834e591928a2e287b61ee82e21dd866905ece72000a30640d907a40b8fd628289d60cf89ee2e287b61ee8c1e0b887762c496e614740bb04580b905dd2f21eb8d2505cc002032416f05b811621f416f50893ce0d3833e4a590c205b93f64db993e43b851a23b90d105bd3ce0cf90c20d3929605b90ee434416f4f3936e0cf90c20d3929605b82e2082a826012416f21a93ce4db833e430834e4a5800245981223a1a19222282061459415058e0d60b8413b19b848d04dc466005413391484b5042c96a0b8410733783c9040d2c6439820e54440ff4c88116513404f000804a39e80ca0018d5a16a804e12d851e277894a1a08cb23ef40ef040856d03ac0020328245039cb1a01240e3032851d037e15639c40d37e48e0e36785dd02ec33201340b701e9e8902cd8ee1058079020c7620b892fa01e8422204407b6529e6901cc0721cd8726631842264e407301b84222fa9c7101bd95a1ca9e75019c7361c9993a10598e9018c8e27a4405b1a094a1015d0c218b9325010d27a18b92f500fdd321019c61005c016010803e0f7805500fc016010803e0f4805500fc01600fa3c2016806e017801600fa3c2016806e2c880420028062019816202d872a90c879901bcab201e406317d840e1bf403f00580420158016076803e5e3800a01886662fa8505)) (q (ReplayFast.packedGroup 6 0xfc3de2a84037016803e00d83de01b803e22280621a2805a00d83da00c83c6035888a1d887d21fe803602280162e5814600080ea0718d9a07f82d239c90a682187063e88d4e3bd406f0b88062016803e00d83da005814600c809201b860201280022c683520769e8d01bc05a00f8036018838e0f180921a283da48e8b922e581460138d8636680aa02d806e1f881d22bf8ec64bc80ad02dc68a48e87fa3e381fe23382f202bdfb6234a3a902ac05a00f80360f69b1e011c1ba0114093016814200f406f0b8803205a817a2c680a6043806e0124063016803e00d83da48e80328d0a0e60f780620b8817a1f2a54204a4063016803e00d83de8b9888a022403f00f80920f7a0e60f6804e8c38a9a2b293162a1806246ca3368b9808a07480dd018c03e024804e8c38a9a2b2931683983da0f7923a018805a00680320b8888e05e409300f838e00f8aca0f783c6013923a8c38a9a4c580622e88b560f6805a006809222381d20258e7296c9ef20e4409738891d5024c00200f8aca0f78ba248e804e1a285a68c38a9a4c580623ea83da005805a00c81c636681fe00c805a000816a00681e2053805206a80ce031879239c83e27d480ae65382e1018c0968d0868a86e403f016801a00c80623858d9a02a81da07580168dd803e030809239e80b61614093885804a032993e02440c339c83a203b40b700c80aa076805a006a18e0188d9a3618a9a01396422ac8b3a3458d0a0b282ba1c689c286e892e2c288a20a180c204140ab006805a0188e168dd883a2e6a21601280ca11180931e48bba147406301680320008af60768281016c09200680320138d4a01681da5e3868638580aa01880ae20c83a21e440af2ee8bb613fa2160e880e201240ab016a2aa0138d4a5e3869a1a181da07081d6024837648e83c68f68096610834a4678ec631f87ae0348e79016c04e01680aa0a2a3e102ac04e352805a02a801648b80ae056a20a0078b5a90e809200680b65889fe2244a15603982be8eb81023378116012a7be147931a2ee96aa1079739040cd4a013a3ae337804a15f850e4c940e7005a6da0b3a58216e961e04040b7289868a26082ce15b40ab2d6a43a0dd811e39c8a2a1708a79016c03201681de0f685d9016c04e352869a48b809200c801602a805a0f183de8c080b60898bee004842a7799b8a61484ce04ba1ae25040b70138d4a1a680320248016016a3020f780aa1a1922e07480b6245868a9f384e68398bcd02dc04e17783066c7405b02a85da25c81d21778afa0c18a8a01682fe1a0845a4c98b320bb8f2d02ad23a084409300c804e8f08b669178d4a588923a02485da08481de0054093917804e3528b66588923a868815e0569fe2006815220a830e0078bd68f080327d894420b8a22600081de0d6801639a804a2c6814a107969d006c04e288801a0dd8d4a02480aa220888607782e200580b62d9962248e82120e6a60a83e878639a804a2c6969e107972902dc0aa074801a352922e288804e2138926248890a5e685de1a1a1563848e7a79b8e7102ac01a0248d4a00c804e02781ca06ca43a17685c61a6409f48b8a2246888422118bc62429621024d22e07081da15d401b013801a07081da8a78092051877a0608036233880296c820239c409300681da8a781c2288804e81b97f2024923a025805255aa1ba9248d4634f870d024c01a5fca06e07081da07580160278032013845249c80923eaa0fa2d38ac234f80b61e182e239a80e5024c1da07081d6212956a21188fe2498092272a75211b409f00c83de00d92725909fa22d58845006ca2200c804e00683e60f7803624e85ee0e081d25909fa2169a70a46a8471006c186220888607481de0b88002027811217b8af62c68a9a8c38d9a012858639c81b609f801a0289fde99a401b905801a02a824e0fa85260f0855e0c8409f06181de22182e207488820db83c61a481961f08a9a2b2818e3ea8a82027a70a821892603741970058362476868e2c683b22e282f610498921cc9a5d063c36e1f08a9a2b28faa2a0a70a249871246a874d061ca2200c882224e836e0f681861c0a1061d8808a24183e287f8ec60354187005882224e8aca05a82e22c6804a00081c639a817a1a480a61de80e905ec01605a817a10498ed05ac54e698841274a4167142a2fd03ac00205188225e481c62e48d9a39e806f0fc960d01ac01601a806e1ca9c521019d2101bd3da005406b3d78015019c3de0f680160198b2601b872a1059d2100cc06a00c8025026d4fa563406b00c885201a940603a8166868816a0268aea28b409b21481c2026416b214806a059885e00c804e043880a07ea2a9059c06a00c804e00d81665a68931059c03204380f103ac85201a940600c80ea050c3de00d40eb013885e3528686343893e100409b2ca893101acd4a026806a27089ca051803201380ea060921624c40eb0008d9a00c88525e480ea043c4fa325a0e503ac04e0d6409b026806b043801600c885203a8932) (ReplayFast.packedGroup 6 0x558b9a0f7923a09580c21fc84f201b82d6021805e39c403703c80960954013004801a05b817e06081c2075801600a811a09f805600d8006010812100dc0e600d8b2a045815649d403786880da00f4013006816e05f818205a81c2075801600a80e6046827e015809e00d8012010c87a04e4013006816e00a8016004810e04481920a88116010877a46a884100dc01600da3c25e38072013409f005801a05b802a046827e01580e62e187f61fe81760e78b6a0278116001858d05dc0ea2b580d660e8e7105ac01a05b80b2005802a09580c292d81c204880060558b7a04d415f27f8151056c13a21e82fa00141570398bba04541530fd8536185412b322812500bc02e04a414f05c80cd001c006182414b001876d051c006432411b0019131045c0064ef40fb001939903bc00649e40e70019351033c0064c940972b180ed024c16e039824101ac10a0af406709c80fa17c40539db811a01440070018116055809500cc3de0f6803201890ba03340330f783da035806600c8091019c3de0f68066095403700d806a09541432b280fd04ed57200193c504dc62e18693c504ccac603d41231de812104bc55602d884904ac1a218a41272b380d5031c0ce80880c5048c55621041131518255043d89a09541070dd8461015c01a01540430068041040c9de21640ff00688b903dc01a3b840f30069fb103bc01a2e740eb0068135039c01a11940e30068ba5037c01a9b040db0069985035c71e1bc40d31c786e9033c76a0b840cb1d682e1031c75e0b840c31b182e102fc6ce0b840bb22282e102dc8860b840b304982e102ac6ca0b840871c282e1018c9660b8404728e954900ac61a00540070458062011802a51b80060d1a6a24a8402b0068116018804600a9446402946e24d8002001816e7d684b639c813a9a1402b0118e720019956018804602a900a12d808623f896e0128116011806251b802a147800202e888284e8bae006816e34da29249a408702a800609d8046045806245e946e00a851e02ea25e7d0a02e7ed877a220808608a805210d95b223381ea54098de83f40ab80f8005018c006018808b09d808300080ca01dde6e012406339c80477d5800500ac02a0b180ba00a82c6045833245e886a27980020018e7209d801a05b80460b8a40e40b9ef695ba21a79b896208194de43da2ed011c276048896a864a1120ac94de012820684d402b00a804a00181727d585a900ac0067d58006a1d8e71009c3be04c400701d80960b1808a012802606e8006011a0d600a40470458c420209fba56e402b0b181164bb804a06e8002541909e7bd92ae56e98fe7eea712156400700a809600981ba0228062011a82a18c8005011d0723f5811603689fa0b18045018c02a41c8fd6045809603689fa00981ba0b18b06011d50a22480a900ac09600a8bae009808a0068e7e3da402b02580260228046224802a045809603682c654289fa1dd83fe427404706e81b298da82a18c8cf900ac09600981ba01d808a012800200a889206ca19a98d89ca011a09a2c4812633ea10618ca189011c116018402b025802606e808a01282c6045800201d802a01180b21a58c42541a0d608b40b3000859a30540470008b76305402b022801a39f402701d808a0128cb602582c600081160ef8e7a4258bb643790e2408907a00a80460b880260ee89523f18cf62dd859a3108695011c0960228e7a001c126001801a087402b000807602581160ef90964379022022804a0b1802a83592ee5418c427ee97a2958807d00ac00201d809604583be42590de408808a0128cb60b180f60b883ba2549ffa33d825a3028c4209b95160118e2e46f802a855408b01d8096000811602283be42590da7d781160ef801a191816d02ac7765d4408b025993e02a94ee05b809606e812602240ab02582c604592ee02a950a2ee81ba56e80b2214888a03681262ce80b686d86fa7c58fe67bd955a4ab40b71dd89f21ac930a4018fda5d440b302581ba049a77e02bc9267ff40ab85e81b9025c01a05b8e72047808b18b8015020cc4a01fc01a05b407b25b91b901dc11615887a20cc80fd01bc0a63b1807d018e76208b405f88084fa1f89f51016c76205e82e1013c082005403700584521d882e263b8406204403302c8015006c032016803601d805e01d804e00681d6005404f00c805a00d8062022809201d81c20db806e0b8804e0758b1a01e804a839869213e810e0f1817650195ed006c0320168036018808a024806e0b8801a01384162c68be20129d3227a8bd5024dd2a7a28416153408b07680770188036016803220885ee0f68016476806e0b8801a2c6804a01d8046223407739c9b1e8c0858501bc0360168032013806201b88222a8808a07081d60db923a1d8800283980f225d83c61a2a30236082626c7a1ba96c87a501bc06200d805a00681da22281de07485ee005800201d8362025868e39c83b20a3822e055a33a2e28bba0a899be657406300d805a00c803e07680bd))))) (q (q (ReplayFast.packedGroup 5 0x8813a277800203e8d62039865a00b9ff240a8fe29678116001800a185400700880320098d56289811a08f800e92d803600782de069878a7ba86b600189d208e982d00bc02204e837a0ab80ea08f823692d802e24d80b6055803900cc01a039816e04e80222ed91e600e906e2399f821cf4023008803100bc10a01c40230198052012804209b802e02381aa008896213d82b5008c066023806e06c803e2ee805e0128042016818a011826e008800201380568c1832a40c837a408806a01d408f019804a999804101ac58a5518069016df56019404b0d3802100bc01e09b802d00ac04a00a8139012c04a05c804a21d8d6239f89f62e09d9a40d907a305805a00a80cd016cbae3da883206c915204b400b0168b861898009021c01a00a816d001c006034407300180c5011c006011406f00187dd019c00627b405f0018891016c0060384057001a701014c006428404f00193ed010c006423403f001809900dc006283403300183b100ac0060388325008c0064fc40170538049004ca2694d4007006816e001888202e800221481de005802a2e1813604580e6055903a305400f0198051001c006008803200d800e2ac83de00480fe24e400f00d8022001801200f81560458866037800e69a8676104841e74c8142718403f008800600c8036006816e008800600480de00a861a00381ca0f3811e0f6867615384be14b867e14c81461448b1616484e100dc02200180122028036006809205b8b86002861a05581162199e8a7a485da2088b1a7c7882a029804a035812a4dc4037008800600483de0f9801a176816e219802a045402300883e6008801a001801200d880a1788aba035800202880a605480ea29a8d0e0864037008801a05b80120f78ab200a80da03f815a24e40231de801a05b800600480362028806280803e008802a04da4b621e805a2de8bae041403f004877a00d880626981ca21089260c59c0100dc0360f681ca2ca808e0018012047803e04c85e100fc126057403700d8ac603d801207881b2058a13900dc01207881a606c8006178803603580a2029803e84ea08639c403f00488f100dc0120788a4a2b5901a17b403321e88665424007004801a05b80b2005802a00d880a318995202a80c202fa4b600c813600f8bae2de8006911812100fc01a05b82fa05681562de4033006816e2e1882217b857212883de0598abe2df80322fc813e0529ead00dc01a05b802a04680ea1a280362d38b522d682fa) (ReplayFast.packedGroup 3 0x2801a05b802a3308016004a3064aea4b603b826e5144017008800a000811604e815649540130088b82045813a40b8fd604086b240d907a00c8026000802a0188012032876607390b5004c0222c48156303400b00880020058032009801e0038006002826e25b801219ca31d002c02200c802600b8bae001813a03b894e00da06a002403700c8672009402f007800600c8caa009401f06c8005005c02a01f400f001803202b8025002c03a05b40070018926033808239c400700880ce00c8026046800204e88760058e72001816e53ba4b6039a30640a8fe2967807a0454007)) (ReplayFast.packedGroup 1 0x218006033813a000833a02280ed001df56000c02200180320098a26000813a21d800e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z255:=zu 5 0 [4,13,21] (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z264:=zu 5 0 [1,13,21] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z660:=zu 12 1 [14,28,44] (by decide)
  have Z663:=zu 12 1 [8,28,44] (by decide)
  have Z664:=zu 12 1 [4,28,44] (by decide)
  have Z674:=zu 13 0 [12,15,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z762:=zu 14 1 [12,10,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z793:=zu 15 0 [13,31,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z802:=zl 15 0 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z900:=zu 17 0 [21,25,1] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1117:=zl 21 0 [20,23,17,29,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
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
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1552:=zu 29 1 [28,25,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2455:=zu 47 0 [39,63,15] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3141:=zu 60 1 [61,44,28] (by decide)
  have Z3147:=zu 60 1 [62,44,28] (by decide)
  have Z3150:=zu 60 1 [56,44,28] (by decide)
  have Z3151:=zu 60 1 [52,44,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3188:=zu 61 1 [60,63,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3196:=zu 61 1 [63,57,45] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3198:=zu 61 1 [63,53,45] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3200:=zu 61 1 [63,45,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3333:=m.conC 8 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3355:=zb 3 3 (by decide)
  intro h16 h22 h56 h78 h84 h87 h88 h92 h93 h96 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u72 := (R (R (R u88 (R (R (zl 23 1 [22,21,31,7,55] (by decide)) u86 86) u87 87) 88) u96 96) u120 120)
  have u29 := (R u93 (m.sepC 28 (by decide)) 93)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u8 := (R u72 (m.sepC 7 (by decide)) 72)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32428 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 41 2 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R (R Z1091 u86 86) u87 87),(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1990,(zp false [29,39] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨(R u56 Z2854 56),(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨(R u72 Z174 72),(zp true [11,37] [32] 0 1 (by decide)),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1340,(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),Z1340,Z1340⟩,⟨bk107.2.1.1.1.1,(zp false [3,24,53] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3077,(zp false [20,29,39] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨Z455,(R (R (zp true [31,47] [32] 0 1 (by decide)) u96 96) u112 112),Z455,Z455⟩,⟨(R u93 Z1518 93),(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨bk109.2.1.2.2.1,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3258,(R (zp false [27,54,63] [] 0 0 (by decide)) u92 92),Z3258,Z3258⟩⟩,⟨⟨Z750,(R (zp true [11,37,47] [] 0 0 (by decide)) u112 112),Z750,Z750⟩,⟨bk107.1.1.2.1.2.2,(zp false [17,24] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 13 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 47 5 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1162,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1162,Z1162⟩,⟨Z2044,(zp false [33,53] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨Z2946,(zp false [17,30,53] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1365,(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),Z1365,Z1365⟩,⟨bk43.2.1.2.1.1,(zp false [3,33,63] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk109.2.2.2.1.2.1,(zp false [20,53,54] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z505,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z505,Z505⟩,⟨Z1577,(zp false [3,39] [40] 0 0 (by decide)),Z1577,Z1577⟩,⟨(R u49 Z2505 49),(zp false [5,29,51] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u56 Z3275 56),(zp false [29,51,53] [] 0 0 (by decide)),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨(R u16 Z789 16),(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1864,(zp false [17,57] [40] 1 0 (by decide)),Z1864,Z1864⟩,⟨Z2681,(zp false [9,24,53] [] 0 0 (by decide)),Z2681,Z2681⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 55 4 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u93 Z1286 93),(R (zp true [14,35,47] [] 0 0 (by decide)) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u72 Z2079 72),(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2986,(zp false [17,53,57] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨(R u72 Z286 72),(zp true [14,35] [16] 1 0 (by decide)),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1417,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z1417,Z1417⟩,⟨bk45.1.2.2.1.1,(zp false [5,9,17] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3185,(zp false [24,29,63] [] 0 0 (by decide)),Z3185,Z3185⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u16 Z1628 16),(zp false [5,24] [40] 1 0 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2521 113),(zp false [5,53,57] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3317,(zp false [33,54,63] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨(R u22 Z900 22),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R u22 Z900 22),(R u22 Z900 22)⟩,⟨bk109.1.1.2.1.2,(zp false [20,39] [46] 0 1 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u56 Z2748 56),(zp false [9,30,63] [] 0 0 (by decide)),(R u56 Z2748 56),(R u56 Z2748 56)⟩,(zb 27 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 61 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1316,(R (R (zp true [22,31,41] [] 0 0 (by decide)) u87 87) u96 96),Z1316,Z1316⟩,⟨Z2199,(zp false [3,17,29] [] 0 0 (by decide)),Z2199,Z2199⟩,⟨bk107.2.2.2.2.1.2,(zp false [18,29,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨(R u93 Z1496 93),(R (zp true [31,41,61] [] 0 0 (by decide)) u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,17,54] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3205,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z3205,Z3205⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [11,25,26] [] 0 0 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1756,(zp false [6,17] [46] 0 1 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 3 5 (by decide))⟩,⟨⟨(R Z988 u87 87),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1969,(zp false [24,63] [40] 1 0 (by decide)),Z1969,Z1969⟩,⟨Z2813,(zp false [17,20,29] [] 0 0 (by decide)),Z2813,Z2813⟩,(zb 33 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 42 0 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u22 Z1103 22),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1994,(zp false [29,53] [46] 0 1 (by decide)),Z1994,Z1994⟩,⟨(R u56 (R Z2863 u24 24) 56),(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨(R u72 Z178 72),(zp true [11,62] [32] 0 1 (by decide)),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1350,(R (zp true [25,31,41] [] 0 0 (by decide)) u96 96),Z1350,Z1350⟩,⟨bk107.1.2.2.1.1,(zp false [3,29,30] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3090,(zp false [20,29,57] [] 0 0 (by decide)),Z3090,Z3090⟩⟩,⟨⟨Z475,(R (zp true [31,61] [32] 0 1 (by decide)) u96 96),Z475,Z475⟩,⟨Z1532,(R (zp true [47,59,61] [] 0 0 (by decide)) u112 112),Z1532,Z1532⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [5,24,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3263,(zp false [29,30,53] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨Z767,(R (zp true [11,47,61] [] 0 0 (by decide)) u112 112),Z767,Z767⟩,⟨bk107.1.1.2.2.2.1,(zp false [17,29] [46] 0 1 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2628,(zp false [9,17,53] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 51 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1166,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z1166,Z1166⟩,⟨Z2049,(zp false [39,53] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨Z2962,(zp false [17,33,51] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1385,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z1385,Z1385⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [20,57,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1581,(zp false [3,51] [40] 1 0 (by decide)),Z1581,Z1581⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,29,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨(R u56 Z3279 56),(zp false [29,53,54] [] 0 0 (by decide)),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87) u96 96),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1877,(zp false [18,20] [40] 1 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 20 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 57 4 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u93 Z1293 93),(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,5,53] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2990,(zp false [17,57,63] [] 0 0 (by decide)),Z2990,Z2990⟩⟩,⟨⟨Z320,(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),Z320,Z320⟩,⟨Z1425,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),Z1425,Z1425⟩,⟨(R u45 Z2312 45),(zp false [5,9,39] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3191,(zp false [24,51,53] [] 0 0 (by decide)),Z3191,Z3191⟩⟩,⟨⟨Z565,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z565,Z565⟩,⟨Z1638,(zp false [5,29] [46] 0 1 (by decide)),Z1638,Z1638⟩,⟨bk49.1.2.1.2.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3322,(zp false [39,53,54] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨(R u84 Z924 84),(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1939,(zp false [20,54] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨Z2768,(zp false [9,39,63] [] 0 0 (by decide)),Z2768,Z2768⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 62 0 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1320,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u87 87) u96 96),Z1320,Z1320⟩,⟨Z2203,(zp false [3,17,53] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨bk107.2.2.1.2.2.2,(zp false [20,24,29] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(zp true [26,61] [32] 0 1 (by decide)),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨(R u93 Z1501 93),(R (R (zp true [31,47,62] [] 0 0 (by decide)) u96 96) u112 112),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2328 109),(zp false [5,18,29] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3209,(R (zp false [27,30,63] [] 0 0 (by decide)) u92 92),Z3209,Z3209⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1771,(zp false [6,63] [46] 0 1 (by decide)),Z1771,Z1771⟩,⟨bk113.1.2.2.2.2.2,(zp false [6,29,33] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 6 0 (by decide))⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1975,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),Z1975,Z1975⟩,⟨(R (R Z2836 u87 87) u120 120),(zp false [17,20,53] [] 0 0 (by decide)),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩,(zb 37 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 44 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u22 Z1113 22),(R (R (zp true [13,47,61] [] 0 0 (by decide)) u78 78) u112 112),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2017,(zp false [29,57] [46] 0 1 (by decide)),Z2017,Z2017⟩,⟨bk49.2.2.2.1.2.2,(zp false [17,29,30] [] 0 0 (by decide)),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨(R u72 Z185 72),(R (R (zp true [13,22] [32] 0 1 (by decide)) u78 78) u87 87),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1354 u92 92),(zp true [25,35,38] [] 0 0 (by decide)),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,29,53] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R Z3101 u92 92),(zp false [20,33,51] [] 0 0 (by decide)),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z484,(zp true [35,61] [32] 0 1 (by decide)),Z484,Z484⟩,⟨(R u22 Z1536 22),(zp false [3,5] [40] 1 0 (by decide)),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3267,(zp false [29,33,53] [] 0 0 (by decide)),Z3267,Z3267⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1840,(zp false [17,39] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨Z2662,(zp false [9,20,24] [] 0 0 (by decide)),Z2662,Z2662⟩,(zb 15 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 51 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1254,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z1254,Z1254⟩,⟨Z2054,(zp false [53,57] [40] 1 0 (by decide)),Z2054,Z2054⟩,⟨Z2972,(zp false [17,39,54] [] 0 0 (by decide)),Z2972,Z2972⟩⟩,⟨⟨Z244,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),Z244,Z244⟩,⟨Z1403,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),Z1403,Z1403⟩,⟨bk107.2.1.2.1.1,(zp false [3,53,57] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3158,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z3158,Z3158⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [59,62] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1591,(zp false [3,63] [46] 0 1 (by decide)),Z1591,Z1591⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,39,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3283,(zp false [29,57,63] [] 0 0 (by decide)),Z3283,Z3283⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1886,(zp false [20,24] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [9,27,54] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 24 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 59 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1308,(R (zp true [22,25,26] [] 0 0 (by decide)) u87 87),Z1308,Z1308⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,9,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2995,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z2995,Z2995⟩⟩,⟨⟨(R u72 Z328 72),(R (R (zp true [22,47] [32] 0 1 (by decide)) u87 87) u112 112),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1434 u20 20),(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨bk109.2.1.1.1.1,(zp false [5,17,24] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3197,(zp false [24,53,63] [] 0 0 (by decide)),Z3197,Z3197⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [5,53] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.2.1.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3328,(zp false [51,53,57] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨Z954,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z954,Z954⟩,⟨Z1959,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z1959,Z1959⟩,⟨(R (R Z2783 u86 86) u120 120),(zp false [9,53,63] [] 0 0 (by decide)),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩,(zb 31 3 (by decide))⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),(zb 62 3 (by decide)),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1324,(R (R (zp true [22,38,47] [] 0 0 (by decide)) u87 87) u112 112),Z1324,Z1324⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3052,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z3052,Z3052⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u93 Z1507 93),(zp true [35,37,38] [] 0 0 (by decide)),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨bk45.2.2.1.1.2.2,(zp false [5,20,29] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3234,(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z674 16),(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1776,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z1776,Z1776⟩,⟨bk49.2.1.1.2.2.2,(zp false [6,29,54] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 9 1 (by decide))⟩,⟨⟨(R u84 Z1031 84),(R (R (zp true [13,35,47] [] 0 0 (by decide)) u78 78) u112 112),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1981,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z1981,Z1981⟩,⟨(R u56 Z2841 56),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩,(zb 38 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 47 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R (R u22 Z1121 22) u24 24),(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),(R (R u22 Z1121 22) u24 24),(R (R u22 Z1121 22) u24 24)⟩,⟨Z2022,(zp false [30,53] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,29,53] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1358,(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),Z1358,Z1358⟩,⟨Z2242,(zp false [3,30,39] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3105,(zp false [20,39,54] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z495,(zp true [37,62] [32] 0 1 (by decide)),Z495,Z495⟩,⟨(R Z1542 u29 29),(zp false [3,29] [40] 1 0 (by decide)),(R Z1542 u29 29),(R Z1542 u29 29)⟩,⟨Z2456,(R (zp false [5,27,63] [] 0 0 (by decide)) u92 92),Z2456,Z2456⟩,⟨Z3271,(zp false [29,39,53] [] 0 0 (by decide)),Z3271,Z3271⟩⟩,⟨⟨(R u16 Z781 16),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1853,(zp false [17,53] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨(R u84 Z2669 84),(zp false [9,20,63] [] 0 0 (by decide)),(R u84 Z2669 84),(R u84 Z2669 84)⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 55 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z1276 u29 29),(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R u56 Z2061 56),(zp false [54,63] [40] 1 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2979,(zp false [17,51,54] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨(R u22 Z264 22),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R Z1410 u92 92),(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2294 u112 112),(zp false [5,6,17] [] 0 0 (by decide)),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3180,(zp false [24,29,39] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u93 Z1614 93),(zp false [5,17] [46] 0 1 (by decide)),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,51,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨(R (R Z3313 u96 96) u112 112),(zp false [33,39,63] [] 0 0 (by decide)),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1890,(zp false [20,29] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨Z2731,(zp false [9,29,51] [] 0 0 (by decide)),Z2731,Z2731⟩,(zb 25 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 59 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1312,(R (R (zp true [22,26,47] [] 0 0 (by decide)) u87 87) u112 112),Z1312,Z1312⟩,⟨Z2177,(zp false [3,9,63] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨bk43.2.2.2.2.1.2,(zp false [18,29,39] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u72 Z335 72),(R (zp true [25,31] [16] 1 0 (by decide)) u96 96),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1439 u20 20),(R (zp true [31,38,61] [] 0 0 (by decide)) u96 96),(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨bk109.2.1.1.2.2.2,(zp false [5,17,33] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3201,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z3201,Z3201⟩⟩,⟨⟨(R Z613 u80 80),(zp true [11,14,61] [] 0 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1731,(zp false [5,57] [40] 1 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.2.2.1.1,(zp false [6,20,29] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3352,(zp false [53,54,63] [] 0 0 (by decide)),Z3352,Z3352⟩⟩,⟨⟨(R Z960 u20 20),(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1965,(zp false [24,53] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨(R u56 Z2795 56),(zp false [17,18,57] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩,(zb 33 1 (by decide))⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1330,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u87 87) u112 112),Z1330,Z1330⟩,⟨(R u43 Z2225 43),(zp false [3,20,51] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3070,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z3070,Z3070⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u93 Z1514 93),(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨bk45.2.1.2.1.2.2,(zp false [5,20,53] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3241,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z3241,Z3241⟩⟩,⟨⟨Z688,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z688,Z688⟩,⟨Z1781,(zp false [9,63] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨bk113.2.1.2.2.1,(zp false [6,39,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 13 0 (by decide))⟩,⟨⟨(R u22 Z1045 22),(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u112 112),(R u22 Z1045 22),(R u22 Z1045 22)⟩,⟨Z1986,(zp false [29,30] [46] 0 1 (by decide)),Z1986,Z1986⟩,⟨(R u56 Z2846 56),(zp false [17,24,39] [] 0 0 (by decide)),(R u56 Z2846 56),(R u56 Z2846 56)⟩,(zb 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 41 3 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u22 Z1100 22),(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1991,(zp false [29,51] [40] 1 0 (by decide)),Z1991,Z1991⟩,⟨(R u56 Z2857 56),(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨(R u84 Z175 84),(R (zp true [11,47] [16] 1 0 (by decide)) u112 112),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1341,(zp true [25,26,59] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3078,(zp false [20,29,51] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨Z459,(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),Z459,Z459⟩,⟨Z1519,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),Z1519,Z1519⟩,⟨bk109.2.1.2.2.2.1,(zp false [5,24,29] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3260,(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),Z3260,Z3260⟩⟩,⟨⟨Z761,(R (zp true [11,38,47] [] 0 0 (by decide)) u112 112),Z761,Z761⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 48 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1163,(R (zp true [14,25,31] [] 0 0 (by decide)) u96 96),Z1163,Z1163⟩,⟨Z2046,(zp false [33,63] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨Z2950,(zp false [17,30,57] [] 0 0 (by decide)),Z2950,Z2950⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1368,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),Z1368,Z1368⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk109.2.2.2.1.1,(zp false [20,53,57] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R Z506 u78 78),(R (zp true [47,59] [16] 1 0 (by decide)) u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1578,(zp false [3,39] [40] 1 0 (by decide)),Z1578,Z1578⟩,⟨bk113.1.1.1.2.1,(zp false [5,29,53] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3276,(zp false [29,51,54] [] 0 0 (by decide)),Z3276,Z3276⟩⟩,⟨⟨(R u16 Z790 16),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1866,(zp false [17,57] [46] 0 1 (by decide)),Z1866,Z1866⟩,⟨bk49.2.1.2.2.2.2,(zp false [9,24,57] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 57 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u93 Z1287 93),(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u72 Z2082 72),(zp false [3,5,29] [] 0 0 (by decide)),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2987,(zp false [17,53,63] [] 0 0 (by decide)),Z2987,Z2987⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (zp true [14,47] [16] 0 0 (by decide)) u112 112),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1419,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u96 96) u112 112),Z1419,Z1419⟩,⟨bk45.1.2.2.1.2.1,(zp false [5,9,24] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3186,(zp false [24,33,53] [] 0 0 (by decide)),Z3186,Z3186⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u16 Z1631 16),(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2522,(zp false [5,53,63] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3318,(zp false [33,57,63] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨(R u22 Z901 22),(R (zp true [13,25,38] [] 0 0 (by decide)) u78 78),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨bk109.1.1.2.2.2.2,(zp false [20,51] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u56 (R u22 Z2749 22) 56),(zp false [9,33,54] [] 0 0 (by decide)),(R u56 (R u22 Z2749 22) 56),(R u56 (R u22 Z2749 22) 56)⟩,(zb 27 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(m.conC 7 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1317,(R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u87 87) u96 96) u112 112),Z1317,Z1317⟩,⟨Z2200,(zp false [3,17,33] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨bk107.2.2.2.1.2.2,(zp false [18,29,63] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R u72 Z383 72),(zp true [26,37] [32] 0 1 (by decide)),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u93 Z1497 93),(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨bk109.1.2.1.2.1,(zp false [5,17,57] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3206,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z3206,Z3206⟩⟩,⟨⟨Z618,(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),Z618,Z618⟩,⟨Z1768,(zp false [6,20] [40] 1 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.2.2.2.1,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 5 1 (by decide))⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96) u112 112),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1970,(zp false [24,63] [46] 0 1 (by decide)),Z1970,Z1970⟩,⟨Z2827,(zp false [17,20,30] [] 0 0 (by decide)),Z2827,Z2827⟩,(zb 35 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 42 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1104 22),(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1995,(zp false [29,54] [40] 1 0 (by decide)),Z1995,Z1995⟩,⟨(R u56 (R Z2864 u24 24) 56),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R u56 (R Z2864 u24 24) 56),(R u56 (R Z2864 u24 24) 56)⟩⟩,⟨⟨(R u84 (R u72 Z179 72) 84),(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨Z1351,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1351,Z1351⟩,⟨bk107.2.1.1.1.2.2,(zp false [3,29,33] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3095,(zp false [20,29,63] [] 0 0 (by decide)),Z3095,Z3095⟩⟩,⟨⟨Z478,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),Z478,Z478⟩,⟨(R u22 Z1533 22),(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [5,24,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3264,(zp false [29,30,63] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨bk107.1.2.1.1.1,(zp false [17,30] [40] 1 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R u56 Z2640 56),(zp false [9,17,57] [] 0 0 (by decide)),(R u56 Z2640 56),(R u56 Z2640 56)⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 51 1 (by decide)),Z35,Z35⟩,⟨Z1167,(zp true [14,26,59] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z2050,(zp false [39,54] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨Z2965,(zp false [17,33,63] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [13,47] [16] 1 0 (by decide)) u78 78) u112 112),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1397,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1397,Z1397⟩,⟨bk43.2.2.1.1.1,(zp false [3,39,63] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [47,62] [16] 0 0 (by decide)) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1582,(zp false [3,53] [40] 1 0 (by decide)),Z1582,Z1582⟩,⟨bk113.1.1.1.1.2.1,(zp false [5,30,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3280,(zp false [29,53,57] [] 0 0 (by decide)),Z3280,Z3280⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1879,(zp false [18,29] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(m.conC 2 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u93 Z1299 93),(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,6,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2991,(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),Z2991,Z2991⟩⟩,⟨⟨(R Z321 u8 8),(R (R (zp true [22,31] [32] 0 1 (by decide)) u87 87) u96 96),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1426,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u112 112),Z1426,Z1426⟩,⟨bk109.1.2.2.2.2.2,(zp false [5,9,57] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3193,(zp false [24,51,57] [] 0 0 (by decide)),Z3193,Z3193⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u16 Z1641 16),(zp false [5,33] [40] 1 0 (by decide)),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk49.1.2.1.2.1,(zp false [6,17,24] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3324,(zp false [39,53,63] [] 0 0 (by decide)),Z3324,Z3324⟩⟩,⟨⟨(R Z934 u86 86),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1943,(zp false [20,57] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨Z2777,(zp false [9,51,53] [] 0 0 (by decide)),Z2777,Z2777⟩,(zb 31 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 6 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1321,(R (R (zp true [22,35,47] [] 0 0 (by decide)) u87 87) u112 112),Z1321,Z1321⟩,⟨Z2204,(zp false [3,17,63] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨bk107.2.2.2.2.2.2,(zp false [20,24,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨(R u93 Z1503 93),(R (zp true [31,59,61] [] 0 0 (by decide)) u96 96),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨Z2329,(zp false [5,18,39] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3210,(R (zp false [27,33,39] [] 0 0 (by decide)) u92 92),Z3210,Z3210⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (zp true [11,26,47] [] 0 0 (by decide)) u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1772,(zp false [9,17] [40] 1 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.2.1.2.1,(zp false [6,29,39] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 6 2 (by decide))⟩,⟨⟨(R u84 Z1025 84),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1976,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),Z1976,Z1976⟩,⟨(R (R Z2837 u87 87) u120 120),(zp false [17,20,54] [] 0 0 (by decide)),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩,(zb 37 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(m.conC 4 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u22 Z1114 22),(R (R (zp true [13,47,62] [] 0 0 (by decide)) u78 78) u112 112),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2018,(zp false [29,63] [40] 1 0 (by decide)),Z2018,Z2018⟩,⟨bk49.2.2.2.1.1,(zp false [17,29,33] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u84 (R u72 Z186 72) 84),(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨(R Z1355 u92 92),(R (zp true [25,35,47] [] 0 0 (by decide)) u112 112),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,29,54] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R Z3102 u92 92),(zp false [20,33,53] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z485,(R (zp true [37,47] [16] 1 0 (by decide)) u112 112),Z485,Z485⟩,⟨(R u22 Z1537 22),(zp false [3,17] [40] 1 0 (by decide)),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3268,(zp false [29,33,54] [] 0 0 (by decide)),Z3268,Z3268⟩⟩,⟨⟨Z776,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),Z776,Z776⟩,⟨Z1849,(zp false [17,39] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨(R u84 Z2663 84),(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),(R u84 Z2663 84),(R u84 Z2663 84)⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 54 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1257,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1257,Z1257⟩,⟨(R u56 Z2055 56),(zp false [53,57] [46] 0 1 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2973,(zp false [17,39,57] [] 0 0 (by decide)),Z2973,Z2973⟩⟩,⟨⟨Z247,(R (zp true [13,61] [16] 1 0 (by decide)) u78 78),Z247,Z247⟩,⟨(R Z1407 u92 92),(zp true [26,38,59] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk107.2.1.1.2.2.2,(zp false [3,53,63] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3171,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z3171,Z3171⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [61,62] [32] 0 1 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1592,(zp false [5,9] [40] 1 0 (by decide)),Z1592,Z1592⟩,⟨bk113.1.1.2.1.1,(zp false [5,39,53] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨(R u56 Z3284 56),(zp false [30,57,63] [] 0 0 (by decide)),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87) u112 112),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1887,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z1887,Z1887⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 24 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 8 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1309,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u87 87) u96 96),Z1309,Z1309⟩,⟨Z2155,(zp false [3,9,39] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z2996,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z2996,Z2996⟩⟩,⟨⟨(R u72 Z330 72),(R (zp true [22,61] [16] 1 0 (by decide)) u87 87),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R Z1435 u20 20),(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨bk109.1.2.2.1.2,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3198,(zp false [24,54,57] [] 0 0 (by decide)),Z3198,Z3198⟩⟩,⟨⟨Z593,(zp true [11,14,37] [] 0 0 (by decide)),Z593,Z593⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [5,53] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.2.2.2,(zp false [6,17,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3333,(zp false [51,53,63] [] 0 0 (by decide)),Z3333,Z3333⟩⟩,⟨⟨(R Z957 u20 20),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1961,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),Z1961,Z1961⟩,⟨(R (R Z2784 u86 86) u120 120),(zp false [9,57,63] [] 0 0 (by decide)),(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩,(zb 31 5 (by decide))⟩⟩,⟨⟨⟨(R Z163 u8 8),(zb 62 4 (by decide)),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1325,(R (R (zp true [22,41,47] [] 0 0 (by decide)) u87 87) u112 112),Z1325,Z1325⟩,⟨bk43.2.1.1.1.1,(zp false [3,20,29] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3063,(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),Z3063,Z3063⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u93 Z1509 93),(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨bk45.2.1.2.2.2.2,(zp false [5,20,30] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3235,(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),Z3235,Z3235⟩⟩,⟨⟨(R u16 Z682 16),(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1778,(zp false [9,29] [40] 1 0 (by decide)),Z1778,Z1778⟩,⟨bk49.2.1.1.1.2.1,(zp false [6,29,63] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 9 3 (by decide))⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1982,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),Z1982,Z1982⟩,⟨(R u56 Z2842 56),(zp false [17,24,29] [] 0 0 (by decide)),(R u56 Z2842 56),(R u56 Z2842 56)⟩,(zb 38 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 47 3 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1159,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1159,Z1159⟩,⟨Z2032,(zp false [30,63] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,29,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R Z1359 u92 92),(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨bk45.2.2.2.2.1.1,(zp false [20,39,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨Z499,(R (zp true [38,47] [16] 1 0 (by decide)) u112 112),Z499,Z499⟩,⟨(R u93 Z1552 93),(zp false [3,29] [46] 0 1 (by decide)),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨bk49.1.1.1.1.2.2,(zp false [5,29,30] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R u56 Z3272 56),(zp false [29,39,54] [] 0 0 (by decide)),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1856,(zp false [17,53] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨(R u84 Z2670 84),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R u84 Z2670 84),(R u84 Z2670 84)⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 55 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1278,(R (zp true [14,31,61] [] 0 0 (by decide)) u96 96),Z1278,Z1278⟩,⟨(R u56 Z2063 56),(zp false [54,63] [46] 0 1 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2983,(zp false [17,51,57] [] 0 0 (by decide)),Z2983,Z2983⟩⟩,⟨⟨(R u22 Z267 22),(zp true [14,25] [16] 1 0 (by decide)),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1411 u92 92),(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk45.1.2.2.2.2.1,(zp false [5,6,20] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3181,(zp false [24,29,51] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1617,(zp false [5,18] [40] 1 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,51,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(zp false [33,51,53] [] 0 0 (by decide)),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨bk45.1.1.2.2.1,(zp false [20,30] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2734,(zp false [9,29,53] [] 0 0 (by decide)),Z2734,Z2734⟩,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1313,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u87 87) u96 96),Z1313,Z1313⟩,⟨Z2178,(zp false [3,17,20] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨bk43.2.2.2.1.2.1,(zp false [18,29,51] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z341,(R (zp true [25,31] [32] 0 1 (by decide)) u96 96),Z341,Z341⟩,⟨(R u93 Z1493 93),(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨bk109.2.1.1.1.2,(zp false [5,17,39] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3202,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z3202,Z3202⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [11,22,26] [] 0 0 (by decide)) u87 87),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1742,(zp false [5,63] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.2.2.1.2.1,(zp false [6,20,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3353,(zp false [53,57,63] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨(R u84 Z970 84),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1966,(zp false [24,53] [46] 0 1 (by decide)),Z1966,Z1966⟩,⟨(R u56 Z2796 56),(zp false [17,18,63] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩,(zb 33 2 (by decide))⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u20 20),(zp true [11,26] [32] 0 1 (by decide)),(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1333,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u87 87) u112 112),Z1333,Z1333⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,20,53] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3073,(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),Z3073,Z3073⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(R (R (zp true [31,47] [16] 0 0 (by decide)) u96 96) u112 112),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨(R u93 Z1515 93),(R (zp true [37,47,61] [] 0 0 (by decide)) u112 112),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨bk45.2.1.2.1.2.1,(zp false [5,20,54] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3242,(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),Z3242,Z3242⟩⟩,⟨⟨Z696,(R (zp true [11,31,61] [] 0 0 (by decide)) u96 96),Z696,Z696⟩,⟨Z1782,(zp false [17,20] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨bk113.2.1.2.1.2.1,(zp false [6,39,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 13 1 (by decide))⟩,⟨⟨(R u22 Z1046 22),(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),(R u22 Z1046 22),(R u22 Z1046 22)⟩,⟨Z1987,(zp false [29,33] [40] 1 0 (by decide)),Z1987,Z1987⟩,⟨(R u56 Z2848 56),(zp false [17,24,53] [] 0 0 (by decide)),(R u56 Z2848 56),(R u56 Z2848 56)⟩,(zb 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 41 4 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u22 Z1101 22),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1992,(zp false [29,51] [46] 0 1 (by decide)),Z1992,Z1992⟩,⟨(R u56 Z2861 56),(R (zp false [17,27,33] [] 0 0 (by decide)) u92 92),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z176,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),Z176,Z176⟩,⟨Z1342,(R (zp true [25,31,35] [] 0 0 (by decide)) u96 96),Z1342,Z1342⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3083,(zp false [20,29,53] [] 0 0 (by decide)),Z3083,Z3083⟩⟩,⟨⟨Z471,(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),Z471,Z471⟩,⟨(R u22 Z1530 22),(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨bk109.2.1.2.1.2,(zp false [5,24,39] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3261,(zp false [29,30,33] [] 0 0 (by decide)),Z3261,Z3261⟩⟩,⟨⟨Z762,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z762,Z762⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.1.2.1,(zp false [9,17,29] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 48 4 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1164,(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),Z1164,Z1164⟩,⟨Z2047,(zp false [39,51] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨Z2958,(zp false [17,30,63] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1369,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),Z1369,Z1369⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u109 (R u93 Z3141 93) 109),(zp false [20,53,63] [] 0 0 (by decide)),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1579,(zp false [3,39] [46] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,29,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3277,(zp false [29,51,57] [] 0 0 (by decide)),Z3277,Z3277⟩⟩,⟨⟨(R u16 Z793 16),(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u87 87),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1875,(zp false [17,63] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨bk49.2.2.1.2.1,(zp false [9,24,63] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 18 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 57 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1290,(zp true [14,37,61] [] 0 0 (by decide)),Z1290,Z1290⟩,⟨(R u72 Z2088 72),(zp false [3,5,33] [] 0 0 (by decide)),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2988,(zp false [17,54,57] [] 0 0 (by decide)),Z2988,Z2988⟩⟩,⟨⟨Z300,(R (zp true [14,47] [16] 1 0 (by decide)) u112 112),Z300,Z300⟩,⟨Z1420,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z1420,Z1420⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3188,(zp false [24,39,53] [] 0 0 (by decide)),Z3188,Z3188⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u16 Z1635 16),(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨bk49.1.2.1.2.2.2,(zp false [5,54,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3319,(zp false [39,51,53] [] 0 0 (by decide)),Z3319,Z3319⟩⟩,⟨⟨(R Z907 u20 20),(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨bk109.1.1.2.2.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u56 (R u22 Z2750 22) 56),(zp false [9,39,53] [] 0 0 (by decide)),(R u56 (R u22 Z2750 22) 56),(R u56 (R u22 Z2750 22) 56)⟩,(zb 27 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 61 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1318,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u87 87) u96 96),Z1318,Z1318⟩,⟨Z2201,(zp false [3,17,39] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨bk107.2.2.2.1.2.1,(zp false [18,39,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R (zp true [26,47] [16] 1 0 (by decide)) u112 112),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨(R u93 Z1498 93),(R (R (zp true [31,47,59] [] 0 0 (by decide)) u96 96) u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨bk109.1.2.1.1.2,(zp false [5,17,63] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3207,(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),Z3207,Z3207⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1769,(zp false [6,29] [40] 1 0 (by decide)),Z1769,Z1769⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [6,27,57] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 5 2 (by decide))⟩,⟨⟨(R u84 Z1019 84),(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1972,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),Z1972,Z1972⟩,⟨Z2830,(zp false [17,20,39] [] 0 0 (by decide)),Z2830,Z2830⟩,(zb 35 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 42 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u22 Z1105 22),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1996,(zp false [29,54] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨(R u56 (R Z2865 u24 24) 56),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R u56 (R Z2865 u24 24) 56),(R u56 (R Z2865 u24 24) 56)⟩⟩,⟨⟨(R u84 Z181 84),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1352,(R (zp true [25,31,59] [] 0 0 (by decide)) u96 96),Z1352,Z1352⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,29,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3099,(zp false [20,30,53] [] 0 0 (by decide)),Z3099,Z3099⟩⟩,⟨⟨Z480,(zp true [35,41] [32] 0 1 (by decide)),Z480,Z480⟩,⟨(R u22 Z1534 22),(R (zp true [47,61,62] [] 0 0 (by decide)) u112 112),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3265,(zp false [29,33,39] [] 0 0 (by decide)),Z3265,Z3265⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1833,(zp false [17,30] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨(R u56 Z2645 56),(zp false [9,17,63] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 51 3 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1168,(zp true [14,26,62] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z2051,(zp false [39,63] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨Z2968,(zp false [17,39,51] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [13,47] [32] 0 1 (by decide)) u78 78) u112 112),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1398,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z1398,Z1398⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (zp false [24,27,33] [] 0 0 (by decide)) u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z512,(R (zp true [47,62] [16] 1 0 (by decide)) u112 112),Z512,Z512⟩,⟨Z1589,(zp false [3,53] [46] 0 1 (by decide)),Z1589,Z1589⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,33,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨(R u56 Z3281 56),(zp false [29,53,63] [] 0 0 (by decide)),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1884,(zp false [18,39] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨bk113.2.2.1.1.1,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 21 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 59 0 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1304,(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),Z1304,Z1304⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,6,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2993,(zp false [18,20,29] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨(R Z322 u8 8),(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1429,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),Z1429,Z1429⟩,⟨bk109.1.2.2.2.2.1,(zp false [5,9,63] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3195,(zp false [24,51,63] [] 0 0 (by decide)),Z3195,Z3195⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u16 Z1644 16),(zp false [5,39] [40] 1 0 (by decide)),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk49.1.2.2.2.1,(R (zp false [6,17,27] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3325,(zp false [39,54,63] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨Z936,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),Z936,Z936⟩,⟨Z1955,(zp false [20,63] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨(R Z2781 u120 120),(zp false [9,51,54] [] 0 0 (by decide)),(R Z2781 u120 120),(R Z2781 u120 120)⟩,(zb 31 1 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 62 1 (by decide)),Z139,Z139⟩,⟨Z1322,(R (R (zp true [22,37,47] [] 0 0 (by decide)) u87 87) u112 112),Z1322,Z1322⟩,⟨Z2205,(zp false [3,18,29] [] 0 0 (by decide)),Z2205,Z2205⟩,⟨bk107.2.2.2.2.2.1,(zp false [20,24,57] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨(R u93 Z1504 93),(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨bk45.2.2.1.1.2.1,(zp false [5,20,24] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3211,(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(zp true [11,26,59] [] 0 0 (by decide)),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1774,(zp false [9,18] [40] 1 0 (by decide)),Z1774,Z1774⟩,⟨Z2575,(zp false [6,29,51] [] 0 0 (by decide)),Z2575,Z2575⟩,(zb 6 4 (by decide))⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1979,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z1979,Z1979⟩,⟨(R (R Z2838 u87 87) u120 120),(zp false [17,20,57] [] 0 0 (by decide)),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩,(zb 37 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 47 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u22 Z1115 22),(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2020,(zp false [29,63] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨bk113.2.2.2.1.2.2,(zp false [17,29,39] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u84 Z187 84),(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1356 u92 92),(zp true [25,35,59] [] 0 0 (by decide)),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,29,57] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R Z3103 u92 92),(zp false [20,39,51] [] 0 0 (by decide)),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z488,(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),Z488,Z488⟩,⟨Z1538,(zp false [3,17] [46] 0 1 (by decide)),Z1538,Z1538⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R u56 Z3269 56),(zp false [29,33,63] [] 0 0 (by decide)),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨(R u16 Z778 16),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1850,(zp false [17,51] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨(R u84 Z2664 84),(zp false [9,20,29] [] 0 0 (by decide)),(R u84 Z2664 84),(R u84 Z2664 84)⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(m.conC 3 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1258,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1258,Z1258⟩,⟨(R u56 Z2057 56),(zp false [53,63] [40] 1 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2976,(zp false [17,39,63] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨(R u22 Z255 22),(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R Z1408 u92 92),(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,54,63] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3176,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),Z3176,Z3176⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u93 Z1610 93),(zp false [5,9] [46] 0 1 (by decide)),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨bk113.1.2.1.1.1,(zp false [5,39,54] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3291,(zp false [33,39,53] [] 0 0 (by decide)),Z3291,Z3291⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1888,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),Z1888,Z1888⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 25 1 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 59 3 (by decide)),Z87,Z87⟩,⟨Z1310,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u87 87) u112 112),Z1310,Z1310⟩,⟨Z2175,(zp false [3,9,53] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2997,(zp false [18,29,30] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨(R u72 Z331 72),(R (zp true [22,61] [32] 0 1 (by decide)) u87 87),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1437 u20 20),(R (R (zp true [31,38,47] [] 0 0 (by decide)) u96 96) u112 112),(R Z1437 u20 20),(R Z1437 u20 20)⟩,⟨bk109.2.1.1.2.2.1,(zp false [5,17,29] [] 0 0 (by decide)),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,⟨Z3199,(zp false [24,57,63] [] 0 0 (by decide)),Z3199,Z3199⟩⟩,⟨⟨Z606,(zp true [11,14,38] [] 0 0 (by decide)),Z606,Z606⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp false [5,54] [40] 1 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.2.2.2.1,(zp false [6,17,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3337,(zp false [51,54,63] [] 0 0 (by decide)),Z3337,Z3337⟩⟩,⟨⟨(R Z958 u20 20),(R (R (zp true [13,26,47] [] 0 0 (by decide)) u78 78) u112 112),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1962,(zp false [24,29] [46] 0 1 (by decide)),Z1962,Z1962⟩,⟨(R (R Z2786 u86 86) u120 120),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(zb 62 5 (by decide)),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1326,(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),Z1326,Z1326⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,20,33] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3065,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z3065,Z3065⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u93 Z1510 93),(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨bk45.2.1.2.2.1,(zp false [5,20,39] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3236,(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),Z3236,Z3236⟩⟩,⟨⟨(R u16 Z683 16),(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1779,(zp false [9,53] [40] 1 0 (by decide)),Z1779,Z1779⟩,⟨bk49.2.1.1.1.1,(zp false [6,33,39] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 9 4 (by decide))⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1983,(R (zp false [27,63] [40] 1 0 (by decide)) u92 92),Z1983,Z1983⟩,⟨(R u56 Z2843 56),(zp false [17,24,30] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩,(zb 38 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 47 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1160,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1160,Z1160⟩,⟨Z2038,(zp false [33,39] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,29,57] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [13,35] [16] 1 0 (by decide)) u78 78),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1360,(R (zp true [25,47,59] [] 0 0 (by decide)) u112 112),Z1360,Z1360⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,33,53] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk45.2.2.2.2.2.1,(zp false [20,51,53] [] 0 0 (by decide)),bk45.2.2.2.2.2.1,bk45.2.2.2.2.2.1⟩⟩,⟨⟨Z500,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z500,Z500⟩,⟨(R (R (R Z1571 u78 78) u86 86) u96 96),(zp false [3,30] [40] 1 0 (by decide)),(R (R (R Z1571 u78 78) u86 86) u96 96),(R (R (R Z1571 u78 78) u86 86) u96 96)⟩,⟨bk49.1.1.2.1.2.2,(zp false [5,29,33] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨(R u56 Z3273 56),(zp false [29,39,57] [] 0 0 (by decide)),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨(R u16 Z784 16),(R (R (zp true [13,14,47] [] 0 0 (by decide)) u78 78) u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1858,(zp false [17,54] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨(R u84 Z2674 84),(zp false [9,24,29] [] 0 0 (by decide)),(R u84 Z2674 84),(R u84 Z2674 84)⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 55 3 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u93 Z1281 93),(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 Z2066 56),(zp false [57,63] [40] 1 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2984,(zp false [17,51,63] [] 0 0 (by decide)),Z2984,Z2984⟩⟩,⟨⟨(R Z269 u8 8),(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1414,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z1414,Z1414⟩,⟨bk45.1.2.2.2.1,(zp false [5,6,29] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3182,(zp false [24,29,53] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R (R Z1623 u87 87) u96 96),(zp false [5,20] [40] 1 0 (by decide)),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨bk113.1.2.1.1.2.1,(zp false [5,51,63] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(zp false [33,53,57] [] 0 0 (by decide)),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u96 96),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨bk109.1.1.2.1.1,(zp false [20,33] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u56 Z2736 56),(zp false [9,29,57] [] 0 0 (by decide)),(R u56 Z2736 56),(R u56 Z2736 56)⟩,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1314,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u87 87) u96 96),Z1314,Z1314⟩,⟨Z2180,(zp false [3,17,24] [] 0 0 (by decide)),Z2180,Z2180⟩,⟨bk43.2.2.2.2.2.1,(zp false [18,29,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z344,(R (zp true [25,47] [16] 1 0 (by decide)) u112 112),Z344,Z344⟩,⟨(R u93 Z1494 93),(R (R (zp true [31,41,47] [] 0 0 (by decide)) u96 96) u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨bk109.1.2.1.2.2.2,(zp false [5,17,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3203,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z3203,Z3203⟩⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [11,22,31] [] 0 0 (by decide)) u87 87) u96 96),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1754,(zp false [5,63] [46] 0 1 (by decide)),Z1754,Z1754⟩,⟨bk113.1.2.1.2.2.2,(zp false [6,20,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3355,(zp false [54,57,63] [] 0 0 (by decide)),Z3355,Z3355⟩⟩,⟨⟨(R u84 Z971 84),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1967,(zp false [24,57] [40] 1 0 (by decide)),Z1967,Z1967⟩,⟨(R u56 Z2797 56),(zp false [17,20,24] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩,(zb 33 3 (by decide))⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1338,(R (zp true [25,26,31] [] 0 0 (by decide)) u96 96),Z1338,Z1338⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,24,29] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3074,(zp false [20,29,30] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (zp true [31,47] [16] 1 0 (by decide)) u96 96) u112 112),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u93 Z1516 93),(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨bk45.2.1.2.1.1,(zp false [5,20,57] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3244,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z3244,Z3244⟩⟩,⟨⟨Z724,(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),Z724,Z724⟩,⟨Z1784,(zp false [17,20] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨bk113.2.1.1.2.2.1,(zp false [6,54,63] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 13 2 (by decide))⟩,⟨⟨(R Z1068 u29 29),(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1988,(zp false [29,33] [46] 0 1 (by decide)),Z1988,Z1988⟩,⟨(R u56 Z2851 56),(zp false [17,24,57] [] 0 0 (by decide)),(R u56 Z2851 56),(R u56 Z2851 56)⟩,(zb 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 41 5 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u22 Z1102 22),(R (R (zp true [13,41,47] [] 0 0 (by decide)) u78 78) u112 112),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1993,(zp false [29,53] [40] 1 0 (by decide)),Z1993,Z1993⟩,⟨(R u56 (R Z2862 u24 24) 56),(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),(R u56 (R Z2862 u24 24) 56),(R u56 (R Z2862 u24 24) 56)⟩⟩,⟨⟨(R u84 Z177 84),(zp true [11,61] [32] 0 1 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1343,(R (zp true [25,31,38] [] 0 0 (by decide)) u96 96),Z1343,Z1343⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3089,(zp false [20,29,54] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨Z472,(R (zp true [31,61] [16] 1 0 (by decide)) u96 96),Z472,Z472⟩,⟨Z1531,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),Z1531,Z1531⟩,⟨(R (R Z2381 u78 78) u112 112),(zp false [5,24,53] [] 0 0 (by decide)),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3262,(zp false [29,30,51] [] 0 0 (by decide)),Z3262,Z3262⟩⟩,⟨⟨Z764,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),Z764,Z764⟩,⟨bk107.1.1.2.2.2.2,(zp false [17,29] [40] 1 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2626,(zp false [9,17,39] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 48 5 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1165,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1165,Z1165⟩,⟨Z2048,(zp false [39,53] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨Z2959,(zp false [17,33,39] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1383,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z1383,Z1383⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,39,54] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk109.2.2.2.2.2.2,(zp false [20,54,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [47,61] [16] 1 0 (by decide)) u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1580,(zp false [3,39] [46] 0 1 (by decide)),Z1580,Z1580⟩,⟨bk113.1.1.1.2.2.2,(zp false [5,29,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨(R u56 Z3278 56),(zp false [29,51,63] [] 0 0 (by decide)),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨(R u16 Z796 16),(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1876,(zp false [17,63] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨bk113.2.2.1.2.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 20 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 57 3 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u93 Z1292 93),(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2096 u112 112) u120 120),(zp false [3,5,39] [] 0 0 (by decide)),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2989,(zp false [17,54,63] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨Z316,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),Z316,Z316⟩,⟨Z1423,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),Z1423,Z1423⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,9,29] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3189,(zp false [24,39,57] [] 0 0 (by decide)),Z3189,Z3189⟩⟩,⟨⟨Z559,(R (R (zp true [11,13,47] [] 0 0 (by decide)) u78 78) u112 112),Z559,Z559⟩,⟨(R u16 Z1637 16),(zp false [5,29] [40] 1 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.2.2.1.1,(zp false [5,57,63] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3320,(zp false [39,51,63] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨(R u84 Z923 84),(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨bk109.1.2.1.1.1,(zp false [20,53] [46] 0 1 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R u22 Z2754 22),(zp false [9,39,57] [] 0 0 (by decide)),(R u22 Z2754 22),(R u22 Z2754 22)⟩,(zb 29 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 61 4 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1319,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u87 87) u96 96),Z1319,Z1319⟩,⟨Z2202,(zp false [3,17,51] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨bk107.2.2.2.1.1,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u72 Z386 72),(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u93 Z1500 93),(R (R (zp true [31,47,61] [] 0 0 (by decide)) u96 96) u112 112),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨bk109.2.1.2.1.1,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3208,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),Z3208,Z3208⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [11,25,59] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1770,(zp false [6,53] [46] 0 1 (by decide)),Z1770,Z1770⟩,⟨bk113.2.1.1.1.1,(R (zp false [6,27,63] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 5 5 (by decide))⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R (zp true [13,31,61] [] 0 0 (by decide)) u78 78) u96 96),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1973,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),Z1973,Z1973⟩,⟨(R (R Z2835 u87 87) u120 120),(zp false [17,20,51] [] 0 0 (by decide)),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩,(zb 35 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 42 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u22 Z1112 22),(R (R (zp true [13,47,59] [] 0 0 (by decide)) u78 78) u112 112),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2006,(zp false [29,57] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨(R u56 (R Z2866 u24 24) 56),(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),(R u56 (R Z2866 u24 24) 56),(R u56 (R Z2866 u24 24) 56)⟩⟩,⟨⟨(R u84 (R u72 Z184 72) 84),(R (R (zp true [13,22] [16] 1 0 (by decide)) u78 78) u87 87),(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1353,(R (zp true [25,31,61] [] 0 0 (by decide)) u96 96),Z1353,Z1353⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R Z3100 u92 92),(zp false [20,33,39] [] 0 0 (by decide)),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z483,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),Z483,Z483⟩,⟨Z1535,(zp true [59,61,62] [] 0 0 (by decide)),Z1535,Z1535⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨(R u56 Z3266 56),(zp false [29,33,51] [] 0 0 (by decide)),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1837,(zp false [17,33] [40] 1 0 (by decide)),Z1837,Z1837⟩,⟨(R Z2652 u20 20),(zp false [9,18,29] [] 0 0 (by decide)),(R Z2652 u20 20),(R Z2652 u20 20)⟩,(zb 15 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 51 4 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R Z1173 u24 24),(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u56 Z2052 56),(zp false [51,53] [46] 0 1 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨Z2970,(zp false [17,39,53] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1400,(R (zp true [26,31,61] [] 0 0 (by decide)) u96 96),Z1400,Z1400⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,53,54] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1590,(zp false [3,63] [40] 1 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.1.2.2.1,(zp false [5,33,53] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨(R u56 Z3282 56),(zp false [29,54,63] [] 0 0 (by decide)),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1885,(zp false [18,51] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨bk113.2.2.2.1.1,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 59 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1307,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z1307,Z1307⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,9,20] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2994,(zp false [18,20,53] [] 0 0 (by decide)),Z2994,Z2994⟩⟩,⟨⟨(R Z323 u8 8),(R (R (zp true [22,47] [16] 1 0 (by decide)) u87 87) u112 112),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1432,(R (zp true [31,37,61] [] 0 0 (by decide)) u96 96),Z1432,Z1432⟩,⟨bk109.1.2.2.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3196,(zp false [24,53,57] [] 0 0 (by decide)),Z3196,Z3196⟩⟩,⟨⟨Z579,(zp true [11,14,25] [] 0 0 (by decide)),Z579,Z579⟩,⟨(R Z1647 u24 24),(zp false [5,51] [40] 1 0 (by decide)),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨bk49.1.2.2.1.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3326,(zp false [39,57,63] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨Z953,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z953,Z953⟩,⟨Z1956,(zp false [20,63] [46] 0 1 (by decide)),Z1956,Z1956⟩,⟨(R (R Z2782 u86 86) u120 120),(zp false [9,53,57] [] 0 0 (by decide)),(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩,(zb 31 2 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 62 2 (by decide)),Z141,Z141⟩,⟨Z1323,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z1323,Z1323⟩,⟨Z2206,(zp false [3,18,39] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨Z3047,(zp false [20,24,63] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨(R u93 Z1506 93),(R (zp true [31,61,62] [] 0 0 (by decide)) u96 96),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨bk45.2.2.1.1.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3232,(R (zp false [27,33,57] [] 0 0 (by decide)) u92 92),Z3232,Z3232⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1775,(zp false [9,20] [40] 1 0 (by decide)),Z1775,Z1775⟩,⟨bk49.2.1.2.1.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 9 0 (by decide))⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1980,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),Z1980,Z1980⟩,⟨(R Z2839 u87 87),(zp false [17,20,63] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩,(zb 37 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 47 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R (R u22 Z1117 22) u24 24),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R (R u22 Z1117 22) u24 24),(R (R u22 Z1117 22) u24 24)⟩,⟨Z2021,(zp false [30,33] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,29,51] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z194,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z194,Z194⟩,⟨(R Z1357 u92 92),(zp true [25,37,59] [] 0 0 (by decide)),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2241 107),(zp false [3,29,63] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3104 u92 92),(zp false [20,39,53] [] 0 0 (by decide)),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z489,(zp true [37,61] [32] 0 1 (by decide)),Z489,Z489⟩,⟨(R u22 Z1539 22),(zp false [3,20] [40] 1 0 (by decide)),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u16 Z2455 16),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3270,(zp false [29,39,51] [] 0 0 (by decide)),Z3270,Z3270⟩⟩,⟨⟨(R u16 Z780 16),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1851,(zp false [17,51] [46] 0 1 (by decide)),Z1851,Z1851⟩,⟨Z2668,(zp false [9,20,39] [] 0 0 (by decide)),Z2668,Z2668⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 55 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R Z1275 u29 29),(R (R (zp true [14,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2060,(zp false [53,63] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨Z2978,(zp false [17,51,53] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨(R u22 Z257 22),(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),(R u22 Z257 22),(R u22 Z257 22)⟩,⟨(R Z1409 u92 92),(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.2.2.1.1.1,(zp false [3,57,63] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3179,(zp false [24,29,33] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u93 Z1611 93),(zp false [5,17] [40] 1 0 (by decide)),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨bk113.1.1.2.2.2.2,(zp false [5,39,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨(R (R Z3312 u96 96) u120 120),(zp false [33,39,54] [] 0 0 (by decide)),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [13,22,61] [] 0 0 (by decide)) u78 78) u87 87),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1889,(zp false [20,29] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨bk113.2.1.2.2.2.1,(zp false [9,29,33] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 25 4 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 59 4 (by decide)),Z88,Z88⟩,⟨Z1311,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u87 87) u96 96),Z1311,Z1311⟩,⟨Z2176,(zp false [3,9,54] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z2998,(zp false [18,29,33] [] 0 0 (by decide)),Z2998,Z2998⟩⟩,⟨⟨(R u72 Z333 72),(zp true [25,26] [16] 1 0 (by decide)),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R Z1438 u20 20),(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),(R Z1438 u20 20),(R Z1438 u20 20)⟩,⟨bk109.2.1.1.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3200,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z3200,Z3200⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [5,54] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.1.1.2.2,(zp false [6,18,29] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3351,(zp false [53,54,57] [] 0 0 (by decide)),Z3351,Z3351⟩⟩,⟨⟨(R Z959 u20 20),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1964,(zp false [24,39] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨Z2787,(zp false [17,18,29] [] 0 0 (by decide)),Z2787,Z2787⟩,(zb 33 0 (by decide))⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1327,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u87 87) u112 112),Z1327,Z1327⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3067,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z3067,Z3067⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u93 Z1513 93),(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨bk45.2.1.2.2.2.1,(zp false [5,20,51] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3237,(R (zp false [27,39,63] [] 0 0 (by decide)) u92 92),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z685 16),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1780,(zp false [9,63] [40] 1 0 (by decide)),Z1780,Z1780⟩,⟨bk113.2.1.2.1.2.2,(zp false [6,39,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 9 5 (by decide))⟩,⟨⟨Z1042,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1042,Z1042⟩,⟨Z1985,(R (zp false [27,63] [46] 0 1 (by decide)) u92 92),Z1985,Z1985⟩,⟨(R u56 Z2845 56),(zp false [17,24,33] [] 0 0 (by decide)),(R u56 Z2845 56),(R u56 Z2845 56)⟩,(zb 38 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 10 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1161,(R (R (zp true [14,22,47] [] 0 0 (by decide)) u87 87) u112 112),Z1161,Z1161⟩,⟨Z2043,(zp false [33,51] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨Z2942,(zp false [17,29,63] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1362,(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),Z1362,Z1362⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,33,54] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk109.2.2.2.1.2.2,(zp false [20,51,63] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨Z501,(R (zp true [41,47] [16] 1 0 (by decide)) u112 112),Z501,Z501⟩,⟨Z1572,(zp false [3,33] [40] 1 0 (by decide)),Z1572,Z1572⟩,⟨bk49.1.2.1.1.2.1,(zp false [5,29,39] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨Z3274,(zp false [29,39,63] [] 0 0 (by decide)),Z3274,Z3274⟩⟩,⟨⟨(R u16 Z787 16),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1862,(zp false [17,54] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨(R Z2675 u120 120),(zp false [9,24,39] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 9 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1284,(zp true [14,35,38] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨Z2076,(zp false [57,63] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨Z2985,(zp false [17,53,54] [] 0 0 (by decide)),Z2985,Z2985⟩⟩,⟨⟨(R u72 Z277 72),(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1416,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1416,Z1416⟩,⟨bk45.2.1.1.1.1,(zp false [5,6,53] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3184,(zp false [24,29,57] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1626,(zp false [5,20] [46] 0 1 (by decide)),Z1626,Z1626⟩,⟨bk113.1.1.1.1.1,(zp false [5,53,54] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(zp false [33,53,63] [] 0 0 (by decide)),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z883,(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78),Z883,Z883⟩,⟨bk109.1.1.2.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u56 Z2745 56),(zp false [9,29,63] [] 0 0 (by decide)),(R u56 Z2745 56),(R u56 Z2745 56)⟩,(zb 26 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 61 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1315,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u87 87) u96 96),Z1315,Z1315⟩,⟨Z2196,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),Z2196,Z2196⟩,⟨bk107.2.2.2.2.1.1,(zp false [18,29,54] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z352 u87 87),(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u93 Z1495 93),(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨bk109.1.2.2.1.1,(zp false [5,17,53] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3204,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z3204,Z3204⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R (zp true [11,22,47] [] 0 0 (by decide)) u87 87) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1755,(zp false [6,17] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(zb 3 4 (by decide))⟩,⟨⟨(R u84 Z972 84),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1968,(zp false [24,57] [46] 0 1 (by decide)),Z1968,Z1968⟩,⟨Z2807,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z2807,Z2807⟩,(zb 33 4 (by decide))⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1339,(zp true [25,26,37] [] 0 0 (by decide)),Z1339,Z1339⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,24,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3075,(zp false [20,29,33] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (zp true [31,47] [32] 0 0 (by decide)) u96 96) u112 112),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u93 Z1517 93),(zp true [38,41,62] [] 0 0 (by decide)),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨bk45.2.2.1.2.1,(zp false [5,20,63] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3246,(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),Z3246,Z3246⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨bk43.1.1.2.1.2.2,(zp false [17,24] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 13 3 (by decide))⟩,⟨⟨(R u93 Z1088 93),(R (R (zp true [13,38,47] [] 0 0 (by decide)) u78 78) u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1989,(zp false [29,39] [40] 1 0 (by decide)),Z1989,Z1989⟩,⟨(R u56 Z2852 56),(zp false [17,24,63] [] 0 0 (by decide)),(R u56 Z2852 56),(R u56 Z2852 56)⟩,(zb 41 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
