import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s28011 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 6789194546121779052586) (lf 57349)) (node (lf 10846928731713944436742) (lf 102264782405656) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 106115221553312) (lf 9371810780636921724982) (lf 106115221553312) (lf 106115221553312)) (node (lf 1585320401457348688) (lf 6789167505832317108232) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 900803498022609030) (lf 3359103) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11476983951) (lf 927843783054671900) (lf 11476983951) (lf 11476983951)) (node (lf 15772262603) (lf 116561118134336) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542600) (lf 1044926379994693644) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 12013756563) (lf 13423370312) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025331) (lf 100066161770526) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709085573321) (lf 14966587404) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507191877809) (lf 10738630676) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7969822190145161576584) (lf 8855301925681393827856) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4362559517) (lf 1080969471201902632) (lf 4362559517) (lf 4362559517)) (node (lf 5973385289) (lf 1062965521945559082) (lf 5973385289) (lf 5973385289)) (node (lf 139105000128748) (lf 13959954512) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1089541) (lf 3342667) (lf 127554758180906) (lf 1089541)) (node (lf 31338833174537) (lf 8855392002071987912728) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713432342661) (lf 131953610063926) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925351) (lf 114358336749576) (lf 1925351) (lf 1925351))) (node (node (lf 43432789811215) (lf 878301993096364056) (lf 43432789811215) (lf 43432789811215)) (node (lf 4362477585) (lf 954873077803057180) (lf 4362477585) (lf 4362477585)) (node (lf 130305886871749) (lf 9298113886230101524552) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194637) (lf 1044931877552914444) (lf 7584194637) (lf 7584194637))) (node (node (lf 117110136316053) (lf 83572547584016) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638441930791) (lf 8855355976573503766558) (lf 34638441930791) (lf 34638441930791)) (node (lf 8855446076609906966728) (lf 1826828) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16846315699) (lf 114359142055956) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946329101) (lf 8855364976076177129488) (lf 1946329101) (lf 1946329101)) (node (lf 1024029) (lf 1080980466318344232) (lf 1024029) (lf 1024029)) (node (lf 1007691) (lf 14966784056) (lf 1007691) (lf 1007691)) (node (lf 1148553160883421374) (lf 7674611236765148987428) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 2617319431) (lf 3473751) (lf 129754184122416) (lf 2617319431)) (node (lf 1053944578863022218) (lf 1134993975837704220) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13490512007) (lf 8855355991966666555450) (lf 13490512007) (lf 13490512007)) (node (lf 15906709733) (lf 765693303332175884) (lf 15906709733) (lf 15906709733))) (node (node (lf 26939175854093) (lf 13087522846) (lf 26939175854093) (lf 26939175854093)) (node (lf 92487031319405306755432466) (lf 1144027563506122780) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644900102929432590) (lf 8855446074954330406990) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574827) (lf 1062957271447273484) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10671562903) (lf 837748699420753936) (lf 10671562903) (lf 10671562903)) (node (lf 35737953558553) (lf 138549069316126) (lf 35737953558553) (lf 35737953558553)) (node (lf 134704470204565) (lf 122606687879206) (lf 134704470204565) (lf 134704470204565)) (node (lf 1103514964915290292) (lf 828753601639153702) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 106113677910169) (lf 954846689523630104) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691405471) (lf 102266661453876) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056395) (lf 639585914816921608) (lf 2056395) (lf 2056395)) (node (lf 3440913) (lf 97867541135396) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40134926016521) (lf 3342703) (lf 127556100358206) (lf 40134926016521)) (node (lf 7315267597) (lf 1008905279020367900) (lf 7315267597) (lf 7315267597)) (node (lf 128107132035271) (lf 138550948364346) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257863) (lf 747687700647411724) (lf 15638257863) (lf 15638257863))) (node (node (lf 97317584773263) (lf 864791194952532022) (lf 97317584773263) (lf 97317584773263)) (node (lf 31339638579221) (lf 927828389891735582) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843434513) (lf 131956428636256) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911055) (lf 91268994875406) (lf 16040911055) (lf 16040911055))) (node (node (lf 88520954929301) (lf 100065222246416) (lf 88520954929301) (lf 88520954929301)) (node (lf 4228341811) (lf 1135007169977434152) (lf 4228341811) (lf 4228341811)) (node (lf 1827033) (lf 1004417077119418404) (lf 1827033) (lf 1827033)) (node (lf 16980599027) (lf 1062946279820984368) (lf 16980599027) (lf 16980599027))) (node (node (lf 319523) (lf 6862999526919656341528) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 131953475846196) (lf 17114325151) (lf 17114325151)) (node (lf 16980386013) (lf 936836692550746120) (lf 16980386013) (lf 16980386013)) (node (lf 3473695) (lf 129753378816036) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 97867943788586) (lf 1204357)) (node (lf 10847144912192639614982) (lf 105563317338136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 614467) (lf 112162400469046) (lf 614467) (lf 614467)) (node (lf 8302034753247350751392) (lf 8560081958509419560968) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 11476787339) (lf 3473791) (lf 11476787339) (lf 11476787339)) (node (lf 16040419471) (lf 1135009369000722460) (lf 16040419471) (lf 16040419471)) (node (lf 1679437) (lf 9371954901322555981888) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 801734195516096524) (lf 16040960235) (lf 16040960235))) (node (node (lf 46731190542357) (lf 13826023502) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973625493) (lf 8264979101420431556638) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085573265) (lf 116009885581324) (lf 123709085573265) (lf 123709085573265)) (node (lf 132506789224625) (lf 9002749779680795328532) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1946378259) (lf 7527172381168909221904) (lf 1946378259) (lf 1946378259)) (node (lf 8389091381) (lf 918844280247222312) (lf 8389091381) (lf 8389091381)) (node (lf 5973286937) (lf 14966669354) (lf 5973286937) (lf 5973286937)) (node (lf 139104597410012) (lf 15973220462) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 1409392645) (lf 3490125) (lf 8560118009296671146032) (lf 1409392645)) (node (lf 26940786647049) (lf 131951596797976) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111747289221) (lf 7600923351756606799930) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 130851011411976) (lf 1990891) (lf 1990891))) (node (node (lf 9961593097067773902854) (lf 107214463729692) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 62125695639569) (lf 1135017065582231580) (lf 62125695639569) (lf 62125695639569)) (node (lf 8707854109071898132676) (lf 138551887888456) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639757) (lf 1062947375842476044) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 954862087250813074) (lf 837748699420655632) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015777091763) (lf 8265069173412979130398) (lf 105015777091763) (lf 105015777091763)) (node (lf 8855446076609772716176) (lf 1004403881503293454) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13724936101522781798452) (lf 747687708834709540) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10551960982613777399830) (lf 123154966773776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738356244511) (lf 16107044904) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827037) (lf 1062965523690389572) (lf 1827037) (lf 1827037)) (node (lf 3227907) (lf 93469494558756) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 127555295051826) (lf 10134560903)) (node (lf 7315267627) (lf 105557411561500) (lf 7315267627) (lf 7315267627)) (node (lf 8486430125394151096454) (lf 8855364999165921312826) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443613413) (lf 9932275724) (lf 16443613413) (lf 16443613413))) (node (node (lf 44533509398543) (lf 107214866432040) (lf 44533509398543) (lf 44533509398543)) (node (lf 102816485367955) (lf 1144030862041055260) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092566125265038) (lf 131955220676686) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13503521126143666995278) (lf 13959299084) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10671546503) (lf 1080943082922639376) (lf 10671546503) (lf 10671546503)) (node (lf 31339638497305) (lf 864790088797028392) (lf 31339638497305) (lf 31339638497305)) (node (lf 9002984002601856041108) (lf 116010826072120) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800631) (lf 792727003643379754) (lf 8523800631) (lf 8523800631))) (node (node (lf 123708011454623) (lf 1143997876691763224) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200686117047) (lf 109963242962996) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810525) (lf 765686706262343688) (lf 1810525) (lf 1810525)) (node (lf 3178773) (lf 8707691955289546227748) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79791760605869320014209030) (lf 3457393) (lf 129755526299716) (lf 79791760605869320014209030)) (node (lf 892941) (lf 1144013269854748700) (lf 892941) (lf 892941)) (node (lf 128107132035209) (lf 7822320312737077985344) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 828752495148040204) (lf 16577781927) (lf 16577781927))) (node (node (lf 114909770817673) (lf 12215148598) (lf 114909770817673) (lf 114909770817673)) (node (lf 7852171315) (lf 1134993975837786142) (lf 7852171315) (lf 7852171315)) (node (lf 62128917192781) (lf 9372081028500401651824) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946281) (lf 8707691943194918322190) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 101715631349909) (lf 7379535378184181071888) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015911276715) (lf 918836583665713192) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728711) (lf 1062965521677123622) (lf 1728711) (lf 1728711)) (node (lf 17114816747) (lf 11946688562) (lf 17114816747) (lf 17114816747))) (node (node (lf 1400995) (lf 9297969744653746339864) (lf 1400995) (lf 1400995)) (node (lf 4362592305) (lf 9372080995515052818484) (lf 4362592305) (lf 4362592305)) (node (lf 794719) (lf 6125057697579801018376) (lf 794719) (lf 794719)) (node (lf 3260709) (lf 93469628776486) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 101166478721066) (lf 1204359)) (node (lf 1035927981061849222) (lf 8855337958876459368472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 9298086854736732602422) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 8560117987306438590472) (lf 843877) (lf 843877))) (node (node (lf 15944059559941) (lf 878300893047848976) (lf 15944059559941) (lf 15944059559941)) (node (lf 1071961176731369638) (lf 927847081589604380) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 59928820162573) (lf 139650862661696) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 1044928579017981964) (lf 16040943787) (lf 16040943787))) (node (node (lf 83417800140907063963435012) (lf 15033983072) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 828761849185206420) (lf 105563719991326) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 114912724066449) (lf 116010422517772) (lf 114912724066449) (lf 114912724066449)) (node (lf 1085498367919390896) (lf 93468420816916) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2080595979) (lf 109960827043856) (lf 2080595979) (lf 2080595979)) (node (lf 532533) (lf 13422362664) (lf 532533) (lf 532533)) (node (lf 15101272265) (lf 936845485086998576) (lf 15101272265) (lf 15101272265)) (node (lf 14093884496544902398014) (lf 6789149506826970382372) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 10000343173) (lf 3539279) (lf 8707746005082144538672) (lf 10000343173)) (node (lf 57727112224777) (lf 86864103194652) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 9298023806540972556346) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 765690004797243404) (lf 1990819) (lf 1990819))) (node (node (lf 13892722831) (lf 123158389325852) (lf 13892722831) (lf 13892722831)) (node (lf 16174686353) (lf 1008918473160097820) (lf 16174686353) (lf 16174686353)) (node (lf 1062970472097464516) (lf 116561923440716) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104127590605) (lf 936849882931986444) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237015) (lf 927820693310242832) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 8855392005370522796062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1745107) (lf 116009215361044) (lf 1745107) (lf 1745107)) (node (lf 134706483601589) (lf 828752502127525924) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 88521357582479) (lf 139647641436176) (lf 88521357582479) (lf 88521357582479)) (node (lf 69823350956063) (lf 1144052852273938472) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810587) (lf 1071979320820219984) (lf 1810587) (lf 1810587)) (node (lf 3178761) (lf 8707655926492527198244) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 107764488110136) (lf 11208417415)) (node (lf 352269) (lf 123151745089564) (lf 352269) (lf 352269)) (node (lf 57729796874309) (lf 9298113878533520130106) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 96767761055756) (lf 16443547813) (lf 16443547813))) (node (node (lf 44533509398537) (lf 1597480) (lf 44533509398537) (lf 44533509398537)) (node (lf 133602945163411) (lf 1135039055815114780) (lf 133602945163411) (lf 133602945163411)) (node (lf 53331750412365) (lf 9298167936022699835476) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192058063) (lf 15838576652) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1253401) (lf 7600869285471334072336) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 954862082686615592) (lf 101717107974297) (lf 101717107974297)) (node (lf 729111) (lf 122609506451536) (lf 729111) (lf 729111)) (node (lf 17114783927) (lf 882798996190953514) (lf 17114783927) (lf 17114783927))) (node (node (lf 123708011454609) (lf 810731499300388888) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819325111) (lf 9371864822732938641460) (lf 12819325111) (lf 12819325111)) (node (lf 6510321693) (lf 1044909887320064008) (lf 6510321693) (lf 6510321693)) (node (lf 3375385) (lf 8707718976887310499876) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110511187370119) (lf 3178869) (lf 134154378182736) (lf 110511187370119)) (node (lf 16040468651) (lf 918834384642424860) (lf 16040468651) (lf 16040468651)) (node (lf 8560262138234951729288) (lf 8265060184905422045248) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129453998121) (lf 1044925280483049484) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 936845489248256136) (lf 1135007169977540662) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 7852204085) (lf 98966650126366) (lf 7852204085) (lf 7852204085)) (node (lf 53331750363153) (lf 116009215262728) (lf 53331750363153) (lf 53331750363153)) (node (lf 13577312605488510992432) (lf 127552879132686) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 119309428007061) (lf 8855274904083629555728) (lf 119309428007061) (lf 119309428007061)) (node (lf 138001260109995) (lf 12482723880) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023647) (lf 950360687853895722) (lf 2023647) (lf 2023647)) (node (lf 9372081034555501134010) (lf 12349341752) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 88255274414891845003001860) (lf 7527091320773662916632) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115691389089) (lf 8855274924974350483510) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843423) (lf 7010501413119470108680) (lf 1843423) (lf 1843423)) (node (lf 3162419) (lf 8560118003799113007142) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597579) (lf 3375433) (lf 7674728333653995716650) (lf 1597579)) (node (lf 57727112241189) (lf 112160387203096) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 9298113876334496874550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 104462731952136) (lf 1925349) (lf 1925349))) (node (node (lf 5167489029) (lf 1008913528579162128) (lf 5167489029) (lf 5167489029)) (node (lf 1450033) (lf 1135012667535654940) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114947084) (lf 8855355999663247949896) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 828759092217905164) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235091) (lf 6715299469142098378768) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098979476296204436) (lf 8855337962174994251806) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 132506252353737) (lf 122609505796108) (lf 132506252353737) (lf 132506252353737)) (node (lf 16577896691) (lf 97866467393556) (lf 16577896691) (lf 16577896691))) (node (node (lf 12550660251) (lf 8855355968876922372112) (lf 12550660251) (lf 12550660251)) (node (lf 8389140509) (lf 1080977167783411752) (lf 8389140509) (lf 8389140509)) (node (lf 761931) (lf 14966718512) (lf 761931) (lf 761931)) (node (lf 140204310388927) (lf 6494019616045590200356) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13221666949) (lf 3473749) (lf 9002947953457562779696) (lf 13221666949)) (node (lf 57728185999369) (lf 918821190502694940) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302198343) (lf 8855337977568157040698) (lf 5302198343) (lf 5302198343)) (node (lf 7315726437) (lf 1062927584632881164) (lf 7315726437) (lf 7315726437))) (node (node (lf 13892837519) (lf 878300893987373086) (lf 13892837519) (lf 13892837519)) (node (lf 32439284441139) (lf 1144026463994478620) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028197523471) (lf 138552156323916) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135039063399416012) (lf 12348489740) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 2080563219) (lf 1143993478645252112) (lf 2080563219) (lf 2080563219)) (node (lf 35737953558581) (lf 9298167906335885885470) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327135043605) (lf 1098994317488193556) (lf 64327135043605) (lf 64327135043605)) (node (lf 134705544077493) (lf 1062939682751217700) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8191210140627843104910) (lf 837753097467166744) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823216672799) (lf 100067638165556) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826971) (lf 1071986467847127148) (lf 1826971) (lf 1826971)) (node (lf 3211535) (lf 6789203550022498926628) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13745036271623) (lf 3211625) (lf 129754720993336) (lf 13745036271623)) (node (lf 3288637453) (lf 819754091852234780) (lf 3288637453) (lf 3288637453)) (node (lf 99135754527527676485877828) (lf 9371954898024021098554) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927751) (lf 114359947362316) (lf 7449927751) (lf 7449927751))) (node (node (lf 10035389090457605734408) (lf 12080930868) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8929061900174174208146) (lf 810734797835272222) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62127843434569) (lf 9372026969911710318676) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194319) (lf 10738581518) (lf 16175194319) (lf 16175194319))) (node (node (lf 10330573028832560988180) (lf 9371756716550672252944) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101717040857240) (lf 837769590141796392) (lf 101717040857240) (lf 101717040857240)) (node (lf 581655) (lf 1826976) (lf 581655) (lf 581655)) (node (lf 8523849851) (lf 855780696961564720) (lf 8523849851) (lf 8523849851))) (node (node (lf 1008911880453079184) (lf 1008889885857480728) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 17114325179) (lf 116560312827956) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 78074452492296) (lf 8389369933) (lf 8389369933)) (node (lf 3522845) (lf 8781587017975575740452) (lf 3522845) (lf 3522845)))) (node (node (node (lf 684626317392527492) (lf 3187075) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12819243151) (lf 1144014369366392860) (lf 12819243151) (lf 12819243151)) (node (lf 5302231115) (lf 7822347334334842257472) (lf 5302231115) (lf 5302231115)) (node (lf 132506789388489) (lf 11006148620) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 82814444134824463330082835) (lf 12886237248) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7852171285) (lf 7527091324072197799966) (lf 7852171285) (lf 7852171285)) (node (lf 114912858317001) (lf 14966390792) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507192107241) (lf 792721505279934484) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6789122479188201341064) (lf 7379562399781945344016) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1126004372998013082) (lf 918839882200645672) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2023575) (lf 950373881993625642) (lf 2023575) (lf 2023575)) (node (lf 14020088513050675347548) (lf 1062957274937262148) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 125355399856260) (lf 7379535382582227583000) (lf 125355399856260) (lf 125355399856260)) (node (lf 106115624272048) (lf 7600923349557583544374) (lf 106115624272048) (lf 106115624272048)) (node (lf 1843297) (lf 6789149491433807593480) (lf 1843297) (lf 1843297)) (node (lf 3178809) (lf 8560226090190170095654) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 8707655929791062081578) (lf 77978150488493595035746308)) (node (lf 10847144912192706764834) (lf 9297996766251510611992) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1597507) (lf 7822320307239519846454) (lf 1597507) (lf 1597507)) (node (lf 1585320401457315920) (lf 8560054936911655288840) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 900803498022609028) (lf 3383707) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16040419495) (lf 954865381221548060) (lf 16040419495) (lf 16040419495)) (node (lf 13758980235) (lf 9298113881832055013440) (lf 13758980235) (lf 13758980235)) (node (lf 131957033582792) (lf 1062940778772611084) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 7748434236364146507923) (lf 927853686511222860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 9297978755151535980574) (lf 99517816152213) (lf 99517816152213)) (node (lf 132505178595529) (lf 116009482878988) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507057856721) (lf 6493992585651732906004) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7969822190145161560200) (lf 105562780467216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8389140539) (lf 12885426216) (lf 8389140539) (lf 8389140539)) (node (lf 5973385241) (lf 1071972721200316458) (lf 5973385241) (lf 5973385241)) (node (lf 139105000128732) (lf 1071984265401319528) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 872488965) (lf 3375437) (lf 129753781469226) (lf 872488965)) (node (lf 57728185999399) (lf 116558433779736) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377215173) (lf 138550679928886) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 8707908112678497615880) (lf 1990887) (lf 1990887))) (node (node (lf 43432789794827) (lf 13087473688) (lf 43432789794827) (lf 43432789794827)) (node (lf 7583834161) (lf 1008916274136809500) (lf 7583834161) (lf 7583834161)) (node (lf 130306155323589) (lf 9371900862525073948744) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501005) (lf 1062946276330831884) (lf 8389501005) (lf 8389501005))) (node (node (lf 117110136283269) (lf 79167521783824) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307680295) (lf 112160789856286) (lf 34638307680295) (lf 34638307680295)) (node (lf 8855378520966094717072) (lf 122606285078542) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9224480056519836713138) (lf 127553281785876) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164980977407000588) (lf 9298086833846011674640) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11658900736126495391772) (lf 14227767336) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 614427) (lf 1062965523287736382) (lf 614427) (lf 614427)) (node (lf 9408965512754617893054) (lf 8560054952304818077732) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617368583) (lf 3359067) (lf 134152230699056) (lf 2617368583)) (node (lf 3288686629) (lf 98959536488476) (lf 3288686629) (lf 3288686629)) (node (lf 15503843527) (lf 112162668904506) (lf 15503843527) (lf 15503843527)) (node (lf 16443580645) (lf 792714901499052044) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361898509) (lf 107214463729704) (lf 44531361898509) (lf 44531361898509)) (node (lf 102816619602099) (lf 1008922871206674460) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092566125297862) (lf 123159127523406) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856929871) (lf 13153894412) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10268893319) (lf 864770297587630096) (lf 10268893319) (lf 10268893319)) (node (lf 31339772715033) (lf 139648580960286) (lf 31339772715033) (lf 31339772715033)) (node (lf 9003002018649834406084) (lf 116009886548010) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041811574325428) (lf 1044926383753330726) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 123705863954585) (lf 1008889885857382424) (lf 123705863954585) (lf 123705863954585)) (node (lf 140200686117051) (lf 9371783757939645825076) (lf 140200686117051) (lf 140200686117051)) (node (lf 1663131) (lf 87970057125896) (lf 1663131) (lf 1663131)) (node (lf 3457297) (lf 7010591500505180471332) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40134926082057) (lf 3375473) (lf 129755123646526) (lf 40134926082057)) (node (lf 303117) (lf 1080962874132037660) (lf 303117) (lf 303117)) (node (lf 128106595147913) (lf 139650460008506) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 765702099425329164) (lf 15638257831) (lf 15638257831))) (node (node (lf 114909770817679) (lf 954870335600754742) (lf 114909770817679) (lf 114909770817679)) (node (lf 64325255864371) (lf 954849988058611742) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750395977) (lf 138553498501216) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718415) (lf 93468018163726) (lf 17114718415) (lf 17114718415))) (node (node (lf 88520954929289) (lf 9297978747454954586128) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228341803) (lf 1144014369366392872) (lf 4228341803) (lf 4228341803)) (node (lf 1777863) (lf 14966620196) (lf 1777863) (lf 1777863)) (node (lf 16980599019) (lf 1071953479075741744) (lf 16980599019) (lf 16980599019))) (node (node (lf 417827) (lf 7379508360984463310872) (lf 417827) (lf 417827)) (node (lf 9371810785588751548574) (lf 9298239976024551850036) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 14832804045) (lf 1062937482117349384) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 7010528451209908797478) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 7010591503803715354666) (lf 1335429)) (node (lf 12282290311) (lf 9298023787849274884120) (lf 12282290311) (lf 12282290311)) (node (lf 1614019) (lf 9298077847537477845046) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764448) (lf 96766150443016) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 11476885643) (lf 3506559) (lf 11476885643) (lf 11476885643)) (node (lf 16040386703) (lf 1144016568389681180) (lf 16040386703) (lf 16040386703)) (node (lf 42336231399437) (lf 131954281152576) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 828755793682972684) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801155093) (lf 1008922875703066708) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025317) (lf 102265185058846) (lf 134702591025317) (lf 134702591025317)) (node (lf 132505178595473) (lf 96762593673228) (lf 132505178595473) (lf 132505178595473)) (node (lf 1085498367919587536) (lf 90169885884436) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1946378251) (lf 7822320286348798918672) (lf 1946378251) (lf 1946378251)) (node (lf 483357) (lf 927851479636181032) (lf 483357) (lf 483357)) (node (lf 15101272277) (lf 950357389721616432) (lf 15101272277) (lf 15101272277)) (node (lf 2089087) (lf 16375873652) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 8560145030894435418160) (lf 4630618117)) (node (lf 57727649128485) (lf 9298239960631389061144) (lf 57727649128485) (lf 57727649128485)) (node (lf 125907840311429) (lf 7822284280641524072506) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925315) (lf 134149546344456) (lf 1925315) (lf 1925315))) (node (node (lf 9731956875) (lf 107214597963804) (lf 9731956875) (lf 9731956875)) (node (lf 62126769446929) (lf 1144024264971190300) (lf 62126769446929) (lf 62126769446929)) (node (lf 990906280989769924) (lf 8265069198701746569292) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 139104396091621) (lf 11945787404) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7822230218758660702340) (lf 864770297587531792) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7010591510958326464662) (lf 113260301500446) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 696403) (lf 1062965520066510862) (lf 696403) (lf 696403)) (node (lf 112434676543674628493180980) (lf 765702107344224292) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10551960982613777399822) (lf 9371954874934276915216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823350956091) (lf 1135039055815114792) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810643) (lf 1098994320709419076) (lf 1810643) (lf 1810643)) (node (lf 3293443) (lf 6789194542823244169252) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 104465953177656) (lf 11208302727)) (node (lf 352293) (lf 109955994943516) (lf 352293) (lf 352293)) (node (lf 1646665) (lf 9298086856935755857978) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 90170691190796) (lf 15906676933) (lf 15906676933))) (node (node (lf 26939175837705) (lf 105564055535656) (lf 26939175837705) (lf 26939175837705)) (node (lf 133603213615283) (lf 15033171996) (lf 133603213615283) (lf 133603213615283)) (node (lf 8781650092016033906830) (lf 138552290541646) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735787) (lf 15570108428) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12282224791) (lf 9664004112) (lf 12282224791) (lf 12282224791)) (node (lf 35737953443865) (lf 900818886352863272) (lf 35737953443865) (lf 35737953443865)) (node (lf 9003002017000365523092) (lf 122607895838776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783987) (lf 801734202898137130) (lf 17114783987) (lf 17114783987))) (node (node (lf 106113677861009) (lf 6641539518842936737816) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953575583) (lf 9298059832039456702516) (lf 12953575583) (lf 12953575583)) (node (lf 6510321749) (lf 792708304429219848) (lf 6510321749) (lf 6510321749)) (node (lf 3227925) (lf 9002839860469435924516) (lf 3227925) (lf 3227925)))) (node (node (node (lf 79791760605869320014209028) (lf 3482023) (lf 9003056057440805912656) (lf 79791760605869320014209028)) (node (lf 11879669927) (lf 837769590141796380) (lf 11879669927) (lf 11879669927)) (node (lf 8560262142083443769540) (lf 109964048269376) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 855774093314916364) (lf 15503777959) (lf 15503777959))) (node (node (lf 114910844559497) (lf 12214362166) (lf 114910844559497) (lf 114910844559497)) (node (lf 64324987412501) (lf 6862999530218191224862) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750395921) (lf 139654889193596) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946257) (lf 101164599672846) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 119307817394325) (lf 7527109330774125920272) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015911211163) (lf 954865381221548072) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023635) (lf 14966636582) (lf 2023635) (lf 2023635)) (node (lf 17114816699) (lf 855785095008075832) (lf 17114816699) (lf 17114816699))) (node (node (lf 1466531) (lf 9371756720948718764056) (lf 1466531) (lf 1466531)) (node (lf 4362543153) (lf 7084387493895012302902) (lf 4362543153) (lf 4362543153)) (node (lf 778319) (lf 6272631650169745866760) (lf 778319) (lf 778319)) (node (lf 3162407) (lf 6789194543922755797030) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 8560145027595900534826) (lf 1335431)) (node (lf 26940786663461) (lf 109961363914776) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734412161093) (lf 9371873831031705026614) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 8707691939896383438856) (lf 942183) (lf 942183))) (node (node (lf 1946296333) (lf 837759150552727568) (lf 1946296333) (lf 1946296333)) (node (lf 1071961176731369614) (lf 954868679756480540) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 59928551661581) (lf 7600977402648716738632) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 1062942977795899404) (lf 16846250155) (lf 16846250155))) (node (node (lf 83418980840616371454885892) (lf 16107724912) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1098979476296319140) (lf 9298023791147809767454) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 132506252353741) (lf 116010825220108) (lf 132506252353741) (lf 132506252353741)) (node (lf 1085498367650955440) (lf 8707655917696434176020) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3959676955) (lf 9298059812248247402512) (lf 3959676955) (lf 3959676955)) (node (lf 4362510365) (lf 1135017065582231592) (lf 4362510365) (lf 4362510365)) (node (lf 15101272217) (lf 1062965522348212272) (lf 15101272217) (lf 15101272217)) (node (lf 14093884496544365527102) (lf 7674593222366639472676) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 11074084997) (lf 3244369) (lf 107763951239216) (lf 11074084997)) (node (lf 31339370061833) (lf 810734797835190300) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670170696942895236) (lf 9371810782835944980538) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1597603) (lf 792711602964119564) (lf 1597603) (lf 1597603))) (node (node (lf 10671480971) (lf 1335324) (lf 10671480971) (lf 10671480971)) (node (lf 132504104607889) (lf 1080976068271767580) (lf 132504104607889) (lf 132504104607889)) (node (lf 1062970472298815684) (lf 8855446073854818779212) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 9298240007368016167116) (lf 1044936275599491084) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 2080579607) (lf 1008885487810871312) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361651826838) (lf 116558836432926) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728707) (lf 950352989795991572) (lf 1728707) (lf 1728707)) (node (lf 139104664461525) (lf 882795697656070180) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 105014166282383) (lf 83565568294936) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638576148511) (lf 6863008549512073887796) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827027) (lf 14966980688) (lf 1827027) (lf 1827027)) (node (lf 3293449) (lf 8781442902787499622436) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 114361557975096) (lf 13356032135)) (node (lf 892971) (lf 131948911853596) (lf 892971) (lf 892971)) (node (lf 44535120437257) (lf 8855446063959214129210) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 101165807632396) (lf 15369543845) (lf 15369543845))) (node (node (lf 10035389073414974177288) (lf 837768497676632116) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 6863008549520194945170) (lf 16912449564) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843434573) (lf 9371954912317672259668) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194343) (lf 15972810764) (lf 16175194343) (lf 16175194343))) (node (node (lf 31337759285257) (lf 8855247882485865283600) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719513) (lf 1080962874132037672) (lf 106115288719513) (lf 106115288719513)) (node (lf 679959) (lf 129756533358700) (lf 679959) (lf 679959)) (node (lf 16577781943) (lf 1098971778305130538) (lf 16577781943) (lf 16577781943))) (node (node (lf 864779649745617040) (lf 837753097467265048) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 105015911309471) (lf 113261777895476) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241820749) (lf 9126903816) (lf 6241820749) (lf 6241820749)) (node (lf 3408153) (lf 104464611000356) (lf 3408153) (lf 3408153)))) (node (node (node (lf 84122371432581) (lf 3309941) (lf 129757942218856) (lf 84122371432581)) (node (lf 12819243175) (lf 954863182198259740) (lf 12819243175) (lf 12819243175)) (node (lf 8560262142083443769480) (lf 8855355995265201438784) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807456308923179341512744) (lf 1062939679260966924) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 936845490254913678) (lf 1135014320695902262) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 64325255864357) (lf 9297969747952281223198) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843385361) (lf 122606285029384) (lf 62127843385361) (lf 62127843385361)) (node (lf 13577312605488510795824) (lf 738678309751390228) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 101715631349897) (lf 102264245534736) (lf 101715631349897) (lf 101715631349897)) (node (lf 855786745484361882) (lf 1135009369000722472) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826967) (lf 1004403883382341674) (lf 1826967) (lf 1826967)) (node (lf 2072701) (lf 1062953976402378814) (lf 2072701) (lf 2072701))) (node (node (lf 125906229436549) (lf 100065759117336) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115691323553) (lf 102266795671606) (lf 106115691323553) (lf 106115691323553)) (node (lf 1827023) (lf 8560027915313891016712) (lf 1827023) (lf 1827023)) (node (lf 3195187) (lf 8707691956389057855526) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1335443) (lf 3408201) (lf 107763548586026) (lf 1335443)) (node (lf 31339370061863) (lf 9298077831044803428376) (lf 31339370061863) (lf 31339370061863)) (node (lf 97926681115941660810297348) (lf 8855446061760190873654) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 7674728314962298044424) (lf 1990885) (lf 1990885))) (node (node (lf 5167620109) (lf 1080953530431176720) (lf 5167620109) (lf 5167620109)) (node (lf 4362477609) (lf 1144019866924613660) (lf 4362477609) (lf 4362477609)) (node (lf 100344827939109294114897932) (lf 112163608428616) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722662989) (lf 855780690384781324) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 117110136283283) (lf 6862873421732043227152) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 109961766567966) (lf 1499191) (lf 1499191)) (node (lf 123709085524113) (lf 129756532932620) (lf 123709085524113) (lf 123709085524113)) (node (lf 16846332147) (lf 9002839851673342902292) (lf 16846332147) (lf 16846332147))) (node (node (lf 12550627475) (lf 112159850332176) (lf 12550627475) (lf 12550627475)) (node (lf 434205) (lf 13825065000) (lf 434205) (lf 434205)) (node (lf 1007709) (lf 1062965522482430002) (lf 1007709) (lf 1007709)) (node (lf 1148555360443678942) (lf 6567806592340562624548) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13221798021) (lf 3539285) (lf 114361021104176) (lf 13221798021)) (node (lf 1400875) (lf 954849988058529820) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 109963645616186) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258181) (lf 9529573388) (lf 7047258181) (lf 7047258181))) (node (node (lf 7600770206283894702214) (lf 878301993499017246) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 92484965266054652776169490) (lf 1008919572671741980) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100949364644900102929465414) (lf 139651667968076) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135037413930598604) (lf 1062953972912341004) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2080563207) (lf 86871082516496) (lf 2080563207) (lf 2080563207)) (node (lf 31339772813353) (lf 9371954882630858309662) (lf 31339772813353) (lf 31339772813353)) (node (lf 102762974726248130400632900) (lf 14966489108) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135041812513980628) (lf 1098968479770247204) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8191210140627843072142) (lf 864774695634042904) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11732696719620923932726) (lf 9297978767246163886132) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1728715) (lf 1099008065611399276) (lf 1728715) (lf 1728715)) (node (lf 3326223) (lf 8560090981101837107236) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13745036271621) (lf 3309929) (lf 130854232637496) (lf 13745036271621)) (node (lf 7315267621) (lf 837768490630152220) (lf 7315267621) (lf 7315267621)) (node (lf 99135164195684672269221896) (lf 131953878499386) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449927719) (lf 129753110380556) (lf 7449927719) (lf 7449927719))) (node (node (lf 88520417992841) (lf 13087703092) (lf 88520417992841) (lf 88520417992841)) (node (lf 8929061901273685835922) (lf 864777994169024542) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535523123217) (lf 138552693194836) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114718443) (lf 6493992582353198022670) (lf 17114718443) (lf 17114718443))) (node (node (lf 84628054252196339615170568) (lf 6863008529720864587792) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105565532897432) (lf 927841584031383592) (lf 105565532897432) (lf 105565532897432)) (node (lf 974871) (lf 950352990869733412) (lf 974871) (lf 974871)) (node (lf 8389615675) (lf 882802294725836848) (lf 8389615675) (lf 8389615675))) (node (node (lf 8265006124671624741008) (lf 10200875032) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 140200551866527) (lf 9371900851529957670964) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241755165) (lf 81372987424776) (lf 6241755165) (lf 6241755165)) (node (lf 3359007) (lf 114360215797796) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040583345) (lf 864793387331960860) (lf 16040583345) (lf 16040583345)) (node (lf 5302214667) (lf 113262583201856) (lf 5302214667) (lf 5302214667)) (node (lf 1080992019110461640) (lf 765703198936973324) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10134659219) (lf 13087801408) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 7600878300367170224158) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085573325) (lf 116008409006092) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507192107217) (lf 801728704534691860) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7969714099905612644488) (lf 7527136352371890192400) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1126002723126591642) (lf 927847081589604392) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9076798002143725928598) (lf 1004417077522071594) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139105067245805) (lf 13154648132) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1026919682161262724) (lf 7527109335172172431384) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115624272032) (lf 8265006136212335362102) (lf 106115624272032) (lf 106115624272032)) (node (lf 12986944728738600517712) (lf 8560036922513145774088) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277113) (lf 114360350015526) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 1106053) (lf 3440961) (lf 96768432144426) (lf 1106053)) (node (lf 10847144904496058220550) (lf 9371783742546483036184) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 565315) (lf 109963377180726) (lf 565315) (lf 565315)) (node (lf 123709890896033) (lf 93467615510536) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 12819193999) (lf 1008908577555300380) (lf 12819193999) (lf 12819193999)) (node (lf 15772278987) (lf 123158187999296) (lf 15772278987) (lf 15772278987)) (node (lf 131957033566408) (lf 11140382732) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1220629) (lf 13691805772) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 9371765731446508404766) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912858284177) (lf 122606552645644) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507057856689) (lf 6567779561946705330196) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269787) (lf 9298023783451228373008) (lf 1269787) (lf 1269787)) (node (lf 483381) (lf 1135012667535654952) (lf 483381) (lf 483381)) (node (lf 6510288969) (lf 1071979318270083114) (lf 6510288969) (lf 6510288969)) (node (lf 139105000063196) (lf 15570567272) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 1409359877) (lf 3391821) (lf 134151828045866) (lf 1409359877)) (node (lf 57727112241161) (lf 9371900836136794882072) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111478853765) (lf 139650191573046) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 127552476479496) (lf 1892547) (lf 1892547))) (node (node (lf 43432789794823) (lf 10939072540) (lf 43432789794823) (lf 43432789794823)) (node (lf 7583703057) (lf 1080973869248479260) (lf 7583703057) (lf 7583703057)) (node (lf 130306960662733) (lf 8855446071655795523656) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104396091627) (lf 1098975073886666764) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 810731505810817156) (lf 810727101253779472) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 9298077834343338311710) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8855446076609906966672) (lf 1004393985898496014) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2007157) (lf 129752305074196) (lf 2007157) (lf 2007157))) (node (node (lf 1302559) (lf 116557896908816) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 1135023662652096552) (lf 1564735) (lf 1564735)) (node (lf 1007643) (lf 14966833214) (lf 1007643) (lf 1007643)) (node (lf 3162371) (lf 8707628904894762926116) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 9002839868166017318962) (lf 4764852231)) (node (lf 401451) (lf 100059182333980) (lf 401451) (lf 401451)) (node (lf 13893165191) (lf 9298077849736501100602) (lf 13893165191) (lf 13893165191)) (node (lf 15638241477) (lf 936830091722391564) (lf 15638241477) (lf 15638241477))) (node (node (lf 26939175854089) (lf 100066497314856) (lf 26939175854089) (lf 26939175854089)) (node (lf 100617462112403) (lf 14227767324) (lf 100617462112403) (lf 100617462112403)) (node (lf 8191291231262545068174) (lf 9298167932724164952142) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856897103) (lf 1062963868517138444) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12282175639) (lf 900799095143464976) (lf 12282175639) (lf 12282175639)) (node (lf 35737953542185) (lf 819754091852234792) (lf 35737953542185) (lf 35737953542185)) (node (lf 8117540287063797563540) (lf 122606956314666) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 1062940782262845478) (lf 2023543) (lf 2023543))) (node (node (lf 106113677910161) (lf 10200776728) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575607) (lf 105565196386356) (lf 12953575607) (lf 12953575607)) (node (lf 2056347) (lf 738665108095467528) (lf 2056347) (lf 2056347)) (node (lf 3522833) (lf 7674674287159932289060) (lf 3522833) (lf 3522833)))) (node (node (node (lf 79791760605864921497911300) (lf 3408241) (lf 114362363281476) (lf 79791760605864921497911300)) (node (lf 892965) (lf 12080021532) (lf 892965) (lf 892965)) (node (lf 114912455598217) (lf 7527172407557188288576) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911047) (lf 792723697592205324) (lf 16040911047) (lf 16040911047))) (node (node (lf 114910844559503) (lf 1008913531129298998) (lf 114910844559503) (lf 114910844559503)) (node (lf 3557187621) (lf 1008893184392364062) (lf 3557187621) (lf 3557187621)) (node (lf 62127843418185) (lf 138554572243056) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017742) (lf 7674638246268285353998) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 101715094462601) (lf 9371765723749927010320) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959840811) (lf 864793387331960872) (lf 3959840811) (lf 3959840811)) (node (lf 2023641) (lf 950352991003951142) (lf 2023641) (lf 2023641)) (node (lf 16980598971) (lf 11812470832) (lf 16980598971) (lf 16980598971))) (node (node (lf 1351843) (lf 7822230218754297856024) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 138550545711156) (lf 1581121) (lf 1581121)) (node (lf 16980353237) (lf 1071944681372106760) (lf 16980353237) (lf 16980353237)) (node (lf 3522847) (lf 8560054953404329705510) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 8560118005998136262698) (lf 1597573)) (node (lf 15503646887) (lf 7822320290746845429784) (lf 15503646887) (lf 15503646887)) (node (lf 1630403) (lf 8265069186607118663734) (lf 1630403) (lf 1630403)) (node (lf 1013431976714698912) (lf 97865662087176) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 13624500363) (lf 1597475) (lf 13624500363) (lf 13624500363)) (node (lf 16040583311) (lf 900825483422728220) (lf 16040583311) (lf 16040583311)) (node (lf 59928820162629) (lf 9372026958916594040896) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 855777391849848844) (lf 15906726091) (lf 15906726091))) (node (node (lf 46731190509573) (lf 1008922877850550356) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702591025301) (lf 9371783745845017919518) (lf 134702591025301) (lf 134702591025301)) (node (lf 123709085556937) (lf 116010288283660) (lf 123709085556937) (lf 123709085556937)) (node (lf 1085498367919587504) (lf 91269397528596) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3959660571) (lf 8265042144118633463824) (lf 3959660571) (lf 3959660571)) (node (lf 1024059) (lf 954873077803057192) (lf 1024059) (lf 1024059)) (node (lf 14564368585) (lf 950360688256548912) (lf 14564368585) (lf 14564368585)) (node (lf 69827243663423) (lf 6272640672762163413028) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 4630683653) (lf 3440975) (lf 8707718983484380266544) (lf 4630683653)) (node (lf 31338833158153) (lf 138548666662936) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172896167502018) (lf 8265006138411358617658) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 87970459795468) (lf 1925283) (lf 1925283))) (node (node (lf 9731956871) (lf 102265520603164) (lf 9731956871) (lf 9731956871)) (node (lf 12953460881) (lf 927853678659469340) (lf 12953460881) (lf 12953460881)) (node (lf 1062963875027697860) (lf 8855365009061525962828) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 132507057823949) (lf 855785088431357964) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 954862087049461892) (lf 900799095143366672) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651925158) (lf 9371873817837565493278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942163) (lf 1071979316391034894) (lf 942163) (lf 942163)) (node (lf 139104664576213) (lf 792723705108496420) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551960982613777367054) (lf 131951059927056) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356211743) (lf 16912449576) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810635) (lf 14966882372) (lf 1810635) (lf 1810635)) (node (lf 3318163) (lf 7010555471708161441828) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 7674728341350577111096) (lf 13355786375)) (node (lf 2885984269) (lf 112155286634524) (lf 2885984269) (lf 2885984269)) (node (lf 57729259987013) (lf 9371873833230728282170) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 91270202834956) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361882121) (lf 327715) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816619585683) (lf 1135030259721961500) (lf 102816619585683) (lf 102816619585683)) (node (lf 1712209) (lf 139651802185806) (lf 1712209) (lf 1712209)) (node (lf 16175194347) (lf 1071986461069115404) (lf 16175194347) (lf 16175194347))) (node (node (lf 12282159239) (lf 6715425569931664982032) (lf 12282159239) (lf 12282159239)) (node (lf 94298575369917379513745432) (lf 918833285130780712) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 729159) (lf 116011631378500) (lf 729159) (lf 729159)) (node (lf 16577880247) (lf 828755800662409258) (lf 16577880247) (lf 16577880247))) (node (node (lf 123705863905425) (lf 7822131139562495524888) (lf 123705863905425) (lf 123705863905425)) (node (lf 17114341567) (lf 112162266251316) (lf 17114341567) (lf 17114341567)) (node (lf 6510321741) (lf 828737101985054728) (lf 6510321741) (lf 6510321741)) (node (lf 3277077) (lf 101166076067876) (lf 3277077) (lf 3277077)))) (node (node (node (lf 84122371432583) (lf 3506545) (lf 127557308317776) (lf 84122371432583)) (node (lf 12819243179) (lf 864791188308672540) (lf 12819243179) (lf 12819243179)) (node (lf 7969930299079227113608) (lf 9298059838636526469184) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9076870068535266164902) (lf 882795691481792524) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 114910844690577) (lf 13087719478) (lf 114910844690577) (lf 114910844690577)) (node (lf 3825639461) (lf 7527082316872943042590) (lf 3825639461) (lf 3825639461)) (node (lf 62127843418129) (lf 116007603634184) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856946225) (lf 8781587005880947834894) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 101715094446217) (lf 7600896307069098344464) (lf 101715094446217) (lf 101715094446217)) (node (lf 138001528610987) (lf 1008908577555300392) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728663) (lf 950356289807319082) (lf 1728663) (lf 1728663)) (node (lf 16846315707) (lf 1044936279357980728) (lf 16846315707) (lf 16846315707))) (node (node (lf 1351717) (lf 6863008534118911098904) (lf 1351717) (lf 1351717)) (node (lf 1441187619047669808) (lf 7600896327959819272246) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1040479) (lf 6493992579054663139336) (lf 1040479) (lf 1040479)) (node (lf 3211559) (lf 8560081975002093977638) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 8707718980185845383210) (lf 1597575)) (node (lf 31338833174565) (lf 9298059816646293913624) (lf 31338833174565) (lf 31338833174565)) (node (lf 55530505183301) (lf 8265096208204882935862) (lf 55530505183301) (lf 55530505183301)) (node (lf 106994141370981130044981282) (lf 101164197019656) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42333143965709) (lf 864780748316999696) (lf 42333143965709) (lf 42333143965709)) (node (lf 1071961176731336846) (lf 1008911876090232860) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100344827939109294114947140) (lf 7822338331533634011208) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 1071950177184858124) (lf 15772246187) (lf 15772246187))) (node (node (lf 83418980840616371656237060) (lf 16913031292) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1098979476296319124) (lf 9371810767442782191646) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709085556881) (lf 116011630624780) (lf 123709085556881) (lf 123709085556881)) (node (lf 1085497268139327664) (lf 96766955749396) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10671579283) (lf 7600977371862391160848) (lf 10671579283) (lf 10671579283)) (node (lf 532509) (lf 1008918473160097832) (lf 532509) (lf 532509)) (node (lf 14564270233) (lf 1098994319367241776) (lf 14564270233) (lf 14564270233)) (node (lf 14093884494345342271550) (lf 8560036937906308562980) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 13221568645) (lf 3375445) (lf 8560226095687728234544) (lf 13221568645)) (node (lf 57728186064937) (lf 819741997224149020) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670172895966150788) (lf 7600959380553625829434) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 828740400519954444) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10671480967) (lf 1597468) (lf 10671480967) (lf 10671480967)) (node (lf 131954281685136) (lf 13690830876) (lf 131954281685136) (lf 131954281685136)) (node (lf 61028331806735) (lf 123158993305676) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135039063399416036) (lf 1062950674377408524) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1677910023) (lf 9663905808) (lf 1677910023) (lf 1677910023)) (node (lf 9076653868811560468630) (lf 9371900839435329765406) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990867) (lf 950356288330924052) (lf 1990867) (lf 1990867)) (node (lf 139104664461493) (lf 936838893184614436) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8191075032088930599054) (lf 810731499300290584) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216705591) (lf 7527091336166825705524) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827019) (lf 1062977069569114216) (lf 1827019) (lf 1827019)) (node (lf 3326217) (lf 9002803831672416895012) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 8707908139066776682552) (lf 7305658333200028598407)) (node (lf 7315218445) (lf 327708) (lf 7315218445) (lf 7315218445)) (node (lf 57729259970569) (lf 123157785346106) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 104464342564876) (lf 7449944167) (lf 7449944167))) (node (node (lf 10035389090457605750796) (lf 1080971125033140276) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8929061901273753084066) (lf 17046683676) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 44535523155985) (lf 131955623329876) (lf 44535523155985) (lf 44535523155985)) (node (lf 140203907735759) (lf 16375513100) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10330428896601853558792) (lf 98965710602256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288703129) (lf 12080021544) (lf 106115288703129) (lf 106115288703129)) (node (lf 778263) (lf 130856850292846) (lf 778263) (lf 778263)) (node (lf 1144050111280365750) (lf 11409817642) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1008894837821472912) (lf 864774695634141208) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200551866551) (lf 8265096207105371308084) (lf 140200551866551) (lf 140200551866551)) (node (lf 8389369941) (lf 720654014831771656) (lf 8389369941) (lf 8389369941)) (node (lf 3424537) (lf 107763145932836) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110511187370117) (lf 3252619) (lf 134156257230956) (lf 110511187370117)) (node (lf 11879637135) (lf 12214255644) (lf 11879637135) (lf 11879637135)) (node (lf 8560262142083443753096) (lf 112163071557696) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282128667113555558440) (lf 1071946878649925644) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 936845490254913672) (lf 12483584058) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 3557072917) (lf 6863008537417445982238) (lf 3557072917) (lf 3557072917)) (node (lf 62128917192721) (lf 950352988990685192) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488242360368) (lf 747685509006147604) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 119307817394313) (lf 9297996761853464100880) (lf 119307817394313) (lf 119307817394313)) (node (lf 1126004372998078634) (lf 1144016568389681192) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2023623) (lf 950363986388828202) (lf 2023623) (lf 2023623)) (node (lf 8389615733) (lf 12751994942) (lf 8389615733) (lf 8389615733))) (node (node (lf 98967120789636) (lf 9297978751853001097240) (lf 98967120789636) (lf 98967120789636)) (node (lf 106115288670369) (lf 9297996782744185028662) (lf 106115288670369) (lf 106115288670369)) (node (lf 2089183) (lf 90169080578056) (lf 2089183) (lf 2089183)) (node (lf 3359031) (lf 101166210285606) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597587) (lf 3424585) (lf 8707800044979138199594) (lf 1597587)) (node (lf 26940786663433) (lf 7822347312344609701912) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681115943859833552900) (lf 123157516910646) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 107761266884616) (lf 1876163) (lf 1876163))) (node (node (lf 81000833945388945089052676) (lf 13087408144) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288670225) (lf 918844280247222300) (lf 3288670225) (lf 3288670225)) (node (lf 114912724082885) (lf 8855365006862502707272) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930637) (lf 882802288551657484) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516071190661) (lf 7084234350616960499728) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638441930803) (lf 9298059819944828796958) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178546321) (lf 134154579509260) (lf 132505178546321) (lf 132505178546321)) (node (lf 16443662515) (lf 7674728321559367811092) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550627467) (lf 9298077826646756917264) (lf 12550627467) (lf 12550627467)) (node (lf 1024053) (lf 1144027563506122792) (lf 1024053) (lf 1024053)) (node (lf 761883) (lf 14966734898) (lf 761883) (lf 761883)) (node (lf 1148555360443547838) (lf 6789167521225479897124) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 882795696851320965) (lf 3359063) (lf 8781695110963702595632) (lf 882795696851320965)) (node (lf 12550758539) (lf 1008893184392282140) (lf 12550758539) (lf 12550758539)) (node (lf 13893181639) (lf 9371846811632964010042) (lf 13893181639) (lf 13893181639)) (node (lf 7315693637) (lf 87970862497804) (lf 7315693637) (lf 7315693637))) (node (node (lf 1187857) (lf 1008913529518686238) (lf 1187857) (lf 1187857)) (node (lf 92487031319406406334308386) (lf 13825064988) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 100948774286038799349235726) (lf 8855392031758801862734) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135039063399366860) (lf 12751192076) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 3691241495) (lf 810727101253877776) (lf 3691241495) (lf 3691241495)) (node (lf 31339772813337) (lf 131951999451166) (lf 31339772813337) (lf 31339772813337)) (node (lf 102762089264516544363790356) (lf 116009483894820) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1135041812513980596) (lf 11007164452) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 8191210140077751713934) (lf 900803493189877784) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691405495) (lf 7084387492795500675124) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056403) (lf 15973736558) (lf 2056403) (lf 2056403)) (node (lf 3375377) (lf 8707664933691781955620) (lf 3375377) (lf 3375377)))) (node (node (node (lf 22541666230281) (lf 3342697) (lf 107764890763326) (lf 22541666230281)) (node (lf 401421) (lf 864790088797028380) (lf 401421) (lf 401421)) (node (lf 99135754527527676485877768) (lf 9298239979323086733370) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040927463) (lf 134151156957196) (lf 16040927463) (lf 16040927463))) (node (node (lf 97316511015049) (lf 837769597188259894) (lf 97316511015049) (lf 97316511015049)) (node (lf 1482805) (lf 900806791724859422) (lf 1482805) (lf 1482805)) (node (lf 62128917192783) (lf 139652204838996) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943823) (lf 8707601871202370748430) (lf 16040943823) (lf 16040943823))) (node (node (lf 10330573028832560988168) (lf 7084369458605781860368) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105565532881048) (lf 954863182198259752) (lf 105565532881048) (lf 105565532881048)) (node (lf 103367511432038938879508502) (lf 950356289404665892) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523833403) (lf 936845490254381104) (lf 8523833403) (lf 8523833403))) (node (node (lf 1008911880453030032) (lf 1134990677302902808) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12819292319) (lf 123157382692916) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 747685508200841224) (lf 15101305045) (lf 15101305045)) (node (lf 3408159) (lf 127554355527716) (lf 3408159) (lf 3408159)))) (node (node (node (lf 900799099506311300) (lf 3391869) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040468623) (lf 900822184887795740) (lf 16040468623) (lf 16040468623)) (node (lf 99740291179273090748661770) (lf 9298086860234290741312) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957033582820) (lf 792724797103849484) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10403094675) (lf 918844288233209928) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740197) (lf 8264961087021922041886) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178595533) (lf 122605478772748) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192107185) (lf 828750302298963988) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7969822190145161576596) (lf 7600923328666862616592) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227823600260169882) (lf 954868679756480552) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777753) (lf 1044951123436044330) (lf 1777753) (lf 1777753)) (node (lf 139104664527069) (lf 1044949473497514064) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1026919682161262724) (lf 7822257240352062128152) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115624206496) (lf 8855301946572114755638) (lf 106115624206496) (lf 106115624206496)) (node (lf 12986944728738600517712) (lf 91268592222216) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244349) (lf 127554489745446) (lf 3244349) (lf 3244349)))))) (node (node (node (node (node (lf 1138821) (lf 3506497) (lf 8707664936990316838954) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 7379562404179991855128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 581699) (lf 9298059833138968330294) (lf 581699) (lf 581699)) (node (lf 1013431976714764496) (lf 6789194527430081380360) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 10403045515) (lf 3441023) (lf 10403045515) (lf 10403045515)) (node (lf 16040583339) (lf 12482723868) (lf 16040583339) (lf 16040583339)) (node (lf 8634004080183119200394) (lf 9298167925027583557696) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 792726996127137804) (lf 7449976939) (lf 7449976939))) (node (node (lf 29139004497941) (lf 1008919579315667022) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322573461) (lf 7084387480700872769566) (lf 134702322573461) (lf 134702322573461)) (node (lf 132506252353743) (lf 116009617113100) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057660081) (lf 6789140490831622602772) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2080612379) (lf 9371810759746200797200) (lf 2080612379) (lf 2080612379)) (node (lf 3959857181) (lf 1144019866924613672) (lf 3959857181) (lf 3959857181)) (node (lf 6510288921) (lf 1098994318964588586) (lf 6510288921) (lf 6510288921)) (node (lf 1139548161054703836) (lf 15839002732) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4630585349) (lf 3457357) (lf 97868346441776) (lf 4630585349)) (node (lf 31339370061861) (lf 123155503644696) (lf 31339370061861) (lf 31339370061861)) (node (lf 125908377247941) (lf 7379562422871689527354) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 129751499767816) (lf 1892515) (lf 1892515))) (node (node (lf 9961593089371192508422) (lf 98966985670684) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 35737416572945) (lf 13422362652) (lf 35737416572945) (lf 35737416572945)) (node (lf 130306960629957) (lf 123158724870216) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873101) (lf 11811553292) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 954846693886673028) (lf 819734300642738192) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 93696104730989123407757334) (lf 7822347315643144585246) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8855446076609906933904) (lf 1004396184921784334) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 68727329169461) (lf 130851816718356) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10551960965571011592206) (lf 8855446040869469945872) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356244535) (lf 15033172008) (lf 35738356244535) (lf 35738356244535)) (node (lf 104576584825608356753915930) (lf 936856480203276356) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3195139) (lf 8781415881189735350308) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 8707718984583891894322) (lf 9597689991)) (node (lf 3288686605) (lf 102258474024988) (lf 3288686605) (lf 3288686605)) (node (lf 15503777927) (lf 8265069188806141919290) (lf 15503777927) (lf 15503777927)) (node (lf 15638241445) (lf 1062930883167813644) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361898505) (lf 102265520603176) (lf 44531361898505) (lf 44531361898505)) (node (lf 133602945179827) (lf 1135023662652096540) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092566125297806) (lf 9371954909019137376334) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574799) (lf 1071971067906097164) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671546515) (lf 954842291477217296) (lf 10671546515) (lf 10671546515)) (node (lf 35737953542169) (lf 837768490630152232) (lf 35737953542169) (lf 35737953542169)) (node (lf 9003002018649834406036) (lf 96767761342512) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800691) (lf 11141382182) (lf 8523800691) (lf 8523800691))) (node (node (lf 123705863954577) (lf 1134990677302804504) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115691372703) (lf 7822320306140008218676) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224371956932425629850) (lf 747672307484426248) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3391763) (lf 8560118002699601379364) (lf 3391763) (lf 3391763)))) (node (node (node (lf 79791760605869319544422404) (lf 3441009) (lf 127556503011396) (lf 79791760605869319544422404)) (node (lf 7315169293) (lf 1135006070465789980) (lf 7315169293) (lf 7315169293)) (node (lf 128107668971721) (lf 7600959383852160712768) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911015) (lf 801730896981164044) (lf 16040911015) (lf 16040911015))) (node (node (lf 97317584773257) (lf 12214255651) (lf 97317584773257) (lf 97317584773257)) (node (lf 3557187605) (lf 10603528222) (lf 3557187605) (lf 3557187605)) (node (lf 44535388905489) (lf 139654083887216) (lf 44535388905489) (lf 44535388905489)) (node (lf 1974385) (lf 96766553096206) (lf 1974385) (lf 1974385))) (node (node (lf 88520954912905) (lf 7084387473004291375120) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638576115755) (lf 900822184887795752) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777815) (lf 1004396186532397094) (lf 1777815) (lf 1777815)) (node (lf 17114816755) (lf 855781796473192498) (lf 17114816755) (lf 17114816755))) (node (node (lf 1368227) (lf 98966247473176) (lf 1368227) (lf 1368227)) (node (lf 4362592313) (lf 139650057355316) (lf 4362592313) (lf 4362592313)) (node (lf 16980353229) (lf 10738532360) (lf 16980353229) (lf 16980353229)) (node (lf 3178789) (lf 8707628905994274553894) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 8707691958588081111082) (lf 1138823)) (node (lf 15503515783) (lf 8265042148516679974936) (lf 15503515783) (lf 15503515783)) (node (lf 1663171) (lf 113261912113206) (lf 1663171) (lf 1663171)) (node (lf 1013431976446263456) (lf 7674674271766769500168) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 909820593553129611) (lf 810737552788455440) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 855780697633505422) (lf 918839882200645660) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 44535388872717) (lf 138551351017536) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 936842186350477324) (lf 15906726059) (lf 15906726059))) (node (node (lf 46732801187861) (lf 14228676692) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322458773) (lf 7379562407478526738462) (lf 134702322458773) (lf 134702322458773)) (node (lf 132505178579145) (lf 122607358050316) (lf 132505178579145) (lf 132505178579145)) (node (lf 8892402629997261095088) (lf 6494019607249497178132) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2080595987) (lf 8855337954478412857360) (lf 2080595987) (lf 2080595987)) (node (lf 8389091357) (lf 1008916274136809512) (lf 8389091357) (lf 8389091357)) (node (lf 14564368537) (lf 950367285326413872) (lf 14564368537) (lf 14564368537)) (node (lf 14093884496544902529118) (lf 6494001601647080685604) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630814725) (lf 3457359) (lf 104465416306736) (lf 4630814725)) (node (lf 57728185999397) (lf 139648178307096) (lf 57728185999397) (lf 57728185999397)) (node (lf 7822338331541218279556) (lf 105565599039546) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 738668406630367244) (lf 1990851) (lf 1990851))) (node (node (lf 10671497359) (lf 113254932439068) (lf 10671497359) (lf 10671497359)) (node (lf 16174817457) (lf 954875276826345500) (lf 16174817457) (lf 16174817457)) (node (lf 1062970472298815690) (lf 113263388508236) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104396091597) (lf 882806686598234124) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 954862087250813060) (lf 918813493921284112) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9076653869361651925142) (lf 8265096195010743402526) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 679955) (lf 14966439950) (lf 679955) (lf 679955)) (node (lf 139104664576181) (lf 801730904363253796) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88521357615247) (lf 138548129792016) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823350956087) (lf 17046683688) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056413) (lf 1062972121565462608) (lf 2056413) (lf 2056413)) (node (lf 3326211) (lf 8560081973902582349860) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 8707746009480191049784) (lf 11208351879)) (node (lf 7315218469) (lf 113254932480028) (lf 7315218469) (lf 7315218469)) (node (lf 40136939708425) (lf 116560715481146) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 93469226123276) (lf 16443547845) (lf 16443547845))) (node (node (lf 44533509398541) (lf 548904) (lf 44533509398541) (lf 44533509398541)) (node (lf 133603213631667) (lf 16107044892) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523156041) (lf 123159530176596) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203907735783) (lf 1099008059235991564) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6715326495144419672198) (lf 6862999522521609830416) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719541) (lf 927840484519739432) (lf 106115288719541) (lf 106115288719541)) (node (lf 974937) (lf 116012436684880) (lf 974937) (lf 974937)) (node (lf 17114783975) (lf 855777398426681386) (lf 17114783975) (lf 17114783975))) (node (node (lf 123708011454617) (lf 86871619387416) (lf 123708011454617) (lf 123708011454617)) (node (lf 140200686117023) (lf 9298077846437966217268) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389402717) (lf 936823494652559368) (lf 8389402717) (lf 8389402717)) (node (lf 3293461) (lf 8560145024297365651492) (lf 3293461) (lf 3293461)))) (node (node (node (lf 110510650499207) (lf 3539313) (lf 129756331606096) (lf 110510650499207)) (node (lf 11879669903) (lf 900819985864507420) (lf 11879669903) (lf 11879669903)) (node (lf 8560226109437932765320) (lf 7600977398250670227520) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 936838887815544844) (lf 1908841) (lf 1908841))) (node (node (lf 792721505079378056) (lf 1135007169977434147) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 3825639445) (lf 7822230222052832739358) (lf 3825639445) (lf 3825639445)) (node (lf 62128917192777) (lf 122604673400840) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913457) (lf 114358739402766) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119307280490633) (lf 8264979093723850162192) (lf 119307280490633) (lf 119307280490633)) (node (lf 102816351084699) (lf 1080966172666970152) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827015) (lf 950357389318963242) (lf 1827015) (lf 1827015)) (node (lf 16846250171) (lf 1062950677867495480) (lf 16846250171) (lf 16846250171))) (node (node (lf 3557105701) (lf 7379517368183718068248) (lf 3557105701) (lf 3557105701)) (node (lf 106115691389105) (lf 8264979114614571089974) (lf 106115691389105) (lf 106115691389105)) (node (lf 778271) (lf 6789140484234552836104) (lf 778271) (lf 778271)) (node (lf 3326247) (lf 96768163708966) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 104465013653546) (lf 1204363)) (node (lf 22542605918217) (lf 8855355973274968883224) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336097181701) (lf 116560447045686) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892581) (lf 8560145008904202862600) (lf 1892581) (lf 1892581))) (node (node (lf 5167521805) (lf 927831143100301328) (lf 5167521805) (lf 5167521805)) (node (lf 1071961176328683662) (lf 12885426204) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100344237589254090412032012) (lf 8265060189303468556360) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 11408850956) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516071190675) (lf 17047249022) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098977826827436180) (lf 7822320294045380313118) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 132505178579089) (lf 116012436029452) (lf 132505178579089) (lf 132505178579089)) (node (lf 7852679219) (lf 6789203541226405904404) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671579275) (lf 8265060158517142978576) (lf 10671579275) (lf 10671579275)) (node (lf 1024065) (lf 13690830888) (lf 1024065) (lf 1024065)) (node (lf 1008925627771322520) (lf 14161412144) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 115457101795695841518534718) (lf 91270471270436) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11074183301) (lf 3391829) (lf 8781587024572645507120) (lf 11074183301)) (node (lf 57727649128457) (lf 900806791724777500) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 8265042167208377647162) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 936826793187459084) (lf 1876069) (lf 1876069))) (node (node (lf 13892706439) (lf 139651063988252) (lf 13892706439) (lf 13892706439)) (node (lf 1466419) (lf 1135019264605519900) (lf 1466419) (lf 1466419)) (node (lf 61028197556239) (lf 131955086458956) (lf 61028197556239) (lf 61028197556239)) (node (lf 1080994218402152652) (lf 1071957873766367244) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 3691192343) (lf 1134986279256293392) (lf 3691192343) (lf 3691192343)) (node (lf 1515577) (lf 8855446048566051340318) (lf 1515577) (lf 1515577)) (node (lf 1728659) (lf 1062965520469164052) (lf 1728659) (lf 1728659)) (node (lf 139104664330421) (lf 1044925284241702948) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8191210140627843104918) (lf 819738698689249304) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216705567) (lf 7822239241346715402292) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056415) (lf 15571083368) (lf 2056415) (lf 2056415)) (node (lf 3244301) (lf 96768029491236) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3178857) (lf 127555697705016) (lf 1122313)) (node (lf 401445) (lf 138546786926620) (lf 401445) (lf 401445)) (node (lf 57729796874249) (lf 9298167921729048674362) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 107762877497356) (lf 7047274535) (lf 7047274535))) (node (node (lf 10035389090457605750792) (lf 12080021539) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8929043885775664726162) (lf 1144052852273938460) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412361) (lf 9298239993616737894484) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114734831) (lf 792721504877281294) (lf 17114734831) (lf 17114734831))) (node (node (lf 10330573011789929414664) (lf 9297969740255699828752) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105565532897460) (lf 1135006070465789992) (lf 105565532897460) (lf 105565532897460)) (node (lf 974919) (lf 1310803) (lf 974919) (lf 974919)) (node (lf 2056315) (lf 828759099197292592) (lf 2056315) (lf 2056315))) (node (node (lf 1008911880453079192) (lf 954846689523728408) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325087) (lf 8855392017465150701620) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 6493893499862860808200) (lf 6241820701) (lf 6241820701)) (node (lf 3391773) (lf 8560226089090658467876) (lf 3391773) (lf 3391773)))) (node (node (node (lf 110511187435657) (lf 3449251) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040468647) (lf 1135007169977434140) (lf 16040468647) (lf 16040468647)) (node (lf 1663051) (lf 9298077853035035983936) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 1098968476816801804) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3422724115) (lf 13087752250) (lf 3422724115) (lf 3422724115)) (node (lf 7852171301) (lf 7084369466302363254814) (lf 7852171301) (lf 7852171301)) (node (lf 101553901283135817486237712) (lf 1004396184519131144) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312604388730732592) (lf 765699907515662356) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 119309428007049) (lf 9371783738148436525072) (lf 119309428007049) (lf 119309428007049)) (node (lf 1126004372998078618) (lf 900825483422728232) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1630359) (lf 950367284923760682) (lf 1630359) (lf 1630359)) (node (lf 8389566573) (lf 936856485370658884) (lf 8389566573) (lf 8389566573))) (node (node (lf 125356406513826) (lf 7084387477402337886232) (lf 125356406513826) (lf 125356406513826)) (node (lf 869299194036617376) (lf 9371783759039157452854) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1826975) (lf 6494001586253917896712) (lf 1826975) (lf 1826975)) (node (lf 3424567) (lf 107763280150566) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 7158066364012550996100) (lf 3457353) (lf 114360618450986) (lf 7158066364012550996100)) (node (lf 57727649128487) (lf 113259898847256) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747322053) (lf 9371954895824997842998) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876131) (lf 8560226073697495678984) (lf 1876131) (lf 1876131))) (node (node (lf 1171471) (lf 1144003925214478352) (lf 1171471) (lf 1171471)) (node (lf 7583703081) (lf 927851479636181020) (lf 7583703081) (lf 7583703081)) (node (lf 130306155323595) (lf 116561655005256) (lf 130306155323595) (lf 130306155323595)) (node (lf 8389533805) (lf 936845484885409804) (lf 8389533805) (lf 8389533805))) (node (node (lf 117108257235077) (lf 7822104113566684741648) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772796967) (lf 7822338308443889827870) (lf 31339772796967) (lf 31339772796967)) (node (lf 132506252353681) (lf 1728524) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577880243) (lf 107762072190996) (lf 16577880243) (lf 16577880243))) (node (node (lf 837756402512576650) (lf 8265069165716397735952) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8389042205) (lf 1008922871206674472) (lf 8389042205) (lf 8389042205)) (node (lf 679963) (lf 1062965522885083192) (lf 679963) (lf 679963)) (node (lf 1148555359906676926) (lf 7010528450110397169700) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 9003074054247129382960) (lf 1006706695)) (node (lf 15772115115) (lf 10603446300) (lf 15772115115) (lf 15772115115)) (node (lf 15503794375) (lf 8265060181606887161914) (lf 15503794375) (lf 15503794375)) (node (lf 7852564549) (lf 738671705165299724) (lf 7852564549) (lf 7852564549))) (node (node (lf 9346855575561) (lf 10603487262) (lf 9346855575561) (lf 9346855575561)) (node (lf 92487031301390908245950482) (lf 1135020364117164060) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644900102929465358) (lf 116562057658446) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 1044942872669356044) (lf 1957999) (lf 1957999))) (node (node (lf 10268893331) (lf 819734300642836496) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558569) (lf 9298239963929923944478) (lf 35737953558569) (lf 35737953558569)) (node (lf 102762974726248130400632852) (lf 122606553661476) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041812513849524) (lf 792724804620124198) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 88521357598865) (lf 918817891967795224) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953575611) (lf 8264979113515059462196) (lf 12953575611) (lf 12953575611)) (node (lf 1728667) (lf 16376389748) (lf 1728667) (lf 1728667)) (node (lf 3408145) (lf 9002812838871671652388) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40133852274697) (lf 3285391) (lf 114361960628286) (lf 40133852274697)) (node (lf 892977) (lf 918833285130780700) (lf 892977) (lf 892977)) (node (lf 99135754527527676485861384) (lf 9372026955618059157562) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 1310732) (lf 16577798375) (lf 16577798375))) (node (node (lf 114908697059465) (lf 878304194132918326) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825639475) (lf 918821190502776862) (lf 3825639475) (lf 3825639475)) (node (lf 53331750412305) (lf 9372081013107238862932) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718439) (lf 90169483231246) (lf 17114718439) (lf 17114718439))) (node (node (lf 10330573028832560971784) (lf 8264961079325340647440) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1531963) (lf 12214255656) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 1004399484933111844) (lf 1777875) (lf 1777875)) (node (lf 17114833147) (lf 1044931881311469616) (lf 17114833147) (lf 17114833147))) (node (node (lf 303139) (lf 6715425574329711493144) (lf 303139) (lf 303139)) (node (lf 17114325175) (lf 9298167918430513791028) (lf 17114325175) (lf 17114325175)) (node (lf 15101305037) (lf 792721504474628104) (lf 15101305037) (lf 15101305037)) (node (lf 3440927) (lf 8781713118765142343716) (lf 3440927) (lf 3440927)))) (node (node (node (lf 900803497552822404) (lf 3416479) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12819194023) (lf 918836583665713180) (lf 12819194023) (lf 12819194023)) (node (lf 13893214411) (lf 9371873836529263165504) (lf 13893214411) (lf 13893214411)) (node (lf 1080992019110461640) (lf 828753594659684364) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 12013707411) (lf 927851487487967304) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 8855256897381701435422) (lf 101716973740181) (lf 101716973740181)) (node (lf 114912858316945) (lf 14161281036) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507192074417) (lf 936836693356052500) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7969822186296669536392) (lf 8265006115321614434320) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 532539) (lf 1008911876090232872) (lf 532539) (lf 532539)) (node (lf 6510288981) (lf 1044957720505810986) (lf 6510288981) (lf 6510288981)) (node (lf 1139548161054703836) (lf 1071971071261786192) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1368103) (lf 8264979098121896673304) (lf 1368103) (lf 1368103)) (node (lf 869299194036617376) (lf 105565330604086) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1585320401457348696) (lf 6494019600652427411464) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244351) (lf 129753513033766) (lf 3244351) (lf 3244351)))))))
set_option maxRecDepth 524288 in
private def p28011 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5fc08e801ea35b17a42e7875923590cb61b9826b06570cac2bc832ca3bb175c08491db8266448a1bac375035147663a891baa3af05148eac58f02f946ee2fa91baa3a716bc2d88376a26317dc898511187aa444288cc1a922320fb28a3c5b10b52451a8e8c077216d473e2f891aa80e701cc036801ea39b0acc20051cb8a56104c29d51c98db6471a41ec883107a15728e3c74b0e9e18d28e2c7830f0a1a248e1c6490d6d47062d291368a8f163c2a351bf8be214642c886069013202c404482f90d620ba8dec6af0a2e12ba8ddc75f0f3946e602f815ca36f1cdc2f28782a36b04240ac517d8bde0ee48be51b3812a396a8d8c355080146be1e183fca35b1e448a285fea357147c30650898bee0f6c84451a98bc2182a8d3c1210a8d469685e91a48bf7161427785faa34b0f441bb8379059e44ca8d1c3c507f546863b08782a33f142c264519d8bbe144c303519b855a0fe28ccc55902ad465e02f8156a32b0f2c1fd4f7788263dda8c9c6a50ec61dfa8c8c64703ed46362fb918ca2fb1d648be9080a31f161427885fca31b0f048445157816242aa896c5d12259213e05781dc8fb7200c403888310a21f6c42791570351462e2d885c50f0d4436298910ca31344b4099885303521f9640587e4a30f177c28a8608a30b17143c15183864a1fde43b87f6a30317442c3912d02b245fe42587d590ee1f528bec183226d45ee2f091798eca1e0a88bc803100e220c42887db109e06a42ce85fe9103445c44051778bee0f5c84451758bee45ce1eb9112a2e317d41e781b70b8a1e728a5d14b0fb545be3b487670c6945b629a87670e4545ae320867ea2d317d43b583db0f45459e29885e30a8d45962988546a2c7107c2a151618c821ad28afc5310a854576428884ea2b703fc16947d38fae1f4a84cd09902b1020e2fa83e10dae1e82040c081000a020a8acc5e10f05455e2a885fea2ab1b6c36f8634a2a7017c22d515185060dca8a7c2c306e5453616183768d9f1b2c3678634a23f17b488f514b9106211a8a4c5f7078e451e0a581b6a23f17fc42388830fb6220488f51238b0614ac8915145908e450e4418880a2830b0c197513f817e068a89ec7652277179c3578784a27317b43a483af0f2144de2f6874907721e4289ac20d226708fc31a513187a6052c844512f841a0cd2896c5870bfd44ae1ee832e90fb21fc43e512988be20de41b881b90fe206a893d0ad21054496295857f0a7e42d484151238a7e0564890c83710fe1f4a88fc1a90ab61e4288ec3d90f3942b6856887ca23705140be47e390a21f8a3ebc87f0fad44663ed91179106200a88ac1450ea20cba889c14121111af62f886bc8fd7065c0db47b18bc6107c2a2466b80ca1fac43c87b08cd319ac334857aa2231dac3a8879ca217442c38e801d0c69014e0f3866b00a543e62bb846c8ff7190c33e47e98116171a308c6490f05080e38290f88403077c3fc87fb10f2217c3f587e904060804308800103e1443e0f580ff060e437a886c5dd0a8d442e0f583010e3a0b5a3f3d0f50fcd43a632090e887032d245a383811485442632f8634a20f110400f441b880a14e420d50f98c8243e2882c6410cf9014e0298210a2071a2435a5101833a066c00f50ff877e0dca87ec5e70f051e963d28002a1f7066c1bb487383c20c7c15e47a78f4e000a3f8c64d0d691076202863f0a721072253c58d0a8d128625384a10b8d1eb643c87f08e57170425741138e56044c3d688728f031e042d78788a1f3198c33e4435881610d287bc0530af543660f290d8a1eb21e43f550f383ca00ec32981faa1e3197433e50ef8d161a342e341fd83ca194438e81fd00120b5a15dc0f7057543b60f281f8a1d7102c01d865308611f3e205803b0ca610ca3d6c7ad0f9d43a635b90e78c4219f2872c68f0d6d438e3f687f390f61fca870c03703eb07940fa44b38ace0cca256c4b30b5a12b23dbc7b7102321d440850df8e3a0b6286ec1e50076194c0fc50db8d2a023412050d98ca21c7416c800903f91af62ee858b0c111ae635c86190d79435e3de90d591061f6a869c64b0efd43462ae87df10ee20fa664cb3d135a028466450cf8e3a0c143a050cda0a60f9c82f50cb92aa279c02f8bc8a193010432b8204a18f18d436886b68d0b1a1458d481f90d6207a862c5f10b22146c304468595ce19c459e46838d0a185c34150c3843e084c6f950c18be213ec23f84c4a17f17cc85350bd8ede1db431a50bba12a06f423ac197003d11be23a856308dd42e62ca817ea16f16540c050b5909242ce43f8836a16317440d185fd215f1f5c856c87f1091125e23c84968aab156c2aa8790a15717cc21e847f09f21312854c5f10a02429e21e84c8a14b1dac3cf50a38be214342ef8606a1431d943c3509f88fe12a284ec5f50ea21dac3d1828906f1426e6fb8e070446382284cc7db11061f4284bc5ef03261d740d583758f22060e3f18851111505e60c1856702f10dce1ba85c506e542560a381950379424e321867aa1231aa4847c6b10c6942361ca837f1509422e2f78187210942260cc81b6a10f236c46c8634a10b0eb484050838bd215fc2e585fe868f420c1a38bff067a2f12841ca0913e60ce44f34347868e0d045dc5081827a06a283fc5cd09d6125a83ec5e909ea161c301507b8b9a17a427590798b0e17ea83bc0ff05ad) (ReplayFast.packedGroup 6 0x4a1629e90b3109217f2924c5d30826492429e5283828e007a940c7590f2149fe047801e9ef3104c7bc527d8c9e10c278ec4131e391d0e23f84c28e7f1d0c30d873ea4f71d741d98374a4f310e423c84bca4ef168c25e52758bfa42d429f5273828e040a938c54b21d60c62863c6990f011eae2ed8109236a104c86346158f561852937c7510f391ba637484baa4b744840ab519f8d2209028c7c75f0f35460623c84baa24b1744934511785860caa885c0390861432605791e8a18f448429e449f893e171a861c6c7097542ee322842ca16321843895097887a11aa83cc34320f1220e01880350a8921fe0a6887b809a15ea43cc5dd0c0d21de01b854890eb125425d882b104521ae2f5925a8a8714c42a148618d12431a42fc5e9230121762f491168fb717a43ed48558bee42ea422c5e92161210e2e59124908307ac885483f876e425a413c5f3233d20962f4918e8577087486141e383c60aea3cbc225219106ae2f781aa8c0717a430142bf83c60afa15ec1e305790b060f182c0840b0784102420983c2082220cc405083112f62f584bc8a7f14ac29f453b8a5614ea300c5e90c011e462f68790834f17bc0d341ad8bde06b23c9c5ed0f251e3e2f6878e898317b43cb44bf8bd6130225dc5eb097507c62f584be83bf077c0f847a990ea1ea23e5c8750f951e9e43d87a6901f21ec407482190d6209a3e1c86b0f851ebe43b87ae81f321fc07c480190fe20922d3c8830b4d11f6400847c8877200421d48179002218240ac80110b91f3640088148f6721143d947c790be1f323d2c8790f49185642a86148b4f210c2d3455d908215723d7c83f0ab911f6410847c8877205c21d40f98f8e03e2001c7af00051ea63d48002a3db1d740c991eca4db195c103c1e1040d17ee2f485faa4d704f40d4c5ef035149a62c385fd8bd217f28b1c58d0bc6458a933c141036d1e562f68794a10b17bc84251f38bca47ca8c3c5f1230d48be2ca922ea45b140c91652658ebe47da3f5c5f70fd5498e0e891cea2b707ac8ad51a98bea46a220ec02d0839433e32890cea1bf07ac86f50d9860a43620fec30503f942962fa90a483f707940fd442d881610b2219c40b08651c8e29a8722820714dc08141f783ca07da108c1e7042118362f8860c8c1717c430546098be21822303c5f10c0d152e298854a8a8b14c42a245498a621522243c40f090d10be205842e8863102c21844c58be61312307c5f10c1d11262068448848307a412044c78be6131a261c5f3098513262f984c8899717cc26547a38bea1e8a3cdc5f50f351e7e2fa879e85b307ac16c42db83d60b6a16bc1eb05ad0b4e0f582d285ab07ac16a507783d641da0ddc5f7037506d62fb81b4836f17dc0db41b98bee06e23cec5f50f391e862fa87a0a497164492551e987a647a28ecc3c923b145b63a5916ca1b707a486d50a38b22428a84ac5f72129498605890c0a4bf052c1ee81bd8bee06f292ec43f0af5496e0d385a3097941e609b85870bd205748bf9078a4b311fc2575257841a19b292ac6230cf947ce298873323e5494e35291c6a4a3197c34047898d561cd43c4524f8be610f42bd524d8a723652925c5f10bbe143430451f58bd20d0c8fa4867830e45f2428c6f5103b219c40e482990a220a28cec5f12339206e21c849708b6206c412467f8c8e19fa88ec5f50ed64472924c83708b144b62f4912ca48f0b0c8e95089828242222ffc5e90bfd49160bd92438aee11ca920d0dd0621444e2f881c3222548fe1a8812123ad48f61358372a47717bc09981a8a32307948c852398faa0572440c88107d948de3b187610c6948d643b881ca4631aac918480b8ebe44ea3ecc80b0fb148ce2f091bea30b16c48c252318d4a18d2917c141037e01dc0bd522d8db2429a900c75f240148ae3af83e123ed48a62f891a8a44f1d742f683b50e921e42912c5d10eba06341db911fa23e15442a78374a35717c40e391aaa34f163c8d3522390562062853c5f70172429a29ec52b0a7948862fb85e10b26070c305521f89d63b222a1c54322c6108c35b521d8be2182c303851f03a5486e2eb81092245486603080d8a23317bc88c52178d12471a90ac43908b9484e41587bc90cf21dc43350c5839a4312908c1e50625483e01b812683f30c4c0fc83148f57000c42287aaa22b0f5488a52078eca481a906c5d1030e46262f79188a4170b0c1e8815f033606748ef51a78e6e469a904c13302b1151e29885e50a8d481e1ec91f6a10317bc1dc9080a40b08e46fa52038a56041429f5201874a47da0fcc03703f147fe03b80f4a3fb15dc0bd47c590161f12415c8831055057e3b2914c82ab057c2a88154a2e717c40e19172a3ef17d48fb51fb89be17442f4847923f21ef43e1888310d620ac42684bd0a9a17f28b1c53122c547e604a84d501a91ec629887b0a3ef1b5c3cf486990d621a28fac137230144561619114a3e7108c2a144a78a62179439b84a68feb1fd444191f190060fb28dac5832369469e29885e5234d426e7f68239213547be2f38784a22b0d4488a509d87aa066484e91e8a3db0edc1bac5ed06e947ae161837305060caa08dc11b062a1cc439c86348237048c08d801ea3d317dc0a581990379479e2bb8575065d479615783f8a22317d488851e388fe171a8f0c6990f0d477e0a2835106560cbc2b280730416)) (q (ReplayFast.packedGroup 6 0x17f29f3c38f17754f9601b854aa7c700dc01d8544a6534ca42ff53e1874a48329b6d36d10914f7e37190a4a5871f7404a85db2585272e43389caa7bb1c749edc6490e794f662c585dd27a3457c9e89164a38b49948e242d585aa1c8438f879ca7af06640ea53d58e7a193c2a253d3a2ca457c07f93d1807204929e7c5af0b620de29e6c38f177d060e1dc818325f54f2e29387b10a494f2626484c70aee170c0de47b18b1a1ec29e3c4ed012a3a7a9e2c1a11d3511d60a381bb0372052423a53c3a38e1e829e0c0ab015a007a960d2c123694efe3ce91c9a3921e7a9dec5870bfd4eee3b583c30f394e760e2939ca72f07149cb53b9878206641bb53b7833206e29c5c5670aee11c2989d31324d53cbe31487409df73bec173938a9df73bec17a8f2ea76b0a240de51ad8e9246b20a3c195028e06da9d9c72710854a1e2e59286864b1d241925273832a49ca9d8c3c103714ebe1748324a11f1a2484753ad870e318a863c57f0bae13ac04a85fd108a21242d1880121661264863853ea75719cc03287b310b54ea609b885ea74f1d941bb5363826e4d8a984d1bb0ebe1d2c3c193090f094e965ec9283873e336a861c149250520e627284790872430a374c4e508f21ba441c53a3815e06e29c9c5df27254e861c38b0aa13304242c1818721314e7e1df83fc946b04dc0998a34a73b0f2c05781baa2e34e7430585650ace45c20acc33702b14e762d885af079e4adc1e7879ca7370f2c0dd53618bbe4d829ccc5910a36183a2aec5eb087215729cbc3c107f94e560c3923aa727145430653918b221464307538f8c521ada9c6c3cd0f414e2e1728ef2a13304f484c926aa7130a249b5537fa6fe31629b5d36b271239941288f98a713091412e8e6281f703ec0a75387a68619ec9c2c6230e814e0e01b93818ca207ea8edc5cb23b54dfe1d98b3aa6fb04cc84c923aa6f71d843c25379807210d29bbc59b0bfd4dd609e8137139d118623384610af54dce330865f0af5283e9b8857f0b06160450753719446161c667536f8ca21d029b6c80109314d0e3219342a6d7092c12b9004a6d319340fd536797b60ee45db5365882614f29b1c13316014d86289860ca6bf16443054ed79c5a37540658ed6a6bb13d4300535b8ba2061c12e81a2a6b3041c42f53578e6a1e02996c10726594d562f085130d5e1cac89d509f8d5e427a923c3bd248d4d4e8a5931482ab01740aa412f8bce1abc2544129825e0024094535189d60254422534f8212217a9a6c0b921554d2e0ea82b307f14d261d2833707f14d1e28b80f0a6171d7c1e1930b22f147163af83f1238a46ec3c187850d5219248e3513f800e01ea41dc3bd069e0cb23ecc133030e160c08485d7233214fc41a883b21aa1f6489f81a6a18f1c9486351358e6a44d29a2c089003d4d0e3208780a68302e4265533f878e0d3c8f482c306560a041b9533d8d1e1fc299dc5070db21c4a99cc75126414cde95584bea66b16b43035333869e4cba998c71d0e814cbe1e291e4a65b0cf40ac532ba1064ca640f8846a64f103c2e35325877a0fe2991c6510e754c8636b87a0a63f0f0c98ec6d721494c6e42987c501ad4c661579317877e0fe298ac5cb0bf91b5636a84c2a627452c841418383061e528e2c75f07e247143cf53118cde1bd2987c3cd0dc61e828a0c5670aca0ef48a051238266042c19e815922461f442ce90d521014c360cc815ea41f0b0c0af8315062603f4907443b83260edc3ae911e800710ec001530b8f0a19248dd92170f3d4c263248740a60f0f343ce432d85860cb41fc52c981424b240f85305847e0de2981c0a101a54c0605081a6a0f3017483c52ffa06614e478a52fd8c9610c297dc18721014be60c381a8889311242bd527b827a49ea97bc0a1085d4b4696881a6888b111405b90c08ddb47e43768498a127190c84986230e794bd634e8ed0a15f42bc2ff52f3828601f2978c6af0d5610c2977c76b0f454bb60a28180a5d710f426152e9a2ba1802929c6ab24a54b9e23c85a6a5cb15e40be518188724602942c5cb0afe138c2099284a50f4a1c29f44338866192c25752e3837a4b8605980b5003d4b7e27e847f251d427e27e909ea5bb1b6441352dba29617f296cc5630aee05fa96bc47f09954b563298434a5a720bc42652d18ab212f2967c41108e14b361d9819324d54b2e36384bf03e21564964c5a3034d4b1e21e8524a58b450c41587590d8e1e3c2ab84bea5871f5c0d152c1a2fe449295fc57509954af641788890f2944a620985d3225214f295dc6bf0f1d4ae636c84c2905b1f5441652b78af206da92dc5032535466692d853e88bf117c22e853923314ad62e084b0a4f7064c93d52b380f64ac60088124a55f1dac3ce52ad910e04dc3d752ab905e1f82901c72524054aa695390910f0d4a9e3a682c70e4516862d0878ea54b16943c851c1847a0de240fd0d522864704840455d8aba207c22e48798b1621e2951c03520c94a860cc81bca53f005c092486b8c461cea41bc8370a7520b63ef882d10d54a7640088650de54a6e21e84c4a533120c255442f887212f201ac035085d4a5e023888300f54a5632486b4a52702c426352918266061c0d3528f8db2131a946c7590ef142d685a853aa51717442ff81872513211c86a81a6a28b45142ff5287a16621242ff4839882614f424a88211071) (ReplayFast.packedGroup 6 0xfe48dd874b0e9e3a347d0864f05721a247cd4a0f8aea1594507464f8c96193c3c042b985aa0fe41fe91c50bc21d7c3cf86e30dae228473d91bb0e961d3c7d085750aca0ae4507c47108d603a429242b985aa0fe41fe91c50bc21d7c4508e7b23761e7c746868905724764507921706b205cc6fb8b55129629545cb8ba718aa2e8a507c75f114239ec3cf82d507f20ff48e285e10b6246ec7468689066e0ae42bc91d906aa283c9c481bc941f283c7d68fe31fca3eda7f1c22b043e09747304df79bee08ac10f82371bd137de7f38231043237da7d4cfa91fc53f9ea008dec9fcb098c10c8e7c9fc73edc1318ea69fa73ed41318ea49f5b29545cb8b5f17462e444ed93750f553ea612b825d1cf13e869a186cf18391a263a58f9f0f021a24a074f9f8ca20c2c3a04f9b9f363a8412b8e709f37098c12e8fae9d1b1d7c2f291b721a53a2674283211d7939ee2f386b10f090b5616a88a09ccf399c12582631d11399e7cd82511ccd0b5616a864d28062dae5b48fa904c63a5a5b4c251049639e2471c251049639ba464ce8f04c63e82463c31901fe0b6a455ce5f04c63cf216ac0130ebe1e7c8ec87850f021cd43288271279e0b5475448a1a3761d7c8e446db8db609441318fa48db73a4c1258e7285731d7c3cf86db2376471c3af879f04ee1d7c8dd874f0f3e47641fc8283042200149b581f50616006e3268780802746ec3af879f11561a24a078013050609dc9b5401380260ae43af879f056e09c41fc8355066e07a48db801b06ee474c0cc88a126161e0c9ba88a3121e22d4392921a80370ae43af879f056e22ac344827107f20d548dd940f236e09044628007002e1cd4093831680271d7c3cf91bb0e9e22ac7cf8689281e004c00d82b9056e1d2c2ba856506e61b5c3718b59118e23d462d88f7238e423c33887350c962da461d48c7a3761d7c3cf88ab0d12503c00982b9236e0adc3a7874b23b2232446391c7211e1cd43c183130bc20cdc1aa88e296d31e0c23585e10a4a0ab49b54b599f2a092c7f248e396d22d645b78b6b148e2db44e988bb89d204dc96040138ebe1e7c4558689003646ec3a791d906be238c00988c5042222ea471c35f0ebe1e7c455868900360ae48db82b723761d3c8ec87350c9a0c5c189835511ba084445d824111bf001c00b812691bb0014008812691571d7c3c285e723b246ec3cf82b900361e0415b91d30e6a237446281ff11560d8447448ab8ebe1e148ec91bb0f3e0ae400d8781056e474c39a88c511563a0c1298e7a91bb231445588bb11ba237c36582b327f643b49b548df98b61a8462148dd9fce09441298e8291770d941b08fe291571d3c10886db0025006e3af82b9056e46ec3cf91d9003622ac3c2878123a61cd436d832306c2237446f91c691571d7c3cf868900360c8c15c82b723761d3c3a591d9281e22ac1fc83130dfa09c439a83730d6e0d8446e88df211d22ae00d832323b222845f983610035228615c8355066e1d7c8db82b723b20ddc1b991d3033207a43c1930b11761c9447188a123ba22aa00dd1bb0e9e1d7c3cf801b1f5a1a24746940f1f3e40ac12b8fce9f3f1be48824e8d80363eb43af879f0d1246ec3a786fd04e23a349fd8f9e9d1b4d0c3268e8c9f5b46ec3af879f056e1e148e982b90f021cd446281fe9f3f30748768e8da026092c7e748c583d21a44a05824083ff07fc80a82511d7507fe12982691d19006e3af879f1f5a006c13882b90f02476481681ff1fa2094c7cf41ff861607fc18f822316bd006e3af879f1f5a1a2413891bb0036503c7e941ffa0160944756401b9f5a0adc1b9801b04963d3a00dc21903da1d7c3cf868905720adc8dd856b23b217d41fa831106261cd439b877d27f6006c09381c103fe471c00c840f033e171a0ffc1ff118a0c7c825541182ce01e2009c013002a471a816c26304963a327d6d1bb05720fe43af8fad0f3e1a24816940f8c9a4fec876502da05e095c7e94fad8f020c2c7d6825704be3f427d6cfad04ca40b2a06c64d21d9502e00c91c6a4eb15fc93a54098bfa0364a03c7c510a550160e081b6a6a715fc9a954038ebe09c43cf53f3812a0362984c4fb0c0d3ef60e7922892d719440fb48e991d2026c049896a98ab043c8634c1da68619f253fce4f0496392a474c929012e29fa15cc2b7235e476415c8bb911d223b48698fbd0bca17842f38c17183a302408790c72612258215cc2b7235e4764a0182b911ea23dc54390d30bca17842f38c4f18aa310c08790c712e64c26156921787fa0fe40e58358a1a746ec2b2875f0f3e4c243c290d3242d46be8dd85650ebe1e7c1b991d303d21a44984930b27e6102c1388545235e05a41fc5403856e236c46c940323a64c2aa01ca6527ff0e2c5e053f38aca1d7c2f293f321a7179439990d322bd4fce9ff801927e5412e82583231fe94ffe2f2875f238e1ccc9ff877ea80308947c74fbd94ca2a1c15c8a7498ab2f7462a82b918393aa6a008fbd049e09347544fbd9f7a09547335401a00e3e6c1338e88a7e715949fd801b238e00549f953ff8aca4f448af864b003522a645480931121006e00d801d238d4ff632681f6a7f7002c00691c6a7f317742c5860aa7ef024c4b753f58cbe1d529f9c125003e102c2a253f183e216642fe53ef820a1ec29f6c79f0f421d3c8b753eb8b9a17f29f4c5cd09d2))) (q (q (ReplayFast.packedGroup 6 0x16d44c38fad181916d64af895b07d617d406f85f3127e31fc2f88c890562323426e85b51a45256e1f58d2101be24fc4ad85f50be631fc2f88c891b320ac45c38c8d09ba16d46a08d5101d634fc67982211536352c1c58c13186516d62da85a901da346413482631b5e4af46b0495f87d6037c49f85f5074a16e42db895d86f230cc1c58a9a92b717d42f98c7f04ee09d41358d271b0a366425a8d4501da35ea49fc0df127e17dc1f58b10927f037c1d283eb076e24fc8478c2e927f0ee41d285f30b7216dc8138bf906f209c4137893f17fa0ac44ae80a11a5d24fe2f883b917f617cc5fc86c709ba35546968db1014203b44ae40df9a420e941568aff01be2ca47f3895f076e0ee45f6895b181a0fd45f8893e92bf0e945948fe7055e17cc2fb8d8904e22bea06fcaff12be348406f8b2984d6362206fc2ad074a17d47f38b29165a306c26f8c0d07ea2cdc15785f504de35ec6b98d6706422d8c110822319ee037c6bf4c1b92ee0ecc4b24c0da35e09bc6a24b2d8be617d45968c4c965317d42fb8b4295ff17d42fb8aff168616e42db83a506f209ac137908f055a2ca459bcb37127d2bfe2dc85b7074a0de4135826f04e2423c15782ad15fe0ee4594893f8be634bc6b58da1181a3e8449f4c0d844208541118cf895ff17cc2fb8afb95fe303457d4aff8bee30348168afe981b2ca459bcda1064235aa594c3f51ab1257e15782ad1a420e942f985b90b6e17c42fb8d9d211e0de4138826f04d6331c4af8b37205a2ca24afc5f30be20ee460d8c0d12be1b1c0508d2c998f17cc2fa85f10bee2cec4d58cc7183e028469283211a520fd46914d9d855a0e942f985f50be217dc6ce8b3b13564dfc6638c1f01423f9c13a826b1a4d367615783a50be617c42fb8d9d16122cdc59483b50d8e2bf47f3827704d636126cec2af055a0e942f985f1076e0ee44b78c53188e2fbc36380a11fce09dc13a8d2c9a4309446904bf187720abc1d2827d04ea3f9c5f6902d17e136662f985f50bee2c5463f80a1130d34061288d009abf07ac0f4837a8f2f1a5c31a41e183c21e5a609c5b90b6e0bf460983769a770e5c5c94d0f872a0e5c52b4cf99ac633e47f18db69a0b36241258d62955f34ec6ce8dbf1ad634bc6de80f70e2e010c32d82bf21c608222b9cd89049a3482160c717058111a62348d0f04ae3412234c26304ba357a1f5c3eb1ab20f942348d991a4216d42d485611f5a03b46d982631ac60c2418590dd1a7636fc8b28dad0956068429c848f155d11a612e8d2087d70fac6ac83e508d215c469082631ac515c62dc85b71f5a039c2b983030ae14c560c9923a9fc7191c98545738be215cc2fb85611fc54c2e01990ec8ae315c4609c26d06f515c62b885f50ae617dc609446988d23692981c6210d6d4af616a927ba1ba12aa90dc7050569485e25a897c88d30f9c6d040df8be617c423480df0a4d47260d0853909262aba8e2c625041e007a8ddc663042146be0508d22a04f17d42fb9027235e2c1c805d00b162946be81385f50bee2bdc6009187876e2faa8a6d235242934fe6a08d3f042e33ca869c3f31ab13f9e2b885731fcd423e2dc85b72299412e018807c8fcf1d2493d42058fce0812816c6c71b7940ae2e7843aa04f17dc8138af587620ebc1d58af4a04f17d42fb902717ee0ea458250278bea17dc1d383ad16190fae6d083eb1b31404e1db8b86960f0ee41da8b06a0170ecc6194c1387c609cc19842078082081a102c04304092cb62f985f50bee304c59683b515f5304e2f985f5076e0ecc6094bed8be617d462683b917d92dd61d88b74840b196c1024fe7869e0cca7f2c1870ba2068a5ccc4df09ea2e627f1c17f03ad3f3e2bf93149f5b17c42fb81d89f4302845ad4f178ce620543f74e178b26182a6f8cdf1045e08b470b4df19f9e08e46f847b7845608c4703409d805610643db809c9d531f343da4e8d9d1a3c5c17a8fb89d1b0b9c1728f06920f0f2c483485f820e0d2442f4df38b2607348c34c938872135c25e4b9789ba07c2483c1c52745239605c91e8918b0ab40e583f6917713a426e84ef19251b463688443098522c626a9302810f03f4043801e91131614301487389ba1b1c439878f0a9e155c2fe92d3097521ce444888b105e457425d854d0bf920e636388390e924af2420c71710e50b56347864d0d6d0ae607484aa80271d7c3cf86d723761d2c420878105aa0ae430e875f0f0a17943a085e70bc2004c3cf91d911620cdc1aa88ba91630fe4006801d0c3a43b413893cf05b63aa2420c8410bce22c245ec10923e922ee47688a3121e241448988b511762442420c84111630b5415c862b0c3a499435b48a191323f1c7ca82211be5226644c8215045a37ea44cce11042e3fc2420c75f0f0617d416a82b9081e46ec2b585c70c3a004c3cf8841118a0dbc13891af07f20c2c81382571f81210616a82b9001a1874876875f0bea0b5415c840f237615ac2e387830e4a102c315801d0c3a004c3a7874b0af215943cf91d909561334733936b10820b5c16d829907f646dc183819901da22647de88ed1146243c45a937511a20d0c90d489983324f5c0bf80571132227448788b50b9615fc049940891331afc47288bd1162226409e809301b21ef486a882b25921b8c483468990d2213216ac1e903ca07ac0098e6685731d7c450879f05aa) (ReplayFast.packedGroup 6 0x42661dc9098a86f1a643c25435a2ca152c2c690eaa4e30a7c93854339eaa094c7c3543181fe50be01b812c80ab111c02a542d84ce3d82a15c41314e12dd62f3942a87530ea45ba527d8a8a49f48b2542b8d5e4282a14cde71e7a085c7a34d73822e35caa07c595023e503a57ac3b115e9473e2f091ce9aff1cdc886406f80de05346bf542794d2042c564542583d607a41b952dd81624b72a11c5af0f3950863fc834ca83f068472f445b8872133c22d541d87b24292418c23d052d1f96325864922bd185641887e5034d105e20b8614a837188435a4c35986a13bc26b8c48986b30d426e8c388c5b18b435a51898b9e4622a0cc133027a27d2a0bcac71552104c55b4d73833635ca219c4330955505604d8e5ea383470400f54138c3a007aa02c76b280950462ef85130c11252614d82a10546252288dc351223542162cf9084a81f109444193e3007946062679180a6db45549b6540b8f5a078a213c42718255026240823f0d2d501636b936c9ecb3d946f382291e794b3e21b92cea30f0ee48c3538988f24e22773cea71c1602fc773525d8ea649729d1c0a108f24e8aa01c88302fd0f563a883d525dd10b6325842ca8031cd43978634a7f7141c43c53eb8d42396a9ebc5910a02181a9d1c1ad25564e221efc75107be4c82243c695090d4e3e26a8496a713135425e52f789ce11e497b531d87b24c72886c58b2219441e2069106a7071d941bc823f0d6d4dfe3de80d4a6f3192c320846aa6eb20141f6536d8ea20f7c3d1536589da025c9a9c6a109311b3e367879aa6731d441ef87a0a65b1cd43979154a61b0bd47e553098c3a18bc39e52e58cd2084296ac61d0c4a19f26ccc6250c5e1d546cc52c786660cac3a682d8923f275c030891ea57b0efc501529b80764b52949c05f1bcd49d6327842ca1cf186487352718d421bda463c8c706251dc630c861b0ee149be07f82d8a4933f34125901098b3186c9c74c1f8d1e09025f7cbef076e0ecc60f4bef98b20ee45f751fd8aca159c1984df7878637dc30551f38aca159c19751c5814212f28d7c3c924dd45c630c86290e7515862b085c6a2db13449f55141816242fa894c6490e75447e1ac9318a1c71d7c3c250d38a161b6494950b581120a52823c3c3214940b61e483f889671594259502787860fea80ac2af07ed401e1e483fa9fcf0f2499c4fbda03e094c8374fad855e0ff26b5c5031ad53e861e683f89e5f11c4963846e9d4b069c04f84ca9bef15949574dbf8c964de26dec4e3082642d42fe4db7898e132c21e85289b6745942c692709b6307bc79e4daf8c323cba5fbc1e50621263e271898e8a871e1c2c68542961b220c0bd4af5875a0ea45fb445995ea11645864dad87a2445a6d2c6a10d463172414c82910d936867d8824b200536766ce901506ca411a6cec36306c2401a6ccc40d0a6615ea6c4c6a10de5361613b82730f4535fe056820b088135ee136826b066535ce16481029a5b3a9429c8e42986718843404103827e040a582c56525c9267e696821091c7050c02a477fa7fa07dc328877e906f158c8fe44418882015234dc0771866238a22cc3a9160901ae27684e909a6267a034c83708b10006034800100d51056272869b082a12526b5c6d925d5359e18c83110e3a0b6a6b0c3d7276d29e605885058a0a4a6a1d3c3ab074e29e26acc14b07ba06ea6aac6c709a61bca6a8c5d326c9352e31381e703d218b43728290960b0e9c1d58b049a8b17449944d41826e4cb269fc581225134be2c092489a5b079c8e24b07875e2c1a420c03128211ede11787b685c70b8c420447d8b9649d207cc52f01f11026204847c9a531d6489c4d278bbe4c22692c1412809348e01981f49a430d3c8a043d387a64c324adc14112b52bee2c58afa9a33164c7de4d05839245c2680c30f270533e62c691f299ef1d948db4cf3859645b2663c7590762447a2fdc5fb09de213443486f692b707048c6487588f221d2410c95b0631126e275849b10423f3a646c1990bee1d942f385c699130f340094c7f855a0fda626c3bf07ed30ce312861d0d022cb433e4c1b86aa0fda609c58b0bba457a28dc40b081a189430e85910a3619f42354c0d879a0ffa5fec511166d2fee205862f0c3a163c2a2915f02421cf25fcc5c50f092cb628e8b36857737dc59682bb1f2a08a46fd48e3881610342ca84709193238c4644bf1876e2fb63c881a98ab606a2097c517025d2e1e0f682650db50dae1b585c696531d943c249038ea22ca247fc4fd025d23f647e84d109c623fa47ec90309ae23f2097c40b081e04ba5b1c5cd09a211e49b68fce904320844264b378816103403b859508d91b56207840d0da92cb66fb8e091f5e085c7f64b29828a15ea58ad35303512bfe0938314903b136490a881d0ded1ba621c85db0b12104c084853d249220d441586e895f717742a24aaf854a261e34f86f292bf166c2d2918892bb0c64324895b86221c7439d493f81be11a22dac2c906ed15c636986cd0c690fae25a8bf881bf0b742fa85f701be09cc13c827b0b6a24fc15683eb18260bf4184830b07c60c6c55743eb927e0ab42da80df04da15c41f5493f81be434c06f826d1f5a0faa2dac0df04da341206fc0df1b490fae6808d4481bf0fac2dc85b70bea0e9406f893f0b6a09bc4ae45b587d617d406f85f3127e31fc2fb8b151a42)) (q (ReplayFast.packedGroup 6 0x12c8254949929226064c08b81054a250a4c0c29d053e2602a53ce51017e377a481c5f5120552963388990a61b050c43d4f99a61a3cb212ac2551f31506e30b941aa61b3d241268e509f7345c494a4f0780120b6a17ccf0705f24c3217bc2f71f710ba61748fbea76303fc83b83bd05b14d5e1e1801288931aac9ab406d80da01dc0b28448a11306fc844525383863be23c4c1c927611b3e3af85e1212e1e143c4872f24a61b3aa51c26b07ed52862748600a54b3bf41bd4fad87963eb2043c14b078a070469283f70376021c13a85650665463e92986fd231d3c2e78581671be91f6e0f888468aab200c2aa87db2286153c952549f87ae0ddaa4ec14300e242daa4dc5bb095d441635686349e9f220c93e484f836e213c0de4efd877e0902506ca0d1e62098c7294a0d941a3bf40d08e52941b00dc876864d13173dbc4a3c2691ca51e5e29985350b7616f43cb491f923e251c031805d1315247e48f8a0c8833123422984189df3164c30744f78dd612d427b44618e121184341405386c20d947a7405180a60844028857a840b1c1488241df840a077a77ac00f000e01f2779d49b1df23bcc1098ef4a937526c0d08e4aa937068472882131c995266007800700f11b6e36d826904a6398a38fc7190e3e0c5a103c31f040d47fe15981cb23fd46e62c491b8a92f1654883801f00e211b29f8c3cf00254dfe05092c926fd4bce0e78e16a53320ac86a818727e13fbe03b85950bc6107c3d88511281e11b408c9299220d3c660be92f302f10bd63828682822303dc0884229842e08a47f742e585ca3c2c1738fc085cb0bd41728f18a92b0c1c83b54938d8e07c29dac187251218021c4c389150d4e1e6718acb073e2f727f2c5d11fca1f5c4248600a55f13ac04b8f3b8a9a3aa6a0380d48c273cec9c342bf87b6066495790a50af24ed2103d0f50f5a081c30982be800318ec22a80011d521062a48d15d1f9d523e53283cf00260e3c5f2548d871e2fa2043c18102fa011c0188086a8270794a0981faa91700cca44c64703f50ffe13a83fea73705040e0939a961b163c08f8b0ca16b05049ce4fb18c76078420c880f0fd93d5e7d88f56a08b01842738e209f9742d412046938d2609027dfcfcb1f7e0bb48224fcb85be0b947e54c9d89be32720f8c82b228607c2a43c3c7290b0d3c1fd53d58b1e178c9ea9166a9030c2c9c04fab9f563f1c10f8f90a70f3cb479882351e6d3ec612b826504c63a8a7abcf5704be09a47324f579f6209747394f3b9e7608ac1138f6c9e773d7c1178f569e673cec77985391e654b463348448a12f1d7c8ac43278e920c9a2ccc82b21aa4b4227cc4f9212d15362e684eb0c0112ee431886d1056457430086030b32153425d52e78bd617349735213a42647e22d0c4210955155e3a887a283e312fc0f885570b41474632086808fbb0d4c8e846ed89be4b244239481270d185623c84d50142176c04a8187034e18543ee87e110021f0c3764f1b88aa1062783cf1b05ee3c1a7adc4131eb5520e084937ca6474c8c18a4ea5826215dc752536da2de4db2964c82b21aa4b2296ec7e125ba20bc2a684bea70f1804301859929052bd62e786008357137c93b88470355116657a8458a3ef0f348fb41038336040a29dc57f0a7535462c08d5088bf162422f5093a70e424a663c5cf198d1eae2c187aaa247160c89151998b06466240dc4cf10351ba626986e8993b13d42788c9ca8f70a9406b52bb8102388222ec2a90ce2035c22e809f25752d9e02e8b66a57710dc2ab92bb09952fc60c9914321aa1d745f8546ba59a3092955c3b10d8e1e528e2c13d28d506ae05084df28f6180c2ce85990a9a06ac95591c4a907154430a54818b3a180230ac0a10c2a07c25c6c81f171951fe26f9276a8fb13c4444547b89be180493b8846a8f310fc23551bd867a46f2a3bc10b08f951d63a490810b3e20f2a39c3d925dd1e5686a91430f261e542d281a890bb1afc27f45558762200c403885d228645749bb85548bf719c42fd4b8d908e18024a3c94700be2e328bfd17f02ad3b9617887789c6f38dc0658ee4a8e3252c02f8b90a8df0cfc1f6408f847a023aa36d0ab04fa5112a34c05d28d1257e27a90788fc745743f193bd0b3a48ea1bac58702660ee43a4932912be16741ba546b8e920dd2974d2e9111551a61a1815ca4ef20ac86a80a1035a06ac2ac9276a8cf15dc1995051a0a2115482b54638aea132233cc67928c54e2e2ca938b02fd51962b38334a8c719dc31a52a9a5521cbc31a873525514c9e2999326a8c30a8406a5323a6460c42a2fc4f50c055176042809ca8b725e426f8c66a8b313c426b897ca8af1abc28784a8a8ab14d43a04103859a040aa29c20b1b592fde0f58bf6a8a301c485c44ff816213fc23f84c6a89f1f1c409453b8b9614ea8f1c5f323c510a621485449ad711fc6b552cb81424b2a887c7b1221e458aa26c20d05294b2605092c8a8970a946c452c9a592156425f5449854a1bdaa23c6e3288b11fc27c92eaa8870f649df54418ea20f243d053f188f24b4605092d0a5bb1f8486a882f108e4fc28edc7850f061aac3a051bd8216476a21ec43d25b93fe62f391bc9faf0e6c5a44e1f9c3e3f5c10b8ff8a15f17448578fe4a87f082c471543d888615eaa1dd3730cf9470688091c0a8730f44897453f821214fa616c38b1859) (ReplayFast.packedGroup 6 0x17404980d2a5bb0e8445a5289874224521ccc39911f538b644e86031146244448484df014204cc45a818725124492301c9090c0638b4460889d1222137c05088b50ba22344049829d29614b262e8818709be028496e92c9290538b648486031182005400c80bb2a0238b42ef8e169c5b22d444e8e2d120954060e794c391f60e5445a51ad8a1a2402301d51711ee180c8b989108c07545c47b895b11f605040cc889d1212137c301891707b6530c0de46039212227426f951711ee256c47d81410bee103c299878b2a3623b46cc83af0afa16542c78603235a24044878849122a200464688b52a022412a8dd51711ee256c47d8909113a137c8f494c3916a027ca61551987322452a8bc38b1169545683c88d0aa2702846ea551183a24fe296ac5950816103496a846a894f17d42534dcf80be373aa87c34f07f1129e9f884a6aa071794205800d003a540c2a2550d86a6542e1e288c4a91f0d541c3948eaa130f3c69255078aca4c861e69320a05b0d3c81655058816003420680150b221464a7f5503aa06457a969d3e925a6460257dc40b001a007457d8c132a071cdc09244a78ebe129aa80c413271d3efe205840f1f7d240e299840d0b1e240aa7fc07908d953f657d8d0118253efe2ef8513095536f62bf8dbc9ecf014c7b34b87908e45b236dcb870db50bde7df82f705e23efaa7dc211052d4ba69749226a5b74b6c97c4e2d814238b2a7cc3cb1a4953de3ae86c70f254c9e3b29326a9eb163c2a253278bee066499354e78bba2feaa64c58f29cd4e5e0e294c8966f07149cb48fd899a2cdc47e52c3830e4b0c97c54f38b7a16dc2bd54898b5216ac9b94ea99d5217f25fcc5b117f11ffe3b294888f531ea43ff54bb81421ef48fc5489a3a61e129ced3e32911488e2f2915e8d0f178430340a78d0e029a8eacf1f03423b0a6a8c4770d7e36da0adc58102b6354225ec0c11b85116e21c841308f2116c91184bca33f04848ea42939cfa3a6410a8e6480370c2c00d90ec83f348440fc4051838a17dc05794af120e4e74156919f0b7e065c2b3857900a2188433382410525467e0e280af295e241c156828f052a065c8cf5049a092415c18f8ffca72f06643b283c103720de413793968fb7137436387daa6eb071ca57518da976159c8c65107826e017c2c4834126ea0572239c47308de108488354f181724b7a951c4e708264a8c71054ef842a40a2953c72f254d53b63838b28a9d709d419954e98e9a0b3c19754e782421522920c3530b1e0b0c923812124821512a72c3bd1189484e1a988c4a3e30d4c976515187860f54161834f22a2445a0dfc141037e45da8a9c41322a522c61d7881f068247c22acc4d511610aae05082ab0c2a156490954e390461262a70c0af0369528e1a794a2a66f10e436380a1266e4c029d1c59f0f5d465e2c49196a37310e49d1482d8142136c21c8133105a46e23d5c1330f55537e2ef92f29c5b025471652d1a7c64e0287bd0f725a101a62c08413099e10e4034509f8bce427a986d30d00f9525638e94949e533d0c1178f28a26744cc14950fd8ec243f462c54dd8c461d4c16c832ea56700c495951cd839647323e9c7d323693c6e0138f1a8d971b2c34b54db9fe208ac7f55483834e211c9bec5510bf9206e209881a8327064c9be5469830e160ca4154358b0e04dca3451ff8a3a47fa95bc3cf23ee020c2e292b6a5fb0abc9cf44a7803200740cf9326862f1cdc2f284a70a9650d497e8f07062d140e28192ea9a7f018c0848d3ea7cb188c340455d80c61572890c3f1002543d627590789e2f4ff44b5878082b744840ad485792d64f940fa4817839a3be2375c18726f91b2628c887880cf054c01280668cab195433990f510ad029e375865b096a029c36488170f75106e2c7915e840f089432b8455004e18f47d881e10d423c5a016c02d083503de07b82068e2f178c9f2441d883a00b429c8716858303dc16054d98a723deaa6bc16d06b9535624780cd13113cae12882631e55534e18593fca1eb43d40f0499b9336024c04b8ab49e93534c7a4499b9336026c49a4e4fa9aa393c1218e4aa9ab09641238f2aa9a709741228e4e9e933d241288e50a89f18a435d4717a89e0452089c539005a03dc38b82eb022551be153946ea9a34b8442a54cfa1ba1522a66c121221914062c88501266a4baa813c1cf06aa409a3cac3b10f2a47c2a65c54f02b94f9601d93e4a99302bc6ac54c783ba07640a092a0a98b0d4c3a88332897f10e426d84be8fb71f6c7e752a78ec24a9aa61c5d101260a84a5854c1821214f2a5fc1c5295d04d601f813502ad14fe2eb853e9163025494c87bd116152f62eb8109034552ee0e49228a973136c217538f8bb602549c754b78bca171a663c187198d52d60a083d72541486614e9218a9670e9446254b19d521802a57c0af1ac14dd63ea9374a6930ab41fe5189832646222d0c5c30b6214442d0523b830e48ec9a49208a877191ca1d44638af6118c0c04f9383d6079c1954f1b8c763c6a70fc1990ed60f6c1bc41ed83da3e4c1128e1e83db07b41188e1ea7470ec409993a2a42711e490984bc8953178c20f84a8a9470b0c1de911729460dca3f4d0db0d1e1fa412044318e6e17946bf887918261e043c181230c96128c3b18431237e1adaa56c0bf02ad52ae0f581e906f952a629a82d89703)))) (q (q (q (ReplayFast.packedGroup 6 0x3e4244ec25b04c2392a214c5e3085108d697f90428437086c44e909b046a08cc6fd489d843637e47f582371fe1086e10d889d043a087c708489d8436381c11290288437086c11182211c11089e113889d1f56086c1118fae844f2344a6d8227045e3fb2468cf911f1e08d47ca489d84260864a77488d9c2a085c7e6482f8bee171c2b681b6901313444d047e183ee07d430c800704811ede2ca807502f51ebe74f8e6f04b63b123c4cec920de099c7ed420184020d323a2c14b258d1ba67c48ed9096a3e02362c61b24a9043637185568123175c048810d03451b0e1aa800d0c5e187492382c317f61cec87683128d7b0efc9a446b3877e231234dc1090c07390c12b8e3e8bd7178430686870a5f164c0e9452d8a3a1a02290c09301a9146e1a783f6897f070495b4417a2be0c3c2a2441586060c142a5401d8816003400e812526121522201c109250d0f562f2932687330d446d6439385860d3c99142b986aa4c62155c1d1273108ae4318d54825f161c083923a81a716148c0882b170d02be42987c501a50296a638d6081470e9497c407b8ce2485200ad517081e14cc47b801500f6028c4608c8d122a22d405281c507310296a8b88f701462304a578014814722d403d80152a2e23dc05280a3025e4a22051c91701462424315862512261b943638f88814b0aac05740a38146069400a951711ee22d4052822b0556075a052c015014a2444115c1d1015f0e5447d40a58146228c2e880a521aa211c9de40a5a512028c0d285f903ae005448488a3055a04cc0c38917210223b403d951711ee102c006840f0c56189430e85e7227a0ae448986e50d8e234433e90ed10be0a7c46d903d1f660d3c3db40a380f60054a8b88f7121237cc5fe89111202161426b80a3039623ec45a85d10bfa211c86a80a5122e4aac6638913025e2452051d51711ee005403d8df3122224245fe890109ae161405188b50ba217f442390d5014a23ec1e18013122a0e7c46d835511890296315862f0c4a187484588ed222a0e4c84340a39212005403d8df312222ff448084d70c4a187446886810a36003430e8517056243b47ae8f7d04563cd203dc0152a2e23dc03d81bf1182028c34d8900814702bc4888585121210e403d801511fa2414a8b88f70bd612fc3b583d90146501493291f711da245447d911d027a2bd43a2884721aa421441e40a3aa2e23dc4848015120a01ec05784bf07b21dac48885850872112c2e688fd08f222342f5840b0806244c29093e925a6211c424884b0d7e1b14361882b10020f543d18c93082a23b43a280a5014604f43d7852d0a5e105c6d344bf9222161448b84bf12261b1c96944bf856212fc0e594c2897f245c2c28439089617ac8b688471096214c86a8809097e23b409e87492746420225fc917001a189430e88d10d0243b4309833706a623ec1d8829b07d902be03d8905002a545c47b89090816189430e81cd015e240426784bf11a21a0428d851f0d7a3ddc487451b922e2424315862512261b9436386711f0512fe0e680af1202164c482840b0c56187498e91a912262454a7386b30d3a3de448740af965a146a03dc909002a228c03d8911015e241426888b5224a212440085cd08f222d4482800d0c3a43b404d849904ca392a057c8a31212545c47b801500f6244445a862b0c5e189430e80af038a230425f88ed10760e6c84344bf920a1344892884721aa4bec48b82aba6ae4a22057c9051212545c47b801500f6244426881d7033223ec4518911116a432405783d711da06f409b83410ace4b0448795032a3101ee45a88a3120a01ec47d81d10556244c28d89010dd24fe448742ab83a2147c9c893f91202133c25f407b920a0aac489807b099e180a03dc07b0a3e12fc301c9012466546225fc8a30816003400e890f024e042478e42ab91462414373851b12021ba4487807b95f6546200ad51711ee242444e8603114638b445a84bf11f61e2448984e10fc2005448282ab012a230489888ed06820d6c72940158fc22424a8b88f70c0638b425f88fb113a228c45a800d00320054925890100f6017c41788c10176544a417c40f0a6620ba3f0c4bf11f6545c47b8603116a103c29981d30fc220be64695188fc3180c25f81d3113a545c47b8e2d0f12244c45a862b0c3a241404a87e10b2220bc3029327122a1acc97a482f88160034206801529fd1f8645a889d120a025400689090c0638b43c4891309c2228c00a890100f6148c6e74789913a228c45a800d002a3efca828905120201ec04a805f1ba512fe7168015003212fc05d951711ee07248c692dd122912fe484951711ee227471690c70c06228c45a8789118204cc0c381a70fc220bc8d689131dda185448b89052146411c48086bf097d46b644e8fbf2a0a241497b89009ddb1e2c45a81870c06228c099889d1c5a2424315862512261b9427086150d8e4cdc77691ad1209431e04f80a111821e260cc87889c5b227430188a31222242426f90c7122a173ca8b88f71c5a23048fd809f23d2545447650c7aa2e23dc71688c1033247ec04f889d07ae06f42b389110c06228c2078533191a540c45a8905121e042486351fb9c5a230444e860312222424a8b88f7081e14cc9348915191a4c9c45a89050bca02548fd890f04be2d8a934c8a31222227426f85cf24d2214c3e288b511a2) (ReplayFast.packedGroup 6 0xcdc41a83f921aa028a727ce4f28020d62737ce1b06b1398e0f480e29c9f1c4432e87149c7f17943b0872d0f05218644e850b10c2131a70dce1b1c5b0acc7d4489d881a227400a457181d2147471640e38db200542b840db8e26038c14a40ad8d4a0acc37c829501b602c40568015003e19e4716d27500791f4e3e994bc9c374ccc78b4dd18a1642c26e3c9db16aa2e9ca3b8ba2843f371c10f821d1ba1371e6e382371d0138466e58e7d044a3a82704c0e929161c526f0c0f105121c426d0c2511d4d2f0e2e086d1246d18c629894b685a318c43a6801f05a21c8a44ec50b098911d6970847484b3163c6b2424f849e227479c82591cb5093e796942d1ca1090e121824e95d72f0c1da83b915d535962f290f325a2488a133c5e50a9509560a2817f0aca0cba127cd65049e099c12a424f9cca093c7434bc387162f0a6c3d3730d0104960b38031024936162b6856b065d360e14c80d1018a38da435c61710d53606185896a9afb0f0c33e90f10e9e4bba36fc6df0e9e51ca5fdc3c917f535e66bc8f291e8135e66bc8f6d042a3cda6bcc21904463cc2482c1330b0e24126bbc4f5263641f26bac03724de186c0fd40539ece014c1b18f4a9ae3050ca284d6f8586082c1954d6d8eca47023e1c2cb0e451ee604992188f4f02a43d387b8815f02bc7e741a78f7a1f0c86a884d26fa069a6b2c2431b41353e9f181f49a9b044c1a5833f13e534f60a583dd25c53266609910b221922ee7ae8de101963962089c9db17060d045af40e58af63594072857b21ba038469e824d04de044a072c0e101ca15ec45d8d4e992f185c98148bb8af60ac46b280e50b7616ac25580dd08da03843048cf11a9a114c2478c99192e02c445d4d6581c233fa335c6470cf907862f384aa804b01040f08457004a19aa6adc73922c9289e9b8857f0b06289a6aac7670ed245549e14d43a52a1ad432682e8973b0be493782e88c8b00149584389871219141c78b9c9a67001c94f4b9d8ed62f04322839f07111d7e08593b287132994322876b071119165ce875f15a5190e322864322bd34262bf8cda992b0e1c4ba4b9d992a2e7267acc2109ea258a64ac75f0ed60e1c6304c51801201f23eec1cb028a1f725cec75f17c92e460e18e16836f05040e181b696b714dca5441a983524a023e5c3d725c51e5e17882ef108515861a8817e8a67038c0ec446582e6020201ac465006910665ad8b9d07722b82130cd371b7614e46d4417b8f960442095c1131ada09746844113825633d41308d5b0b7e16f42b6855f022634043288d3321da25ac0028d09060a0c2c0d08d6f06f635c40bf8153136626e4110823906fe0d846b28d7d137635d41e291ba822704ac6c3811304c2356c01b8cf50ad2157c86e88db21da35dc6b886471afa11c411c8418822709846ad85bf0b7a14c469985331ae243746bb853902f635f48c88d0905fa35bc1bd81a102260e34541417b9a6609846ad85331ae243746bb8539025633d42b4856d0abe19bc22a84710ac205ec1fa8d090a6216ec2d58797192a12ac2588aa181da1c1c15a479781362a822b0c5690abe04ac337847119ea35dc22a85bb0a6216ac48f8d4301da34246bc84ab091e3252299c12b1a6615b42af833702fe04ac67a815304c2356c0f285bd0b7614c42b4856b21ba35dc29c89d7044208e46b28d7d0c8e09d433182771b0a15846c184cb144a28843638a1c825709846ad85bb0a6216ac684812b1a664c2c86e864d0ca235dc2588d812392361a095c12b008e03744208d42825704ac6b882611ab616fc2de85ab0a6634046c3930b1a463f8c30b864d060635f43c38d811ade0dec3bb8bad18c2088c1bf83611aca323c6ba804b078a0842299cd33025635c41308d5b006607942df85bb0a6614c429b930b1fc643743288d7d1aee361c29c8ba304463594025927e825709846ad80330b7e16f429885ab2902361c0958d332616348c86e864d05fa35dc6c087871ade0dec29c877702260e2c628412b806614c429b830902da04aa2b0c7050dfe1e5a246c4551aa9106622a8b9084c3098c684425b8abe1582124c0c70491029e06180a68493123420c4247848e092412f82451d25092612e8247848e09a41298e86848f3a8c12890028487090c12c8261048e3e92121c2491ce6090c74942498492096c7314e0789e213d464c4dfb8b02472a419c83309da13a44c64833931213d464b449190663b0c832849120d1373e22994d4906720cc837848f1da120ce24684931d9120462738e1a89ef31b42098c8286db17ac0ec42f79e2238140a9901085d30ba417b42f985f20bbc17682f11e110dae1b6836a814f010c05344198832114c408883309ed029e04280a69b7b1d348844d2d9a5a3a726d6ce4f1f31369e15285208aab0ec42aa4d618ed6510a6aac0271f6100060138000998f17449da44038afe100a253d357094d044e31f811280d3174c03446cb8ed21b2a5fec5cd21e92fee0a294c48c7b160ca6044198c7a10625c3c5cd1b790bae0e4918c85830bac160453f8b0614fa016c63f0059121e04684868dab1b5400a48ff91fe0052596c5e72551150e2f2854295f71384965449b8b9a126a4d0c4ed289524562f394569227161c904490f8ea650e2484c3b1230d24162e892da920313ac79d48fd841a0cca46dc037061207d2468cfc7044a)) (q (ReplayFast.packedGroup 6 0x15f406d8bef15fa2c241da8b3a81b7036c4ff8a850dd62c2206dc38b1386064c51e40a38bca38fca888003008a386c04c84490e6e36cc463812321d9026604c838507362a1204cca6107162efa001c2b30146179406d87810006026428e812f0e1a4d0c9c28680825f000c70d82b30fa102661598711051203c40798e091ead000e00180a30bca036c3c0872f05660efc74040038bf2028c2f280db144e1e0439784490e4a026400180450566398c38884cd0a3a17442fe884921660e2c4fd89fd1bf627e206dc2b30d56036c09741598716278206dc6ab0566036c0ac81fb1f51056606d80a30efa1a942f282b302b20fe477e8369002e2bfa0acc07f05660fc41938fa881b701fc0e286a50d56028c2f285f9008a07a470d82b3000a001c004800d1dfa053c1fc91d302b20b2c17e82872462038c2b880db0e26165ca44415985661a940038efd1cde0fe2051c0a3031e056498c878500fe1e0c737800d00124c641df823d0d4a1aac02281e905661cbc67b82870616038c2b8852d0e260a040564159831e4c6405187830f0a0564716418f81461a443c2412f983e001c097415986164da206dc6d30cee1c4a051c0a30eca14fc34940a38ec61d8415988351ead026600189c480d34bf41204045a27a436c7fc4003814617243578ab51c36028c06d81c50b9201a453a872519121a6451a858703d217342268a3f000622dc56480450bfa211c424884b21aa20043ea92cd15161d948bc85ad01322b04285843d0da24ae455592310aea4a143e1942681334b345458479092a14e40ac9318808b138c2688aab087a2b02001c6990b0e0ee43a48ac50006138c2688aa7087a2af2001c52b0b9a17a42fe8b15108e21242d185a5031e064486a9143107a200424c81ad098210dc20384950132027c02286bf0cb212e42098827115e000a226ce1b0146036c0e285c900d229d43928c890d561abc0f485e51c7e45e486d8c1f0112218451f8ad50b0e0ee45438abd262a452c8b640698146386c53a85c919121abc34c8e1b01b6028c0e28a350b0e17a4034866f08fa28fc5538ab515aa173427187490bfa211c42490d5100242042cf85a3107a113424a447d991207a4159851d0e260a24159851d0e261abc55a86ab0d3228fc56a80e30ec238fc562912314ca1cbc3c185ad24b611f2034c5c90d4a1aac357869901b6071405181e9056601a444e8ab5116a24144cf8ac50d361d8439787830b5a2bac37c92eb08fb2af45b184d108f92bae389906b0512134492d8abc8d3722d434c86791ba22af45b184d10d35267e0f48e3f0cf2398c3894905947e22d435286ab03d229948de8ac51c7e19e40718712913b01a42e486af01462ad42e48e1b01b6028c0e28a35113a138c553489d8b9a1a943558587056617f4423884921aa42cc64481e9147e2a9c56a88b5259a37ec1dc8a87158a06b471f809f077e14b234dc25d206911f612e903880d3172435780a3156a161c05180db0a3a142c55e8c891c36071451a85e922da211c86a8069154e10e434d847d147e4b34543469ba1aa28eca3a8ac88b93028c2c38e1b05661e04392869b099a145c28e850b1eae1c7c386866f0fa620d43b187850b9217942fe884921662b1429d8ab508262a7c034c069154d20d63c0865121da25ac00387371dfa3a023e9c65127c91c7e3c0871f0e5e1f461ac8e7c8e3f1e043288e628d370acc3888715051203c47f18f5681b701fc3c082b308023d5c1858f1680ff0acc1fe84010d4a3bf404480f30a3a01fa051c0a301b61a4660f853f800e1aac159812fa1da3ea206dc0a30d5e1aac352812f0a3a1bec381850b002a11f42c385d1099a17f442490b3108e2cdc3b281e91c360acc348853f00fe0ff4143823d01b60c9c2b886630b6a083c31a43278eca0c9a2dac99f220216d203fcefd07e2003c003808900fe03ba29fd0d507f20e9477e8369272a001c00b8127062a1c9429f8b328d230d641fc8efd000e4da47d4412f825e11f670d82b319ee0efc186c35907f104be59b80a30d4a1abc70d82b3025e11f477e8007002e049c348936907362bbc1868aec8d233bf404480f307e202341b48b370ba20c54392877d0d36026c348810916651a6e57c8835163d1a4667e8cfb06d511f63b283f908fa0d62186c09b0d350a1e3b2830d05fe0a1a331c76505961cbc38f87228a5b18d407182950cc61c4a097c7650146322435785871c360acc9f083f9066e04bc23ecfa9064f0c2c17e8287a3a61e0a097c18702660e6c09791b50fa61f4404d90d517a24bec5da412fa6ce04cc9ca86eb0fbe041c9e287d50fee2f6c5db8b5102ba087419340a383d2386c159847d01462ca43c085ad025e1c443488289113a393c98c412f8f02133448283a50ffe07f47ab40a3a1b614b423e81e91c360acc3c0872501463a1c09784cd0e221a44144889d050e393c1fc412f834a17442c385fd120a211c42583a521aa1f54009812f15d62eda743c7810a5a11f415984490e5e398c38884cd120a0e94740c3f91f3e3d5a23ec47d0a5b0acc2f28b290f021e1439b87330d26001c0fd8f5688fb1e04159847d0c32188434887110a5a1c3223ec47d17f2241c599447d85661c94084847d099a07a438882890ba2386c41a8e8111da393a740c2b31cfb0a1c1fc4835821204dc8cc805701e1028e09991dd0a7e) (ReplayFast.packedGroup 6 0x241a4fec867176d130e4f084c293f7240466d49e58d461a8466b46bd83a21af2489c38b189d241e35c93ea920332c435c88818d463b42193ced104a63a5a001c003158905561a4815485e3025448040039446220432c800305e20f0434082af1f520c9c78b42f1999e44b442987c51102196400183c10eca06641bc85511962241c4d2809509d60bc44f2891318422ff45d049e58332241c4d283c1053209bc13580d9276e01741fa8eb91d122d72489ccb1134a13ac896884d10d2214c3e288491002176c15289a126ca369c9e386bf08ee027c38ccdb70a490bc62a88cb11102066448389a5012a47a41e9809f0252369c38c88e50a4a3912001c8810cb20bc4001885f83aa4bf22cfc09b01da3b22178cccf1102196417893570b3e3372178cccf0cb222042a88cb119aa2794896884b0faa13a45ec8107166604cc489885f05e2371a4f2c28d077e0b0c1a7914f222e479c4f0920f047e0834140828309960054a0049e18b82170c1bb49d98b5a270e2e08782933f0e248d7486f81364d4a417c0951cbd1f4e27e909f0c9e2f0a340c3cb23c9154641785512726269472f8093158915464408551227a1a022cbcca31942219c6014551905e07245998cd5158a154441781cf0d02220485181d1134a288c04982a50ae2327c60b805f09e6207c3de80d88aa320bc44081c90912154441d87d30b2e33523e9c7d307362bba2cbcac5105e177c44086810eca1e1441d81cf0d32428c0e889a50b2e267c0998093054a017c27980d90f821f143ea886f232e5124083867116a1267e1cd8bc6921b33744338c16920b33644338c209103220462748b799a2256c5978187120a22da485cc1510ce334a482cd7306aa33444ad8b2f121a242c1df931f19a645f460a81450f570b0c8a78d6f0f551fde3fb8bd4916f0e7c5ea48af8796405228dc3c70a3522761e3950e910b541c8ce488187162b12430c3c518fd20d61e583f6905f12242a88cce8fef0e7c66847d39586072451d455182be2b122a7cbf1108e517c2a8854f23d91f462e8935c8f730e846414799871247da0cec353265d057e1c58ac502be313a055c3d11ae60b0c8ef408f89060674055808e8d4f0a94a5845c98d4e44122d4c29d16f906e63b283d10586243c1b9823f1659057e2d481b9196217241a983bd1f2605140af8799058635cc8a78d6f0d861eae197823d0e9a007c08e83928f33057c9d2477d86a653920afc353077a3e4c0a287650d360b0c88b815f229e479c48785c3047e0a0c1408b2d0ec7132c00a471f873e2f5a2e4c95b0e3e2ccc60b813d077e1d8c1aa88c5134a172466a8cdd09ea331c04f80a1197e1de623f86e3257e51ca3b1cbd919ba3224941471f92b62ccc2e881870e3e305c994917d1a111c7e89e8c170ba21d2499481830b0a335435f86c7193e511465f41b9958a06e42d441f189ba07c238cc10717ad06e60dc86588dd74d2c1fd41b9837232c43758c4f078e1d940cc83d306ee0b3c3b285e722f239ec3a046eb989e17e434d83bd284a1d9416194a3069e453c19581d5047e08341418b2d09fe005234dc39b17b106e60dc86808d230e5464146818cb22b12331c577254119661d08cda8b934c7c66e41b9837216d656285a9872a32020dccc4f0b5215c43b28cb10bce44f451181b9158a305c896884b0faa07144d29435174506e61e08199037220bc23b847f158a44b4423882b013e335465f86c7172d16a62b88a230b3f305c1ba8b328b2f0e6c4f24571a6ae337229fca2526ae27f2043c353010d14b642987c50f71071e0e391ab0a3e16c4307856729c1130634f8f8689731b642804497a2720d04440447da7124b3c24b444d8bc2183221ec2191bf110de3ac8749027a0ee489b8885110e21f43fb87791dca4eba203c3b729ed01ee2c4806300f50c5e2ef91e2851b07a40f590fe841f0f5c36c93c883f716c41bd406d80da000c15981cb23624ff47d441938326095c7e941939f6a097473b406d800647341a981cb05660ff43c081930e2a1c3428581fb041e16a42d5806d0f320a1e38c8754841f0acc00181cb07fa47341a981930e2a142c0fd870d0f0a438c2de85b70ec21d54036c28d01de05dc03641fb8da61c320c9c781000647340e582b307fa064c8d8934324a21a049c286610bca163c9ce878529e605940778285048506b630d93e4832747fc0014191a6d24e043c0418f8082195c9d541278ac6159433640fb9c86372c0a98e98815b1d941bd40038566000c04cc07f1b42401203fc24504ba3a5a022c38b16d90066206840f09860052001c0031c360acc00c870d0e3e3d5a00cd34300061e041598f571fc6378428e87d3186620d2001c07f008a1a9435580031c360acc0e883f91dfa001c00b80ad0032049c04c90ed1acd02b61599317008b0cdc35286ab014601140f482b31cde01fc1f886910eca33dc11e8287064e198c07180fb0a5a1c4c14080ad025f0b2487d40fb83d2028c3319231047a33dc3b2807f038a074400180451c360acc28e80e90e0615c407d82bb041e16d207dcb9f15ca29444ec8b950f562e3a051c40d081e005428592b88033386c051801906b1036e34987848033028c19b85e5191238fca888531000601140f48e1b0566112439b91b71cc61e048c985b70b8a1a4c03f8317120e003c00c83f1020a03ec91b8fcb0cd2))) (q (q (ReplayFast.packedGroup 6 0x1a4c36d4b518fca273210ec21d1f2d2d3e69181f5006e05e25a6c96b10ef21dc0fa4b478c36513a515c58f0005286e0f7829d1e59106e2c790f325a2106a47ec75311f9285e50d8a2b0d46285a50dc69f0d42286a59dc3950126026c4bd4b37877247121ffc3ff0e892cd659a894300c625e259ac05f00ba2dda3adc7590eb6318a599c1c907f92bfe0ec949c911307647b846df91121b7c2f3909121424cb457f9400858b045c16292728f9706643e5467d8b622c32321c6430cf9289e3b485af1206163c0908a269663459c87541f18d8e07c24f7c9ef082627c2597c5070bd52c9e2868472963f14642354b178bbe2e4258ac0b121512c2602f806113a5006e00d81f495ff1dbca044afd8c2e4e12107c0b9041d0b861f28d4c8493009c12440518796014207bc2e101ed1f0e26a9298831710340c5476d860635d231ec76d0f85175e2eb863c95f307449c94a9380062a4a4fec58f13f92bbe2d5949a88c716542314aeda84a470225dc4dd09751956112865480a34e5c02840f7844203da575d0fd0f0112f676b94a7018a12f2572c05f09b6388250ec0e3289a287251ec3d7147903060608dd88ac305142b04ae3a1e653f256cd0c313f52b2602f84db01b110a6091842883db07b47104ac3890e0de2542c78d0b4d28f605c86d90a0e4f22081c119020528d63638e28944f356c31a44a98d5e143c51384a88be717cc3a9943c944f120c3d8841f0a1e0464a4b49ff88f227fa0c5c61d0c5e062a36ad18f0e0e1b52512d1a719c9288e206840f0ec528866aa93be92a7254c1c38970888b25041c3893c862f11148808316943b038c89949ff899e10ba4fec11f0851198e1c38958892f0ebc24b44c589f611fc1eb80b90cc613124fdc19907ae52ac97149e58232047c9704425884a15224ebc4c5002921de87988768847108c2a4428f83ce07a414749cda1de1ad24d2c51f102d116e2c084cf08b5254636c890c9227024c4d748739b32007a3d3c9130625168e5a29227168d062e071840f268200520c1c749030506262d185a50316062443987a6865f05041ee832f06660b1410594d0923f25643ed89509227480c188490d89f61d0a3e0d14d0f81242e05c94b4920f4b84a5a49058e9217b497d813d21a1213e0cc83d7109d24061c78b40916f1a8434f8cb891131cbc679482f8872133c69748298bbe13ec92c47f784e20de23efc10913cd1d3684a82d687b745a41ed857925411cd656c893d169a2d3c29fc4d50a7d1c7e79f8f5f044a377a35ec6e3002a4552359c10f27651a7661a8c53186a30dc61a84d9188d01ee26c807a836f2e442d881b68d374a9ca00923121411a5e02f84db01ad19661d791068b4309bc0524597872a15422b8c9a110524d922a8c003190110de2d0910085cf121434b42b993424d9404f8d508007000c562422b839e0fea001c22b0006244c4ad8b32845710dc2a88cb105720b9c115891300da15c44d2443785ce0674001422b8b2e1544658800312260ae41738659045626942a6931f108e435421b8cdd073e27f2115c5511962000c48982b905ce19644ad91ff263e08ac2718889108e435434d45978aa232c4001891305720b9c2cb89a50cb2153442390d5263e1a6e48684368b2f165c489465986a605143be89a5012a13ac7f28105274a0ef416183930c2b1d3419742e78aa20ae4001891305ce1a6c4ad8b33196218542ac89a5196215c62a68847182e207c2b8461586aa0514a518d210586072c4d2809509d63f94082817f062a0c4439a930a886f337c97d8c1885cf154465882e7134a02544fd42e78006244c2ac93a48573000c489895b0aa232c421b86151a3201b49ab8b2f134a334c15c8bd50cb2305409e92fb07721d2496187df05ce0bbc8c146598006067421b42b9886e000c15c89128c2b10dc0018615039e3be428f89a50aa220bc6584615886e000c45b89128b2f000c2acc3550d6510de00184371a32333a21bc0030ab2165c30a83550006244c2a88cdb0e3e256c65885db0d3a10da30ac0031226256c2ac85970c2a1af466d80031226256c32c8905166119662a88cb10d3a196235ec2ad189a244a21bccdd1666305c21b8bd88cb332c44d286b9236518560e78b2f121633422cbc9130006165c30a87f7122637dc1e1904707fa09c49e74615a04e333a2cbc1cf074233422acc5970aa232c40018559134a1ae44f291b28b2f000c2a88cb1039e072c66889a5012a24022acc35310c1000e0018ac48457165c58b4003800608ac489855119620abc2ac89a5012a18543b285e124661e0c98c891f0102372c14e839b04ae2d441858dc48c2b15446588559134a025411582af1d4e0a741d08ba48ab308ac489800303a24bf2115c91300061544658822b03920bac2ac89a5012a185466b8cb10d721a8c72d46158aa2156411589130006072417589071349156648994bf0457156432c89cd0456288229fc0950bb611e494c94e2845715446588003122617841af853f0d7a26944eb82a909da02543b287850d32288c9eb8a1d253208aa2acc9130cb2000c2f0855119621af44d280950c2a2cc45d0805d0ab232f49eb89fe8c2b244c00185511962269404a87650bc21e1434c93570bb613b451193d70c2a2cd45938ae308f21b1c154929d0931288e48f89ff8102374a30ac1330c2a32fa483ccb1012a) (ReplayFast.packedGroup 6 0x1a040ae455b99aa280a0c9c3f51a5a180c0c982570a7239b22a8d07b280e15422a9cfcb0521154627593f282bb05741e780130aa20e84672455182ba15442ad87d110a61f1427a80bd079e004c1d08913054a154a2adc3cf0026337a2a8c15d00a20f3c00988a282bb17e4308912d10961f542a8815d103617e4308855b0aa205741e9883307162dba419d12d10a61f1402e8093053a0e2c06c84f109d6137c61c8c41269a31222adc55102ba17e42ad861090373084a1a8ba88ab744b442587d50ab63084a1a881a8ab74cfc2ad481b87422eaa2adc38b074231722a8c15d00a226b20aec15d0bf218442a885d10ab64cfc5d7895f1849156e1c58c62831317440c4455182ba13d405e85f90c2244b442987c510921f5c2ad878f0796069404982a51b4e0e2c06c805d00b62dc43b281990ede00fc2e8839528e2233446785430aa20624a5e415d8bf218440ae855b8bf2156a3e9c0bd19151eee26a881a8907120c5b144a991fe12a2317c62f2275174e26785d28d830d2c4284633817a20ca25dc6c7097509668d38258831718cc0c5447d89aa11f2147c28f14390cbe1a8832e895327f4254462f91fe1f4a0c7c225031d0b4631782d0843f087c7084025844a009219fc395067d05761e586c107a606643b280510ede05723c7c7250e6e32f20aec961129604dc896884b0faa161c8fa83430212057400189910e6e150a360c051071625ca2adccdd09ea184489688530f8a0a9404983a10aa7036402e8bac88130e3c67540a989ea44b442987c510961f5442391430b0e17442f482a900ba35dc9f980d9010a06840ab81350aa6156c2d3878f0d821b1c05484090f75333e667838b18c1333e1c78cce99fb02e400a92e099bb0144451c3a1135d1dbe3b793048c2328a46848cfd19be1f4442987c509ea337442490b3017a0a940498cf301b206641e5876506ee0de411e92a10ada015ca1288a3218633dc0018ea704e2184439281fd292a14ec208803c8c2327643c08c8d0c223b22684c051124133f666f83d319e70e2c5004cdf874228b266ec09f1b4d336e1c789f499b30e2c4bb4cbd8806000a625c5d1012613d4754483d8b2a32f2227c52b0212175c41e844f02ad03ce158850b016203ca2aac3b10aa92ff65fe9079188a137ca788c4a97db4514913424f9b5a307c12745559006155486a91430b3a166c5f64cd789d249c266ac38b138d334e0e5923e99a3075c7ba4ccf87422a1a43ac1e51af117be78990310a7240fa22fc06309de19c422f44258a62163c09090f70b1a1092211c58d0845174e20985d310e912562f78ac5138a2af4553852b0ba6160c099841309290cfe53a833f14a932fe1ec93de997b0d440a2811d00ea05fa651cc8b13aa01844de474da3d21d3238ad0bb085a1c5224ac4790872133c41e88230929206e05092770f7a328a2c0c58100c2206a651c09728c1328604b8dd2818303046e94c9f9c3a374c2498e269103025c4404c8b82a201744ea4c838eb21d745444875887221d263fcf0129b23e2a629c59715892c4e5698395191d2c3e55f839518f9242658983951481116622c890892cf061c050930121ae369a4a8cd270ac625422ecc5d50bb115c623c86c70ae1077e34f86a3164100be01781de9253259c1ca8928946f2c3c1ca8a3692f325e41ca892c989f4b14431485186862ffa03dc67110a201ea1dbcad5150e0edc51f4c019d6640341268fc696a30a0415d415b80c6056a583cadb20262d92484c9092016300257bc53116a124264848af688eb051c23a4af7960e2bda626c39513892abe36384e1155d311ea358c62986b1384a49481b8ba6206a619c5ed0e924ab469445d98bb232c260cc0c9019e370260bc0cd1c6530564c18c6b09ce31d2601ca91125613545474991932201740308a1293232644031892097df2a9c03189c497b751c44ed497b89d225ea5ecc1330b0e4a2a308c6110d71000605f800097af13ac4a24bd18c2e2f425eac809134d2f4631086ba93af322c1ca8ace881f0134235440d881a103c4eb4bc784de288c0f4826d27d9270e007913e83c3179c4e181e090f715b40bf46118e3221ec2d685c10c2121ee35b868d0e3105de9e7878282cb13ac5bc404b809605941a9817725c90126024887a978726140308c6c804701040114bb784da50ca395c5af0e552ed62d792b4955705040de4a1782a6285a3b1c62f081e1af43b1483389e620ca54dd30d010127264e4805f155520b64168a30921b191c8784721a18606f21b8c3710e420b6a032c90d0ac6349a011c02300c92a2e2b1866c94d705cc1fe4763881a1d8a527c1e9217a1a4a525c3c707f128ee8e984aa940f4a6c8db90f29333248c2758a4c891f123c4c7c4eb1c0d2026404899893131934985409d810a030c04e448f931213a44c7409d88a2123c31d809c93132664277898893ab248c4d9805f14951956190926c876b18ec32a43a7876a0e9c54583af14d50ed653d8a9b076a29b24b4c4e5132d209e86980b10db2209c2d68563243925064b480631281247648e8a0700c22752416c9231366293c4168a4a947328e451b841314752e962098a7c97472b3c3638abc97432ae42098aaa973f24e404b8ab8972f46bc1a78388933b024c04d899c972b38f472b85391cb92df630d86290d692d8e24090db1dfa27825aed0a10f0e)) (q (ReplayFast.packedGroup 6 0x4fc44ad83a118c1014e02c8047291e011c02c815503820f3c1fb84bf028206eca84819527e2256c137805305b62df4a19404f8ba213c42968824808f011c02c818b016a033c027895b038225cc5e08b7129f216c42e282af0efe286a027c05912b6033c05a81c10282318447a8bc111ee1acc001804f0cfa53e2067c059016a062c023815512b61744067838701ae2f9a067c0b5019d035e4aa88cf11b22ee42bf858525d2000c5e484eb09522f32067c38f070e2f9205ac04700b207041aa88ae80b70b6c991404b80963182027c3cb08e9012e1cf8bc0808f0f2c06b8059009e05b41aa815512b607040a085f71a4a051c0dd87eb0b7e0b4c023804b05a23bec7ba8f691e8e0d841918bb2809f0f2c02c81c1028217dc69281bb0b7e013c13a81811e8e50a46f3822502ba3e12027c05912b607040a381410fd606ec02d80bd0bf202e405a80151a96007c0278b99049e00dc45d87b70a4d013e02c81c1028234940dd80b91a9600540a387eb016a007c02d80d7009e16fc2fb85f91eca02f40ae80370e3e087c3db80cb019e149c710415d8d061654a1d404f80b234942df85b1038205040dd814706aa02f40aa85f70bf2079c145804f19fa02e48dd92e5161a16540b88003193a149c77f8f7d1efe3d74710810f0dde08dc5a940d78796055402c81c1028217dc692814703761fac2df80d702fa011c0ae83f704ea06046bc82d18066504a0c0c299013e016c2e880b901262e64a58415d82ba1a0a0bec059038205040dd809f00b6174485b83f7053202e40498c9d2961035e02c81c1028206ec04f8d250b7e1fac0a3805b017a05544ad85f7233e0fdc00182992106214c3e282750302015c02380d702fa412c26684f50062057496a8ba910ea007a0c0c0590382050402d919f0006420c42487d71a4a06142e88179020a024c0d1405b80b2016c0c0816d0382146a0c0c3cb00b601644ad8155068e062c16881c1028217dc0a381bb0fd6011c0c080750b2a21ca0c0c05b00b207040a081bb12b60d1c2a1818b088a09d4023868300fa00cc6bc415d8d8a4fd4231405b80b2256c1a3818b088a016c0e081410b4605741f78d25037646145fc94d304ea50a20aec5a300b2256c0aa8347031611144a981c10282060485b81790b1e1a0c8ad8003294a0f2c9cd80b904ea09bc04f815d21c2300444c8fa31f760d9c6f845a3879601644ad83470316254c0e081411a4a051c0dd85b1013e02e405a80151a965344586800302ba0e1c48f454380b2070441a43478a86062c02c81c102820d548cf800302aa0d544ad81c102820f2c9cd80b5028e0d1c0bec17d0b2a01f400480331acd150e02c81c102820d548cf8003031605e408b8347823a4e6c05c809f19fa227c44d87db112d016e02c895b068e062c02d839f1929146ea0f8f00868f0d1c02c43ff9ba63ae411c8eca868f0d540e0919485a3223c1c38892831742d402c415d92ee25c43ed896c82ab0e6c02c83c706a63e4c0aa818b010d055602c81c102820f1c0dd9147028e0d4c7c98155161a33f20aac05902aa0f1c1a981c1028e3e4c0ae812d001a021a0aec1c102820f1c0dd895b06a6051c3a2804f29ba45242e287eb02fa05e42ca91f305b2437c30d82d10cf600cc13a861316a9055602c814103820d4c1e381bb028e3e4c67e81c102820f1c0dd851b023a0d4c58294ea820f0f1c0dd8147290e0ffa02cc15d00b2150c1a381551066041c2fc83951035150e2fc80590f1e0e540ee8155070e44c461741558fa201661cd815d00b24fc4054c3a117c9016e428895680b30e6c0ae80a90b46447c47f8833225a214c3e285a3078206640aa876506f20ddc054878f02ba17dc0d288cd00b2000c31884770d2a016c89685d110a61f140498be1108a0a94a4a80d90a86432a422c8530f8a21244008be1054a4d9406c8bcd0f62432a02dc4f517c1016609b912d10a61f1442587d5109242cc2c381090bae055c2028be117ce235c02d805909ea024c6d38189108923360ae80a91066308427a8093054a036402e8b448b4702a44198587225a212c3ea85a3070e35045f945a38ba20574419858701521e3c89688472286212c3ea894f119a168c5f3494f92b225345f6894e81530e6c05449139e2e07c61578fa88153055405482af02ba3c5c7d440a99066057405491e9013e2394896884703e22f9a054c8ff106605740d28bc1031a2f9c3ae8b5501522f820aac3a1122620cc083912d0f1e26bc42587d502aa2eb2489c3a102ba2f9247fc78f02ba25520f8cbe103e22f4a467cbc117da2ee2466d43517710aa602e82a91aed21461c7894e906705741cd89e690370e1c9ac93a90262213c5f540e981d211aa3c7c78f07361f460ae839517891e3e9cb81c502ba0f2c156835907ed05661cd81588d030e54613838f18d918561ca89f7071e282a301c3950742180a0aec39502ba185434083d314120e5467b859702122ffc8fa8b828d030e540ae838b185d18560ae861187422c4a301c38b1861156e163861482bb05741e582af0c06156c0cc86110eca0ddc17e8fa88c23156c301834f02ba01441d085d1145a308c5d689af20f2133426f820f1995156e301834f02ba0abc02883a10ab633cc3c787810d4a3ea4184801b21ba001c1338241000601fe03f82348ab717442ad838b12ea2dcc5fe8bf48c07) (ReplayFast.packedGroup 6 0x1d6408481330bae52f494885a702ae027c2458057268e3022119c0b500da0e845a040f98c3a1d8a015c04b01f200ac4d893571145087e2fc80b5032b0754a514155a94605540ea40f9809600ac001857f02e203e40aa818d9a8a25820aac355026b0ef419640f98afe351405a85f903aa528c4b0402b809615640154085874a0f0c9898c248057012c015883b0006021407c8c21027a2ea409a8a2881f320ec042800301f204f40aa9357175e04d45174155810a000c41d80f9027a0e845168bad026b0d0c9a740f9a1062134434884b0faa48d442390d5030e15fc29585d10bd230944f98b5f26ae042409984032522308c904877502ae117c3bb809f0b4e08cc11c8c050de211dc25b8505181d02162ac808502aa000a042c34f028d00ae02583a1031a156441d800305ba0d7c156908310961f5442490b30fae211c86a857f1a8a061c05a85e911d627cc9b188e70212100c94894bd0bae055c04f8135010a00ac31f805701e206543a3872901f221c20cac195180a144404d8c08831b012c2ac804b000620ec0aa418b816a2d020bec1cb2945055605a8b0115ce22f44e74147855a4c5a025c14700961e64025814702aa05f44b9816d00060acc0c5875723ed012e0aa8147031a012c0368972831b05540a3800302fa25cc0368c610566420c423914321aa061c0c6835503960fec1d281a918c506363ad818ba106211c0c3857f0a5617442f485a710961f5442490b30fae211c86a8187140204240999291297a175c0ab809f0916015c9a38c4282db0d548e64155828e000c0b68155031601b410f91d900260e940c68387262625320c5c15502da000c0c58389235e093a0b6c28b1912051c145816d02aa000c0369083244a211c86a92cd033a2592145c16d02aa051c001828b06aa4734841884721aa4b341c78fe712c50a2e145815482db05540c68147000605b403682bd23b2004c1d2920d2626246215ec06d244a33620b6c155028e000c14582bd0bf202d40ea816d1eea0fec1c783b3069e258a15ec003056640b4841816d108e0fe486a8337259a0e3ca0c934f13e90a2e912840882ab051c05a815500da24ea10fc06d244a198a0c5d225070e52320b6c3a5031a4c4c10f41478316000c1c5817d030e0a2c0b6838b028e012a145c38b028e062c8ec804a828f0e2c0c5800302fa061c0a391d902db004c1d2931317e5051e1c5828b02fa25cc001818706aa05b41d0814717e90a2e1c5818b000606040c38ccf23b2004c1d2920d262627b2127d083108e4354966838727cd087e1d283c9241a336a0c5c003071606040c58c630afe3514841884b0faa15fc4b98bc117e6043c1e287972412484c500418b83020e2c0c58002832b04cc22740f98f5a1e9415e80f88317420c42587d5246a21243eb884721aa061c2bf8c6312e635145f9834f055a0f144628a010212100c0999291297a055c04f805701e2062c288809b1885062e62d8c3b08be2dc20c0c38b02fb02d45854171816a24ea0b6c1cb06aa21820afcbed1601055605a8900828f52cc98940cf89ea1a9a05ac059028e0afc70f40af860e0c046b84059808e0e546488147019e02bc05a817100b206640aa85f70eca18c491683d7158505563b28d5f095102d60578147033217dc0aa81710eca18c423b80b50bca17442a684eb012a21244009437093102d602c80cf015e05c42f2940f028e0f543b28155017a050402385f9072a242c4fd81190f624f2c63980b5031505560578059019e051c023839502e21794a0783d502aa0464917898282ab05f448340af80b2051c485815500b2051c0238395015e057ca5a809f0b520bc2057c1552106051c0b8876502da016406780470ba20e540c094b5013e024c1cd819509d60bc4057829d00ae2d240cc83d7295652d404f88491002211c41580150b2a0ddc3b78b7b059619e423e419598de137ca58829d16f106060aa9083108e05b405e8147008e01642fc83950a4a52d404f8093243e31bc61a8c7282db051c02c890b0912057c0aa908302e2051c2f393270eca214c3e280bd019e066402c8141008e17dc1ca816d296a0f5c04f80b32956024c06a80af053a015c0c0850f0d5e2bbc64684811fae143c2ca8d7316ea11cc9b9940083030e544c0416d808e0e5426f8c7a819f051c02c890b02aa02f40a38199008e01642fb85d1072a00540678601108e2124429882b10021f140b88765030205b42c791a70bca18c423b94b507ae359404f94ab012603544f282990a8a104483f821f032a52e4632421f8d5e12743d7416d82aa011c05e8395019e174430088530f8a211c415814700b252d404f809302da0354127828b043e27fc63a421f808e174430088530f8a024c02c94b5013e035414e821e8517024c1ca8c6718de104c12f849a849f05541ca8047028e02f406781710ba2180442987c501260164a5a809f01aa0a74423882b03021abc0ca821f192611dc646823784be346a10fc39516ed06561ca804718f5062e0498ec88303055402380bd072a033c2e8860110a61f140a38059296a027c049898101a905f60df889482e3011c308416d872a31e40af927918d105560238059072a051c0df8982828f0e2c0238395185d035e41e82c502820f741978cfd29a215d4038943e819f5164a2d40b589ea25ea029c1eb2421011e0298059008e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fd46fe822d1f2d108e5f48bbb06ea2bca204c2e922b60be2202c5d51f9e2124859887d0a764a345d04403863203fc18943f7a8fa2bd427a8aa487ab08546fa43cf89ea2bd21ddcfdd20ae08b4712439f95962b4c5438a3f20562b521c3cb3900562902077cb5101dd0d9e56f8add0d0a20bc5704347981232ec65b8c9b195e04dc3a486710ab90d0e09b815a865f271c5668a7715ae0dd45204149829246ea154c9c505522b3a196c3c716650c8e26f8aac843f1afc10f4315862a315c1c38bde862b0e7c9e642db89d613d455942d183a20ff215fcffb044a41b2114ca75156a2b543a48494843b3b4c0d08f268427084c15f822904390b167158e1d0a72376a109c2bf1bea084c6fe42bf9c1608a47db42bd8c360b5a15cced10eee3b52145cba7016a2952127c003270e00ac5698a650ebe2712119cba70056295210fc935147e1bb455e41a989ba13d4498418d8bf23cbc2478529030241b20c4c2d705d106065aa8be10ce22f2208dc31902360c520b8c6471af9057e2c3813322fe4ef20abc3031662152208dc303299d028e1619453047a08fc10680a3023505561de83fa810b48fc0e5835507922fec0a2855b02422fdc2c785f50a6219a451385570ac21d4443f8903010a1b8c39c8423084a01f209ac09102fd043e26585750f4503e61a78314810b23f49b6402b8096033c01580bd000615fc05a85f9010a0abc64480f9026a4bf498c81d506a605cc0b48155021e06320aad0af1e2a032c6ed4135800615fc01585d10bfe03e40b8804b1912021442380cf016a05540ce818d026a4eb20aaca0117e228ba07cc085000600ac02580cf01f244f40aa40f9810a03e20aac0b515e231545914085800615fc2e8802b0bfe211c86a80cf009602f405a85f919124ccc0428135188e0602042d319010a4bf209ac5ff108e04d45f8881f17e504d60af8b0a819f033c09a839b17c104d61cd80030056012c0678c89026a15fc2e885ff108e20ac86a8be715f62f4c0aa8bcd0ba217fc42688691092200405e85f9054a0ae46254155819e00ac001857f0ba217fc42390d5105604d40258c8917ce2bec5e982a51896027c8558bc9009e2d5209ac0cf000602d457880f9167a043c09a40f9816a4e8457840cf809603e49ab802b017a000c2bf80b50ba217e40aa8189019e30849948ce6819f00ac001857f0ba217fc0c4818702e217e405a80bd01f2012c9ab81550eca024c8578105051a17fc42987c509ea0a9406c8057019e028404f884d10d22124400884721aa02f42fc815706aa4b640d48ec90a52149485c821f1976207c604421f93424d9435f84771d4906a62ff884d10d2179c10f9329122e06a4666421f8bce23b460781a988fe132c35f86e10dba1bcca0091e0831302d459e818901f204d601580030ba215fc2ff8849216614f442987c50fae012c9ab80b5117e2d0c27a84050ba204d20c4c0b5167a02d4001857f005617442ff80f900964d5c4248189109a21a44008b431646025459180bd0bf2033c4d093650ae2027c35f84771b6e2caa0c4c0f9016a2cf40018109016a273c1aa8003016a04244e781050056024c001857f0ba217fc42987c509ea0a9406c8057019e027c0258765077e04bc426886926ae02d45a181891636013c5734189918235c48558aed165610843639311271503e601580030afe060407c8093215d03e61c58c5b009632241c58c6307160604001857f0ba217fc423881f17e603e41aa802b07160414001857f0ba217fc42987c5028a13d404982a501b2015c85c8c3b009e2dc209ac093054a033c06c81a3007e04d209cc3c5290903e601580030afe17442ff8cf302e20602048c01118a1012e1cd80a9199e06a498f804b030e333c0d483c3284a1dac1d081891ae60d5401580030afe17442ff884721aa024409e928b2602027c07c8093215e041409c8d7115da01d485c857925de1b8c6654139800615fc0258091027a4a2c04f8ccf03520f0c01580bd0bf204e4371877925de14a4a3141398056012c001857f0ba217fc42390d5030e024409e93010742332a048c02b0006012c0c3857f0ba217fc42487d70122211c6678189035244543b583c30f160e846b9835506be02f41ca88f111de23cc67a813918221b8c9778579043e301ca238c0b26a2041485c8d7100ea2bb210fc04f16c106a60c48ccf02760e84001857f19d602d42e88b412652308a09dc28d077e35cc1aa81450d861eaa09cd0d528fe1664980847b077604ec09c87a88317018422e41898096000c841857f0056337c0b8c84b0faa21243eb884721aa061c0848133252252b4a5e404b8742062a015c39b005625541cd804a82af27cc9948a2e8097062400181570056012c2bf817126ae06365f38d45177106261cd804b0efa000c01587df02ae000c2bf90af210621243eb802b02520ab49ad826304d23c0c9fe8f1282e300ac054415780560e6c05a8af0826b009c0c4408586aa0752015c02b00964c7c0018171009600ac042818d06aa15fc09a815682e302140b8418d843e05c498f857f02af06344d840858056012c98f80030466420c423914321aa061c03682b302ae0d540e5817d07ee0e9404281a924d6308a0abc06d02ae0e846754157800608cc841884b0faa212485987d7108e43540c3806d056615fc29585d10bd2351441d8c2313e6) (ReplayFast.packedGroup 6 0x43742584087878e3e4c9cd80b9002a021a09dc01d0276013c0be806d2a1606348ec8a87138a2b3c1db8a3f0eba10ec3f185cd11162ad4203879310ba2af20c6c04f027612a20bec17d0276013c8ec801d126a0edc56a8a3f1166113c21d81ab0b9a11ca0bec13b003a2a1a09dc3f7027617e40ea91a282bf3d541288e5e82af0884726413b809e00ac8d3801d01f30e6c9ff404f803a333c07c401d877a0074a12804f0276055c1a7817d1a42453c88b9247254e105c1418281241e288c89a415782763c5c00e41558056299209dc13b009e0ef49a483f51f5104ee0a3804e821700ac001812914ca0be4392884302162712086c1811f35007602782ad0039012e1349040803b4c941a7801d00962b4a027c3bd0bf2013c1a7933f229e445c1408283144604340ca83bd0eca04bc953834f05863614a12908f222e453c69091a7028a000c334857f0b96420c42490b30f4e514c11f8d6d03e618d2086c04f267e17e40ca804f248204ea027c10d122617e40aa815703aa47a404f804f0bf2117c1548a5482af043478b88aa82ab043478b8155021a013c532814506a60ef447e8c1d14aa07bc7e68fdd05de08e4785415586a60552092ce1507ea382a086c04f01f30074569404f816a17e407c81d525fa013a07cc04f055e0ef407c4071853a3a9a027c0b50bf201c40ea802b009e179442b88aa820f098c72f40f19ca2095c725404f816a17e403881d500560ef400e83fd05320e6c05a895713d22f8c5798b570126013c27a805d0aa23f945e593ef179d03a62c7853a80e303a4078802b0bca1d941de8353028a53a47c981030b1e2ca43c188fd0736041c0bf85451106102c576909100e23d3a083c7fb0b1e059c2a0818d2122230c45483fe81f30d4c1fc40f1805603a42f282590eca05140158b0d0b1e0d4c97683bd23ae040c18d88fd0c8604140a880b507ca28341cd80f1293a2bb444888b911523f9427a88d481e32e040c08d791e86080479b40e9803a012e1cd8be4803b041c9cb801d0ee6012c1e480e90ee600748a88125041503a600e87730096055c25f8157020e0074001857f0ee6012c2e785f9077a043410f834f058634841fd91e72106212485987a721ba03c439281f901f228fc11989c50c8e04140748bef02bd03c61de834f222e453c00e80030afe173c841884921660a0416187a7020e0acc3b9804b108604141c9861b261603c49a384cd0a3a1014292826904be03ea10fc773041717e4127410d803a000c3b9804b1076173c086839d224e14b20abd50d020f0074083877300960f22083c5f90ee6041c0ab801d267e093a0abc3c706a607041fd4107803a1dcc02585f9020e04940ea94a307910496083801d0ee6012c092915107910496083801d0ee6012c2fc813b073d04363938a64820f00743b9804b0249028e9b58085a7fa091a00ec01d06fa4cfc2a1401d86fa007404282b3205a0e840518cd3097d0216042801d06fa0e84051834f0ee617e40ea9007073d021600e837d0742028c3b985f9010a0e7a051c3bd284a453c1a791172482028c2fc8194803b043400e933f069e052c1e380470ee617e4083889d038a082c35c821f02ae15942c68d7b091e14a47de4157a1ba052c2fb8531082e50ec2d881bd017209d4199832b141e055a10fc5f90db6436c13782711b6e1c643c481a905b62022105c5270bc6052c47e8f930852190c10f910f083e13e4195801504ea082c42a401d821a00742a1c047079100760869131008e00741fa8527169a3ea200ec773021a011c29383c71f2647a44ad8b4d003a292c13786da8a4f163410f40e981d211c20abc30502ad0436086837d069e0fda20bd0dd082d087e52a8acf053e087a1fbc3c523350df61d08125873a299200ec6b90bc600745be941b27b61f949e993d10c6a42f40cd868f06f9043608685f903aa0494a5183cf8ee6333c1e4c38d150d04964cf8124827309c47958a7e824b043409285f903aa04e2092c3a1126a049452a829d043d0bce138826f144504361a983a1021a072c3ee84010532087e2e78a55154e2b3c34f85fa821b0e842c781450a62043417983c9010a1d441c4924f043e155a179c3a10ee617e4179810d074204961e7839d02490f3e3b98725126a458c35c8881156904961e78a62821b163c0a28531024a17d41e480850ea22fec1c4810d21ed04961d087730bf20494179d241073d04961d087730bf20d4c2a1872505e60e7c3b98a55126a0fdc42688690b1e21dc341814506a60ef4a7481030a4e04941dd839d0301149e2c7887727aa0be40c085268a87173c49a83f7109221f41ce852c85e71a0c7b88b4f1f0a3cf417981808a7b2e04198453b823e500a1e7c5cf0a5a42b41e789248a5b298c534869f2519149e5318a5f19ae290a292c9bd170e26fa282cccf15a50c5618a8a60897f27141db8a3f23122a1a25bcbe715e22ee41ba89e68953476456a449d89ca19c469f449b91be359a1a4c34916bd032e065848f131a25a44d3449580c2278a245ce8d05da0bbc16f8f0488fb24d401589a888c71cdc231447b8bc211349af852288eb24bc05a899688e72af43178ab488c74684463445f926a02d44d4445d8b362cda227ca87159e153c56a40cb931e032a222c671195110960a8805d2575032e3198ca509ce32ca060cee7018203140658e3a845b)) (q (ReplayFast.packedGroup 6 0x2b3a028c34305a20e9411983372a22000c03b81d1239e2be49148591089a142493a836707020e7ca3484cd0afa0cb40ad80511641056e1d28337000651a4084839b07162f841a78c21026e056c61c83c116310cb6001852b065a127458d838b05d630ea196c347065a2c8a1cfc3b7073e28621dbc29f14510e7e1cf8f5b14210e7e3508a13143e1b1c2e9438186ce0d0c16881d12452164457c91cf2a22000c03b8cbb077e0e2c5028c5f093a30f21b3c34305a20e94a8881d12452164457c844d0a1208cc8e78337000601dc4ed810928d201441b34343aa2208cc00183a1068601dc4ee8bb1066e0e6c5aa834f16c242640288ae886870e841a1807703a20ff41c592bc86872be41d08233066e544400181d102120ff49cc83a528d20f2c59283c5163a0d0c581433b888a3392119c1d1080104361cd80a880ef043403b833b1a3208ca086c33b234e04341cd838086770cec1c0c07714a90cee03b81cb87422eb203bc2ad00ed05b630f862c81eb088c73040ef845e086473f40cf86a6033c6708671194d028e1dd80a3045e08c470a40a3a40a3f3203bc16d0396028c341807701de43a428880f481df0cec1aa80a323223d5a051c0a306760d540e580ef273e1f82077c0a306760d540b681cb1f3603bc03b837d83020e6c1a9cacf0ce22a9a051c33b06aa028a00ad14300290cee0e5840082db05b419d434597a2474219dc33b0566072c9cf433b856638b43f0808486730e741c88a98866709941348e6886530ca4524833b14d90ca61a2833914890bce6c7924d1a690bbe76a8ec30a723922176d0251e2214e480d42e598fe000a116c22d111a08841ea42df9f4e098c74a42a9855239e41348fe0855309941318ed083bf077c15442db98421a8434f8c0a85b33694620869f18890aa659f86a1164901ae03582a905b2135426f8cb285b32f54035c06b05b21374270899685b301ac4ca84f519550aa6660880909d632b2102c90d0406081417a82970cbe51b405d81b108c1093e127828d91f20e54459424f851a093c0f481e503d60aa41f7924905da0b7c7e042a983d207949b5428d83d207ac1b9824f051a0e6c456428d870a093e14688d30716229a0aac00d03d24d12086c2a905b21a3c0f482ad00da093c0aa93fd0bca163c3f286b71fde1a0c08642d985520ab49fe936a85530ab412781550b1e35947ab424f849e2f72144c2631f45093e68c821f978a085e1ca8a648033231c0fc8f0721d9005653a8a87244e2b52006c8b5251200540068910802b00542f288b52986007405a85d1094e23b44608917171a060c26686bf0031005600688b5072a244401588fa801b005410f84fb042e003210fc019081a0a2413e8098842f00542838216801b0034315861d0d6e43b436d82f31ead085e36c80188417170c2d8850d095507be1e8914e83770f4447e91a483570fec0a381d482bf073ca51410b83923eb2081c1dd037503ae11e8ad881d331c41ca8ab081c330bc1ca8a8681bb2e0c039c39514a901be465839511490156074810b00aa01cc06e81030c4e189410683d101c2197433b82b500de4f04418801e81c310fc1e8820d0a62163c0a2925d0b7216dc3a987f70cd90376039814506a60ef447e4073821605148d3807306a6037408c83c529b903761a9814523ae0fcc47e407380e6015421f86230c4a1884313867902161d4c30b80e101ba1c0492b40e18ea61bf492b40dd81c61c2a039c07300aa042c3138c971fde0ad2039c5310b1e051402a925d0b6e17943c2405581ba01cc8d385e508360154085858f0c46188407482b501c249bc16c8545002e4bc412086da81c3189c3118617021601cc02a82b501c608343a9862501d217943b2810307a22bb4223866d24361e1206ec1450ea644bc039805502160ad41ee826d01ba1c1c1b6815e81bb042c13691a70bca106c36d407380aa042c3a9862301d205142c791a706a603741f9807323e214f478c40dd86a6051447e407387e64ec478c405582160ab48d3858f0216015407485e524fa106c3a981450a6201cc17a820d01ba15ec3368d6304e215ca06ec0e90bca163c02a8545028a1d4c085927d234e01cc978820d0a6237cc25185470ef60bd420d86270c4a17cc2b78665088e128488087e901c2039c06e80eb23ad038696c883701c203ae14b832905ca06044648e6720420d9434e40738f0a53cc075872a80ab469c2f2841b028a1d4c311858f0a6206ac02a87850b6e1d94334820a80ab06ac2f28119234e106c0a286270c4a1d4c31180e903de08349e0820b0eca0f440478aed00e60152105c683028a49bc19894d7040206041c08ffd1fba085c712420187360e141c88a7a83df325c0d5c2b10215065656d8395146103ae07580ed106d042e12c8fa881d317940a280e906a6469c085418d872a0e44532410b82160e5409dc39b1789042e5328391152d03e66e98e7904623b2a06cd1fd0ac1021e0438e2f04d23b72043c26504c638e2027c04f04ca098c72d404f9c9609a479c4047870a2a1a00ec01d008e0d3c07c8a87070a2992023c13b02960f1c02385f9265e4e5c02781bb051624d404f80870551013e027813b008e07040a583c711fa4e5c9978f930bf20a2c4e288b5159e24d414f8587055213d4a2f805d013e214c0de87c501b2266c5fc9091254e38fc78b810a82fb) (ReplayFast.packedGroup 6 0xec18b45718992131c2b193348adf02d4524455d952e02d4642455b99da33bc2e345598aca51922abc55f10f515466c18c188a77133c8324201840214ec1c5837f14b9153e4bf80b51255152672c82631e69149e80e8e8f09264062228c45508a2383a064c0c90186372a063c0c70a4d034671b80d1182d127e252849e8a8f076479e42fb9fb641c417d8f208a870e544e341198232007a2a0c395154d14fe2708c4f155d14f630a89ba8a77296c1ca8bbc8a5318e432b82250ce5149e6c18e37017e3a7a226c241033211321d1d08d074512fe3269102893b0dfc07044238eca066405683050f050ee60cc83d7274d0e8e6168a9486eb437425642eb8c060baa1a6c6470e1d0c961ca80b5190d0bae1758a7b071a2a62180c1e50602007a18ec5c10b5e0c0601d84aa85ef0c2417e927285d70e5c1bf8a88831f18ec22a818e849b406c761824d1fa90b4e21189e880b32b3c4eb815f00b22cf44eb839b17c20e840af802b144a275c0af801d1842339c1ba8a28852f1fa414b42c58c9e1ccc609427f8f8614fc05087bd04be47e20afcacf19c20e6c5f083a104fe0b1404982d31a32073c4ad815f19d22cfc61083b9077e3952169c27f058a2f84672843105d645ec2cb872514521f6459e42c580a226b213fc38b18b5086e8bc830107f1082e3fa83af0649080e2a4852483c72a4c1cb8ac682f717843c34177a4661272088c01b1f5103ee728825f1cb50116022821b04ba09146e44045808a097412882c4808b03ec1228e8b02a63902010c91b13a601844fc401b800201140bb865121da00844b582dd26161cdc8678d01003603040bd82511eaa404478882f720120fcc0d0901702220c741b0940b0f9105ee1f28e5f1d2e392475c8eab07e6094c0a983651d7a3b4418e81e30f5a1fe41a683ff0442080c74240c19c0a09446e94001808a05dc32890ed000e4c2c4b58737219e340400d90dd04d6030468c85e101b64d5c41d8b2900a21a3c13783bf055e1adc25f82670912082c07b80011c3238546ed8dfd0342051e1908a74800300048248f231de2068405f89268003051c7fa8f0d1dc23fdc0a982390001051e112848d23aa275207bcdd31d863a142468eca818305dc4b58737219e03043b293b91a020d7c328930b008a09ac876802105ba006c3b983e504de0efc0a381ab02a205ec6e98e491d723af47558e85064203dc110942082f70f9423e809314aa0e8c13f87fd1c1a05ec6ed427f817e3bac1108ee0840b397c1348f86818301140bb865104e209ac87680072616437460f90db048209bc34982ad055e439c3c285e71b6e1c64035849120ca38847fd848d20d901160bb8651261625ac39b801b07f20114036820501320a14060847c840b08140bb865121da001c2f0827f01b7307c06d427f840a05dc32890ed000e09fa162d00102a63c3a13fc27f048d086e10d8dca808b08140bb865121da001c022827f983e0262133c683214643a210dc2511bfd0116102801b07f205dc32890ed000e4c2c4b58737048e0904349827f21ce1e1410d85e114aa00ac022420580364c5a0bbc01b21ba3c5c3c0864d21da07e4003803704ce05dc1fc800300fe0da460f4177855e05da0f0c99117b505de86e87810c9a43b401b800702ee307c1338003095214a41f9801300a2073c78b801b0a7607941a985bd01be00149858c9703c2143410285270a5a0b4c16287d3126914b68ea8e490a723b52294cf1702ee006c3c0864d0a761d8400c81e506a643748768037000e307c133800309520fcc2948c9703c203b447e814502960752294c7810c9a43748768037000e05dc60f8f17003614ec3b08019003a1abc294852c8a77006c78b87810c9a05dc86e90ed006e001c60f91590f06179c294852d003a00641578aea8a5b193498590dd0a760e2c5b68c3f0a5a0acc383870512de11bc8228c368a77193498590dd14a22ac429682b30e0e1c14499846f208a2a8a296d0e907fd14a613380030a4f09441764177a1ba1e0432690ed006e099c3b280030a4e12a41f981768a4f1e04326801b1e2e07e41b7826d23ca4e0c2f391788a4b000c253c4a704ba097c27ccec11d9e14e472344bf8eca4a949d3401b9b02006c9fe87808037360400d82fd077e474c8bc401b91b643746c082670036001c3c08c1f000601fc1fa84a9972a09447a88ef70a723d4a253c5ef04d234b224ed0a30d6d123e6808651261605e2239c32b09660c0c88d42d387fe26ca080c10106de359c16941bb936a27a44ef89eb016a272a006c00d037503ae00680ea81af003406b4461801a4fb2227c00d149d11360068720888b003436f428f801a0a3a18bc00d062d10fe00694d08877003434d4437801a10da214c00d2415106e00685c8837300340dc40ab801a02aa206c00d1a79102e0068d6c880f00349714405801a1f2a1fbc00d14410f560068dbc8793003491843c7801a50021ddc00d1ac10ede00686ce874b0034576439f801a525a1c0c00d16590d9e006910086a7003491b4347801a46921a1c00d238d0cb6006916e85a3003485e42ab801a4242114c00d0c69007e006801e82b700741ba83a114e10146156805081e7284c33889da80a3014452a82ab00a207440ad83fd079607449b0806d2a2201dc5698ab5147e1a8c07983c50451056e028835303a21a0c7af8051053e))) (q (q (ReplayFast.packedGroup 6 0x9e013818e868f360424743458446195219cc39b06710cf620b8d4e85a30cf41a4405380a6093a167c3d1284a0b441bb876f059e08a2153c1eb0e3a08a2148d201074d01ee26c807a851f0f4414741b3974a2a0a0c2c0bd022602046504035818a071c1ca800b006a141c01d8185138226fc4de841309ce419421681b2830b00d428380c5038e0f94005808318a60d140924035818a071c1ca800b054e00d42ec89c5156a0e54553847909aa1d642f683950872162402f91b9069a314c295915308b630cc40c809f14ea169c0c2925e806b0a9c0e380bd07ca0a440e98c4d072a002c55a80c5038e0f940058035146e0a861d887ba806b13547c08395252646e401a8a391ef50a461ca82910542271406281c7072a0f940058b1301c22ad409292750756104c1a3905d07ba29d2150c39515890a461ca8ac5054e03140e3839507ca002c5898ab5024a178493a876508260a8414842a7872a2af20d9d29b0db503161cb91bf2722146491981c7072a002c55b8ac709722afc26a82a724a6271c2c180c520be0eac1d783e920762a2453b93cf04de47a2062c39503663bbc1ee83d714ee2a246418341026e489c24b8887018a48e2153c395157e0f9448483b10142417c777827920760a9c52b4291882614ea0e3c291080e071c1a644258c9a191c3854407872a24d2148c39507ca24d41488aa724660552148c3950016269428f887918a606941f28291104e2af2148c395156a104c22584cf05620a421c7c76107910a863c282a10e0e40ca1c1c3c906a61e121a3c3af0542441a163c70705510a4638a906483f716bc0fd41b1872a2ad2041c395156a002e00593550b5226bc1d089348017020ca78851300164d540418425162e50442b3924b017a45dc04081b0821b45dc175400b8106109458b90a302260b1c00582912146020c9aa8425162e02f428980811c420e5c08642c7a6aa144c0418425162e428c0058291058e02f404081131c420e842e942c7817a17240868a0b00be4aea149cc67072a2a7a148d0c10ac646720d8c291052606c471085d30d020e3c26d8c2885270e541c18a7d15022b944dc4291961e172426d8e210362017c2a141b18a7a017c3408a8c821b2c3c26d85c88017020c0d981af03624d5421285df0a2615cc005810d214610cc2e082eb284a04bc2034113817a0b841ca8ca280734374a0684ac8017020c0d881af03660a4c0899355084a144c086803905d6002c1b9837905960c7420d82428073020c0d781b304ea4d542128b17021a06c41498113001615cc2ef851300720a4425686db08421f3a148c5df0a26106c30382c70ab100e601c831d052100e61ad86db12ba00e425585c105230de417541138ae64d540418425162e177c289810d022621ac311861706b600641bc85c10e560c74255803912b9044e3698425162e177c2898753041a23f419a8291021a044c17e852f0e0a2a2c3034293810606bc0d98007001606c42ef8513021a0a4c2db84af0d5a0d1c60f4293821a020c2b99355084a2c5c14984210f9e00e4215835b10410a4e0868083036609bc140857326aa10942ef8513095612b486d89e10d5a0b2c39d85cb052600dc2e2839501260e842cb8d2d053a2e122e9ca9109b62a32149c083084a0a4c0419355084a1712149c39501262e0c14e82928b97020c2128b1706b517160aa8a96868f0d1c161890e8b6f032486d45738a2621e22a0d0dd29f910960e493608107254404141258a8231aa041c4250742172c05e85df0a264bcc9b091bf055e28fc2e2808326320cdc232882d053a40ec09284db0ae5020e2db80830b8a028456a8a75150e1d2441f45cb952e0e5c21245c5884a0e8455e4425a6aa332c21285c48b932aa41ca8c6c8b8b177c9aa91bf195110962ef9355084a4bcc5894425a6aa144c2128a2c8b6f0abc1e283f9069e0432212c4db089602f42128bac810722142d4919d0aca144c2ef8083089d16a62d485df24c64d540d645a987ca4d540aa45a3a63a0baa086c10d14ca04349aa859b873a2b4a086d3550219166617c82e9025203fc9ec45738fa626f22a8d0f327fa12b2297c4af21b61b6a280c46f08d60134420435d9c26094c70042e1966a2472089c35b03de0d72068c11305c2034227bce2b0eee389a0e5c1cb14a9130e6368c7709ee26145c28bc31021113e303852f0c190d2e1a589c4869b0e5451f434580be4a8a01dc5070db200ec2b8421b82aa06b63088a9682ab0e5c58940d18d822822064c2c313c1031e4958a8f151a411452440b7816e388406485511bad02de06380d081632ddc2738b7880771b6403281ad011202c4137803b1eae307c28386d901720a0414280b702aa03c40e985010e260d148e885e10da2086c4f040f1869a0974078415581123d5c60f868f1ae6055408e844f183615cc1ca84c3126915ce5c18ef3152d130e150834c889f04740e78b2f0d761924325831902e600f20d6c26f00763d5c34786d9011206b4320933a869b03c41318f2c835b090428388790a02019438887130d761d942f081ad23b50c5e82f905d1c32373c75e403b8a0e09bc36c80890076307c388403b8a0e1b641378317050a022411f803b069a1aec34387650bc24fec3c18563219e130a1a6c6d904de141c38843178c9a0d3201dc1e90e86177c414847f0ad2110c32684ab089e) (ReplayFast.packedGroup 6 0x15a48c88470838b071428785110b7616ac2588257056a105c141c12b04a2347a12bc1cb02564cf400d89491b2d07c609581cb84a2091468641c58ad2157c2368fe308d501b6298945480d309bca5a400180d212bc00082de80d3000404c402f87e60262000c68f00021ae435d82af01fd0006000806903962764036802f038a0724157826f0805072e34786490d6e0abc347864900021aea0c9cce3016a2b4a036c069005e07144cd402f80d201b40e8899b005d03be141899d156d00be0368069032600bc157800180023ea2017c5e10d1e316416a86b71f5239e431b86410c92192c1fa826f04e209ac76591791d863b4c1a68e3b01de00bc742419380da1a3c03486b90d761934324864b1826000c0e581930509072e036868f0d7619243258c1300d2074435c803b039e237c46e80bb055e01a40e7868f0d7619243258c1311ba04a4320864d0d722f440e881f107e20d3c10882950df6072c420846e8397119415d81ca83e30fe414288df042501b6036868f0c9a000435d406d83e201b2121cd0d04ae340a036c06d05aa3ea413782431336100e138871900d63b22036c68f08061adc03686ba88071934174c2ad1f5103fe3268fa881e30a1420180ff05d20112034c4b90d1e01a435d864d01e212bc034c4b900d20b5429783fd08f609bc1218271055a14aa23dc26f04863224914805108f6158c13884ca8a5f09b47d4452b80d61c642a4406989721a3c03480070d5643b40f844b989720abc7a445138a262a74278892e8a2713ac271892c897b0bf416b800926d112e635c82df80362daa125c2df04a2092c73a44b79336397a257c2af0d71125e3a994670cd9056e03b8cb9196a32ec591815b14310a1618c82f9008902de03880b7045e092c14240b7892e094405b82391b89125e14282391bd512567e882631d75114e22b84531d7d123e71182531c05114622b84512099116e7a682511ca506a622d81a909c22aea065cf7304d23952035c4cd00d642fc065448189c2137436389aa88b706a4499442b9e66098c5ca441780364cf207ac0f504c6094414282231f1903d605b80ef01e910264c983a112590fa64c482bd02f10f2e02480788667367c1118d68862b090430c86290031055e18a8157128d0c567b78f450442378a0abc26902ae370a186c3a114a90b4e2518c96857b1934159c03721d90a7680682511d650a26307860d0aca508a124c7a10f3e15942d7860a80e301c41288248850b3e741318e8a8507267404b8936850339cc10a8e8284b73b341318fde84b338c41258e2e8493092c73842438d721a348e189d8843f231c1c44203968e44a20fac68f0c9a1aea0e0d1bf193106ee2f0825b0d0d067675a8eb71c6a3abc6e682491d6105661998eb504c63f22085c2531da102de745824b1cd102265b48e96810b22845aa407185123a42022c21f00e2011404293fd03ea07dc00386191dfa50ca042c21f008a06ec04280712722042c05e936b1eae084c0448ef5097901160388085043e06ec05e81cf03920fcc0228f5726d61a6401d828502b202dc28c82d3038206745214159a932084a05bc21f00e20fcc0dd804526d60a1405b40458376021410f807107e20fcc0e78ae30252080c9b480070066084c1df804502b226d2109c68f1df9080e0e78ae30252000c87983f3049e091c253865127020a140038033016e3bf4302862907d21cf2038c21f010a01c408583fd07f2073c1ac419d810a002c0dd80bd01260c5439a419183ea07dc00482bc82170abc10f4085810a4ff4085821f055e4daa042c10b043e0abc04282428217087c1578191043e042c0ce821321e63604870820284273d5c0c8c21303222d52109c21f02164ff41f883ef01e1064610f810b27fa06740c882830dfa1be453582ba832306ec10f810b27fa1a3c0ce80710322307c157800f0112154c1fe91bb02e607020c8c1bb043e042c9fe819d032209ac14092fd02e6084c0e0c1c11f35084e38180b68323087c08593fd033a06440b983f50425064697e821e8217087c157821f1f5243cc0ce810b23ca096498c8191000e00dc60f8efd1b5e080a085c21f0f324c640854203894e28ac101410b999e042c0388a5b146629643f38a6883830a740e08e650462372a0e0c2631db602fc6f6419d80e2042c1598bdd00e212da025c04b1d4d042e0858fad043d042e10f81c100e20abc1e5830c80e3087c038801d02162f72038c21f033a0abc08881bb001602a452f8a43012e01c218ac1bb053a372c02e8494833b087c0dd80bd003a29841c58bbf033a217a169c7090e063d5a159c21f055e0f3418641bb843e25541598799081201b40e28077062a007416981bb0b9e161c1d08a3314d24ca452c4315862a2982159c2b312a90c561d08bde85671024159806d00ee0ff42008359003a0ef418a4409856601dc02881d1133e0d6460643e98c420fa21c7c783071e1e02203c3af07da200c403914322ba4ddc89c43e98c520e0a1f2c3b1103e200ca3743ab883e458c48a8cf90e5a120411443a78b9a5282062c6c9018906ce09983b107da446440188050b4a450c3ea94cb0f21020e0e38035018a020c00580bd072a0f9404b8ea7072e0dfca0b81b3244217ac2f094ec81b30d4406c438787a247aa075c1e901d50d3616e8b9c86930b74204433b870e24220c7c33b1759)) (q (ReplayFast.packedGroup 6 0xfd4124860b04e2159436d879d21ba2ed2009c0110002002c01683f501fe004a016c001001600b484b85df0c16159408a864d079a1e8409c83fc805b000400580110c92004c9fc8c891f71004e89083f102da440c230401180261d3c00880010016428c8b594df005a1d443a583cd19120fe40b683f70102192432680b704e2429410f879e816f02dc038401180220f3415481e50ca20fda02dc5e121c5004600880130ea21d2c1e683f900b6231c1c480530f3d016e1e683f90022411c029c2710db5004684b8053005a004c2b287510e9615d400894df0016428c1e683f707f218643298647084e020402d904704e204aa02dc081212e0394095401180220f0c1fc9047005a425c682931d197e09f44cd81f11c7500460098565005a425c02987510e9615d41e6822b07f20fdc15786190ca6191c60980e50256348c0f980790022237402d412b88e2078a072c24104e21f8400b812b06e21e7a016c2ad0465004e00981d1272600040e24013a642072c01680e502a6004c3ce8d05037a1e8436d8653176a266c987827d025a07c666488b71da1078e0f084f7031e123a0e5c1bd07e6054c0e2c0e5286506f60a980e5048d054e0a980e581ca3e820a9c02d0c9a190400090a300161ac4a6f8071010202de0c780b7061900b601681e503d2054c00581bd191205b20dec1e503d21b6a0a9c0010db500b6990802c825b38e412f82531c660394718402d991200b47d0412b91be4c8a016c115005a04ac09693070ece1af2096d0a30f421e6c1f98bb527f21f3a095c0e50db6045635a91030ed21e6a072c271271900b6072858b277600b43cd94410ece1cec00c8388805b045401640e581ca04561f983f681cb182c2d7879b005b09c40009432804300b40104043848609741318d5c805b25045848b668053251456e80a1171500362988c53038a00344c4802d0aae045401480430b7e16cc2b4856b0ada16ac2af860703ba075c07281bd04da0a0a021c029022a2a8400640298b5600b4006853100521f3c2de85bb000212ac383812d00861e0c99e812a825b193429a853100361cea08ac00d131200b40e2855719fe34c46788d490342054c4e2404384a2345408a8cfa805b0af4006c5310a6e00b4021802d0a6200a43e7800d060a078a006c5370a6a00b416b8b5b038a14c401487cf03ca16fc2b681e30ca2003208ac5391a39010e01b8303025900b60168d9b038a367c29880290f9e36a42dd85ab096215ac2b682df025609ac1988d69063e010c130942b14dd010e1358d69038a367c6808115063e09c41378db91a56196c02182090fda1fcc171826d06c2368a016c245039615ac2b681c5066216ac2de8d010f0e0b0408a82690eee00b20e5c25703e2072a12bc5bb0b5614c401487cf096207142ab856b0ada0cc42df85bd0b7616ac12b82bb05820c7c16a826919f6054c2ad42d58a6200a43e789b713e227bc04d8d14858309a468942bb84d2344212bc2691a0d07160e285310a6e0aeca178256857714d4298936e84af07149fe81ca838b14c401487cf0b7e16f418482fd0616072c12b812b06f6071415d83950a6209441c58d1519f614e40018c2a84af193487680070b7e16f460f826d06ed07162df853100521f3c2de823b06f614c41288d1519f6347468885390389072e29880290f9e078a0e2c365150500a686e8028822b34741348dba805b0454688402984ae00a4181830f061215a42af823708e226240e2826904ae00a4184830f060600b411b81cb048b0b7c135812a846f191c0fc41cb84ae00a41848d9f0606366c6b4831f0ad615b41988db506662d7a0e2c25700520c3c2de85ab0f0e00b418183090ad615b468e8d111a26346c16f8777025609ac19881159a0e0c7c611402d80520af40168d1b04be3432016c25d04d2364a014c55f0ad208dc2368471005a07140148d0d039609a409581151b2500a601482370abe15a423684710ca207143848245056a03b467f82690582354a122c55f0ad208dc23684710e1216fc12b8029061615b485c8305038a16f4000801b048a0b541f9837705e623a41c680ee85e716fc2de85bb0b56344c67d8d1b142e156a16fc25304a2346a16acbb707f5091600080ed1aa609a467f402d805a08de01481f18ca24c2a016c25d038a15a42af847108da00b411b81158e060b52016c245025500a612b81c5089615a42af840308e211b408a82f3069a00a416f870305aa07c2014c53104ba34d40d08a93005200b21a6cd1d04ba3652179c1c50a620454658855f0ad2100c238864708da1c241798dab1a3a124c1608dba85e704542af8569080611b42388709038a0bcc0f1864705810bce87482df8a6216ac00185bd0f0e346c3bb8691158d04562af8569080611c4323846d038a0454179870906be0d340e2855f0ad2100c238864708da0454179870905bd0d7e68e82df83c60b0687282510255045614c82df04ba3472016c37f150500a61af853115260b746868d951a6a363c0168029101a204c3d687c7058204546c582fd058636341a08a72880726240f142df85e609741a642619a36068469b41e38b7a16ac3c382df03c6098420182691a39078e29881e285bf16f42d587870a620aec201800305bd100e1308269069b33ec29c8d1485bf14c41ca87b884af348c12b42bb9a72068468e42578abe) (ReplayFast.packedGroup 6 0xac4175931d037606bc5b5826d04de09ac05292df03b21ba47a38f3d1f0a3dd410c8418835f122416e815121ba43b415e831d06160bf40de9175296a06bca4f41bd83b2146c7808f7b083a3e2a0ddc6bb0d1e1a2c5b582fd06f606640ec84b6830b00e4383805d05620abc00592530b261a1c35d8b47089e1a3c17581fb097a2daa01cc01500321c1c38280390d761a3c924829d21ba4c2c0de846f08a21c1c158840920a6033475c40398032017475c826304a23f3401c901080bb0abc068835b002a06ec38386fd030a0ac4157805d04de1a3c35d92df20a63ae482d8eeb018612d44be839713450176924829d21ba4c2c23781bd08a20b841cb8b93142a01744c941bd9b9a094470041bb830a1b9c011826f04d6056486e930b004f06ec75a8ff31dd24154709904f017e009a0ddc2691b9a39fc75982071d5d067682c82691d71061638286ff0e12008c137817b82b24374985819d04d241620b7c00b05620abc5268185124505b63478b6a820709b41378102816f0ac41578b7f1286137c27880b716f635ac5bb4139855e0ce2037c33700dd048622c81fe80df01bc00c82b113360c9a07ad0dd08da03d2080c49504d20994735406f80de002c00c82b1055e03441548091068d01be00c82b1055e034403780d103f2002c36d930b060605e4048c33f027101be0fc800b05620abc13782a9261643b41818179000e0c54a5a81d88033005415882af00de1a3c0a980d1008a037c04885630aee15a408086bb003205b2080c091055e01bc0f4826b02a60114068826d0e0e1c14158861b0c92192c32686ad050a03c418988c7023a0dc411e833f073e0e9460a804d03da2e0a048c2af00de07a41358153008a037c068826f04da1c1c37e82b10122185c30d86490c961934356828501e20c4c463811d06e2507411e833f073e0e943aa8c1511c6266c68b816f00910246157806f04d61a3c0a9804501be034437e8705002a0ac435d816d0cda15942bc856b003302444358018812304843d889fd0bc605fc87694f501220c440808371094100660b6862300de1a3c00a86bb00160abc1358153008a0344137870505620064a5a833f007207646bc8b8282db0abc03781e90d1e005435d8153008a106c0b681f905960baa0b6c06f03d21a3c00a86bb08360abc0a98045054e1c6c39882af00de1a3c00a86bb0016054c02280d104de09b438382b100720c4408b811d05d6474c1d294b513c22bfc2194039801609bc38382b1055e00e41f4800703b252d460f41659a1e02c44a1406f8e0e1c1400a82b1055e054c0688045067e01bc00588791df2164c0b288c912ba36fc2808c1482cb43744c482bd271603d606383a1098501be19f82af01a20ac45b5813907d10056157801503d6079c0f281e9249201bc19f8e670db603d4470831f0e0a2d6200ac165037a00540b6870705620abc0bd826f04da1d9415882af0402066410780a5090e06ea0bdd24927fa08040e8842282db072c157849c80d349241368ead04c63f0a00ac78102ca072c0ac8651261625ac39b8069072a0ac41578015043e17849198035076e05b449c89c906b90056157839505220ac414c81c503be48ac1f68015100501a615882af00d207f41dc81f1038a077a034c76505620abc0bd81df043e01a401141bd82ca06f20e5c165039606f635785e7037a078a0e5c1cb02ca0ac4157820904461784919808105c237340de8b3b018d088e15882af04461c1438386ab0d4a08ac98594992492090413685a0845704ac23790dd249209b413781030ace490a111c2b1055e087e0ee898a8413072c0b281f185620abc0f88707040317ac44441f183a6262a0e5c165039644f440582b1038a0abc0f881d908b20f8c7b541f1838a0abc2ae41e386ea05620efc1d91315072e1588165038a0abc0e581df111201a40e841df82ca0ac415783a303be076422d89471ede09b436a84591ed5077e15882af0a9e02d454780971d7107461eb93ce83970ac40b281c5055e06f40e592491e2e1124876930b023a05e40ec8141084642e406380b50745072e1588165038a0abc136826f02da072c052888883971a94355870504d609bc1368271055e0904003801721da072c3c1820101be0f1c14b856b0ad219b20e5c77b06e20d241898044838b164c2f08687037b1c1c011816d82b21e143c0865121da1d94003869282cb0abc19f80d1055e0ac44c18a9702ca002c2f08b91165e31d4588827f18f505961578a970562260c049855d03b2397a0a9c39b065104e62ae81d8825b07642b78b7e82570b8470a411581020b8471040ff88de031a072cfdd1f2e08946fa40b782ca2dfa02dc223047237a2011c02304d2094c745402d8fde20543f6880f08aa3c6c35085288047403c1288eb48027115442c885b101e1ecc78d80970045004600880b701ca0fbc1fa824901fe1c044868115002202dc2a088db00062e5c07283f507de092407f8701005a4a6c6c0801300b6341413886e303fe148c2c8935f0b5e4f3c3ce857508e2348c17e812b1b3a23a427c412b85b20b6c1d981de822b0ab407240ff802203941fa83ef0511039600880b70a82236c016929b1b02004c29240b780263d5c009801107de0fd40298248805b428c2ef8013002200b47ab82470a821f3c2588bb5090646bc17e8190805b177c009801107de)))) (q (q (q (ReplayFast.packedGroup 6 0x24400582b1055e025c59d80b10db6096437e8707049623242b884b512fa31bc273829324660e8463e40b185520abc158809101e2025c1d080b1001609ac59d80f48163002c4a180b124662e12078c271055e0ac4048800b012e2cec03e83a107160e6c02280f10e0e3b22078c01904d609b415780f916ca2e1416187fe812f0224048800b05620abc524892b151e025c078826b01f30aa407ac705018d03c600586db0dfa1c1c464857118050226048800b05620abc0448b3b01e224ac04b8a8e81e30abc15880910016022459d826f0db61c1c43c829901722e7c061c0c5085a020c12640b987be0132044c26f011101f6157807c81230aa4383870505620abc5b5826d04de09ac04880b7018e098c05c8edf072a0dfc1cb80c3125224dc79e80a506d9031e7658e7904323a1205cc2631dbe030c2a78546816f3f6c1318ec881230abc15882a90e0e2dac137826d012204b405b8f8081230e541bf839714a2291c52b80a5227a0db44cc854880fb4ce4a0e8061802a0baa026c019002a0abc2d140198032018402681c300fa16c45c84079855e0d6a026c2b100c2013486e806f0c8e014c3268015055e1b9c03c835b010e09ac0b9408786b603440134079809a01bc3268015055e09bc1ad817280a700cc04080790a321644207404d80c201bc30d82b1055e0aa43838649010e02042c8937927220d6c02688410632014a043c06f0552192c383870508de0184158800b002a0abc043816f02ca0e5408a408788de031c07780f880c301840438019002a0ac4157809080c3018415485770ace021c030801500de0ac415787050e0e192c9bc808106b603440518e150256414469d409183ba0432043c01900c2005415782eb296a09bc5b54061855e0ac4037801500c2006203ec141036a09e493340618c9a018403e917505d501f61ad80d1033901860ee864d012206740a0861f06ae07cc17b840505d5006603782b1055e0064030864d03b20812030c01905620abc0ec81070a8d014e07881890089006603e80530032045c36d401980fa014c03080f5002a0ac4157827104de09ac01d80870032040409080b91f8a098c758412199960e5c63d410193060e5c4d740b98016135426d8cbb18ea031464d408782b21e24080808707ce02e413480c3242e096a05cc3e70172099412d8281096a106205cce611cea0c841f5407d80de193403080f505620abc03e405380c203d403782b1055e014c326807d884a09c422793cf0241014e02987050551014e0378061055e0ac4029864b001600541ad81551df1014e029870a80c3005403782b1055e01f4163835b0b26185c30d875506ae146438385f1001a07cc54d806080fb1c1c037807d0ca20aa203ec5070a321c24383800b00de186c30b82b1055e1b9c3aa807d02a6034402294cd067e02e406e407d8be2008c137826b02b243740068027006601f40408593009103d613680f5027205ea05cc0b9130505ee00a82af02e7008c19f81ac827301bc32681178032492207ac2af06b609b403780f50e0a191c36d40f5802a03d409c804481eb0abc1f1827b04da01bc15880f50c9a0bf40fd811703b250ca08bc06f0c9a005415882af022d05560b9846f0375045e385806102e6385a07ac26d16d5005603782af002a11241ab406f807201bc0fb80f5002a0c2c3c040f580de43b4985805d00720ac41578061006e055454b851b07420c940ec4061a1ba002c28c80dd00c203d459d8dd307422f0a07aca99151e2204495406180160e5455381b1126a018464f40b9933631ac63a8c7b0b02320202ec05d21ba01be01c82a880bb01bc136803904e209bc02e82b1055e12b405c88790b261a1c3038117055207dc98582eb23a60bf496c817b067e03d208bc05d0b26181c2d785ab0d0e3be42f8806f04da00e4138870b04d609bc157816702d205840bd8d8702a61104022811d022e0e9417540b9807202e415982a8817300e415482af0562017401c80b903ee0c2c1a38091033902e62568151055207dc24882dd299232c405c8e490a5a3b0c20e8ed4817309a459d90691e4a107483a406f8072017436d90dd03ee4c2c87684ad00de00dc011830b2992124465882ed017209dc37f80e984a203da05cc0390db643740c282af03ee01bc011830b21da00dc2488fbd05ba12b402e8151056202e407481bd016a0c8c23a41c58aca15d42369250830b00e436d81f700de008c17e81e500ba0abc92985930c0e16b42d781fb02421b5c0c2412187c604820ddcb13018f0e841cb80c6817300e436d81f700de008c17e830b03ca0abc0dd827901720dcc0ff8459038a1704368832c838b1e74173834283774a3c26485c1090a15d422187230451061636583430f3502b622388e2807300e402e80ad261605cc45540ad830a1abc157803906ae1c1c37e870500ba0ac437381c503ca4374876830b05fa1b542378007230a02b460f81bb04ea09cc18b8aab08b102b69d3826d01590716157803906ae01740c291a70d5e1c1c37e870505622dac0f4826d04de09ac5e381c51ae652d43b281cb074a047401e927506da165492241cb8d4a238c223857507920f1c31e41c5983e001c0458435155611bc22c8316837711bc06081af1da63b247618e851d96115c1da41af84a2407c6e7901a830b0614157803906ae1c1c37e870500ba) (ReplayFast.packedGroup 6 0x8c034906103020b44079402381620244010824f010a099c1fa82990002162c34385310be201c43bd849f0bba128c2a280fd039e01f4044862102ee004402892b30c8a2b8c0e4814f25ca008c1be88a0804700840e7858b01620214343809100020724127807d011218840bb801100a2349c2668a5508320e6c49e89d1014e2d2c0c0802281630084571800b016102160108ae300fa0214048c02115c60aa2038c07d004201c40e7910d1a66304c57185dd049e21e4048808905a62d72048c07d004201c40e793d9221a03f42c585dd15c617c457b82a880e3177400581c0804301f40fb81cf00fa04a47d483f500420a1403882a9010b05b435a40719f520fd40e780210b3204a4142801100a21e048ac8001214601c4048826b13860bd4042407185ea0604038408583020212010c021214602c600082a880433ea4058807d0e7e1784157802081633ea41fa81cf025201f4008805100161d04849871d091602040c0807104d60212053c93d0126290a04ec68f0d6901f603e86510c9a1e04046839b0b3501f615486490002109c358807d013a0aa400094df014d01f615480010c92537c03e80a70b3101f6008824f0c2e186c154807d0002177c30684fb0c1615f4a6f90a30bf2057c34c80510161029e0538358816325548658bc917a60a940c0881c814f192400084270d62537c0538fa907ea192c32481290856000a054c0f704c60392053c3c507f602760e7873f0b3202360548a648113177471f82c506a61e141558000810f04ec54b408381c20e2c1bf8a968097009c025407d8836000203cc6191dfa022c046836b0b8e0f343b840738e5a1ccc114406f80de3d8412e8e5a80df09a407d406b860650c2030c5e308290176003940c80b71334256806a802718ec009404f914208bc02d404d8b0e271201dcb8d0b3a117201cc58d0756107c33b94788053047c08c402784ba097c768402583320f5c09780eb06f1004e22a8657002619d200fc075003d008e2c4805f0f822b22010cdaf0e821adc9bd4019853601ca00ac28f001f006401d800f0e0e1c14326803903ca4ff437e8021254e0f2402786870029008600c800f0076193401c86bb0d1e020a00cc00f0076193401c93fd0e0e437415786af01060bac13685b7058628ea00ac03b001e1934876800721ba1c1c382898908de00e49fe86fd05620abc00a80191d92419483681af08aa09b4137826b183e16dc2638eef057e47a40144019855e0ac401d90dd001e1c143838989002a11bc3268039057a4ff400c8ecb08a602241ff822506a23a141358020803306bc6e780cd04d63fdc83380251e3d005671080c11c3a38946e9826f167602746ec400f8032008c135826d0076437415882af002a1f84013814506a20cac2598d7b08e61db42ba817f26163f8c30c82410116003c77a8b1f03b1009e00a82af00c100561578027002a086a013c023003209ac01d82af0732011478b83388033008c135826f04da09c401d82b1055e006402e804d047e47a40e98027018601ba013c709004d01be8f481d306720114161855923a6182a02ec03b0562008c00c805304d609bc86e82af0dce01bc3238086809b008c01d87e104d609b4157804d06560c2c3c082ea809b0abc158803b004609b4137826b0032014c1ef87e105fa013486c81d324be462c175404d9ab2055c0658b070752065200cc02305620abc00c804d03b60812013d0dd03ca1c2c2128fe323220f5416180270ab243e419a402780ba38846f28ddd1bc637540538dc280330ac4157801903b60d6c068898a803300ec03786470c320064011826b04de09c486e82b1055e1b9c03c83db01a20904a4c8026809b052c0814023809a008c15882af0169013602686d700321b4c01d81e50106178478b92a708920e0a011c04d0dae006438080230b261a1c0414023809a1bfc36b80190e0209ec01d82b1055e02c48a7802280a743747f1805280bb044c170892112f20e5403189d4809b013401d82b1055e01f400c80830f023c5c3288d0106160c1498580b90169013601d805d009a164c04187811e2e1944680930b0ac1020e15780d680bb0ac402e8081055e01f400c80830e12030c06bc33905d607bc02240c38076079415785e10f023c5c953865106160e0c106804f092e0f7490e408380fa006401d90dd05620abc3858425232207bc17586870f0217ac0e2856706160c14895405d80760abc28c91bf24661c2c21285b105d619dc167805c801f00ec0f2800f000e005c21f840d010502d60ee94328047437425683a303ca0d44011943303b2035c1ee80b503fe144c07083e706c6149c54740b981b209cc12a40b1a1ba01142a88d2307360e4407f409780aa1d02048c7650d25008615882af05c20e441bf804503de0082044cb8f17ae2e22041c3e10031013e2b2856324ad00ee15882af053202440058097018609b401d80b90032020c02781b701120b1c43c8789219a17ac1a8816904060bec02240898122013c1638ef8809f0a641588091012e030c01d80b901060abc04481d3009e1c1c2a440898186022413680b900320abc0a5925f254216c40cb80db05d5020e2668879072a002c05880c50552020c2168fd504c63b0a061c097072a0224048800b05620a6436d80b90dfa1c1c43c88c90ae2030c058cac11272135455c40978112)) (q (ReplayFast.packedGroup 6 0xaa4001c02f21ba53f40018013003600b400290dd048e0af47dc807e800b00b4023802f039217c40098053003600341f98071000219343f884bf2836177c03290ed21de00140038009033e02ec41d94fa805b011c01781c9039e4374a7e85f10026014c00d80a7006e003401686470cd6439c341865f0cc243b42c8857b000a001c004814f10760902016d0dd005e53f402381cf0036029c01b804b0066004c13590dd005900ce0068047005e073c86e94fd002217c4029801b00664c2ca4c80810c2e186430d859104820e4c3aa83ca8097004c86e802f29fa011c0e7801b014e00dc13583f500a6340418188dd108208dc016403780064374025805b094e00dc46f90ed0c32018202dc01b0ca245c4876800700c1012e86e88db1b02129a017c013008e01040178417008200fc02390dd00960fcc137827123a6278402d84b10e320174764402f807e00bc1b9405380420222009c013008e437402980010c9a4ff415e940d008201bc0fc871707ea000c11a825d05dd01be009803f1b024c62029c00f0095009e86e83f111b6474c253854b0005004e02390dd004253f40e7800b0006266c029800100de009c177807107ea0c0c1358237002501be005800121ba53f400d8d810ca245c48768007001e01861238efd07f1011e02390dd003650cc15e8061007e010487f4061a8660004a7e800b00063ee42544047a1ba011ca7e806111b63604172404780de00fc00d804680df00fc020807721ba236c6c0806f23a6152c172406f87de01ba03bc01b014e4cf497e803e80c30fec1368400808f397c13482511f0e03347aa4027804e3a9a020c01b0132064c04482fd007e02e4038836907f6012c13580410dd6075407380ed21ba1244256801302e2056a020c08905fa00fc05c807106d20fec1828303008205d486e811b00060bbc02380610a7209a483a406184d241a2023c2691e49010603b803f017201c41b4804b04d6026404482fd0586011c0ce804101de374c742832104422d82020d0dd01320224030833b000602e417e830325b201dc01f80710476012c00680df05864c64137827100824b5c823815d08fa016409880c115ae2b349958a76818300ac0588cc48173026404482fd060600fc16180010186037c4c480cd01a24f3c06085c30332437425587070356506c335938b031e02e2068c03f07e60f0c1e081790a360cba061c2fd262d0266061803f01120bf416183050132033413580a9008e0e840ce82b904d2051c7ff40cda6324cf2061c08905fa02a401f83050132037c18193cf00e200044c483a10182170c86e80610956000c38382ed283619ac52a825107fd03063268001279e00341bc89cd0b821c1c93d40a9877e00fa04cd317007d007600e93868113006c9c3801d03224ff40448d23232243cc04c807104d6004a04cc0891a464644879803f07de0dcc11d800f008102269fe804a80bb09a4837403f807e006c0444047a0c609a475e403f8552011c0008699019a017414c8099079e333c56682ad126e2dac4c480c10152034438384a3094a506c56880c301ae00fc33784670dee0cf44369491000500fe0618b6b131203040008489007e03a405c848d1fd1035e5b58aa90cfe115405c40a989be02a423f8abe81a3407c1288ec8815313d426f84f115a22afc55486fd0a05026602e80cd000212243478c1f04d6003c1568b7d013a1fc48b080230c960f3c6678a67159a295c00e80a9118e0d54a4c405d8132307c02e8fa8819b044406683f5003622aa066c01b019a00043588b6b04da0ab413581e9183e0fec00b80d101960e2c52a822d2932058c0b388fd1acd03461c58a64819b2a1c00085e700362dac156826b019a03449fb8b6d1d7239e410a8e8481a30074231802a819b4ffc54340cb8bce0d4c065872f0f05032e1a982ab23dd02fe13380a314a9025e0cc83d706f1011e1cd804680fb0e541a540698c2e188c04b4067872a24d456a8aa714ea19644e2403f80d200fc11d800f013100fe3268001091201f413590dd00360af49fe90ed0182030c05c80692836001422a8f1b04a209d410887cd1c9238ec1a787b5007e0ffc0338eb880fb105c04c40698002122413582bd01823a5c80d80b91e22115431d827503423b8c05f945c808300b4135807c805b006c00988db07ea146c0168a530982295a016c02d04d23b2c6e982251d0900b67139073044a3ffa009c19d00260ffc13480691c4d004e00982691d863b2c6e98e85008200b472f834507e63af2061cec304a2406a05cd02104a23b2a05ac76b0bc245648718649077502c62708966814f07d4005933c812334047d44089879e1412042c00f174e00745af828b15ce29545d482ad129613d41d08bad191200ec5d74049828601240bf407180e201f681182691d2d01c6128810a809f013c4508071087a37ba038c23111a1004e713906920e63b440098ffe80d308e483940238c920272010c02314ca008403493f91a3204a428d4069811a008e1ce839b00463464569402380460e6c1c2839d00422a1c034835900e245ec6d88a5680e300841de83fd27f201f439f874124521c7491e855880d3008c01093f900fa04a42cc93310915008e03e81f6804300845718fa907ea0fcc0e7807d016202141278021011218840488177002217e40af8ae304ce2dac138826b092e) (ReplayFast.packedGroup 6 0x5c588800918ea004c35f8005192200844eb84d309da13941cd818318f6260c0088bc517fe29e41e880c8804300041ca86d918f6133c00892330435005e000800900060e5463a809b004a1d9404b82711d4d0026000801300060e54002800b07362f140048b1103320f5c88984c50ede2824372865d0cce18443b280170772025c2cb827102123c5417f806b044e001a004c0010026000c1ca800500160e6c5e289d70d7e3244146818317fe0f441618387000e0d4450481ad02664e9c00481b918f6053403d80b1002210dc4c1401b8016000c00d89d6801300043b286bf072a131436e86e116220e04004401b800213342ef83952146181c008856309e613644c1926118f5004e00086bf00060e54642801318f61b644eb801b18ea007c27a84ef1306455c008401f80020e5400d8c750ba2180442688690742007a00dc4e91b121a241d340138002000c1ca855d1622321435f800519220a349648983003631d406984d100220084007851d1eba06b41cd81d7008a10a40094021800213444eb84bb1b11006e0008003072a321435f80051922006c4eb84bb09ba261c00fc6f3191e1a643b291ee803700040018395000a157458886bf19220a3436686d303062ffc0d6839b0bce10ec022401397fe00041ca8183192100260c18bfe800b0004146802300020014903821a800b4444000821b0002000c1ca876b07b232142ae8b1113ae2ffc09e8009000a31d2004c0010ba20e5427483a7198e2124426809f100221a44378d8908ee11e435f810f18f500160008003072a0a34222813a8007000454b8009147e000c146801f15aa00844eb801b002629d41cb8ad3004e2714003807d000a1e5400886bf162a2e8a002c07d0009009e214818c8027000454b83b11162271401385e10025009e6f98ab5039a164c86286090022142441c8abc8037000454b8009147e007c56a89350036000454b8009147e000c00f802115aa0ec41e8800d205d007e0008a97147e000c14680b500270e5c56940098002086c0008013072a007c56a83d7001202943b2809704de009c53a83d30319009e1d7902e8013004c1ca8acb037e43240048a74803f000400980272112007a013c001072a004c0128acb07ae22cc22f80a5013e0e449578217088a2ad2012c0010435004e00083951166004c56a8023816a086a009c395004629d48b989c5072e004c56982b70771008e000937522e60e544e28935116647a4472909d013e02cc55e8ad50042275c5d18c350a7e13843de886315a61a5c06a947b0dea0ee4008899b00ae19bc1668591164d000e00083951596000c56a83d922224c74a0e8cbf14ea275c35f8abd075a1bb426e8f75126a417c07682a3205d000e000839507620694459802300060f44668818d0852086a001c3951596001c19f8002804700041ca83b1034a076449a8f7507a2006e00d8a7480430e5456a800f038e002c0628ab50022139c81d8507157a00844e29173054228fa010c39515aa071c062801100162ad4273903b0a0e2af405e81512372017c01a8067147e382c2c585dd252e47a200fc84f0af2447200ed3750002157200dc3e5000d005e6bf876502460092001c29b0005004e1d78341026e082a008c0010249003600082b480130e5402689c50682101a003c00101b9001603181b280070ec42aa83ec8003000400280a880030014003801b008200fc1b98003267a474c4f0817d0001000e002803f0002001c02089e123a6000c28b927a8003000c1568001000a001c020803f07fa0fe46c08026800f0ba40014005800600440284003800a000c1fa80128007000c4554005800a000c00385f10002002c2ef8009001a00442fc815f29be2dac00590a3283645ac040827104d601940278baf03c228d45cd400d87f2010c9b5807901390026000800729be0084001843116d600241fc83c50426005c11e849a8013001c000800316d61ac401081e90196428c00594df091209c413580810d06049c05180bf0d0e128c07b80931295001e01f8007077e0fea003c003001a004c00e80090d1e09bc003802322c20c6401f83f3284a000c042823d014600c40b3844d03a9007601f9319001a007c9ee800316fa023417c801d20ed007e006801307e600fc1b9868f2632350c046401380063ea2006c03f0002000c3b286b10d522dac2f39179001a4ee424181d5002601b400f83f908d20daa00fc03f0eca179c8bc8b6b03d244ec1f9826f06ee16e4045819b04d60cac014848b16aa08b40b18175003e2bf49b987b1018e0604016401f845a00fc9ab8c1d050e01cc0178049003d00a60b38029183a013c52a839b16a900a657e80ad0051004e0008b6b03d21aa43b2893f078e0c44048816702c205ac08e83f304de0ddc2df83670cd202b2006c03f0002179c8bc800316d64d5c3b2913b00b21aa4358836f054e0da41fc826f001a004c49f8cf700664a842b691e304e2127c00180b7035200ac10e8481198500ce0ea803f0002179c8bc800316d60da41fc8013059233dc35886a9054e09bc00681e90eca44ec1358033015e102c2108075007900ce0018683010a00be06380cf005b098c7ee4013807e000435886a9054e000c5b5826f001a0da438e87410e9a1ec40ea80550b1e0b5c09f8134801b5254183806923d20752004c00316d5001e98c803e800b))) (q (q (ReplayFast.packedGroup 5 0x4e3c008809f00ae10442c8851921f24a8200ec7c329750016000800d0036000c1ca8005192228f45978b1110ce2c4a006c00100060e5400e8983003e31d404a800d1d4d007e000801b00060e5400e8983000a275c00980091922024c0328c7b0d8e007c9bf850d162200441eb9113141201ec003401f8002000c1ca8005003a260c04989d70026002464886c71d8d0076000800513ae006c009800900060e54648828d003a2c4400f8c750bbe13fc047851518f61b1c0c181ad07362ffc7638765178a0f440dc82c304c604bc0a689e106023f6200fc0030026008200dc0010026000c1ca801b003e31d4010c0232829007e00080050042275c00d8003072a32140098009192213fc63d86c7003d008e2cf809b1d4d0086000801b00060e542ae8b11030e32140098009000a3244146800f0042075c0148bff005631d40118026805700041ca808f015604ea014c001072a15745888c8500763242013c001206e142c28e8c7b01a60042011c001001e008c2e885ed072a1e343008847004e31ec869850b08ee36442d34027a5ce026c685402387a2026c74d40218002003c0c385d1072a3d747b18d470a2e142c28e8c7518f600442c284390bfa24144238bff25ce0f443c68f588037000400183951306006c63a80950aba07645888187190a17440098009000a32442f6803b0a9a0bc45ff8847013e02841e88c7b004236dc6ab8f891eea11dc5424021801e394200dc00100060e542ae89831622061c64285d10026006c63d80a1034e148200dc00100060e542ae81d9130632142e88b11002600240028c9108fe51140088585104a211c425885321aa450c91a87c525f62ffc1e88f8109fa275c7c48f750f1a062c0034013800200240018395099a004c642801718ea006c4c184df09e2008463d401b8002000c1ca80090026321400b8c750aba2c4427f8c7b09ba275c007801b1412075c5ec84b51ec5006e00080050026000c1ca8009190a005c63a84ff18f6135c008808f0aba2c44648828d1fde32042bf80871a8a02ac5ff40178002133426884eb09c6008a009c001099a00240018395002e006c63a8013004e275c9198011182a133c40b882718f5009e00084cd09a613b4272802398f6260c8a080108037000400d402188fe4bac008401780021844001401380021224266800900060e549ba8983182a13548538c7a80130004001839500260a3400486cd0da606b41cd85e1178a0f1c1c74009800200840018395002e2c440c3800918ea026c2ed80130d7e001464889d71b120e6c0c18865178a2ffc3eb83a1070e068c6478351020a28246bf94bd190100860008003072a) (ReplayFast.packedGroup 3 0x640d640038002000c1ca80130036003400780051306147c81d40058002000c1ca800517fe00748f4809f0011007600080bd00060e5400d800d001631d4588801d18f62cbc308400980020f440018395003600340058c75012a003c009911311ca282463d801f08f220ac2178024800b00040018395003600340058c75012a02f42ed800f0026002418d800518f611e400e8b1107ae444c504801f105600843df880109321a64011809f2972009600885191d3d008e1eb800f25420a540a4870c804300040018395003600340058c75003a2c441eb91131412025456480112466009200fc0950f7a208c56491f927e6)) (q (ReplayFast.packedGroup 2 0x2a5c09d80010006006489e8c75152e0a3498e8005190a1574588800917fe026c22492a701c6005400b8e5f0a663b22004c00119222a5c146803b1a8a060c266857f0b0a1afc2da8011002e00e463a40058002000c00c800b18ea2a5c14c80050eca48cc04d8fa90022281ca7e8c8108263b0a002c0010006) (ReplayFast.packedGroup 0 0x101060004001800513ae0a7c00340058002086c00080030032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28011 : (runProg 6 (evenMask 217) (s28011,get4 s28011 0) p28011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h60 h64 h70 h78 h84 h87 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28011 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,Z7568,(R u1 Z3 1)⟩,⟨(R Z957 u23 23),(R (R Z5009 u60 60) u124 124),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R (R Z1677 u94 94) u128 128),Z5671,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6808,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z192 u84 84),Z3880,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u87 Z1186 87),(R Z5141 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 Z1924 109),(R (R Z5776 u60 60) u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6954 u70 70),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4612 u60 60) u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1337,(R (R Z5255 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2080,(R (R Z6040 u16 16) u70 70),Z2080,Z2080⟩,⟨Z2876,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨Z616,Z4864,Z616,Z616⟩,⟨(R u30 Z1522 30),(R Z5378 u84 84),(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u43 Z2244 43),Z6434,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (R (R Z7387 u16 16) u64 64) u128 128),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3670,(R (R Z7626 u64 64) u128 128),Z35⟩,⟨Z997,Z5043,Z997,Z997⟩,⟨Z1770,(R (R Z5702 u60 60) u124 124),Z1770,Z1770⟩,⟨(R u113 Z2511 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z309,Z4076,Z309,Z309⟩,⟨(R u22 Z1215 22),(R Z5159 u78 78),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z1975,Z5805,Z1975,Z1975⟩,⟨(R u22 Z2750 22),(R Z6977 u70 70),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨Z501,(R (R Z4748 u60 60) u124 124),Z501,Z501⟩,⟨Z1365,Z5288,Z1365,Z1365⟩,⟨Z2096,(R (R (R Z6100 u64 64) u70 70) u128 128),Z2096,Z2096⟩,⟨(R u113 Z2937 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u30 Z688 30),Z4885,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 (R u22 Z1539 22) 30),(R Z5404 u84 84),(R u30 (R u22 Z1539 22) 30),(R u30 (R u22 Z1539 22) 30)⟩,⟨(R u45 Z2309 45),(R (R Z6568 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3262 u128 128),Z7417,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3721,(R (R Z7684 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R Z1093 u86 86),(R Z5071 u78 78),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u107 Z1819 107),Z5728,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2549 113),(R Z6904 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z356,(R (R Z4244 u60 60) u124 124),Z356,Z356⟩,⟨Z1279,(R Z5177 u78 78),Z1279,Z1279⟩,⟨Z2021,Z5843,Z2021,Z2021⟩,⟨Z2789,(R Z7018 u70 70),Z2789,Z2789⟩⟩,⟨⟨(R u107 Z545 107),(R Z4788 u84 84),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1419,(R (R Z5310 u60 60) u124 124),Z1419,Z1419⟩,⟨Z2201,(R Z6240 u16 16),Z2201,Z2201⟩,⟨(R Z2996 u124 124),(R Z7310 u16 16),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z809,(R Z4915 u78 78),Z809,Z809⟩,⟨Z1601,(R (R Z5605 u60 60) u124 124),Z1601,Z1601⟩,⟨(R u109 Z2325 109),(R Z6713 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3394,(R (R Z7443 u64 64) u128 128),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z160,Z3825,(R (R Z7811 u64 64) u128 128),Z160⟩,⟨(R u22 Z1111 22),(R Z5122 u78 78),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1869,(R (R Z5750 u60 60) u124 124),Z1869,Z1869⟩,⟨(R u113 Z2604 113),(R Z6932 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z387,Z4474,Z387,Z387⟩,⟨Z1310,(R Z5201 u84 84),Z1310,Z1310⟩,⟨Z2059,(R (R Z5863 u60 60) u124 124),Z2059,Z2059⟩,⟨(R u87 Z2832 87),(R (R Z7094 u64 64) u128 128),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z592,(R (R Z4846 u60 60) u124 124),Z592,Z592⟩,⟨(R u30 Z1467 30),(R Z5361 u84 84),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2227 107),Z6328,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3137 109),(R Z7339 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4980,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1618 87),(R (R Z5647 u60 60) u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2358 109),(R Z6773 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3464,(R (R Z7485 u64 64) u128 128),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R (R Z7587 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R Z962 u23 23),(R (R Z5018 u60 60) u124 124),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5684 u60 60) u124 124),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2483,Z6824,Z2483,Z2483⟩⟩,⟨⟨(R u65 Z232 65),Z3884,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1190 87),(R Z5146 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1943,Z5782,Z1943,Z1943⟩,⟨(R u113 Z2708 113),(R Z6960 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z472,(R (R Z4664 u60 60) u124 124),Z472,Z472⟩,⟨Z1347,Z5263,Z1347,Z1347⟩,⟨Z2084,(R Z6050 u70 70),Z2084,Z2084⟩,⟨Z2885,Z7200,Z2885,Z2885⟩⟩,⟨⟨(R u45 Z625 45),Z4868,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u30 Z1526 30),(R Z5382 u84 84),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u43 Z2251 43),(R (R Z6448 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3210 u94 94) u128 128),(R (R (R Z7396 u16 16) u64 64) u128 128),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3677,Z7647,(R u1 Z40 1)⟩,⟨Z1001,(R (R Z5051 u60 60) u124 124),Z1001,Z1001⟩,⟨Z1775,Z5710,Z1775,Z1775⟩,⟨(R u113 Z2515 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z326 u23 23),(R Z4140 u78 78),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1220,(R Z5163 u78 78),Z1220,Z1220⟩,⟨Z1990,(R (R Z5814 u60 60) u124 124),Z1990,Z1990⟩,⟨Z2768,(R Z6988 u70 70),Z2768,Z2768⟩⟩,⟨⟨(R Z508 u78 78),(R Z4757 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1387,Z5293,Z1387,Z1387⟩,⟨Z2101,Z6132,Z2101,Z2101⟩,⟨(R Z2968 u60 60),(R Z7293 u16 16),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4895 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1575,(R (R (R Z5412 u60 60) u84 84) u124 124),Z1575,Z1575⟩,⟨(R u109 Z2313 109),Z6638,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3321,(R (R Z7422 u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R (R Z7726 u64 64) u128 128),(R u65 Z116 65)⟩,⟨(R u22 Z1099 22),(R (R Z5078 u78 78) u84 84),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1833,Z5734,Z1833,Z1833⟩,⟨(R u113 Z2553 113),(R (R (R Z6916 u64 64) u70 70) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z363,(R Z4272 u84 84),Z363,Z363⟩,⟨Z1286,(R Z5182 u78 78),Z1286,Z1286⟩,⟨Z2047,(R (R Z5847 u60 60) u124 124),Z2047,Z2047⟩,⟨(R Z2810 u23 23),(R (R (R Z7026 u64 64) u70 70) u128 128),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4795 u84 84),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1427,(R Z5342 u84 84),Z1427,Z1427⟩,⟨Z2205,(R Z6254 u16 16),Z2205,Z2205⟩,⟨(R u43 Z3018 43),(R Z7320 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z813,(R Z4920 u78 78),Z813,Z813⟩,⟨Z1605,(R (R Z5622 u60 60) u124 124),Z1605,Z1605⟩,⟨Z2329,(R Z6718 u70 70),Z2329,Z2329⟩,⟨Z3412,Z7449,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z166,Z3829,(R (R Z7829 u64 64) u128 128),Z166⟩,⟨(R u30 (R u22 Z1115 22) 30),(R Z5126 u78 78),(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨Z1882,Z5755,Z1882,Z1882⟩,⟨(R u113 Z2616 113),(R Z6936 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z397,(R (R Z4502 u60 60) u124 124),Z397,Z397⟩,⟨(R u30 Z1314 30),(R Z5206 u84 84),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2063,Z5871,Z2063,Z2063⟩,⟨Z2841,Z7133,Z2841,Z2841⟩⟩,⟨⟨Z603,Z4850,Z603,Z603⟩,⟨Z1503,(R Z5365 u84 84),Z1503,Z1503⟩,⟨(R u107 Z2232 107),Z6386,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3145 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4989,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u30 Z1627 30),Z5652,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6779,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3493,(R (R Z7500 u64 64) u128 128),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R (R Z7596 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z986 u84 84),Z5025,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1731,Z5691,Z1731,Z1731⟩,⟨(R u49 Z2490 49),Z6843,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z258,Z4000,Z258,Z258⟩,⟨(R u87 Z1196 87),(R Z5150 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1959,(R (R Z5787 u60 60) u124 124),Z1959,Z1959⟩,⟨(R u113 Z2720 113),(R Z6966 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z480,(R (R Z4700 u60 60) u124 124),Z480,Z480⟩,⟨(R Z1354 u94 94),(R (R Z5274 u60 60) u124 124),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2088,(R Z6058 u70 70),Z2088,Z2088⟩,⟨(R Z2890 u128 128),(R (R Z7226 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4873 u60 60) u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u30 (R u22 Z1530 22) 30),(R (R (R Z5387 u60 60) u84 84) u124 124),(R u30 (R u22 Z1530 22) 30),(R u30 (R u22 Z1530 22) 30)⟩,⟨(R u107 Z2273 107),Z6469,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3234 u64 64),Z7401,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3688,Z7669,(R u65 Z63 65)⟩,⟨Z1005,(R (R Z5057 u78 78) u84 84),Z1005,Z1005⟩,⟨Z1780,Z5715,Z1780,Z1780⟩,⟨(R u113 Z2519 113),(R Z6888 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4172 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1237 87),(R Z5167 u78 78),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R Z1994 u70 70),(R (R Z5825 u60 60) u124 124),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2777,(R Z6995 u70 70),Z2777,Z2777⟩⟩,⟨⟨Z512,(R Z4761 u78 78),Z512,Z512⟩,⟨Z1410,Z5299,Z1410,Z1410⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6170 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2982,(R Z7297 u16 16),Z2982,Z2982⟩⟩,⟨⟨Z755,(R (R Z4902 u60 60) u124 124),Z755,Z755⟩,⟨Z1582,(R Z5417 u84 84),Z1582,Z1582⟩,⟨(R u109 Z2317 109),Z6664,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3351,Z7430,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R (R Z7753 u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R u30 (R u22 Z1103 22) 30),(R (R Z5083 u78 78) u84 84),(R u30 (R u22 Z1103 22) 30),(R u30 (R u22 Z1103 22) 30)⟩,⟨Z1849,Z5741,Z1849,Z1849⟩,⟨(R u113 Z2557 113),(R (R Z6920 u16 16) u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z372,(R (R (R Z4304 u60 60) u84 84) u124 124),Z372,Z372⟩,⟨Z1296,(R Z5188 u78 78),Z1296,Z1296⟩,⟨Z2051,Z5855,Z2051,Z2051⟩,⟨Z2819,(R (R (R Z7033 u64 64) u70 70) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z565,Z4831,Z565,Z565⟩,⟨Z1442,(R Z5346 u84 84),Z1442,Z1442⟩,⟨(R u43 Z2214 43),(R Z6272 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3044 107),(R Z7325 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z823,(R Z4939 u84 84),Z823,Z823⟩,⟨(R u87 Z1609 87),Z5631,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2333 45),(R Z6726 u70 70),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3432,Z7464,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z176,Z3842,(R (R Z7842 u64 64) u128 128),Z176⟩,⟨(R u87 Z1178 87),(R Z5130 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1887,Z5763,Z1887,Z1887⟩,⟨Z2647,(R Z6941 u70 70),Z2647,Z2647⟩⟩,⟨⟨(R Z402 u70 70),Z4507,(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u30 Z1320 30),(R (R Z5244 u60 60) u124 124),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2067,(R Z5966 u16 16),Z2067,Z2067⟩,⟨(R Z2862 u64 64),(R (R Z7166 u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z607,Z4855,Z607,Z607⟩,⟨Z1510,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1510,Z1510⟩,⟨(R u107 Z2236 107),Z6410,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3153,(R (R (R Z7361 u16 16) u64 64) u128 128),Z3153,Z3153⟩⟩,⟨⟨Z907,Z4994,Z907,Z907⟩,⟨Z1657,Z5659,Z1657,Z1657⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6785,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3553,Z7526,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3652,Z7612,(R u65 Z30 65)⟩,⟨Z993,(R (R Z5033 u60 60) u124 124),Z993,Z993⟩,⟨Z1754,Z5696,Z1754,Z1754⟩,⟨(R u113 Z2507 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u22 Z266 22),Z4032,(R u22 Z266 22),(R u22 Z266 22)⟩,⟨Z1201,(R Z5155 u78 78),Z1201,Z1201⟩,⟨Z1967,Z5792,Z1967,Z1967⟩,⟨Z2734,(R Z6972 u70 70),Z2734,Z2734⟩⟩,⟨⟨Z489,Z4739,Z489,Z489⟩,⟨(R Z1359 u94 94),Z5281,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2092,(R Z6080 u70 70),Z2092,Z2092⟩,⟨(R u113 Z2921 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 Z660 109),Z4879,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u30 Z1535 30),(R Z5399 u84 84),(R u30 Z1535 30),(R u30 Z1535 30)⟩,⟨(R u45 Z2299 45),(R (R Z6492 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3255,Z7411,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,Z7676,(R u65 Z70 65)⟩,⟨Z1009,(R Z5065 u78 78),Z1009,Z1009⟩,⟨(R u43 Z1789 43),Z5721,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2523 49),(R Z6897 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u87 Z346 87),Z4204,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1255,(R Z5171 u78 78),Z1255,Z1255⟩,⟨Z2015,(R (R Z5835 u60 60) u124 124),Z2015,Z2015⟩,⟨(R Z2784 u86 86),(R (R (R Z7000 u64 64) u70 70) u128 128),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4767 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1414,Z5305,Z1414,Z1414⟩,⟨Z2175,Z6226,Z2175,Z2175⟩,⟨Z2992,(R Z7303 u16 16),Z2992,Z2992⟩⟩,⟨⟨Z774,(R Z4910 u78 78),Z774,Z774⟩,⟨Z1591,(R (R Z5595 u60 60) u124 124),Z1591,Z1591⟩,⟨(R u109 Z2321 109),Z6690,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3384,Z7434,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z146,Z3794,(R (R Z7765 u64 64) u128 128),Z146⟩,⟨(R u22 Z1107 22),(R Z5115 u78 78),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1858,Z5746,Z1858,Z1858⟩,⟨(R u49 Z2587 49),(R (R Z6926 u16 16) u70 70),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4458 u60 60) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1305,(R Z5195 u84 84),Z1305,Z1305⟩,⟨Z2055,Z5859,Z2055,Z2055⟩,⟨(R u87 Z2823 87),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z588 u16 16),Z4837,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5352 u84 84),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u43 Z2223 43),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u45 Z3108 45),(R Z7335 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z827 u78 78),(R Z4947 u84 84),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u87 Z1613 87),(R (R Z5640 u60 60) u124 124),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2337 45),(R (R Z6747 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3458,Z7476,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3866,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u87 Z1182 87),(R Z5137 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u45 Z1892 45),Z5768,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2666,(R (R (R Z6945 u64 64) u70 70) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z429,(R (R Z4578 u60 60) u124 124),Z429,Z429⟩,⟨(R u30 Z1326 30),Z5250,(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2076,(R (R Z6028 u64 64) u128 128),Z2076,Z2076⟩,⟨Z2867,(R Z7176 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z612,Z4859,Z612,Z612⟩,⟨(R Z1516 u94 94),(R Z5374 u84 84),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2240 107),Z6426,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z3179 u64 64),(R Z7379 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z5003,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R (R Z1673 u94 94) u128 128),Z5665,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨Z2435,Z6796,Z2435,Z2435⟩,⟨Z3581,Z7552,Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3614,Z7574,(R u1 Z18 1)⟩,⟨(R Z958 u23 23),Z5010,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1678,Z5674,Z1678,Z1678⟩,⟨(R (R Z2460 u16 16) u64 64),Z6813,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z193 u84 84),Z3881,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u87 Z1187 87),(R Z5142 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 Z1925 109),Z5777,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6955 u70 70),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z455,Z4624,Z455,Z455⟩,⟨Z1341,Z5256,Z1341,Z1341⟩,⟨Z2081,(R Z6042 u70 70),Z2081,Z2081⟩,⟨Z2878,Z7190,Z2878,Z2878⟩⟩,⟨⟨Z617,(R (R Z4865 u60 60) u124 124),Z617,Z617⟩,⟨(R u30 Z1523 30),(R (R (R Z5379 u60 60) u84 84) u124 124),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u43 Z2246 43),Z6438,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R Z3207 u94 94) u128 128),(R Z7389 u16 16),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3671,(R (R Z7629 u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z998,(R (R Z5044 u60 60) u124 124),Z998,Z998⟩,⟨Z1771,(R (R Z5705 u60 60) u124 124),Z1771,Z1771⟩,⟨(R u113 Z2512 113),Z6874,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z315,(R (R Z4112 u60 60) u124 124),Z315,Z315⟩,⟨(R u22 Z1216 22),(R Z5160 u78 78),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z1981,Z5806,Z1981,Z1981⟩,⟨(R u22 Z2754 22),(R Z6978 u70 70),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z505,(R (R Z4752 u78 78) u84 84),Z505,Z505⟩,⟨Z1371,(R (R Z5289 u60 60) u124 124),Z1371,Z1371⟩,⟨Z2098,(R Z6108 u16 16),Z2098,Z2098⟩,⟨Z2942,(R (R Z7286 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R Z693 u16 16),Z4887,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u30 Z1542 30),(R (R (R Z5405 u60 60) u84 84) u124 124),(R u30 Z1542 30),(R u30 Z1542 30)⟩,⟨(R u45 Z2310 45),Z6614,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3263,Z7418,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3733,(R (R Z7687 u64 64) u128 128),(R u1 Z100 1)⟩,⟨(R u22 Z1096 22),(R (R Z5075 u78 78) u84 84),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u107 Z1827 107),(R (R Z5729 u60 60) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2550 113),(R Z6905 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z357,(R Z4264 u84 84),Z357,Z357⟩,⟨Z1281,(R Z5178 u78 78),Z1281,Z1281⟩,⟨Z2043,(R (R Z5844 u60 60) u124 124),Z2043,Z2043⟩,⟨Z2790,(R (R (R Z7021 u64 64) u70 70) u128 128),Z2790,Z2790⟩⟩,⟨⟨(R u107 Z547 107),(R Z4789 u84 84),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1421,(R (R Z5311 u60 60) u124 124),Z1421,Z1421⟩,⟨Z2202,(R Z6242 u16 16),Z2202,Z2202⟩,⟨(R Z2998 u124 124),(R Z7315 u16 16),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z810,(R Z4916 u78 78),Z810,Z810⟩,⟨Z1602,Z5607,Z1602,Z1602⟩,⟨(R u109 Z2326 109),(R (R Z6715 u16 16) u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3395,Z7445,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z161,Z3826,(R (R Z7814 u64 64) u128 128),Z161⟩,⟨(R u30 (R u22 Z1112 22) 30),(R Z5123 u78 78),(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨Z1873,(R (R Z5751 u60 60) u124 124),Z1873,Z1873⟩,⟨(R u113 Z2605 113),(R Z6933 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z388,Z4492,Z388,Z388⟩,⟨Z1311,(R Z5202 u84 84),Z1311,Z1311⟩,⟨Z2060,(R (R Z5866 u60 60) u124 124),Z2060,Z2060⟩,⟨(R u87 Z2833 87),(R (R Z7106 u64 64) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z596,Z4847,Z596,Z596⟩,⟨(R u30 Z1468 30),(R Z5362 u84 84),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u107 Z2228 107),(R (R Z6348 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3139 109),(R Z7340 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4982,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1621,Z5648,Z1621,Z1621⟩,⟨(R u109 Z2360 109),(R Z6775 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3465,Z7493,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,Z7589,(R u65 Z22 65)⟩,⟨(R u87 Z979 87),Z5019,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5685,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2484 u128 128),(R (R Z6828 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u65 Z237 65),Z3885,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1193 87),(R Z5147 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1950,(R (R Z5783 u60 60) u124 124),Z1950,Z1950⟩,⟨(R u113 Z2712 113),(R Z6961 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z475,Z4674,Z475,Z475⟩,⟨Z1348,(R (R Z5265 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2085,(R Z6053 u70 70),Z2085,Z2085⟩,⟨(R Z2887 u128 128),(R (R Z7201 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u45 Z627 45),Z4870,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u30 (R u22 Z1527 22) 30),(R Z5383 u84 84),(R u30 (R u22 Z1527 22) 30),(R u30 (R u22 Z1527 22) 30)⟩,⟨(R u107 Z2269 107),Z6450,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3211,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,Z7662,(R u1 Z42 1)⟩,⟨Z1002,Z5052,Z1002,Z1002⟩,⟨Z1776,Z5711,Z1776,Z1776⟩,⟨(R u113 Z2516 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4144 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1221,(R Z5164 u78 78),Z1221,Z1221⟩,⟨(R Z1991 u70 70),Z5818,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2771,(R (R (R Z6991 u64 64) u70 70) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z509,(R Z4758 u78 78),Z509,Z509⟩,⟨Z1407,(R (R Z5295 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6154,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2971,(R Z7294 u16 16),Z2971,Z2971⟩⟩,⟨⟨(R Z748 u16 16),Z4897,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1576,(R Z5413 u84 84),Z1576,Z1576⟩,⟨(R u109 Z2314 109),Z6646,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3325,Z7424,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R (R Z7747 u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R u30 (R u22 Z1100 22) 30),(R (R Z5079 u78 78) u84 84),(R u30 (R u22 Z1100 22) 30),(R u30 (R u22 Z1100 22) 30)⟩,⟨Z1837,Z5736,Z1837,Z1837⟩,⟨(R u113 Z2554 113),(R (R Z6917 u16 16) u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z365,(R Z4274 u84 84),Z365,Z365⟩,⟨Z1287,(R (R (R Z5184 u60 60) u78 78) u124 124),Z1287,Z1287⟩,⟨Z2048,(R (R Z5850 u60 60) u124 124),Z2048,Z2048⟩,⟨Z2815,(R (R (R Z7030 u64 64) u70 70) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u107 Z557 107),(R (R (R Z4796 u60 60) u84 84) u124 124),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1430,(R Z5343 u84 84),Z1430,Z1430⟩,⟨Z2206,(R Z6256 u16 16),Z2206,Z2206⟩,⟨(R u107 Z3037 107),(R Z7321 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z820,Z4924,Z820,Z820⟩,⟨(R u87 Z1606 87),Z5623,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2330 45),(R Z6719 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3415,Z7451,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z167,Z3830,Z7835,Z167⟩,⟨(R u87 Z1175 87),(R Z5127 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1884,(R (R Z5758 u60 60) u124 124),Z1884,Z1884⟩,⟨(R u113 Z2617 113),(R Z6938 u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z398,(R (R Z4503 u60 60) u124 124),Z398,Z398⟩,⟨Z1317,Z5236,Z1317,Z1317⟩,⟨Z2064,(R (R Z5872 u60 60) u124 124),Z2064,Z2064⟩,⟨Z2843,(R (R Z7136 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z604,Z4851,Z604,Z604⟩,⟨Z1506,(R Z5367 u84 84),Z1506,Z1506⟩,⟨(R u107 Z2233 107),(R (R Z6400 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u109 Z3147 109),(R Z7354 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4990,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u30 Z1636 30),Z5653,(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6780,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3498,Z7502,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,Z7607,(R u65 Z26 65)⟩,⟨Z990,(R (R Z5026 u60 60) u124 124),Z990,Z990⟩,⟨Z1742,Z5692,Z1742,Z1742⟩,⟨(R u49 Z2496 49),Z6844,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u22 Z261 22),Z4006,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u87 Z1198 87),(R Z5151 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1962,Z5789,Z1962,Z1962⟩,⟨(R u113 Z2725 113),(R Z6967 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z484,(R (R Z4712 u60 60) u124 124),Z484,Z484⟩,⟨(R Z1355 u94 94),Z5275,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2089,(R Z6062 u70 70),Z2089,Z2089⟩,⟨(R Z2891 u128 128),Z7234,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u45 Z634 45),Z4874,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u30 Z1531 30),(R Z5388 u84 84),(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u107 Z2275 107),Z6478,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3235 u64 64),Z7405,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,(R (R Z7672 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1006,(R Z5060 u78 78),Z1006,Z1006⟩,⟨Z1781,Z5716,Z1781,Z1781⟩,⟨(R u113 Z2520 113),(R Z6889 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u87 Z340 87),(R (R (R Z4178 u60 60) u78 78) u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1247,(R Z5168 u78 78),Z1247,Z1247⟩,⟨(R Z1995 u70 70),Z5828,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2781,(R Z6996 u70 70),Z2781,Z2781⟩⟩,⟨⟨(R u43 Z519 43),(R Z4763 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1411,(R (R Z5300 u60 60) u124 124),Z1411,Z1411⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6182,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2989,(R Z7300 u16 16),Z2989,Z2989⟩⟩,⟨⟨Z758,(R (R Z4905 u78 78) u84 84),Z758,Z758⟩,⟨Z1584,Z5587,Z1584,Z1584⟩,⟨(R u109 Z2318 109),(R (R Z6672 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3357,Z7431,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R (R Z7758 u64 64) u128 128),(R u65 Z130 65)⟩,⟨(R u30 (R u22 Z1104 22) 30),(R (R Z5084 u78 78) u84 84),(R u30 (R u22 Z1104 22) 30),(R u30 (R u22 Z1104 22) 30)⟩,⟨Z1850,Z5743,Z1850,Z1850⟩,⟨(R u113 Z2558 113),(R (R Z6922 u16 16) u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4426,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1301,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1301,Z1301⟩,⟨Z2052,Z5856,Z2052,Z2052⟩,⟨(R u87 Z2820 87),(R (R (R Z7035 u64 64) u70 70) u128 128),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z579,Z4834,Z579,Z579⟩,⟨Z1445,(R Z5348 u84 84),Z1445,Z1445⟩,⟨(R u43 Z2218 43),(R Z6278 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3045 107),(R Z7330 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z824 u78 78),(R Z4941 u84 84),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1610,(R (R Z5635 u60 60) u124 124),Z1610,Z1610⟩,⟨(R u45 Z2334 45),(R (R (R Z6730 u64 64) u70 70) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3433,(R (R Z7467 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z178,Z3848,(R (R Z7845 u64 64) u128 128),Z178⟩,⟨(R u87 Z1179 87),(R Z5132 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1888,Z5764,Z1888,Z1888⟩,⟨Z2651,(R Z6942 u70 70),Z2651,Z2651⟩⟩,⟨⟨(R Z403 u70 70),Z4508,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨Z1322,Z5245,Z1322,Z1322⟩,⟨Z2068,(R Z5968 u16 16),Z2068,Z2068⟩,⟨(R Z2864 u64 64),(R Z7173 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z608,(R (R Z4856 u60 60) u124 124),Z608,Z608⟩,⟨(R Z1513 u94 94),(R Z5371 u84 84),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2237 107),Z6412,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3158,(R Z7373 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z929,(R (R Z4999 u60 60) u124 124),Z929,Z929⟩,⟨Z1659,(R (R Z5660 u60 60) u124 124),Z1659,Z1659⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6788,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3555,Z7527,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3653,(R (R Z7617 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z994,Z5034,Z994,Z994⟩,⟨Z1755,Z5698,Z1755,Z1755⟩,⟨(R u113 Z2508 113),Z6863,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u22 Z267 22),Z4034,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u22 Z1212 22),(R Z5156 u78 78),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z1969,(R (R Z5793 u60 60) u124 124),Z1969,Z1969⟩,⟨Z2746,(R Z6974 u70 70),Z2746,Z2746⟩⟩,⟨⟨Z495,Z4740,Z495,Z495⟩,⟨Z1360,(R (R Z5282 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2093,(R Z6086 u70 70),Z2093,Z2093⟩,⟨(R u113 Z2924 113),Z7255,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4880 u60 60) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u30 (R u22 Z1536 22) 30),(R (R (R Z5400 u60 60) u84 84) u124 124),(R u30 (R u22 Z1536 22) 30),(R u30 (R u22 Z1536 22) 30)⟩,⟨(R u45 Z2300 45),Z6518,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3258 u128 128),Z7412,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R (R Z7677 u64 64) u128 128),(R u65 Z71 65)⟩,⟨Z1042,(R Z5067 u78 78),Z1042,Z1042⟩,⟨Z1807,(R (R Z5722 u60 60) u124 124),Z1807,Z1807⟩,⟨(R u49 Z2525 49),(R (R (R Z6900 u64 64) u70 70) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z348,Z4208,Z348,Z348⟩,⟨Z1275,(R Z5173 u78 78),Z1275,Z1275⟩,⟨Z2017,(R (R Z5836 u60 60) u124 124),Z2017,Z2017⟩,⟨(R Z2785 u86 86),(R Z7012 u70 70),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4781 u60 60) u124 124),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1415,Z5306,Z1415,Z1415⟩,⟨Z2176,(R (R Z6232 u64 64) u128 128),Z2176,Z2176⟩,⟨(R Z2993 u124 124),(R Z7305 u16 16),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z775,(R Z4911 u78 78),Z775,Z775⟩,⟨(R Z1594 u23 23),Z5596,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2322 109),Z6694,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3390,Z7439,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z152,Z3799,(R (R Z7767 u64 64) u128 128),Z152⟩,⟨(R u22 Z1108 22),(R Z5116 u78 78),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1859,(R (R Z5747 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u49 Z2588 49),(R (R Z6928 u16 16) u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z384,(R (R Z4460 u60 60) u124 124),Z384,Z384⟩,⟨Z1306,(R Z5198 u84 84),Z1306,Z1306⟩,⟨Z2056,(R (R Z5860 u60 60) u124 124),Z2056,Z2056⟩,⟨(R u87 Z2828 87),Z7070,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z589,Z4838,Z589,Z589⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5356 u84 84),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u43 Z2224 43),Z6298,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3115 45),(R Z7336 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z828,(R (R (R Z4949 u60 60) u84 84) u124 124),Z828,Z828⟩,⟨Z1614,Z5642,Z1614,Z1614⟩,⟨(R u45 Z2338 45),(R (R Z6763 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3460,(R (R Z7478 u64 64) u128 128),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z189,Z3868,Z189,Z189⟩,⟨(R u87 Z1183 87),(R Z5138 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u45 Z1905 45),(R (R Z5771 u60 60) u124 124),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2675 u124 124),(R Z6946 u70 70),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4580 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,Z5251,Z1327,Z1327⟩,⟨Z2077,(R Z6034 u70 70),Z2077,Z2077⟩,⟨Z2869,(R Z7177 u16 16),Z2869,Z2869⟩⟩,⟨⟨Z613,Z4860,Z613,Z613⟩,⟨(R Z1517 u94 94),(R Z5375 u84 84),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2241 107),Z6428,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3189,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R Z933 u84 84),Z5004,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1674 u94 94) u128 128),Z5667,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R Z2456 u64 64),Z6801,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3585,(R (R Z7556 u64 64) u128 128),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R (R Z7577 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R Z959 u23 23),Z5011,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5677 u60 60) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2476,(R (R Z6817 u64 64) u128 128),Z2476,Z2476⟩⟩,⟨⟨(R u1 Z195 1),Z3882,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1188 87),(R Z5143 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 Z1930 109),(R (R Z5780 u60 60) u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R (R Z6958 u64 64) u70 70) u128 128),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z459,(R (R Z4640 u60 60) u124 124),Z459,Z459⟩,⟨Z1342,Z5257,Z1342,Z1342⟩,⟨Z2082,(R Z6044 u70 70),Z2082,Z2082⟩,⟨Z2879,Z7191,Z2879,Z2879⟩⟩,⟨⟨Z618,Z4866,Z618,Z618⟩,⟨(R u30 (R u22 Z1524 22) 30),(R Z5380 u84 84),(R u30 (R u22 Z1524 22) 30),(R u30 (R u22 Z1524 22) 30)⟩,⟨(R u43 Z2247 43),Z6440,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3672,(R (R Z7632 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z999,Z5046,Z999,Z999⟩,⟨Z1772,(R (R Z5706 u60 60) u124 124),Z1772,Z1772⟩,⟨(R u113 Z2513 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z318,(R (R Z4126 u78 78) u84 84),Z318,Z318⟩,⟨(R u22 Z1217 22),(R Z5161 u78 78),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z1983,Z5807,Z1983,Z1983⟩,⟨Z2762,(R Z6980 u70 70),Z2762,Z2762⟩⟩,⟨⟨(R Z506 u78 78),(R Z4755 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1383,Z5290,Z1383,Z1383⟩,⟨Z2099,Z6116,Z2099,Z2099⟩,⟨Z2946,(R (R Z7289 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z724,(R (R Z4891 u60 60) u124 124),Z724,Z724⟩,⟨Z1572,(R Z5406 u84 84),Z1572,Z1572⟩,⟨(R u45 Z2311 45),(R (R Z6628 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3317,Z7419,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,Z7695,(R u1 Z101 1)⟩,⟨(R u30 (R u22 Z1097 22) 30),(R (R Z5076 u78 78) u84 84),(R u30 (R u22 Z1097 22) 30),(R u30 (R u22 Z1097 22) 30)⟩,⟨(R u107 Z1828 107),Z5730,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2551 113),(R Z6911 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z359,(R Z4266 u84 84),Z359,Z359⟩,⟨Z1283,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1283,Z1283⟩,⟨Z2044,Z5845,Z2044,Z2044⟩,⟨Z2793,(R Z7023 u70 70),Z2793,Z2793⟩⟩,⟨⟨(R u107 Z548 107),(R Z4790 u84 84),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1424,(R Z5340 u84 84),Z1424,Z1424⟩,⟨Z2203,(R Z6244 u16 16),Z2203,Z2203⟩,⟨Z2999,(R Z7316 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z811,(R (R (R Z4918 u60 60) u78 78) u124 124),Z811,Z811⟩,⟨(R u87 Z1603 87),(R (R Z5614 u60 60) u124 124),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2327 109),(R Z6716 u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3399,Z7447,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z164,Z3827,(R (R Z7822 u64 64) u128 128),Z164⟩,⟨(R u30 (R u22 Z1113 22) 30),(R (R (R Z5124 u60 60) u78 78) u124 124),(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨Z1876,Z5753,Z1876,Z1876⟩,⟨(R u113 Z2613 113),(R Z6934 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z389,Z4496,Z389,Z389⟩,⟨(R u30 Z1312 30),(R Z5203 u84 84),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2061,(R (R Z5869 u60 60) u124 124),Z2061,Z2061⟩,⟨Z2834,Z7112,Z2834,Z2834⟩⟩,⟨⟨Z599,Z4848,Z599,Z599⟩,⟨(R u30 Z1471 30),(R Z5363 u84 84),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u107 Z2229 107),Z6350,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3141 109),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4985,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1625,(R (R Z5650 u60 60) u124 124),Z1625,Z1625⟩,⟨(R u109 Z2361 109),(R Z6776 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3467,Z7496,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,Z7592,(R u65 Z23 65)⟩,⟨(R u87 Z980 87),Z5023,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5688,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2485 u128 128),(R (R Z6838 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z3962 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1194 87),(R Z5148 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1955,Z5785,Z1955,Z1955⟩,⟨(R u113 Z2713 113),(R Z6963 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z477,Z4676,Z477,Z477⟩,⟨Z1349,Z5267,Z1349,Z1349⟩,⟨Z2086,(R Z6054 u70 70),Z2086,Z2086⟩,⟨(R Z2888 u128 128),(R (R Z7214 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u45 Z628 45),Z4871,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u30 (R u22 Z1528 22) 30),(R Z5384 u84 84),(R u30 (R u22 Z1528 22) 30),(R u30 (R u22 Z1528 22) 30)⟩,⟨(R u107 Z2270 107),Z6454,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3226,Z7398,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3683,Z7663,(R u1 Z44 1)⟩,⟨Z1003,(R (R Z5054 u60 60) u124 124),Z1003,Z1003⟩,⟨Z1778,Z5712,Z1778,Z1778⟩,⟨(R u113 Z2517 113),(R (R Z6885 u16 16) u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4146 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1235 87),(R Z5165 u78 78),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R Z1992 u70 70),Z5819,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2772,(R Z6993 u70 70),Z2772,Z2772⟩⟩,⟨⟨(R Z510 u78 78),(R Z4759 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1408,Z5297,Z1408,Z1408⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6160,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2978,(R Z7295 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4898 u60 60) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1578,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1578,Z1578⟩,⟨(R u109 Z2315 109),(R (R Z6652 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3326,Z7426,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,Z7748,(R u65 Z118 65)⟩,⟨(R u22 Z1101 22),(R (R Z5080 u78 78) u84 84),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1840,Z5737,Z1840,Z1840⟩,⟨(R u113 Z2555 113),(R (R Z6918 u16 16) u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z366,(R (R (R Z4301 u60 60) u84 84) u124 124),Z366,Z366⟩,⟨Z1292,(R Z5185 u78 78),Z1292,Z1292⟩,⟨Z2049,(R (R Z5851 u60 60) u124 124),Z2049,Z2049⟩,⟨(R u87 Z2817 87),(R Z7031 u70 70),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u107 Z558 107),Z4826,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1434,(R Z5344 u84 84),Z1434,Z1434⟩,⟨(R u43 Z2212 43),(R Z6266 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3041 107),(R Z7322 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z821,Z4931,Z821,Z821⟩,⟨(R u87 Z1607 87),(R (R Z5629 u60 60) u124 124),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2331 45),(R Z6721 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3417,(R (R Z7452 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z172,Z3831,(R (R Z7836 u64 64) u128 128),Z172⟩,⟨(R u87 Z1176 87),(R Z5128 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1885,Z5759,Z1885,Z1885⟩,⟨Z2626,(R Z6939 u70 70),Z2626,Z2626⟩⟩,⟨⟨Z399,(R (R Z4504 u60 60) u124 124),Z399,Z399⟩,⟨(R u30 Z1318 30),Z5239,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2065,(R Z5954 u70 70),Z2065,Z2065⟩,⟨Z2844,Z7160,Z2844,Z2844⟩⟩,⟨⟨Z605,Z4852,Z605,Z605⟩,⟨Z1507,(R Z5368 u84 84),Z1507,Z1507⟩,⟨(R u107 Z2234 107),Z6402,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3150 109),(R Z7357 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z883,Z4991,Z883,Z883⟩,⟨(R (R Z1650 u16 16) u64 64),Z5656,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6781,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3500,Z7507,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,Z7608,(R u65 Z27 65)⟩,⟨Z991,Z5027,Z991,Z991⟩,⟨Z1743,Z5693,Z1743,Z1743⟩,⟨(R u49 Z2505 49),(R (R Z6847 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z262,Z4010,Z262,Z262⟩,⟨(R u87 Z1199 87),(R Z5152 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1964,Z5790,Z1964,Z1964⟩,⟨(R u113 Z2726 113),(R Z6968 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z485,(R (R Z4724 u60 60) u124 124),Z485,Z485⟩,⟨(R Z1356 u94 94),Z5276,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2090,(R Z6074 u70 70),Z2090,Z2090⟩,⟨(R Z2892 u128 128),(R (R Z7237 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u109 Z657 109),Z4876,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u30 (R u22 Z1533 22) 30),(R Z5392 u84 84),(R u30 (R u22 Z1533 22) 30),(R u30 (R u22 Z1533 22) 30)⟩,⟨(R u107 Z2277 107),Z6486,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3236 u64 64),Z7406,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,Z7673,(R u65 Z65 65)⟩,⟨Z1007,(R Z5061 u78 78),Z1007,Z1007⟩,⟨Z1782,Z5718,Z1782,Z1782⟩,⟨(R u113 Z2521 113),(R Z6891 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u87 Z343 87),(R (R (R Z4180 u60 60) u78 78) u124 124),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1253 u84 84) u86 86),(R (R (R Z5169 u60 60) u78 78) u124 124),(R (R Z1253 u84 84) u86 86),(R (R Z1253 u84 84) u86 86)⟩,⟨Z2006,(R (R Z5829 u60 60) u124 124),Z2006,Z2006⟩,⟨(R Z2782 u86 86),(R Z6997 u70 70),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1412,Z5302,Z1412,Z1412⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6186,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2990,(R Z7301 u16 16),Z2990,Z2990⟩⟩,⟨⟨Z772,(R Z4908 u78 78),Z772,Z772⟩,⟨Z1585,Z5590,Z1585,Z1585⟩,⟨(R u109 Z2319 109),Z6674,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3359,Z7432,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z139,Z3773,Z7759,Z139⟩,⟨(R u22 Z1105 22),(R (R (R (R Z5085 u60 60) u78 78) u84 84) u124 124),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1853,(R (R Z5744 u60 60) u124 124),Z1853,Z1853⟩,⟨(R u49 Z2576 49),(R (R Z6924 u16 16) u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4456,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1302,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1302,Z1302⟩,⟨Z2053,(R (R Z5857 u60 60) u124 124),Z2053,Z2053⟩,⟨Z2821,(R (R (R Z7036 u64 64) u70 70) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4835 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1451,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1451,Z1451⟩,⟨(R u43 Z2221 43),(R Z6284 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z3047 u124 124),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z825 u78 78),(R Z4942 u84 84),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1611,Z5638,Z1611,Z1611⟩,⟨(R u45 Z2335 45),(R Z6732 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3434,(R (R Z7473 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z182,Z3854,(R (R Z7851 u64 64) u128 128),Z182⟩,⟨(R u87 Z1180 87),(R (R (R Z5135 u60 60) u78 78) u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1889,(R (R Z5765 u60 60) u124 124),Z1889,Z1889⟩,⟨(R Z2652 u60 60),(R Z6943 u70 70),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z405 u70 70),(R (R Z4542 u60 60) u124 124),(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u30 Z1324 30),Z5247,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2069,Z5978,Z2069,Z2069⟩,⟨(R Z2865 u64 64),(R Z7174 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z609,Z4857,Z609,Z609⟩,⟨(R Z1514 u94 94),(R Z5372 u84 84),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2238 107),Z6418,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u30 Z3165 30),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩,⟨⟨(R (R Z930 u84 84) u86 86),Z5000,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1668,Z5661,Z1668,Z1668⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6792 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3572,(R (R Z7530 u64 64) u128 128),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3654,Z7619,(R u65 Z32 65)⟩,⟨Z995,Z5036,Z995,Z995⟩,⟨Z1756,(R (R Z5699 u60 60) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2509 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z269,(R (R Z4040 u60 60) u124 124),Z269,Z269⟩,⟨(R u22 Z1213 22),(R Z5157 u78 78),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z1970,Z5798,Z1970,Z1970⟩,⟨Z2748,(R Z6975 u70 70),Z2748,Z2748⟩⟩,⟨⟨Z499,Z4741,Z499,Z499⟩,⟨Z1361,Z5283,Z1361,Z1361⟩,⟨Z2094,(R Z6094 u70 70),Z2094,Z2094⟩,⟨(R u113 Z2928 113),Z7272,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 Z664 109),Z4881,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 (R u22 Z1537 22) 30),(R Z5402 u84 84),(R u30 (R u22 Z1537 22) 30),(R u30 (R u22 Z1537 22) 30)⟩,⟨(R u45 Z2301 45),(R (R Z6532 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3260 u128 128),Z7413,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3716,Z7679,(R Z87 u70 70)⟩,⟨(R u87 Z1082 87),(R Z5068 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u107 Z1815 107),Z5724,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2528 49),(R (R Z6901 u16 16) u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z353,Z4236,Z353,Z353⟩,⟨Z1276,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1276,Z1276⟩,⟨Z2018,Z5839,Z2018,Z2018⟩,⟨(R Z2786 u86 86),(R (R (R Z7015 u64 64) u70 70) u128 128),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4786 u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1416,(R (R Z5307 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2177,(R Z6234 u16 16),Z2177,Z2177⟩,⟨(R Z2994 u124 124),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z776,(R Z4912 u78 78),Z776,Z776⟩,⟨Z1599,Z5598,Z1599,Z1599⟩,⟨(R u109 Z2323 109),(R (R Z6708 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3392,Z7440,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z158,Z3800,(R (R Z7802 u64 64) u128 128),Z158⟩,⟨(R u30 (R u22 Z1109 22) 30),(R Z5117 u78 78),(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨Z1862,Z5748,Z1862,Z1862⟩,⟨(R u113 Z2602 113),(R (R Z6930 u16 16) u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z385,Z4470,Z385,Z385⟩,⟨Z1307,(R Z5199 u84 84),Z1307,Z1307⟩,⟨Z2057,(R (R Z5861 u60 60) u124 124),Z2057,Z2057⟩,⟨(R u87 Z2829 87),Z7078,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z590 u16 16),Z4839,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5357 u84 84),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u43 Z2225 43),Z6302,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u45 Z3121 45),(R Z7337 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z829 u78 78),(R Z4950 u84 84),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u87 Z1615 87),(R (R Z5644 u60 60) u124 124),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2356 109),(R Z6765 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3462,(R (R Z7482 u64 64) u128 128),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3874,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u87 Z1184 87),(R Z5139 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1913,Z5772,Z1913,Z1913⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6947 u70 70),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4592,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1335,Z5253,Z1335,Z1335⟩,⟨Z2078,(R Z6036 u70 70),Z2078,Z2078⟩,⟨Z2870,(R Z7178 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z614,Z4861,Z614,Z614⟩,⟨Z1518,(R Z5376 u84 84),Z1518,Z1518⟩,⟨Z2242,Z6430,Z2242,Z2242⟩,⟨Z3201,(R Z7383 u16 16),Z3201,Z3201⟩⟩,⟨⟨(R Z934 u86 86),Z5006,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R (R Z1675 u94 94) u128 128),Z5668,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R Z2457 u16 16),(R (R Z6805 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3601,(R (R Z7560 u64 64) u128 128),Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3618,Z7584,(R u65 Z20 65)⟩,⟨Z960,Z5012,Z960,Z960⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5678,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2482 u128 128),Z6819,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u65 Z231 65),Z3883,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1189 87),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1939,Z5781,Z1939,Z1939⟩,⟨(R u49 Z2682 49),(R Z6959 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z471,Z4656,Z471,Z471⟩,⟨Z1343,Z5258,Z1343,Z1343⟩,⟨Z2083,(R Z6046 u70 70),Z2083,Z2083⟩,⟨Z2882,Z7192,Z2882,Z2882⟩⟩,⟨⟨(R u45 Z622 45),Z4867,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u30 Z1525 30),(R Z5381 u84 84),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u43 Z2249 43),Z6442,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3209 u94 94),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,(R (R Z7642 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1000,(R (R Z5048 u60 60) u124 124),Z1000,Z1000⟩,⟨Z1774,Z5708,Z1774,Z1774⟩,⟨(R u113 Z2514 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4138 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1218,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1218,Z1218⟩,⟨Z1986,(R (R Z5808 u60 60) u124 124),Z1986,Z1986⟩,⟨Z2763,(R (R (R Z6981 u64 64) u70 70) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R Z507 u78 78),(R Z4756 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1385,Z5292,Z1385,Z1385⟩,⟨Z2100,Z6120,Z2100,Z2100⟩,⟨Z2965,(R (R Z7291 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R Z746 u16 16),Z4894,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1573,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1573,Z1573⟩,⟨(R u45 Z2312 45),Z6629,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3319,Z7420,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,Z7708,(R u65 Z115 65)⟩,⟨(R u22 Z1098 22),(R (R Z5077 u78 78) u84 84),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u107 Z1830 107),Z5733,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2552 113),(R Z6913 u70 70),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z360,(R Z4270 u84 84),Z360,Z360⟩,⟨Z1284,(R Z5181 u78 78),Z1284,Z1284⟩,⟨Z2046,Z5846,Z2046,Z2046⟩,⟨Z2795,(R Z7024 u70 70),Z2795,Z2795⟩⟩,⟨⟨(R u107 Z551 107),(R Z4793 u84 84),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1425,(R Z5341 u84 84),Z1425,Z1425⟩,⟨Z2204,(R Z6245 u16 16),Z2204,Z2204⟩,⟨(R u43 Z3011 43),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z812,(R Z4919 u78 78),Z812,Z812⟩,⟨Z1604,Z5619,Z1604,Z1604⟩,⟨(R u109 Z2328 109),(R Z6717 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3403,Z7448,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z165,Z3828,(R (R Z7826 u64 64) u128 128),Z165⟩,⟨(R u22 Z1114 22),(R Z5125 u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1880,Z5754,Z1880,Z1880⟩,⟨(R u113 Z2614 113),(R Z6935 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z396,(R (R Z4501 u60 60) u124 124),Z396,Z396⟩,⟨(R u30 Z1313 30),(R (R (R Z5205 u60 60) u84 84) u124 124),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2062,(R (R Z5870 u60 60) u124 124),Z2062,Z2062⟩,⟨Z2840,(R (R Z7117 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨Z602,Z4849,Z602,Z602⟩,⟨Z1477,(R Z5364 u84 84),Z1477,Z1477⟩,⟨(R u107 Z2230 107),Z6352,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3143 109),(R Z7345 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4988 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u30 Z1626 30),(R (R Z5651 u60 60) u124 124),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2363 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3488,Z7497,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,Z7593,(R u65 Z24 65)⟩,⟨(R u87 Z981 87),Z5024,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5690 u60 60) u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2486 u128 128),Z6842,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R Z244 u70 70),Z3998,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u87 Z1195 87),(R Z5149 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1956,(R (R Z5786 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u113 Z2714 113),(R Z6965 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z478,(R (R Z4684 u60 60) u124 124),Z478,Z478⟩,⟨Z1353,Z5268,Z1353,Z1353⟩,⟨Z2087,(R Z6056 u70 70),Z2087,Z2087⟩,⟨Z2889,Z7215,Z2889,Z2889⟩⟩,⟨⟨(R u45 Z631 45),Z4872,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u30 Z1529 30),(R Z5385 u84 84),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u107 Z2272 107),Z6466,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3232 u64 64),Z7399,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3684,(R (R Z7666 u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1004,(R (R Z5055 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1779,(R (R Z5714 u60 60) u124 124),Z1779,Z1779⟩,⟨(R u113 Z2518 113),(R Z6886 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4161 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1236 87),(R Z5166 u78 78),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R Z1993 u70 70),(R (R Z5820 u60 60) u124 124),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2774,(R Z6994 u70 70),Z2774,Z2774⟩⟩,⟨⟨(R Z511 u78 78),(R Z4760 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1409,Z5298,Z1409,Z1409⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6168 u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2979,(R Z7296 u16 16),Z2979,Z2979⟩⟩,⟨⟨Z752,(R (R Z4901 u60 60) u124 124),Z752,Z752⟩,⟨Z1579,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1579,Z1579⟩,⟨(R u109 Z2316 109),Z6660,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3327,Z7429,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,Z7750,(R u65 Z126 65)⟩,⟨(R u22 Z1102 22),(R (R Z5081 u78 78) u84 84),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1841,(R (R Z5740 u60 60) u124 124),Z1841,Z1841⟩,⟨(R u113 Z2556 113),(R (R Z6919 u16 16) u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z369,(R (R (R Z4303 u60 60) u84 84) u124 124),Z369,Z369⟩,⟨Z1293,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1293,Z1293⟩,⟨Z2050,(R (R Z5854 u60 60) u124 124),Z2050,Z2050⟩,⟨Z2818,(R Z7032 u70 70),Z2818,Z2818⟩⟩,⟨⟨Z559,Z4827,Z559,Z559⟩,⟨Z1440,(R Z5345 u84 84),Z1440,Z1440⟩,⟨(R u43 Z2213 43),(R Z6270 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3042 107),(R Z7324 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z822,(R (R Z4934 u60 60) u124 124),Z822,Z822⟩,⟨Z1608,Z5630,Z1608,Z1608⟩,⟨(R u45 Z2332 45),(R Z6725 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3418,Z7463,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z174,Z3832,(R (R Z7839 u64 64) u128 128),Z174⟩,⟨(R u87 Z1177 87),(R Z5129 u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1886,Z5761,Z1886,Z1886⟩,⟨Z2628,(R Z6940 u70 70),Z2628,Z2628⟩⟩,⟨⟨(R Z400 u70 70),Z4505,(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u30 Z1319 30),Z5241,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2066,(R Z5956 u70 70),Z2066,Z2066⟩,⟨Z2847,(R (R Z7162 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z606,Z4854,Z606,Z606⟩,⟨Z1509,(R Z5369 u84 84),Z1509,Z1509⟩,⟨(R u107 Z2235 107),Z6406,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3151 109),(R Z7358 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u22 Z894 22),Z4993,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1656,Z5658,Z1656,Z1656⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6783,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3506,(R (R Z7511 u64 64) u128 128),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,(R (R Z7611 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z992,Z5032,Z992,Z992⟩,⟨Z1744,(R (R Z5695 u60 60) u124 124),Z1744,Z1744⟩,⟨(R u113 Z2506 113),Z6858,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u22 Z263 22),Z4022,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u87 Z1200 87),(R (R (R Z5154 u60 60) u78 78) u124 124),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1965,Z5791,Z1965,Z1965⟩,⟨Z2731,(R (R (R Z6970 u64 64) u70 70) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z488,(R (R Z4728 u60 60) u124 124),Z488,Z488⟩,⟨(R Z1358 u94 94),Z5279,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2091,(R Z6078 u70 70),Z2091,Z2091⟩,⟨(R u49 Z2902 49),Z7238,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 Z659 109),Z4878,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u30 (R u22 Z1534 22) 30),(R (R (R Z5394 u60 60) u84 84) u124 124),(R u30 (R u22 Z1534 22) 30),(R u30 (R u22 Z1534 22) 30)⟩,⟨(R Z2294 u124 124),(R (R Z6490 u64 64) u128 128),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3237,(R (R Z7410 u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,Z7675,(R u65 Z69 65)⟩,⟨Z1008,(R Z5064 u78 78),Z1008,Z1008⟩,⟨Z1784,Z5720,Z1784,Z1784⟩,⟨Z2522,(R Z6895 u70 70),Z2522,Z2522⟩⟩,⟨⟨(R u87 Z345 87),(R Z4188 u78 78),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1254,(R Z5170 u78 78),Z1254,Z1254⟩,⟨Z2012,(R (R Z5832 u60 60) u124 124),Z2012,Z2012⟩,⟨(R Z2783 u86 86),(R Z6998 u70 70),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4766 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1413,Z5303,Z1413,Z1413⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6218,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2991,(R Z7302 u16 16),Z2991,Z2991⟩⟩,⟨⟨Z773,(R Z4909 u78 78),Z773,Z773⟩,⟨Z1588,Z5592,Z1588,Z1588⟩,⟨(R u109 Z2320 109),(R (R Z6688 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3375,(R (R Z7433 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3793,(R (R Z7762 u64 64) u128 128),Z141⟩,⟨(R u30 (R u22 Z1106 22) 30),(R (R Z5086 u78 78) u84 84),(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨Z1856,Z5745,Z1856,Z1856⟩,⟨(R u49 Z2579 49),(R (R Z6925 u16 16) u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4457 u60 60) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1304,(R Z5192 u78 78),Z1304,Z1304⟩,⟨Z2054,Z5858,Z2054,Z2054⟩,⟨(R u87 Z2822 87),(R Z7056 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R Z587 u16 16),Z4836,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1461 u84 84) u124 124),(R Z5350 u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u43 Z2222 43),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3105,(R Z7333 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R Z826 u78 78),(R Z4946 u84 84),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u87 Z1612 87),Z5639,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2336 45),Z6736,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3452,Z7474,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z185,Z3861,Z185,Z185⟩,⟨(R u87 Z1181 87),(R Z5136 u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1890,Z5766,Z1890,Z1890⟩,⟨Z2660,(R Z6944 u70 70),Z2660,Z2660⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4544 u60 60) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1325 30),Z5248,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2072,Z5980,Z2072,Z2072⟩,⟨(R Z2866 u64 64),(R Z7175 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z611,Z4858,Z611,Z611⟩,⟨(R Z1515 u94 94),(R Z5373 u84 84),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2239 107),Z6422,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u30 Z3176 30),(R Z7377 u16 16),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z5002,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R Z1672 u94 94),Z5662,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6794,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3575,(R (R Z7551 u64 64) u128 128),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3656,(R (R Z7622 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z996,(R (R Z5039 u60 60) u124 124),Z996,Z996⟩,⟨Z1768,Z5701,Z1768,Z1768⟩,⟨(R u113 Z2510 113),Z6869,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z300,Z4046,Z300,Z300⟩,⟨(R u22 Z1214 22),(R Z5158 u78 78),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z1972,(R (R Z5804 u60 60) u124 124),Z1972,Z1972⟩,⟨(R u22 Z2749 22),(R Z6976 u70 70),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z500,Z4745,Z500,Z500⟩,⟨Z1362,Z5286,Z1362,Z1362⟩,⟨Z2095,(R (R (R Z6098 u64 64) u70 70) u128 128),Z2095,Z2095⟩,⟨(R u113 Z2934 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z665 u78 78),Z4884,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u30 Z1538 30),(R Z5403 u84 84),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u45 Z2308 45),Z6554,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3261 u128 128),Z7415,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,Z7683,(R u1 Z89 1)⟩,⟨(R u87 Z1083 87),(R (R (R Z5070 u60 60) u78 78) u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u107 Z1818 107),Z5727,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2530 49),(R Z6902 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z354,(R (R Z4241 u60 60) u124 124),Z354,Z354⟩,⟨Z1278,(R Z5176 u78 78),Z1278,Z1278⟩,⟨Z2020,(R (R Z5840 u60 60) u124 124),Z2020,Z2020⟩,⟨Z2787,(R Z7017 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z542 107),(R Z4787 u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1418,Z5308,Z1418,Z1418⟩,⟨Z2178,(R Z6236 u16 16),Z2178,Z2178⟩,⟨(R Z2995 u124 124),(R Z7308 u16 16),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z808,(R Z4913 u78 78),Z808,Z808⟩,⟨(R u87 Z1600 87),Z5603,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2324 109),(R (R Z6712 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3393,Z7442,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z159,Z3823,(R (R Z7807 u64 64) u128 128),Z159⟩,⟨(R u30 (R u22 Z1110 22) 30),(R Z5119 u78 78),(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨Z1863,Z5749,Z1863,Z1863⟩,⟨(R u113 Z2603 113),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z386,Z4472,Z386,Z386⟩,⟨(R u30 Z1308 30),(R Z5200 u84 84),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2058,Z5862,Z2058,Z2058⟩,⟨(R u87 Z2831 87),(R (R Z7081 u64 64) u128 128),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z591 u16 16),Z4844,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1466,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1466,Z1466⟩,⟨(R u107 Z2226 107),Z6304,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3134 109),(R Z7338 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4979,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1616 87),Z5645,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2357 109),(R Z6767 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3463,Z7483,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),Z3875,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u87 Z1185 87),(R Z5140 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 Z1918 109),Z5773,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2677 u84 84),(R Z6949 u70 70),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u65 Z440 65),Z4596,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1336,Z5254,Z1336,Z1336⟩,⟨Z2079,(R (R Z6038 u16 16) u70 70),Z2079,Z2079⟩,⟨Z2873,(R Z7182 u16 16),Z2873,Z2873⟩⟩,⟨⟨Z615,Z4863,Z615,Z615⟩,⟨(R u30 (R u22 Z1521 22) 30),(R Z5377 u84 84),(R u30 (R u22 Z1521 22) 30),(R u30 (R u22 Z1521 22) 30)⟩,⟨(R u43 Z2243 43),Z6432,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3205 u128 128),(R Z7385 u16 16),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z936,Z5007,Z936,Z936⟩,⟨(R Z1676 u128 128),(R (R Z5669 u60 60) u124 124),(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6806,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3609,(R (R Z7563 u64 64) u128 128),Z3609,Z3609⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28011 ok28011)
