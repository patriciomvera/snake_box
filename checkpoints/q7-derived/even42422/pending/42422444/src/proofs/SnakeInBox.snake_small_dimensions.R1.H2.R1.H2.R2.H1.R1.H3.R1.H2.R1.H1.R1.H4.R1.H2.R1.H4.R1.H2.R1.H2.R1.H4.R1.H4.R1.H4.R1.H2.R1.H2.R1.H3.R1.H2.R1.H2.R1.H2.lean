import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s23648 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 8855419026968287068190) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 891801246435426318) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 91267250044948) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8523833403)) (node (node (lf 1207006484530167821) (lf 9371765740242601426990) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 7583703057) (lf 909818394999078950) (lf 7583703057) (lf 7583703057)) (node (lf 14967038151) (lf 882790194863439898) (lf 14967038151) (lf 14967038151)) (lf 3211559)) (node (node (lf 46731190542357) (lf 9371909862027747311674) (lf 46731190542357) (lf 46731190542357)) (node (lf 8389107757) (lf 1157555961688080488) (lf 8389107757) (lf 8389107757)) (node (lf 778333) (lf 90168141709348) (lf 778333) (lf 778333)) (lf 3482023)) (node (node (lf 14966579343) (lf 9372063002007264231514) (lf 14966579343) (lf 14966579343)) (node (lf 116561924366468) (lf 6272586616372495335436) (lf 116561924366468) (lf 116561924366468)) (node (lf 8523751535) (lf 1071964470836346948) (lf 8523751535) (lf 8523751535)) (lf 9372080975723843518480))) (node (node (node (lf 11208351879) (lf 9371756729744811786280) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238059478307602444) (lf 107762944606228) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122609439695047) (lf 1071964470836232212) (lf 122609439695047) (lf 122609439695047)) (lf 1153061708313116862)) (node (node (lf 6346382602072256233604) (lf 8855401021365870575662) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 64324987297813) (lf 141298653347882) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711884953) (lf 1071941381495046170) (lf 16711884953) (lf 16711884953)) (lf 3473729)) (node (node (lf 84628054252200188107194376) (lf 9150539933640156676168) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228309039) (lf 738665108095533064) (lf 4228309039) (lf 4228309039)) (node (lf 1777825) (lf 1062940778772971558) (lf 1777825) (lf 1777825)) (lf 3219847)) (node (node (lf 99517413531813) (lf 1157516372826439688) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259986953) (lf 6272586617472006963214) (lf 57729259986953) (lf 57729259986953)) (node (lf 1144046262788145326) (lf 1071965571153510470) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 6862900449926877265948))) (node (node (node (lf 84122371432581) (lf 9298059825442386935848) (lf 84122371432581) (lf 84122371432581)) (node (lf 8707709976289488437388) (lf 765700457674129434) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436448785) (lf 8187953172) (lf 5436448785) (lf 5436448785)) (lf 3547567)) (node (node (lf 96217938927759) (lf 9372080995515052818484) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655833) (lf 1157554859760517188) (lf 3825655833) (lf 3825655833)) (node (lf 8389369941) (lf 7453367401470543560740) (lf 8389369941) (lf 8389369941)) (lf 3424585)) (node (node (lf 102815008792731) (lf 8043744299713359953998) (lf 102815008792731) (lf 102815008792731)) (node (lf 516153) (lf 693629117593239560) (lf 516153) (lf 516153)) (node (lf 136355079848104) (lf 8560181056392919564330) (lf 136355079848104) (lf 136355079848104)) (lf 7600761199080276983824)) (node (node (lf 100067236446375) (lf 725157614727577612) (lf 100067236446375) (lf 100067236446375)) (node (lf 8560262142083443753096) (lf 1071934784827932686) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9445818464107209818288) (lf 129750560243794) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 9297996768450533867548))) (node (node (node (lf 11476770955) (lf 9372026945722454507560) (lf 11476770955) (lf 11476770955)) (node (lf 105015105872015) (lf 1157533966891794468) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327135158341) (lf 8707601877799440515098) (lf 64327135158341) (lf 64327135158341)) (lf 3408153)) (node (node (lf 82209907356971112272592904) (lf 9372026953419035902006) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1531963) (lf 141300800831562) (lf 1531963) (lf 1531963)) (node (lf 6376087583) (lf 1071946878650302500) (lf 6376087583) (lf 6376087583)) (lf 3408225)) (node (node (lf 121508719730843) (lf 9371909876321398472788) (lf 121508719730843) (lf 121508719730843)) (node (lf 1450145) (lf 882780299258789896) (lf 1450145) (lf 1450145)) (node (lf 8389500973) (lf 93466676314154) (lf 8389500973) (lf 8389500973)) (lf 6862972500923845558288)) (node (node (lf 128104984289447) (lf 1157552656979132428) (lf 128104984289447) (lf 128104984289447)) (node (lf 100344827939109294114947140) (lf 909817289648668692) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2039929) (lf 7895990176750040891422)))) (node (node (node (node (lf 9463472261) (lf 9298239963929923944478) (lf 9463472261) (lf 9463472261)) (node (lf 102815948431499) (lf 1044923633766301710) (lf 102815948431499) (lf 102815948431499)) (node (lf 61028197556295) (lf 891806189405683732) (lf 61028197556295) (lf 61028197556295)) (lf 114852675792889672658419772)) (node (node (lf 112710479093899) (lf 9371783754641110941742) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174686383) (lf 1157554857747251238) (lf 16174686383) (lf 16174686383)) (node (lf 8120901705) (lf 8781541976481743814682) (lf 8120901705) (lf 8120901705)) (lf 3522857)) (node (node (lf 14429708441) (lf 9371927876426256826426) (lf 14429708441) (lf 14429708441)) (node (lf 12685107357) (lf 1157555961956515948) (lf 12685107357) (lf 12685107357)) (node (lf 106390194915959185433296928) (lf 8560054953404329705510) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3309941)) (node (node (lf 270365) (lf 9372081028500401651824) (lf 270365) (lf 270365)) (node (lf 179226167328839) (lf 8781397853597086302220) (lf 179226167328839) (lf 179226167328839)) (node (lf 69826572574767) (lf 1062957272387125316) (lf 69826572574767) (lf 69826572574767)) (lf 6420223625954293252120))) (node (node (node (lf 13356032135) (lf 9150404808059149271080) (lf 13356032135) (lf 13356032135)) (node (lf 95119232770189) (lf 10805198868) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609439694991) (lf 1062958370958917652) (lf 122609439694991) (lf 122609439694991)) (lf 1056889)) (node (node (lf 7527046286980775231620) (lf 9371927869829187059758) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416622757) (lf 1071950180607967274) (lf 12416622757) (lf 12416622757)) (node (lf 67626072694811) (lf 7231871364596804927524) (lf 67626072694811) (lf 67626072694811)) (lf 3178821)) (node (node (lf 972878685320454280) (lf 9371909869724328706120) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8523341871) (lf 891787497707831304) (lf 8523341871) (lf 8523341871)) (node (lf 1908841) (lf 1044926381203193894) (lf 1908841) (lf 1908841)) (lf 3473789)) (node (node (lf 94569275629700) (lf 1157532865501102088) (lf 94569275629700) (lf 94569275629700)) (node (lf 114912455614661) (lf 6272640660667535507470) (lf 114912455614661) (lf 114912455614661)) (node (lf 111225898279995991999184976) (lf 111058862358602) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 6420223628153316507676))) (node (node (node (lf 110511187370117) (lf 8855364989270316662824) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026049810447) (lf 88521021472794) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027448525) (lf 127551536955412) (lf 14027448525) (lf 14027448525)) (lf 3293449)) (node (node (lf 113811198697607) (lf 9150485880549023481910) (lf 113811198697607) (lf 113811198697607)) (node (lf 8120639529) (lf 141300398506052) (lf 8120639529) (lf 8120639529)) (node (lf 8389369885) (lf 882795694703280164) (lf 8389369885) (lf 8389369885)) (lf 3375437)) (node (node (lf 120409073901723) (lf 9371909873022863589454) (lf 120409073901723) (lf 120409073901723)) (node (lf 1564861) (lf 8707610875103090622472) (lf 1564861) (lf 1564861)) (node (lf 893003) (lf 909820588720734250) (lf 893003) (lf 893003)) (lf 6420178585559972954128)) (node (node (lf 1384489) (lf 1157515273583230988) (lf 1384489) (lf 1384489)) (node (lf 113813212455051) (lf 891797393312530452) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727597867061) (lf 1062977063596425320) (lf 68727597867061) (lf 68727597867061)) (lf 8855419025868775440412))) (node (node (node (lf 13624270987) (lf 7527055302971760164908) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959783715651750) (lf 1157552658589745188) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 64327135043605) (lf 747682206042079258) (lf 64327135043605) (lf 64327135043605)) (lf 3522841)) (node (node (lf 79724190736521) (lf 9150485882748046737466) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685107371) (lf 141300801110090) (lf 12685107371) (lf 12685107371)) (node (lf 6375989279) (lf 8707908128071660404772) (lf 6375989279) (lf 6375989279)) (lf 3514795)) (node (node (lf 1302559) (lf 9372081013107238862932) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 8781559980984648679432) (lf 1613893) (lf 1613893)) (node (lf 62129722466349) (lf 1044928580226449450) (lf 62129722466349) (lf 62129722466349)) (lf 9371729694952907980816)) (node (node (lf 97318121808009) (lf 88520082276364) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724082885) (lf 1071946878649925652) (lf 114912724082885) (lf 114912724082885)) (lf 113643749955258445145505848) (lf 9371765731446508404766)))) (node (node (node (node (lf 13221601413) (lf 7527055300772736909352) (lf 13221601413) (lf 13221601413)) (node (lf 102266125508746) (lf 141296774578190) (lf 102266125508746) (lf 102266125508746)) (node (lf 61029271330887) (lf 1062942977795899412) (lf 61029271330887) (lf 61029271330887)) (lf 140754468700348)) (node (node (lf 112709673787525) (lf 9371846805035894243374) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879653521) (lf 141298385240102) (lf 11879653521) (lf 11879653521)) (node (lf 14564384969) (lf 1044919782925287450) (lf 14564384969) (lf 14564384969)) (lf 3506477)) (node (node (lf 100066162573446) (lf 9372080998813587701818) (lf 100066162573446) (lf 100066162573446)) (node (lf 16980091061) (lf 141303217029230) (lf 16980091061) (lf 16980091061)) (node (lf 2105567) (lf 882796794214907942) (lf 2105567) (lf 2105567)) (lf 3342711)) (node (node (lf 1319069) (lf 141302814277665) (lf 1319069) (lf 1319069)) (node (lf 117661570236615) (lf 76974001897484) (lf 117661570236615) (lf 117661570236615)) (node (lf 69826438094895) (lf 909835984567877702) (lf 69826438094895) (lf 69826438094895)) (lf 9371765728147973521432))) (node (node (node (lf 40134926016521) (lf 8855274917277769089064) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304007577765) (lf 141303082745876) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297862) (lf 111056177938452) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2105593)) (node (node (lf 43432789811215) (lf 9372080992216517935150) (lf 43432789811215) (lf 43432789811215)) (node (lf 11437512784544570728486) (lf 141298653642794) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 122610245001371) (lf 7453250307880231714852) (lf 122610245001371) (lf 122610245001371)) (lf 3293509)) (node (node (lf 50029859676187) (lf 9298276015816687157320) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325087) (lf 1062924286098046984) (lf 12819325087) (lf 12819325087)) (node (lf 66527500509225) (lf 7305793452179133595690) (lf 66527500509225) (lf 66527500509225)) (lf 3441023)) (node (node (lf 30239724216359) (lf 88519813513224) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107668906183) (lf 7305676343195658960910) (lf 128107668906183) (lf 128107668906183)) (node (lf 111225898279994892218925104) (lf 1062960570922008650) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 7527055294175667142684))) (node (node (node (lf 110512261177481) (lf 9371900844932887904296) (lf 110512261177481) (lf 110512261177481)) (node (lf 131403519221931) (lf 1157555956453589018) (lf 131403519221931) (lf 131403519221931)) (node (lf 14027432137) (lf 130849669234708) (lf 14027432137) (lf 14027432137)) (lf 3244303)) (node (node (lf 7600842263877932630150) (lf 9150512902146787754038) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416639129) (lf 1044943976006484038) (lf 12416639129) (lf 12416639129)) (node (lf 14832853149) (lf 909817290185850916) (lf 14832853149) (lf 14832853149)) (lf 3457359)) (node (node (lf 981886983818403978) (lf 9371927887421373104206) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 2105535) (lf 7453250292487068925960) (lf 2105535) (lf 2105535)) (node (lf 909355) (lf 909820591002435626) (lf 909355) (lf 909355)) (lf 8043492064049366286352)) (node (node (lf 57727112224777) (lf 1157518572118163468) (lf 57727112224777) (lf 57727112224777)) (node (lf 981897982156300426) (lf 1071941381091704852) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1675407238955171892) (lf 129750560325740) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 9298239962830412316700))) (node (node (node (lf 7453250302387237781643) (lf 9371864818334892130348) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 141298250989604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14765719765) (lf 7305676349792728727578) (lf 14765719765) (lf 14765719765)) (lf 3490077)) (node (node (lf 7674638256168252833928) (lf 8043708259921224646714) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819325083) (lf 129753177489490) (lf 12819325083) (lf 12819325083)) (node (lf 17114587355) (lf 8781713118765142343716) (lf 17114587355) (lf 17114587355)) (lf 3309929)) (node (node (lf 10551816850933027127310) (lf 9371927891819419615318) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 178126521466949) (lf 74774978641928) (lf 178126521466949) (lf 178126521466949)) (node (lf 132507057627309) (lf 1062942978735964202) (lf 132507057627309) (lf 132507057627309)) (lf 7600959357463881646096)) (node (node (lf 128104447385737) (lf 725164211931660302) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713566560397) (lf 765703198936973332) (lf 112713566560397) (lf 112713566560397)) (lf 1153058409375531192) (lf 7600959365160463040542)))) (node (node (node (node (lf 1122439) (lf 8855220874082240544808) (lf 1122439) (lf 1122439)) (node (lf 59926403964965) (lf 141298384551956) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912858300615) (lf 93466675986452) (lf 114912858300615) (lf 114912858300615)) (lf 115457138711704186634747998)) (node (node (lf 95118293049477) (lf 9150539919346505515054) (lf 95118293049477) (lf 95118293049477)) (node (lf 1532085) (lf 1157533967294447658) (lf 1532085) (lf 1532085)) (node (lf 16711885013) (lf 1044919783864991770) (lf 16711885013) (lf 16711885013)) (lf 3424567)) (node (node (lf 117659959279750) (lf 9150512912042392404040) (lf 117659959279750) (lf 117659959279750)) (node (lf 4228341815) (lf 17247977590) (lf 4228341815) (lf 4228341815)) (node (lf 2105565) (lf 8707773021182350671910) (lf 2105565) (lf 2105565)) (lf 3473785)) (node (node (lf 1315079681447624741) (lf 725157614459142152) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1646665) (lf 738668406630416398) (lf 1646665) (lf 1646665)) (node (lf 140203773255855) (lf 108859570667590) (lf 140203773255855) (lf 140203773255855)) (lf 9371900836136794882072))) (node (node (node (lf 92918464454791) (lf 7896107275837910876200) (lf 92918464454791) (lf 92918464454791)) (node (lf 8707709976289488486564) (lf 17247944724) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7583965263) (lf 111058862293012) (lf 7583965263) (lf 7583965263)) (lf 3416479)) (node (node (lf 1216014783430770703) (lf 9298113875234985246772) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12819292327) (lf 1157536168062566468) (lf 12819292327) (lf 12819292327)) (node (lf 999920078253801626) (lf 8781415881189735350308) (lf 999920078253801626) (lf 999920078253801626)) (lf 3227975)) (node (node (lf 3959676955) (lf 9371927886321861476428) (lf 3959676955) (lf 3959676955)) (node (lf 17114325175) (lf 693629114908885000) (lf 17114325175) (lf 17114325175)) (node (lf 132506789159081) (lf 882798993238163498) (lf 132506789159081) (lf 132506789159081)) (lf 6420151563962208682000)) (node (node (lf 100617059377319) (lf 1157555955245629448) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595131529) (lf 882783600478027790) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057856721) (lf 127551134302290) (lf 132507057856721) (lf 132507057856721)) (lf 9371729701549977747484))) (node (node (node (lf 7379454313395251101828) (lf 8855419032465845207080) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131403384971431) (lf 141297579933722) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027399313) (lf 6125057707475405668378) (lf 14027399313) (lf 14027399313)) (lf 3457297)) (node (node (lf 26939175854093) (lf 8855401025763917086774) (lf 26939175854093) (lf 26939175854093)) (node (lf 16711622837) (lf 141300532674630) (lf 16711622837) (lf 16711622837)) (node (lf 16980353229) (lf 909817292601770020) (lf 16980353229) (lf 16980353229)) (lf 3293523)) (node (node (lf 51129237069845) (lf 9372081009808703979598) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105533) (lf 8781415865796572561416) (lf 2105533) (lf 2105533)) (node (lf 13355992209000642461738) (lf 1062942977796227114) (lf 13355992209000642461738) (lf 13355992209000642461738)) (lf 6420241635954756255760)) (node (node (lf 101716168335525) (lf 1157533965281181708) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 747687700647411732) (lf 1679437) (lf 1679437)) (lf 69826975031351) (lf 8043537107742221467678))) (node (node (node (lf 42334217707533) (lf 7822230230848925761582) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288702993) (lf 1157518573862993958) (lf 3288702993) (lf 3288702993)) (node (lf 1761367) (lf 8781415875692177211418) (lf 1761367) (lf 1761367)) (lf 3195173)) (node (node (lf 150638596145172) (lf 9298113878533520130106) (lf 150638596145172) (lf 150638596145172)) (node (lf 4094124061) (lf 17247944786) (lf 4094124061) (lf 4094124061)) (node (lf 14967038111) (lf 1071946879053185060) (lf 14967038111) (lf 14967038111)) (lf 3375473)) (node (node (lf 10671579279) (lf 9372062999808240975958) (lf 10671579279) (lf 10671579279)) (node (lf 117111747289221) (lf 1071931486293049352) (lf 117111747289221) (lf 117111747289221)) (node (lf 131957301805228) (lf 891820486546735172) (lf 131957301805228) (lf 131957301805228)) (lf 7896134284241535614992)) (node (node (lf 8560081976655523119240) (lf 1157516373229092878) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130306960629957) (lf 91264968343572) (lf 130306960629957) (lf 130306960629957)) (lf 8389615707) (lf 9371864810638310735902))))) (node (node (node (node (node (lf 1138821) (lf 9150566932148176764958) (lf 1138821) (lf 1138821)) (node (lf 32438747504683) (lf 1157533965415399438) (lf 32438747504683) (lf 32438747504683)) (node (lf 8707854109071898132620) (lf 91267384262676) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69827243499579)) (node (node (lf 95117487743115) (lf 7379535394676855488558) (lf 95117487743115) (lf 95117487743115)) (node (lf 11879702701) (lf 91270270304294) (lf 11879702701) (lf 11879702701)) (node (lf 122060287959238) (lf 8781532969282489057306) (lf 122060287959238) (lf 122060287959238)) (lf 3309863)) (node (node (lf 46732801155093) (lf 8855419042361449857082) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107741) (lf 141302814376040) (lf 8389107741) (lf 8389107741)) (node (lf 778329) (lf 90168141725732) (lf 778329) (lf 778329)) (lf 3506545)) (node (node (lf 8191210140627843104910) (lf 9372081016405773746266) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1630279) (lf 7231817308207136849932) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 107760327475268) (lf 7584211023) (lf 7584211023)) (lf 8043483061248158040088))) (node (node (node (lf 13355835527) (lf 7379517376979811090472) (lf 13355835527) (lf 13355835527)) (node (lf 97318390292645) (lf 141300398063636) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405532717255) (lf 107760327360532) (lf 131405532717255) (lf 131405532717255)) (lf 2105473)) (node (node (lf 7526974222789667537028) (lf 9150548926545760272430) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11363716799950966136868) (lf 1044928582843695146) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1794139) (lf 1071941381897699354) (lf 1794139) (lf 1794139)) (lf 3506497)) (node (node (lf 12416393353) (lf 9371900862525073948744) (lf 12416393353) (lf 12416393353)) (node (lf 4228309023) (lf 747672307484491784) (lf 4228309023) (lf 4228309023)) (node (lf 2105553) (lf 1071947978161930278) (lf 2105553) (lf 2105553)) (lf 3391869)) (node (node (lf 95119098552453) (lf 765700456466169864) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259970569) (lf 7231817309306648477710) (lf 57729259970569) (lf 57729259970569)) (node (lf 139654017433774) (lf 1044946171204354122) (lf 139654017433774) (lf 139654017433774)) (lf 7600770212876601507868))) (node (node (node (lf 92918464454789) (lf 9371846801737359360040) (lf 92918464454789) (lf 92918464454789)) (node (lf 1433647) (lf 1157533966220705818) (lf 1433647) (lf 1433647)) (node (lf 7583965257) (lf 1062977062656868372) (lf 7583965257) (lf 7583965257)) (lf 3383707)) (node (node (lf 113811198713999) (lf 7822320307239519846454) (lf 113811198713999) (lf 113811198713999)) (node (lf 8120639543) (lf 1157555959272161348) (lf 8120639543) (lf 8120639543)) (node (lf 6241820701) (lf 882795692421578788) (lf 6241820701) (lf 6241820701)) (lf 3457353)) (node (node (lf 120409073885339) (lf 8855401038958056620110) (lf 120409073885339) (lf 120409073885339)) (node (lf 516145) (lf 6272631650169745866760) (lf 516145) (lf 516145)) (node (lf 1117024664621220008) (lf 8707755008982864412714) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 7895909104260166680592)) (node (node (lf 95668787273862) (lf 141296639574028) (lf 95668787273862) (lf 95668787273862)) (node (lf 1663051) (lf 747682203089190932) (lf 1663051) (lf 1663051)) (node (lf 9445818464106941382832) (lf 130850071887954) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 9371783744745506291740))) (node (node (node (lf 13624254603) (lf 9298275998224501112872) (lf 13624254603) (lf 13624254603)) (node (lf 131404458746023) (lf 909817295487451172) (lf 131404458746023) (lf 131404458746023)) (node (lf 46734814781461) (lf 738675009203240986) (lf 46734814781461) (lf 46734814781461)) (lf 3424537)) (node (node (lf 82209907429036952849072140) (lf 9372062982216054931510) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 34638576050203) (lf 1044946175029739594) (lf 34638576050203) (lf 34638576050203)) (node (lf 8523604055) (lf 90167738777636) (lf 8523604055) (lf 8523604055)) (lf 3440993)) (node (node (lf 990895282853224602) (lf 9150666041026793046100) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105521) (lf 891787498513547272) (lf 2105521) (lf 2105521)) (node (lf 7315497005) (lf 8707908131370195288106) (lf 7315497005) (lf 7315497005)) (lf 7379481334988652527632)) (node (node (lf 101716168335497) (lf 1157554856002420748) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344237589254090412032012) (lf 90165456699412) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 66528440393833) (lf 8043564129339985739806)))) (node (node (node (node (lf 11074084997) (lf 9372026940224896368670) (lf 11074084997) (lf 11074084997)) (node (lf 837765199746654346) (lf 1157552657113350158) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 43435743043599) (lf 909820588183601172) (lf 43435743043599) (lf 43435743043599)) (lf 114852675792889672121417788)) (node (node (lf 112711552835723) (lf 7600959373956556062766) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879686313) (lf 1157555957258895398) (lf 11879686313) (lf 11879686313)) (node (lf 5973286937) (lf 891797396802551834) (lf 5973286937) (lf 5973286937)) (lf 3375405)) (node (node (lf 14429659271) (lf 9150666026733141884986) (lf 14429659271) (lf 14429659271)) (node (lf 16980091067) (lf 141303082811500) (lf 16980091067) (lf 16980091067)) (node (lf 1827037) (lf 765703203903062054) (lf 1827037) (lf 1827037)) (lf 3342709)) (node (node (lf 270361) (lf 9372081032898448162936) (lf 270361) (lf 270361)) (node (lf 118211393167559) (lf 747674512145039372) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129856700463) (lf 1071964471641882692) (lf 62129856700463) (lf 62129856700463)) (lf 7379454317788934766616))) (node (node (node (lf 1122313) (lf 9371765736944066543656) (lf 1122313) (lf 1122313)) (node (lf 130303739125925) (lf 17247649812) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405532717199) (lf 1071965570347876372) (lf 131405532717199) (lf 131405532717199)) (lf 1056881)) (node (node (lf 7527046286980976582788) (lf 9150666020136072118318) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12685058213) (lf 1157555957527330858) (lf 12685058213) (lf 12685058213)) (node (lf 67626072629275) (lf 747687705881919524) (lf 67626072629275) (lf 67626072629275)) (lf 3195205)) (node (node (lf 1269787) (lf 8855419050058031251528) (lf 1269787) (lf 1269787)) (node (lf 8523341855) (lf 909801896485748744) (lf 8523341855) (lf 8523341855)) (node (lf 66528037642313) (lf 8781713119864653971494) (lf 66528037642313) (lf 66528037642313)) (lf 3506557)) (node (node (lf 98967322140804) (lf 891801246032773128) (lf 98967322140804) (lf 98967322140804)) (node (lf 119310502125765) (lf 8781397854696597929998) (lf 119310502125765) (lf 119310502125765)) (node (lf 111225898279995991999184944) (lf 1044946172144058442) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 7379454319987958022172))) (node (node (node (lf 110512261111941) (lf 9150512894450206359592) (lf 110512261111941) (lf 110512261111941)) (node (lf 61026049777679) (lf 141297579606042) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027448521) (lf 129750157590548) (lf 14027448521) (lf 14027448521)) (lf 3244301)) (node (node (lf 113811198828687) (lf 9371846809433940754486) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639513) (lf 909835987185123398) (lf 8120639513) (lf 8120639513)) (node (lf 14832853205) (lf 882795695105933348) (lf 14832853205) (lf 14832853205)) (lf 3391821)) (node (node (lf 837756402579759242) (lf 8855419053356566134862) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1564857) (lf 747672313121783816) (lf 1564857) (lf 1564857)) (node (lf 892971) (lf 8560199070791429079082) (lf 892971) (lf 892971)) (lf 7379409277394614468624)) (node (node (lf 22542605918217) (lf 747686058225090572) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410282221707) (lf 909811792090447892) (lf 120410282221707) (lf 120410282221707)) (node (lf 66528305913909) (lf 127551537070184) (lf 66528305913909) (lf 66528305913909)) (lf 9150566931048665137180))) (node (node (node (lf 11476885643) (lf 7822203208151649861676) (lf 11476885643) (lf 11476885643)) (node (lf 8781442908838841073806) (lf 1157554857613033508) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 102762974726248130400518164) (lf 8560036932408750424090) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3375389)) (node (node (lf 7674566190327676371080) (lf 8043699252721969889338) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12685107355) (lf 141300801126474) (lf 12685107355) (lf 12685107355)) (node (lf 8523603999) (lf 8781695104366632828964) (lf 8523603999) (lf 8523603999)) (lf 3539297)) (node (node (lf 34636696870927) (lf 8855419057754612645974) (lf 34636696870927) (lf 34636696870927)) (node (lf 46734412161093) (lf 909801899707416584) (lf 46734412161093) (lf 46734412161093)) (node (lf 68726792233005) (lf 8781713122063677227050) (lf 68726792233005) (lf 68726792233005)) (lf 9371765723749927010320)) (node (node (lf 128104984289445) (lf 141296640409612) (lf 128104984289445) (lf 128104984289445)) (node (lf 130306155323595) (lf 90167738400788) (lf 130306155323595) (lf 130306155323595)) (lf 113643749955257345633878072) (lf 8043618172535514284062)))) (node (node (node (node (lf 13221798021) (lf 7822203205952626606120) (lf 13221798021) (lf 13221798021)) (node (lf 102266259726474) (lf 141296774627342) (lf 102266259726474) (lf 102266259726474)) (node (lf 61028197523471) (lf 1071950177184858132) (lf 61028197523471) (lf 61028197523471)) (lf 1153060608667254972)) (node (node (lf 95118293082253) (lf 7822347324439237607470) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686377) (lf 882798996258062378) (lf 16174686377) (lf 16174686377)) (node (lf 16711885015) (lf 1062934181703204890) (lf 16711885015) (lf 16711885015)) (lf 3391797)) (node (node (lf 117658348617862) (lf 9371864833728054919240) (lf 117658348617862) (lf 117658348617862)) (node (lf 12684992669) (lf 141303217045614) (lf 12684992669) (lf 12684992669)) (node (lf 1826977) (lf 891803991187963942) (lf 1826977) (lf 1826977)) (lf 3408249)) (node (node (lf 1319065) (lf 141303082745889) (lf 1319065) (lf 1319065)) (node (lf 113263121064070) (lf 1062926486061547532) (lf 113263121064070) (lf 113263121064070)) (node (lf 140203907735759) (lf 1044943972181098566) (lf 140203907735759) (lf 140203907735759)) (lf 8043618169236979400728))) (node (node (node (lf 40134926082057) (lf 9150422822457658785832) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812884133) (lf 141303216979988) (lf 130304812884133) (lf 130304812884133)) (node (lf 8191291231262545068174) (lf 1044946171204288532) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2105585)) (node (node (lf 43433863553039) (lf 9371765743541136310324) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639143) (lf 93469293887530) (lf 12416639143) (lf 12416639143)) (node (lf 122060556427466) (lf 765702102109732900) (lf 122060556427466) (lf 122060556427466)) (lf 3342661)) (node (node (lf 3959660571) (lf 9372062992111659581512) (lf 3959660571) (lf 3959660571)) (node (lf 17114325179) (lf 74774978134024) (lf 17114325179) (lf 17114325179)) (node (lf 1621361844068098088) (lf 7453367404769078444074) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3473791)) (node (node (lf 161631296618535) (lf 1044923633363648520) (lf 161631296618535) (lf 161631296618535)) (node (lf 128106595147913) (lf 7453250295785603809294) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507192107241) (lf 1071967770176766026) (lf 132507192107241) (lf 132507192107241)) (lf 7600842270470639566876))) (node (node (node (lf 110512261243017) (lf 8855401018067335692328) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403519221927) (lf 141297579884570) (lf 131403519221927) (lf 131403519221927)) (node (lf 16174948557) (lf 130850071887892) (lf 16174948557) (lf 16174948557)) (lf 3326223)) (node (node (lf 7600842271574514024582) (lf 9371873831031705026614) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16711622839) (lf 1157552660871446598) (lf 16711622839) (lf 16711622839)) (node (lf 14832804045) (lf 8707773020082839044132) (lf 14832804045) (lf 14832804045)) (lf 3162451)) (node (node (lf 981886983952621706) (lf 9150666037728258162766) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1548473) (lf 765686708946944008) (lf 1548473) (lf 1548473)) (node (lf 1007691) (lf 909820591136653354) (lf 1007691) (lf 1007691)) (lf 6346436645261274316816)) (node (node (lf 89464347826477860678582280) (lf 882794047046451212) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 113263389532298) (lf 84670180179988) (lf 113263389532298) (lf 113263389532298)) (lf 69827109511255) (lf 9372026939125384740892))) (node (node (node (lf 1155085) (lf 9371900847131911159852) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 90170759004196) (lf 3288719405) (lf 3288719405)) (node (lf 14497259716) (lf 765696604551594010) (lf 14497259716) (lf 14497259716)) (lf 3359007)) (node (node (lf 221205) (lf 9298086856935755857978) (lf 221205) (lf 221205)) (node (lf 105015911211163) (lf 141303082745938) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967070879) (lf 1062939679798427684) (lf 14967070879) (lf 14967070879)) (lf 3342697)) (node (node (lf 10551960966121102983182) (lf 9150666042126304673878) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 117111747322053) (lf 1044909888528777224) (lf 117111747322053) (lf 117111747322053)) (node (lf 139104127393965) (lf 1071950177990721578) (lf 139104127393965) (lf 139104127393965)) (lf 7600977371862391160848)) (node (node (lf 128105521160329) (lf 1157509776159227918) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306960629963) (lf 882796790993436692) (lf 130306960629963) (lf 130306960629963)) (lf 8523849851) (lf 8043681222930297585694)))) (node (node (node (node (lf 11208302727) (lf 9150368779262130241576) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964941) (lf 93461307203604) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405666967755) (lf 107757643005972) (lf 131405666967755) (lf 131405666967755)) (lf 115457138711704186097745982)) (node (node (lf 112710479093893) (lf 9298113871936450363438) (lf 112710479093893) (lf 112710479093893)) (node (lf 1532087) (lf 1157536166317735978) (lf 1532087) (lf 1532087)) (node (lf 14564368537) (lf 1044919784133427226) (lf 14564368537) (lf 14564368537)) (lf 3350935)) (node (node (lf 1253401) (lf 9371873840927309676616) (lf 1253401) (lf 1253401)) (node (lf 4228341807) (lf 7453115184498247565320) (lf 4228341807) (lf 4228341807)) (node (lf 1810593) (lf 8781559997477323096102) (lf 1810593) (lf 1810593)) (lf 3506553)) (node (node (lf 160531650773029) (lf 88519813005320) (lf 160531650773029) (lf 160531650773029)) (node (lf 44535120453701) (lf 765690004797292558) (lf 44535120453701) (lf 44535120453701)) (node (lf 139654084813006) (lf 108859839103046) (lf 139654084813006) (lf 139654084813006)) (lf 9372026936926361485336))) (node (node (node (lf 110510650499207) (lf 8043681228427855724584) (lf 110510650499207) (lf 110510650499207)) (node (lf 8707655931444491223180) (lf 10805526548) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465169) (lf 127550328815636) (lf 5436465169) (lf 5436465169)) (lf 3449251)) (node (node (lf 96216999387275) (lf 9371900851529957670964) (lf 96216999387275) (lf 96216999387275)) (node (lf 1499303) (lf 107762944720964) (lf 1499303) (lf 1499303)) (node (lf 120960977551514) (lf 765702104391434276) (lf 120960977551514) (lf 120960977551514)) (lf 3260743)) (node (node (lf 6107160603) (lf 9372026965513663807564) (lf 6107160603) (lf 6107160603)) (node (lf 12819226783) (lf 8781343808202534502408) (lf 12819226783) (lf 12819226783)) (node (lf 136355549880520) (lf 882798993640816682) (lf 136355549880520) (lf 136355549880520)) (lf 7895891089861657165840)) (node (node (lf 96218610196615) (lf 141296371925000) (lf 96218610196615) (lf 96218610196615)) (node (lf 8560262142083443769540) (lf 891790799732785166) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507057856689) (lf 127551536955474) (lf 132507057856689) (lf 132507057856689)) (lf 9371765730346996776988))) (node (node (node (lf 7379454317793297612932) (lf 9150566937645734903848) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 105015105904783) (lf 1157516374705487908) (lf 105015105904783) (lf 105015105904783)) (node (lf 16174948497) (lf 6272631660065350516762) (lf 16174948497) (lf 16174948497)) (lf 3490065)) (node (node (lf 44531361898509) (lf 9150548930943806783542) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416524441) (lf 141300532691014) (lf 12416524441) (lf 12416524441)) (node (lf 14832738461) (lf 909817292870205476) (lf 14832738461) (lf 14832738461)) (lf 3391829)) (node (node (lf 51129237069837) (lf 8855401042256591503444) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515697) (lf 765686711228645384) (lf 1515697) (lf 1515697)) (node (lf 1941613) (lf 1071950177185185834) (lf 1941613) (lf 1941613)) (lf 7600833256674315042832)) (node (node (lf 92919941079177) (lf 1157536164304470028) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710789) (lf 765702099425329172) (lf 59928551710789) (lf 59928551710789)) (lf 1684415537923154006) (lf 6862963501421172195358))) (node (node (node (lf 42334217805837) (lf 9371756733043346669614) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703085) (lf 882796797234806822) (lf 7583703085) (lf 7583703085)) (node (lf 65426781003847) (lf 765696606833295386) (lf 65426781003847) (lf 65426781003847)) (lf 3309861)) (node (node (lf 1946361877) (lf 8043744288718243676218) (lf 1946361877) (lf 1946361877)) (node (lf 4094074925) (lf 10805526610) (lf 4094074925) (lf 4094074925)) (node (lf 17114587343) (lf 1071946879187402788) (lf 17114587343) (lf 17114587343)) (lf 3408241)) (node (node (lf 12819095707) (lf 9372081014206750490710) (lf 12819095707) (lf 12819095707)) (node (lf 116561924391109) (lf 909804095509004300) (lf 116561924391109) (lf 116561924391109)) (node (lf 138554371571884) (lf 909834885056249924) (lf 138554371571884) (lf 138554371571884)) (lf 9371900831738748370960)) (node (node (lf 8560118005452542083208) (lf 765700456868823054) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130305886822541) (lf 1044926379994693652) (lf 130305886822541) (lf 130305886822541)) (lf 8389615675) (lf 8043708244528061857822))))) (node (node (node (node (node (lf 1138823) (lf 9298140884738121613342) (lf 1138823) (lf 1138823)) (node (lf 102816082665643) (lf 1157536164438687758) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898083468) (lf 91267652698132) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8255135803)) (node (node (lf 112709673787531) (lf 8043618181331607306286) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879702697) (lf 141298384912422) (lf 11879702697) (lf 11879702697)) (node (lf 8120901719) (lf 882790197547794458) (lf 8120901719) (lf 8120901719)) (lf 3326247)) (node (node (lf 46732801187861) (lf 9150566947541339553850) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107381) (lf 141302814392424) (lf 12685107381) (lf 12685107381)) (node (lf 761937) (lf 7305676356389798494246) (lf 761937) (lf 761937)) (lf 3539313)) (node (node (lf 1318945) (lf 9298276037806919712880) (lf 1318945) (lf 1318945)) (node (lf 179225630408775) (lf 7305604284502109274124) (lf 179225630408775) (lf 179225630408775)) (node (lf 7584210991) (lf 1044942873877610564) (lf 7584210991) (lf 7584210991)) (lf 7895918115857467949080))) (node (node (node (lf 1368199) (lf 7896026211044618059816) (lf 1368199) (lf 1368199)) (node (lf 130304007577771) (lf 141300532297748) (lf 130304007577771) (lf 130304007577771)) (node (lf 113813078204559) (lf 108857154650132) (lf 113813078204559) (lf 113813078204559)) (lf 1056895)) (node (node (lf 7527046280383705464964) (lf 9371909855430677545006) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11363716799950966136852) (lf 1157552658992398378) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 67626072694859) (lf 84670583570458) (lf 67626072694859) (lf 67626072694859)) (lf 3522881)) (node (node (lf 14563877001) (lf 8855401035659521736776) (lf 14563877001) (lf 14563877001)) (node (lf 8523341879) (lf 765686706262409224) (lf 8523341879) (lf 8523341879)) (node (lf 1712289) (lf 91267250405414) (lf 1712289) (lf 1712289)) (lf 3416479)) (node (node (lf 99517145063557) (lf 1157518571849728008) (lf 99517145063557) (lf 99517145063557)) (node (lf 99135754527527676485877768) (lf 7305604285601620901902) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1974385) (lf 1062960569982271562) (lf 1974385) (lf 1974385)) (lf 8043492070646436053020))) (node (node (node (lf 110510650499205) (lf 9371864816135868874792) (lf 110510650499205) (lf 110510650499205)) (node (lf 25841409253391) (lf 909815645750247450) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436416017) (lf 127551134302228) (lf 5436416017) (lf 5436416017)) (lf 3178761)) (node (node (lf 96217938911371) (lf 7896107283534492270646) (lf 96217938911371) (lf 96217938911371)) (node (lf 8120639541) (lf 141300398456900) (lf 8120639541) (lf 8120639541)) (node (lf 8389369933) (lf 8707745998485074772004) (lf 8389369933) (lf 8389369933)) (lf 3490121)) (node (node (lf 102815008776331) (lf 9150548944137946316878) (lf 102815008776331) (lf 102815008776331)) (node (lf 466993) (lf 7453223270889304653832) (lf 466993) (lf 466993)) (node (lf 909421) (lf 8781541985277836836906) (lf 909421) (lf 909421)) (lf 9371648630159615164432)) (node (node (lf 100066833784966) (lf 725164211797442572) (lf 100066833784966) (lf 100066833784966)) (node (lf 6107537483) (lf 765696601867108372) (lf 6107537483) (lf 6107537483)) (node (lf 9445818463007429755056) (lf 8188231762) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 8043699236229295472668))) (node (node (node (lf 10403045515) (lf 9372062974519473537064) (lf 10403045515) (lf 10403045515)) (node (lf 131403384938639) (lf 1157536165915082788) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158293) (lf 6272640667264605274138) (lf 64327135158293) (lf 64327135158293)) (lf 3473689)) (node (node (lf 82209907429036952849072136) (lf 9372080996614564446262) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 67624193450011) (lf 1157552661139882058) (lf 67624193450011) (lf 67624193450011)) (node (lf 6376054815) (lf 90167872995364) (lf 6376054815) (lf 6376054815)) (lf 3473761)) (node (node (lf 8117414157133615939724) (lf 9372026969911710318676) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105505) (lf 909801897023062024) (lf 2105505) (lf 2105505)) (node (lf 68727060930637) (lf 1044928579823796266) (lf 68727060930637) (lf 68727060930637)) (lf 7527055287578597376016)) (node (node (lf 128105521160359) (lf 1157555955514064908) (lf 128105521160359) (lf 128105521160359)) (node (lf 100344827939109294114947084) (lf 1044925280483049492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 66528306077753) (lf 8043591150937750011934)))) (node (node (node (node (lf 13221568645) (lf 9372080983420424912926) (lf 13221568645) (lf 13221568645)) (node (lf 102266259734699) (lf 1157554856136638478) (lf 102266259734699) (lf 102266259734699)) (node (lf 52232104534031) (lf 93463991631892) (lf 52232104534031) (lf 52232104534031)) (lf 114852675792886373586534460)) (node (node (lf 86321394720901) (lf 8855337970971087274030) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879686289) (lf 141298385190950) (lf 11879686289) (lf 11879686289)) (node (lf 8120901657) (lf 909811792627712026) (lf 8120901657) (lf 8120901657)) (lf 3391789)) (node (node (lf 14429905049) (lf 9372026955618059157562) (lf 14429905049) (lf 14429905049)) (node (lf 12685058221) (lf 141303082827884) (lf 12685058221) (lf 12685058221)) (node (lf 1827033) (lf 765703204037279782) (lf 1827033) (lf 1827033)) (lf 3211639)) (node (node (lf 270353) (lf 141296371245064) (lf 270353) (lf 270353)) (node (lf 113812943986823) (lf 8707745985290935238668) (lf 113812943986823) (lf 113812943986823)) (node (lf 8523735119) (lf 107760327770180) (lf 8523735119) (lf 8523735119)) (lf 6420241640352802766872))) (node (node (node (lf 22541666230281) (lf 7379535391378320605224) (lf 22541666230281) (lf 22541666230281)) (node (lf 130304812884139) (lf 141302814277652) (lf 130304812884139) (lf 130304812884139)) (node (lf 131406606491847) (lf 108859436351508) (lf 131406606491847) (lf 131406606491847)) (lf 2105599)) (node (node (lf 1171471) (lf 9372026949020989390894) (lf 1171471) (lf 1171471)) (node (lf 103366442524836) (lf 141298653626410) (lf 103366442524836) (lf 103366442524836)) (node (lf 104576584825608357357895706) (lf 747687706284572708) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3227973)) (node (node (lf 2080612379) (lf 9298239987019668127816) (lf 2080612379) (lf 2080612379)) (node (lf 12819325111) (lf 74772293779464) (lf 12819325111) (lf 12819325111)) (node (lf 66528037642281) (lf 1062940779712708646) (lf 66528037642281) (lf 66528037642281)) (lf 3539325)) (node (node (lf 98967590576260) (lf 1157533965012746248) (lf 98967590576260) (lf 98967590576260)) (node (lf 128106595147973) (lf 747675611656667150) (lf 128106595147973) (lf 128106595147973)) (node (lf 111225898279995991998988336) (lf 1044946172412493898) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 6420241642551826022428))) (node (node (node (lf 92919001391241) (lf 9150539916047970631720) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318524510375) (lf 1157552657918656538) (lf 97318524510375) (lf 97318524510375)) (node (lf 16174948559) (lf 129750291808276) (lf 16174948559) (lf 16174948559)) (lf 3293453)) (node (node (lf 6420178585566483398790) (lf 9371864823832450269238) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12416639157) (lf 1157536168196784198) (lf 12416639157) (lf 12416639157)) (node (lf 14832853197) (lf 891802891676336164) (lf 14832853197) (lf 14832853197)) (lf 3457357)) (node (node (lf 981871590655615114) (lf 9150566958536455831630) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1564849) (lf 7231889363602151653384) (lf 1564849) (lf 1564849)) (node (lf 1007727) (lf 8707773023381373927466) (lf 1007727) (lf 1007727)) (lf 7526983229984559317008)) (node (node (lf 57727112241189) (lf 1157516373094875148) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416439435) (lf 1044919782924828692) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727329169461) (lf 1071986461874438252) (lf 68727329169461) (lf 68727329169461)) (lf 9298140883638609985564))) (node (node (node (lf 13624369291) (lf 7895990184446622285868) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651726) (lf 1157555957124677668) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 120960776315076) (lf 8781397861293667696666) (lf 120960776315076) (lf 120960776315076)) (lf 3391773)) (node (node (lf 7674638256168252850316) (lf 9371864826031473524794) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103916399583387) (lf 141300801159242) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967070935) (lf 1044925281423130660) (lf 14967070935) (lf 14967070935)) (lf 3178857)) (node (node (lf 52228882915343) (lf 9150566962934502342742) (lf 52228882915343) (lf 52228882915343)) (node (lf 178125984563269) (lf 1044909887320637448) (lf 178125984563269) (lf 178125984563269)) (node (lf 139104396091597) (lf 1062942978333311018) (lf 139104396091597) (lf 139104396091597)) (lf 7896044212248988041232)) (node (node (lf 101716168319113) (lf 88520215658510) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724082829) (lf 90167872618516) (lf 114912724082829) (lf 114912724082829)) (lf 140754200363224) (lf 9297996769550045495326)))) (node (node (node (node (lf 882795696314450053) (lf 7895990182247599030312) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1417261) (lf 88521021014036) (lf 1417261) (lf 1417261)) (node (lf 61029271330831) (lf 93466273333268) (lf 61029271330831) (lf 61029271330831)) (lf 2089087)) (node (node (lf 112710479126669) (lf 7896134300734210031662) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686353) (lf 1157532867782803498) (lf 16174686353) (lf 16174686353)) (node (lf 14564384921) (lf 1071941381092163610) (lf 14564384921) (lf 14564384921)) (lf 3424565)) (node (node (lf 117659959279768) (lf 7896134315027861192776) (lf 117659959279768) (lf 117659959279768)) (node (lf 16980091053) (lf 141303217078382) (lf 16980091053) (lf 16980091053)) (node (lf 1810649) (lf 891803993872318502) (lf 1810649) (lf 1810649)) (lf 3424633)) (node (node (lf 1319057) (lf 10805583994) (lf 1319057) (lf 1319057)) (node (lf 117661167575174) (lf 76974002176012) (lf 117661167575174) (lf 117661167575174)) (node (lf 140203907735727) (lf 1071965570347974726) (lf 140203907735727) (lf 140203907735727)) (lf 9371864807339775852568))) (node (node (node (lf 1188989886728896521) (lf 7600959370658021179432) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 130303739076749) (lf 17247928340) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297806) (lf 1062960569982205972) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3318163)) (node (node (lf 43433863667727) (lf 9371864822732938641460) (lf 43433863667727) (lf 43433863667727)) (node (lf 1515703) (lf 141298653675562) (lf 1515703) (lf 1515703)) (node (lf 999920078253801626) (lf 8560054952304818077732) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162439)) (node (node (lf 6107144219) (lf 9372081006510169096264) (lf 6107144219) (lf 6107144219)) (node (lf 12819292335) (lf 6272586614173472079880) (lf 12819292335) (lf 12819292335)) (node (lf 1621357445551554600) (lf 882798990956462122) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3506559)) (node (node (lf 161631833489447) (lf 1157552656710696968) (lf 161631833489447) (lf 161631833489447)) (node (lf 128107132035269) (lf 8781415869095107444750) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507192107217) (lf 111058862637130) (lf 132507192107217) (lf 132507192107217)) (lf 7895990175650529263644))) (node (node (node (lf 6198790635083801870468) (lf 9150548923247225389096) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 105015105904807) (lf 141297579900954) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027432081) (lf 8188231700) (lf 14027432081) (lf 14027432081)) (lf 3408145)) (node (node (lf 1187857) (lf 9150539923744552026166) (lf 1187857) (lf 1187857)) (node (lf 12416622761) (lf 1157554859894734918) (lf 12416622761) (lf 12416622761)) (node (lf 16980353237) (lf 8781559996377811468324) (lf 16980353237) (lf 16980353237)) (lf 3195219)) (node (node (lf 1286173) (lf 9372026966613175435342) (lf 1286173) (lf 1286173)) (node (lf 1548465) (lf 8560054936911655288840) (lf 1548465) (lf 1548465)) (node (lf 1007659) (lf 909820591405088810) (lf 1007659) (lf 1007659)) (lf 7379454313390888255504)) (node (node (lf 89464347826477860678565896) (lf 1157532865769537548) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119860459298954) (lf 84670314397716) (lf 119860459298954) (lf 119860459298954)) (lf 69827109511223) (lf 9372080982320913285148))) (node (node (node (lf 24740957921293) (lf 9372026947921477763116) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719377) (lf 141298251022372) (lf 3288719377) (lf 3288719377)) (node (lf 14765695172) (lf 8560054946807259938842) (lf 14765695172) (lf 14765695172)) (lf 3408159)) (node (node (lf 679957) (lf 9371873833230728282170) (lf 679957) (lf 679957)) (node (lf 12550758555) (lf 141303216980050) (lf 12550758555) (lf 12550758555)) (node (lf 14967038159) (lf 1062939679932645412) (lf 14967038159) (lf 14967038159)) (lf 3359083)) (node (node (lf 10551960982613844549658) (lf 9372026971011221946454) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 112713432342661) (lf 8781713103371979554824) (lf 112713432342661) (lf 112713432342661)) (node (lf 138554573168844) (lf 93466676592682) (lf 138554573168844) (lf 138554573168844)) (lf 7896125277042280857616)) (node (node (lf 6789194545579406164104) (lf 738678859104550926) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130305886871693) (lf 891803990382395412) (lf 130305886871693) (lf 130305886871693)) (lf 69827377979483) (lf 7600977379558972555294)))) (node (node (node (node (lf 13355786375) (lf 9297942731852075089960) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 93469293232148) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912858300559) (lf 1044942872669356052) (lf 114912858300559) (lf 114912858300559)) (lf 140754603065534)) (node (node (lf 112711552835717) (lf 9371900848231422787630) (lf 112711552835717) (lf 112711552835717)) (node (lf 12483739828) (lf 93463991631905) (lf 12483739828) (lf 12483739828)) (node (lf 16711885001) (lf 8781713113267584204826) (lf 16711885001) (lf 16711885001)) (lf 3408193)) (node (node (lf 10330573028833030774804) (lf 7896161336625625464904) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4228341791) (lf 630578722809937928) (lf 4228341791) (lf 4228341791)) (node (lf 1777873) (lf 909818392381833254) (lf 1777873) (lf 1777873)) (lf 3539321)) (node (node (lf 160532187643941) (lf 141296371138568) (lf 160532187643941) (lf 160532187643941)) (node (lf 57729259987013) (lf 891790796242714638) (lf 57729259987013) (lf 57729259987013)) (node (lf 139654084812974) (lf 1044943973389238342) (lf 139654084812974) (lf 139654084812974)) (lf 9372080980121890029592))) (node (node (node (lf 92919001325703) (lf 8855337967672552390696) (lf 92919001325703) (lf 92919001325703)) (node (lf 8707709976289488486540) (lf 17247977492) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436448841) (lf 129749620506644) (lf 5436448841) (lf 5436448841)) (lf 3482023)) (node (node (lf 96216999387271) (lf 9298122882434240004148) (lf 96216999387271) (lf 96216999387271)) (node (lf 12819292327) (lf 141300398178372) (lf 12819292327) (lf 12819292327)) (node (lf 122060489179290) (lf 765702104525652004) (lf 122060489179290) (lf 122060489179290)) (lf 3293511)) (node (node (lf 50031738740763) (lf 9372062994310682837068) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325167) (lf 693629117190586376) (lf 17114325167) (lf 17114325167)) (node (lf 136355549880488) (lf 7453376411968333201450) (lf 136355549880488) (lf 136355549880488)) (lf 5829873768000938803216)) (node (node (lf 100617059360903) (lf 141296371941384) (lf 100617059360903) (lf 100617059360903)) (node (lf 7969930299079227113608) (lf 909805198242299918) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9445818464107210014928) (lf 1071986461069115474) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 7896044218846057807900))) (node (node (node (lf 9597722763) (lf 9371927866530652176424) (lf 9597722763) (lf 9597722763)) (node (lf 131404458746027) (lf 765702107411333156) (lf 131404458746027) (lf 131404458746027)) (node (lf 1522266157846528083) (lf 7231862351899992031258) (lf 1522266157846528083) (lf 1522266157846528083)) (lf 3522833)) (node (node (lf 26939175854089) (lf 9371909859828724056118) (lf 26939175854089) (lf 26939175854089)) (node (lf 16711622825) (lf 108862456676422) (lf 16711622825) (lf 16711622825)) (node (lf 16980353181) (lf 1044925280483426340) (lf 16980353181) (lf 16980353181)) (lf 3359067)) (node (node (lf 85837127663781805736280076) (lf 9150548947436481200212) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515681) (lf 765686711362863112) (lf 1515681) (lf 1515681)) (node (lf 8389533805) (lf 93466273660970) (lf 8389533805) (lf 8389533805)) (lf 7895981161854204739600)) (node (node (lf 128104447402149) (lf 88520081948684) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 882795691481792532) (lf 42336231399437) (lf 42336231399437)) (lf 1684415537923153974) (lf 8043555122140730982430))) (node (node (node (lf 1206988891270283277) (lf 7896026214343152943150) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 3288670225) (lf 1157532867514368038) (lf 3288670225) (lf 3288670225)) (node (lf 65427317907527) (lf 765696606967513114) (lf 65427317907527) (lf 65427317907527)) (lf 3326245)) (node (node (lf 5704687637) (lf 9150548933142830039098) (lf 5704687637) (lf 5704687637)) (node (lf 8389107765) (lf 17247977554) (lf 8389107765) (lf 8389107765)) (node (lf 14966972575) (lf 1071946879455838244) (lf 14966972575) (lf 14966972575)) (lf 3441009)) (node (node (lf 14966579355) (lf 9150666044325327929434) (lf 14966579355) (lf 14966579355)) (node (lf 112163609419908) (lf 76974001389580) (lf 112163609419908) (lf 112163609419908)) (node (lf 1135039063399170220) (lf 1044942872669470788) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 9372026932528314974224)) (node (node (lf 8560118009301034123400) (lf 1157518572252381198) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130306960629901) (lf 1062940778772611092) (lf 130306960629901) (lf 130306960629901)) (lf 68727731871803) (lf 8043735266125826129950))))) (node (node (node (node (node (lf 9262121092) (lf 9371927861033094037534) (lf 9262121092) (lf 9262121092)) (node (lf 96218878664843) (lf 88520216166414) (lf 96218878664843) (lf 96218878664843)) (node (lf 1695823) (lf 882798990016725012) (lf 1695823) (lf 1695823)) (lf 68727732084845)) (node (node (lf 95118293049483) (lf 8855274920576303972398) (lf 95118293049483) (lf 95118293049483)) (node (lf 11879702673) (lf 1157552658723962918) (lf 11879702673) (lf 11879702673)) (node (lf 8120901717) (lf 8560181047596826542106) (lf 8120901717) (lf 8120901717)) (lf 3506473)) (node (node (lf 12282224793) (lf 9298140900131284402234) (lf 12282224793) (lf 12282224793)) (node (lf 12685107373) (lf 141302814425192) (lf 12685107373) (lf 12685107373)) (node (lf 729169) (lf 765703201621360678) (lf 729169) (lf 729169)) (lf 3277173)) (node (node (lf 270367) (lf 9372063014101892137072) (lf 270367) (lf 270367)) (node (lf 179226167279687) (lf 8707556834106585333772) (lf 179226167279687) (lf 179226167279687)) (node (lf 69826572574799) (lf 1062957271984472132) (lf 69826572574799) (lf 69826572574799)) (lf 8043492068447412797464))) (node (node (node (lf 1630343) (lf 8855256902879259574312) (lf 1630343) (lf 1630343)) (node (lf 103915460059301) (lf 141300800765972) (lf 103915460059301) (lf 103915460059301)) (node (lf 131406606491851) (lf 1044943972181000212) (lf 131406606491851) (lf 131406606491851)) (lf 1056893)) (node (node (lf 7527046286980976582794) (lf 8855419035764380090414) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 93091568025198314593222676) (lf 1157554858015686698) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 50033349713947) (lf 6272640672762163413028) (lf 50033349713947) (lf 50033349713947)) (lf 3547567)) (node (node (lf 14564139161) (lf 9150548940839411433544) (lf 14564139161) (lf 14564139161)) (node (lf 4228243487) (lf 882780298318872584) (lf 4228243487) (lf 4228243487)) (node (lf 9445732885817342951584) (lf 91267653058598) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3441021)) (node (node (lf 98967590600869) (lf 882794046778015752) (lf 98967590600869) (lf 98967590600869)) (node (lf 99135754527527676485861384) (lf 738668409717555214) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129856946281) (lf 1071967769371230282) (lf 62129856946281) (lf 62129856946281)) (lf 9371657643955939688476))) (node (node (node (lf 92919001325701) (lf 7896134297435675148328) (lf 92919001325701) (lf 92919001325701)) (node (lf 61026049810471) (lf 1157536165243994138) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583965201) (lf 127551268519956) (lf 7583965201) (lf 7583965201)) (lf 3211529)) (node (node (lf 113811198697611) (lf 8855337975369133785142) (lf 113811198697611) (lf 113811198697611)) (node (lf 3825541145) (lf 141300398473284) (lf 3825541145) (lf 3825541145)) (node (lf 6241755165) (lf 8781532974780047196196) (lf 6241755165) (lf 6241755165)) (lf 3539273)) (node (node (lf 120407194820747) (lf 9298122896727891165262) (lf 120407194820747) (lf 120407194820747)) (node (lf 96718788214909369626001440) (lf 747672310437429256) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1007725) (lf 891806192895574058) (lf 1007725) (lf 1007725)) (lf 6346391609265000529936)) (node (node (lf 100067236438150) (lf 738678858970333196) (lf 100067236438150) (lf 100067236438150)) (node (lf 120410416455883) (lf 882790193923571732) (lf 120410416455883) (lf 120410416455883)) (node (lf 68727597867093) (lf 8188248146) (lf 68727597867093) (lf 68727597867093)) (lf 9371864809538799108124))) (node (node (node (lf 11476787339) (lf 9372080988917983051816) (lf 11476787339) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 90170758676516) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 64327672045637) (lf 7231871359099246788634) (lf 64327672045637) (lf 64327672045637)) (lf 3490073)) (node (node (lf 82209907429036952849055752) (lf 8855337977568157040698) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 67623924883483) (lf 1157555959674814538) (lf 67623924883483) (lf 67623924883483)) (node (lf 8523604047) (lf 90168141430820) (lf 8523604047) (lf 8523604047)) (lf 3490145)) (node (node (lf 990895282853224588) (lf 9372062998708729348180) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 9445588753034933305504) (lf 8707773004689676255240) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 68727060930605) (lf 1044928579958013994) (lf 68727060930605) (lf 68727060930605)) (lf 7895990169053459496976)) (node (node (lf 128104447402121) (lf 141296640360460) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114897932) (lf 1062939679260966932) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 113643749955258445950812216) (lf 8043600158137004769310)))) (node (node (node (node (lf 11074117765) (lf 7379481348182792060968) (lf 11074117765) (lf 11074117765)) (node (lf 95669055742090) (lf 1157555955648282638) (lf 95669055742090) (lf 95669055742090)) (node (lf 61028197556239) (lf 1044928579017981972) (lf 61028197556239) (lf 61028197556239)) (lf 139104127525053)) (node (node (lf 95117487743109) (lf 9150485876150976970798) (lf 95117487743109) (lf 95117487743109)) (node (lf 16174686381) (lf 141298385207334) (lf 16174686381) (lf 16174686381)) (node (lf 14564384981) (lf 909811795312066586) (lf 14564384981) (lf 14564384981)) (lf 3457325)) (node (node (lf 14429905031) (lf 9298276008120105762874) (lf 14429905031) (lf 14429905031)) (node (lf 12685058205) (lf 141303082860652) (lf 12685058205) (lf 12685058205)) (node (lf 1827025) (lf 882796791933206566) (lf 1827025) (lf 1827025)) (lf 3252619)) (node (node (lf 1319071) (lf 88520082333708) (lf 1319071) (lf 1319071)) (node (lf 118210990497927) (lf 882782500966400012) (lf 118210990497927) (lf 118210990497927)) (node (lf 8523735087) (lf 8781560015069509140550) (lf 8523735087) (lf 8523735087)) (lf 7895981166252251250712))) (node (node (node (lf 40133852274697) (lf 7822257249148155150376) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739125901) (lf 129753177489428) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405532684431) (lf 108859839004692) (lf 131405532684431) (lf 131405532684431)) (lf 2105597)) (node (node (lf 25840603766799) (lf 9372062977818008420398) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 93469293854762) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 7231889378995314442276) (lf 121510733373595) (lf 121510733373595)) (lf 3260741)) (node (node (lf 32437673631771) (lf 9372026963314640552008) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325103) (lf 1044909887320129544) (lf 12819325103) (lf 12819325103)) (node (lf 62129453998121) (lf 1071947978967466022) (lf 62129453998121) (lf 62129453998121)) (lf 3383707)) (node (node (lf 1368103) (lf 909815644542287880) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 7231889366900686536718) (lf 110514274869385) (lf 110514274869385)) (node (lf 111225898279995991730552880) (lf 8781713139655863271498) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 9371720694350722990108))) (node (node (node (lf 110511187435657) (lf 9298113868637915480104) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318524510351) (lf 1062938033081122842) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448465) (lf 129750560243732) (lf 14027448465) (lf 14027448465)) (lf 3211535)) (node (node (lf 7600770206283894702214) (lf 7896134305132256542774) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12416639145) (lf 141300532396102) (lf 12416639145) (lf 12416639145)) (node (lf 16980353243) (lf 891802893958037540) (lf 16980353243) (lf 16980353243)) (lf 3490125)) (node (node (lf 981886983952629915) (lf 9298140911126400680014) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564833) (lf 7305676339897124077576) (lf 1564833) (lf 1564833)) (node (lf 909387) (lf 8781559999676346351658) (lf 909387) (lf 909387)) (lf 7895918111459421437968)) (node (node (lf 57727112241161) (lf 765700456734605324) (lf 57727112241161) (lf 57727112241161)) (node (lf 119860593524939) (lf 1062934181702746132) (lf 119860593524939) (lf 119860593524939)) (node (lf 1675405039931916340) (lf 129750560309356) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 9371927859933582409756))) (node (node (node (lf 13624500363) (lf 9371765739143089799212) (lf 13624500363) (lf 13624500363)) (node (lf 8781505959783715618958) (lf 141298250973220) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 120960776315076) (lf 747682208726433818) (lf 120960776315076) (lf 120960776315076)) (lf 3440925)) (node (node (lf 7674638256168252850312) (lf 7896134307331279798330) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819325099) (lf 141302814277714) (lf 12819325099) (lf 12819325099)) (node (lf 14967070927) (lf 1044925281691566116) (lf 14967070927) (lf 14967070927)) (lf 3211625)) (node (node (lf 52231030431771) (lf 9298140915524447191126) (lf 52231030431771) (lf 52231030431771)) (node (lf 178126521434181) (lf 1062924286098554888) (lf 178126521434181) (lf 178126521434181)) (node (lf 139104396091565) (lf 1062942978467528746) (lf 139104396091565) (lf 139104396091565)) (lf 8043618164838932889616)) (node (node (lf 128105521160357) (lf 141296773791758) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886871749) (lf 90168141053972) (lf 130305886871749) (lf 130305886871749)) (lf 140754200232120) (lf 9371783745845017919518)))) (node (node (node (node (lf 9597689991) (lf 8043564134837543878696) (lf 9597689991) (lf 9597689991)) (node (lf 24741897609229) (lf 91270269943828) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465358) (lf 93466407550996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 69827243729007)) (node (node (lf 112711552868493) (lf 8043708253324154880046) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550856885) (lf 891806195512819754) (lf 12550856885) (lf 12550856885)) (node (lf 14564368585) (lf 84670583291930) (lf 14564368585) (lf 14564368585)) (lf 3473717)) (node (node (lf 117659959230598) (lf 8855365006862502707272) (lf 117659959230598) (lf 117659959230598)) (node (lf 16980091037) (lf 17247977588) (lf 16980091037) (lf 16980091037)) (node (lf 1810641) (lf 909818389697478694) (lf 1810641) (lf 1810641)) (lf 3449251)) (node (node (lf 1351717) (lf 1157502079175065608) (lf 1351717) (lf 1351717)) (node (lf 117661570228358) (lf 693632409685622798) (lf 117661570228358) (lf 117661570228358)) (node (lf 132507191861423) (lf 108859436449862) (lf 132507191861423) (lf 132507191861423)) (lf 7896134288639582126104))) (node (node (node (lf 1188989886728962057) (lf 7822320299542938452008) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 6936768500368374268044) (lf 10805493780) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8781650092566125265038) (lf 1071967769371164692) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3350935)) (node (node (lf 1216014783430656015) (lf 7822347327737772490804) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416639143) (lf 1157533969039278148) (lf 12416639143) (lf 12416639143)) (node (lf 122060556427418) (lf 8707628904894762926116) (lf 122060556427418) (lf 122060556427418)) (lf 3211591)) (node (node (lf 50031738724379) (lf 9371900864724097204300) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292319) (lf 7231817306008113594376) (lf 12819292319) (lf 12819292319)) (node (lf 1621361843598065704) (lf 8560172049193664806954) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3539327)) (node (node (lf 161631833538599) (lf 1157554855733985288) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107668906181) (lf 765690010166181902) (lf 128107668906181) (lf 128107668906181)) (node (lf 132507192107185) (lf 111058862653514) (lf 132507192107185) (lf 132507192107185)) (lf 8855220867485170778140))) (node (node (node (lf 7379382255801213173892) (lf 9371909852132142661672) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 96218744414351) (lf 88521021800474) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174948553) (lf 8188248084) (lf 16174948553) (lf 16174948553)) (lf 3440913)) (node (node (lf 9346855575561) (lf 9371900852629469298742) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416622745) (lf 1157555959406379078) (lf 12416622745) (lf 12416622745)) (node (lf 14832803997) (lf 909817292467552292) (lf 14832803997) (lf 14832803997)) (lf 3277139)) (node (node (lf 15944730714125) (lf 9372062995410194464846) (lf 15944730714125) (lf 15944730714125)) (node (lf 1548449) (lf 8707628889501600137224) (lf 1548449) (lf 1548449)) (node (lf 614443) (lf 1044928579018309674) (lf 614443) (lf 614443)) (lf 9150341744470226436112)) (node (node (lf 97318121824421) (lf 891801246301208588) (lf 97318121824421) (lf 97318121824421)) (node (lf 119860593516682) (lf 84670582833172) (lf 119860593516682) (lf 119860593516682)) (lf 66528440148023) (lf 7379454321087469649950))) (node (node (node (lf 42333143965709) (lf 9372080991117006307372) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703087) (lf 765703206922960934) (lf 7583703087) (lf 7583703087)) (node (lf 120960776315076) (lf 8707628899397204787226) (lf 120960776315076) (lf 120960776315076)) (lf 3178789)) (node (node (lf 679963) (lf 9150539925943575281722) (lf 679963) (lf 679963)) (node (lf 855787295844155546) (lf 17247928402) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 17114587351) (lf 1062939680201080868) (lf 17114587351) (lf 17114587351)) (lf 3285391)) (node (node (lf 10551960982613844549646) (lf 9298276023513268551766) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 117111478853765) (lf 1062924287038291976) (lf 117111478853765) (lf 117111478853765)) (node (lf 138554573168812) (lf 93466676609066) (lf 138554573168812) (lf 138554573168812)) (lf 9371864802941729341456)) (node (node (lf 8560118009301034123428) (lf 747686058359308302) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130306155323589) (lf 909818389160312852) (lf 130306155323589) (lf 130306155323589)) (lf 69827377979451) (lf 8043699237328807100446)))) (node (node (node (node (lf 1171591) (lf 9371729708147047514152) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651596) (lf 141298653020180) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 131405666967751) (lf 1062957271447273492) (lf 131405666967751) (lf 131405666967751)) (lf 140754602934462)) (node (node (lf 112711552966797) (lf 8043744282121173909550) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 93469293559850) (lf 1482805) (lf 1482805)) (node (lf 14564270233) (lf 1062934182642941978) (lf 14564270233) (lf 14564270233)) (lf 3440961)) (node (node (lf 10330573028833030774792) (lf 8855392028460266979400) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8523341883) (lf 693629111150739464) (lf 8523341883) (lf 8523341883)) (node (lf 2105561) (lf 1044926379995054118) (lf 2105561) (lf 2105561)) (lf 3187075)) (node (node (lf 160532187676709) (lf 747686057956655112) (lf 160532187676709) (lf 160532187676709)) (node (lf 40136939708425) (lf 78073513017358) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957436039342) (lf 1062958371898753094) (lf 131957436039342) (lf 131957436039342)) (lf 6346391615862070296604))) (node (node (node (lf 110512261111943) (lf 9150485872852442087464) (lf 110512261111943) (lf 110512261111943)) (node (lf 8707709974640019669132) (lf 1157516374034399258) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7583965261) (lf 130849266352148) (lf 7583965261) (lf 7583965261)) (lf 3514795)) (node (node (lf 113809185431687) (lf 9372026952319524274228) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825655861) (lf 1157552660737228868) (lf 3825655861) (lf 3825655861)) (node (lf 8389369947) (lf 765702104794087460) (lf 8389369947) (lf 8389369947)) (lf 3342663)) (node (node (lf 6107389979) (lf 9372081008709192351820) (lf 6107389979) (lf 6107389979)) (node (lf 17114325151) (lf 693629117324804104) (lf 17114325151) (lf 17114325151)) (node (lf 131957033337000) (lf 891806190211219498) (lf 131957033337000) (lf 131957033337000)) (lf 6420169578360718196752)) (node (node (lf 819750800968704134) (lf 88519813840904) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8560262142083443769480) (lf 78073513525262) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9445818464107210014896) (lf 129750157590610) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 8043618171436002656284))) (node (node (node (lf 10403029131) (lf 9298239969427482083368) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971407) (lf 1157518573728776228) (lf 131403384971407) (lf 131403384971407)) (node (lf 1744981) (lf 738675006787321882) (lf 1744981) (lf 1744981)) (lf 3391763)) (node (node (lf 82208726765350394861289480) (lf 9150666024534118629430) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16711622809) (lf 141300532723782) (lf 16711622809) (lf 16711622809)) (node (lf 6376087639) (lf 1062939679261343780) (lf 6376087639) (lf 6376087639)) (lf 3318163)) (node (node (lf 85837127663781805736230924) (lf 9298122900026426048596) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105529) (lf 765686711631298568) (lf 2105529) (lf 2105529)) (node (lf 8389501005) (lf 93466407878698) (lf 8389501005) (lf 8389501005)) (lf 9371720687753653223440)) (node (node (lf 97318121824393) (lf 141296640081932) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928551661581) (lf 891802890870751252) (lf 59928551661581) (lf 59928551661581)) (lf 1684412239320891446) (lf 7379481342685233922078))) (node (node (node (lf 1207006484530069517) (lf 9150404811357684154414) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 7583703081) (lf 1157533967026012198) (lf 7583703081) (lf 7583703081)) (node (lf 14564384967) (lf 765696607235948570) (lf 14564384967) (lf 14564384967)) (lf 3162407)) (node (node (lf 29139004497941) (lf 9298122885732774887482) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009373) (lf 1157554862176436328) (lf 4094009373) (lf 4094009373)) (node (lf 17114587295) (lf 90167873273892) (lf 17114587295) (lf 17114587295)) (lf 3457393)) (node (node (lf 122606218076303) (lf 9372026973210245202010) (lf 122606218076303) (lf 122606218076303)) (node (lf 116561655931012) (lf 6051225687487578062860) (lf 116561655931012) (lf 116561655931012)) (node (lf 1957999) (lf 1062957271447388228) (lf 1957999) (lf 1957999)) (lf 9372062961325334003728)) (node (node (lf 8560118009301034107016) (lf 882794047180668942) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8707854109071898132676) (lf 1071947978161569812) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8523833435) (lf 8043744273325080887326))))))
set_option maxRecDepth 524288 in
private def p23648 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfc028804b0f221dac0c5848d088e39dc4668eb31d6b18b431988e10c5e23942b283450a320d941b1835913c601dc03c87bb10de059472f823c9cef18b431988e10c62238c2d5852d105601443b580530f223a9c75183450a46146475a8e7708093ade03680069d6b18b431988e1088e18c4471848d03163ace0398eb181ce3abe32b863b1d3f198c08f45ab9d0e16ac74f8e9c9d0f18b431888e30a3e0d941af82cb1d4e3a1a752c08b000d16ae316863111c6235c31788e50b8e26ec316863111c6235c243862f11ca171c31185eb0e2a18ec32b863311c216ac2b288cd0ace21bc1a285230a323a8c74d840507722c0a74dc073012e1dac0c68e9a8b570d14316863111c618cc470862f11ca188c4db8aff07660ee475185ab0dfa18ec38a8ea71d4a235c2e384870bd53ab61c38eab86de3aa635486b49d4f0b24165882b00a61e42752c345136e2bfc1dc8e9c8b570d14316863311c2188c29185190a2216c42d5843f0872111c2bf88cd11a61dac20280e9086d3a8e13f8281105601443b54ea18a3e0d941af81289d3f0d14316863311c218bc4728373119a15944db83b915fd3a7628f851908ed3a6e22380e6868b18b431888e30c6618bc28f85190aea0d14243848911ae232c74cc37308dd3a5e2558ae09d2b198408e4e938502111c2d84e9185fa18321a2c6330c5e15d42bb862d0a320d941ac8e8f068a39ce3dd809f02cd0d16739855b0c5a18c4471863311c218bc47286230a3e0d941af84c9060618347468723068a0b24165863910561e4437d81290b62014c22188ca9d1f18b431888e30c5e239428f85190b8e11c446b4e8d860613242f5860d0e263a2e39287229d133a143b5802d1d0f04a43c84e858a460d941b1809701e13a0e1b886b31d0338040cf4e7f9c2206d273ec67b0cfb1b7c35846378cfa18dc1b84e7b8a762c0a73cc5ad015a15fc1364e738c5a18cc470863111c614ac465862f0aee15d473983fb1cef0dcc317862d11ca18c447188d70b8e2842739c62d0c66238431888e30a5a20ac1af83591ce606841564e7582ce1eea739c62d0c62238c31788e51166172457b851f0a3211b456288d71ce3118c51a4e6f834207da736c03f0096001a735c0651bc939a651c85e31459399e09b85fd14b1399646984e90fd1398e55389e3042e29aa72ec6330c5e15da508c62d06b214641b281670f76279c51a815714a6284451a862d06b214641b281670f76396c07d87909cb7147c1b2835f003204a2508c62d0a320d941af8359146a059c3dd8a11000e39741568e5b1cc30bd414e4e5d8c5a147c1b2835f1bde002c46b812902021e4272dcaad13ce18b41b183591cba29ba508c9e70c5a148c1b2836306b22844035806501da396c0e2876b03b601d411b886e9cbf01ac0034e5d846e085c4374a11951a18b41b1835100d601945568a1104ce09144404e5b942218b4291836506c626ec07780d70ed5396656f84091629395e03281529cab05e40a64e538c6618b42cd4e5180be001a727c5230a3e004400483c08c8b1c7c3224e098d0a38241c34e4d804e0e5a725c065000d3926150819e9c8f18cc3178574828b0cc40a281829c8b0a2c0d081f489bf18a424284df0a1138fe2288e3e9c5f14443168e2e9c870d4428881829c830a0c11e4e3f86e60ef271ec49708e11fc622584ef1c721fc429383c713ab125c1c045c58c66115c2e249d393a627541b34e3b8c66171271cc4cb099a0e0271bc3c7086538ce34e83468fe3112c71985268fbf1fc405980b10fbd1fc63f880af111538d60e381f49c670eac2194e31871a001a717c59d086d38b632086ea8dcf1c94346463f8c7e1b9c2844e2b8a1a10ca714c4c50ad608841f386910d9f1ba43674e278e4a1a4a712c1fd00520efa4e4c28b061a06844e3c9c9138e0d9a539c28b061a068411b469594e629d41b3466f82be0a9c33787170d29388e186828b06cd29e650b8a1906cd29de53b8a7906cd38860148006943f287450f83668ca31c3c3284e1f8e4a19b270ec3470dfe1c043504e1b8e4a1bea1c8c3ad072127f6123824b13f9386629185190032001c0068009080920ce1b183590026004412048318c5e18b470c85fb0c0218144c1482d8c6618c4419882d0a5620c270cc62f0c5a385e70b8909122317e44884e178bfe17cc4834e039c060e1270ac6df0d79384e15781189c2319dc33f4df380ba37ca4b9c6330c6225ca31bc6370d65383e003800b046d383631b86849c171a141c48e098c6e1afa327c7210c9d381e00581a89c0b18cc318853b0a7a0e640e483850366380e35e86df0d05237e31986310a5e14c446f49738a5e14c44b94a5194a203dc57a4e018c6e19f26ffc6330c5e23e26fec6330c5e0d8c1ac806300220fc42ba823901511b4e35486d29bf318cc3178df89bf7006400346d78dee1b5a6fcc22b0aed37de1d6853a91f30fbc2ba48f78c6218bc47b85c911f137d60e6819c9be700440034df1820628d26f7c51f0a32004c23b46778e3e19da01dc03b01dd37b62ec88ae92af175c4ab4deb94de07345814de980ba008c00346a98e3e1aa26f3c1c90365379600f80069bc701746f0c017000d377e02e80068d6f1c8435b4ddd92a216244a54ddb8e421a026ecc6330c5a09642ce4dd7954a091c5804dd5888609fc29785ae9ba70d8c1af81b903ed) (ReplayFast.packedGroup 6 0x159c4f1807511c106963168631127a18cc49d855d0a56244c296884511c61ddc723862f127e14641b283590b9222d40d081a510e2055447048e38a460d941b1805101e123860b387c691af18c4466c6330a791576466862d0c6218cc28c836506b2059c3e3853d0c5a157445a88cd1c8e18bc49f86331276148c1b28363034206940f8887101e205543bb48d38c6618c40ee853c8abb391c318862d127a18bc49f85c9161618b4317893f0c66157449d48cd9c8e18b4317893f15fe2c0c465c607160d22ce010800691030db473e819a90df18c4316893d0c5e24fc1af83590b9220ae15688b48f7719b439286608f2318f437f476b82521e52361c62d0c5e24fc28c851106b20d4417b84b911da17f449c46c186c60d641208061047105560aa82150ace01d405589e28b5718cc3188b0314de07c42a14345935a26a41ce89b4807300e400340c1802600340ff40bd86c60d7c0fb81fd0016378201ec6330c6218bc31686230a3e146447288e111c602f44658443091214ac01e80c110de09ec2b385b10dfa18ec36083450f760e9a1a2c34500e618b42d58791017a232c291836506c600ac01780f10ed50d16316863311c202f446584430c62238c295862f11ca030443785670c4609ec2d886fb0c721a341a28b0b0b9222cc180835f06b208840cb82ac818318b431988e10c62238c05e88cb0a560d1431788e506be0d6406085c911661b0c466856515fe0ab43f4c6330c6206842a147bb86d211da361c62d0c62238c2d587910596062c05e88cb091218cc47087bb0d86025c3b582811d5e3a6a361c7bb0c5a18c4471862f11ca03042e488b30b561e44165863311c202f4465852b0912110c1a285230a320d8c1ac840504820da40cb81a1074e20ac363827f03aa190434440c18c5a18c447185ab0f220b2c31988e1017a232c295848908860d1431788e50c46148c28c8b0b0bd6159438c88cd0c7a1b0c3dd83a701820da420247bb8c5a16ac3c880bd119600ac0178e850ed516ae316863311c218bc47283451d1e2c2c2b288cd0b5600f428f851908ee396c4198007011628422d5c03d0c5a18cc470863111c602f4465852b068a18bc472851f0a320d941af835910de159c57f8b0b0b9222cc23b82ad02520034260c1f103510306039862d0c66238431888e3017a232c29584890886188c16585eb0e2a18ec060818b0cae1eec049876b0502039a060c0730c5a18cc470863111c602f4465852b091218bc47286231d1a39cc2b2876b012e233204fce5b000d00f6316863311c218c447180bd119614ac1a2862f11ca00f41bf883310de0e3c2b38afe807b18b446b80bd071e146429183450c5a18bc472863311c202f446580c1119a101403983ff00c618c4471852b06c60d7c57f856710de025c04e809f0ed61eec73b82c905960b144158791116606840ff803d000d0e3e31986310a7503062b2836b158102f61a2862d0c62238c31988e10c5e239426088cd0aca02f446b85c7161502f6316863311c21304466843f0c5e23942b284c50b5600ac31185230a3e14641b283591d3a0da406083bf0a520e3c05e876b050216c437d86390d960f9c03980771ce902f6316863311c218bc47284c1119a15942d5802b068a148c1b2836301de02f405f888111a616842c58b08871f148c2d5802b0a3e03041df85291d3a0ddc1b4862d0c66238426088cd087e18bc4728565098a188c1b283631d0e01cc1f386cb0c721bec2d882810ed637cc07740c19d3a0ddc1b483450c5a18cc470862f11ca13044668565132610fc26285ab005618c4471862306c60d7c1a883ad004e2bfc296882b03fe07f40e38e8700e61fa41f3838f0d9618e432a86e10df61424060876b014a0a0407182291cf10306316852306ca0d8c07780c301823992743c62d098223342d5802b0a460d941b180f11d6a1daa3f4c0270c5a18cc470862f11ca130446685650b5600ac1a2852306ca0d8c02f805d1c8603bc50687e90ed602c446988dd87160462260c5ab005618cc31885230a3e130446e83730a7a0f0246ec62d0c662384260882b0b5600ac31788e50a3e0d941af88dd0ace3a244374e45804e001a46ec62f0c5a239431888e311ae171c1a28b0a898313041a28b0b0c5a18c4471862f11ca147c28c85c71d32235a260c5ab00560d14316863111c618cc470862f11ca148c28f851906be159c743886f1d0a1dac26083ff080a0f041de806300e6027404f85290f760e3c73985c911663884722438f8c5a18c4471848511ba0e3c0034e738c5e18b44728303099218cc47084470502063431888e30c460d947394e778c5e18b44728303099218cc47084470502063431888e30c460d942e384871ce717ac38987150c7218ec33686570dc605740718509025605b40568e430fd11306316863311c218bc472856710de3a1c2d5802b0c62238c311851f0a320d941af835906d20dcc46b85c7090e130473b85290bd61c4c31c86db08d604a43c881011ce539de317862d11ca0dcc46b863111c6171c1ba863311c216ac015856710de0d14291851f06c60d7c1ac83bf03fa00a40e38b030b4e2c4412c8ea5047916ae1a2862d0c62238c31988e10c5e23941b1835f0b5614a4296882b1cee26dc0ff856710de068445985c9137539de316863311c218c447185ab0a5a20ac7518ea700a6)) (q (ReplayFast.packedGroup 6 0x171c238896490e3147c1b2835f001204a217ec51906ca0d6417e486f8c6618b4291851906ca0d8c1ac8401079601a403683c912fe03b40b28e4312aa1df43e9880b016204c44f948458dd2199a421c39d158e11ec55e482b8f8e20ac1ce8dd7150d20ae53f8a99048e2b5a3fcc24713491f1e54a8ac3048e29f23ddc9bb073e2b123cac069116500c629780308d270c0c0af45658b923a421a2c565068a2adc1d08abe8d1b18cc316868d0a561a4a346c6330c5a1a3449745a78a5a169a371c6630e2e1b8a3bbc63d0cb11dae03780068e3b04843dd815e8e1b1c84386471583b606aa041c083000d15961a283a30ac9190656a8af308f62c322aec6330c5e18b42ae8641131115ae1b18359048215742b546c380de08f2360c063000d1ac673e836e8d2714c4430468d8a5a210a018c03113691a2e01383bc8cdf18bc3168631131618cc4c485230a3e0f0449a852b005e26d2320c56910ed15ae317862d0c662624291836506c60d6407882410f0221dc03c856913c51576319862d0ab915961cf8ad2806718cc31885430c5a261c3cd8861125e14c401989b48abb15942b58874812718cc31885230a3e0ef429d408d8126391c3168633127618bc49f855d0ace21c4360808d0c6224f428f851906be0d64156809f08e222d43ca89370c6b17246f84609804a001a2aece47012621bc58542a387720df2105ce7d03390696319863103ce14f20aac08d0126391c316862f127e18cc49d851906ca0d8c1ac824110e2159c73181a50eee05543e3816500d6001c00c808d0126391c319862d127618bc49f835906c6090443885671cc614641b281a50eee05543e3816500d6001c4f18a6b06be26dc06b8a0d004207d454481cb108906960498e470c6618b449d862f127e0d641b1824110e2159c731808d0a460d9407880ed00ce3782046c1a50126391c316862f127e18cc49d86310a320d941b18359011a082c12088710ace278c4db81670f8e01d43bb8043008a150a105c08d034a14a40498e470c6218b449e862f127e18cc49d86230a3e0d941af8073001221bc4db898d0252159c3ca8871091a0b2c04785eb0eee1c74140844701ce0506320865c811b024c723862d0c5e24fc319893b0a3e0d941af835900560504094879504161ddc047808d10e21f1c2b38a3101fe20aa105c6310c5a24f41b2835f0056147c0a081290f2a0b2c246801100e606942ae85291c8e18bc49f863312760a04223802f041621c404c87c7054622d42e480ff14690a8e1ac809306be0ab2105c6230ace0a8c2d88ac10dfa0db431d86b10e2a18d42f5867b0b9206720a0c02b06be0d8c049862d0aba21140fa80030002391c317893f0c6624ec291851906ca0d6412080f110e21ddc2b38e6313c601d406b87c7141a059412b820b028203322aec631039223340d2c0931c8e18c4316893d0c6624ec1b18359034a09042ae88450a5a18247278009011e244c4da80310eed1826318862d127a18cc49d855d108a14b40498a691c8e06943608007004a2a1c0e580191369169e01689b48abb024c72381a50d820d641b1824106be07fc0fb801b054f002400341a58126391c3168631127a18bc49f8633127614641b2836306be0d64438856715fe14ac2968913108a23940ff802b00a2012c3bb81550f8e06947318e5f02c90696319862d12761ddc2238e470c5e24fc438856713260c0413d80930c4601cc052886f01ce0184031805f0caa1b0c31c87230c11024e318862d127a18cc49d8093108a14b4723862f127e069415388cb15fd0a9e3188633012614f20d2c6310c5a24f4319893b01262114296853d1605024e0d28073032e18b4318893d0c5e24fc319893b0c46024c48984430a560a8c43881a1116a172473d42a384f6159c18082210b62386c3464093834a01cc0cb862d0c5e24fc319893b012600ac0288777031a0a0422380e70caa18e434682a3116a0684438856706020882151c62d0126014c3ca80510eee18c449e862f127e17241514093834a003c3168631127a18bc49f85230a320d941b183590126172445a81a1054e058c02f80a5000e007c07742a78a460d941b180ab015201740774093834a003c03981970c6218b449e862f127e148c28f836506c60d7c153877701de017404987c70152132418181a1116a0b142ae80ff0ed515760c4866e8127148c1b1836501de02b40d28073032e391c316862f127e18cc49d86230a320d64049887104f6159c180899304421a2c34786430c7a19cc39481630c1a04ac280817302f21fe2153c1a5001e14641b2835901aa0a9c0d080ab014a0bf602f8162854f18b428f836506be22d43b582a38c6218b449e82c50c5e24fc17e81a5001e065c28c836506b2123415380ff0f8e058c02f855d0c721a4c151455d8c6218b449e82c50c461c4c2f5852911ca001a153c6310c5a24f424682c50c5e24fc17e818d032e0a9c34986391d2906960cb8e470c6218b449e862f127e18cc49d851f0a320d941b1835f06b21574294852b0a5a244c42288e30eee06940c688e1047a068445a82fd02ce1f1c47681fd02521e546ec80ff1466169c51848ed858a00ac0298795091a03fc09082a71c4e1982472c5230a3e0d8c1af803f1c4923863168631127a18cc49d855d0a56244c296884511c61ddc723862f127e14641b2835910e2) (q (ReplayFast.packedGroup 6 0x37c078877d0d9618bc4c484c90a3e14641af8033025211dc3cd836906e6023403b844102120f9a083c6330c5a012431c80db12ca1c8c336862f13120c0c26486230c1a156c08380d9006504262ae8997034200b443040338c5a18cc1b2835f0a3e04a43cd80ff117e148c1b180df01e21df4497803301ba068403a8874820f18b4319852306c60d9406f80f10efa18bc4c484c903121464349807702aa10141b980e1925e18b4319852306c60d9406f80f10efa147c1af8129133a00bc3cd40db8c5a18cc291836306ca037c078877d0e461b6c336862f13120c0c26481890c62261c31185190b8e121c306855b01b61a4c235807706d210140aa40db8c6618b428f836506be040406d40dd8c5a18cc291836306ca037c078877d0a3e0d7c4cb802f01b704a43cd40d98c5a18cc291836306ca037c078877d009218e4365866d0c5e262418184c9031214642888e9d06d20dcc0468077088205741f1812b078627ac25c84aa809318bc316863313120c0c0c480df0c62261c291851f0a320d941b18661009222fc06c879b091a0b2c08f811d0056040407889650efa00b40178861125e036c0cb81a110ea01d423b827906d20dcc04684411c51036e1af83590559036638980df0c5a18c431989870c46148c1b2836301b225d424280dd0efa03c42f3804d009e21842a182c913c228b42f4815701b5037631686310c66261c06c8975009222fc06e81070592038443041078c5a18cc02488bf01b225d434e81890c5e18b431989890606188c06e83470dc2147c1b2835f06b204a4070810700160ab2083ce5b06ca0d7c28f812901aa0164003862d0c6218cc4c384850c5e2624264818901be188c2918511020e202c27283270a1222b4220843b02aa255443780c707920ebc21941078c6618b42888365020e00f418c8321121a22b4062814481c30d941af851f025200ac72d862d0c6218cc4c384850dc219543178989099206243118053008e24bc222850909be0394272897f015a202c7218147000d037606f86330c5a147c1b2835f04fa09e413a886110ea22b453982070252011c04f40d98c5a18cc34e862f13120c0c0c48631130e188c084810d0216202c01e82c306460d1c3168633009222fc33a818901be18c44c385230a3e0d941b1835f0252036406e877d009a03b42f38543015a28b44f0815702e1037606f86330c5a09f413c827510c221d4456804714e6081c00340d98c6618b402780530efa09f443040498d3a19d4330862f0c5a18cc4c483030312037c31889870c46148c1b28363058a19cc3cd80490a0612144ba8109021a202c01e8323068e05dc05680ed0efa0374319862d068603640bb81091015037631686330c62261c0248489125e12144ba85030cc219cc3cd82c50d3a19d431789890606062406f862302120434405803d06460d1c0bb827d01ba21840298996809318b43198631130e1984339879b058a18bc4c485c9053e1c4c32a81890c46147c1b2835f0bd61a7c08281291cb625940158049000e05cc2f3877d0e2a0384073471581be18cc3168441088a0554497837310dd038601580df0c6618b41b1835906a209f413c827510c221d44568053040e24bc11b84450e2a038405682668bcf0134027868c82e70d9431686330c62261c33086730f361a7c162862f1312172431187130bce1a7433a83030312037c291836302ae036c4ba8109021a202c01e832302e20d1c05680d90e39036e37086750c5e18b431989890992062406f8631130e188c291836506c6175c01e8107101613942848173015a036c38ec0ed0ef91a7e31686310c66261c31789890b9228d2024c049008e1a32339c2c50312123407f811c85fb062c26480ff0d25037e17e80df1166001c31686330a320d941ac805d00be018c0b188cd0fa519ae7348a348c87062c38e44c58e2e198a17ec62d0c660bf43cd800f002218bc3168633131218c44c3851f0a320d7c1ac84c48c7b1eec56c46358d3e0d1a262c477055a259431a88be882318cc316859c81bf037c00f852306ca0d8c00c80ee81bf006406f431d8c6618b42918e2f0b41037e06f862d0c661df4291836306be009c18e892f088a007c1c781fd068a06ec7178410863b007c31980df004e147c29183bd000a0004288836306be0d4418e8411086638bc1f881bb04ce029411481f48823037c31686330efa18c44c382fd0f3612340c580730c5e262431189550c8622b42d080b304ea283c50180e30822102432c8a050c7a0fc4372808d098a1422321c6330c5a0d8c1a881bb0c77166c13740df8c5a18cc3be800500020bf43cd818b00e62184016827d003200cc321863b0cae039c06f843b015a2554718831c8c8700b431686310c66261c165848d03163a7a255c4ab12fd0c7631686330a460d8c1b280ef0efa147c288843b088a11044aa892f011a10cc1f883bc85fb396c43880730c6618b428c851106ca001c030805d00be018c17e8e430fa6202c45a803d021a25d427288cb0c5e18b43198989060613240c4835906a2057433586430ce605d418e82f7121922d6317862d0c66262418184c903121464288832311c2057433586430ce605d427088b491c318b431985190a22232a466c62d0c660d94721880b0a32144452988cb826222d625c897e916718b4319862f131218c44c3851f0a32) (ReplayFast.packedGroup 6 0x41c003411f80e600cc316862f0c62262c026852b126a14b443380530f3a14a402780838c5e18b4318866b1315013e317862d06ca14641af835902ce0ab43ea80ff11810136317862d0c62262c026846b009a09fc08f83b9009e18b431780830f02063401581d30dd2196c07280e708861bfc38087190c62262c31182c910ce014c0f8879d091a11f42f5444380e600cc317862d0c46148c28c85af0b6217a42ad8485156d0b260e488d683a718b431780830f02013408f83b9009e09fc0158631131600cc31186870e0616bc2bf8565035e079c43382c903a5020e026811f077200ec317862d06ca148c1b1804501da12e40ea808310ed0756316862f127e00cc31982150ad215f45858ac109be28c2027c02b0c5e18b4318898b00660d94291851f0a320d8c2838505088e10fc3c0893f01da01440278097012a01cc433879d10ee1f5416482ff09ca190a08fc04d04fe00cc317862d0c460d94291851f0a220d8c50583bb15a617a408f85af088e10e421f878112b224fc07683f10865047e0268b0304fe00ac317862d0c62262c1af83590dfe1c1438086a70d12047c3ce805310ce0b240ea819707c728b415682a11181047e33289910c5e18b4318898b0596123408f427f806618bc316827f0502219c0288780809b00ac317862d0c62262c0198623126a110c24483e30f3a0e3c5818a0b15a628b426f83a70d8a1ba438185e90b5e37541408867009a1e022f4c62f0c5a148c288857f082610dc4ac44df8c5e18b428f851906d211a426f45658a4614441b183510ac911f6317862d0c62262c28f851906be0d64156847708cf23042e5896887c718bc31686311316188c1658935091200ac0c5811f0cce1ba438d85e90066110c33486a70d8e0e94375851f0a22119c284847d07c5119e019862f0c5a24d4221802b0c62262c244818b0596047c33486a70d8e0e9c1b486230cce1ba438d85eb0a3e146423384de8b432c2c53582a1146100ee00c803a8acb10dc13785a08077009c019862f0c5a18c44c5803b126a14ac29185110c1a282c569856515ca10cc20589588c1b00ec1c745a18c5e18b44ac80331162162c2d045658c5a18bc291836306ca03bc3c080330c62262c01d89350a56000450589b5068a035c1be83f113c100ee319862f0c5a148c288803b0f021594203838d0866006471785e7848600ec31986310a46147c1b1835f06a20efc1de853d037607d413385e70c1a18e470289a101ae273231cc9ad01ae2762306c001000a08a41f880a48bcf280c70289f88acb18b4317803b0f0218cc1b1835112b21594012863b0b4318bc31689590c6622c42d080b3141d159e374865a80770d94291836300751596317862d00660d8c1a8857f0b1622c4012826e8abb0a0422380e28a87062c08f45038c5a18bc3ce83650a3e14641ac8e5102c61f54272c10109bf11bc4b444b9810a001a255c5a710cd121e317862d06ca148c28f8363078219bc49a8781068a008c077448587be101449f446b85920b2c43380530f390f8e241897a87b739440b1436b945a2afc2318aee806300c449a41098c6618bc084808c868700cc317862d0ace01d43ea41738dd219c209ec1730f9e1f0c09e87a682e705cc3f7813112110c8e4f08a4d02ae28b20a3c6330c5e02342be855d028d0b1670e85b082ef0ebc02c4173826e04bc40341718c5a1ee4317862d116222a4733888882ab04dc52c41478c5a0d8c1ac89e3047a042e085874500f61d7a085c07700f21eba06fc0330c6218b4499877f00622192019c6330c5a14641b2835901be00cc0b387d2821315f42ae89e281c3002c00340dd8162283206dc2370aed01261ac8363046e18cc317808d0afa157473140338c5e18b43198989099218c44c3862306be0d6402486390e4600cc06d855b0aca0ab445f40db81c200cc024863901be18cc31685230a320d8c1af835906a20904202840310ea042408589c7043227440378e1901b603744b28373125d042e084862d0c66037c1ac83630066090443a85190a460384201836500ea086c10e877d14be03c40378e18821318b431980df06b20d8c019824110ea146429180e108060d944f18e6300ea01bc3be8e1901e1038601980df0c6618b41b18359011a391c12088750aba01ec4f140338c5e18cc07085750c6618b431789890c62261c18180490c721c8c264862301c2156c30685c712ca0424019800b01be0dcc4378dfa81c30424019800b009218e436d862f0c5a18cc4c484c901be18c44c385230a320d8c1ac80e1080a100c1b4837312ca171c243846b02021e6c0298e190d8606a2070c0490c7200cc08480e10215043603380068217023400587230c5e18b431989890606132406f8631130e188c1b1835912ca171c243860d0aba08f408683810215043636d866d0992062434983df08d5042e06f86330c5a0d8c1af835906a204043cd8e5b009e001c3be806f00ee276c1ed89d2821300cc00580490c721c8c317862d0c66262418184c901be18c44c386230a46146449780e112ca171c306855b06fe1014046836b1589041e2ad85230a320d8c1ac806b00da08f4201855d0119038628f851908e1036603480068067012431c862f0c5a18cc4c48631130e041c2e488bf006603843168633009218e406d80d912c900ce319862d01b62594291836306ca)))) (q (q (ReplayFast.packedGroup 6 0x38fc4b440dd8a4614641b18359047a100c0a34089877214ea041c03100a2013c02e89c3146a18bc316851900ca0d641b281650faa019c01f804b0c62262c291851f06c60d7c0788129133a1e043ce802d005e01dc03a8867126a24fc43b8e3f14e6119a028c62f0c5a18c44c583650a46147c28c836306be0d6400680110026059c07882ad02521f543c088c10f3a03fc51a899d0b9600bc4b483771269013e6f28030809b38240da403f8c5e18b4318898b0066148c28f8083009e00fc295852d126a219c73683be807f00fc02780830062148c28f804d00260dfc0038017077d00fe0278031007e01340098de4807f013c041862f0c5a18c44c580330a46147c295852d126a219c1df8377007e001a027c083006202b4317862d0c62262c01983650a46147c28c835900ba019403381650faa0624044852b0a5a24d443383bf00a200ac13f80530f021e7422382cb091a039432c87010cca048408080ff009e25a446083730342051a044c62f0c5a1464018805d06b20d9406e4083806218bc3168631131600cc1b2851906b2008c04489350a56020c6f9800701bb01940b283230fa9020e00680130105035612b8212818b25a408087d4811300c401183af0106004c317862d06c60d7c044886703fa00c41b2851f06be04a415d8007022203140e34089806218bc3168631131600cc1b2852306c63a843ce85a70f0237cc07840838c5e18b4318898b00660d8c1af81ff10ce14b4026404b8c6618c46fb40318062012c044808307660eb404dc62f0c5a0d9428f851906be0d64156812908fa11dc460879d013628d2041c0890062012c317862d0c62262c019851f0a320d8c1af8359055a0134460852d10ce07fc1d78053010611dc3ce809b820625a2044c0310c5e18b4318898b006624d4295838f009b2c0c534862f0c5a0d7c1ac83e2807701cc317862d0a4614642ad81d3080a1f5403b893e8063065c025803b0c5e18b4318898b00660d94291836300621e0407780ed0016013449a852b0b56022425c837c809b18bc3168631131600cc1d783b300a20224433852d160500c6025862f0c5a18c44c5803306ca147c28c83590062002c02681670faa026c1d783b308ee02244b48b03146a279c082852d00ea230443381a110ed026e317862d06b214641b28031001601340b387d5005600cc22380d500960e0c01d86311316188c49a80590a5612240f88323074a1b1400386e9020e1c0c749404d805600cc2238281031a012c1c1862f0c5a18c44c5807301ce197435386c7009a24d4295848907490136025803b0c5e18b4318898b0066147c28c83af076611dc4b4804d01122c0c296886700a6140a044c62f0c5a147c28c847712d2013423284df1579013651a8089144500c6025862f0c5a147c28c803100e6003c0438935009a28d404183ad08ee288c4b4808988c228aa026c62f0c5a01cc043893506ca0d7c28f81290f3a0354025803b0c62262c0198519009a1f54080896908ee0eb408f84aa810f18b4317836506be147c094879d0c62262c019802f01ba26ec26f899c806318b4317836506be147c094879d032e00cc28c835902ce02243ea810101fe25a44608477010e01d403b8877127e06841b9886711ae00c2043c3690c5e18b4318898b00660d7c1a8899701ba00b449a886706e62724084404b807618bc31683650a46147c28c836306be0d6402580ef0f02021c04d812902ce1e743ea80890202013c4b483a71c7e0efc49f88d300ee001c2b28109063a391c1038e40874f021c316862f0a460d8c1b2804b01de1e04318898b006624d4295838f141626d406b89e0868718cc318851f077a24d429d83448137021c316862f0a460d8c1b2804b01de1e0428f851906be0d6409481670f3a1f5404d8013009e02264e1899d01ae27ba043c04b007618bc31683650a220d44043880d0306022472842c987e2018c05140878c5e18b404387d500e6148c1b18365009603bc3c08631131600cc28f851106be04a43ce808901360da406e8935077e0b240168867023e27bc51280af016217a44ac8e05146610cc50c8dd911a637f2164c04b0c5a18bc291836306ca03bc3c080870faa026c28f80330c62262c039835f02521e741b480dd126a0efc0448633133a047c29e40dd891a111c140818d0a5600bc07383a70cba1a9c363409b8c5a18bc1b2835f0a3e04a43ce85230a320ef423b893512d200bc080899c811318bc31685230a3e004400783bd08fa18f449a4087807618bc316809b101a021c0448006813700ec317862d06ca14441a881831ca20226008809b0132075443b40878c5a18bc291836306ca012c0778781006618cc2888063010e022421988770afa24fc4ac856901b901361b2851906b20f6a025c62f0c5a18c44c5803300560134295852d126a219c13f805300a21e743c0818b05961234223804b1d61047e317862d06be0d643ea810101fe25a44608373055a0684055404b8c5a18bc01986311316013429589350a5a219c028878100a61e7402585230a3e14a41dd827f005600ec1b2851906b201cc08f81db0aca15fc16481670faa01d407f887703422302164c0730066111c317862d0c62262c3ce848d0596062c31181210cce1ba438185ad03a61f541a1807710ee24fc0d08373118225a42e58a3483a70d9428c835902ca) (q (ReplayFast.packedGroup 6 0x19c6319863112a614bc48c440388060c72337c54715fd100e2ec84028cdb18c43168a87151e2a4430b8033115e14b440f466b8036001a283c507129112ae2558b128cd3148c28f83750775199e05980b50e9d17ae2888519096e147c24186330c6218b412185eb0cba12944a6894b12a2174c2c48b128bd70ddc2f58b14890b18c424243a78c6618c41d345af8b5e2ac21edc6330c620f6a2b5c6310ad620b232ecadf0cba2c622eac5d5151d19965698b0508f62bba2bec6310af9198e291851f07760efc6ff8659906637ea244c35906a20bda207c40f0cb22b5a242c4850912206c295880e8afb15f431ec85b0a5620ea2f5c62f0c5a14642888949128e17ac2fb84b705ea23ba2eaca7f08f62a122d7caa108f62a6218ec631063a18f2207c40f08262b320d8c62d036216bc2c541b18c6217542c581b110a9198608a8e5b02311956318862d118a1954494465d88f62bf232dc0191bf6011c08944ab95ae11ec57a431d8c6212ac4b9831c8cb3102c57346578002046232ac5d50bb2249a321c047022d18f625589270a5a20e2252c4a51d2e292a252c4a9094a291a31dc6310c5a00cc4c0852d10b918e610285768c1b0e942c4860d0af9188e3188a510a0a12e42438489090912e61d284030b1212e42be8a85095228fa306c6330c5e16242fa827f10121f440988a4c88d718cc316846b149a2bbc254889f12e216244b541058c6618b408245eb8c5e18b44a389490bea25022f4ce03036d0bfe317862d05fe09dc48085f511fd129e25389408b5f06c442b45a78c6618b45898aeb15f2102425285a68a07140c52a45ab95fa03dc52c45a79bba225a17fc62f0c5a0bfc47d4591959e03dc521416790e20d9428c835902cd162e54280f7147d15f63198631125625f42988858890b18cc31884848ad714b4474447d803e11f22b2c04702510dde319862d06ee2252283c8cf0baa2512235c3a508d61624255c6330955141657780f71499140e07b8af889cb0aec08c44df874a18cc318827f0bee20b4485853111cd09fe31986310c5e09fa25cc6330c5e06c42c4885f0bea2162255c85312e624921d2c6310c5a00cc34683a50a5e24ca23bc63115ae2c045898af5080611ec23b85d510aa25cc493446b8c6618c423544898a5a14bc44744878c5e18b440f881d0bea205a242c8ab103214c4446447d82f2046223bc6310c5a00cc4bc852d10ad11ae45188150a5a2282233c5fb0c0200c2201c6330c62100c46f88c70a5a2322221ca71001626f2201c6330c62209c414852b10450f8e0068dfa87b72364412852d11b50e9e424884b0a5620d21d2c6310c5a1a3443240dd8c6218b406e4377929216244a140dd81ba0ddc2ea85d310f90dde316863101ba00f42eb88a48687007c0bc80d28647382c0db431d8a56215217fc96f0bee25c2151c479071109fe4c2885f0a6224b213bc6030bfa00c20eac1d312a217dc4a741d38c5e18b447888f50bea23ca0cbc587114d057e1ce836c828f051c0aac5910b1600ca0a3c63302e2161c44387b70c06055208fc7650ee602d43a641099516076c4dc4107816202cc3f141059116246c2c4891681cb1f7c3b840dd90fe37b445140db88b60a5407740c5889238da04fc451099a149a04dc45901d9025613b85ac8113135430840878322059a028c3030c15013e00682a28093007c066403f83120bfc03a815e80770b2c24685090dc60472018c35906be146428f83650c5a18bc018803f0092019c01d804f0f3a11dc043805112d2059c3ea810511820ab4005809e809f013c028c0310076005c0248067007e28d4003800b08f9013e01f862f0c5a0d9428f851906b211dc043804e807700fc317862d0c62262c1b285230a3e14641b18359010e03c43c0818d1d421e74165848d00761c5c331811d08ee013e0b380c4807718b4317852306c60d9404380f10f0200fc33785290066111c140818d006202b4311851f0a32195c37e80e50aba3a4c017802d0ab624d44338405077a24fc02880230ad6068c01d40498062007c024804f1bbe00c2043c04f006201746f0862f0c5a147c01f851908ee25a4027803100ba0d94291835f02521e7404387d50202001c511899d00460ef4512839f1269021e1af862d0c5e147c01f851908ee25a4318898b0112172c460836502521e7404d804f006201740398523000e008c24383bd126a1fa404388770f0202540ea40898c5a18bc1b2835f0a3e04a43ce803f0a3211dc4b4804f00620d6451a81010faa058c00f8e50809f00fc004800f0135012601f862f0c5a0d8c1ac804f0092002c11b847d10ee29bc4f382171559012628c8523007e0124200803100d2378402740498062013c00b862f0c5a0d9428c836306b224fc723823d10ee0424024807b00161f54725816481072c041238a86809f18bc316863306ca148c1b1835901e21e0402780510aea08f2028c62d0c5e24fc43b80790211013e291836306ca03c401f80310c5e18cc28f851906b20d44200840500d2013c011842501a2394c13483930782234c06d404f8c5a18bc2918343007f00c4056862f0c5a00cc31986310c460d94291851f0a320d8c1af8359007e14a40258051009e0174032806700d205943ea8189011203c43c08281088e03742ad8e930e061ba432d80e50aba01dc49f808302521e740178101126a) (ReplayFast.packedGroup 6 0x18ac7494145831e0512078c19501e103ae0ca80ea81df065407741638322058a076c19501d905960c881648b5718cc2e145a78c6617022c8c6330b7d162e31985bc8253064c09445838c6217c22bec6310bdd15ae31885ec8307063c0c145078c5a188223bc62d0c3d110e316861c886318bc309440f8c5e1842204c061081d036e0ca80da86ef01bc1eb4343868e142471686a4863b0d1c35386a485ff05e40674271885e008c1cb426b8aa615542a38d4c83a715442a28d70834b01941a1416784d60d3413840c58c5e2c545368b0915862c44519860708d20a8445c4093834a024a01ec507007a074c46985110a46031417f84370a320d8c1ac816700de0f4c1eb84b705ea084418e8241013a182218ec6330c62148c28f83ef0a7606941de41d385fe03141a8836304de144429184370a32074c03783d708ee084a0e9c2ff018a0d441b1826f0a22148c21b851f0906074c58a865d08120dda0e9c54d03a50bfe17f80670a3e1444241803d0c6618c428c831d00ce0bd4221431d896e0f5400f88d7000e14ec291851f1cda0c7217fc5190a2212cc06281d30a9a10c417a83da83a7146428884b30a3e120c0628b1509560bfc17a81d28acb16342c18032807b00f4283c0c515ae140e2a68ade81ab019c06a44b580d60d9617a821281bb01bc109403d81ba0d9454880c5162a148c28884a5086e284c209803c894f00341df403d8a3e144424186330c622c64583865d007a25141bb89430a5a06e442344318a4614442188aed1cb2144428c84b50a3e120c5768afd0cba129c52c403d807a18c4316850689cb0094272440f845e0842204c40f08122812254cea9070d129615d84a886cb147c288848306ca0d7c252816700de009415d81170aca0712254c2570042071a0b3c51f0a22120c1b285190966009415d81c70232045c12b8e4300d60bd40b38150894b147c288848301ba2a1c54785d5094a178c54644a58c6218bc31685190a2225dc4bc85f70bea23f44b6847785ea12da235ceab070909de754836c841314bc41641d58a9a154c57341d3818a29420d8c1d304ee18bc31681d481bb0314318862d0a32144406e84b7041206c206ec0dd0a3e144424181af018a0d8c1a8806b042609bc221c179003e052c089816782ce001a1edc1791cad082606e80c5035e0d8c1a8820904de0f6c201c06704210f6e0d780c506a20d8c06e820904de090c2888519096e147c241820707b60f5c20380c90196100c32e8e130645100e06e85110a3212dc41843db8a22146425b851f090603142d584a505fe12ac33280bd0c76185c28142098a22146425b851f0906031431683650a460d64109806700de018421b8e430b5605942d382ff095611ec30b813d1495037606286310c5a146428882f5096e03740d8cad715b62b4c56f8a43159e2b6430b85e30952260206ec6330c5e03742bb82f5018a16ac2a3854d1611037617a829b041208142888519096e147c24181af0c66148c20183d707aa38bc05e844316322c1c32e80dd03620f6a221c0c5035e110c2a684aa888702f428f8511090603142918443000e005c1df846b08ed110e33486228807144428c84b70a3e120c0628523086216ac2d380dd0bd60554528431d86ea0ef20d0c39d033311841b740c59bb2031454280f51431031631686330b3a097c22185230b361444219806f0486101c318851f05ea084410a80c50a7a38140e48adb15be2b64567848303661a0c34286810dbe1a6c39086d90e2219e40cc829d055e06842a386411bf2066c53041a18c5e0bfc2ef84a308ba172c2e388bc8333072410a829f0342066453040c58a4618b4319859b0a22167412f843300de110c17a821104863764318862f018a2b6c5698adf15b2178c18e82af036e1a1434d87110bba119c2f9890e863b2b4c56d851f0a22120c1b1835f053a198c7378402818b18b4319859b080e167412185230a22097c21980c5055e0c8c2f486650cba210c6ff85470c81031628f85110c5a18cc2cd859d0a46097c219806f08860bd410884830cc60c740628ac916322c1c32e839d0ca9031631686330b36167412f85230a2210cc037844305ea084420382430cc60c74062866510860e1435e86df0d0606cc0e484df08ce15aa18ec5230a2210cc28f85191bfe20cc238837e818b147c288862d0c66166c203859d0486120c1c486bd0dbe1a0c6f385230c5a18cc2cd85110b3a097c219806f08860bd4108851f05fe0314723866f063a0eec32c83be8a0b1a6c32944438a4618b4319859b0a22167412f843300de146425b83d507b20d947218243080e3764318851f0906110c33082af11ae196c29d83bd05360dd41f88211000e08542f3858b036e381434189d90dbe193403f44439bb218b4319859b080e16741b2825f1c86148c288843300de146425b83d506c60d7c2828af9151e2c1458c8a55095216440158dfb0cd2002c22181f7039a15f22c8cb05151e148c28f836306be07f41df89bd039e15f2282c51f0a22120c282858b055e144428c84b7048606dc34186df0d7a164432e829b10611416291851f06c60d7c08c801903fa0efc282840388060e922c8c3890b2115962b280068ba72a64552839d152900f6318862d0ba6255c01e45d38ba61764468453186ca148c1b180ef001203b21d3c633074e19c4298852d122d))) (q (ReplayFast.packedGroup 6 0x8dc5368205033e119c47b44118c6618b4211859a86d72c5c208848508460daa242cb17007a15545564411962e394c1b5c54d1621092e1b18351004600a4137424988c21172123c01d072907561178061041d06c602280f0832f01bc14d8212828f153c0ea8aec80ff01fc208862f0c6615d40a38ac907de153c57641478a9a104203fc07f004e051a0b8caef08c22c0a0b2c1551ce22bda0aac46108d228aa0a3c62f0c6615d42ea83f5082215dc03f851906b2051c1e383c9084a0554115821306ca0a6c14c81650dea065c46b817103620d442888183048e092c543860d1521091e50984b9141506c61a88511030623720cbc6f50c6618c41b1835f03ee38d41d9853a82e314641b4851f08da18c431788d70cda05c40cb81b108c2226444d85c910f106c657c861715f9065e58b8deb090d05c6316803110f6207c44e85cd1bd5055603f85d5028e109431786330aea0f2428c83690a3e11b41fa84110aee18b4291836306b208dc00381a30016235c0e183c102aa12145838b0506d6185c44e415586c60d7c1ac835113fa091c53b41478a320da428f846d0c5e18cc2ba85d507ea10441ac83510bae01b4034806f0796059417b814703622bf455a8b17142611841248892828f18cc0aa8147032e05c22ebc5110a3e01fc1c9862f0c6615d41fa85770a4614641b1835907ae001c25b8365046e068c00588d7078117561b486330c5e15dc2ba85230a32100404e8ea48b1328f430b8a388823104403f85890a062a2a2c4c4110b122b9c6ff8ac3162218bc319857507b22bd423083710d66380458a8577042a1554555822b14da066c0e481cd11ae2c022c4c4110b0f154c58a450385761bd2273ce7f0335091e124824713f1105e0108df280ff01fc208803d082e2a6c2a88ae689130a5c0d644178a9e104401e855715550e9e0ed8108865310042ba410595be2b241ce8b0681070e74440408180c60fd41e9407f817a020c28f85231bfe0eec1e184110c6618bc2bb8575042a0f641fa808100fe162408241098036070a03fc51f0a460eec01e8aab15862b5c58089e5073a0db424283a5074e1ab427383290baa01fc2aa843b0166186420b85ef0e6502061ac803d06c608dc10a851f0a460eec1af81c909120d140fe81af0a060414561810906da1aac35685c30baa00dc04080fb14650416319862d020a055444685871121140e4e8855113c9122601581c909122b0c56b8b0102120e741b686ab0d6e376c2e38387036a14dc2eb8b128913076c0e48565091102f66ff803d0c6618c431785230a3e0d8c1ac853b0aee15d429e83bd07ea07c411b40839bfe020c2888523082210dc034803d0c6618bc1b183590aee15d41fa8237034602f400344898a0600f424485898aa2174a244c3850d6a1afc3548e0d09120db43e3448983660db453e40bd804202f2041c6ff0a22148c208843700d2101c01e851f07761c1c0e184890e1e162455280831022203c38083448b13147c29183bb0c6612141d2861b0b1220f2387cac315ae2c0413bc39d04ed1c167548384891300f42888523082210dc3838e47091201a4380c3f50c6618bc1b183591c1e15da13bc2770709122601e81c30a3e148c1dd8069082218cc317836306be0d641a883450e0215dc2ba8e85019a05e4244855114ed1226380870509122a945268b0701060b9c44147078a461444208801f086d1c1624281cf0ff11c064dc8b01039e2a2a37fc3d91c8d1bf6009837c8def0c4c11e46f58052071a377c16704da00a414281c48ddb0cec0c146eb80a60b6c09446e9873214fa372c0d3019e1b8e14380f08bbf17842ef46e188f60e2236fc49502511b7615d81c48db713f40c146d9851608f2368c30d05060d9a366c1db03511b2e4ef89dd06cd1b1e5258a4906cd1b162f185368d8711842e846bd88c23002353c111092a120a352c0f3187d1a8e23d83868d4311341c9469f83ba070a34ec0f517e91a6e07a8bfe815702ac00180a68d330b4c2be469387320724440468f875a0df2346c2dd0af91a260f9857c8d0f00441be46858cee1972340c1e50ce70adc0e246718afa14f2337c025038519a601486588cc70b2c1a1466187520e4a32fc3ad072519760e5819a8cb7017c6fd4659875a0e5232ac4930af9173e1d0838689bb178c2e7431789ba0c5c043465384a6075c0e1464d81ae01fa325c0f517d119261cf83868c8f11341498e3a8c77009431d464184ca070a31dc2bb038d189607a8bc28c4716942cd4621802606b230fc6d306e118761d7801d00ad185607a8bfc8bb718542ed440b88160e222dfc5ad0f2216fa0a3c4a3028d00ee0c5803a8c3700f441545d3807a174a2d7c03d0b5d0256315809482ef00340bb40518c4e01420c4c2d51c4505760c4815c8c33189430d46138c4a1862073c18d01cd038e0c680e28b5318ac2d445b18c5616c2090c18b024104760c5811c8c17189c30545ad8c5616b2308c6df0c9917c636f86488bdf1c0436845ed8e021b322f5c7010d1d17a638b869881f31c9407c45598e5e15622f3c72f0db9177637b87068bab1c3c32545c78e421bba2e1c7210c8d170638f86ec8ab31bd42ac45098dd614222dfc6e50a110d1e3518346830f1a841a340f98cbe03e20bac18702e9074e2a681d2811318bc044409b832a026a164c011059115760c6855c8b7b) (q (ReplayFast.packedGroup 6 0x5562d9859e815302a4051828d01dd04c61fe810b8b6615e2018c0310da1027e018809e81bf00c43f840c58062062205ec0310a4d024e018836680ff16ac2c58289007b08941074031806212ac03f803d0aaa2a9a01ec547095500ce1ec840707a500c6049806f06c60d44018803d082202f4137820f0a3214441b284b700660f5205ec09300de00f428c8511084a008c1bb83d3096e001c17a84df065100ce26f8e448063024c0378031042612b401e4031807a00a4208809300de01fc1b183590066001c01880bd065209040d186dc817b00f420880330052024c0378007006201fc29185190a220a6c17a81c5096e02f41044031895601fc317851f0a320d7c1ac8011001e11b40aa82ad018a037c30380311172185c2c482a114e1037e1b58af6811b1214402404b82621f02019c03d0052024c037800700fe00f42088b09095600cc30b8b0c8067095c298803d005201fc316835f06b2037c1028033011a004c05e804b02ee29ac15685a115fe26dc0e88820811b01fc4f1809300de18b429185190a2210141ea808d096e050c0854033806200cc100807f0c5a147c28c836306be01cc0048011001e21c44db8ac114622bcc237846310e61e643bd827b060200b410f88510dce07fc37d85290b79037e049807f0c5a147c28c835f06b20ca44198ac115e6037c0078a3108de118c15685a11175037e03f8833006618b4291851f06c60d6412088d30016068c6f7815515fe0f0406f852d10a1137e03f88330a46146404e8404897f0dc433e870889731744740870a8417082c1b744118822024a255c07f161e12ac2a58ab4895b00a414d81c6895701fc5878093007a10442a28b148127024c51e809301ea2bf205ec04b0179121e3e287f7025e23aa09bc79f0fba04dc3ed40938aa6024a17fc06505fd1216483812f0f99119e035815287770aec08843a580c202921cdc067041d0e3e01481c486eb1b5c22e436b81ea28d21a2c5f50fdd0ca6037821084ff018c1f883d2841310141ea416581ea29e20a3c229001e06a202dc01b0016076c02d40e180161b32063c023072503060138392817b0d8c1af80c081272b8407a8a2680ff18cc31785230a3201fc05e80930732031c0b28ae504fe2bb42ba8577045e08142008147074a038426f85f7041109fe0b280bd15da02f40b28555153505962ab81650aa62ad20b2c16504fe18cc31785770aa60ca20b2c0c702c909fe2a7858683ef07340d940e1873218c4317827f0a5e14ac43140c781260e641c7409380fe18cc318862f06c60d641a8809301c2012c29d803d0aee15d41fd8375046e234c13482671ca60324063800683770a840ce40e181c20592082c2171c91024e07081bb01262a9405e855715c9024e0dd807f048618cc318862f0a46147c1b183510a7a14ec0e4810501260ef413481f11ca6391c2bb840707b208540fb888114b6381453041f781262adc7028a7c820b391c1ec81bb020a234c31986310a7a072405e862f0aee08541a281f71102155c53243459572155c54a41f79102297a0ddc0bd0c6618bc29185191cba15d40b8c22f0801059605e8ae50aa62c1a0a3cdf9007a02f403f85230a220d8c1af81f703fe376412b81bb075e051a0aac165158a055455e84651445051e21a839281c305c407081471cba0ca42ab8ab48653085403f82431bf2376453a8a91064b07340cd82b19c2206ca125ce0d0de5051e07080bd028e2c520b8c0e1017a2bb2070c55501c1041603f86330c5a0d8c1a8826904ce10bc2cd40e181c202f403f86330c5e148c28c8105007a05c42048e5d040e092c19483751c8d092e71880071ca6092a0b8c07f0c6618bc31c4105817a154c54d40e181c202f4318862f0c5a154c1588aea81c302f42a98ae8817b18c4317862d0a46147c6ff836b01c200f405e83bb02e204142aa8aa515620ac62f189310be624ca0b8c4670a3e148c6ff80e1017a0eec28c8511068a0ac423684830cca05c448e42b1868a01fc070803d090e06bc28f85231bfe02f41dd836b0c6618c431685190a2211b4241839b123a248c490891f09c6178c2f285810a5a184c41b8731037217a4461832505610e6e0b28466868b01fc070803d090e119c05e836b1bfe18cc318862d0a3e1464288834508da120c1cd8ad3159e2b6c23085e312c6259c4ae852f0bb2213446a81db1ba50e6e6ff836b01c202f423384850ba61544255842b0a22147c241851908da101c1e1807f0486156c319862f0c5a0e741cd8a0b0cca2bbc0b8896112be256c1c485a90d721aec37c86510dae179c05c824909d612fc07b84ac890b147c29183bb1ca612142e9855109572c041ce8ad6890b394c28f85190a2211b424184b915ea12ac24244b98a22147c24185510aca16bc48a41058ba6155408244878c6618b41b1835104d2099c215859a890b118448e44679bfe038401e8a950aaa2b22070cdff01c21044561854d1591038603f8411049637fc291851f06c60d442338df904da09a4034842511a60e4c07083c088cf0dac23386330c5e15d41ec854d090a0dc42308afc890b12141b5862f0c6615dc10a84670a9a1acc7008e4914791216233835906c615341af83510d29119e208862f0c6615d41fa857707b20dac6ff807f0a3e14642368af508c20dc43598e01162a119c6fc85551555119e10a836306b2) (ReplayFast.packedGroup 6 0x111c162455d831e06443e4812f1001122e0a7848b120902360a7818f03220232284c22b0419122e0c781910ef5121621b83ce8877063c0c984318002044a0b6c06307a9053e0c78191029e295c0b68553148905b60c78191029e295c289834f08ee00ec0b68a4100de0ca41ea8573068a385c2fd860113050d1630285ff122105be2d9859c82db063c0c8814f0aaa295a0b5c42b07ad055e14085ac82830a0422385be82671234331411d80c60fd41ea403b831e06440a7803b149e151c52b4083839a020a025c04b0bfa17dc403404b868a1faa01dc04b027e00ea025c03b031e064402581350f41012e09d803b831e064409987eb0076240c025832b064e04f43bf88848097064409987bf031e1fac29283610076240c2d3811d090a0c0c264857f03261e4c31a8905091a0b2c3be81950ede012c0c28141027a13ac30c87350e6e18fc18e843b04ea23c42cb8884828314941b085a7032a1dbc0c787eb030a1dfc2c9888511e209d4274843b068504761ab851b086100ee0c981330f2618d4482877d03221efc0ca876f031e1fac0c283570a36122c140848d05960c0c01d816f02da0d1c2b38845023900ee18184c9088e0a0424682cb068614240b581410aba055c01d477d80962652245c4310909111642285670916111231ac52106ba15f2163c18f06321e043f3427d858e09f401683470c6a159c3be47818a421a623bfc52506c216542d34445805e1114090877d82ae039a099c1330ef918d6016827d0c6a04823bec18f032204e609c87a48097144c1a78477009504762ae815702391dee3e5812f1005180e09784c9100917d60c7819103261e1c09787828097063c0c8813d0a360d5c21885f50096063c3f58191025a1efa2fac18f0322180c2fb808c8097063c0c885f500961fb2379c6f301791dce07980f717c51dc614182408ecb1d945f5846319911d96230846517b90a3614680f08ebf0fbc1ea45d184be084a2b0c5610ba11d3e18a8283046d1d361ea844907ad1d162e386788e7711342d54247875e091a399c0031ca91cc617a832889ff13fc23b425b84b6093c049472f8012378a392c35f09de0f52391c3ad0a7d1c8610e819a8e3f09642cf46d388c21b4c124471d8222045401384828e370e640e485408e3306540c78023084a033a158c1cb0562197238bc1cb110118d626286348e2b08540cf41038d5219dc1b78103033903fe08080ff04151c4e1d1839d13551c3e16881c48e0f0b5416681c48e030c34188857a8da30e8c2f1836f0da214da37fc00f046a06b2353c06502f20f6c268c14b09a2021a00ec3b3003a0e4a11fc6a7023108ee11d8355047d1bf61678285037207f237cc01902311bce24b848f07291b7626884b6846308cc11880928da71b4c1b746d18cfa1bc2350c069084a0f4a2e2c5c50d4238ea2ebc0290bae0e5c366c4910781190601086408d7310ac1e942bd804a0af40e346ad8036002c0ed80e1074e194c0d5826300b600c234ac45901dd1a1e227868589de10da052c00f07ea08d4052409b838a0cd4166803080b7006c005805b05ae06aa02dc0550136016a332c4cf0861186e111861a8b43081c12682050b41081e0ee8003000a06a4103869e8b17162c0d5461b844e0774102869f0382000419681ab059a024a2d0c1dd041e08442d081a704aa0b3430d422984521992336c44d0956083c111822b1c75199610782110312051a328c4f108ed191e19e833301b918e627d83628c67166c2d182891c7518c6009838107aa1bf424b84ef0996112c05e462f8b120ddc316c393072e027e276809e8be708ac2bd45e589f21bb20a3c00f0452051c2f285f30359186e18280928c2f01ac10846138486083a303c0050002084410781a9035a17a418286068be70c142f9460d8652083c303c32f0be70a1404944db89b6021a2f7c4d7010d17a60d682d5035107b600581ed0355179e1d1836c8bcb08a4007814705aa06b22ecc4f90305175e01483928bab035c01a45d388ae16aa2e6c00b03b616a22e4c02104ca071a2d7c4d3017916a60d4830d035516860ee81a90b1700040e2458980de0f4a2c3c4fb0a0d16061cf836c87fb0b6c08840d580ce095c01083fd01a90c1e1098307041d15961268293051e14c60e18005041d14be12c820e813f124404f4163899a1002053c22f0812029c184814302c513f6037802901ba0ff60e1820f065a0b3c2964337842614b4107414584b213f419b8331028a083c01281c703860adc296433784b213f41fe8213066e14ba27ec4fd09fe168a297c06b030514b61458307012514ae234836e8a4f115c1df451f832a064c00d800b0a3d0eee0c781930775148e0c7819105ea052a28fc1db00a903360ca818f04ae033228cc6850cfd14460ca818f03261e5c39d80b10f09137e2bb8579062212b626c840e895711342cb82890b5511b61ce8535070a114e70a86f0882315dc202c4530b550ff612c8213000a071a1cdc4f501790dae2ce85a30c8e070a1b3c0010d6e170c6ed8387006e06d423c811b055e045a173c0f101d60a1c1cd415d89923a2c70f86e70c160574173821e86cb13dc1b1c33908ed0d7e1f783d286b30c542b9843086a3128416f81288497073c29b824b03690c06248849f022d09ee27c814484130fec343418980c2083c197821082ef16cc0aa833d0b35))))) (q (q (q (ReplayFast.packedGroup 6 0x367a331c5451a5d196e2aa85471a850b8e33d868305c519463288d910aae351a328c5550aa634f2320c6411b4215446a346418aaa15346a2463f99b6153466a45998b32154c6514635845a18c6176821081df0a44077462d8b6614fa314c1c90dd1189e23484dc8c33155c68b4613845e0fd42bc460d9a5a1534695460b8a9a2d7a303c22b0a5d18163018d610a9a356a301c5550aa2370a300ccd10aa6339a2ffc5fd1a92154c6b045fd8aaa155c6d445f5899e15d22f6c5550aa237322f5cd550a9a353a2eec5c904d635c22e8c5d10aa6153c6e645d19b6215346d745c98aaa155c6d845bf8a9a154c61b45bd9666154c59545b1994a153465045998a9e153464745959682153459d45938832108405e83f3095e0f522c3c3f3095e04822c0cc050aa62fda2b6c5451b65027e1c9809f072d0f46251856c874f145c2878451096e0f42141c51f0505027e0a78425013e1a82141c5cd074e076c07081c503560a0c19a87070125026e34f81dd0356026c0d4456f8e0e00c22b6c3d90241159e19e85990b0d158e2e385348ac310546e0455f8a8a370a2aec46918190b8e0e682e28a8708547244533866a099a295c425029e18ba291c62b0c5214ca283c6110cf514062a38c388547101c15144ff86260842271c46309c513f623184611895138e2308c14898b13c425b42c188d20a84160448b873e122a261c54b0aaa33da25ec39d0d7e1acc25dc3850066057a171c19b05c607da25cc1db0c81122e3828580890f070c0e382cf03fd11d623a85450a9a33da23accf10a8e33f202bc39f0709015602b869300a911ce1cf852a88cf38040dd444588d236fa220c39f08d510562a3854d1b79103612c81c687fb0ba4186821087cf0f5c1e984ed099a12da13ec27d177a15545d940a18322065405043e5884e11da1d8c3d309de12da1cdc1e503810e56186830506510cb6196832f0de90dce1eb874d07350dbe01282b707fa07121acc01b03890d1e14380ee86870964183434184b2070a19fc42307ae18b41e9431f804e0ec423f8394863b03d45cc431b8996134c1ea4319823600da17ec39d05f30dbc75486a285cf00246fd42e5839619740d982e3842a184a163c02707290b1623a851508e50b0616083710d661abc70085dd0ac2067a160c5630abe12e213ec5530aae2eda13cc1cd073a082a04fc09f07ad062e28684b68267062c099418d831a0b120a0c18d0281016e0ed805a84eb147c356422180de1832053c061014d051e1978146843f18c41e940ff889203fa0fdc3ef0e4907e6004865a837309540e14187851a0b9a0c2c4fd0de905ce0fd835b03f105761158606814b018c05240d581aa1722066c067019905160c7814482b709642d1415985ea119a0abc0670ba1053e0348718827f0cfc27f413d80d6148a09dc3330ca104e626c8358826f127c3754135804a1a02090c06f07a9041e2d9853c81ff112c1be40e785d2096a071c4bd0a1612ea056c02504a6071a055c4cf081d0236141826680a30c2c207404b801e08d40d4403f850a0cd40dc82668077053c01d813f0076053c09a814f0076063c0c8813b0f4100ee0c8803b0f7e053c0c781388077053c01d855b031e16fc2fa812f009602ac01f834105ca0b1c245848d015a023430180510e4e13142a1814f0b7e04bc0c781950ea217d402580ab007e0d0401d855b05ca02b4301808d00a21cac22287f30e521e4418d87e306321f9c015802d0fb21bf429485390b7a1572056c14f0b7e17d4097804b015600fc163848b091a063c0c8831f027a0c6c3f183190fce0b8c0ca875105f200ec2ad8513030a149407f855d088e039c09b85730fee01dc26381070e06159c367863f01c60f9420680ad07861fec2cc8434820f06540c78751088e144c1a7844102ad039e2238075043e1a4437385670df6039c2d8802b005a14a437e87d881ff144c1a780fe815706540c7814f0b7e04bc3a8803b032218ac313855d100a15b42b787f7015601dc4c7404b832a063c0a785bf025e1d44289834f04ea0a043f1855d009603fe2ca8506809706540c7814f0b7e04bc3a882810aba00ec0c88279026e15c43fb80770ade180c04685f50ab60d741ab804b00a227a4395823502e60bf415687e4807f053c2df85f5007e123431a848a807f063c0a785bf025e17d401f82c105961f9c3c0848a807f06540c7814f0b7e04bc3a882f90bea00ec2ad8521030a06442928187063a38cc1a385eb0bda1e443968e1f108a11143f9815d04fa056c01f83430c06131c0ac84c3090e04843fe856d00560dcc2ae83c10a520b1201fc14f0b7e04bc0c787d90fe606543a882f90076156c29283610a0210542d6855d0a7216ac01f808d0c16012c2c98595020e1fea01fc195031e053c2df812f0ea20be42fa803b0ab606442b7856d026e1fdc03a8221007e03fc1f34415815a063c0a785bf025e144c0c88525069e15fc20a87fb086e0e2c3ff84e30a0e04f20adc1850b7e0be4719815d063a1cb40c387910eee06540c7814f025e1d4401d855b0a2606441a7815b01c6140403a8077026e121c2b98571011a15743058157009611062bf850682bb06540c7814f0b7e04bc3a882f90076156c0c88441088e121c2ae856d0ae2023409b807502b9056e0c383430eee056c07145f78b2e10d22dfc14f031e04b43f542c58502) (q (ReplayFast.packedGroup 6 0x285203ac00507a60d7c0468abb01ea2882026c1930a42144c0c7871d04960eec20383cd000e37ec013810f034601d41918245009a2a7a03ac19501422a5a026c323048a03d450e402d83261484289818f0e3a0d841a783bb04ce092c0ca8191005a27dc4e5804d078e0f340038dfb021e267c06b87430eba01ec3ba404d877606540c7804d0796001c6fd810f133e09a406b86670ef100b60c985210a26063c38e8361069e0eec133824b005a3adc00383cb079a053c02689dd01ee2712026c195031e064403b811f009a21a403a87b0809b02bc05987f4805b0d841a783bb04ce092c0ca818f0322009c00c810f005a27ec4e789a304d2035c33387430eba1de403d83c70ee900b60ca80b1140227044cc8269005a1d7410182170eda12244fa402d83260a043c7802f005a0132140c1910406085c03a89f509121ef2134c19503221ed43b3807510d902c60ca818f032209143da87e10ece21b405880750646275a125c5130a3612ca0d1ca8301ea285a050c9d71356091406b876680ab06540c880a100aa028a099c3ef06f902d61d6837e80f3266c07a89b080ef06540c7813300ee01e403d8747016a1d6203cc195031e064439f80b50e7901de0c7819100f202c403b879e8267068c03b8132834706540c8875b00f61d020b2c165150505c62f1824a829f27c407989ec8267063c0c887b3015e1e8a064c2450649027672484690c6d0236064809d078e023409e85130e31032604683690a4a146c0b883fe813b00ec2908513031e064c14d871c811b0da40c7819106ae149428d834f00aa100404683c7079209a2046c0c9029e000c1b0835700aa08dc0d1823d0ae202340ca818f019e144c1b0834f038609b423b859a811b03240ca818f029e000c067836106ae015411b81a3047a15c4290835d0ce20d3c04680c90c120d5c1b08055047a15c42b9855b0a3614941b484010a420d741e0858307260274099418d93da03d4503414f8192146c292836900aa14fc200413386ba0d840fe814f0265032601280c88283144c28d84b681931a2c02a851b0a4a0da420083570c1200140c78191069e03240a0818d078e09a601d814d829a0bda0c6c3690a4214941e0801f029f0d3c046808b13ee28240e78998811706540c7808a82831a2c304818c81930d5c1b08055047a0d74345860903fa146c2928369080215cc2b885210b060f042ad834f05020d741b081fd06d2148429283c1032a063c0c8834f0326053c04e883d0f161f5c3d58841107e1d54099848d099209a4064857f106a13a40a04281811a04cc0c6c027013904ce0ca818f0322064c41e878b0fae1eac420883f0eaa203c3158281059613241818447064e04cc0c684e109d218f41e388348d170154292836906ae0d8411e85710c121484345852106ba15f429d460980aa146c292836908020d841ab82370032002c29fc357069e001c75b83cb05ee00ea11cc42b04d1039612281b280ab015411a80e50a7e03d411c453f8a962bc211cc54b145d03961ae835706c20d3c54f80f5143d027638989b3073e2b42045c7df01161d8c05a874a811706540c780e480ab022c04e805507b20d5c1b0823907ea15c434c405586d2149428d83c30802027404586090a3614941b483c3080202741ff8571045e08d41ec86f7042a0d741ab8361069e01540fa855714ee268c38b83a3073214fc55146f78aae297202ac21500a91a6610a8a6300aa298c37b8e21135e0da42908525077a2b2c1cf88810392074434c4055832a064c00c80548def26bc531835d06c207d4540871707320e8c34cc53f15c5036600b80d889a7134c23846978dbe1caa2c5c1d90552162a2e5c39d1d59170624e86988b0b071414281c68ad30d2c1a482ac88db0c44207443f8306007c08b42c38032044214ac45b05290a9611181e9035109de14586f681fb2a7407a8a1a812b07341ce827708da15a41c2846b087e1ad435f86770b8238340ce8537036a06cc17d82c30b9603f415286970f22161404a456984ee15a4236473784c60af239ac0f51b51078612981e103811b3e12e86ce8b3b15942ce46f38de610da396c06f05de0954109472b804a0442394c01303551c9e037820e8e331c640714725804e0cfa27fc06b09fe052a0c5c4cb031611c235ec6bd1a1e34442328bf28d7b1c9435e8bf88e4b11a42318d248e3312dc26685888c8b089c108453183ae14c20dfc021037d0a5614a80ec8a63088c1268530820719140e58103006d15ae24e856a8153028c22780bf01511c162d987038af215d418a80888df7132c24784ed01791bae27a84348b5f0dfc1be848f0b5d1576230855c8c6b090c25a41b9803606e21d3c44b074d164e0368592828318ac0a0418d8c5606322ccc3c30b310a0e00d828280b70d6c02d45c98a9617222f6c54b0bd91876006861c81ab01ac31a40cd81aa008406643bb804a0eea374c06d00de3192373c063067d19b6336859c8d9f094404946b385261712357c423072d1ab62a58b7686b3079c1ac422980c208a2212c06f045608442bc857707e6014204fc069084a008c04f452b804614aa314c5b30a751736117857a8a3f1adc6ed83850c5206ca25dc39d05c6385433e84ba8373173428f81db01c2088c0dc46a1842a0c9234fc1dd038906e60dc80928d27150414985a68d2310ac0aa46818a96) (ReplayFast.packedGroup 6 0x13b405e449781ea2f9a249c3ef13aa04ca248c5450a9a313a0c6c069004605aa07dc52b00de03ec080875f03f60d7c07c83350996063201cc063001e012c01c80a4825b102409681d486bb12641ae409784be019c107809701a112362398e7d0375122601481c28137009404d40b5875a14ec24c80b488df072c0e88bfa85932cbc1648b2088cf001408b424b996632ec2308cae8473092c11c8d5c88cb1244249862888a30a8426e81cd08ce1c2a20cc3cf03220e5a080c4190201112e2308eac888f182c5ac442d88961164067441d883a0f4a1edc06305cd0d5e1ab84d706130d5c1ed8309010d0ce600f8df284d710b413542f785ee0a72061c44f018506f60e281ab038606f40d4426384c60dac19c81c6888b11542bc40db81020fd411a80a50856036c2bc42a3834a0a8c23e443b83d606a220fc0f3181910560798c9688172e740798ba485670acc2c54031855200c21dcc51d1c55013e0f3804e81c713cc1dc84b701c601a406584cd07a50ee627986ec867b127c24d81958a3a14541bf840081db13bc22480bc8177088c0498333067a084a042c49d0af9016627a8194809f042400d83b9001a013c02c84550cd602ec04280ec868f075430984ab0101030e0618346850b047404084ef07ea004409980ff0702125c71c80bc83eb0a140fa834b04cd07f61428267069607f219ac423023d06f60de833480ab08ac02a8211041e06b42f48285066d0ffe38081ac87d31bb408c43cd8e8a14da1e0c5531ae90bb60358211041e0bcc17683c0879710542af85608793151c61e40339c2a19f41c2803306d90f162a38b6e87830934049415f873a12a40af40b3836602cc01a40c5853a031410843bb850e1a5210dc3d3079e01b410d43b780323ada1dac34906aa09b2076c28701d90eae19e8476872315d43a78578869b0d3423b40b5816a37dc391800105ba195432c438d8702129c1bd4379892202f21b9c30b01250d8616e809285270a4c29c85d286bb0edc1bf421b89e6060a0a2c14516fe316c10d8c6086af1ccc735434f88a202f204bc455012d0cfe25082df0af90cde182832f01250cd619a802c865716cc2cd432786be1d7c06f813286470e3422583be8607127422580bc85c305e408842d18926045a165cbd9039e2f92164c1cd16450a0627c848284d7107c05e419f8d62067a134c7651986338c2348be284b703dc5e2424b8aba34d42328c068473138c69c42198472086427e8444847335fc6c38465183d086660f84fd187905160a2821d042e31da0a2cb8704322e02097c259019a0514109820f03860af41b7812e83c70bb427f41df83be078c0494237876a0df2118c5c904d617742a48d548453102c35a86bb0d521b5c1b883c50491088670581b2843f073c368420381ea2f6a016c02d0add068e01686ce832b00b42d74193805a0dca0c8c02d0df5063e0168724831b00b4379409b805a026a0c2c02d0b2505fe016822882eb00b4373416b805a0cfa073c02d01cd0596016823082bb00b40ae414f805a096a0a6c02d0c35051e01685a0828300b419b413d805a0882097c02d0a5904b60168146823f00b43174113805a0612087c02d043d00c6016803081bf00b406f40c5805a031205ec02d0179024e016809282030fa4087800307a502c601680b1021e197c1c880050201043e1d483e906f9040637d83d681f70fbc002800106be38c41be40f9805a0fbc1c0837b000600041d683ab075207ec19f875f017a133c2ba857b051e174a058c00306f20f4a057c06902d5025e04b828c814701940bf86e48143044c1688128811b141c326408b87de0d7c001837c80f7003406c40798016130203bc0690d7101d62cb857880ab08ac0d4404d8a921742016c02d009a03cc514402d809a00b409e8a48809b00b409e8076807700041bf402f801a1daa016c02d0076063c0c88357069e00bc002814c805f00b401d818f03260a6c088402d832a063c1b0834f0776092c016801f00d2012411c80ce805b064c0c7802d08f2044c013802f009a2abc23d8a96809b064c0c784790226009c026847b01ea28da026c55515b900be54f855515f500b61b0834f0776099c290851306ba06540c883570a36064c016843b0906013430e800b001211bc11b81a3005e2a7c50386cb1452299c122821710d61e3408087ac805f0d741ab8361069e03d40178a1e809b00b429085130876120c12583bb06ba06540c883570a360d841a7804d0592003c237816506c20d740fa834f04ce01e402a802f1452299c0e58075048a281a03ac1910326204c3c481010f5101361dd824b005a1484289843b0906068c1b0834f04ce01540268555137d0156289834f08ee2acc2a68aa90846168a026c18f005a000c1b0834f0776099c0c8804d05c2052c03b835d032a063c0c8835706c20d3c50386cb0d8e091406b873f025e1d22026c18f03260d740ca819106ae0d841a7802f140e1b2c12280d70e721cfc3a4876102761da407d812d01f213ac195867502e900be07a8555147500b60c985210a26063c01682af0e3900b61b0834f0776099c12585210a2606540c781910a4a064c38e802d00c60b2405180071bf601541e38027021e2a4c53d89ff134e0ef42888245011600bc3b3402d86c20d3c1dd8267005a0634125835706c208f402680751d6e050203bc0f501ee))) (q (ReplayFast.packedGroup 6 0x184c65843c1878235420f4c1e91c0d17ae31985eb0aa236ca013c0270ed518ce2aa85ea8c5f154c627462b8b6602d213bc1ab04ee06b2312c5570aa634ea30fc5531ad118762a780f318a5186e2ab854f0aa635ca309c5570aa632fa305c5531aed17de2a4855319ed174e2a7855319f9134617a806b02b212a426843b586aa0ed22cfc553183108f62ab8b5e827304e411e42878a3a0a1a27cc3ef0e050cd61f7833488af095427c42ff8ba60bfa226c44d0bed02a600080a8851b0fbc2bd40db8072036a086c5530a9e34ba047c0f517bd0116086842f018e019c12f80230b3e03441078457008a023c14644018b6a10020f1c0f309e902c621680b0813305e40f1814b01321a9a19fc33f020d0d5e19c8356816305e4058454181ea2c92140c4650501067e2a08399033d182607b84f48bd3368c07a8c3282a709bc19d84d102a5179623d82288bc303d4604403f807e10ca2efc0f5181517760798c30851718b414586288b8303dc2e045db98e2007463c437586ea1aea1c5c38b0b9517560e584e6812f007c04b4519842e072c28c80e4812f10ac04b807689c7073c27145d1873e00ca2dcc5b9086d173e0e58057073e02ca164c0f50591037e00883f104fe05b406f837c8b93003419345c587de00522e0c0f3184916be0798c088193085c06445ad89da325a2d4c06704be083a2d0c00d1bc9040e1cf805702061ad21b0c0250576071c0e2858508fe12e40ff800d00a60d821b2c02906ca10322cec4b903fd164e19785918b6615da2c5c2590c750ea612c8502869f101c1cc83a880a3014414e426b84d60d3a2c1c29f0e2a137a05ac7231bee02d434645758c5a1a2431443eb8e1a0faa29cc0f5179113d617384ed0aa60ffa276c0f517ad135e2a98549193d0b9e1ff8553192d018603082e6854f018415343eb8bbe0faa253c62518d1126e0e4862c89131184368436584b200a402c836509121304253449982de18e40aa447f8222179408b447187f20dea229c2bb06b10ece1d9862c889311ec32444338c5a170408343ff87fe32321b0c12506c1107620e86a2884711ec1d085cf083b114c362439781ce0bbc1cb441988f6126a1ffc0f517950fde1cf82f8833b1b143a2819c87d71adc6ed83870e3606d21d4c629065617842ed438b88f6318a1bcc32902920dda18ac4ed06f1023627a808d086508ee11d868e847b0c5411e866502410dfe20d84d686bb113422b808a866b23e43af83350af10d362bc8575066b0c5405542ff8e76022c2c842918a16143423840a181420462078c01f05fd024614884550122010c0784295801a19aa143c659031a00041ae423b8002196211bc0110d8106c600786c083271cb4049418f8a2e147423883a906fe0dec00084490cc106361d68246830b01b40c6806d030a0f4a0c6c3f307d612640c9410181f20fbc08081910ebe0f3c001838b026505d627684f5079d05ae034841c828b05941ff8510816339ac03281a5019e0a1c0d8408d88fe02f201dc3f7046d00762c180f7004e0cd420c818f00da007463f854b193d0076211816b004e05d419a8419018202c429c8e4d0902115c1a6828f031e01b400e818d0b060a5401d81450b1615540368b81166a316c3748ba118ee072c04641458476007407b8b3718ba2e8c5c1814501ae1d4c0e58c670b170aec1c7434d8b8a0d3431944198846393423f8481018202c422b80bd031e01b4013858307e6106407c852d0846393423f8481018202c422b80bd07e60f3c251818f00da160c23c83990da603d407b8bd28b07063c036806f0ade107e20f8c728adf15bc2aa857381e631022b7c555192d14e629c86b2851f06a42d4828e8adb15b46e085551ab115b62a3854b1ac102c6211859f0162166a2b0c47704ce168a2afc3f307d602f22aecc1b01e6320229fcb3901e62cb229dc25b181914de5e780f7187914b607b80f5178d14ae69a852581ea301a290c0f504b5146e07a80f7179d144e230861f04910d3e0608e4d09020d3a0b5c003000205aa058c3ab0846116c27886af000a0f5a01dc423075a02c401d865e851f390411e828f0b3d02c621180b08a23075c0ec80928a0f01a427fc3ef09261d7c1c08e3908e1134e2be82d1867e0b421b0c37f09a60df2145c28b06c106060348077015e10ac26681a5043a060425b404d809a17442a3856c89fb176408b44f9849a0ba404944eb89ea033a17cc46105f10e5e1748067007b00f4049436586ca18e41cb42e58cf61a0c172437380121b02197c32f06e5087600f80d2811b0f7c10e808d0e4113a61fa80768213077c08444e387461752270c5651c7513763a683d507e602f226bc427017912e616d870e876b0ed424343938aaa155c6bd42478d2614ea02cc029001a091c1d784b900b20e4a25cc0ff0cc108a623082288177089c05d40a38a1e028a086c023021902a600280a884eb12e413a44c982ba1daa026c3c300991306126859c854b002c15244a985d21912141c00b0505031e21780c681db13340764459899e01420c4c0250576045a075c45901d5059e0b38287031209ba253c1ff02e60b3c37a445b89ea13dc2cd444588b61112110cccf044232aa250ce1d0b59126e23085ca88df126c08b433199ca0b2e07a8bec8307192c670414989e60cc40a4818285930b2423782ca893f0a3c2d54499899a) (q (ReplayFast.packedGroup 6 0x3dc27a823d85ea01ac01282bb038a09540e3411f80b20e0c08f80f50922086e07a80f7005a2f420f0c1e10aa608f20f0cb6b0aaa2d42008c06f03c2004202cc059049a086c6cd858b0aaa34fa10dc24d00b2086c6bc858b0aaa34c210dc241004a162c32880df0436050e1f7814283c309641a1821305de0a6c0f0839a8483090439b8651004a0aec0e3808b0437086c32d86808437196c6a3408b804a08dc1f7839106ba12ac1e983cf0116086c0018e39062a1392120c259096a0af400286090023096410982ef0a5e0d0c25a80110d3209042b284c107ca1c7a15ec259096a04bc304403f807e1262126c059003a093415e85fe805300a432f85030b2e02d215ec2bd0aa60af412680590aaa00742ef42bd849a016419682bc871f03d4611432d8aae15a215ec01d019d09361d4805882d301bc3968025057605a409a83a70389016602c824d057a15342a98d8e857b36842a78d90849b0164320824d1b3615346ca424d805a03dc29c411f80de09fa02cc11300b20af408f832c80b30cb40898059023f047c6c1854d1b01047e21b860880b300a428184370576093423f838f00b21672089c32d00521cb403784370226047c21086ed05760dbc1c783a788ae0312130c8f906ba09820a1c3a70285172671d871e8b7317dc66d854719a5130e2618cbf0a8e32da2dbc6130c66155466d45858b0a2ed42aa8bc08b0b15442a68bb6825f01bc09745798786155c1e044ef8a9615546e744d380da0c9a252c06b025d094e129849903c1127e036827e87370e6c04944878aaa2de222ac54d1b050d3e23d86e1069e1a8a219c3c516e110a660a8c5107e301ac05443499b162e3c6c483f11b0909fe13f834887e30fd408543e98af2042c2dc427f864e0d7c19a80010b6e16cc2cb848680af104c02b416d838e11fc25c81290a1a12541f441438932071a054c025025d004603183f104fe0a5411b842902da02a427781430022096406e442980c60fc413f8295046e05b405484ef0db9105e03785c8874f16cc1c8438b8a9a153c5b542f78a8e15145bc41e783ce10cc1ac42bd805219a432f818f0dd5099600e838b17d1074e0e9826484c30a3424f88f8848f0e2c670423f871633f2048c0910f29038e1d081d1083903463248da90a9a369a051c61b0bd5027e27780a28043129401080d1013e038c078cc410aa630c2071c021013e03c40f140d18042027c30480f1004101061c5864a804301042ff80410c12019401086270576115472540cf81ea30e2023c55518a603cc651404381ea30ba020c0430e5e038c02082bb004207140e3858503fe09841a9870705ed010e3ca80d1002a010401082bb038e07140218047019e032c16140d18082038c03d841700420aec0e381c50b0a07fc06880cb06dd038e0208795012201a401081350bda0aec1ac81c709a6005415e83a7048e047404080e3085208fa1d3c301074d17b60208021082e01ec15d81c701a210a4065823e808301a43ca82bb02f2010431342658bda35ac2f685471ae50246034842b04ca024403b456981ea3062285c54d0aa231fa068c06907ae0f4c26684b709e6142a067c069019e038c1eb40918042034404881c2877b05942bc43a7874e0ef2285c0690a1e10a437244eb8a16145424180a0886f01ac17a82bb0a060e3c12ac25501890fee10183ed8aaa19c21b9c555195903c60148e4b0c4e0aec0bc80f1071d0cb615d85030dde0cb42b4829c81ff006c1b94011802209fc07f8436834b19ac0d242bd87da05aa0b3c11d045e0fd40ea8167014d05a609a806f057a0504337409980de379417a80990e6105660b48158877703d433a8be0874b12d43b88730805b1cb415d84b50e6200940168e60841300441fd8209045e07541dd83a486930d7c0fd833506ba10da183c06f06920d54137830688ab05e4020c01905861be4092804109d6120a078c047058503b622a80ed01e11a4e07a86758aa62fba313c2bb02f211f41b786968307060c1c5c54d0715092e349824b0d1d11d60e784228497092c1c5cbef01ea339a125c4750d5e092c5f28be304d22f7417e8bec8497151c12587730d620e2c33a8cdc871709a4359862718be0e2c62e462780de12d406a81a3056a398414f86b9073a00cc384862701ea339235cc0f519851ace6718cc905fa33fa358ccdf198a33a4679839d089611ec67a424b8aaa32cc65a8caf04960e74756847b19791abe2aa84750d4e01bc357833506be1a642cb84b48d5f151c24b8cde8d4f080c659403d834600f22e6c3f50b991a661f7875f03f612dc28a85170d2b0c6c1c644758d5e1a9c23a86950d321ac42a68ce71996106468146b1998e33ec20c8ce08d5f33ac2a68cee8d4f1a9c67e8551197d1a9e2aa854d19711a66037833506ba01fa34accf90a9a3402349cbdf01ea3332347c68b19a10e160348de481670e840e780b307091a3607b83fe8d1703d45f0468980de37ea33ac0f517c919c607a8bee8cd71b8c078466780da0f8a332c55f07a50c8e000800506be124c191813284d709ac085466381ea2fda330cc370a9a30e232ccd510aaa36d2324c5530a9e370a038c6ff035a08ac038464596d215345b5463f81e6301231ec0f317e1174e2e9863e821b043468d854d1a39183630685470cc518ee0aa83ab065518de2ab85551b6d187e30f8d4a8c67) (ReplayFast.packedGroup 6 0x5ba097c06b096a0bd41218211042a0ac2080c243054503e600e8d5a81db088c179809280e3000c03840df8a3a03b205cc5790cb1023e00881f480b7016c008402180420042014c029174e0c74014c08f048e00a4666801d0c01023e3388553011d022600e80f902020fbc27c823b05fe09841aa8088811f1a2c04780f504c9023e014808e809f06240b440298172130c05c80110706013c1e1824b01be00a46818555197900a60c18029061a3834097813102820dcc653414188f6060c22583990c5a072407286a6826332ec2aa8d00825f332c2aa8cae81730e0c02783c30496037c05c812f0262340c2a38cf4826311ec0a0813102b2101c1bb858909460f64289415988c20e2435a86bb0d521b5c1b883d1049105066658547198902e60378183005e090c12e8169080e06240e4833103060e0c008814108f61b8418686bb0a0a383436b81b3044232a407b82490172316425181588313109c2d981070c5a1274181855f0bea13720a0ccc304d205020b4c3770c7613c41954141830611ac1cc87730c5218b462f82dd01aa00f2027c5b90c02050406f81830706013c23d81691982092c22583f707322d142ba850d077218ea0b4c47b0aa608a4665414199b2154c681404f809e335a06fc38301be0f0c1258183008204d609784970a8e19c2098c0f517d504be673854719bd047e0db82af0539037e34786930c01013e2a98d0080830fbc2d98705066a000c1c0402f82aa05bc213801b8c8e11da008c0110306006c2c58029809e339a00dc0110596006c020801100520fc42db40298c12006e0148041002200bc06f801b025e0fea06fc58b07da32bc5a18449073e1ad43548199197500be0088041003a023a014c011005e00a4300404f8aaa32ca017c011077600a60208029005e00441f8806d052a09fc261402f86c2013c01740298082004400e802906ca16da020c011048e0044020402d8b5e31c2008c011005a037c06841098aa60cb2016c02d0aae00b40088134815b04c418f826a805b00b405680f50b3d03fe07a8c14815b00442ef802d848200460168109002215546e340118282042408f802d002202b40b481e7003603fc2aa8dbb1b8a2e4415d839d0bc6085c0e281c9079a066a056c011005a047c0848141040202b40b4803f0aaa2dc46e28025038a07242468c4082d308042b640ad802200b408f810904020da401282bb015a07140e381ff06de12e4383818908fe0a7413d8eb702920f542b683f500290506084811f003a00b409dc5551b350426008802d023e04ec0a081091abd0506008802d023e04ec0848025057607140e48d5d0282355c1ac8b53091a30320a0c39d033a0a84606410980de1cb412c852f0686042410a8169038207240a0819b03ca19ec70085d1097a2db20b4c259032d04ee00e858b1a7d047e0168603005a047c0b48d5a823f05a40e1402d823e0044016813b0aaa05b607a8c56827704ec17c83f701ea0e742aa82bb16660d64624413b8aaa03d462a402d823e00b4008816d08c206842c580f718fa01b401282bb038a072409d8d6706b22d742468c1682770e7423580330416101c378829f07ae14d414e813b0c45068617c83f7073a162c07a8b2508a6303a0b6c0f50b1603dc5e2857f0851047e016811f01ea155400e8c2e823f00b400e858b0bc100b601681138aa203d42aa8c52805b044c07b80f5173600b45cb4113822603d410d8c128227004408980f701ea047c2a68c18823f00b408f847b17a9047e20983890a9a1ad408f86a9034216c2089c1130c8205a611e82bb004a071c0e2847f097201bc39683a6823f31fc0b48c9a81bf162c2ff408b8116154c1c98d32811718946bd40118022022c6c184551b02162c2aa8d3481170044045858b01ea301c2aa8c228117004407a80599842153461140118022016408f80df009e006c0b6808b0bfd05b606f8604823f15b406fc11f01be105c06840df823e0f2a02cc059002205b42c58383062a17fc06f825486470efc1ae8702862b00440b6858b0ad905b60b680110c09070e2a68d6082db08f4017c2bb004a05b2008c011005e047c0e180f505720af62aa855718710ae62cf8c0a83bf18dc15e41c3823e070a045c2bb0e6e022c0e341c3801a006c75b80f701ea2f142aa8bd6823f013c00d840d0682096415c81df05d20834116836b06c618e428784e10e3d00be008802f0146003400d8eb701ee038e2858c790aaa328a017c011001a006c72f86090022006c017401180b2004408f81c304a6038a186c6bf0e220d3a129c557026b155406740e3838608c40f080e304a616cc07b84f505761cdc09a809305d60a7418684de857b182c6a940e38782038c30f85530742074420e8d7681c7354c6a580e31aa1070e1c181c301be09b414dc5550527152c0a1c0f5189d037e06f827f000a050a136c0f5049b30442a38c1883870e0c0e1824d04ab09fc1f7800307020df4249852709f109362a585551ba2372427780e316ed070e1c1824d093e070a126c025057607140e485690a8e35bc6b18b57084635b20e1c0f718fa31d463d80e31669047e00880a3002201641c1811f03a60fbc13f8003000a0df41c084f9052616ec0e281c3057209b208fc38303a60c8c1f78261076a09fc207800309aa0e02008c0590706047c12c8011096a182208fc11f0483)))) (q (q (ReplayFast.packedGroup 6 0x16da046c27b078602d4140818f0212371c6dd8c411b8a034422880c708be11c4163808d0181042613d83c3016a042407b80f509ea050462442818a92070c62740b5816a0eb41408c41031e022418f82c7018218ac2408435017a03dc2388bd709960d5a143c0f51b890a0605a80890c56063607a80d0819f03d45b840b5831e02d400e80cf1b5215246e040cf831e02d400e80cf0a92050a05ac0b5031a169c1ad857d0caa0a1a13dc03103da031c014401f8672007a138c42700da12c41eb426b801a141a11dc0f5047509a617482ef0079098630f855704c1099e07a8c4884c3187c2aa8dac84b703cc5fc42559a42151c693418184be0602127c03119da372c2a98dab049e03dc0368c98849f372c2e882e50aaa359a123c0f51b7108fe5fd82fd180508f6150846908a209e46cc423597e603d468741678d3a344a08ec3d50d0a0f4a074c3b107a9030e07a8c04814f07542e683f5023a020426780a702ce03a406142239a461534693421f98de153463641f1971615345c440ad97fe1534602405189be014202ec0f51665008e02e8023018e09c4056842d0d9907be07a8b2e83db00c411f41e98086366a0f3cdc301ea314a0e7c3db1665070e07a8dc0807700ec6be41a5871e360a0c3c26b177d027e2d9846508b6120a00fc01f02f213ac184809f096505ae018801482b309442c941558a8e328a069c023085e034a024c179009104fe2a68c3e827b16fc62941378a921402099c0f51b7d015616d81a68097002c02a40398072012a095c0f5025501e607a8079164904ae07b8b1e821f03d403ccc151812305c23a8c0e807703d460e4031807600c4115815d01b201e4087806f0e4e0ca4254807f0256069c09e82db059e11fa095c2a903d2137a03fc06f095208ac3938097049e053c15481a703de109403f840502d5043e01d80310456036430480db81b60b9a03cc22b00160a940f68079035a0aac26f81a5030e0bbc12e850881df14b42ae40d985ea185a018c03b02fe00c406c827b01dd03c607a80be81df0794076c0f3050100c601880ef0d1a03dc26b40318076070c03582f5009a12d410880ed04ba00c2077c1e71b4a154c6e040db81e603c206cc06f0952134439884b504460cec049803180620ad473040bf97ae151c5e7407b85ea01ac0a8404b801e012a01dc0d900f600ec052c0f500af30642a68c12809702fc052804b046a37a402b40d98c0a01ee01d82bd00f6036c077824c80f70af42bf803b00f6043c00580d901de306411d85471822305c095847b181e04cc11c85cb180d04ce269825a821f01ec15e857f0076043c0778c1504762c941fb8c16821f00ec087852500f5043e03d82bd003a15fc01d81af0026098413380ef182a08ec5928c1708ea303c07b810f178903be07a807b857a00ec6068d611aba01ec11c8d350a8e3564077800b076e0bca095c00b060607c2077cd5f0afe03e40d78b53073e110410f8ead080e355c23c832b04aa055409b813f086101ee01d82bd181a004c077807b0ada134c17940ef857a004c00e82610ad9015e22280ee8077015c095800b00760af42aa83b7044104ae15e812b003a015c120412b807604ac00980570aaa04ca095c03b0aaa04ac02b813398aa308c5998c2f07ee315a095c555007604ac07a823c82570af42aa803b04c20a4a02bc0f500770af409985551882105415e81590ade00ec0598057000215546cd8dc516e211a41cf847308821aac2038367039e36ec2b682950c0902ce2aa8c4080af04ac01d82bd035e15546cd8dc516e211a423984410d56101c35b85c31bb6091c1c280570166370c6dd81550ad900ee01d85551882105400583b7057900ee15e803b02670074301403b857a09a460d8281049204cc036803a85030f2462042698aaa360c20a82bd00da09242b6403b802601041f7803b0a0e0e04148818b090904ce009813307de124c1df83810a2e38f20f5c11705020442087c38500da09a4087815102960f1c258817b051e07ac2b041ed855207b2181c2a903de06aa17fc0f505710af615e824b8596092a17bc521083d0bce0798c7285970af42cf80f50bfd0af615e80f50bf90a56195863b027e13dc28680a084ff0ffc07b85dc84f7146c2a3827781ee13b2135c0f5173d099e0098277061e099a134c29905d6188436c872884cf17bc26d838083d30a2419b41a5812605940f4417781e630ba0acc00b076d05560aa817702b20d6c13340df885601dc05780df03490996009826187de124c020813306460e0212ac42b015e1a4419584f1075504de1a88629026e041a125c5df1a9109261f7810e848f2efc7358c96816305e401180c7085e02c2120c555047b1544629423b98120074609421b80da086a114c42b0c75088607b8bd6843b15cc64b421b87ae12c431d41f183e20212105c2f716ee15345ba41ff8b320ffa0facb8f0a8e2e320f3c5490a8e36a20f2cc970a8e324a076c06b034603b20e1c06b044e18c20e0c4df030f16ac202851708da17ca024c067043a0124227818681db084c076820e8363142c63c41a188f6144a07cc0f91a7d06765af854716ad066607b8b3c817f06640d88081017e0292042c62d010a041a0ccc0db01020294343811c832f158c355416982f2007c088415982ca10ec133414180d612d417a82430d420842098c15509f6) (q (ReplayFast.packedGroup 6 0x12ec5b0835f0a7e12d42cb83348067014c0188045003a2d8c0298b6d00620114029806100822d8401880450b66005c014808500de00bc121825d00e608b4102828b073200cc33d86830b06047a039c32905d203aa030c053078a0032029c0530062005c01480850256036425a821504860c940f740538062011400e808501ea014c5948041164e00bc12e824300de018406a82f50436068c0c482cf018901860cc80f7167e0c3417c8e0d0732126c0d9405381ea00342a38b30801b014c067805301ea014c0798c970062005c0148053008a02140378731096a08541218dc51c920c9433c8dbb1bb607e400681b3014a086a029cc410062073c5be8b330032011400e8c2f002e00a4042806f00c201cc25d8c4901ee2f5c029809f005e035408b82b5034501ce018808516660064611809d046e0032030c073001b011400e81e900ba02140378dfb001a005c014807b00c237046c18c410582371203dc1f517262df41608b9480c3050c042816d01ee11ec07a8c23017e0f7c39883a518aa0c4c28984a300f5011602280cb00c21a92065c54d008a15cc030c0f7008b03442a3854d010a005c01080450b2a03045ba404581a2153404280170042032c183806101fe0e9402240ff810a03442a68017004203045e880f51929034600b80d1010a008406085ac81a3079c08683ca819702140108017009a03040ff80cb0aa61872065c0170cc20134042802101fe030603584b505ea036406a8409044a054a041c16f06660302022c1551939005e04280170302032c0228c3f01ee02645e84045810a005c0c080cb01ea021407980991929005e065808501a204f412f80450106005c5bd855316f9020e04280830aa6152458e81d516ed020e0428b6b1636151c0ea8b66808b03442de80d1008a019e09b862f1869011604280670b42032c068813d0b5208540ab82ef05ea097c02280210182020c2a983ff01ee30c2041cc39180a2fbc6118c2f18920f7404140d1810a06340ab82f503c5005e00b82a6819715fc06580d101961534092808501e6026464b41258196153462040cb81ea0214065810d01ce1534599801701ee0ad409182e117ad04362a2854d0285039e0738397045a053c06e40e78e4e039c19440cb8a9a153c2bf808500ce00841c5810d0ba601342d08d7b1872118c6db8db5058a11441508dad024a032c1cb8403042608b40a740cb8afe0d2c22188bb0b1a163c45b887901960ad409182c2824b019c1fe8299055a100c0f982d9042a067a07fc0f303fd02ce1c586450aa62de2057c06f0cda168a04ec26b082d0256066801080a704942ba8053067d023e1ce81cd097a00cc7008e0d0de237d40cd81f7036a148c29a82bf012a0bec139832108721282042c0b3013a021404785ff16a602bc036841e815f18142ff801d006232cc60680af1aae08f46ae40af8bfe15b43028019000e007404f8c0d01e631cc13881dd043502960e48188811f027404280310406023c04e80fe811f06740598369013a021401880a504b62d7c00e854716ae02bc14f80f7166a01b41388281045218ec01f8189053a023c17880c0815f027412d801d169e0214059846104f22d5404e8b5f0a8e2d5c12d801d169e02cc23080f7166a01b410d8b5d03c2101c23d83750dc1029623081d3070602940578279034203d400c80070a42093460782710436027c0eec229031200fc32141a180da1482057c0a5042e01dc05781dd07b2128c0d0421781ea006412681dd08320be460783990aea00fc168862883c3118425185f907aa1b0c1ec84be83bb0a8460b41d3814a15fc11d419d813a0bfa059c09d04960274059854116a502ce29580b3019309b42b640b3801a09ac26982f6813b155402e8085033a027412985fe813b155401883db03a603240ee80b30c0a2e446738077042e0f6404e8dc4816702cc0eec555006203d407b824117de2df45eb801d00ee10ac10b8271185e0f6431d8083189103262aa83db003200c4014810501ea03dc1208b9f16fa2f5c75b801d019201b41388c490c7600fc04f8643031104162aa8c410aaa03cc64b8031005215543028b91177e007412280c91b3637146dd821b020a16cc203851f0cf1074e0e986670349074e13b821c833b152c2aa8c4f0a9615540e140858412078404281d3012200441418085033a155435640858412008410480850506096a042c1dd03c20824159803904ea00740428287003a09920eec1e104120acc0ee81db04b6007413d81650a220aac31082878502155402ec05d16e10a065ae8b55169e2d6c5a98419169909ee12d87370411096e2238551090d078610481e105060082104c17303db15540ddcd2702e6155406141af81ee096a0c7c0fb02e7042468341318c7a3192084c0f517e103ee2a8869b1a4503ae2c884ad02150306098847702dd02d60dd8286811b023405a8c39003a314c0448490816b023405a808d0e6a030404481d28183023439a80fb0181031e07a8604818303d41e540b5803a1cd2046c54f011a314c07a8648811b02d41e180c1011a0ebc0c781af006205cc2a480c7008a04246248b3318ae313c5cf820901d62df42b58c5501ae178c3ab4109816a0f0c060808d075e063c1cc8109050d063e0e681cb16e504260dd86790b8e03d46e386c51b75031e1e182ca818300c40f68029008a) (ReplayFast.packedGroup 6 0x12ca021c00f0026005c18b81610aee10042bd403b8032005c01d804b0aaa017402f8113003a010a02fc605003a366a02ec0190096017c012801b00ba155401280f505761a7c62b8c550832312202fc04b0aaa001400b82490349012e0028017049214ac025805f003a0186063805680bf1904604857f01ea03e2025c019004a001400d804b00bb181439b865301260aec17582ab0539012e00b8249004a03d415d8c170d3e11ec11c85cb181d0066018801902e6006401881ec800b00c4035806d00660aec02581d70006026c02f806500d601b4002801b002e0024015805d08ce044423c817d02f6059428881ad062215ec2bb83d9080a16d40e3844d04c2018405e83f90bae022c0af865080c30c04247819480bb012c02f806d000a000c00d8017001200ac094833d092a04640bd81448097001400181bc80370acc00d806b00da00c4019401b8062006c0ec82d5059e012c730803280b7349c2a98d16809b349c2aa8d068097006c0ec8031059e0b6c0258209003a005c124816900620574115811104220de40a4840702420f6411a80090916059a025c01700360b3c16d816903b20d6c1a5803104de03ec0b9822b0e4d006e018801900360822019c0330cc6155c08440338c32341a00dc0250ce5006600b822b01b1005e00d801700960064005825501ea00ca025c01b0032005c3068045804214c403784a90566064a005c02100de14bc00582b3017500f60bb8c8a8037006c07b80ec8037006400d802f01e20792017c12f0011006e01881348033032414d856c802f006400b8009006216e40e580670462006c12181b30cfe19dc32e821501b2078a00dc23100ce12d40f14019809a08c4054804d046209640178020802f005c2a985491a59005e68e85471a31002600480190036151c00b8da901ea019a00dc019002e002403380f51b49006600b800900ce154c00b85490385005e042803d00b6012c00b805d008a154c00d807b00e2018400c808304ce36ea041c1f30765006600c802880c301c4025802900c2367400cc14100310186030807080330d2c00c809c80f701ec02e80830aa6069203dc085007a016c02580170052006c02e8553008a0064043809500f5027615a8123022e1764088409580320e0c06a84b50282068c6dd82b5024607aa043c08700ba154c07a8c550bca315a043c05d010a154c01e805b0096005c0c3408380b600f41f1401b803601742a980090b0203d4693405d80ba006c0048d1700360024040c0f50b0101ee03d826902460ad416182ef09f901ee109808100e501760048031002e017401e808500f6084410a8213048600a419285e88103006409182b508fd01ee04282f5001209fa038c26900e501760188045007a0214038807300ba08b4185859080bb068c02e40738422084c11681a280e300c4022805b007a0214030c35303e6017408382d905a603ac102829c80bb020c109405b801201742a98b65001203d42de403d807a154c004808500d609fa01ec009010a01ac27a80f70ae5006e00480850042006c0ae822b01c202cc06682590c0e10342528509052e01c200dc085004200240268259003600be00282070682098c288822705d2083200dc085001202a4026400b804214bc12c8213029a19b40ad4009810a002c004817f004100260058009005e0f6c00d403397fa151c602402f8016021409680a7002e014a005c0090016018407a8b2300c203d401e800b0012021404e803300b6011400e802f01ea2fd435e823e80c300f40058009010a01bc6938b470a9a02740198d231a1e005c014801d005e344c68f84bd1c022fe40798c6901b2150c692405b810a00f40058009013a2fca01ec00b001200f430a8d20807b00240058547001b030c693400b810a01bc01085310076002c105852f04b2003406e850f084e05342e4400b83b606e400581ab00b60b3412b81be807714c4037860704561c9c194814700760cbc0ec81c1034d00ee11584110be500ce00584c880372d242a38b4a801b01bc04a852f04b203740a6801b015d002601d800d010a002417a803300c20214006803b00120bd407a80338a8e14da004c031008a00ec0048017003a00342a3803300520214037832901ba085412182510ee20c9409c839500e600f46148c3d18860f8c14e8219189a0abc23d83eb0daa117201ec00d010a0ca4004803b006203743b88215002e151c121803d01ea0182039c08501ba128c1a2856706ed018607981e4807b0e5401880291cc20abc0db867f0cee39240994009806600243448084807700cc0188045002e0214017803d013a00c4014803b028203ba01ec08500620114019802f002e014c006802900de00f425d8073187603dc6228c47179a11ec13880d50b0e0bd425a83ab010e103c0a8834500c2144a039c031008a021400b803300de00a401e84bb005e014c12382a101e611a407a806f192203542c380d905ea021c10a81511d0601861ec80610b1100f60428031008a00cc0178017007a00bc00e80310052309c03782e30cfa00bc00e8c2501ee30b4230837107b216240908bc900c312d4255834c807b00c4014801d01ea364c11e8d96805f01bc017803d03e6013a01ec25d00de00f411681590651014e00e834701020fd4117842707d100ce0298031002e011400e8029010a01bc019843316c6))) (q (ReplayFast.packedGroup 6 0x13cc2d1859b051215c40508001004a07f429981a9022a00a408d803703960744635400d803a15fc07b85db0aaa322a005c007000a002c2a880468017015c07981b0800f005c037800b09fe001c0028019002603cc022806f001202b402c801b0ba2003200cc0270017005c0038045014e0024015800b0112005401880ad01ea088a005c017000e01140538005001200ac00c800b002603cc0b58045000e02b200dc01b0011004e022806f0012087c009801b80620b940c1401980020114003806f000a005c004802b01ce0d2c15a807f0306006410f81cb05ca17c400983ef0ebe07ec074818b0a2a13ac238848307320c6421f401981e603dc003813f1881004e00480130a9a32242e88c828027002464285d11915002e00b83ef00de047428b80e8800f01bc0038017056a01c2003c0070026001400581af094d001e004802b012e005c037800700020c9c00280ee802700240158097003200a403782e50be2072c00b8053003a00142e8840b00362e1427180d7190e00d400983990c520b74038401b80de0074004802b012e006401482e50ba21702009c06f009e005a003c019002e0024015809700a6007403780050ed6001c06e807308fe049c16d82df020e00541f7835f08361a541bf4007802e001c3b580090056025c0298019003604840a480128037005c004802b0b89001e3b58019002e0024015809700a601bc107800700290066004802b012e01bc002801702ba08ac107821104ba006c00c86db06f10066088811900321b7a00dc017045600240158297034e0b3c0ac86fc80330b5c02a400f804a194c39b8093056e003a009c01d002e046408884950906116c2b88174801f1cdc28881c4801b30bc2a68c2a800b006c002802f0031001600682150012006400f819b0cf6184433c864f0b86005c00d822f0402004c007806d07860014010855b007615fc00e802300662e2c2ac8d1501ae193403e86c90ba200d421e84c707c1008e002800d042a008400780190026006c00b822f003e066c33d86790c9e00ec2c380d500da12d417a807104ba103c15a8023018a1af4162882f0bf6213a01dc611001207c401f854d00762eaa01fc0090c222eb401dc0d70c9a0f642c484070c6a02da00fc0190012072c0028021001e004c00d81d1003e030400b401f839201b4004802b04e200ec1648d1e80370064007806d00120014010801f04e2006c0e481d1039600ec68485551a5100ee00b85b30c5a14f40c4849d0cc9006e00f8019000a00840068215033619e46ed801b0aaa00cc07281ba8067003410a80090032066c33c8ddb0cf6003c00e801300da0014010801717762eb42e881b517720abc011401b801a08540048019033619ec007801f003a004c03680050042005c0198ba91762006c2e882af00462eba019c005004205cc00b800f0026007c00682150032006c1578023033600742bf852b0cf2376c2e186b70012173c11d8d3e804701b41af83ef0ebe134c20d84af00020dfc180837b032211ba00fc013003200240028021001a08542c2818f0396197433c8ddb0366091403040138032003c0028021001a085400b8013003e063c00d82af02d211f40118495030a1902011c0090032003410a865d0cf21adc00d82af02020ac200fc099001d006e2ea80088033003c00280290026060a007c005001e16dc007801904fa019400d4019801e006400481cb001a085432e86791bb606cc122824a8037006400481cb001a085432e86791bb606cc12186b709ce0abc00780a302f20a8c0698650801f006401780050052003c2e94019800a0084040805a801f003400b822f001200ac12f8048801b0364006800f02261812007c0d900c2003600280d9001e01b400480130052004400680190036007c684804d1a1607442118d0c803f006c07e8017001215fc2ad801f011e35946ab83f7049d007e00d8009003a00ac011801f00f23572011c017004634dc00e8017001200ac0208078804734d40208d56803f005c00e80090742007c6af8d3502e20fbc3af828d055e116405587010539007e294810f0011006600e80090056341469f80190a5201e200cc01b1a810036007801d0aaa07a42aa800f000a004c008800d0aaa003c0048005002600a400c8519030d0066002800f002600a42aa857f00da061c00481cb0aaa005c07286830cfe38542e88677016a310400c828516f9006600480170ab636341a483a10d45004e00b8009005613a406f400f81b2028c06c80050b6e0024015800501b2003c01981cb002600642ff81df017203d400d82610912022c15c85550119006600280d900260024015800f006617fc00c801b802e042c2c884d90b6600fc02840198ca2002413081df08ea02e2009c0d90032004c2ff401980ca05e400b8009005602c419c80228027077c004802b0ca2004c00f808a802700241fb80b8801f189c0084007802e0fbc03a835e800b005c00d8019000a08ac1764005803200940028007003200ec0518737003600943298093002e059400480130116003c182830b034e15dc2bd8591039216941ec82610746065c2f3400f8076028c00b801b00321cdc0b280250ca6024c0218005029605440be800f077a1334259400f800a00ec05180170036006439b8165004a194c0498043029605f40078151002616d40b1857b0c1e) (q (ReplayFast.packedGroup 4 0x5c00480110016003400380608017005c0008069001200440018007000a002c006c00f04660aac0d6400b81c603cc1204009800a0024009800702e50026003800505ee00040318069000e001400d40018016001400b800907a60f54074841b0a2a0c6c00084cf003a23e42d9838c8003001400080ee80130004002801707de03ba000c00b00020f5400280e9099e00541e9840700ee00740038017003e00e40148019001214ec2aa8221188100260068008803f002c00083d5000a03a42678015000e007403b83d3080e002400c80310052007c29d800d81ea040c006401f8016000403b8005000e0f5407484cf002a006400dc0170aaa09dc0824015802e008400782330af5000600483690016001c002801700560fd40008091070a005401880198262004e2aa863f18dd0006000800b003a001c002802d0aaa00f2006c13b1a7d000600080070016005c00283f307b2002401585d1073e122c341836d080e1aac1eb86b7070e11e400684b70a1a13c427985a30b36090c14485710142009402680130366072c014401383fa14cc32b81a8801b004c00b4001800e002c00b83f307b200140048001001a122c20383d70027131419540018016005c003800507e60f64004802b001a0e7c245836d080e03dc35583d707ce170c25b850d09e2) (ReplayFast.packedGroup 0 0xc00080050c11000e000800501b5000600080690006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23648 : (runProg 6 (evenMask 217) (s23648,get4 s23648 0) p23648).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h53 h74 h75 h89 h105 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u57 := (R u53 (R u49 Z2499 49) 53)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have good : Claims4 f s23648 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5303,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1042,Z6134,Z1042,Z1042⟩,⟨Z1972,(R (R Z7224 u74 74) u122 122),Z1972,Z1972⟩,(R u53 Z3120 53)⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z5531,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1221 32),Z6418,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u75 Z2233 75),(R Z7446 u105 105),(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3500⟩,⟨⟨Z472,Z5742,Z472,Z472⟩,⟨(R u32 Z1534 32),Z6660,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2456 48),(R (R Z7565 u122 122) u125 125),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3830⟩,⟨⟨(R u75 Z768 75),Z5867,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R Z1763 u97 97) u114 114),Z6934,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u53 Z2789 53),(R Z7750 u105 105),(R u53 Z2789 53),(R u53 Z2789 53)⟩,Z4903⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5351,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1121,(R Z6194 u74 74),Z1121,Z1121⟩,⟨Z2014,(R Z7253 u74 74),Z2014,Z2014⟩,(R Z3261 u125 125)⟩,⟨⟨Z294,Z5573,Z294,Z294⟩,⟨Z1327,(R Z6468 u105 105),Z1327,Z1327⟩,⟨(R u112 Z2287 112),(R Z7483 u122 122),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3617⟩,⟨⟨Z591,Z5771,Z591,Z591⟩,⟨(R u32 Z1577 32),(R Z6750 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2483 112),(R Z7613 u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3868⟩,⟨⟨Z920,Z5980,Z920,Z920⟩,⟨Z1828,Z7070,Z1828,Z1828⟩,⟨(R Z2838 u115 115),(R Z7793 u125 125),(R Z2838 u115 115),(R Z2838 u115 115)⟩,Z5062⟩⟩,⟨⟨⟨Z178,Z5380,Z178,Z178⟩,⟨Z1147,Z6302,Z1147,Z1147⟩,⟨(R u48 Z2045 48),(R (R (R Z7277 u74 74) u105 105) u125 125),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3339⟩,⟨⟨Z334,Z5652,Z334,Z334⟩,⟨(R u32 Z1419 32),Z6552,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2360 48),Z7523,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3654⟩,⟨⟨Z647,Z5823,Z647,Z647⟩,⟨(R u32 Z1628 32),(R Z6792 u125 125),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R (R Z2678 u114 114) u115 115),Z7654,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z4760⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6030,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1870,(R Z7169 u125 125),Z1870,Z1870⟩,⟨Z2890,(R (R Z7826 u105 105) u125 125),Z2890,Z2890⟩,Z5146⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5414,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1191,Z6368,Z1191,Z1191⟩,⟨Z2144,Z7406,Z2144,Z2144⟩,Z3433⟩,⟨⟨Z375,Z5704,Z375,Z375⟩,⟨Z1466,(R Z6604 u105 105),Z1466,Z1466⟩,⟨(R u48 Z2405 48),(R Z7548 u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3759⟩,⟨⟨Z707,Z5842,Z707,Z707⟩,⟨(R u96 Z1655 96),(R Z6841 u105 105),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u53 Z2743 53),(R (R Z7672 u105 105) u125 125),(R u53 Z2743 53),(R u53 Z2743 53)⟩,Z4815⟩,⟨⟨Z1022,Z6080,Z1022,Z1022⟩,⟨Z1945,(R Z7207 u74 74),Z1945,Z1945⟩,Z3052,Z5229⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5308,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,Z6146,Z1076,Z1076⟩,⟨Z1989,(R Z7229 u74 74),Z1989,Z1989⟩,Z3180⟩,⟨⟨Z282,Z5541,Z282,Z282⟩,⟨(R u96 Z1236 96),Z6432,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2259 48),Z7457,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3515⟩,⟨⟨(R u75 Z545 75),Z5746,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1548 96),Z6676,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2471 48),Z7572,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3848⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5871,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6967,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2796,(R Z7762 u125 125),Z2796,Z2796⟩,Z4938⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5360,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1127,(R (R Z6206 u74 74) u105 105),Z1127,Z1127⟩,⟨Z2018,(R Z7260 u74 74),Z2018,Z2018⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z298,Z5580,Z298,Z298⟩,⟨(R u89 Z1335 89),Z6478,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2314,Z7491,Z2314,Z2314⟩,Z3632⟩,⟨⟨(R Z617 u74 74),Z5778,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1581 32),(R Z6755 u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2628,(R Z7622 u125 125),Z2628,Z2628⟩,Z3877⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5992,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1845,Z7095,Z1845,Z1845⟩,⟨Z2861,(R (R Z7802 u105 105) u125 125),Z2861,Z2861⟩,Z5074⟩⟩,⟨⟨⟨Z182,Z5393,Z182,Z182⟩,⟨Z1164,(R Z6322 u105 105),Z1164,Z1164⟩,⟨(R u112 Z2058 112),(R (R Z7282 u74 74) u125 125),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3357⟩,⟨⟨Z345,Z5669,Z345,Z345⟩,⟨(R u32 Z1431 32),(R Z6568 u125 125),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2364 48),(R Z7528 u122 122),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3671⟩,⟨⟨Z660,Z5827,Z660,Z660⟩,⟨(R u96 Z1643 96),Z6813,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u53 (R u49 Z2687 49) 53),(R Z7660 u105 105),(R u53 (R u49 Z2687 49) 53),(R u53 (R u49 Z2687 49) 53)⟩,Z4770⟩,⟨⟨Z989,Z6048,Z989,Z989⟩,⟨Z1901,(R Z7193 u74 74),Z1901,Z1901⟩,⟨Z2959,(R Z7836 u125 125),Z2959,Z2959⟩,Z5183⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5422,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1196,Z6380,Z1196,Z1196⟩,⟨Z2156,(R Z7416 u105 105),Z2156,Z2156⟩,Z3439⟩,⟨⟨Z380,Z5714,Z380,Z380⟩,⟨(R u89 Z1497 89),(R Z6620 u122 122),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u48 Z2410 48),Z7552,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3763⟩,⟨⟨Z724,Z5852,Z724,Z724⟩,⟨Z1712,Z6859,Z1712,Z1712⟩,⟨Z2750,(R Z7677 u125 125),Z2750,Z2750⟩,Z4825⟩,⟨⟨Z1027,(R Z6098 u125 125),Z1027,Z1027⟩,⟨Z1951,(R Z7211 u74 74),Z1951,Z1951⟩,Z3077,Z5257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5331,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1093 u81 81) u117 117),(R Z6160 u122 122),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1994,(R Z7233 u74 74),Z1994,Z1994⟩,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z286,Z5550,Z286,Z286⟩,⟨(R u96 Z1244 96),(R Z6448 u125 125),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2273 112),(R Z7468 u105 105),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3533⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z5752,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u96 Z1558 96),(R Z6692 u122 122),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2475 112),(R Z7594 u122 122),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3857⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5930,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7021 u105 105) u125 125),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2807,(R Z7775 u125 125),Z2807,Z2807⟩,Z5001⟩⟩,⟨⟨⟨Z160,Z5369,Z160,Z160⟩,⟨Z1134,(R Z6216 u74 74),Z1134,Z1134⟩,⟨Z2024,(R (R Z7265 u74 74) u105 105),Z2024,Z2024⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z309,Z5586,Z309,Z309⟩,⟨(R Z1385 u11 11),(R Z6488 u123 123),(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2336,Z7504,Z2336,Z2336⟩,Z3639⟩,⟨⟨Z622,Z5786,Z622,Z622⟩,⟨(R u96 Z1601 96),(R Z6759 u74 74),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2648,Z7643,Z2648,Z2648⟩,Z3883⟩,⟨⟨Z941,(R Z6002 u105 105),Z941,Z941⟩,⟨Z1852,Z7109,Z1852,Z1852⟩,⟨Z2866,(R Z7811 u125 125),Z2866,Z2866⟩,Z5106⟩⟩,⟨⟨⟨Z186,Z5402,Z186,Z186⟩,⟨Z1178,Z6336,Z1178,Z1178⟩,⟨(R u112 Z2067 112),(R (R Z7287 u74 74) u122 122),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3385⟩,⟨⟨Z349,Z5684,Z349,Z349⟩,⟨(R u96 Z1445 96),Z6578,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2378 112),(R Z7539 u105 105),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3684⟩,⟨⟨(R Z669 u73 73),Z5831,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1647 96),Z6821,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u53 (R u49 Z2694 49) 53),(R Z7664 u122 122),(R u53 (R u49 Z2694 49) 53),(R u53 (R u49 Z2694 49) 53)⟩,Z4779⟩,⟨⟨Z1005,Z6056,Z1005,Z1005⟩,⟨(R Z1919 u97 97),(R Z7198 u74 74),(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7848 u123 123) u125 125),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z5188⟩⟩,⟨⟨⟨Z244,Z5480,Z244,Z244⟩,⟨Z1200,(R Z6396 u123 123),Z1200,Z1200⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),Z7425,(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,Z3456⟩,⟨⟨Z405,Z5727,Z405,Z405⟩,⟨(R u89 Z1504 89),(R Z6634 u105 105),(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2430 112),Z7557,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3799⟩,⟨⟨(R Z745 u11 11),Z5856,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6868 u105 105) u125 125),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2776,(R Z7681 u125 125),Z2776,Z2776⟩,Z4860⟩,⟨⟨Z1031,Z6110,Z1031,Z1031⟩,⟨Z1957,(R Z7215 u74 74),Z1957,Z1957⟩,(R Z3103 u123 123),Z5269⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z5336,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨Z1102,(R Z6184 u74 74),Z1102,Z1102⟩,⟨Z2004,(R (R Z7237 u74 74) u125 125),Z2004,Z2004⟩,Z3232⟩,⟨⟨Z290,Z5569,Z290,Z290⟩,⟨(R u121 (R u89 Z1287 89) 121),Z6460,(R u121 (R u89 Z1287 89) 121),(R u121 (R u89 Z1287 89) 121)⟩,⟨(R u112 Z2280 112),(R Z7477 u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3575⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z5765,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1573 32),(R (R Z6712 u123 123) u125 125),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2479 112),Z7607,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3862⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5958,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1818,(R Z7039 u74 74),Z1818,Z1818⟩,⟨Z2833,(R (R Z7780 u105 105) u123 123),Z2833,Z2833⟩,Z5041⟩⟩,⟨⟨⟨Z173,Z5376,Z173,Z173⟩,⟨Z1143,(R (R Z6228 u74 74) u123 123),Z1143,Z1143⟩,⟨(R u48 Z2038 48),(R (R Z7271 u74 74) u125 125),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3331⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5636,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1397 89),Z6540,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R Z2345 u125 125),Z7508,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3645⟩,⟨⟨(R u9 Z630 9),Z5810,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1605 96),(R Z6786 u105 105),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2673,(R Z7649 u122 122),Z2673,Z2673⟩,Z4737⟩,⟨⟨Z967,Z6016,Z967,Z967⟩,⟨Z1860,(R Z7136 u125 125),Z1860,Z1860⟩,⟨Z2878,(R (R Z7820 u105 105) u122 122),Z2878,Z2878⟩,Z5114⟩⟩,⟨⟨⟨Z190,Z5408,Z190,Z190⟩,⟨Z1187,(R Z6348 u125 125),Z1187,Z1187⟩,⟨(R u112 Z2074 112),Z7398,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3395⟩,⟨⟨Z356,Z5694,Z356,Z356⟩,⟨(R u96 Z1452 96),(R Z6592 u122 122),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2388 112),(R Z7544 u123 123),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3704⟩,⟨⟨Z678,Z5837,Z678,Z678⟩,⟨(R u96 Z1651 96),Z6825,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u53 Z2705 53),(R Z7668 u105 105),(R u53 Z2705 53),(R u53 Z2705 53)⟩,Z4799⟩,⟨⟨Z1017,Z6068,Z1017,Z1017⟩,⟨Z1924,(R Z7202 u74 74),Z1924,Z1924⟩,Z3018,Z5203⟩⟩,⟨⟨⟨Z263,Z5514,Z263,Z263⟩,⟨(R u32 Z1215 32),Z6404,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2189,Z7430,Z2189,Z2189⟩,Z3489⟩,⟨⟨(R (R (R u9 Z429 9) u11 11) u25 25),Z5736,(R (R (R u9 Z429 9) u11 11) u25 25),(R (R (R u9 Z429 9) u11 11) u25 25)⟩,⟨(R u32 Z1522 32),(R (R Z6648 u105 105) u123 123),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2434 112),(R Z7561 u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3826⟩,⟨⟨(R u75 Z761 75),Z5861,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1756,(R Z6880 u125 125),Z1756,Z1756⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z7740 u125 125),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z4877⟩,⟨⟨Z1038,Z6120,Z1038,Z1038⟩,⟨Z1967,(R (R Z7220 u74 74) u105 105),Z1967,Z1967⟩,(R u53 Z3113 53),Z5284⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5304,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1044,Z6136,Z1044,Z1044⟩,⟨Z1974,(R (R Z7225 u74 74) u123 123),Z1974,Z1974⟩,Z3121⟩,⟨⟨Z276,Z5532,Z276,Z276⟩,⟨(R u96 Z1229 96),(R Z6422 u105 105),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2236 u105 105) u123 123),Z7449,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3505⟩,⟨⟨Z475,Z5743,Z475,Z475⟩,⟨(R u32 Z1535 32),(R Z6664 u122 122),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2457 48),(R (R Z7566 u123 123) u125 125),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3831⟩,⟨⟨Z774,Z5868,Z774,Z774⟩,⟨Z1765,Z6936,Z1765,Z1765⟩,⟨(R u53 Z2790 53),(R (R Z7753 u105 105) u125 125),(R u53 Z2790 53),(R u53 Z2790 53)⟩,Z4916⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5353,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1122,(R Z6196 u74 74),Z1122,Z1122⟩,⟨Z2015,(R (R Z7256 u74 74) u125 125),Z2015,Z2015⟩,Z3264⟩,⟨⟨Z295,Z5574,Z295,Z295⟩,⟨(R Z1329 u25 25),Z6470,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2295,(R Z7485 u125 125),Z2295,Z2295⟩,Z3618⟩,⟨⟨(R u75 Z599 75),Z5773,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1578 32),(R Z6751 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2484 112),(R Z7614 u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3874⟩,⟨⟨Z921,Z5982,Z921,Z921⟩,⟨Z1834,Z7072,Z1834,Z1834⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7797 u105 105),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z5065⟩⟩,⟨⟨⟨Z179,Z5381,Z179,Z179⟩,⟨Z1148,Z6316,Z1148,Z1148⟩,⟨(R u48 Z2047 48),(R Z7278 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3341⟩,⟨⟨Z336,Z5665,Z336,Z336⟩,⟨(R u32 Z1420 32),Z6556,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2361 48),(R Z7524 u105 105),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3656⟩,⟨⟨Z654,Z5824,Z654,Z654⟩,⟨(R u32 Z1629 32),Z6794,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2680 u114 114),Z7655,(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z4762⟩,⟨⟨(R (R Z985 u81 81) u115 115),(R Z6036 u74 74),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1871,(R Z7189 u74 74),Z1871,Z1871⟩,⟨Z2891,(R (R Z7829 u105 105) u125 125),Z2891,Z2891⟩,Z5147⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5415,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1192,Z6370,Z1192,Z1192⟩,⟨Z2145,(R Z7409 u123 123),Z2145,Z2145⟩,Z3434⟩,⟨⟨Z377,Z5706,Z377,Z377⟩,⟨Z1480,Z6606,Z1480,Z1480⟩,⟨(R u48 Z2407 48),(R (R Z7549 u105 105) u122 122),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3760⟩,⟨⟨(R Z720 u74 74),Z5847,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1656 96),(R Z6849 u105 105),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u53 Z2744 53),Z7673,(R u53 Z2744 53),(R u53 Z2744 53)⟩,Z4816⟩,⟨⟨Z1023,Z6084,Z1023,Z1023⟩,⟨Z1946,(R (R Z7208 u74 74) u105 105),Z1946,Z1946⟩,Z3054,Z5230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5309,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1089 u81 81),Z6148,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1990,(R Z7230 u74 74),Z1990,Z1990⟩,Z3182⟩,⟨⟨Z283,Z5543,Z283,Z283⟩,⟨(R u96 Z1238 96),Z6436,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2260 48),(R Z7460 u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3527⟩,⟨⟨(R u75 Z547 75),Z5747,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1549 96),(R Z6680 u122 122),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2472 112),(R Z7575 u122 122),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3849⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5872,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1796,(R Z6970 u125 125),Z1796,Z1796⟩,⟨Z2797,(R Z7765 u125 125),Z2797,Z2797⟩,Z4942⟩⟩,⟨⟨⟨Z141,Z5362,Z141,Z141⟩,⟨Z1128,(R (R Z6208 u74 74) u105 105),Z1128,Z1128⟩,⟨Z2019,(R Z7261 u74 74),Z2019,Z2019⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z299,Z5581,Z299,Z299⟩,⟨(R u89 Z1338 89),Z6480,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2315,(R Z7498 u122 122),Z2315,Z2315⟩,Z3633⟩,⟨⟨Z618,Z5779,Z618,Z618⟩,⟨(R u32 Z1582 32),(R Z6756 u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2645,Z7623,Z2645,Z2645⟩,Z3878⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5994,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1846,Z7103,Z1846,Z1846⟩,⟨Z2862,(R Z7806 u123 123),Z2862,Z2862⟩,Z5078⟩⟩,⟨⟨⟨Z183,Z5394,Z183,Z183⟩,⟨Z1167,(R Z6324 u105 105),Z1167,Z1167⟩,⟨(R u112 Z2061 112),(R (R Z7284 u74 74) u122 122),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3375⟩,⟨⟨Z346,Z5671,Z346,Z346⟩,⟨(R u32 Z1432 32),Z6570,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2375 112),(R Z7530 u125 125),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3672⟩,⟨⟨(R Z665 u73 73),Z5828,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1644 96),(R Z6817 u125 125),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u53 (R u49 Z2688 49) 53),Z7661,(R u53 (R u49 Z2688 49) 53),(R u53 (R u49 Z2688 49) 53)⟩,Z4774⟩,⟨⟨Z992,Z6050,Z992,Z992⟩,⟨Z1906,(R Z7194 u74 74),Z1906,Z1906⟩,⟨Z2962,(R (R Z7842 u123 123) u125 125),Z2962,Z2962⟩,Z5184⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5424,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1197,Z6384,Z1197,Z1197⟩,⟨Z2162,Z7417,Z2162,Z2162⟩,Z3451⟩,⟨⟨Z401,Z5720,Z401,Z401⟩,⟨(R u89 Z1498 89),(R Z6624 u123 123),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2411 48),Z7553,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3764⟩,⟨⟨Z738,Z5853,Z738,Z738⟩,⟨Z1723,(R Z6862 u125 125),Z1723,Z1723⟩,⟨Z2754,Z7678,Z2754,Z2754⟩,Z4848⟩,⟨⟨Z1028,(R Z6100 u125 125),Z1028,Z1028⟩,⟨Z1953,(R (R Z7212 u74 74) u122 122),Z1953,Z1953⟩,Z3078,Z5263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5333,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1094 u81 81) u117 117),(R Z6168 u125 125),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1996,(R Z7234 u74 74),Z1996,Z1996⟩,(R Z3208 u125 125)⟩,⟨⟨Z287,Z5559,Z287,Z287⟩,⟨(R u96 Z1245 96),Z6454,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2274 112),(R Z7469 u105 105),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3564⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z5760,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u96 Z1559 96),(R Z6696 u123 123),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2476 112),(R Z7598 u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3859⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5934,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z7030 u125 125),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨Z2821,(R Z7776 u105 105),Z2821,Z2821⟩,Z5007⟩⟩,⟨⟨⟨Z161,Z5370,Z161,Z161⟩,⟨Z1139,(R Z6220 u74 74),Z1139,Z1139⟩,⟨Z2025,(R Z7266 u74 74),Z2025,Z2025⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z310,Z5597,Z310,Z310⟩,⟨(R u89 Z1388 89),(R Z6490 u125 125),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R (R Z2342 u105 105) u125 125),(R Z7505 u105 105),(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,Z3641⟩,⟨⟨(R u9 Z624 9),Z5787,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1602 96),(R (R Z6763 u74 74) u125 125),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7644,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3884⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6006,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1854,Z7110,Z1854,Z1854⟩,⟨Z2867,(R Z7814 u125 125),Z2867,Z2867⟩,Z5107⟩⟩,⟨⟨⟨Z187,Z5404,Z187,Z187⟩,⟨Z1181,(R Z6340 u122 122),Z1181,Z1181⟩,⟨(R u112 Z2070 112),(R (R Z7289 u74 74) u125 125),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3390⟩,⟨⟨Z352,Z5686,Z352,Z352⟩,⟨(R u96 Z1446 96),Z6580,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2385 112),Z7541,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3697⟩,⟨⟨(R Z670 u73 73),Z5832,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1648 96),(R Z6822 u105 105),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u53 (R u49 Z2698 49) 53),(R Z7665 u123 123),(R u53 (R u49 Z2698 49) 53),(R u53 (R u49 Z2698 49) 53)⟩,Z4784⟩,⟨⟨Z1014,Z6062,Z1014,Z1014⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z7199 u74 74) u122 122),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,Z3005,Z5189⟩⟩,⟨⟨⟨Z247,Z5493,Z247,Z247⟩,⟨(R u32 Z1203 32),(R Z6398 u125 125),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2186 u74 74) u105 105) u122 122),(R Z7427 u105 105),(R (R (R Z2186 u74 74) u105 105) u122 122),(R (R (R Z2186 u74 74) u105 105) u122 122)⟩,Z3460⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5730,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1506,(R Z6636 u105 105),Z1506,Z1506⟩,⟨(R u112 Z2431 112),(R Z7558 u122 122),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3800⟩,⟨⟨(R Z746 u11 11),Z5857,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1749,(R Z6873 u125 125),Z1749,Z1749⟩,⟨Z2780,(R Z7684 u125 125),Z2780,Z2780⟩,Z4868⟩,⟨⟨Z1035,Z6112,Z1035,Z1035⟩,⟨Z1958,(R Z7217 u74 74),Z1958,Z1958⟩,(R u53 Z3107 53),Z5272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5337,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1105,(R Z6185 u74 74),Z1105,Z1105⟩,⟨Z2006,(R (R Z7250 u74 74) u105 105),Z2006,Z2006⟩,Z3235⟩,⟨⟨Z291,Z5570,Z291,Z291⟩,⟨(R u121 (R u89 Z1293 89) 121),Z6464,(R u121 (R u89 Z1293 89) 121),(R u121 (R u89 Z1293 89) 121)⟩,⟨(R u112 Z2281 112),(R Z7478 u125 125),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3613⟩,⟨⟨Z565,Z5767,Z565,Z565⟩,⟨(R u32 Z1574 32),Z6723,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2480 112),Z7608,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3863⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z5962 u74 74),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1819,(R Z7041 u74 74),Z1819,Z1819⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z7781 u105 105) u125 125),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,Z5053⟩⟩,⟨⟨⟨Z174,Z5377,Z174,Z174⟩,⟨Z1144,(R (R Z6230 u74 74) u125 125),Z1144,Z1144⟩,⟨(R u48 Z2039 48),(R (R Z7272 u74 74) u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3333⟩,⟨⟨Z329,Z5637,Z329,Z329⟩,⟨(R u89 (R u75 Z1400 75) 89),(R Z6542 u105 105),(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z7509 u122 122),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3647⟩,⟨⟨(R u9 Z631 9),Z5813,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1606 96),Z6789,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2675 u114 114) u115 115),(R Z7651 u125 125),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z4745⟩,⟨⟨Z968,(R Z6020 u122 122),Z968,Z968⟩,⟨Z1865,(R Z7144 u125 125),Z1865,Z1865⟩,⟨Z2879,(R (R Z7822 u105 105) u125 125),Z2879,Z2879⟩,Z5137⟩⟩,⟨⟨⟨Z191,Z5409,Z191,Z191⟩,⟨Z1188,Z6352,Z1188,Z1188⟩,⟨(R u112 Z2076 112),Z7399,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3397⟩,⟨⟨Z357,Z5695,Z357,Z357⟩,⟨(R u96 Z1456 96),(R Z6596 u123 123),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2389 112),(R Z7545 u125 125),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3708⟩,⟨⟨Z680,Z5839,Z680,Z680⟩,⟨(R u96 Z1652 96),(R Z6826 u122 122),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2734,(R Z7669 u105 105),Z2734,Z2734⟩,Z4805⟩,⟨⟨Z1018,Z6072,Z1018,Z1018⟩,⟨Z1930,(R Z7203 u74 74),Z1930,Z1930⟩,(R (R Z3020 u51 51) u57 57),Z5211⟩⟩,⟨⟨⟨Z267,Z5520,Z267,Z267⟩,⟨(R u32 Z1216 32),Z6410,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2203,(R Z7431 u122 122),Z2203,Z2203⟩,Z3495⟩,⟨⟨(R u9 Z460 9),Z5738,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u32 Z1530 32),(R (R Z6650 u105 105) u125 125),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2435 112),(R Z7562 u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3827⟩,⟨⟨(R u75 Z762 75),Z5862,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6909 u74 74),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7747 u125 125),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z4888⟩,⟨⟨Z1039,Z6122,Z1039,Z1039⟩,⟨Z1969,(R Z7221 u74 74),Z1969,Z1969⟩,(R u53 Z3114 53),Z5287⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5305,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1070,Z6140,Z1070,Z1070⟩,⟨Z1976,(R (R Z7226 u74 74) u125 125),Z1976,Z1976⟩,(R u53 Z3125 53)⟩,⟨⟨Z277,Z5537,Z277,Z277⟩,⟨(R u96 Z1232 96),(R Z6424 u105 105),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2248 48),(R Z7452 u125 125),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3506⟩,⟨⟨Z478,Z5744,Z478,Z478⟩,⟨(R u96 Z1546 96),(R Z6668 u123 123),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2462 48),Z7569,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3832⟩,⟨⟨Z777,Z5869,Z777,Z777⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6937,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u53 Z2791 53),(R Z7758 u125 125),(R u53 Z2791 53),(R u53 Z2791 53)⟩,Z4931⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z5357,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨Z1125,(R Z6200 u74 74),Z1125,Z1125⟩,⟨Z2016,(R (R Z7258 u74 74) u105 105),Z2016,Z2016⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z296,Z5576,Z296,Z296⟩,⟨(R Z1330 u25 25),Z6472,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2312,(R (R Z7487 u122 122) u125 125),Z2312,Z2312⟩,Z3619⟩,⟨⟨(R u75 Z600 75),Z5775,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1579 32),(R Z6752 u74 74),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2485 112),(R (R Z7615 u105 105) u122 122),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3875⟩,⟨⟨Z923,Z5984,Z923,Z923⟩,⟨Z1843,Z7073,Z1843,Z1843⟩,⟨Z2840,(R Z7798 u105 105),Z2840,Z2840⟩,Z5068⟩⟩,⟨⟨⟨Z180,Z5389,Z180,Z180⟩,⟨Z1160,Z6318,Z1160,Z1160⟩,⟨(R u48 Z2048 48),(R (R Z7280 u74 74) u122 122),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3351⟩,⟨⟨Z340,Z5666,Z340,Z340⟩,⟨(R u32 Z1426 32),(R Z6560 u122 122),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2362 48),Z7526,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3658⟩,⟨⟨Z658,Z5825,Z658,Z658⟩,⟨(R u32 Z1636 32),Z6798,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u53 (R u49 Z2682 49) 53),Z7656,(R u53 (R u49 Z2682 49) 53),(R u53 (R u49 Z2682 49) 53)⟩,Z4767⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z6042,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R u53 Z1879 53),(R Z7190 u74 74),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2892,(R (R (R Z7831 u105 105) u122 122) u125 125),Z2892,Z2892⟩,Z5160⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5416,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1193,Z6372,Z1193,Z1193⟩,⟨Z2146,Z7411,Z2146,Z2146⟩,Z3436⟩,⟨⟨Z378,Z5707,Z378,Z378⟩,⟨Z1482,Z6608,Z1482,Z1482⟩,⟨(R u48 Z2408 48),(R (R Z7550 u105 105) u123 123),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3761⟩,⟨⟨Z721,Z5849,Z721,Z721⟩,⟨(R u96 Z1657 96),(R Z6856 u105 105),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2748,(R Z7675 u122 122),Z2748,Z2748⟩,Z4817⟩,⟨⟨Z1024,Z6088,Z1024,Z1024⟩,⟨Z1948,(R Z7209 u74 74),Z1948,Z1948⟩,Z3067,Z5242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5312,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1090 u81 81) u117 117),Z6152,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1992,(R (R Z7231 u74 74) u105 105),Z1992,Z1992⟩,Z3184⟩,⟨⟨Z284,Z5547,Z284,Z284⟩,⟨(R u96 Z1241 96),(R Z6440 u122 122),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2261 48),(R Z7461 u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3528⟩,⟨⟨(R u75 Z548 75),Z5749,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1556 96),(R Z6684 u123 123),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2473 112),(R Z7576 u123 123),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3852⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5874,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1798,Z6996,Z1798,Z1798⟩,⟨(R u53 Z2801 53),(R (R Z7768 u123 123) u125 125),(R u53 Z2801 53),(R u53 Z2801 53)⟩,Z4952⟩⟩,⟨⟨⟨Z158,Z5363,Z158,Z158⟩,⟨Z1130,(R Z6212 u74 74),Z1130,Z1130⟩,⟨Z2020,(R (R Z7262 u74 74) u122 122),Z2020,Z2020⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z300,Z5583,Z300,Z300⟩,⟨(R (R Z1359 u74 74) u122 122),(R Z6484 u122 122),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,⟨Z2319,(R Z7500 u125 125),Z2319,Z2319⟩,Z3635⟩,⟨⟨(R u9 Z619 9),Z5784,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1599 96),(R (R Z6757 u74 74) u105 105),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2646,(R Z7626 u125 125),Z2646,Z2646⟩,Z3879⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5996,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1847,(R Z7106 u125 125),Z1847,Z1847⟩,⟨Z2864,(R Z7807 u125 125),Z2864,Z2864⟩,Z5088⟩⟩,⟨⟨⟨Z184,Z5400,Z184,Z184⟩,⟨Z1175,Z6328,Z1175,Z1175⟩,⟨(R u112 Z2064 112),(R (R Z7285 u74 74) u123 123),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3378⟩,⟨⟨Z347,Z5679,Z347,Z347⟩,⟨(R u96 Z1440 96),Z6572,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2376 112),(R Z7532 u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3675⟩,⟨⟨(R Z666 u73 73),Z5829,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1645 96),Z6819,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u53 (R u49 Z2692 49) 53),Z7662,(R u53 (R u49 Z2692 49) 53),(R u53 (R u49 Z2692 49) 53)⟩,Z4775⟩,⟨⟨Z993,Z6052,Z993,Z993⟩,⟨Z1912,(R Z7196 u74 74),Z1912,Z1912⟩,⟨Z2965,(R Z7845 u125 125),Z2965,Z2965⟩,Z5185⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5425,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1198,Z6388,Z1198,Z1198⟩,⟨(R (R Z2183 u105 105) u122 122),Z7419,(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,Z3452⟩,⟨⟨Z403,Z5724,Z403,Z403⟩,⟨Z1500,(R Z6628 u125 125),Z1500,Z1500⟩,⟨(R u112 Z2428 112),(R Z7555 u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3793⟩,⟨⟨Z739,Z5854,Z739,Z739⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6863 u105 105),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨Z2774,(R Z7679 u122 122),Z2774,Z2774⟩,Z4853⟩,⟨⟨Z1029,(R Z6102 u74 74),Z1029,Z1029⟩,⟨Z1954,(R (R Z7213 u74 74) u123 123),Z1954,Z1954⟩,(R (R Z3099 u122 122) u123 123),Z5266⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5334,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1095,(R Z6174 u74 74),Z1095,Z1095⟩,⟨Z1997,(R (R Z7235 u74 74) u122 122),Z1997,Z1997⟩,Z3211⟩,⟨⟨Z288,Z5560,Z288,Z288⟩,⟨(R u96 Z1247 96),Z6456,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2275 112),(R Z7470 u105 105),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3566⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5762,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1560 96),(R Z6700 u125 125),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2477 112),(R Z7604 u125 125),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3860⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5951 u125 125),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R Z7035 u122 122) u125 125),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨Z2822,(R Z7778 u105 105),Z2822,Z2822⟩,Z5028⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5374,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1140,(R (R Z6224 u74 74) u122 122),Z1140,Z1140⟩,⟨Z2027,(R Z7267 u74 74),Z2027,Z2027⟩,Z3326⟩,⟨⟨Z320,Z5624,Z320,Z320⟩,⟨(R u89 (R u75 Z1389 75) 89),(R Z6492 u125 125),(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨(R Z2343 u105 105),Z7506,(R Z2343 u105 105),(R Z2343 u105 105)⟩,Z3642⟩,⟨⟨(R u9 Z625 9),Z5788,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1603 96),Z6781,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7645 u105 105),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3885⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6008,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1856,Z7114,Z1856,Z1856⟩,⟨Z2869,(R (R Z7816 u122 122) u125 125),Z2869,Z2869⟩,Z5109⟩⟩,⟨⟨⟨Z188,Z5405,Z188,Z188⟩,⟨Z1185,(R Z6344 u123 123),Z1185,Z1185⟩,⟨(R u112 Z2071 112),(R (R (R Z7291 u74 74) u122 122) u125 125),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3393⟩,⟨⟨Z353,Z5690,Z353,Z353⟩,⟨(R u96 Z1450 96),Z6584,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2386 112),Z7542,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3699⟩,⟨⟨Z671,Z5834,Z671,Z671⟩,⟨(R u96 Z1649 96),Z6823,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u53 (R u49 Z2699 49) 53),(R Z7666 u125 125),(R u53 (R u49 Z2699 49) 53),(R u53 (R u49 Z2699 49) 53)⟩,Z4789⟩,⟨⟨Z1015,Z6064,Z1015,Z1015⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z7200 u74 74) u123 123),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,Z3006,Z5192⟩⟩,⟨⟨⟨Z261,Z5505,Z261,Z261⟩,⟨(R u32 Z1209 32),(R Z6400 u125 125),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2187 u74 74) u105 105) u122 122),Z7428,(R (R (R Z2187 u74 74) u105 105) u122 122),(R (R (R Z2187 u74 74) u105 105) u122 122)⟩,Z3462⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5731,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u89 Z1509 89),(R Z6640 u105 105),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u112 Z2432 112),(R Z7559 u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3801⟩,⟨⟨(R Z747 u11 11),Z5859,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1751,Z6874,Z1751,Z1751⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z7686 u122 122) u125 125),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z4870⟩,⟨⟨Z1036,Z6114,Z1036,Z1036⟩,⟨Z1960,(R Z7218 u74 74),Z1960,Z1960⟩,Z3108,Z5277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5338,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,(R Z6186 u74 74),Z1114,Z1114⟩,⟨Z2007,(R Z7251 u74 74),Z2007,Z2007⟩,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z292,Z5571,Z292,Z292⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R Z6465 u105 105),(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2285 112),Z7479,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3615⟩,⟨⟨(R Z588 u11 11),Z5768,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1575 32),(R Z6730 u125 125),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2481 112),(R Z7611 u125 125),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3864⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z5964 u74 74),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1821,(R Z7044 u74 74),Z1821,Z1821⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7786 u125 125),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z5056⟩⟩,⟨⟨⟨Z175,Z5378,Z175,Z175⟩,⟨Z1145,(R (R Z6232 u74 74) u125 125),Z1145,Z1145⟩,⟨(R u48 Z2041 48),(R (R Z7273 u74 74) u105 105),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3335⟩,⟨⟨Z332,Z5641,Z332,Z332⟩,⟨(R u75 Z1403 75),(R Z6544 u105 105),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R (R Z2347 u105 105) u125 125),(R Z7510 u123 123),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3649⟩,⟨⟨Z634,Z5815,Z634,Z634⟩,⟨(R u96 Z1607 96),(R Z6790 u122 122),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R (R Z2676 u114 114) u115 115),Z7652,(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z4751⟩,⟨⟨Z979,(R Z6024 u123 123),Z979,Z979⟩,⟨Z1866,(R Z7151 u125 125),Z1866,Z1866⟩,⟨Z2887,(R Z7823 u105 105),Z2887,Z2887⟩,Z5142⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5411,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1189,Z6354,Z1189,Z1189⟩,⟨(R (R Z2104 u33 33) u57 57),Z7401,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,Z3399⟩,⟨⟨Z359,Z5697,Z359,Z359⟩,⟨(R u96 Z1457 96),(R Z6598 u125 125),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2390 112),(R Z7546 u105 105),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3733⟩,⟨⟨Z695,Z5840,Z695,Z695⟩,⟨(R u96 Z1653 96),(R Z6827 u123 123),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u53 Z2736 53),(R (R Z7670 u105 105) u122 122),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z4807⟩,⟨⟨Z1019,(R Z6074 u105 105),Z1019,Z1019⟩,⟨Z1931,(R Z7205 u74 74),Z1931,Z1931⟩,(R (R Z3021 u51 51) u57 57),Z5217⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5526,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1218 32),Z6412,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2206,(R Z7432 u123 123),Z2206,Z2206⟩,Z3496⟩,⟨⟨(R u9 Z469 9),Z5740,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1532 32),(R (R Z6652 u105 105) u125 125),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2436 112),(R Z7563 u125 125),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3828⟩,⟨⟨(R u75 Z763 75),Z5863,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R (R Z1761 u97 97) u114 114),(R (R Z6916 u74 74) u125 125),(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R Z2786 u114 114),(R Z7748 u105 105),(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z4900⟩,⟨⟨Z1040,Z6124,Z1040,Z1040⟩,⟨Z1970,(R Z7222 u74 74),Z1970,Z1970⟩,Z3115,Z5293⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z5306,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z1071,(R Z6142 u105 105),Z1071,Z1071⟩,⟨Z1977,(R Z7228 u74 74),Z1977,Z1977⟩,Z3163⟩,⟨⟨Z281,Z5538,Z281,Z281⟩,⟨(R u96 Z1235 96),Z6428,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2254 48),Z7455,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3514⟩,⟨⟨(R u75 Z544 75),Z5745,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1547 96),(R Z6672 u125 125),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2465 48),(R Z7571 u105 105),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3847⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5870,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6941,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2795,(R Z7760 u122 122),Z2795,Z2795⟩,Z4932⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z5359,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨Z1126,(R Z6204 u74 74),Z1126,Z1126⟩,⟨Z2017,(R Z7259 u74 74),Z2017,Z2017⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z297,Z5577,Z297,Z297⟩,⟨Z1333,Z6476,Z1333,Z1333⟩,⟨Z2313,Z7489,Z2313,Z2313⟩,Z3620⟩,⟨⟨(R u75 Z601 75),Z5776,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u32 Z1580 32),(R Z6754 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2487 112),(R (R Z7617 u105 105) u125 125),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3876⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5990,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1844,(R Z7088 u105 105),Z1844,Z1844⟩,⟨Z2841,(R Z7799 u105 105),Z2841,Z2841⟩,Z5072⟩⟩,⟨⟨⟨Z181,Z5391,Z181,Z181⟩,⟨Z1161,Z6320,Z1161,Z1161⟩,⟨(R u48 Z2050 48),(R (R Z7281 u74 74) u123 123),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3352⟩,⟨⟨Z342,Z5668,Z342,Z342⟩,⟨(R u32 Z1430 32),(R Z6564 u123 123),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2363 48),Z7527,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3660⟩,⟨⟨Z659,Z5826,Z659,Z659⟩,⟨(R u32 Z1642 32),(R Z6811 u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u53 (R u49 Z2686 49) 53),(R Z7659 u125 125),(R u53 (R u49 Z2686 49) 53),(R u53 (R u49 Z2686 49) 53)⟩,Z4769⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z6046,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1899,(R Z7192 u74 74),Z1899,Z1899⟩,⟨Z2958,(R (R (R Z7832 u105 105) u123 123) u125 125),Z2958,Z2958⟩,Z5164⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5417,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1195,(R Z6374 u105 105),Z1195,Z1195⟩,⟨Z2153,Z7413,Z2153,Z2153⟩,Z3437⟩,⟨⟨Z379,Z5713,Z379,Z379⟩,⟨Z1486,Z6616,Z1486,Z1486⟩,⟨(R u48 Z2409 48),(R (R Z7551 u105 105) u125 125),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3762⟩,⟨⟨(R Z723 u74 74),Z5851,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1658 96),Z6858,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2749,(R Z7676 u123 123),Z2749,Z2749⟩,Z4820⟩,⟨⟨Z1025,(R Z6092 u122 122),Z1025,Z1025⟩,⟨Z1950,(R Z7210 u74 74),Z1950,Z1950⟩,Z3075,Z5253⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5330,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1091 u81 81) u117 117),Z6156,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1993,(R Z7232 u74 74),Z1993,Z1993⟩,Z3204⟩,⟨⟨Z285,Z5548,Z285,Z285⟩,⟨(R u96 Z1242 96),(R Z6444 u123 123),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2269 112),(R Z7467 u125 125),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3531⟩,⟨⟨(R u75 Z558 75),Z5750,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1557 96),(R Z6688 u125 125),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2474 112),(R Z7590 u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3854⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5879,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1800,(R Z7000 u125 125),Z1800,Z1800⟩,⟨(R u53 Z2802 53),Z7772,(R u53 Z2802 53),(R u53 Z2802 53)⟩,Z4960⟩⟩,⟨⟨⟨Z159,Z5366,Z159,Z159⟩,⟨Z1131,(R Z6214 u74 74),Z1131,Z1131⟩,⟨Z2022,(R (R Z7264 u74 74) u125 125),Z2022,Z2022⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z308,Z5585,Z308,Z308⟩,⟨Z1360,(R Z6486 u123 123),Z1360,Z1360⟩,⟨Z2330,Z7502,Z2330,Z2330⟩,Z3637⟩,⟨⟨Z621,Z5785,Z621,Z621⟩,⟨(R u96 Z1600 96),(R Z6758 u74 74),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2647,(R Z7629 u125 125),Z2647,Z2647⟩,Z3881⟩,⟨⟨Z936,Z5998,Z936,Z936⟩,⟨Z1848,Z7108,Z1848,Z1848⟩,⟨Z2865,Z7808,Z2865,Z2865⟩,Z5101⟩⟩,⟨⟨⟨Z185,Z5401,Z185,Z185⟩,⟨Z1177,Z6330,Z1177,Z1177⟩,⟨(R u112 Z2065 112),(R (R Z7286 u74 74) u125 125),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3384⟩,⟨⟨Z348,Z5681,Z348,Z348⟩,⟨(R u96 Z1444 96),(R Z6576 u105 105),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2377 112),(R Z7536 u122 122),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3677⟩,⟨⟨(R Z667 u73 73),Z5830,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1646 96),Z6820,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u53 (R u49 Z2693 49) 53),Z7663,(R u53 (R u49 Z2693 49) 53),(R u53 (R u49 Z2693 49) 53)⟩,Z4778⟩,⟨⟨Z999,Z6054,Z999,Z999⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z7197 u74 74),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7847 u122 122) u125 125),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z5186⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5453,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1199,(R Z6392 u122 122),Z1199,Z1199⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z7422 u125 125),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,Z3454⟩,⟨⟨Z404,Z5726,Z404,Z404⟩,⟨(R u89 Z1503 89),(R Z6632 u105 105),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u112 Z2429 112),(R Z7556 u125 125),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3794⟩,⟨⟨Z740,Z5855,Z740,Z740⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6864 u105 105),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2775,(R Z7680 u123 123),Z2775,Z2775⟩,Z4854⟩,⟨⟨Z1030,(R Z6104 u74 74),Z1030,Z1030⟩,⟨Z1956,(R (R Z7214 u74 74) u125 125),Z1956,Z1956⟩,(R (R Z3101 u122 122) u123 123),Z5267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5335,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1101,(R Z6182 u74 74),Z1101,Z1101⟩,⟨Z2001,(R (R Z7236 u74 74) u123 123),Z2001,Z2001⟩,Z3222⟩,⟨⟨Z289,Z5561,Z289,Z289⟩,⟨(R u89 Z1281 89),Z6458,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2279 112),(R (R Z7473 u105 105) u125 125),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3568⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z5764,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u96 Z1561 96),(R (R Z6708 u122 122) u125 125),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2478 112),(R Z7605 u105 105),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3861⟩,⟨⟨Z883,Z5956,Z883,Z883⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z7038 u74 74),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨Z2823,(R (R Z7779 u105 105) u122 122),Z2823,Z2823⟩,Z5030⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5375,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1142,(R (R Z6226 u74 74) u123 123),Z1142,Z1142⟩,⟨Z2028,(R Z7268 u74 74),Z2028,Z2028⟩,Z3328⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5625,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u75 Z1394 75),Z6536,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R (R Z2344 u105 105) u125 125),Z7507,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,Z3644⟩,⟨⟨Z628,Z5801,Z628,Z628⟩,⟨(R u96 Z1604 96),Z6783,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R (R Z2652 u50 50) u51 51),Z7646,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3886⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6012,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1858,(R Z7117 u125 125),Z1858,Z1858⟩,⟨Z2870,(R (R Z7817 u123 123) u125 125),Z2870,Z2870⟩,Z5111⟩⟩,⟨⟨⟨Z189,Z5407,Z189,Z189⟩,⟨Z1186,(R Z6346 u125 125),Z1186,Z1186⟩,⟨(R u112 Z2073 112),(R (R (R Z7292 u74 74) u123 123) u125 125),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3394⟩,⟨⟨Z354,Z5692,Z354,Z354⟩,⟨(R u96 Z1451 96),Z6588,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2387 112),(R Z7543 u122 122),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3703⟩,⟨⟨Z676,Z5836,Z676,Z676⟩,⟨(R u96 Z1650 96),Z6824,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u53 (R u49 Z2700 49) 53),(R Z7667 u105 105),(R u53 (R u49 Z2700 49) 53),(R u53 (R u49 Z2700 49) 53)⟩,Z4796⟩,⟨⟨Z1016,Z6066,Z1016,Z1016⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z7201 u74 74) u125 125),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z3009,Z5198⟩⟩,⟨⟨⟨Z262,Z5508,Z262,Z262⟩,⟨(R u32 Z1210 32),Z6402,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2188 u74 74) u122 122),Z7429,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,Z3488⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5735,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R Z1516 u125 125),(R (R Z6644 u105 105) u122 122),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u112 Z2433 112),(R Z7560 u125 125),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3823⟩,⟨⟨(R Z749 u11 11),Z5860,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1753,(R Z6877 u125 125),Z1753,Z1753⟩,⟨(R (R Z2782 u114 114) u117 117),(R (R Z7687 u123 123) u125 125),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z4875⟩,⟨⟨Z1037,Z6118,Z1037,Z1037⟩,⟨Z1962,(R Z7219 u74 74),Z1962,Z1962⟩,Z3109,Z5280⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z5339,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨Z1119,(R Z6188 u74 74),Z1119,Z1119⟩,⟨Z2009,(R Z7252 u74 74),Z2009,Z2009⟩,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z293,Z5572,Z293,Z293⟩,⟨Z1307,(R Z6466 u105 105),Z1307,Z1307⟩,⟨(R u112 Z2286 112),(R Z7482 u125 125),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3616⟩,⟨⟨(R Z590 u11 11),Z5770,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1576 32),(R Z6749 u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2482 112),(R Z7612 u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3866⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5978,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1822,(R (R Z7052 u74 74) u125 125),Z1822,Z1822⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7790 u125 125),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z5058⟩⟩,⟨⟨⟨Z177,Z5379,Z177,Z177⟩,⟨Z1146,Z6300,Z1146,Z1146⟩,⟨(R u48 Z2044 48),(R (R Z7274 u74 74) u105 105),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3337⟩,⟨⟨Z333,Z5649,Z333,Z333⟩,⟨(R u32 Z1414 32),Z6548,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2351 48),(R Z7511 u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3651⟩,⟨⟨(R u9 Z637 9),Z5816,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1608 96),(R Z6791 u123 123),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R (R Z2677 u114 114) u115 115),(R Z7653 u105 105),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z4754⟩,⟨⟨(R Z983 u81 81),(R Z6026 u125 125),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1869,(R (R Z7157 u105 105) u125 125),Z1869,Z1869⟩,⟨Z2888,(R (R Z7824 u105 105) u122 122),Z2888,Z2888⟩,Z5143⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5413,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1190,Z6356,Z1190,Z1190⟩,⟨Z2136,(R Z7404 u105 105),Z2136,Z2136⟩,Z3403⟩,⟨⟨Z374,Z5702,Z374,Z374⟩,⟨(R u96 Z1458 96),(R Z6600 u125 125),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2402 48),(R Z7547 u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3756⟩,⟨⟨Z697,Z5841,Z697,Z697⟩,⟨(R u96 Z1654 96),(R Z6828 u125 125),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u53 Z2742 53),(R (R Z7671 u105 105) u123 123),(R u53 Z2742 53),(R u53 Z2742 53)⟩,Z4812⟩,⟨⟨Z1021,(R Z6076 u105 105),Z1021,Z1021⟩,⟨Z1943,(R Z7206 u74 74),Z1943,Z1943⟩,(R (R Z3023 u51 51) u57 57),Z5225⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5529,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1219 32),Z6416,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u75 Z2224 75),(R Z7433 u125 125),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3498⟩,⟨⟨Z471,Z5741,Z471,Z471⟩,⟨(R u32 Z1533 32),Z6656,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2437 112),(R (R Z7564 u122 122) u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3829⟩,⟨⟨Z765,Z5865,Z765,Z765⟩,⟨(R (R Z1762 u97 97) u114 114),Z6932,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨Z2787,(R Z7749 u105 105),Z2787,Z2787⟩,Z4902⟩,⟨⟨Z1041,Z6130,Z1041,Z1041⟩,⟨Z1971,(R Z7223 u74 74),Z1971,Z1971⟩,(R u53 Z3119 53),Z5298⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23648 ok23648)
