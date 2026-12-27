import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s14358 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 135251340083242) (lf 1106053) (lf 1106053)) (lf 1482805) (lf 1827037) (lf 7379454319987958022172)) (node (lf 112711552835723) (lf 499761) (lf 1135041811574325428) (lf 9298239979323086733370)) (node (lf 47832447000599) (lf 1679437) (lf 3408153) (lf 88520618360852)) (node (lf 100067236446375) (lf 1540282755513507862) (lf 3539325) (lf 1157559258209747018))) (node (node (lf 9597689991) (lf 3825655833) (lf 1876165) (lf 8043555122140730982430)) (node (lf 1216014782356914191) (lf 9445588753034933305504) (lf 68727731871803) (lf 9372026971011221946454)) (node (lf 6107160603) (lf 14832738445) (lf 3391789) (lf 13288874006)) (node (lf 163831125229611) (lf 16711885015) (lf 7600743184681767469072) (lf 135249862508564))) (node (node (lf 110512261111943) (lf 67624193450011) (lf 16980517069) (lf 9372026940224896368670)) (node (lf 82209907429036952849072140) (lf 8412670172895966150788) (lf 17114816735) (lf 1157506477221642248)) (node (lf 8117414157133615890572) (lf 5436416017) (lf 3244363) (lf 115459526115354)) (node (lf 11611234445) (lf 138003407855819) (lf 8043555114444149587984) (lf 108862657298454))) (node (node (lf 13624270987) (lf 12685058221) (lf 139654084542638) (lf 9372080991117006307372)) (node (lf 29139004497941) (lf 7969930299079227113608) (lf 3514795) (lf 738678858970333196)) (node (lf 1319065) (lf 64327135158293) (lf 3457393) (lf 111061815795786)) (node (lf 3288670225) (lf 14832738461) (lf 6715389545532692463640) (lf 13288914970)))) (node (node (node (lf 1597579) (lf 12685058213) (lf 1826977) (lf 8043618171436002656284)) (node (lf 112711552868493) (lf 1564849) (lf 140204310192311) (lf 9371864833728054919240)) (node (lf 84628054252200188107210772) (lf 12249052440094493458444) (lf 3391773) (lf 1157518572655034388)) (node (lf 1384489) (lf 999917878962176198) (lf 900827137522073616) (lf 76967558955020))) (node (node (lf 13355835527) (lf 8120639529) (lf 15369543845) (lf 8043600158137004769310)) (node (lf 113811198713999) (lf 1728707) (lf 139654890217658) (lf 9298276025712291807322)) (node (lf 15944730714125) (lf 114912858300615) (lf 3408193) (lf 134151224066070)) (node (lf 95669055742090) (lf 14564368537) (lf 6641530507245635469328) (lf 135249862541332))) (node (node (lf 110511187435657) (lf 12819325099) (lf 15369609389) (lf 9371765736944066543656)) (node (lf 7674638256168252850312) (lf 118211393151111) (lf 1056895) (lf 91270270746632)) (node (lf 34636696838159) (lf 14027432137) (lf 3490125) (lf 16510099482)) (node (lf 6936768500368374268044) (lf 8389369941) (lf 7896107262643771342864) (lf 115459861659670))) (node (node (lf 24740957921293) (lf 4228341807) (lf 1974449) (lf 9150539922645040398388)) (node (lf 117110136316053) (lf 1486237360290627659) (lf 3178765) (lf 1157506477624295438)) (node (lf 160531650773029) (lf 102762974726248130400632852) (lf 3252619) (lf 141304022745210)) (node (lf 11879702697) (lf 14967070935) (lf 9371765728147973521432) (lf 108863060000794)))) (node (node (node (lf 11074084997) (lf 16443154581) (lf 2105561) (lf 9150566931048665137180)) (node (lf 7526974222789667537028) (lf 1548465) (lf 139654554370230) (lf 9371900864724097204300)) (node (lf 972878685320454280) (lf 114912724082829) (lf 3227941) (lf 1157559254585868308)) (node (lf 92919941079177) (lf 5973401625) (lf 927851487487967304) (lf 91268860559372))) (node (node (lf 22541666230281) (lf 12416639129) (lf 991273) (lf 8043699237328807100446)) (node (lf 6420178585566483398790) (lf 178125984563269) (lf 14020102025499227422780) (lf 9372081028500401651824)) (node (lf 85837127663781805736280076) (lf 13893198023) (lf 3522881) (lf 90170758299674)) (node (lf 24741897609229) (lf 67626072694811) (lf 7600761199080276983824) (lf 11140284438))) (node (node (lf 7379382255801213173892) (lf 4094124061) (lf 138554572898476) (lf 9150485872852442087464)) (node (lf 679957) (lf 963883583311200390) (lf 2105597) (lf 141300532838408)) (node (lf 999903581619609742) (lf 6107603027) (lf 3359063) (lf 108862658322468)) (node (lf 105015105904807) (lf 8389369885) (lf 9372080975723843518480) (lf 945863679390810134))) (node (node (lf 1206988891270283277) (lf 12819325111) (lf 66528305913909) (lf 9372026953419035902006)) (node (lf 954848893111279748) (lf 120410416455883) (lf 3211535) (lf 141296773840910)) (node (lf 125906229469349) (lf 134704470319301) (lf 3506553) (lf 141300533329988)) (node (lf 16174686381) (lf 17114587351) (lf 6346391615862070296604) (lf 135253084110874)))) (node (node (node (lf 13221601413) (lf 12819292327) (lf 9445732885817342951584) (lf 9372080982320913285148)) (node (lf 25840603766799) (lf 2105529) (lf 1153058410180837560) (lf 9372026966613175435342)) (node (lf 50029859676187) (lf 121509793849485) (lf 3162411) (lf 11141390358)) (node (lf 828759099802157192) (lf 5973286937) (lf 5756068777307456864272) (lf 945847190743040014))) (node (node (lf 92918464454791) (lf 16711622837) (lf 7583899689) (lf 8855419026968287068190)) (node (lf 7600842271574581174406) (lf 125908377247941) (lf 16980549821) (lf 1157502079175065608)) (node (lf 121508719730837) (lf 8191291231262545068174) (lf 3227973) (lf 107762944606234)) (node (lf 11068316686594672508940) (lf 138003542139083) (lf 7379409277394614468624) (lf 111055640674326))) (node (node (lf 9597722763) (lf 8389107741) (lf 17114456239) (lf 9150666016837537234984)) (node (lf 1220629) (lf 119310502125765) (lf 3350935) (lf 725160913262510092)) (node (lf 270361) (lf 119860996235458) (lf 3490145) (lf 141303754293284)) (node (lf 7010555477762724118670) (lf 14832853149) (lf 7526983234382605828120) (lf 135254023749654))) (node (node (lf 95117487743115) (lf 12819292319) (lf 136905641205941) (lf 8855419042361449857082)) (node (lf 2080579607) (lf 8043708269824413548682) (lf 3457297) (lf 1157559254183215118)) (node (lf 1026919682631049348) (lf 8117540287063797563540) (lf 3391869) (lf 141303754555460)) (node (lf 12483739828) (lf 778329) (lf 7822131141761518780444) (lf 945866977925742618))))) (node (node (node (node (node (lf 1138821) (lf 135253084913732) (lf 1138821) (lf 1138821)) (lf 64325255864357) (lf 1827033) (lf 7379481341585722294300)) (node (lf 95117487743109) (lf 96718788214909369626001440) (lf 140204444672215) (lf 9372026955618059157562)) (node (lf 3691241495) (lf 42336231399437) (lf 3424537) (lf 141297176494100)) (node (lf 95668787273862) (lf 119311441748167) (lf 3359103) (lf 141303754604618))) (node (node (lf 11208302727) (lf 3825639449) (lf 1876133) (lf 8043564129339985739806)) (node (lf 1216014783430656015) (lf 1614019) (lf 69827243499579) (lf 9372081014206750490710)) (node (lf 50031738740763) (lf 8117504253868195217548) (lf 3457325) (lf 111061479538710)) (node (lf 102815948431499) (lf 14564384921) (lf 7822104113566684741648) (lf 91269397430292))) (node (node (lf 110510650499205) (lf 67623924883483) (lf 16980517037) (lf 9372080983420424912926)) (node (lf 82209907429036952849072136) (lf 118211393167559) (lf 17114783935) (lf 88519813021704)) (node (lf 17044242358287) (lf 7583965201) (lf 3293515) (lf 141301337702426)) (node (lf 11879686285) (lf 999920078253867210) (lf 7822230214356251344912) (lf 945846087204503574))) (node (node (lf 13624500363) (lf 12685058205) (lf 17047339182) (lf 9372026949020989390894)) (node (lf 46731190542357) (lf 972891882211819656) (lf 3547567) (lf 1157515273583230988)) (node (lf 1319057) (lf 64327403610181) (lf 3482023) (lf 141300801519690)) (node (lf 7583703081) (lf 6376054863) (lf 7527046284777389129752) (lf 111061815083034)))) (node (node (node (lf 106661890015364) (lf 12685058197) (lf 1810641) (lf 9371783744745506291740)) (node (lf 112711552835717) (lf 1564833) (lf 139654621749462) (lf 9150666034429723279432)) (node (lf 84628054252200188107210760) (lf 12249052440094493409292) (lf 3490077) (lf 1157532866306408468)) (node (lf 2751766537) (lf 1108007568621101266) (lf 900827138461597726) (lf 91268860526604))) (node (node (lf 13356032135) (lf 8120639513) (lf 925769) (lf 8043618172535514284062)) (node (lf 113811198697611) (lf 1613893) (lf 1144052860663316666) (lf 9372063002007264231514)) (node (lf 51129237069845) (lf 14027448519) (lf 3440961) (lf 141303619682326)) (node (lf 102266125508746) (lf 14564270233) (lf 6715317483540607893520) (lf 945847191145693204))) (node (node (lf 110512261177481) (lf 16845889723) (lf 16980222125) (lf 8043618178033072422952)) (node (lf 7674638256168252833928) (lf 963883583378350274) (lf 1056893) (lf 765700456466169864)) (node (lf 52228882882575) (lf 16174948553) (lf 3162451) (lf 17248993306)) (node (lf 1433647) (lf 6241820701) (lf 8043681215233716191248) (lf 16510140438))) (node (node (lf 42333143965709) (lf 4228341791) (lf 2007157) (lf 9372026952319524274228)) (node (lf 117110136348821) (lf 181424653697099) (lf 3244301) (lf 88520215674894)) (node (lf 160532187643941) (lf 119311307530437) (lf 3408249) (lf 141300533116970)) (node (lf 16174686383) (lf 14967070927) (lf 8043699234030272217112) (lf 945849385739436058)))) (node (node (node (lf 13221568645) (lf 9002857885867424645268) (lf 1777825) (lf 9298140883638609985564)) (node (lf 7527046286980976582794) (lf 1548449) (lf 13872528070710125068344) (lf 9372026965513663807564)) (node (lf 7969822190145161560200) (lf 13758980293) (lf 3309861) (lf 141303754162196)) (node (lf 6789194545579406164104) (lf 8120901717) (lf 1080973874818842696) (lf 945832893064888332))) (node (node (lf 40133852274697) (lf 16711622839) (lf 598057) (lf 8043708244528061857822)) (node (lf 7600770206283894702214) (lf 178126521434181) (lf 14020102025498824769596) (lf 9372081032898448162936)) (node (lf 85837127663781805736230924) (lf 113813078204559) (lf 3547567) (lf 11141390362)) (node (lf 26941055082509) (lf 67626072629275) (lf 7822122127965194256400) (lf 93461307146262))) (node (node (lf 7379454313395251101828) (lf 8389107765) (lf 138553767592108) (lf 9371846801737359360040)) (node (lf 221207) (lf 1646665) (lf 2105593) (lf 1098966828892192776)) (node (lf 1318945) (lf 1522266157846528083) (lf 3318163) (lf 909817295487451172)) (node (lf 11745452199) (lf 14832853205) (lf 5829873772398985314328) (lf 115462009143318))) (node (node (lf 1207006483456327693) (lf 12819325103) (lf 1675405039931916340) (lf 9372062982216054931510)) (node (lf 954862087519273109) (lf 113813212455051) (lf 3244303) (lf 141298385403918)) (node (lf 125906229502117) (lf 117112149942421) (lf 3187075) (lf 1157536168062566468)) (node (lf 11879653521) (lf 14967038111) (lf 6862900449926877265948) (lf 111063962566682)))) (node (node (node (lf 11074183301) (lf 16577388711) (lf 1876163) (lf 8043537107742221467678)) (node (lf 43432789811215) (lf 1450145) (lf 2056315) (lf 9372081009808703979598)) (node (lf 6107144219) (lf 13758980237) (lf 3244331) (lf 17248337942)) (node (lf 1400875) (lf 8120901657) (lf 5829855753602429288464) (lf 81365605466132))) (node (node (lf 110510650499207) (lf 16711622825) (lf 8120770601) (lf 9150566932148176764958)) (node (lf 1187857) (lf 8412670172896167502018) (lf 9445872513900345000124) (lf 725157614459142152)) (node (lf 990879889489035404) (lf 5436465169) (lf 3293509) (lf 13288874010)) (node (lf 11068316686594672459788) (lf 122610245066955) (lf 7526983229984559317008) (lf 115454224056342))) (node (node (lf 11476770955) (lf 12685107381) (lf 17047617742) (lf 9372026945722454507560)) (node (lf 1946361877) (lf 110514274869385) (lf 3416479) (lf 1157506477490077708)) (node (lf 270353) (lf 119861130453186) (lf 3514795) (lf 93469629751338)) (node (lf 3288719377) (lf 14832804045) (lf 8043492068447412797464) (lf 108862657298458))) (node (node (lf 112709673787531) (lf 17114325175) (lf 136905641074869) (lf 9150566947541339553850)) (node (lf 3691192343) (lf 927853687049044106) (lf 3490065) (lf 141303754113038)) (node (lf 100617059377319) (lf 9003002018649834291348) (lf 3416479) (lf 111063963279434)) (node (lf 1491124) (lf 761937) (lf 8043492070646436053020) (lf 135253486813210))))) (node (node (node (node (node (lf 1138823) (lf 135253487566922) (lf 1138823) (lf 1138823)) (lf 64324987297813) (lf 1827025) (lf 7822203199355556839452)) (node (lf 95118293082253) (lf 1564861) (lf 140204444672183) (lf 9298276008120105762874)) (node (lf 1253401) (lf 44535388872717) (lf 3473689) (lf 91270270844948)) (node (lf 100066833784966) (lf 122609976631495) (lf 3383707) (lf 141304023400570))) (node (node (lf 13355786375) (lf 8120639541) (lf 16443547845) (lf 8043591150937750011934)) (node (lf 96216999387271) (lf 1630403) (lf 140204713140443) (lf 9298239996915272777818)) (node (lf 6107389979) (lf 1695823) (lf 3506477) (lf 141300800765974)) (node (lf 102816082649227) (lf 14564368585) (lf 5829873768000938803216) (lf 108861583474708))) (node (node (lf 110512261111941) (lf 12685107371) (lf 16174915757) (lf 7379508369780556333096)) (node (lf 82209907429036952849055752) (lf 113812943986823) (lf 9445881521099733975230) (lf 88519813054472)) (node (lf 34636696870927) (lf 14027448525) (lf 3342667) (lf 134151224066074)) (node (lf 11611185293) (lf 1126021967399051474) (lf 9371765723749927010320) (lf 13288914966))) (node (node (lf 909820592747806859) (lf 16980091061) (lf 1657395039200477232) (lf 9372080992216517935150)) (node (lf 46732801155093) (lf 972891882211803272) (lf 3383707) (lf 765700456734605324)) (node (lf 1351717) (lf 51132995510293) (lf 3506545) (lf 17248993446)) (node (lf 7583703057) (lf 8523604055) (lf 7822230218754297856024) (lf 115459861659674)))) (node (node (node (lf 9463472261) (lf 12148056213) (lf 2105565) (lf 8043699236229295472668)) (node (lf 112711552966797) (lf 2105535) (lf 139654621749430) (lf 9372026963314640552008)) (node (lf 84628054252200188107194376) (lf 114912724082885) (lf 3178789) (lf 1157540562887917588)) (node (lf 10920724719606218129416) (lf 1108004270019068102) (lf 981891931754414110) (lf 945832893064855564))) (node (node (lf 891803995215036551) (lf 12416639157) (lf 925737) (lf 9371783745845017919518)) (node (lf 113810124955783) (lf 1459212463857270853) (lf 138555311210682) (lf 9298276037806919712880)) (node (lf 51131384569877) (lf 114912858267791) (lf 3473729) (lf 17248993302)) (node (lf 102266259726474) (lf 1794139) (lf 7379400270195359711248) (lf 135251071500308))) (node (node (lf 110512261243017) (lf 16845856939) (lf 138554573095116) (lf 9297996775047603634216)) (node (lf 188437) (lf 927851487757353094) (lf 1056881) (lf 882794046778015752)) (node (lf 122058542678175) (lf 14027399313) (lf 3293523) (lf 137449758998554)) (node (lf 97318524510375) (lf 8389369933) (lf 7822347307946563190800) (lf 882798990016725014))) (node (node (lf 42334217707533) (lf 8523341883) (lf 68727597867093) (lf 9372080995515052818484)) (node (lf 117110136283269) (lf 181425459003467) (lf 3293453) (lf 141296773808142)) (node (lf 160532187676709) (lf 121510330785989) (lf 3424633) (lf 1157559256062263338)) (node (lf 11879686313) (lf 17114587355) (lf 9372026936926361485336) (lf 135251339067418)))) (node (node (node (lf 10000375941) (lf 12416639143) (lf 2105553) (lf 9371927859933582409756)) (node (lf 7527046286980976582788) (lf 2105533) (lf 9445854497302812229816) (lf 9372062994310682837068)) (node (lf 2080612379) (lf 112713566560397) (lf 3326245) (lf 10804740118)) (node (lf 828759099802173604) (lf 5973385241) (lf 1144046259834699888) (lf 135249325670412))) (node (node (lf 40134926082057) (lf 12416622761) (lf 8121098313) (lf 8043735266125826129950)) (node (lf 7600842263877932630150) (lf 178126521466949) (lf 16980599029) (lf 88520082333708)) (node (lf 103914386137229) (lf 14966972615) (lf 3178821) (lf 17248337946)) (node (lf 33538124849165) (lf 121510733439179) (lf 7895909104260166680592) (lf 107756703137814))) (node (node (lf 7379454317793297612932) (lf 4094009373) (lf 17114734799) (lf 9298140890235679752232)) (node (lf 679959) (lf 4899512329) (lf 2105585) (lf 135250735857672)) (node (lf 270367) (lf 120410953392339) (lf 3408225) (lf 1157559255659610148)) (node (lf 11745452175) (lf 14832853197) (lf 7526974227183351070744) (lf 16510402582))) (node (node (lf 1207006484530069517) (lf 17114325179) (lf 139104933028053) (lf 9372080996614564446262)) (node (lf 954862087250813060) (lf 120410282221707) (lf 3408145) (lf 1157532865903755278)) (node (lf 1026915284316102788) (lf 134704470319253) (lf 3219847) (lf 1157540566109143108)) (node (lf 16174686377) (lf 17114587343) (lf 7379409283991684235292) (lf 115462009143322)))) (node (node (node (lf 13221666949) (lf 135802505322663) (lf 1867970) (lf 6862963501421172195358)) (node (lf 43433863553039) (lf 2105521) (lf 69827377979483) (lf 9372026969911710318676)) (node (lf 50031738724379) (lf 14027432077) (lf 3309867) (lf 93469293232150)) (node (lf 163830319906859) (lf 14564384981) (lf 7379382255796850196496) (lf 108861583441940))) (node (node (lf 92919001325703) (lf 1531963) (lf 16175112397) (lf 9298140884738121613342)) (node (lf 9346855575561) (lf 7822338331541218279556) (lf 14093889002893577273406) (lf 1157503178686709768)) (node (lf 990895282853224596) (lf 7583965261) (lf 3342661) (lf 111061479538714)) (node (lf 95119232770189) (lf 138003676356819) (lf 8043492064049366286352) (lf 134148203429910))) (node (node (lf 13624254603) (lf 12685107373) (lf 17047617710) (lf 9372080988917983051816)) (node (lf 5704458261) (lf 114912455614601) (lf 3449251) (lf 88520081457164)) (node (lf 1319071) (lf 1744981) (lf 3539297) (lf 141298654036010)) (node (lf 3288703017) (lf 16980353237) (lf 6641584554839210524696) (lf 945846087204503578))) (node (node (lf 95118293049483) (lf 17114325167) (lf 1135043461982748884) (lf 9298140900131284402234)) (node (lf 30238650343447) (lf 981896882577490058) (lf 3522833) (lf 88520618328084)) (node (lf 96218610196615) (lf 1761367) (lf 3441021) (lf 17248993478)) (node (lf 1523892) (lf 729169) (lf 9371657643955939688476) (lf 135254023749658))))) (node (node (node (node (node (lf 1597575) (lf 135253219164202) (lf 1597575) (lf 1597575)) (lf 93091568025198314593222676) (lf 2105567) (lf 7822230220953321111580)) (node (lf 112710479126669) (lf 1564857) (lf 136905775308983) (lf 9372062984415078187066)) (node (lf 13745439023113) (lf 51132458639373) (lf 3490073) (lf 765700457271476244)) (node (lf 100067236438150) (lf 135804116164807) (lf 3539327) (lf 945847190340386824))) (node (node (lf 11208351879) (lf 3825541145) (lf 16443547813) (lf 7527091324072197799966)) (node (lf 113809185431687) (lf 1663171) (lf 139654890217690) (lf 9372026973210245202010)) (node (lf 1286173) (lf 52232104534031) (lf 3391797) (lf 115459526115350)) (node (lf 102266259734699) (lf 16711885013) (lf 6346382602065745772560) (lf 945837291111399444))) (node (node (lf 92919001391241) (lf 16845873339) (lf 16980418733) (lf 7822230227550390878248)) (node (lf 7674638256168252850316) (lf 118210990497927) (lf 2105473) (lf 738678858701897736)) (node (lf 52228882915343) (lf 14027448521) (lf 3457357) (lf 141303619682330)) (node (lf 12684992653) (lf 1126021967399051466) (lf 7822320286348798918672) (lf 111061815083030))) (node (node (lf 1155085) (lf 4228341815) (lf 1974481) (lf 9371864822732938641460)) (node (lf 46732801187861) (lf 1663051) (lf 3211529) (lf 1157559254048997388)) (node (lf 29140078370853) (lf 64327135043605) (lf 3228021) (lf 137450094862458)) (node (lf 11879702701) (lf 6376054815) (lf 7527091320773662916632) (lf 16510140442)))) (node (node (node (lf 10000343173) (lf 16443154597) (lf 1810593) (lf 8855419025868775440412)) (node (lf 6346382602072256233604) (lf 1548473) (lf 1144050661371592886) (lf 9372081006510169096264)) (node (lf 972878685320454292) (lf 14027432139) (lf 3195173) (lf 1098966829697499156)) (node (lf 97318121824421) (lf 1108007568553951430) (lf 1144021519950659638) (lf 135249325637644))) (node (node (lf 1122313) (lf 12416639145) (lf 991305) (lf 8043681222930297585694)) (node (lf 113811198697607) (lf 1459212463857270853) (lf 139654822838458) (lf 9372063014101892137072)) (node (lf 85837127663781805736280084) (lf 122609439695047) (lf 3506497) (lf 137449758998550)) (node (lf 1417261) (lf 67626072694859) (lf 7526974222785304559632) (lf 90162369609750))) (node (node (lf 6198790635083801870468) (lf 1126004373065261226) (lf 138554573095084) (lf 9371783751342576058408)) (node (lf 221205) (lf 963880284776317062) (lf 2105599) (lf 108862456791048)) (node (lf 999903581619609742) (lf 1728595) (lf 3391829) (lf 91270472278052)) (node (lf 11879702695) (lf 6241755165) (lf 9372026932528314974224) (lf 945849385739436054))) (node (node (lf 42334217805837) (lf 4228309023) (lf 68727597867061) (lf 9371846809433940754486)) (node (lf 810733705035423876) (lf 181425459019851) (lf 3162383) (lf 88520215707662)) (node (lf 99517413531813) (lf 121510330785941) (lf 3449251) (lf 141303754342442)) (node (lf 11879686289) (lf 14967038159) (lf 9372080980121890029592) (lf 945863679390810138)))) (node (node (node (lf 11074117765) (lf 16577405111) (lf 1712289) (lf 9372026939125384740892)) (node (lf 1171471) (lf 1515681) (lf 1153058410315055288) (lf 9372081008709192351820)) (node (lf 32437673631771) (lf 14832738507) (lf 3408169) (lf 90170758299670)) (node (lf 828759099802173576) (lf 8120901705) (lf 1144052856904466556) (lf 135251071434764))) (node (node (lf 1188989886728896521) (lf 12416622745) (lf 8121098281) (lf 8043744273325080887326)) (node (lf 7600842271574581174410) (lf 117111747322053) (lf 16980598973) (lf 10805583894)) (node (lf 121506572181645) (lf 13893165199) (lf 3195205) (lf 93469293232154)) (node (lf 90671650296583557193433100) (lf 138003542139091) (lf 6346391609265000529936) (lf 13287768086))) (node (node (lf 7379454317793767399556) (lf 8389107757) (lf 17114734767) (lf 9371927866530652176424)) (node (lf 679963) (lf 114912455614661) (lf 3252619) (lf 1157503178955145228)) (node (lf 270365) (lf 117661972979906) (lf 3440993) (lf 135250937389092)) (node (lf 11745419407) (lf 16980353243) (lf 8043483061248158040088) (lf 135253486813206))) (node (node (lf 86321394720907) (lf 12819292335) (lf 139104933028021) (lf 8043699252721969889338)) (node (lf 954862087519248516) (lf 981897982156300482) (lf 3440913) (lf 1157540562485264398)) (node (lf 1026919682362613892) (lf 9003002018649834406084) (lf 3375485) (lf 1157559257807093828)) (node (lf 12550856885) (lf 778333) (lf 7526983236581629083676) (lf 16510402586)))) (node (node (node (lf 13221798021) (lf 1107989974287311014) (lf 2007269) (lf 7527046288075924013086)) (node (lf 1215997190170869775) (lf 2105505) (lf 69827377979451) (lf 9372081013107238862932)) (node (lf 3959676955) (lf 13758931085) (lf 3326251) (lf 107762944606230)) (node (lf 163831125213227) (lf 14564384969) (lf 7526956208386795044880) (lf 945837291111366676))) (node (node (lf 110511187370119) (lf 34638576050203) (lf 16175112365) (lf 9371927861033094037534)) (node (lf 82209907356971112272592904) (lf 8412670170696942895236) (lf 17114816759) (lf 725160912994074632)) (node (lf 990895282853224588) (lf 5436448785) (lf 3162443) (lf 141300800765978)) (node (lf 11611234469) (lf 138003676356811) (lf 7379454313390888255504) (lf 16508993558))) (node (node (lf 11476787339) (lf 16980091067) (lf 16107815086) (lf 9372026947921477763116)) (node (lf 5704687637) (lf 972891882211819716) (lf 3482023) (lf 88520081489932)) (node (lf 1319069) (lf 64327135158341) (lf 3441009) (lf 17248600230)) (node (lf 3288702993) (lf 14832803997) (lf 7379454317788934766616) (lf 135250936365082))) (node (node (lf 112710479093899) (lf 516153) (lf 1135043461982748852) (lf 9371927876426256826426)) (node (lf 47830836387863) (lf 981897982089117834) (lf 3375385) (lf 141297176461332)) (node (lf 100617059360903) (lf 12617996333166656897046) (lf 3506557) (lf 1157540566511796298)) (node (lf 1523894) (lf 106390194915959185433296928) (lf 6641584557038233780252) (lf 135251071631396))))))
set_option maxRecDepth 524288 in
private def p14358 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x197c422808502e6173c19f80e8805b036426784d309aa1abc01e85ed04560e6c03384d10d6200b41fd83d1079a185c0b9808d010e197c2e781df01d3011c01980310d1a199c32d404782b2043406285030ade13da016c02d00520084013841508220a7414c819705c61a52016c4cf09aa101c146829f02a2190406c84d30d5e00f42f6822b0736056426886b1005a1a8407f810902ce140423584db10fd00b626784d5080e0a3414f81510c82036426986af007a17b4115839b098e10440c68389069e00b4235837509260da434e402d880e104426784d5007a17b4146829f02a219040c6838901b2134c357822b0736056403384d10d621654263816701fa163c023835910a605fc016802f021a21f4280846f01d1063626a84cf082a0a7c14e82c9004a0b1c34c80c90d1a173c019809b0d79059e06c84cf09a61354357803d0bda08ac1cd815900ce1344358872b021211b423785010d3a03a633584db01d614243b88616808f133c26a8407051a0a7c0a8864109a21ac426986af08220e241aa869d08da1d1c37c81430e5500fe26884cf09aa1ac426986af08da11bc34e80e90cd500f614e8299052a0a3441d800d09aa133c2ca84d30d5e011c005803d007e194a023c29f0532104408780d909a2133c26a8407051a01640a88641008e055630b80bf80fe01f4228404782aa00bc03384d1099e135435884d30d5e131c1e882590ee2142426d85170a5202fc32f80470cb608a40ee828304de09ac2c7868303ee06340b3866a808f133c26a804d008e1a342e781df110102fe26884cf09aa1ac41e8815500ce1dc428484db09ea096402c805b005e134c35784c7053a0a3403c80810b9e05cc19f80c5017e076c0f086630cb60764026817b0d1a0e5c2aa814710c61d2a440c4d5099e0d040ab84f508220a64062802f006620bc2f646f189aa133c20a840d053e0a7414a832305ea018417986a7018e04fc0a786990b9e185c320809b02321bc243fc4c70af212ca43ec22b092604342b8887b8ab6141a438c4d5099e075c22e477184b204ca129c46f04a51b46368877082fb065c0be88528ca713542678653086a21c2329c4d5099e194c346484b853a0a644254879827e03c22abc3ff0a0615bc2ab487780b2053a26fc4df09f121d6031800a90e7043443481328da30b54368447f842211fa438c43b0cb5194e21b86529083134426784d30d661354358841508220b9440fc4350d1d1a5626a84d3099e1abc32d843b0d191a4e07e872c8d2311bc40f4689856a17162e2816a8cdf032c063805f1021199e20a8411053a0a64020884082e721ac333820109a2135422881af099e134c34a86970d261054208840d10e211b4348817310ae10841bb84350d120b7c40987790cde1d620b9c4d10cce1354228817310ad21c633384d109aa114426784d30d2a1a4c43881730899199e26884d5099e134c34a86970d26199c23f846f10e2108c42b487189a2135422881af0eaa215c2108777086a10dc437c2b110db17140b4447f89a6134420f847e90d7107c42b48698a1215ec280456189be1582433c0170425219626a84d1089d218e26984cf091921860e2844e814f0a7414c8195032e004440840a5814a029c230483f86461142339c3b10ad70ecc3bf425384a612ca2a7c57b0af10da61b4854f0ad519c632482b48cdf0ab4324c53d0a2a05b22e2c5130a77154c29d458f899e163c2e285e9883e10722e2c4cf09aa19c42698673086a19bc21b86490b1e131c20a841105320a540ff81fb107e108421182e5042600bc025804d01b217142f4815b03ca0d0c42fc22b0736157e086850309ba157c232483f89aa134414e8299089e11340b781990082011400581a3010220fa42ec041008a002a213c411053e0a64087420f884e083a42dc4150822006400682e490b30a74146802b0052076242bc4d509a2113242ac3d9027d0b4615282d08aab15540994853899e11720a7c28d080e053a428c2f10671213e2948282909b0a8c15f484b82de0662424c2a5058a002a271c4e30ab915561ff85090af61552423c57b0a4121160af83e1011a04fa2a7c57b0a9d1566270855907fd210e1e681bb061614942a4c55b0a91160e2c285829083065c01582e28dc7092c10c81fe8dc307b4130816f0dc61b84150483f83da09840b781c8907b0adc1bb483b82c220bc20882a0907309840f682a0906f0e941a48835856e0b923aec75b0eba0a82419c02b001515ce077857307530ea44174709841a03ba383c7070e120a8240dc81b033d20c60b083ab022120be0b0811089e715a4279482d854e0bfa415c4bf092120a612681ac85970a9416548218af6142228dc05b037a023a26bc4d70a35147e02c882089b3136428f482785de206c0d044f18aea13c22a0c5690a81145626c85149047135426888228a9714d42a5482589aa1344412454d8aa61532412c1bf089d208e189844c90430064005481f81ca1c422b9c01b01ed14362b9850c89d315cc274481d80760322107c4d309a2083c23f4815902a0ac240dc51d0a87154c2a1481980b200a4005481785da0ad440ac53f0a6b15cc29a481389a6133c1c3848a8e4b1cfc069872490230084005451b8a36067a407c5690a3520361c4848a8e6b135426781d308b91c6e39a80d30e35202e10d848c90130a7414c817b0329) (ReplayFast.packedGroup 6 0x5442f7864301361af401886670cb905f62b281738ab613ea0b8c29f082a0a7440e415582a2052c321412f853e11fc14a840d027a04ba020c4d1099e134c359802d0082048a097c12f099e134426986b3005a105420884350d1e02b416f412f899e1344097814f8d1e050e01684d1099e134c21a86b2825f133c2688619082a104409780ad05c504be26884cf09a61acc09782290456197402685ee825f00bc23584d1099e134c359802d098e04bc2f7839b086e197402585d1092600b41a181e509a2133c26986b30736055c2b685710ade156c27b8507018a043403580e30d2e0adc34f412f89a2133c26986b3005a0134091c4370cb902fe33a848f017d0406007800a81d7197421c868e817f134426786a302021cb201fc03f0c2a182c09185fc807f00fc31681190cfd02b615285e8814b134426784a8810b1344267840d080e12a41e34057805a134c2678687086e193a01fc11d022e18fa01dc243033d00e626a8056805b1354267840d053e0a540168039027e185a01cc4d1099e1354358825907a2055c2638411053e0a6401d80390bda043c06c803f025e142c270857f096500e601c84cf09aa0a34203829f029a03e4320407f86aa0de201ec4d509a2114201dc0d30073134426784d50d6209641e8815709a61abc2638411081a0a6414a803b09b614242bc803d00fe094c25984b10cd611ac23682130d3a036401f812f0bda0e6c115810909fe13942a880850cbe1124052882306ee0d3c01c82f106aa1a6435083e306fd00e603f84d1099e135435882590076136c2bc83d1098e12c414c803d09a61abc129866b052a12cc235821308da1a740ab850901b204bc05280ed0b2a021432f829d005a072401c800b053e1a9c17f81190c8202b40a740a5893600b426a84cf082a10342038323078e0dcc33986a68073126c26884cf09aa1ac4206840700c6068c01c408589a2133c26a86b107a2055c01d84db0a120a6401e84c709a61abc2bc82530cd60a5412c84b308d6084c06c877108da1a74076807f005a165420a829f053a06bc03485cf018e032c010800b10ca0ae4378407f82e600f401d84db0af2142426884cf09aa1ac412c83d102ae00b42ca84d30d5e131c20a829f053a0a6414a886b08a2094c25981c90cd611b4109869d01b203b43b8806b0cde173a01ec423007a215a01cc683078e00e201ec4d5099e134435884d30d5e096401d84db0af20f4426384b308da1a7423582530cd600f4208840d056e08341bd407980be002a03bc429057d00f626784d5007a036434a80770cd6038421385ec80ef05c40b78864807b059401d84db0a4e134426784d50d62096426986af007a19ac10686fe807b11bc11282068077134426784d50d6209640ab802d09a61abc20a8411053e0a74280803b0cd600f42f6839b0456042c084802f01c6032c34e85cf006200cc32d868d00ee05940b7865f00d20b940ef82ab056e05cc19f884280ef0a7414c8198807b133c26a803b0cd6104414f8299021e00fc108872a8077133c26984d50d5e140401d85ed084e134426784d50d62134c357846f08fe1caa01dc22502ae0e6c0708108805b134426784d50d62134c3578067007a17b40ac839b045600ec3358077014a133c26a8085005a165400584d109aa02fa03bc4d5099e00f42f680790c82134401d866b010a00b42ca800b00b2055409380e101de1c0c0a186e8807700ec03e8077099e135403c8641007a17b4206829f052a04f430b874b022e1a0c0fb86930b1d01f626984cf101501de042802d099e134c26a86af007a17b4115839b02b2019c26886b10b2a036410680eb001601640be810d0a02140c26d84dd0a1213dc3b8861700fa01dc03f865f0b9e05cc0ef833f018905f626a84cf082a0a7c14e8299005e0664064865b0062173a0b3c15910e503ae26884cf09aa1ac41e883c90c2e03ac34e40e98ade140a042c01701d101e601684d5099e165403c800b002a01e401684cf09aa16540058019002e00f42f684d10d62134c3578411081a0a6414a8167010903a614e829901d1059e1078079005a13542678595053a0a6400580e9801a216c0cc8694814b185c1e880e10ee221a4084407b8a560a0a03cc29f10ed00ee01684d5099e1654052800b09aa1344267829f053a0a3402d8059007607640a786630c8202642e7807b00f21142052c29d0532005c006819310b61a52042c37b04261a74348866a80770164379403989421a9a016c4cf09aa00b405284cf09a613543578415053e0a74064803b0072194a016c4d5099e0214011829d051a00842e7802f005a010434683410532065407481d9011903a60b284cf09aa00f42f6815900ce1344358819b037a197c12b81df036e0314290857b09e9023626a8852810b00b426a829d053205f202bc4cf08b500b626784d50b9e00f42f6865b005a1a54018841508220b8c002800109aa133c203829f051a212401486990d7a054404d8640805b133c26a85cf0cb6078401e85ed006200b4002800109a61abc115839b02b2019c26886b1098e1054208840d053e0a54010802500ae021406284f709ba15b4249846d05be1a7415b813d0121021626784d5082a1044203833f067605cc34c8339062a0b7a016c4cf09a61354357803d0bda08ac1cd806709a21ac414a80d9005a0a0412c82570c2e)) (q (ReplayFast.packedGroup 6 0x12c2022c421058101061c880ff021100f60ab825500d204ca010c4cf09a201142f78427099e134402080bb004200f402f85970201011602080bb004200f402f84d1099e165c0238101008202ec010803d00be011409784d1099e165c388800b0022068a023c045025e1344267829f0822103414a80d906f602fc0a08046807b011402084d1099e1054208803d004200a40a5403d807a01340208059011102fe026804100b213442678597102202ee0228840809b01140068017002a032201ec045025e1344267829d052a013401e8011001e07240d186610eaa1b9c0d8876c807b103420a8045007a0c8c0208061009a0084044c4d1099e165c005403d89a2135414e82950079013626884d5053a0a54026803d807a0724043c4230899013620a804500821034191804d066600e2026c4cf09a21054044404589a2133c26986b30b2e00b420a8411008a013421a84370d1e197442e82e2809b0114020809709a2133c26986b3005a0a7c20a8411081a0a5402c813f0c32055c21a84370d1e1974171804b005e06dc02685d10bde0d0c115839b018613e42b18505021a038c07080870d3e19b415b816f0079011626884cf09a61acc0168045103d011e34f80e30c31011616d8299099e134426986b3005a10dc32e80410052011400f8597053e104420682950a3e04fc30c80bf022602ec2f780e301c21a7c023866c817f0a641068572808b134426784d30d6600b414e82990332048a020c4d1099e134c359802d053a0a640228041017e10d421b868f0cba0b6c0cc40bf817e011407288130df5039e43682b281cb02fc37a812f0df213442678411081a041437b40c9825e1344267829f0822103414c82950426044c0d1837b0cda17bc38880e50d3d02fe0a78041008a134426784d30d6600b414f8407053a0a6414684370cba0664025804d0ba217bc0a886430132026c332869b10120b0c05f4049839220fa023c2b7109600f2020c0e7099e134420a829d053e012406485d102b6011c00d80d9008a01042cb8411080e0a64146811102a217bc321803300621a3c32e813d05861a6c0bf809b0dda03f433a817b041a076400581a503f904f626884cf09a61acc1cd822b0d4603fc1f3810909fe16142a8838081cf012426884cf053e104414c811101ce17ba082c37706be1a7a073c02d099e134420a829d053e012406485d103ca011c06c810502cd012626884cf09a61acc016814f01ce053c02282db009206dc017804701b2134426784d30d6600b426385d102b610dc32e804d10be17ba075c4231049011e26884cf09a61acc016829f082a0a7402385d10192207c26884cf09a61acc01680e78096048a023c045025e134426784d30d6600b414f8411081a0a5402380eb028218640a782db06f604f434f87110dce039c21b80690cda19740b7866081d700bc016834303ca056c26884cf09a61acc03380c509fa13e429985630aba141440f802f008a04bc26884cf09a61acc01684c7053e10442068407051a0b6c1bd869f072603ac09e86f90eee10dc1b2865d07fe01342f7822b02aa042a09ec4d1099e04bc208840d06f61a7c075836102e21dd4409877881d71c44385871306be204c386404789a2133c14f84110532044c2f780eb002e011c36080310cba02ee14e82990e2601f40cb404789a2133c0a1868f053e0a6420881130bde02ec09784d30d6600b420680470c32038c34f837b0292048a075c4cf09a20a7c14c8411022617bc0b2812f005a103414a8141027a186407180e10d3e19b41bd818d00d201ac330869702de0adc075418d89a2133c26986b3005a0a6414686b9086a00c4347865d056e1b8401e414f899e13440a7414b85c21b44347413d8db61b0405e86e8825b0c5402e8090808b13442678415008a022626986b3005a104421a82e30d1d011e14f840d052a036409e404589a2133c26986b3005a0a7c20a8411081a0a540178435086e1a3c32e81b705be013402580450bde17440ac822b07360d0c04480c5008e13ec27e84f901b2156c29985630a5e1574282810b025a04f40a4c0d9025e13442678299052a186407180e10d3e19b415b821302de0252096c4d1099e101c146829f02a2190c06c84c7081a0a5436b81410292052c30c8283025a0ffa044c4cf09a200b426986b3086a1a3c21b865d0096174402685ef036e00bc14f840d052a019c044816701b2050430c806901c219840b7866c82cf00b41a184d1099e134c35985ef073608ac0ac84c70abd0226033802d099e134426986b3086a1a3c21b865d0096174402685ef008a105420882df053e103414e8299052a0654043808910f2019c26884cf053e103414a82b70d2e01ac09f8618811301f43894087825e1344267829f081a0a6414a80d90282084c30c80e10cd90126017812f09a2133c26986b3005a0a7c20a8411081a0a741fe83fb06860cf42e88697018e012c0248089010e019c32e85ef0cc21864114825502ce038c0c641b7805a134426781e303ca197402585d082e304bc26884cf08221034155836702e1068e09784d1099e134c3598411081a0a6414a821306f619b4238869e8083134426784d30d6600b4020881e831b03640b8c37b0d3d010620a841102e20b1402082e282ff133c26a846082e31344267869b008205c42e8829f0822101c14c828d0222) (q (ReplayFast.packedGroup 6 0xec6172816e875f09dc138803880b30fa402c4369809206a413981e901490d6e16a82b086af00ac0b34037817a00da0bac011032205d2130c02703ae061a0bac17504c205da17cc02b05a10bbe03181a4859f1234248825d874205220f8c1ad04ba06a20e6c1cd03ea07c40c18005035101661cf8058857b08cc150c5e902910a760d681a903db07b412e80a485331c5c361829582c6058401180110322013a146c01b02be05843844279803a03c211dc15f02c203c20d0c39d07de029a0acc4bf0915055e1e0814a8283121c0a0414d8742050a098c26104ba07f208ec23b029103f61e8854f1042211c12a8131048606e2072c3f101c903ae05c83f304f20532072c27b091204f2064c3130349031e2ee864701c617fa05dc3d507b60552005c00b06d102be00583568157002c17c405980160162054c00b02ad029e0058418814b002c150407d80fa18f2046c5c50565021e3068631022e19da042c5f10c42047430e407d8cfa045c3094053893a18b2024c063035500e603181ac805b00ac0b7402180220212005c00b07921c92005c02d0042002c26a84d3076210bc21584331026196401c80eb019100e6046880910c500b60108039064a02340e580490336031c00584d509a61344267842f085610cc01686590d5a05ec05d848d0f09012626884cf094e12a41d6823d104d008600580e50042108c21086d10092003401c800b05a60f240468415080e0a7414c8339015201f4057819500a502160c8817480fb0f2420a840710e20ce2010c08d03961354268803910ae113c1928301035e015c0ac400b81ca002c14a828d0042093c11e83c9011a072c26884cf053a0a6414a828d094e0eb403e80390ec61d7419288268043002c010807d018d008601c800b014a021401083c9011a1054203829d05320ce40eb80ab032a021c02482a3014d021603e876880430f240428020819301f406380fc8017002c3c284d1099e12a4253823d075a0ffc04681cb0eca032439a876e81930f8c41340c3855217a2005c3b1001610841e4808d0396135426884cf08b6215c3c1844f064a0c040d78057859e0baa005c3b100160af2010c0c30041002e208841505be0a940cd808d10b2015c005849b0792072c26a84cf081a101c02483c708b60c9416183af083e041406482ef0a3a0684121874a85df150c17787810ee60d6c3bf43af89aa134422780810899031e04684d5099e0a7414681d9066e116a02bc3c910b60eba010c0570042031a061c4d509a613440618021093a1a0434284370c99030e26880c307fa10dc32a849f0c950ff626984d10d52127c33d42bd857a0ec63b787350ec90af61fe877d011a1354268819b10b2059c19283ff0ef201240438759084e0ec40d7845106020af2213c4d509a610c4216868a810f1354268842310c101261e484d509a210542068323010e01221ffc3c90f050ff63be842107f70a9420e43e788420a8c20e43e389aa133c192845a87930f243be807d0ebd0f3632482b087931354267833108b50ef6153841c86b7153429d835f06a60d6c159435386be0d4a080c02502010ec60b48513076214421d7c41508220ebc02443b18a86203c1778021033d0ebe00882e4872706441c9404989aa134420a840d053a0a54024439780ba0c6c0d243938046060a131c423083904ee09d813f04c603d21c4c3d3078d0e06015818686ff0e941ce82ca867b0d7419e4379841a07f21b4c26103ce0a821b2c3ad05d9082610482c886b70b4c1be816e859f0b3c2a24359805600a43cc409581a61f6a049c0950006024a1abc15502fe0e0c17c434d86560b320a0c23302810cf61d6815486771f7406987c2862b0b4c0c4886e85ff135c28842fd86de055217dc19f047a07f215fc51d0a76150c15882bf05d50be61db83bd08310bde1b8817e85c703543d742cf89b20672166c2d702cd0b2612381fc858f130422d418f839e063c0c142c5817a01d2160c1d703050afe169832502cd0af640a82ea857706740c481cb03050ae606b829f81aa1ec2141c429003e0632140c2db004a014212cc19f047a0962135c23d04d509be116821e84d708040fe425983fa095e100816c82b303943b5404182b20102023c4cb008d055e11a88388263055c098415b899212f2062c15b018903060ad80c0821b0564086410982b20422085c1590215095626584b084a7133423242298aa613b2112c5630a8d083e2b18522840f15a427541e38aea139a0eec52f0505076e296828281130fac044404d82c60132096c019025901de00f8076808b0a8c02241bd82be21520dbc0170a35032e0b180ca8277057c09d413f82be04fa0d2c2a705f505360ae814c83470a8c15e418d85460b020bfc2a906ad05c615182ba82df0a941674167854a0b320aac2a906b1054615382f6821f0584087414f854e0be20a5c2a705f9052626984988287134c24b414189a6125209ec4cf098904ce26884ba825f018c416412385060ffc271853082270a0c299853082230cdc01482d0820b0aa41ad40fd89a6133c20884071019039639a871a819303242b5874281930ec41d7873e818f134c267802d0d5610dc32b40c389aa134401686a5093e19e205fc3b305dd02ee24f849d104d008625184a10041027604d809d0c4502261a2885080b30d241ea8418809b0d34063404784b2) (ReplayFast.packedGroup 6 0x11f411c814c83e701ac30341e1863a083a0a5c1af00d206a40e5809e8183052c1df83b9018103ae088833703ae0984160804b03e603aa025c111066e075c13082c101d6012c0b3414b905a07840a54233905a08cc0d24139827203ca119c2f106ae016417c405584660522026c04f009a0152128c41f0f7909060d882bb076107ce0f9822a847f0624027422b8306061c1178198844b014418a804e8447074c0c3420f8642029a0f8c3eb0711030602e80c1014e0ca40d241e5905a06941f483d50789078619780c083bf08e40a441dd846e076e1d1882e811f057c0b1808e8303086c0c041c783a606020e1c24d035506ee13b800a83730cac233845b094a1142060c3110181068613882730701065e1c183e302fd05f625f84a682e711a40e7845e826f00541b7813701ed056e195846708bd050e0b0815f01dd05060e981f08257071c0e180a4824b017408e412383a6060a08ec331105a0d4c0d24117843607ea089c3d307b6052a086c38302fd042e12681fc81ff0f040ab81a1105903f615e83a702fd03a61e980a6818b14e42a083650209030618c80a6817320bc418809d87460b2a043c0ef075203da042c06306d100ce0f2803280fb018407f407b884602e2029c3a10281011e16a82b2807f018c0a5403d87fa07ea019c343018205f41cc403183ce0762017c3ff005e049401783ff02360ffc017815d02be04842f9402f82be00bc30483ff02ba10aa017c3ff02ba10d420c8117007a014c019827f04820784213839b006201f41e880470afa03a401780d3021500be1ff8435022e05740b185bd083200f4029803304d2188c133802f0c5100c61ff84350832045c01e805300660784213839b02ba057c136803f04d2188c1338629047e058c2de825102a6115c219834300620214225863100d60f3c03d856502e615242ac80c106120c9c22c863280f7058c0ae85bd06860e62018c34300d206e42928173018a00be0178031032e186a029c16302ba0ffc21a81170b7a057c26684cb086618f422084430c62024c03586b4807b058c0ae83ff086a045c2de81e50866057c0ef8085087e163420e403382ba0ffc21a811704a210640a9815f0526103c01983f907220e541cd86370c6a109c0a1811d007e044c216849b04ba11d4099403382ba0ffc21a81170832057c01982210456088c31484270c4a0d0401f803d00fa0f4412e80470aee160c0ad83e50c6e121c217403d8526103c23b84af026500ce0b1815d07fe10d408b85bd04a21064209815302be105c0ed8113109e077410782250ac21604410887b006618bc07e807b067e00f409183cf02560f2c043810d0c6a00bc41a403d87fe10d408b815d02c616f412883f704a610cc01e807d04aa014c22a8457013a18ca01ec16302ba0ffc21a81170b7a094420c815f08861104042863100d206ec01e840d06150cfe0a9843504a2213c07e81db0ac2137c0b1815d07fe045c2de815f018201a40358085010e11141cc843281fb058c0ae83ff086a045c2de825102be0cfc1a1808708661104222807d010a01a407e443587fe057408a862a886705740af860f022e18e2213c3ff084e19ea03ec3ff02ba057c03e442782ba057c21343c980be0f22218c38702090ffe3a483ff0e650e660f28252844f0dc40aa405380a6128424f863e80a7014c315403390f605cc1cc8032823b104c0ae82270446186c312847b023910b62c3815a8287104c14b8483028507860ae815f04ce09b43148341007d01ee11381e10062077403d8173085910be209829702850d062098297090a050a019c03306820434216c129018901ee01881e100f60432215c11f0bf5109e30881170c750f4608b83d10c7910660ae815f02c2176c08b85d684bb05740af84a3093e01f20fcc21b03f6086c25f81f9091a20ac11c841907fe129c12583e904ba11e420e82a7000e0aa41e18187081e073c0524419897e086c415848d074211dc0a4425d843612fc246825d10550ffe10d81fe83f3091c1ff826503f11056172834b069211421d8c1b102d107be15183b0819707bc06543c983aa06b21a9c2d100b2059a151c16f068e0b420d0c345017604140d0815480ef0a8c03b40b3805202ca199c4bf08b5064e012800f00a105ee1af83c906a503fe0b1815d00520ccc05940dd800e107203fc81b05d900660b1815d02be058400c8411002e005400680dd0b5a16742dc817b01c6171c07f807f0b96046439c86c503261cc207fc16302ba16e40b0859d02be16b42e480ff0e2e1b0c38f8193831610320bdc411002a05ec37e4109821201ee074807a82f703740b1815d0b72058407c859c81bb104400a80dd020f1bf4069870081bb104406e8017001a0a5c14d80cd0e2e1b0c0cc81610316177a06ec411001a006406e86cd020e1c7a06ec0db000600042088017001a0374018815d02be17d407c86c281bb105414b815f053610343008193083205ec0fd820101ba023220cc15f02ba17d40b180b10c06026435d81070dd5105636381070e2d104636e80d30dbd103607180e1011901fe209840f00fd006600c801d0db2033436e440785aa1b3a1ffc24709510ff611a822d030902e600b81c502f102de05b800501710fce0fd838f84b607fa1c6c38f08060e320cbc22f03d205ec0cb43e3874a0e740b743c98a960aca160c0270581)))) (q (q (ReplayFast.packedGroup 6 0x58c0b0801900ee036c2d140198026058c0af81610b66006403bc6fd06c20d9c393871f02fe0b0c03b40338026025c0b1815f0066022c2d9807b0dfa0d841b387270e3e05540448282811701ec37e81290e2901ee0af8161003100ce009816302be05842d885a10b9a038c37e8019803603c2009c15f02c202f43618033001e03c43908033002e0d7405e86c3001e08040b181610026009438f804f00a20624169808d003101061b9808a806b1c9c06b871480330a3438b401788d6104c0ae815f081e0a6c14582c705f6026c375814b002e1b7400c8165084600d40bc81bf02860dec020806b017a17e414c809903b21812020c413081e1bf41bd80e0806b104c207801b00221bf41bd86c3017a038200cc2c70296006400b86dd0602026c375846b08260a5c0b1815f0526103c14d81610e2e01ec0798377006a050c001800f02ae1b0c09980bd0332105414a81c4806b0b1c0a5801906021c7c00b86dd0826103c235816102be1c5c03d80f306ee1c5406c8305060e026c37582fb0d6e058c0a98293053606bc0e4803f05de0c941aa8143001e1b0c05e8035028e04542d485990b6a080c1c88557008100d605e816302ba0584050859b09de143429a8169006a0aca03dc0170dba052c17d82c708d6104c0af840f0dfa0dec10281f301c1005e163814b00320bec38f846b0826057c20781610582017437e837b002e0b8200cc3010e3e058c0af872306061b74049807b03820062170c717040a0b82162c3090b75052e04d86eb05f60b1c38f803305821b740a182b50006003c00d85370a721b0c38b84f1040e02f4162807303621c740a58309822a1c5204dc0dd0286000c04d872085f70b1c38f815f02c20d741b380f30df90bc603e872085db015c0474017802e001a163c2c701b900ce01986fc85c3181c06d85e481c3058c0af81610b8616cc07085a2825b04b402342c7803a050a160c01502850af6209840f10790aee06a80d30e810a5636182d50e3d0a0612683c884ff09340ff40b182c605740ea80b0847f058c0af800d012108e601a859a800f058c0af808f000e02420e2c18b0b7d0646023809282fb057c0b0837304f10526069873c808f011c073c28d01b9031e39e80d30e4502ce15282628137058c0ae83370165011e1f38019838a0a6c14981c902c6057c023801901220026004841c80330a6c14981c9002a00340ce80670826105c172801905aa1afc06686c2808f06740e2829b052607240338413052e058c0af8417081e107c0a480470122003400a819905ca0dec00c82970526084c0af816105aa1b1c36986bf02fa0814334843b018d011e14d8293033a06bc14b815f051605840018005016e039c39b804701e2033c383404782c605841ae809b047e144c028853b008e1b2a073c1af0526067420f8003000a02dc209829702c6057c20b816101ce0d74078821303220b94027818902d21444112c80f05f5064614b82930426104c0a4816305360584028819902fa1d14067870e82fb0d9c35f818b05aa1914238865081cf000c0b1800502c206bc0ce80b7047e014401884470812103c11280e703220f0c0be40e782de058c0b080510062111c0d78239070e039c16a86c881cf039c0c586d4847f104c0b1841702c20b4c172823f01cd08e614b816302be0a6c0b0805102ce0664115818508b212a40fb808701b908962098163082e058416f8051080e039c0c586ce83af0e1c3ab409b8826103c20f816d01360dea018c409081e0f1c01841c580ae0a6c14981c9063e067638f810781a61ce206fc0dd016e003c0af8161028603c4100835d0ce103760198106816f1c5c0698730813708040a1408b81ae1c9a040c2a704c5015e0038449081e105c15583bd064500ce06680cf0e2900c601782930516093a003c0810116001c18d8280800f0aac0d78301082e103c1738323038a1124222808b010200c413f875104fe019c0b1815d083a001c112803303ae02c2019c4170556104c17082e70812058c0ae8339080e162c2c485930b22026c0194031881e105c15582e70646111422481c108120a2c02b803108be0fec19c4057881e105c15582e70646022c0e081c5035e0c040b1815d00ae02dc0e5874f052a067428e85190a76143415a816d06ba037c11c40578602105c20782ab05ce0c8c0e08081089206bc19280dd0396015c14a40dd82c6057406e80b0852b0a5c149829b05161d72112c16302c20892140c7610ef609fe152883284eb09d4127427784360e3c08b41e9830a07a40c3426f8056073c0c181f508bd09b622e8335027908c6246826903b70e840ef41d1873a0f7405341c38462076a0ddc22d038606ec41440ef81de03d41ef813e835b018c12481d1035909a610d849084cf07fc13781fc84c30e341c5839f02cd097613b81eb0149095619a82c684a70f4c1ce83e9014d016602c884c831b0c0c1764059831a01640aa414f868e053a010c0230041004e0098280847305840af80f10e0902761d5809c841f0a9c43a41ef854a2062025c02b0095079e25a84a6806f0b540c5803682230cc41684101854a0402025c3370222075c0258167073e056c17241918812104c1c581ee80ff0c0c0d8807e829f102c2028349078a053a010c295004105d627980a2804305d41c98191004206140bb81e704ee0ff4052414d8902) (ReplayFast.packedGroup 6 0x9cc00c408587e2116a03fc3ef07e2118a03ec32b005d007600e8373000d01ee29e85150a72203c002824080ef0be415183eb005d01d60bf81f10209001e003817e80e30d1c1a5833280b307fc0fd81a104b60062003c00700b101be00381d080db001c12e406b800e06ea034c00704a5019e00381e080b7001c1194057800e0302028c00701fd013e0038124808f001c08e4045800e04aa020c00706a500fe003829c8077001c0424037800e07b2005c007001500d600380ae8067001c0554031800e02a2017c007014d006600380a4802f001c16883eb054605fc0cb80e88027001c00781a5105a0adc12982ca801f0b5c18681a5000a059a006c0070626011400180010239001e01d800702fa0372003c01301a6001c00c831b00f601f40ce83010dde1b7c06e828d016e0034158853703c600dc362802501be003c0d8820f0e6d00360b1816105a60b540c986c4800f0374063800d081e105c00c8323033a0054003816102be03c41ae80050602004c20982b50a72034c2a082eb064a1cec1728166801b037420b841302c6103c00c8323001a05840ce8017000a014416f804f03120b4c180815f051a050c078820104220d7415e808d0ea60ab40eb80c48033004c083801301a6004c00c803f00ce00c401982930536058439b803b02ae0f04001802f01ba00d41468143016e07240fb81b100b603e42f0403f806200cc01f83c100770aec0094019803200ce0b1815f00e200ec36f80930066011a01dc03100d20a0406e807100261cf4377830300ae02f414686c501be06bc020803a80d3004c023805b00d2010607c804080d301c4181873c80b700ec03b404182be05842ea816302c2178c034859e8077058c0ae815f007617dc03485ba8077058c0ae815f00de01b42d2403180e200c400c8031033a010401d86df0067016c019403b82c6057c0c886e480631024207807f078e00bc018819d00ce0a4c0b0806b00be01c439e830301ba00ec0fb80ef000202c2035c01300d60c0c0a4406b80260524204840f078e00bc03a80890dde0ecc035408980ce004c149816101a6037401d805703ee02f4077800f0d8901ae009815d02c218c407c85ea806b004c0b1815d02be058408180fb00d600d203fc04100e21cdc177833100f701c439d406b8b3601ac2e9407782c605740af861f0be201ac2db40758026034c3a6404180ea010400980d301ba0a3439881b105fe066c149828b049e1cc40fe81b104ad01d6208819b02c6057c04980470033006420840578026058c0ae81610b7603e42cf4041847a07fc020821b00e21d22020c23d00ae0102038c0d30025015e02b801301a61cca02bc409081e00bc1e381d3007101063ad873304861d9a01dc01302ba058401a862701f2179a01ac01302ba058408180fb0bb100660b1815f00ba0064048401380261ca40af816101ba1c5406b872704220dd40794033800e006600a80dc802f0034176823e80270a5c0b1815f052611ac00b80130dba00d4019805b036e0244047821300ae0062019c46b002e004c36e80350402058c0af81610066001402e87150e46011c049830101ba03c41ae80d70e4e05f438f828d0e2e1a2440b8189075a00bc0fb807a806b0a5c149801510cd00ce0b1815f000e023c096871e8027004c07387168027004c375801708d60a5c149816504261c5406b872702fa0bc438f871502ca019c204815d02be0a4c20b840f05361c8c1918303006600d42fb80690236187c31881c905020f1a01ac72306061c54204815f081e045408f81210c1a01fc1e382810e3900ce0b1815d02be0102009c0dd0026006638f817d0069004e073803300320c94009803b00e20bbc03187150602015c0d482b5039614dc29c84f1040e027c08a807280e31c5c033829305361c740e481b100ee1c5201dc2ab00ce058c0ae815f082e103c391832306060b142d7403381ba057c0b0835d00661c9c1af82790e3d00ce1ae80dd01b200641928013002e058c0ae815f02c205f4078871f0006006c00783630e2e1b0c38a8033007601062d781150b7500ee18181a50e4500ce38f806704021adc0b1815302be105c20781610602015c1918077036606c40da871d009206a40fb81cb006613bc04f8145022a16642d58221021100ce0b1815d02c213a4286853500e605ac15881150471006606e828d0e2e11ac14b80170526084c00c801300ce0804209816302ba103c14d8715011605b428985110452203c038807500821c7c1bb83030e4600cc38e81c9007616dc397811907821702019c08b00261c5c00b820102da144c1148075003211ac14b829304261c54020871f06061c8c03180330111022e38a8017003211ac14b8293042603b438b80130402102420781af03621c74044800500c61c8c045816b0a26150c05f872f049a00bc1d683c305d20dcc181871e81171c5c0b181610312013c0c586c28113005c1ae82010352072c0ba85110a72159c0b580d708e61c9c1b9871f08760aca00cc013002e0804235829705260064109823b0006000401987150e2e080403b81b10e3a06a40d581cb03ee028c277850d02d6062403dc1850e3101de0b1815d02be16dc08a85a680671c5c0d7816d0a1e144c38a84f10452028408a80708033004c0b1815f02c201ec37e80190b62168407185cc8033004c019807b0dfa)) (q (ReplayFast.packedGroup 6 0x4c1f481e500d20f1405383d905b6010404f40478072011c058800c808f00341a780090662018c0f2801280730cc41cb800d0072011c04d804d86620c4c0a840478072003419880470126026a023c009001a0d3c00983e9078a0f4c1ec80030662010402340138662044400980050191011e057800c808303dc04480f080730024198800d069e0aac00981e5007200140b382d306fa0a9c020817b01aa094420e404180720cc4004800d069e0aac00981e5000a059c16983ad02a20c0406a809f06a21e2415780410f5e1ec405b87be808301ec3d8403981ae0032009c00d069e0024198811105960014012814f105a06941ea8011809e0f12006c331054e00341558013008e20b40a8800502ce04441cf801107b617a41bb40118662011c097801300820a9c13180110662011c416800502ce04441cf815106920b4c180805d025e003400982ab00060184172831700e201fc04281eb0072076409f8287032a013408780f704020cec1e681b1025500461988047105a00140b38111073e05441a482d306020174006801305560b94028842300210146158812b00a2034c03d87dc80a301ec3e14047810201440098047000a04441f4806300b60444004833102ce0e7c130807301ca01b422d407383fe07ec07781df091901b610b806d0205016e00480470026001408883e90662059c1cf806300c20fcc0728463007203f41c540518012011c009800502220fa41e283d707a60cc40b3839f05ea018c02e82a7083e11342298469039203ec03b404780260144023802506620694004883703ca0b2a02bc0d30fc90146198805b00261f2419881a5001a0aac0238025061e013c038809d072e016c0098787001a0cc40d28301008e016c009800300ae01441ac405781c20ef2028c35b0a72081c05e80cd00e61eac09380f0809f100c1f482e505950036009804f00120cc402881a502a2001408883e901c60f4c00687d080a30284027c013009e0c4c02b404f8026002419881a502a2001408883e901c60f4c006804e80270024198805102ce04441cf8387070a01c40a883b5002600ba038c31700e101460288331000a20b40d283bb076a0c3c086802e80a30cc41bf8051000a20b40d28113077601c6187802e80a30cc40b38111070a0d54045815080270d2c048400980e200240028051002603e4004801300e2001402880cd015702ac3d34071801200140288013013d0026198816702220e7c00483c1077e0ee4038802e813f034405580d50f35004e1988013034a00140b3815107720efc088839f005e03b4038c0710715004e19883970025026e06a80d70f69015e3e8804f81a61fba020c0ff0f9d004e198805700820224001804f000a004c41683b90135022611b80b8809f010402b83310006044406f81dd013e026a020c0570662000c012804f02ce0444020839f0692037c084840104aa01fc1f8809b08d2110425582370111015e164805681bf059c15b80f480270cc41bf801280af000c198805706fe037c009c00500a2004c08980ad06ed037e00180570662059c09d800f056e037a09dc00300ae0cc4088816701ea03b40a880df077e01c413040f582ce0dfc020808b07b60e141f881e706ed000e0018001008d015e19880f501ee027402b813f037a0f840a84139856a19c429c8201044904ce0b686710a260d742a1836502a902be06b80ae825b117422f83f5027901661228058817f006c05f40278056009a095c78d01a61e4a047c08f08a104a60fe81ff04ce08b41428212824b082c1b7813881c303843c780d30f290386092811704ee07e4092821b03fe107c01f827501c104963c880d30f1504861428291048e045208fc01904de073c0c1809904d900fe0e9821b0302088c0fd81ff046a0014124803e823b06c412c408d84e6023208dc22f046a07ea02cc1a7006207f201ec02b03d200f402c4119859207ec10a8018822b07fc25681fd04ca08b400c4109862e00ba083c2d9070605ba081c46300fe122413040ff81a61faa07ec02b01b503ee14782a0804f0f4c1f1802681d711e40ed40e1843608c203cc02900f101de20f80e0804f00ac03b4021804e03aa008c0110041023e117808e81d30cdc074408b874a022a042c3ef010903e63cf80cf0f7503ce1c382ca81b7045c10d80da81df12fc13a406b84fe01ac08540ed87820542030c0610052011a074c02902cd039e015818281c70f140a8404980920de2029c2a902b217a420e80531055038625c847c81bf054403482d081bb07ec06dc0db03fd003e194800e80a7106c02980fc81b707a40c383fd0111036610582c8818f04140aa80c5870a0db40174049841a01240fd407d866a01f2060c4c3043a0b3a05fc20d03fa07ec2118048816f083408b40b181aa1f32057c0d501a21e6a055c0d7019e034c3cf40a9819a1e92053c0050006068c1798166814b0e1c00b40a385a20a8c1f583d307c600ba02bc05d00ad0126138817902ee08bc01b4039850a0a440ec400b83fa07fc116803900920ebc00540a186261f4204fc3e101e1024622f809108b5005e00b8104813704ec078409983ea08bc00c4097849612bc13d81fe8127009416d8166812309f409e4009866220b40a8800500120c5c187843d05a2059c12a839f005d023e1388036811b097c00c408b87b60d24017408984b6) (q (ReplayFast.packedGroup 5 0x2605680110056037410a8219001a0e0c0048035002a00c401b8291048e04c425b8055076e004c01640378056037410a8219001a0e0c00c821302e611a40e781fd065601f40c1804d0176023a018c02b01ba085410c800d07060364018801900fa05ca00ac18f006d0026008802b01ba085410c800905ce0a940228263023e003c00a80110012034c0234015801a0e1401580dd070604c414882a504c60f9c10a80150416070c11581fd024a0234016c4150059011e06787a0802b040400a806480230044023804880230b9c0088048809f013c3e540498fce034c3e5401180220122016c02d06ae0e0c03e4035869a005c029803480ab025c08a404d88020132029c36b0189014614380c0809f03343d6404d87ae01bc0aa4043854a01e419b80e900be0754014845f016a06a41a580430106032a01ec32d059900be017833d031a14fc2a2850d09b20472012c0d7001d0076210801c802700940cb8017070a004a01dc0d30fa500be0d883030271008e0e6812c801f0f9c007802f007e00ec007802f0436036c0ff83f30046013c127403b807a003e01d804d001e00bc10d80db04ee07fc011804f007e093a027c287051209cc0cc8180809b003c01ec1f9005d003e3fe803d0fee1fc4017800f0056037402680450fd901363ef802b009a1e5406e8219042a00341c183850f7e03343d48015023d011610c82150056074c0918059023d005600a820b026a04dc0098086807b00bc3ef87f7001e00143f687f1005600f402680450f2900c61db82fc800b01ac126810b0dc600140e981830062069a022c2150dc600341c2802b032e0114033804f039e046400c81f7096e12b40dc8032809f00341c28067042a1b8c02280e702b600d4019806f02420264228404d860606c415f819f04d604ca017c29f009a1f943d88421003a00ba026c04d0fce0a7c3f080490fc9013614f87e50fce014c1c387e0802300041c3843102fe0dac1c483ed002101261c3810502fe01d41c480a301e60dfc202802505c9011e1c380528003000417b404184e2093c147821e807703543df403981aa1eda017c0cd0f45009e00a81ee801f003c06a87b88037006c024400f804e1fca000c387070a0e0c2128371001e0004017403784120062013c7f90fc600243fd4013804a00bc03e82dd02cd004624580550921002e005811b048a092401b803a801f10940a683d7044d000616b884d02e200041a282cc801b05fc0138104801310c41c3802702fd000e0068331002604bc17783d50006083c012800f05560d3c004830f0021004e00680d5001a00e406b87b2801f00341a7800900060cc4023800f009a) (ReplayFast.packedGroup 4 0xa000c00080bf0015001615c800c8003003c0038001000a108c00d8008801b0034007c0010f8a034c3f0400d80ae1f22004c0090f3a033c3db400b815e02ac06680f88013034c054400782ca000a002c005000e0cea002c34f000a1f0c00087c0800b000404a400380060014004800b04ee086c0fc81ff01860144127400b800a000c00087d48013000401f87d4800b000c00280090336003410d81ff04ee045c1de80ef04d203ac246400580060004002800b001900260008008800b00140fc88068017003c01f800b0026071a007c00101a61fa2001c011001e0044001800d01fa1f62008c02500070044001401383a6018c0a081ad042a008c00c40038006003a008c00301ae00e2007c03b0fe9002606987f6800f035c1714001801200a405280090086003c0008429003e001c0048029002a014c00b40018042004400780090052041c00080150252031c019801280230074007c0090086009c05f8011001d009e013802b009d009e0168009004e012c3ff88010f2e00bc0018804805b00ac401402180420022015c04b00110056014803c801302cc0018008801f011c3df40098012003c00a800f01a600ac06d87d6802b034c3e34013808207ec1f98213050e093a008c0cd01a61ea2006c0d3001d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14358 : (runProg 6 (evenMask 217) (s14358,get4 s14358 0) p14358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h52 h75 h77 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u52 (R u51 (R u49 Z2576 49) 51) 52)
  have u59 := (R u52 (R u51 (R u49 Z2577 49) 51) 52)
  have u35 := (R u52 (R u51 (R u49 Z2578 49) 51) 52)
  have u19 := (R u52 (R u51 (R u49 Z2579 49) 51) 52)
  have u116 := (R u52 Z2628 52)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s14358 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z7576 u19 19) u59 59),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1307,(R u112 Z2472 112),Z5078⟩,⟨Z283,(R u32 Z1633 32),(R Z2997 u121 121),Z5748⟩,⟨Z522,Z1924,Z3433,(R Z6174 u77 77)⟩,⟨(R (R Z984 u81 81) u115 115),(R (R Z2214 u35 35) u59 59),Z3879,Z6620⟩⟩,⟨⟨(R u65 Z115 65),(R u32 Z1419 32),(R u118 (R u113 Z2554 113) 118),Z5217⟩,⟨(R (R Z322 u3 3) u5 5),(R u96 Z1658 96),Z3115,Z5859⟩,⟨(R u9 Z631 9),(R u118 Z1970 118),Z3528,(R (R Z6258 u35 35) u75 75)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R u112 Z2274 112),Z4743,(R (R Z7186 u59 59) u75 75)⟩⟩,⟨⟨Z177,Z1482,(R u118 Z2774 118),Z5309⟩,⟨Z377,Z1763,(R u119 Z3251 119),Z5964⟩,⟨Z723,(R u48 Z2048 48),Z3665,(R Z6322 u77 77)⟩,⟨(R u118 Z1131 118),Z2338,Z4808,(R (R Z7311 u35 35) u75 75)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1556 96),(R u119 (R Z2837 u117 117) 119),Z5508⟩,⟨Z471,Z1866,Z3337,Z6046⟩,⟨(R u112 (R u96 Z822 96) 112),Z2146,Z3829,(R Z6418 u19 19)⟩,⟨(R u32 Z1218 32),(R u112 Z2389 112),Z4954,(R (R (R Z7414 u19 19) u35 35) u77 77)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u89 Z1338 89),(R u112 Z2476 112),Z5143⟩,⟨Z289,(R u96 Z1645 96),Z3044,Z5760⟩,⟨Z588,(R Z1948 u54 54),Z3452,Z6188⟩,⟨Z989,(R Z2237 u75 75),Z4012,(R (R Z6917 u75 75) u77 77)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1431 32),(R u113 Z2558 113),Z5253⟩,⟨Z336,(R u113 (R u65 Z1705 65) 113),(R (R Z3153 u117 117) u121 121),Z5866⟩,⟨Z676,Z2004,Z3615,(R Z6282 u75 75)⟩,⟨(R (R Z1091 u81 81) u117 117),(R u112 Z2281 112),Z4755,(R (R Z7200 u59 59) u77 77)⟩⟩,⟨⟨Z185,(R u89 Z1503 89),(R u118 Z2779 118),Z5362⟩,⟨Z404,Z1809,(R u48 (R u32 Z3274 32) 48),(R Z5978 u19 19)⟩,⟨Z741,(R u112 Z2067 112),Z3677,(R (R Z6342 u59 59) u77 77)⟩,⟨Z1142,(R u48 Z2360 48),Z4862,(R (R Z7325 u19 19) u75 75)⟩⟩,⟨⟨Z261,(R u32 Z1574 32),(R u119 (R u118 Z2870 118) 119),Z5635⟩,⟨Z501,(R (R Z1893 u5 5) u33 33),Z3372,Z6104⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z2159,Z3854,(R Z6448 u19 19)⟩,⟨(R u96 Z1232 96),(R u112 Z2428 112),Z5001,(R (R Z7425 u35 35) u77 77)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u89 Z1343 89),(R u112 Z2482 112),Z5184⟩,⟨Z295,(R u96 Z1649 96),(R (R Z3051 u115 115) u121 121),Z5801⟩,⟨(R Z616 u75 75),Z1954,Z3491,Z6224⟩,⟨Z1018,(R u48 Z2249 48),Z4560,(R (R Z6933 u19 19) u77 77)⟩⟩,⟨⟨Z158,(R u96 Z1445 96),(R u52 (R u51 Z2637 51) 52),Z5280⟩,⟨Z347,(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z3182 u54 54),Z5871⟩,⟨Z695,(R u119 Z2015 119),Z3619,(R Z6294 u77 77)⟩,⟨Z1101,Z2314,Z4760,(R (R (R Z7294 u19 19) u75 75) u77 77)⟩⟩,⟨⟨Z189,(R u32 Z1522 32),(R u118 (R Z2784 u117 117) 118),Z5379⟩,⟨(R u9 (R u1 Z415 1) 9),(R Z1817 u115 115),(R u112 (R u96 Z3306 96) 112),(R Z5996 u35 35)⟩,⟨(R Z775 u75 75),(R u9 Z2090 9),Z3716,(R Z6366 u35 35)⟩,⟨Z1185,(R u48 Z2364 48),Z4903,(R Z7355 u75 75)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),(R u96 Z1599 96),Z2962,Z5704⟩,⟨(R Z507 u73 73),Z1899,Z3384,(R Z6112 u77 77)⟩,⟨Z924,Z2170,Z3863,(R Z6536 u35 35)⟩,⟨(R u96 Z1242 96),(R u112 Z2433 112),Z5058,(R (R Z7451 u59 59) u77 77)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u89 Z1397 89),(R u112 Z2487 112),Z5192⟩,⟨Z308,(R u96 Z1654 96),(R Z3104 u116 116),Z5834⟩,⟨Z622,Z1959,Z3517,(R (R Z6242 u19 19) u75 75)⟩,⟨(R Z1041 u116 116),(R u48 Z2260 48),Z4733,(R Z7100 u19 19)⟩⟩,⟨⟨Z173,(R u96 Z1452 96),(R u52 Z2647 52),Z5303⟩,⟨Z351,Z1755,(R u118 Z3202 118),Z5956⟩,⟨Z716,Z2025,Z3635,(R Z6310 u77 77)⟩,⟨(R Z1119 u54 54),Z2329,Z4774,(R (R Z7299 u75 75) u77 77)⟩⟩,⟨⟨(R u65 Z221 65),(R u32 Z1535 32),(R u119 Z2833 119),Z5412⟩,⟨Z459,Z1846,Z3328,Z6034⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R Z2134 u73 73) u121 121),Z3762,(R Z6396 u59 59)⟩,⟨Z1195,(R u112 Z2378 112),Z4928,(R (R Z7381 u59 59) u75 75)⟩⟩,⟨⟨Z276,(R u96 Z1604 96),Z2987,Z5743⟩,⟨(R u9 Z513 9),Z1919,Z3395,Z6160⟩,⟨(R Z934 u81 81),Z2184,Z3874,(R Z6564 u59 59)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u48 Z2457 48),Z5066,(R Z7461 u77 77)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z7595 u19 19) u59 59),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1322,(R u112 Z2473 112),Z5105⟩,⟨Z285,(R u32 Z1642 32),Z3031,Z5749⟩,⟨(R u9 Z524 9),Z1931,Z3434,(R Z6176 u77 77)⟩,⟨(R (R Z985 u81 81) u115 115),Z2217,Z3880,(R Z6624 u59 59)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1425 32),(R u118 (R u113 Z2555 113) 118),Z5230⟩,⟨(R (R Z323 u3 3) u5 5),(R u113 (R u65 Z1695 65) 113),Z3121,Z5862⟩,⟨Z634,Z1972,Z3531,(R Z6262 u75 75)⟩,⟨Z1076,(R u112 Z2275 112),Z4744,(R (R Z7189 u19 19) u77 77)⟩⟩,⟨⟨Z180,Z1486,(R u118 Z2775 118),Z5312⟩,⟨Z378,Z1796,(R u119 Z3255 119),(R Z5966 u75 75)⟩,⟨Z735,(R u48 Z2050 48),Z3668,(R Z6324 u77 77)⟩,⟨(R u118 Z1137 118),(R Z2343 u77 77),Z4831,(R Z7313 u75 75)⟩⟩,⟨⟨(R u65 Z239 65),(R u96 Z1557 96),(R u119 (R (R Z2839 u115 115) u117 117) 119),Z5583⟩,⟨Z472,(R Z1869 u116 116),Z3339,Z6048⟩,⟨(R u112 (R u96 Z823 96) 112),Z2150,Z3830,(R Z6420 u19 19)⟩,⟨(R u32 Z1219 32),(R u48 Z2406 48),Z4957,(R (R Z7415 u19 19) u77 77)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R u89 Z1339 89),(R u112 Z2478 112),Z5147⟩,⟨Z292,(R u96 Z1646 96),(R (R Z3046 u115 115) u121 121),Z5783⟩,⟨Z590,(R Z1950 u54 54),Z3456,Z6196⟩,⟨(R u52 Z1005 52),(R Z2238 u75 75),Z4216,(R (R Z6919 u19 19) u75 75)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1432 32),(R u52 (R u51 Z2634 51) 52),Z5263⟩,⟨Z342,Z1712,(R Z3154 u121 121),Z5867⟩,⟨Z678,(R u119 Z2009 119),Z3616,(R Z6284 u75 75)⟩,⟨(R (R Z1093 u81 81) u117 117),(R u112 Z2286 112),Z4756,(R Z7220 u19 19)⟩⟩,⟨⟨Z186,(R u89 Z1505 89),(R u118 Z2780 118),Z5368⟩,⟨Z405,(R Z1812 u115 115),(R u48 (R u32 Z3280 32) 48),Z5982⟩,⟨Z742,(R u112 Z2073 112),Z3697,(R (R Z6344 u59 59) u77 77)⟩,⟨Z1148,(R u48 Z2361 48),Z4863,(R (R (R Z7330 u19 19) u59 59) u75 75)⟩⟩,⟨⟨Z262,(R u32 Z1575 32),Z2946,Z5649⟩,⟨Z504,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3375,(R Z6106 u75 75)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z2164,Z3859,(R Z6460 u35 35)⟩,⟨(R u96 Z1236 96),(R u112 Z2429 112),Z5024,(R Z7427 u77 77)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1359,(R u112 Z2483 112),Z5185⟩,⟨Z297,(R u96 Z1650 96),(R Z3075 u59 59),Z5813⟩,⟨Z617,(R u118 Z1956 118),Z3495,(R Z6228 u59 59)⟩,⟨Z1036,(R u48 Z2254 48),Z4576,(R Z6939 u77 77)⟩⟩,⟨⟨Z159,(R u96 Z1446 96),(R u52 (R u51 Z2638 51) 52),Z5287⟩,⟨Z348,(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z3184 u54 54),Z5872⟩,⟨Z697,Z2016,Z3620,(R (R Z6298 u19 19) u77 77)⟩,⟨Z1107,Z2315,Z4761,(R (R Z7295 u75 75) u77 77)⟩⟩,⟨⟨Z190,(R u32 Z1532 32),(R u118 (R Z2785 u117 117) 118),Z5381⟩,⟨(R u9 (R u1 Z417 1) 9),Z1818,(R u112 (R u96 Z3309 96) 112),Z6018⟩,⟨Z777,(R (R Z2104 u33 33) u57 57),Z3756,Z6370⟩,⟨(R u119 Z1187 119),(R u112 Z2375 112),Z4904,(R (R Z7363 u35 35) u75 75)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),(R u96 Z1600 96),(R (R Z2970 u50 50) u57 57),Z5706⟩,⟨(R Z508 u73 73),Z1901,Z3385,(R Z6120 u19 19)⟩,⟨Z927,Z2171,Z3866,Z6540⟩,⟨(R u96 Z1244 96),(R u112 Z2434 112),Z5062,(R (R Z7453 u35 35) u77 77)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u89 Z1401 89),(R u113 Z2509 113),Z5203⟩,⟨Z309,(R u96 Z1655 96),Z3105,Z5837⟩,⟨(R u9 Z625 9),(R u118 Z1960 118),Z3521,(R (R Z6244 u19 19) u75 75)⟩,⟨Z1042,(R u48 Z2261 48),Z4734,(R (R Z7173 u75 75) u77 77)⟩⟩,⟨⟨Z174,(R u96 Z1457 96),(R u52 Z2648 52),Z5304⟩,⟨Z353,Z1759,Z3207,Z5958⟩,⟨(R Z719 u77 77),(R u48 Z2039 48),Z3639,(R (R Z6314 u35 35) u77 77)⟩,⟨(R Z1121 u54 54),Z2332,Z4775,(R (R Z7300 u75 75) u77 77)⟩⟩,⟨⟨(R u65 Z226 65),(R u96 Z1546 96),(R u119 (R (R Z2834 u115 115) u117 117) 119),Z5414⟩,⟨(R u9 Z460 9),Z1848,Z3331,Z6036⟩,⟨(R u48 (R u32 Z797 32) 48),(R (R Z2135 u73 73) u121 121),Z3763,(R Z6402 u19 19)⟩,⟨(R u32 Z1209 32),(R u112 Z2385 112),Z4932,(R (R Z7402 u35 35) u77 77)⟩⟩,⟨⟨Z277,(R u96 Z1605 96),Z2988,Z5744⟩,⟨(R u9 Z515 9),(R Z1920 u117 117),Z3397,(R Z6164 u59 59)⟩,⟨Z967,Z2188,Z3875,(R Z6570 u35 35)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R u48 Z2462 48),Z5068,(R (R Z7466 u59 59) u77 77)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7610 u19 19) u59 59),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1327,(R u112 Z2474 112),Z5108⟩,⟨Z287,(R u96 Z1643 96),Z3032,Z5750⟩,⟨Z565,Z1937,Z3436,(R Z6182 u19 19)⟩,⟨(R (R Z986 u81 81) u115 115),Z2226,Z3881,(R Z6712 u59 59)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1426 32),(R u113 Z2556 113),Z5242⟩,⟨Z332,(R u113 (R u65 Z1701 65) 113),Z3134,Z5864⟩,⟨(R u9 Z637 9),Z1977,Z3533,(R Z6264 u75 75)⟩,⟨Z1082,(R u112 Z2279 112),Z4751,(R (R Z7193 u35 35) u77 77)⟩⟩,⟨⟨Z183,(R u89 Z1497 89),(R u118 Z2776 118),Z5342⟩,⟨Z379,Z1798,Z3260,(R Z5970 u77 77)⟩,⟨Z738,(R u112 Z2058 112),Z3670,(R Z6338 u77 77)⟩,⟨(R u118 Z1140 118),(R Z2344 u77 77),Z4848,(R (R (R Z7323 u19 19) u35 35) u75 75)⟩⟩,⟨⟨(R Z244 u77 77),(R u96 Z1558 96),(R (R Z2864 u54 54) u55 55),Z5586⟩,⟨Z475,(R Z1870 u116 116),Z3341,Z6054⟩,⟨Z883,Z2154,Z3831,(R (R Z6444 u19 19) u59 59)⟩,⟨(R u32 Z1221 32),(R u48 Z2407 48),Z4984,(R (R Z7416 u19 19) u77 77)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u89 Z1341 89),(R u112 Z2479 112),Z5160⟩,⟨Z293,(R u96 Z1647 96),(R (R Z3047 u115 115) u121 121),Z5785⟩,⟨Z591,Z1951,Z3488,Z6208⟩,⟨(R Z1010 u19 19),(R Z2239 u75 75),Z4236,(R Z6925 u75 75)⟩⟩,⟨⟨(R Z139 u75 75),(R u96 Z1440 96),(R u52 (R u51 Z2635 51) 52),Z5267⟩,⟨Z344,(R (R Z1733 u33 33) u50 50),(R (R Z3156 u117 117) u121 121),Z5869⟩,⟨Z690,Z2010,Z3617,(R (R Z6288 u59 59) u75 75)⟩,⟨(R (R Z1094 u81 81) u117 117),Z2295,Z4758,(R (R Z7225 u19 19) u59 59)⟩⟩,⟨⟨Z187,(R u89 Z1510 89),(R u118 (R Z2781 u117 117) 118),Z5371⟩,⟨(R u9 (R u1 Z408 1) 9),(R Z1814 u115 115),(R u48 (R u32 Z3284 32) 48),Z5990⟩,⟨(R (R Z773 u75 75) u77 77),(R u112 Z2074 112),Z3704,(R Z6346 u77 77)⟩,⟨Z1175,(R u48 Z2362 48),Z4876,(R Z7333 u75 75)⟩⟩,⟨⟨Z263,(R u32 Z1576 32),Z2958,Z5652⟩,⟨Z505,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3378,(R Z6108 u75 75)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z2167,Z3860,Z6484⟩,⟨(R u96 Z1238 96),(R u112 Z2430 112),Z5053,(R (R Z7432 u59 59) u77 77)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u89 Z1388 89),(R u112 Z2484 112),Z5186⟩,⟨Z299,(R u96 Z1651 96),Z3101,Z5815⟩,⟨(R u9 Z619 9),Z1957,Z3496,(R (R Z6234 u75 75) u77 77)⟩,⟨(R Z1037 u116 116),(R u48 Z2255 48),Z4720,(R (R Z6944 u59 59) u77 77)⟩⟩,⟨⟨Z161,(R u96 Z1450 96),(R u52 Z2645 52),Z5293⟩,⟨Z349,(R (R (R Z1737 u2 2) u33 33) u50 50),(R u118 Z3189 118),Z5879⟩,⟨Z714,(R u119 Z2020 119),Z3632,(R (R Z6300 u19 19) u77 77)⟩,⟨Z1112,Z2326,Z4762,(R (R Z7297 u75 75) u77 77)⟩⟩,⟨⟨Z191,(R u32 Z1533 32),(R u119 Z2821 119),Z5410⟩,⟨(R u9 (R u1 Z421 1) 9),(R u52 Z1834 52),(R u112 (R u96 Z3310 96) 112),(R Z6022 u59 59)⟩,⟨(R u48 (R u32 Z787 32) 48),Z2110,Z3759,Z6392⟩,⟨(R u119 Z1190 119),(R u112 Z2376 112),Z4912,(R (R (R Z7368 u35 35) u59 59) u75 75)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),(R u96 Z1602 96),Z2984,Z5707⟩,⟨(R Z509 u73 73),Z1906,Z3393,Z6132⟩,⟨(R Z932 u81 81),Z2172,Z3868,Z6544⟩,⟨(R u96 Z1245 96),(R u112 Z2435 112),Z5063,(R (R Z7454 u35 35) u77 77)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1404,(R (R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117) u121 121),Z5211⟩,⟨Z310,(R u96 Z1656 96),Z3108,Z5849⟩,⟨Z628,(R u118 Z1966 118),Z3524,(R Z6246 u75 75)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R u112 Z2269 112),Z4741,(R (R Z7179 u35 35) u75 75)⟩⟩,⟨⟨Z175,Z1466,(R u118 Z2772 118),Z5305⟩,⟨Z354,Z1760,(R Z3234 u59 59),Z5960⟩,⟨(R Z720 u77 77),(R u48 Z2044 48),Z3641,(R Z6318 u77 77)⟩,⟨Z1127,Z2333,Z4779,(R (R Z7304 u75 75) u77 77)⟩⟩,⟨⟨(R u65 Z227 65),(R u96 Z1547 96),(R u119 (R (R Z2835 u115 115) u117 117) 119),Z5417⟩,⟨(R u9 Z463 9),Z1851,Z3333,(R Z6038 u75 75)⟩,⟨(R u112 (R u96 Z813 96) 112),Z2136,Z3764,(R Z6404 u19 19)⟩,⟨(R u32 Z1212 32),(R u112 Z2386 112),Z4939,(R Z7404 u77 77)⟩⟩,⟨⟨Z281,(R u96 Z1607 96),(R Z2993 u121 121),Z5745⟩,⟨Z518,(R Z1922 u117 117),Z3399,(R Z6170 u75 75)⟩,⟨Z968,Z2189,Z3876,(R (R Z6596 u35 35) u59 59)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R u48 Z2465 48),Z5072,(R (R Z7472 u59 59) u77 77)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R (R Z7658 u35 35) u59 59),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1333,(R u112 Z2475 112),Z5120⟩,⟨Z288,(R u96 Z1644 96),Z3035,Z5751⟩,⟨Z567,Z1942,Z3437,Z6186⟩,⟨(R (R Z988 u81 81) u115 115),Z2229,Z3886,(R Z6811 u19 19)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1430 32),(R u113 Z2557 113),Z5249⟩,⟨Z333,(R u113 (R u65 Z1704 65) 113),(R (R Z3152 u117 117) u121 121),Z5865⟩,⟨Z671,Z1992,Z3564,(R Z6266 u75 75)⟩,⟨(R (R Z1090 u81 81) u117 117),(R u112 Z2280 112),Z4753,(R Z7195 u77 77)⟩⟩,⟨⟨Z184,(R u89 Z1499 89),(R u118 Z2778 118),Z5345⟩,⟨Z403,Z1800,Z3264,Z5974⟩,⟨Z739,(R u112 Z2061 112),Z3675,(R Z6340 u77 77)⟩,⟨(R u118 Z1141 118),(R Z2345 u77 77),Z4861,(R (R Z7324 u19 19) u75 75)⟩⟩,⟨⟨Z247,(R u32 Z1573 32),(R u119 (R u118 Z2869 118) 119),Z5624⟩,⟨Z478,Z1871,Z3352,Z6092⟩,⟨Z894,Z2156,Z3845,(R Z6446 u19 19)⟩,⟨(R u96 Z1229 96),(R u48 Z2408 48),Z4993,(R (R (R Z7421 u19 19) u59 59) u77 77)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u89 Z1342 89),(R u112 Z2480 112),Z5183⟩,⟨Z294,(R u96 Z1648 96),(R Z3048 u121 121),Z5788⟩,⟨(R Z614 u75 75),(R u118 Z1953 118),Z3489,Z6222⟩,⟨Z1016,(R Z2241 u75 75),Z4512,(R (R Z6930 u59 59) u75 75)⟩⟩,⟨⟨Z141,(R u96 Z1444 96),(R u52 (R u51 Z2636 51) 52),Z5272⟩,⟨Z345,(R (R Z1734 u2 2) u33 33),(R (R Z3157 u117 117) u121 121),Z5870⟩,⟨Z694,Z2014,Z3618,(R Z6290 u75 75)⟩,⟨Z1095,Z2312,Z4759,(R (R Z7293 u75 75) u77 77)⟩⟩,⟨⟨Z188,(R Z1516 u77 77),(R u118 (R Z2782 u117 117) 118),Z5372⟩,⟨(R u9 (R u1 Z411 1) 9),(R Z1815 u115 115),(R u112 (R u96 Z3300 96) 112),(R Z5994 u35 35)⟩,⟨(R Z774 u77 77),Z2083,Z3708,(R Z6350 u19 19)⟩,⟨(R u119 Z1181 119),(R u48 Z2363 48),Z4900,(R Z7336 u75 75)⟩⟩,⟨⟨Z267,(R u32 Z1578 32),Z2959,Z5671⟩,⟨(R Z506 u73 73),(R (R (R Z1897 u5 5) u33 33) u53 53),Z3382,(R Z6110 u77 77)⟩,⟨Z920,Z2169,Z3861,(R Z6488 u59 59)⟩,⟨(R u96 Z1241 96),(R u112 Z2432 112),Z5056,(R Z7446 u77 77)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u89 Z1390 89),(R u112 Z2485 112),Z5189⟩,⟨Z300,(R u96 Z1653 96),(R Z3103 u116 116),Z5816⟩,⟨Z621,(R u118 Z1958 118),Z3509,(R Z6238 u75 75)⟩,⟨(R Z1040 u116 116),(R u48 Z2259 48),Z4732,(R (R Z6969 u19 19) u59 59)⟩⟩,⟨⟨(R (R Z164 u2 2) u3 3),(R u96 Z1451 96),(R u52 Z2646 52),Z5298⟩,⟨Z350,Z1749,(R u118 Z3193 118),(R Z5891 u75 75)⟩,⟨Z715,(R u119 Z2022 119),Z3633,(R Z6302 u77 77)⟩,⟨Z1116,Z2327,Z4769,(R (R (R Z7298 u35 35) u75 75) u77 77)⟩⟩,⟨⟨Z193,(R u32 Z1534 32),(R u119 Z2822 119),Z5411⟩,⟨(R u9 (R u1 Z424 1) 9),Z1845,Z3322,Z6032⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R Z2133 u73 73) u121 121),Z3760,(R Z6394 u59 59)⟩,⟨(R u119 Z1193 119),(R u112 Z2377 112),Z4916,(R (R Z7375 u59 59) u75 75)⟩⟩,⟨⟨Z275,(R u96 Z1603 96),Z2985,Z5720⟩,⟨(R Z510 u73 73),(R Z1918 u117 117),Z3394,Z6144⟩,⟨(R Z933 u81 81),Z2183,Z3873,Z6560⟩,⟨(R u89 Z1281 89),(R u48 Z2456 48),Z5064,(R (R (R Z7459 u35 35) u59 59) u77 77)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z1411 u75 75),(R u118 (R u113 Z2553 113) 118),Z5213⟩,⟨(R (R Z321 u3 3) u5 5),(R u96 Z1657 96),Z3109,Z5852⟩,⟨(R u9 Z630 9),(R u118 Z1969 118),Z3525,(R Z6254 u75 75)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R u112 Z2273 112),Z4742,(R Z7181 u75 75)⟩⟩,⟨⟨Z176,Z1480,(R u118 Z2773 118),Z5306⟩,⟨Z375,Z1762,(R u119 Z3248 119),Z5962⟩,⟨(R Z721 u77 77),(R u48 Z2045 48),Z3661,(R Z6320 u77 77)⟩,⟨(R u118 Z1128 118),Z2335,Z4789,(R (R (R Z7305 u59 59) u75 75) u77 77)⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1549 96),(R u119 (R (R Z2836 u115 115) u117 117) 119),Z5505⟩,⟨(R u9 Z469 9),(R Z1865 u116 116),Z3335,(R Z6042 u77 77)⟩,⟨(R u112 (R u96 Z819 96) 112),Z2144,Z3828,(R (R Z6416 u19 19) u35 35)⟩,⟨(R u32 Z1215 32),(R u112 Z2387 112),Z4942,(R (R Z7409 u59 59) u77 77)⟩⟩,⟨⟨Z282,(R u32 Z1628 32),(R Z2994 u121 121),Z5746⟩,⟨Z519,(R Z1923 u117 117),Z3432,(R Z6172 u75 75)⟩,⟨Z979,(R Z2211 u35 35),Z3878,Z6604⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R u48 Z2471 48),Z5075,(R (R Z7499 u19 19) u59 59)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14358 ok14358)
