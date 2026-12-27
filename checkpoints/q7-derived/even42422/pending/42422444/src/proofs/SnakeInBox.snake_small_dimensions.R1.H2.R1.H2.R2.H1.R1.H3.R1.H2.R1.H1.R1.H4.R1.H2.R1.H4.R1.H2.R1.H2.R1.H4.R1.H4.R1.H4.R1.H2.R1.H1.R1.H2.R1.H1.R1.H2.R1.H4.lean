import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s25861 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9371927866530652176424) (lf 90119) (lf 90119)) (node (lf 34638307680295) (lf 141298384797734) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401685) (lf 675618016410648590) (lf 5973401685) (lf 5973401685)) (node (lf 1056881) (lf 115455700910116) (lf 1056881) (lf 1056881))) (node (node (lf 46732801155093) (lf 9371864822732938641460) (lf 46732801155093) (lf 46732801155093)) (node (lf 8389107757) (lf 141303082745924) (lf 8389107757) (lf 8389107757)) (node (lf 14967038159) (lf 82470754238484) (lf 14967038159) (lf 14967038159)) (node (lf 3162419) (lf 93465870893098) (lf 3162419) (lf 3162419))) (node (node (lf 1318945) (lf 9298276022413756923988) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 1157562559563251828) (lf 1646665) (lf 1646665)) (node (lf 1639378441600868396) (lf 111058056986644) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3342709) (lf 1062947375977168946) (lf 3342709) (lf 3342709))) (node (node (lf 15906250925) (lf 97867339808788) (lf 15906250925) (lf 15906250925)) (node (lf 14027448521) (lf 891810587452260360) (lf 14027448521) (lf 14027448521)) (node (lf 8121147447) (lf 8707809041183276679190) (lf 8121147447) (lf 8121147447)) (node (lf 8043735262827291246616) (lf 945866979804856394) (lf 8043735262827291246616) (lf 8043735262827291246616)))) (node (node (node (lf 22541666230281) (lf 8855337969871575646252) (lf 22541666230281) (lf 22541666230281)) (node (lf 105015642742935) (lf 1157522972178006058) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564270233) (lf 747675610851360782) (lf 14564270233) (lf 14564270233)) (node (lf 3547567) (lf 7305676356389798494246) (lf 3547567) (lf 3547567))) (node (node (lf 47832446984199) (lf 9372026953419035902006) (lf 47832446984199) (lf 47832446984199)) (node (lf 8523341855) (lf 141300532576326) (lf 8523341855) (lf 8523341855)) (node (lf 1810649) (lf 765703198936973332) (lf 1810649) (lf 1810649)) (node (lf 3506497) (lf 945849387216158762) (lf 3506497) (lf 3506497))) (node (node (lf 3691372583) (lf 88520752545800) (lf 3691372583) (lf 3691372583)) (node (lf 120410416455883) (lf 82464848642056) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584210991) (lf 135247849963540) (lf 7584210991) (lf 7584210991)) (node (lf 3416479) (lf 1062960569982206020) (lf 3416479) (lf 3416479))) (node (node (lf 855780697969082534) (lf 141303753916436) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 119861130461395) (lf 909835981346619400) (lf 119861130461395) (lf 119861130461395)) (node (lf 113643749955258445950812216) (lf 91264028819492) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 9150485866255372320796) (lf 1108000964973756498) (lf 9150485866255372320796) (lf 9150485866255372320796)))) (node (node (node (lf 1679533) (lf 9298276000423524368428) (lf 1679533) (lf 1679533)) (node (lf 12416639145) (lf 93469293789226) (lf 12416639145) (lf 12416639145)) (node (lf 138003676356811) (lf 78072305451022) (lf 138003676356811) (lf 138003676356811)) (node (lf 3326229) (lf 891803992664358950) (lf 3326229) (lf 3326229))) (node (node (lf 84628054252200188107210760) (lf 9298276008120105762874) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564861) (lf 1157559258209747018) (lf 1564861) (lf 1564861)) (node (lf 909417) (lf 93465870680084) (lf 909417) (lf 909417)) (node (lf 3342667) (lf 9224480015829785559082) (lf 3342667) (lf 3342667))) (node (node (lf 31338833158153) (lf 17247879176) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306155323595) (lf 82467935666184) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846332147) (lf 747680008897871894) (lf 16846332147) (lf 16846332147)) (node (lf 9371864802941729341456) (lf 135247849963588) (lf 9371864802941729341456) (lf 9371864802941729341456))) (node (node (lf 16174686377) (lf 141297311350806) (lf 16174686377) (lf 16174686377)) (node (lf 120960776315090) (lf 1098993765584617480) (lf 120960776315090) (lf 120960776315090)) (node (lf 140204578791611) (lf 93465870680100) (lf 140204578791611) (lf 140204578791611)) (node (lf 9297996769550045495326) (lf 1126035154961088616) (lf 9297996769550045495326) (lf 9297996769550045495326)))) (node (node (node (lf 113811198713999) (lf 9371900848231422787630) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685107371) (lf 1157554858552557618) (lf 12685107371) (lf 12685107371)) (node (lf 14832853205) (lf 1062927584633618446) (lf 14832853205) (lf 14832853205)) (node (lf 3178789) (lf 1125991174495862822) (lf 3178789) (lf 3178789))) (node (node (lf 1279055281669775380) (lf 9298113888429124780108) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 46734412161093) (lf 141303082745960) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642281) (lf 6979878932) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408225) (lf 9224263847445717893170) (lf 3408225) (lf 3408225))) (node (node (lf 102816082665643) (lf 945844441963970574) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912858267791) (lf 91264028819464) (lf 114912858267791) (lf 114912858267791)) (node (lf 1675405039931916340) (lf 891795194289618966) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 7822230218754297856024) (lf 1062958370959196230) (lf 7822230218754297856024) (lf 7822230218754297856024))) (node (node (lf 1482805) (lf 10805379108) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 675618010907705358) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067180221) (lf 7382532132) (lf 139105067180221) (lf 139105067180221)) (lf 8043618178033072422952)))) (node (node (node (node (lf 2617319431) (lf 9372062974519473537064) (lf 2617319431) (lf 2617319431)) (node (lf 65424633159703) (lf 945847186716147745) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973385241) (lf 78069889269774) (lf 5973385241) (lf 5973385241)) (node (lf 2105585) (lf 129749620686884) (lf 2105585) (lf 2105585))) (node (node (lf 1243039680132481045) (lf 9298113875234985246772) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12685107357) (lf 135250735710276) (lf 12685107357) (lf 12685107357)) (node (lf 14966972575) (lf 93461307228180) (lf 14966972575) (lf 14966972575)) (node (lf 3309875) (lf 7453376411968333201450) (lf 3309875) (lf 3309875))) (node (node (lf 270353) (lf 9298239996915272777818) (lf 270353) (lf 270353)) (node (lf 57729259970569) (lf 747675606019325960) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639725) (lf 115456103563284) (lf 139104127639725) (lf 139104127639725)) (node (lf 3449251) (lf 1125997771565678642) (lf 3449251) (lf 3449251))) (node (node (lf 25841409253391) (lf 111061479538708) (lf 25841409253391) (lf 25841409253391)) (node (lf 16174948553) (lf 1062947375842476040) (lf 16174948553) (lf 16174948553)) (node (lf 140204444672183) (lf 1098960780235964438) (lf 140204444672183) (lf 140204444672183)) (node (lf 9372080980121890029592) (lf 1062960569982451786) (lf 9372080980121890029592) (lf 9372080980121890029592)))) (node (node (node (lf 9740061028098951421958) (lf 9298077842039919706156) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 9076653869361651925158) (lf 891806189405683745) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398278219) (lf 765690009360875534) (lf 51133398278219) (lf 51133398278219)) (node (lf 3293449) (lf 8707628905994274553894) (lf 3293449) (lf 3293449))) (node (node (lf 10256777044239291965446) (lf 8043708259921224646714) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 17114325179) (lf 1107994370789785670) (lf 17114325179) (lf 17114325179)) (node (lf 1777873) (lf 1062940778772611092) (lf 1777873) (lf 1777873)) (node (lf 3195205) (lf 9076743933653255077930) (lf 3195205) (lf 3195205))) (node (node (lf 100617059377319) (lf 93467145748488) (lf 100617059377319) (lf 100617059377319)) (node (lf 1053962173398221003) (lf 97859890479112) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 8523735119) (lf 1126035154961088532) (lf 8523735119) (lf 8523735119)) (node (lf 7379382255796850196496) (lf 115455700910148) (lf 7379382255796850196496) (lf 7379382255796850196496))) (node (node (lf 855780147877691534) (lf 747686058896179222) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1744981) (lf 108859033698312) (lf 1744981) (lf 1744981)) (node (lf 1153058410315284664) (lf 91266444738596) (lf 1153058410315284664) (lf 1153058410315284664)) (node (lf 9298077833243826683932) (lf 9076861049233799479378) (lf 9298077833243826683932) (lf 9298077833243826683932)))) (node (node (node (lf 17043571204107) (lf 7822230230848925761582) (lf 17043571204107) (lf 17043571204107)) (node (lf 16711622837) (lf 1157560355573907498) (lf 16711622837) (lf 16711622837)) (node (lf 14698569931) (lf 1107963581578117134) (lf 14698569931) (lf 14698569931)) (node (lf 3408153) (lf 909818391576526886) (lf 3408153) (lf 3408153))) (node (node (lf 972878685320454294) (lf 9371864833728054919240) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 2105535) (lf 1157562556744679498) (lf 2105535) (lf 2105535)) (node (lf 974959) (lf 891810587452260372) (lf 974959) (lf 974959)) (node (lf 3162451) (lf 97863514751026) (lf 3162451) (lf 3162451))) (node (node (lf 101166882300070) (lf 141304022384648) (lf 101166882300070) (lf 101166882300070)) (node (lf 15906480331) (lf 91262015537160) (lf 15906480331) (lf 15906480331)) (node (lf 16577880275) (lf 765694407004733462) (lf 16577880275) (lf 16577880275)) (node (lf 6641539518842936737816) (lf 7748542346939895201862) (lf 6641539518842936737816) (lf 6641539518842936737816))) (node (node (lf 32439284441139) (lf 1157560354231730198) (lf 32439284441139) (lf 32439284441139)) (node (lf 134155184308437) (lf 135247849914376) (lf 134155184308437) (lf 134155184308437)) (node (lf 9372081034555501134010) (lf 891810587452260388) (lf 9372081034555501134010) (lf 9372081034555501134010)) (node (lf 8043681222930297585694) (lf 1108019656671527022) (lf 8043681222930297585694) (lf 8043681222930297585694)))) (node (node (node (lf 113261375783055) (lf 9150666020136072118318) (lf 113261375783055) (lf 113261375783055)) (node (lf 12819325099) (lf 1157559256599134258) (lf 12819325099) (lf 12819325099)) (node (lf 16980353237) (lf 9003074035555431710734) (lf 16980353237) (lf 16980353237)) (node (lf 3309861) (lf 1125991174495911974) (lf 3309861) (lf 3309861))) (node (node (lf 1548445) (lf 9298239989218691383372) (lf 1548445) (lf 1548445)) (node (lf 178126521434181) (lf 141303619682408) (lf 178126521434181) (lf 178126521434181)) (node (lf 16846266603) (lf 135247849619476) (lf 16846266603) (lf 16846266603)) (node (lf 3539297) (lf 909824988646293554) (lf 3539297) (lf 3539297))) (node (node (lf 128655344124075) (lf 1062938032275816462) (lf 128655344124075) (lf 128655344124075)) (node (lf 122609439662223) (lf 91266847391752) (lf 122609439662223) (lf 122609439662223)) (node (lf 139104664461525) (lf 82470754615318) (lf 139104664461525) (lf 139104664461525)) (node (lf 7527091320773662916632) (lf 1126008766681907270) (lf 7527091320773662916632) (lf 7527091320773662916632))) (node (node (lf 64324987412501) (lf 10805428260) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804653068499) (lf 801718802353127438) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445872510601273245884) (lf 909835981346619428) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 9371783751342576058408)))) (node (node (node (node (lf 4764852231) (lf 9371729710346070769708) (lf 4764852231) (lf 4764852231)) (node (lf 101717107859607) (lf 141298385092646) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384981) (lf 78072707842062) (lf 14564384981) (lf 14564384981)) (node (lf 3252619) (lf 137447141605412) (lf 3252619) (lf 3252619))) (node (node (lf 30238650343447) (lf 9371927873127721943092) (lf 30238650343447) (lf 30238650343447)) (node (lf 16980091061) (lf 141304022384708) (lf 16980091061) (lf 16980091061)) (node (lf 761937) (lf 111055640756244) (lf 761937) (lf 761937)) (node (lf 3506487) (lf 891806192090267690) (lf 3506487) (lf 3506487))) (node (node (lf 1319057) (lf 9372063014101892137072) (lf 1319057) (lf 1319057)) (node (lf 118761216090310) (lf 891790796242665480) (lf 118761216090310) (lf 118761216090310)) (node (lf 9298240007368016167116) (lf 7382827028) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3187075) (lf 108858631045188) (lf 3187075) (lf 3187075))) (node (node (lf 97318524510375) (lf 10805379092) (lf 97318524510375) (lf 97318524510375)) (node (lf 50033618231379) (lf 1125997771565187080) (lf 50033618231379) (lf 50033618231379)) (node (lf 1144050661371822294) (lf 9076861016248450646038) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 7822176177757792567324) (lf 1062960570116702282) (lf 7822176177757792567324) (lf 7822176177757792567324)))) (node (node (node (lf 2885804043) (lf 9371873825534146887724) (lf 2885804043) (lf 2885804043)) (node (lf 3825655849) (lf 909820591874850858) (lf 3825655849) (lf 3825655849)) (node (lf 12765696389844770185298) (lf 7305712371992677990414) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3375377) (lf 801732000116785190) (lf 3375377) (lf 3375377))) (node (node (lf 117658348617879) (lf 9371873833230728282170) (lf 117658348617879) (lf 117658348617879)) (node (lf 12819226783) (lf 1157540566511796298) (lf 12819226783) (lf 12819226783)) (node (lf 1712289) (lf 1125991174495322132) (lf 1712289) (lf 1712289)) (node (lf 3342661) (lf 1107978974741200938) (lf 3342661) (lf 3342661))) (node (node (lf 12215238823) (lf 17247535112) (lf 12215238823) (lf 12215238823)) (node (lf 128657491869899) (lf 115454224007176) (lf 128657491869899) (lf 128657491869899)) (node (lf 62129856946225) (lf 945838390623109142) (lf 62129856946225) (lf 62129856946225)) (node (lf 7379481334988652527632) (lf 7382827076) (lf 7379481334988652527632) (lf 7379481334988652527632))) (node (node (lf 3288670225) (lf 1157522970835828758) (lf 3288670225) (lf 3288670225)) (node (lf 64327135158293) (lf 111057654333448) (lf 64327135158293) (lf 64327135158293)) (node (lf 69827377979483) (lf 1107976775717404708) (lf 69827377979483) (lf 69827377979483)) (node (lf 7379481342685233922078) (lf 9224471030620763357266) (lf 7379481342685233922078) (lf 7379481342685233922078)))) (node (node (node (lf 25840603766799) (lf 9371783754641110941742) (lf 25840603766799) (lf 25840603766799)) (node (lf 1531963) (lf 141299190104114) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 891790798927478798) (lf 6241869909) (lf 6241869909)) (node (lf 3440925) (lf 945847188595556390) (lf 3440925) (lf 3440925))) (node (node (lf 14698373277) (lf 9371873840927309676616) (lf 14698373277) (lf 14698373277)) (node (lf 2105533) (lf 1062964969438281810) (lf 2105533) (lf 2105533)) (node (lf 974887) (lf 1062947375842476052) (lf 974887) (lf 974887)) (node (lf 3293523) (lf 1107983372787417138) (lf 3293523) (lf 3293523))) (node (node (lf 1400875) (lf 747686058359308302) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 108856349065224) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 7305712376390724501526) (lf 16309182643) (lf 16309182643)) (node (lf 6641584554839210524696) (lf 9076707920249398837318) (lf 6641584554839210524696) (lf 6641584554839210524696))) (node (node (lf 168229171806259) (lf 93469293232164) (lf 168229171806259) (lf 168229171806259)) (node (lf 65426915254295) (lf 1108015258624950280) (lf 65426915254295) (lf 65426915254295)) (node (lf 9372076526007534436538) (lf 97863917256740) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 7379481348182792060968))) (node (node (node (lf 10035244966473436872712) (lf 9150422829054728552500) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 138001260109995) (lf 111061479538756) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353181) (lf 9224470993237368012814) (lf 16980353181) (lf 16980353181)) (node (lf 3309863) (lf 801734199140040746) (lf 3309863) (lf 3309863))) (node (node (lf 10551816850933027094542) (lf 9372081008709192351820) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 5839069255) (lf 1157559260491448428) (lf 5839069255) (lf 5839069255)) (node (lf 16846250155) (lf 1062958370958917652) (lf 16846250155) (lf 16846250155)) (node (lf 3342701) (lf 945853785665323058) (lf 3342701) (lf 3342701))) (node (node (lf 59926403964965) (lf 1125988427059118094) (lf 59926403964965) (lf 59926403964965)) (node (lf 999913480378695822) (lf 891806189405683720) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 9298276040563618382004) (lf 891795196571336726) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 7600959361861928157208) (lf 9224434995226674561094) (lf 7600959361861928157208) (lf 7600959361861928157208))) (node (node (lf 134702859460787) (lf 141303753916452) (lf 134702859460787) (lf 134702859460787)) (node (lf 135804653068487) (lf 78072305057806) (lf 135804653068487) (lf 135804653068487)) (node (lf 115457138711701987074490430) (lf 1098987168514752548) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 9298059825442386935848)))) (node (node (node (node (lf 13745036271623) (lf 8043618180232095678508) (lf 13745036271623) (lf 13745036271623)) (node (lf 135802505322675) (lf 141298385141798) (lf 135802505322675) (lf 135802505322675)) (node (lf 14564368585) (lf 747675608032788494) (lf 14564368585) (lf 14564368585)) (node (lf 3326211) (lf 135247849963556) (lf 3326211) (lf 3326211))) (node (node (lf 47832447000599) (lf 7822338321638029361206) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341815) (lf 945864784204152902) (lf 4228341815) (lf 4228341815)) (node (lf 1827033) (lf 7382269972) (lf 1827033) (lf 1827033)) (node (lf 3375425) (lf 7748542331546732412970) (lf 3375425) (lf 3375425))) (node (node (lf 160532187676709) (lf 17247830049) (lf 160532187676709) (lf 160532187676709)) (node (lf 1486237360290627659) (lf 78072707661832) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9298226494919463764140) (lf 129749754937364) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3309947) (lf 1107994367903711300) (lf 3309947) (lf 3309947))) (node (node (lf 96218744414351) (lf 10805428244) (lf 96218744414351) (lf 96218744414351)) (node (lf 185823505596499) (lf 129749620391944) (lf 185823505596499) (lf 185823505596499)) (node (lf 1144050111280234678) (lf 9076897045045469675542) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 7527082315773431414812) (lf 9076897073632771997770) (lf 7527082315773431414812) (lf 7527082315773431414812)))) (node (node (node (lf 1417361) (lf 9298140892434703007788) (lf 1417361) (lf 1417361)) (node (lf 3825541145) (lf 93469293740074) (lf 3825541145) (lf 3825541145)) (node (lf 14832853203) (lf 801718806379905038) (lf 14832853203) (lf 14832853203)) (node (lf 3490065) (lf 91266444984358) (lf 3490065) (lf 3490065))) (node (node (lf 13745439023113) (lf 9150566947541339553850) (lf 13745439023113) (lf 13745439023113)) (node (lf 516153) (lf 141300801011786) (lf 516153) (lf 516153)) (node (lf 1990891) (lf 909820588183601172) (lf 1990891) (lf 1990891)) (node (lf 3162443) (lf 1098971775352291370) (lf 3162443) (lf 3162443))) (node (node (lf 22542605918217) (lf 115459526115336) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710789) (lf 135247849226248) (lf 59928551710789) (lf 59928551710789)) (node (lf 140753663525072) (lf 747680006079299606) (lf 140753663525072) (lf 140753663525072)) (node (lf 7822320286348798918672) (lf 129749754937412) (lf 7822320286348798918672) (lf 7822320286348798918672))) (node (node (lf 11879702673) (lf 1157533965952270358) (lf 11879702673) (lf 11879702673)) (node (lf 102762974726248130400518164) (lf 1107996566926999560) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1702428837122097210) (lf 891806189405683748) (lf 1702428837122097210) (lf 1702428837122097210)) (node (lf 7896017198347805163550) (lf 134148204118120) (lf 7896017198347805163550) (lf 7896017198347805163550)))) (node (node (node (lf 81605370723237347941498886) (lf 7822347324439237607470) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11585104751533025091626) (lf 1157540564901183538) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 6241820749) (lf 945833994053369870) (lf 6241820749) (lf 6241820749)) (node (lf 3408159) (lf 1062940778773151782) (lf 3408159) (lf 3408159))) (node (node (lf 119859250970780) (lf 9372081006510169096264) (lf 119859250970780) (lf 119859250970780)) (node (lf 1450145) (lf 1108000967859552338) (lf 1450145) (lf 1450145)) (node (lf 8121032777) (lf 1125997771565187092) (lf 8121032777) (lf 8121032777)) (node (lf 3359067) (lf 891810589734125618) (lf 3359067) (lf 3359067))) (node (node (lf 1342104577880981547) (lf 801729253887852558) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 100949364644900102929465358) (lf 7382269960) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727597867061) (lf 8707664925995200561174) (lf 68727597867061) (lf 68727597867061)) (node (lf 9297933715856727310360) (lf 945864780781600838) (lf 9297933715856727310360) (lf 9297933715856727310360))) (node (node (lf 1089973376620331187) (lf 10805084196) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 65427317907479) (lf 137447141654536) (lf 65427317907479) (lf 65427317907479)) (node (lf 114852675792889672658288700) (lf 111055641018404) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 7822230227550390878248))) (node (node (node (lf 114910844559503) (lf 9150485879449511854132) (lf 114910844559503) (lf 114910844559503)) (node (lf 4094124077) (lf 10805379140) (lf 4094124077) (lf 4094124077)) (node (lf 8523603999) (lf 82467935666196) (lf 8523603999) (lf 8523603999)) (node (lf 3260715) (lf 909820588183814186) (lf 3260715) (lf 3260715))) (node (node (lf 10671546511) (lf 9298239990318203011150) (lf 10671546511) (lf 10671546511)) (node (lf 118211393167559) (lf 135250735710318) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930637) (lf 1126008766681628692) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506545) (lf 97863917699122) (lf 3506545) (lf 3506545))) (node (node (lf 11879686315) (lf 91270269943828) (lf 11879686315) (lf 11879686315)) (node (lf 7583965261) (lf 93465870680072) (lf 7583965261) (lf 7583965261)) (node (lf 8523817079) (lf 909809595080851478) (lf 8523817079) (lf 8523817079)) (node (lf 9371846792941266337816) (lf 9076897071433748742214) (lf 9371846792941266337816) (lf 9371846792941266337816))) (node (node (lf 134152768102578) (lf 1157518573862993958) (lf 134152768102578) (lf 134152768102578)) (node (lf 9076798002144061571222) (lf 1107963581577723918) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105473) (lf 111057654333476) (lf 2105473) (lf 2105473)) (lf 8855364989270316662824))))) (node (node (node (node (node (lf 17314168838) (lf 9298239969427482083368) (lf 17314168838) (lf 17314168838)) (node (lf 30239992635415) (lf 891803996489564198) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401673) (lf 747675606019506190) (lf 5973401673) (lf 5973401673)) (node (lf 2105599) (lf 115456103563300) (lf 2105599) (lf 2105599))) (node (node (lf 46732801187861) (lf 7822347327737772490804) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107741) (lf 10805428292) (lf 8389107741) (lf 8389107741)) (node (lf 17114587351) (lf 1098960780235292692) (lf 17114587351) (lf 17114587351)) (node (lf 3195187) (lf 1098971775351947306) (lf 3195187) (lf 3195187))) (node (node (lf 270367) (lf 9150666042126304673878) (lf 270367) (lf 270367)) (node (lf 57729259987013) (lf 1157562559697469558) (lf 57729259987013) (lf 57729259987013)) (node (lf 1639371844329504812) (lf 1107996566926999572) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3252619) (lf 9076861031641613434930) (lf 3252619) (lf 3252619))) (node (node (lf 15906349229) (lf 141299189956628) (lf 15906349229) (lf 15906349229)) (node (lf 16174948559) (lf 909824986230177800) (lf 16174948559) (lf 16174948559)) (node (lf 8523800663) (lf 945838392502534166) (lf 8523800663) (lf 8523800663)) (node (lf 9298113859841822457880) (lf 9002956974950468698186) (lf 9298113859841822457880) (lf 9298113859841822457880)))) (node (node (node (lf 40133852274697) (lf 8043699245025388494892) (lf 40133852274697) (lf 40133852274697)) (node (lf 135802505322663) (lf 93469293445162) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711884953) (lf 765690006542303246) (lf 16711884953) (lf 16711884953)) (node (lf 3358983) (lf 7453250308979743342630) (lf 3358983) (lf 3358983))) (node (node (lf 10256632915856673923078) (lf 9372062982216054931510) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819325111) (lf 108862456578118) (lf 12819325111) (lf 12819325111)) (node (lf 1810641) (lf 91264028819476) (lf 1810641) (lf 1810641)) (node (lf 3522881) (lf 8707809052178392956970) (lf 3522881) (lf 3522881))) (node (node (lf 3154436103) (lf 10804822024) (lf 3154436103) (lf 3154436103)) (node (lf 129206509478091) (lf 2416082952) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826572574799) (lf 137447141654548) (lf 69826572574799) (lf 69826572574799)) (node (lf 3506557) (lf 111058056986692) (lf 3506557) (lf 3506557))) (node (node (lf 792729753094504590) (lf 137449758998548) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 133055269994707) (lf 945864778902454280) (lf 133055269994707) (lf 133055269994707)) (node (lf 113643749955258445145505848) (lf 891803990382395428) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 7822338307344378200092) (lf 1126015363751673938) (lf 7822338307344378200092) (lf 7822338307344378200092)))) (node (node (node (lf 13758734493) (lf 9372062976718496792620) (lf 13758734493) (lf 13758734493)) (node (lf 12416639129) (lf 141298653577258) (lf 12416639129) (lf 12416639129)) (node (lf 14967070923) (lf 1062927584633323534) (lf 14967070923) (lf 14967070923)) (node (lf 3211543) (lf 891803993067012134) (lf 3211543) (lf 3211543))) (node (node (lf 119309428007063) (lf 9372062984415078187066) (lf 119309428007063) (lf 119309428007063)) (node (lf 1564857) (lf 1107996569813041226) (lf 1564857) (lf 1564857)) (node (lf 974953) (lf 1098971775351734292) (lf 974953) (lf 974953)) (node (lf 3457357) (lf 891810587452407858) (lf 3457357) (lf 3457357))) (node (node (lf 57727112224777) (lf 134151224066056) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027432139) (lf 945838390622994440) (lf 14027432139) (lf 14027432139)) (node (lf 16443662547) (lf 9076545764274534137878) (lf 16443662547) (lf 16443662547)) (node (lf 9371873810140984098832) (lf 137447141654596) (lf 9371873810140984098832) (lf 9371873810140984098832))) (node (node (lf 16174686353) (lf 88520753266710) (lf 16174686353) (lf 16174686353)) (node (lf 1098999269854716114) (lf 129749620686856) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204578660539) (lf 1107978974740693028) (lf 140204578660539) (lf 140204578660539)) (node (lf 7600959365160463040542) (lf 1099008059236008044) (lf 7600959365160463040542) (lf 7600959365160463040542)))) (node (node (node (lf 113811198828687) (lf 8855419035764380090414) (lf 113811198828687) (lf 113811198828687)) (node (lf 138001394393259) (lf 97867340300338) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832853197) (lf 78072708399118) (lf 14832853197) (lf 14832853197)) (node (lf 3195173) (lf 1062940778907402278) (lf 3195173) (lf 3195173))) (node (node (lf 1279072873855819796) (lf 8855419052257054507084) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 1459212463857270853) (lf 10805428328) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 62129453998121) (lf 129749620391956) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440993) (lf 7748542335944778924082) (lf 3440993) (lf 3440993))) (node (node (lf 102266259734699) (lf 945833995731091470) (lf 102266259734699) (lf 102266259734699)) (node (lf 122609439695047) (lf 945847186716147720) (lf 122609439695047) (lf 122609439695047)) (node (lf 1675407238955171892) (lf 909809593067536406) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 7896017195049270280216) (lf 108859033976902) (lf 7896017195049270280216) (lf 7896017195049270280216))) (node (node (lf 64325524299827) (lf 17247830052) (lf 64325524299827) (lf 64325524299827)) (node (lf 119311441649815) (lf 78067741655054) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345131196) (lf 134148203773988) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 8855274917277769089064)))) (node (node (node (node (lf 4764803079) (lf 9372080988917983051816) (lf 4764803079) (lf 4764803079)) (node (lf 93694038668630720082395158) (lf 945847192018108454) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8120901705) (lf 891790796242845710) (lf 8120901705) (lf 8120901705)) (node (lf 3162371) (lf 7382827044) (lf 3162371) (lf 3162371))) (node (node (lf 1243039680132513813) (lf 9371900851529957670964) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 16980091067) (lf 141303753916484) (lf 16980091067) (lf 16980091067)) (node (lf 17114587295) (lf 97859890610196) (lf 17114587295) (lf 17114587295)) (node (lf 3326259) (lf 7748524317148222898218) (lf 3326259) (lf 3326259))) (node (node (lf 1319071) (lf 9298276025712291807322) (lf 1319071) (lf 1319071)) (node (lf 99135754527527676485877828) (lf 765690004797243400) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132507057823949) (lf 1098993765584617492) (lf 132507057823949) (lf 132507057823949)) (node (lf 3473785) (lf 9076897060438632464434) (lf 3473785) (lf 3473785))) (node (node (lf 61026049810471) (lf 141300800765972) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027399313) (lf 97863917256712) (lf 14027399313) (lf 14027399313)) (node (lf 136905775308983) (lf 1107967979624923158) (lf 136905775308983) (lf 136905775308983)) (node (lf 7379409283991684235292) (lf 111058057232458) (lf 7379409283991684235292) (lf 7379409283991684235292)))) (node (node (node (lf 9740205143287027277830) (lf 9371864818334892130348) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 9076653869361651925142) (lf 891806193365336106) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905995) (lf 9002776797980024717326) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326217) (lf 765703203500408870) (lf 3326217) (lf 3326217))) (node (node (lf 100615985504407) (lf 8855364999165921312826) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819292335) (lf 1157560357452955718) (lf 12819292335) (lf 12819292335)) (node (lf 2105561) (lf 91266847391764) (lf 2105561) (lf 2105561)) (node (lf 3227973) (lf 1062942977796407338) (lf 3227973) (lf 3227973))) (node (node (lf 100067236446375) (lf 141298653020168) (lf 100067236446375) (lf 100067236446375)) (node (lf 119860593524939) (lf 4563566600) (lf 119860593524939) (lf 119860593524939)) (node (lf 8523735087) (lf 801723200399769622) (lf 8523735087) (lf 8523735087)) (node (lf 7379400270195359711248) (lf 1062964968028782660) (lf 7379400270195359711248) (lf 7379400270195359711248))) (node (node (lf 7583703087) (lf 1157516373765963798) (lf 7583703087) (lf 7583703087)) (node (lf 48933972369477) (lf 1098987168514752520) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153058410315055288) (lf 1062940778772611108) (lf 1153058410315055288) (lf 1153058410315055288)) (node (lf 9371864809538799108124) (lf 1098993765584846930) (lf 9371864809538799108124) (lf 9371864809538799108124)))) (node (node (node (lf 25839664226315) (lf 9150395804158429397038) (lf 25839664226315) (lf 25839664226315)) (node (lf 12416524441) (lf 1125993376136511530) (lf 12416524441) (lf 12416524441)) (node (lf 16846119123) (lf 1125977980356034574) (lf 16846119123) (lf 16846119123)) (node (lf 3424537) (lf 9076707902657212792870) (lf 3424537) (lf 3424537))) (node (node (lf 118759605141657) (lf 8855365006862502707272) (lf 118759605141657) (lf 118759605141657)) (node (lf 1548473) (lf 115459526295634) (lf 1548473) (lf 1548473)) (node (lf 909383) (lf 909824986230177812) (lf 909383) (lf 909383)) (node (lf 3195219) (lf 1062947375842623538) (lf 3195219) (lf 3195219))) (node (node (lf 11812544678) (lf 88520215658510) (lf 11812544678) (lf 11812544678)) (node (lf 15906513101) (lf 93461307228168) (lf 15906513101) (lf 15906513101)) (node (lf 16577880243) (lf 765694407407386646) (lf 16577880243) (lf 16577880243)) (node (lf 7379409281792660979736) (lf 909835983359918150) (lf 7379409281792660979736) (lf 7379409281792660979736))) (node (node (lf 1378133375436881971) (lf 1157562553255018518) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 1761367) (lf 137447141605384) (lf 1761367) (lf 1761367)) (node (lf 9372081034555501002938) (lf 945853783786012708) (lf 9372081034555501002938) (lf 9372081034555501002938)) (node (lf 9298059819944828796958) (lf 1126035154961088622) (lf 9298059819944828796958) (lf 9298059819944828796958)))) (node (node (node (lf 113261375897743) (lf 9298239972726016966702) (lf 113261375897743) (lf 113261375897743)) (node (lf 138001528610987) (lf 1157560356110778418) (lf 138001528610987) (lf 138001528610987)) (node (lf 14832803997) (lf 1098956382189502478) (lf 14832803997) (lf 14832803997)) (node (lf 3326245) (lf 801734196724121642) (lf 3326245) (lf 3326245))) (node (node (lf 1810589) (lf 9372026965513663807564) (lf 1810589) (lf 1810589)) (node (lf 178126521466949) (lf 141303753916520) (lf 178126521466949) (lf 178126521466949)) (node (lf 15906726091) (lf 909835981346619412) (lf 15906726091) (lf 15906726091)) (node (lf 3309929) (lf 9076707909254282559538) (lf 3309929) (lf 3309929))) (node (node (lf 1417261) (lf 88520216395790) (lf 1417261) (lf 1417261)) (node (lf 999913480378728646) (lf 1107976775717404680) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 139104664330421) (lf 1107967979624628246) (lf 139104664330421) (lf 139104664330421)) (node (lf 9371765728147973521432) (lf 1062958371093446726) (lf 9371765728147973521432) (lf 9371765728147973521432))) (node (node (lf 64325524299813) (lf 17247879204) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804116164807) (lf 78069889138702) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243729007) (lf 945864778902454308) (lf 69827243729007) (lf 69827243729007)) (lf 7600959370658021179432)))) (node (node (node (node (lf 2617434119) (lf 7527082324569524437036) (lf 2617434119) (lf 2617434119)) (node (lf 135802102669479) (lf 1062940782329954342) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384969) (lf 1098956382188896270) (lf 14564384969) (lf 14564384969)) (node (lf 3260675) (lf 129749754937380) (lf 3260675) (lf 3260675))) (node (node (lf 47830836387863) (lf 8043618185729653817398) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992669) (lf 909835981346619425) (lf 12684992669) (lf 12684992669)) (node (lf 729169) (lf 115454224138260) (lf 729169) (lf 729169)) (node (lf 3522871) (lf 9002902914162754109482) (lf 3522871) (lf 3522871))) (node (node (lf 29140078370853) (lf 9372081032898448162936) (lf 29140078370853) (lf 29140078370853)) (node (lf 14497218761) (lf 945833992576417800) (lf 14497218761) (lf 14497218761)) (node (lf 9298240007368016167084) (lf 134148204068884) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3219847) (lf 1062958370958917700) (lf 3219847) (lf 3219847))) (node (node (lf 97318524510351) (lf 17247830036) (lf 97318524510351) (lf 97318524510351)) (node (lf 1522266157846528083) (lf 108856349327368) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1144050661371822262) (lf 1098960780236013590) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 7527046286976412385308) (lf 1098989367538335818) (lf 7527046286976412385308) (lf 7527046286976412385308)))) (node (node (node (lf 5033287691) (lf 9150539918246993887276) (lf 5033287691) (lf 5033287691)) (node (lf 3825655833) (lf 1157536166317735978) (lf 3825655833) (lf 3825655833)) (node (lf 12765696389844770185290) (lf 7748434229762512535566) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3408145) (lf 801732000519438374) (lf 3408145) (lf 3408145))) (node (node (lf 117659959230615) (lf 9371900854828492554298) (lf 117659959230615) (lf 117659959230615)) (node (lf 17114325167) (lf 111057654333473) (lf 17114325167) (lf 17114325167)) (node (lf 9445732885817342951584) (lf 801734195516096532) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3342663) (lf 1062942977930657834) (lf 3342663) (lf 3342663))) (node (node (lf 1384489) (lf 108862456250376) (lf 1384489) (lf 1384489)) (node (lf 1679437) (lf 6979485704) (lf 1679437) (lf 1679437)) (node (lf 111225898279995991998988336) (lf 82470351699990) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 9371729694952907980816) (lf 134148204068932) (lf 9371729694952907980816) (lf 9371729694952907980816))) (node (node (lf 7583703057) (lf 88520752922646) (lf 7583703057) (lf 7583703057)) (node (lf 51132995510293) (lf 1062960569982205960) (lf 51132995510293) (lf 51132995510293)) (node (lf 69827377979451) (lf 1125991174495322148) (lf 69827377979451) (lf 69827377979451)) (node (lf 9371729702649489375262) (lf 9224480037820018114642) (lf 9371729702649489375262) (lf 9371729702649489375262)))) (node (node (node (lf 43432789811215) (lf 8855337970971087274030) (lf 43432789811215) (lf 43432789811215)) (node (lf 34638576115755) (lf 909824992068845618) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241869901) (lf 9002902898769591320590) (lf 6241869901) (lf 6241869901)) (node (lf 3473693) (lf 9002956955159259398182) (lf 3473693) (lf 3473693))) (node (node (lf 14698373279) (lf 9298239987019668127816) (lf 14698373279) (lf 14698373279)) (node (lf 1515697) (lf 1157554860700041298) (lf 1515697) (lf 1515697)) (node (lf 581671) (lf 97863917256724) (lf 581671) (lf 581671)) (node (lf 3342675) (lf 1125997771565334578) (lf 3342675) (lf 3342675))) (node (node (lf 32438747504683) (lf 1157516373229092878) (lf 32438747504683) (lf 32438747504683)) (node (lf 61028197556295) (lf 111055640756232) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224480056519836713138) (lf 7453286328980669349910) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 7379454317788934766616) (lf 9224281872839343685702) (lf 7379454317788934766616) (lf 7379454317788934766616))) (node (node (lf 102816619602099) (lf 141298653020196) (lf 102816619602099) (lf 102816619602099)) (node (lf 65426781003847) (lf 1126029657402867720) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072701) (lf 1107983372787269668) (lf 2072701) (lf 2072701)) (lf 8855220874082240544808))) (node (node (node (lf 10035389090458612408334) (lf 9297996781644673400884) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 16845856947) (lf 141300800766020) (lf 16845856947) (lf 16845856947)) (node (lf 6376087639) (lf 82465788182548) (lf 6376087639) (lf 6376087639)) (node (lf 3424553) (lf 801734199542693930) (lf 3424553) (lf 3424553))) (node (node (lf 10551960982613844549654) (lf 9298140911126400680014) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 4899528711) (lf 1157560360003092588) (lf 4899528711) (lf 4899528711)) (node (lf 15772246187) (lf 108859033698324) (lf 15772246187) (lf 15772246187)) (node (lf 3285391) (lf 9002956961756329164850) (lf 3285391) (lf 3285391))) (node (node (lf 59926672416805) (lf 88520752545812) (lf 59926672416805) (lf 59926672416805)) (node (lf 999912930287337614) (lf 945849385739436040) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9298262528114529304756) (lf 891795196973989910) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 7822320290746845429784) (lf 1098987168515080262) (lf 7822320290746845429784) (lf 7822320290746845429784))) (node (node (lf 103366442524850) (lf 137449758998564) (lf 103366442524850) (lf 103366442524850)) (node (lf 135804116066455) (lf 1062927584632930318) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099733975230) (lf 1107994367903711268) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 9371846801737359360040)))) (node (node (node (node (lf 22541129293831) (lf 8855274919476792344620) (lf 22541129293831) (lf 22541129293831)) (node (lf 100617327796375) (lf 1107976778603741222) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885013) (lf 7305658328797149446158) (lf 16711885013) (lf 16711885013)) (node (lf 3350935) (lf 137447141654564) (lf 3350935) (lf 3350935))) (node (node (lf 30238650327047) (lf 7896125297933001785398) (lf 30238650327047) (lf 30238650327047)) (node (lf 4228341791) (lf 1157540566243360838) (lf 4228341791) (lf 4228341791)) (node (lf 1827025) (lf 134148203511828) (lf 1827025) (lf 1827025)) (node (lf 3408193) (lf 909820590197129258) (lf 3408193) (lf 3408193))) (node (node (lf 1368103) (lf 17247879201) (lf 1368103) (lf 1368103)) (node (lf 1486230763086635018) (lf 1098956382188716040) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 9298240007367613317292) (lf 1099008059235991572) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3342715) (lf 1126008766681628740) (lf 3342715) (lf 3342715))) (node (node (lf 105015105904783) (lf 17247879188) (lf 105015105904783) (lf 105015105904783)) (node (lf 120410953392339) (lf 7382532104) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 9224480004834669281302) (lf 2039929) (lf 2039929)) (node (lf 8855247889082935050268) (lf 1062964968028962898) (lf 8855247889082935050268) (lf 8855247889082935050268)))) (node (node (node (lf 1679505) (lf 9371927868729675431980) (lf 1679505) (lf 1679505)) (node (lf 8120639529) (lf 141298653528106) (lf 8120639529) (lf 8120639529)) (node (lf 138003542139083) (lf 9002812826777043746830) (lf 138003542139083) (lf 138003542139083)) (node (lf 3178773) (lf 91266847637542) (lf 3178773) (lf 3178773))) (node (node (lf 48929945346069) (lf 9298140900131284402234) (lf 48929945346069) (lf 48929945346069)) (node (lf 516145) (lf 111061479833674) (lf 516145) (lf 516145)) (node (lf 16242262244) (lf 945849385739436052) (lf 16242262244) (lf 16242262244)) (node (lf 3244363) (lf 1107978974741250090) (lf 3244363) (lf 3244363))) (node (node (lf 57727112241189) (lf 10805379080) (lf 57727112241189) (lf 57727112241189)) (node (lf 12249124504285802504266) (lf 82465788182536) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 140753663295664) (lf 7453232285785140805654) (lf 140753663295664) (lf 140753663295664)) (node (lf 7896107262643771342864) (lf 1099008059235991620) (lf 7896107262643771342864) (lf 7896107262643771342864))) (node (node (lf 16174686383) (lf 945838393777602582) (lf 16174686383) (lf 16174686383)) (node (lf 134704738771155) (lf 115455700910088) (lf 134704738771155) (lf 134704738771155)) (node (lf 1702429936633724986) (lf 909820588183601188) (lf 1702429936633724986) (lf 1702429936633724986)) (node (lf 7379517371482252951582) (lf 135247849963624) (lf 7379517371482252951582) (lf 7379517371482252951582)))) (node (node (node (lf 81605370723245044522893318) (lf 9371873826633658515502) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 103916399648939) (lf 97867340251186) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241820701) (lf 8707809036785230168078) (lf 6241820701) (lf 6241820701)) (node (lf 3440927) (lf 91266847932454) (lf 3440927) (lf 3440927))) (node (node (lf 14631256220) (lf 8855365009061525962828) (lf 14631256220) (lf 14631256220)) (node (lf 2105521) (lf 1108000965712068690) (lf 2105521) (lf 2105521)) (node (lf 8121032745) (lf 108856349327380) (lf 8121032745) (lf 8121032745)) (node (lf 3391835) (lf 891810590136778802) (lf 3391835) (lf 3391835))) (node (node (lf 1342097980676988938) (lf 88520216051726) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 100949364644900102929432590) (lf 134148203511816) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528305913909) (lf 801723204426416150) (lf 66528305913909) (lf 66528305913909)) (node (lf 7379481339386699038744) (lf 9002956972751445442630) (lf 7379481339386699038744) (lf 7379481339386699038744))) (node (node (lf 133053122248883) (lf 17247535140) (lf 133053122248883) (lf 133053122248883)) (node (lf 65426780905495) (lf 1108019656671526920) (lf 65426780905495) (lf 65426780905495)) (node (lf 114852675792889672121417788) (lf 115454224400420) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 9371765736944066543656))) (node (node (node (lf 936845490254913678) (lf 7822338320538517733428) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 4094074909) (lf 17247830084) (lf 4094074909) (lf 4094074909)) (node (lf 14967070935) (lf 909809593067159572) (lf 14967070935) (lf 14967070935)) (node (lf 3309867) (lf 945849385739649066) (lf 3309867) (lf 3309867))) (node (node (lf 12819095695) (lf 9298122900026426048596) (lf 12819095695) (lf 12819095695)) (node (lf 13826064583) (lf 141303753916526) (lf 13826064583) (lf 13826064583)) (node (lf 68727060930605) (lf 945866977925742612) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178869) (lf 1098976173398753330) (lf 3178869) (lf 3178869))) (node (node (lf 130304007577771) (lf 141298384551956) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436448785) (lf 1107978974740693000) (lf 5436448785) (lf 5436448785)) (node (lf 69827109511255) (lf 9002920917566147346454) (lf 69827109511255) (lf 69827109511255)) (node (lf 8855355973274968883224) (lf 9224480031222948347974) (lf 8855355973274968883224) (lf 8855355973274968883224))) (node (node (lf 134153036538034) (lf 801732003941990438) (lf 134153036538034) (lf 134153036538034)) (node (lf 9076770979996205891734) (lf 6124994650483552600078) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1056895) (lf 111058056986660) (lf 1056895) (lf 1056895)) (lf 9150512894450206359592))))) (node (node (node (node (node (lf 1006706695) (lf 9372026945722454507560) (lf 1006706695) (lf 1006706695)) (node (lf 65424633258023) (lf 909818394999078950) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973385289) (lf 765690004797423630) (lf 5973385289) (lf 5973385289)) (node (lf 2105597) (lf 1098993765584617508) (lf 2105597) (lf 2105597))) (node (node (lf 1243022086335823893) (lf 8855392017465150701620) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12685107381) (lf 17247879236) (lf 12685107381) (lf 12685107381)) (node (lf 14967038111) (lf 1107967979624251412) (lf 14967038111) (lf 14967038111)) (node (lf 3227955) (lf 1107978974740906026) (lf 3227955) (lf 3227955))) (node (node (lf 270365) (lf 9298239994716249522262) (lf 270365) (lf 270365)) (node (lf 40136939708425) (lf 675618010907656200) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639378441399271468) (lf 115455700910100) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3408249) (lf 1098976173398802482) (lf 3408249) (lf 3408249))) (node (node (lf 1062952877965025450) (lf 10805084180) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 14027448465) (lf 945853783786012680) (lf 14027448465) (lf 14027448465)) (node (lf 8523800631) (lf 1062931982680129558) (lf 8523800631) (lf 8523800631)) (node (lf 9298239960631389061144) (lf 9076743951245441122378) (lf 9298239960631389061144) (lf 9298239960631389061144)))) (node (node (node (lf 40134926016521) (lf 8855355984270085161004) (lf 40134926016521) (lf 40134926016521)) (node (lf 135801968320663) (lf 93467145961514) (lf 135801968320663) (lf 135801968320663)) (node (lf 9150562459341049888920) (lf 7748398200965493506062) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3178761) (lf 7748398214159633039398) (lf 3178761) (lf 3178761))) (node (node (lf 10256777031044749778950) (lf 8855337977568157040698) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819325103) (lf 141300532625478) (lf 12819325103) (lf 12819325103)) (node (lf 2105565) (lf 945847186716147732) (lf 2105565) (lf 2105565)) (node (lf 3547567) (lf 945849387618811946) (lf 3547567) (lf 3547567))) (node (node (lf 3691307015) (lf 91270269943816) (lf 3691307015) (lf 3691307015)) (node (lf 129207314784459) (lf 91262015406088) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826572574767) (lf 1108019656671526932) (lf 69826572574767) (lf 69826572574767)) (node (lf 3383707) (lf 1107996566926999620) (lf 3383707) (lf 3383707))) (node (node (lf 855780697969082510) (lf 141304022384660) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 133055538430163) (lf 108858631045128) (lf 133055538430163) (lf 133055538430163)) (node (lf 113643749955257345633878072) (lf 909818389160312868) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 7896125283639350624284) (lf 1062964968163213394) (lf 7896125283639350624284) (lf 7896125283639350624284)))) (node (node (node (lf 112161730035856) (lf 7379508373079091216430) (lf 112161730035856) (lf 112161730035856)) (node (lf 12416622761) (lf 1157559256062263338) (lf 12416622761) (lf 12416622761)) (node (lf 16846151899) (lf 78072708104206) (lf 16846151899) (lf 16846151899)) (node (lf 3277079) (lf 7748542329347709157414) (lf 3277079) (lf 3277079))) (node (node (lf 101165808427158) (lf 8855355999663247949896) (lf 101165808427158) (lf 101165808427158)) (node (lf 1564849) (lf 1157560357721391178) (lf 1564849) (lf 1564849)) (node (lf 860231) (lf 1107978974740693012) (lf 860231) (lf 860231)) (node (lf 3359055) (lf 909824986230325298) (lf 3359055) (lf 3359055))) (node (node (lf 89464347826477860678582280) (lf 141303619682312) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 130306960629963) (lf 82470351585288) (lf 130306960629963) (lf 130306960629963)) (node (lf 16443662515) (lf 6567806584643981230102) (lf 16443662515) (lf 16443662515)) (node (lf 7379400274593406222360) (lf 1126034055449444420) (lf 7379400274593406222360) (lf 7379400274593406222360))) (node (node (lf 8855234388183685070992) (lf 141297311399958) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 134154915848402) (lf 7382827016) (lf 134154915848402) (lf 134154915848402)) (node (lf 138005018534075) (lf 1125993373518610468) (lf 138005018534075) (lf 138005018534075)) (node (lf 7822320294045380313118) (lf 1108015258624966764) (lf 7822320294045380313118) (lf 7822320294045380313118)))) (node (node (node (lf 95668115996815) (lf 9298140893534214635566) (lf 95668115996815) (lf 95668115996815)) (node (lf 16845873339) (lf 141299190448178) (lf 16845873339) (lf 16845873339)) (node (lf 16980353243) (lf 1098956382189453326) (lf 16980353243) (lf 16980353243)) (node (lf 3227941) (lf 1098969576329035814) (lf 3227941) (lf 3227941))) (node (node (lf 1279072875734892573) (lf 9298140910026889052236) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1459212463857270853) (lf 17247879272) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 66527500509225) (lf 7382532116) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473761) (lf 909824988243640370) (lf 3473761) (lf 3473761))) (node (node (lf 128654538801323) (lf 88520216346638) (lf 128654538801323) (lf 128654538801323)) (node (lf 113813078204559) (lf 91266444738568) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664576213) (lf 82470351962134) (lf 139104664576213) (lf 139104664576213)) (node (lf 9297969744653746339864) (lf 1098987168515031110) (lf 9297969744653746339864) (lf 9297969744653746339864))) (node (node (lf 29140480991253) (lf 129753177489444) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415255) (lf 747675606019375118) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445872513900345000124) (lf 135247849619492) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 9150422822457658785832)))) (node (node (node (node (lf 1543626759) (lf 7600842279266732589100) (lf 1543626759) (lf 1543626759)) (node (lf 93696104730989123407757334) (lf 945847189870624806) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973286937) (lf 909805195020763150) (lf 5973286937) (lf 5973286937)) (node (lf 3195139) (lf 134148204068900) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 9150566944242804670516) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 137447141310497) (lf 12685058221) (lf 12685058221)) (node (lf 778329) (lf 4563697684) (lf 778329) (lf 778329)) (node (lf 3359031) (lf 891806191687614506) (lf 3359031) (lf 3359031))) (node (node (lf 1319069) (lf 9372063002007264231514) (lf 1319069) (lf 1319069)) (node (lf 99135754527527676485877768) (lf 801718802353078280) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 139104127590573) (lf 1108000964973576212) (lf 139104127590573) (lf 139104127590573)) (node (lf 3539321) (lf 9224480020227832070194) (lf 3539321) (lf 3539321))) (node (node (lf 61026049810447) (lf 115459526115348) (lf 61026049810447) (lf 61026049810447)) (node (lf 16174948497) (lf 1098976173398310920) (lf 16174948497) (lf 16174948497)) (node (lf 135805995245751) (lf 1125982378402840598) (lf 135805995245751) (lf 135805995245751)) (node (lf 6641584557038233780252) (lf 1098989367538286666) (lf 6641584557038233780252) (lf 6641584557038233780252)))) (node (node (node (lf 9740205152083120300038) (lf 8855364991469339918380) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 9076653869361651826838) (lf 909820588183601185) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626072694859) (lf 9076563774274997141518) (lf 67626072694859) (lf 67626072694859)) (node (lf 3211535) (lf 9076563787469136674854) (lf 3211535) (lf 3211535))) (node (node (lf 118209782210711) (lf 9150512904345811009594) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292319) (lf 1157562556476244038) (lf 12819292319) (lf 12819292319)) (node (lf 1777825) (lf 1098969576328445972) (lf 1777825) (lf 1777825)) (node (lf 3260741) (lf 93465871188010) (lf 3260741) (lf 3260741))) (node (node (lf 11678318759) (lf 97867339808776) (lf 11678318759) (lf 11678318759)) (node (lf 128656686547147) (lf 108856348934152) (lf 128656686547147) (lf 128656686547147)) (node (lf 69826438094895) (lf 82467935780886) (lf 69826438094895) (lf 69826438094895)) (node (lf 7379409277394614468624) (lf 115456103563332) (lf 7379409277394614468624) (lf 7379409277394614468624))) (node (node (lf 3288703017) (lf 1157518572789252118) (lf 3288703017) (lf 3288703017)) (node (lf 64327135158341) (lf 1126008766681628680) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410180837560) (lf 91266847391780) (lf 1153058410180837560) (lf 1153058410180837560)) (node (lf 7379454321087469649950) (lf 1108000964973805650) (lf 7379454321087469649950) (lf 7379454321087469649950)))) (node (node (node (lf 43431850270731) (lf 8855274920576303972398) (lf 43431850270731) (lf 43431850270731)) (node (lf 16711622825) (lf 1157562554597195818) (lf 16711622825) (lf 16711622825)) (node (lf 16846119115) (lf 7748524301755060109326) (lf 16846119115) (lf 16846119115)) (node (lf 3375389) (lf 945847188192903206) (lf 3375389) (lf 3375389))) (node (node (lf 12550660253) (lf 9150512912042392404040) (lf 12550660253) (lf 12550660253)) (node (lf 1548465) (lf 141301337882706) (lf 1548465) (lf 1548465)) (node (lf 909351) (lf 945853783786012692) (lf 909351) (lf 909351)) (node (lf 3227987) (lf 97863917404210) (lf 3227987) (lf 3227987))) (node (node (lf 12349415590) (lf 725162012908371982) (lf 12349415590) (lf 12349415590)) (node (lf 15906611405) (lf 97859890610184) (lf 15906611405) (lf 15906611405)) (node (lf 16846315731) (lf 9076563778673043652630) (lf 16846315731) (lf 16846315731)) (node (lf 7526983234382605828120) (lf 8707773038774536716358) (lf 7526983234382605828120) (lf 7526983234382605828120))) (node (node (lf 168228903354419) (lf 91270269943844) (lf 168228903354419) (lf 168228903354419)) (node (lf 48934106587207) (lf 129749754937352) (lf 48934106587207) (lf 48934106587207)) (node (lf 9372081034554964132026) (lf 97863514603556) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 7822338308443889827870))) (node (node (node (lf 1187857) (lf 7896026217641687826484) (lf 1187857) (lf 1187857)) (node (lf 16845889723) (lf 1157562555134066738) (lf 16845889723) (lf 16845889723)) (node (lf 16980353229) (lf 1107963581578461198) (lf 16980353229) (lf 16980353229)) (node (lf 3162407) (lf 7305712387385840779306) (lf 3162407) (lf 3162407))) (node (node (lf 1302559) (lf 9298276018015710412876) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 141304022384744) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 945864778902454292) (lf 15906726059) (lf 15906726059)) (node (lf 3178861) (lf 945853785262669874) (lf 3178861) (lf 3178861))) (node (node (lf 26941055131685) (lf 141296774529038) (lf 26941055131685) (lf 26941055131685)) (node (lf 936862535504150670) (lf 801734195516096520) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9298276040563618513108) (lf 1125982378402545686) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 8855274908481676066840) (lf 9003074066341757288518) (lf 8855274908481676066840) (lf 8855274908481676066840))) (node (node (lf 64324987297813) (lf 134151224066084) (lf 64324987297813) (lf 64324987297813)) (node (lf 118211661586583) (lf 891790796242714638) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827243663455) (lf 108858631045156) (lf 69827243663455) (lf 69827243663455)) (lf 7822320299542938452008)))) (node (node (node (node (lf 4764917767) (lf 8855247897879028072492) (lf 4764917767) (lf 4764917767)) (node (lf 135802102669463) (lf 1157554857747251238) (lf 135802102669463) (lf 135802102669463)) (node (lf 16711885015) (lf 1107963581577854990) (lf 16711885015) (lf 16711885015)) (node (lf 3293443) (lf 1108015258624950308) (lf 3293443) (lf 3293443))) (node (node (lf 30238247673863) (lf 9297996782744185028662) (lf 30238247673863) (lf 30238247673863)) (node (lf 16980091053) (lf 909835987185123398) (lf 16980091053) (lf 16980091053)) (node (lf 106390194915959185433296928) (lf 6979616788) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359035) (lf 9076689890457726533674) (lf 3359035) (lf 3359035))) (node (node (lf 160531650773029) (lf 10805583892) (lf 160531650773029) (lf 160531650773029)) (node (lf 1663051) (lf 78072305008648) (lf 1663051) (lf 1663051)) (node (lf 8855504637150434525356) (lf 135247849914388) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3244411) (lf 108859033698372) (lf 3244411) (lf 3244411))) (node (node (lf 97318524477583) (lf 129753177489428) (lf 97318524477583) (lf 97318524477583)) (node (lf 185823237144659) (lf 111055641018376) (lf 185823237144659) (lf 185823237144659)) (node (lf 1117028513516011702) (lf 1107967979624972310) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 7379481341585722294300) (lf 1107996566927294538) (lf 7379481341585722294300) (lf 7379481341585722294300)))) (node (node (node (lf 5033517067) (lf 9298113870836938735660) (lf 5033517067) (lf 5033517067)) (node (lf 8120639543) (lf 945849391041364010) (lf 8120639543) (lf 8120639543)) (node (lf 121510733439179) (lf 801718805977251854) (lf 121510733439179) (lf 121510733439179)) (node (lf 3440913) (lf 909818389160558630) (lf 3440913) (lf 3440913))) (node (node (lf 117659959279767) (lf 9298122885732774887482) (lf 117659959279767) (lf 117659959279767)) (node (lf 17114325151) (lf 111061479784522) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 93463052107796) (lf 1925349) (lf 1925349)) (node (lf 3424585) (lf 9003074050948594499626) (lf 3424585) (lf 3424585))) (node (node (lf 26940786663461) (lf 111061479538696) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921925) (lf 7382138888) (lf 44535388921925) (lf 44535388921925)) (node (lf 111225898279995991730552880) (lf 82470754353174) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 7822230214356251344912) (lf 135247849914436) (lf 7822230214356251344912) (lf 7822230214356251344912))) (node (node (lf 11879702701) (lf 141297311055894) (lf 11879702701) (lf 11879702701)) (node (lf 64327135043605) (lf 111058056986632) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727731871803) (lf 801734195516096548) (lf 68727731871803) (lf 68727731871803)) (node (lf 6715425577628246376478) (lf 129749754937448) (lf 6715425577628246376478) (lf 6715425577628246376478)))) (node (node (node (lf 25840603750411) (lf 9150485876150976970798) (lf 25840603750411) (lf 25840603750411)) (node (lf 67624193450035) (lf 1157536166854606898) (lf 67624193450035) (lf 67624193450035)) (node (lf 8389369947) (lf 9076689875064563744782) (lf 8389369947) (lf 8389369947)) (node (lf 3490077) (lf 9076743931454231822374) (lf 3490077) (lf 3490077))) (node (node (lf 12483543196) (lf 9372026963314640552008) (lf 12483543196) (lf 12483543196)) (node (lf 1515681) (lf 141301337931858) (lf 1515681) (lf 1515681)) (node (lf 8121098345) (lf 1098976173398310932) (lf 8121098345) (lf 8121098345)) (node (lf 3391829) (lf 7453376416366379712562) (lf 3391829) (lf 3391829))) (node (node (lf 32438613270539) (lf 765700456868823054) (lf 32438613270539) (lf 32438613270539)) (node (lf 43435743043599) (lf 6979616776) (lf 43435743043599) (lf 43435743043599)) (node (lf 2007157) (lf 7748434234160559046678) (lf 2007157) (lf 2007157)) (node (lf 7379472332187444281368) (lf 945864780378947654) (lf 7379472332187444281368) (lf 7379472332187444281368))) (node (node (lf 133602945179827) (lf 97867339808804) (lf 133602945179827) (lf 133602945179827)) (node (lf 47834326425623) (lf 134148204118024) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727732084845) (lf 1125997771565187108) (lf 68727732084845) (lf 68727732084845)) (lf 9150368779262130241576))) (node (node (node (lf 11879456911) (lf 7822320306140008218676) (lf 11879456911) (lf 11879456911)) (node (lf 16845856939) (lf 115459526115396) (lf 16845856939) (lf 16845856939)) (node (lf 8523604059) (lf 747680004065902612) (lf 8523604059) (lf 8523604059)) (node (lf 3162411) (lf 9076599818465178959914) (lf 3162411) (lf 3162411))) (node (node (lf 10551960982613844549646) (lf 9371927887421373104206) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 5839052807) (lf 1157562559026380908) (lf 5839052807) (lf 5839052807)) (node (lf 1126029664986939562) (lf 1098987168514752532) (lf 1126029664986939562) (lf 1126029664986939562)) (node (lf 3457393) (lf 9076743938051301589042) (lf 3457393) (lf 3457393))) (node (node (lf 59927477723173) (lf 10804822036) (lf 59927477723173) (lf 59927477723173)) (node (lf 7583965263) (lf 93465468026888) (lf 7583965263) (lf 7583965263)) (node (lf 9298276040562678857908) (lf 9224263832052555104278) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 7896107267041817853976) (lf 1107994367904038982) (lf 7896107267041817853976) (lf 7896107267041817853976))) (node (node (lf 1098981675520925874) (lf 141304022384676) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9076798002144061571270) (lf 78072707710990) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153061709118423230) (lf 1126008766681628708) (lf 1153061709118423230) (lf 1153061709118423230)) (lf 8855355982071061905448)))) (node (node (node (node (lf 22541666164743) (lf 9297996777246626889772) (lf 22541666164743) (lf 22541666164743)) (node (lf 135801968418983) (lf 1157560355305472038) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564368537) (lf 7748380186566983991310) (lf 14564368537) (lf 14564368537)) (node (lf 3449251) (lf 1108019656671526948) (lf 3449251) (lf 3449251))) (node (node (lf 47830836371463) (lf 9150503894947532996662) (lf 47830836371463) (lf 47830836371463)) (node (lf 4228309023) (lf 108858631045153) (lf 4228309023) (lf 4228309023)) (node (lf 2105567) (lf 135247849357332) (lf 2105567) (lf 2105567)) (node (lf 3440961) (lf 909820590599782442) (lf 3440961) (lf 3440961))) (node (node (lf 3691323431) (lf 88520215609352) (lf 3691323431) (lf 3691323431)) (node (lf 1486237360156401674) (lf 1107963581577674760) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 8523751535) (lf 1108015258624950292) (lf 8523751535) (lf 8523751535)) (node (lf 3375485) (lf 945866977925742660) (lf 3375485) (lf 3375485))) (node (node (lf 105015105872015) (lf 134151224066068) (lf 105015105872015) (lf 105015105872015)) (node (lf 133605361377491) (lf 135247849619464) (lf 133605361377491) (lf 133605361377491)) (node (lf 66528440393833) (lf 765703198936973348) (lf 66528440393833) (lf 66528440393833)) (node (lf 7379517370382741323804) (lf 115456103743570) (lf 7379517370382741323804) (lf 7379517370382741323804)))) (node (node (node (lf 1417373) (lf 9150666019036560490540) (lf 1417373) (lf 1417373)) (node (lf 8120639513) (lf 1157554858015686698) (lf 8120639513) (lf 8120639513)) (node (lf 14832853195) (lf 9076599803072016171022) (lf 14832853195) (lf 14832853195)) (node (lf 3277077) (lf 1098969576328691750) (lf 3277077) (lf 3277077))) (node (node (lf 31337759301641) (lf 9150666026733141884986) (lf 31337759301641) (lf 31337759301641)) (node (lf 499769) (lf 141300801060938) (lf 499769) (lf 499769)) (node (lf 16443613413) (lf 93465468026900) (lf 16443613413) (lf 16443613413)) (node (lf 3260747) (lf 1125993373519167530) (lf 3260747) (lf 3260747))) (node (node (lf 57727112241161) (lf 17247830024) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124504285601153092) (lf 747680004065902600) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1153054011597390000) (lf 7748380190965030502422) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 9298059812248247402512) (lf 1108015258624950340) (lf 9298059812248247402512) (lf 9298059812248247402512))) (node (node (lf 11879686313) (lf 1157540563022135318) (lf 11879686313) (lf 11879686313)) (node (lf 134705007206611) (lf 1062964968028782600) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204713140443) (lf 945849385739436068) (lf 140204713140443) (lf 140204713140443)) (node (lf 7527091324072197799966) (lf 137447141654632) (lf 7527091324072197799966) (lf 7527091324072197799966)))) (node (node (node (lf 96217938927759) (lf 8855392014166615818286) (lf 96217938927759) (lf 96217938927759)) (node (lf 12685107379) (lf 141299190399026) (lf 12685107379) (lf 12685107379)) (node (lf 6241755165) (lf 945833994456023054) (lf 6241755165) (lf 6241755165)) (node (lf 3490079) (lf 1098969576328986662) (lf 3490079) (lf 3490079))) (node (node (lf 14631256222) (lf 7896161338824648720460) (lf 14631256222) (lf 14631256222)) (node (lf 2105505) (lf 1157560358258262098) (lf 2105505) (lf 2105505)) (node (lf 7047028777) (lf 111055641018388) (lf 7047028777) (lf 7047028777)) (node (lf 3318163) (lf 9002902918560800620594) (lf 3318163) (lf 3318163))) (node (node (lf 1342104577746755594) (lf 141296774184974) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 114912858300615) (lf 135247849357320) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727329169461) (lf 9002812831175090257942) (lf 68727329169461) (lf 68727329169461)) (node (lf 6715425574329711493144) (lf 9076743949046417866822) (lf 6715425574329711493144) (lf 6715425574329711493144))) (node (node (lf 133053390684339) (lf 111061479538724) (lf 133053390684339) (lf 133053390684339)) (node (lf 119311441748167) (lf 1126034055449444360) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792886373586534460) (lf 6979878948) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 7379535391378320605224))) (node (node (node (lf 29139004497941) (lf 8855355988668131672116) (lf 29139004497941) (lf 29139004497941)) (node (lf 8389107765) (lf 129749620391969) (lf 8389107765) (lf 8389107765)) (node (lf 14967070927) (lf 82470351585300) (lf 14967070927) (lf 14967070927)) (node (lf 3326251) (lf 93465468239914) (lf 3326251) (lf 3326251))) (node (node (lf 14966579343) (lf 9150666041026793046100) (lf 14966579343) (lf 14966579343)) (node (lf 14362935495) (lf 141304022384750) (lf 14362935495) (lf 14362935495)) (node (lf 62129722466349) (lf 111057654333460) (lf 62129722466349) (lf 62129722466349)) (node (lf 3277173) (lf 1107983372787712050) (lf 3277173) (lf 3277173))) (node (node (lf 12684992683) (lf 93469293232148) (lf 12684992683) (lf 12684992683)) (node (lf 7583965201) (lf 1125993373518610440) (lf 7583965201) (lf 7583965201)) (node (lf 69827109511223) (lf 9076707893861119770646) (lf 69827109511223) (lf 69827109511223)) (node (lf 9298077831044803428376) (lf 945866979402203210) (lf 9298077831044803428376) (lf 9298077831044803428376))) (node (node (lf 134153036562613) (lf 1157522971909570598) (lf 134153036562613) (lf 134153036562613)) (node (lf 9076798002144061472918) (lf 6567716508253387145230) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056893) (lf 1098989367538040868) (lf 1056893) (lf 1056893)) (lf 9298086847040151207976))))) (node (node (node (node (node (lf 1543577607) (lf 9298275998224501112872) (lf 1543577607) (lf 1543577607)) (node (lf 65424633258007) (lf 1157536166049300518) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901717) (lf 801718802353258510) (lf 8120901717) (lf 8120901717)) (node (lf 2105593) (lf 1126015363751493668) (lf 2105593) (lf 2105593))) (node (node (lf 1243039678521868309) (lf 9150539922645040398388) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12685107373) (lf 141303619682372) (lf 12685107373) (lf 12685107373)) (node (lf 17114587343) (lf 91262015537172) (lf 17114587343) (lf 17114587343)) (node (lf 3277107) (lf 1125993373518823466) (lf 3277107) (lf 3277107))) (node (node (lf 270361) (lf 9298276023513268551766) (lf 270361) (lf 270361)) (node (lf 44535120437257) (lf 78067741605896) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639757) (lf 1062964968028782612) (lf 139104127639757) (lf 139104127639757)) (node (lf 3424633) (lf 1107983372787761202) (lf 3424633) (lf 3424633))) (node (node (lf 1433647) (lf 17247535124) (lf 1433647) (lf 1433647)) (node (lf 14027432137) (lf 97863514603528) (lf 14027432137) (lf 14027432137)) (node (lf 7986667575) (lf 82470754910230) (lf 7986667575) (lf 7986667575)) (node (lf 9372026936926361485336) (lf 9224317903835385970762) (lf 9372026936926361485336) (lf 9372026936926361485336)))) (node (node (node (lf 40134926082057) (lf 9150503889449974857772) (lf 40134926082057) (lf 40134926082057)) (node (lf 7010591510958326464662) (lf 141298653233194) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794139) (lf 765690008958222350) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 765703203097755686) (lf 3211529) (lf 3211529))) (node (node (lf 10256777044238889312262) (lf 9150485882748046737466) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12819325087) (lf 1157559257941311558) (lf 12819325087) (lf 12819325087)) (node (lf 1810593) (lf 91266444738580) (lf 1810593) (lf 1810593)) (node (lf 3178821) (lf 9002956957358282653738) (lf 3178821) (lf 3178821))) (node (node (lf 10846928735012546469894) (lf 93469293232136) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 129207314800843) (lf 93461307097096) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856700463) (lf 1126034055449444372) (lf 62129856700463) (lf 62129856700463)) (node (lf 3473791) (lf 1126010965704917060) (lf 3473791) (lf 3473791))) (node (node (lf 855780697969049742) (lf 88520752660502) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 133055538446547) (lf 1062958370958917640) (lf 133055538446547) (lf 133055538446547)) (node (lf 136905775554777) (lf 945847186716147748) (lf 136905775554777) (lf 136905775554777)) (node (lf 8043699236229295472668) (lf 9003074072938827055186) (lf 8043699236229295472668) (lf 8043699236229295472668)))) (node (node (node (lf 1171471) (lf 7527082325669036064814) (lf 1171471) (lf 1171471)) (node (lf 12416622745) (lf 1107978977626996778) (lf 12416622745) (lf 12416622745)) (node (lf 138003407855819) (lf 1098956382189158414) (lf 138003407855819) (lf 138003407855819)) (node (lf 3375385) (lf 909818391173873702) (lf 3375385) (lf 3375385))) (node (node (lf 118757994471574) (lf 9298077857433082495048) (lf 118757994471574) (lf 118757994471574)) (node (lf 1564833) (lf 1126010968322555978) (lf 1564833) (lf 1564833)) (node (lf 860199) (lf 97861098684436) (lf 860199) (lf 860199)) (node (lf 3539279) (lf 945853783786160178) (lf 3539279) (lf 3539279))) (node (node (lf 101166882300070) (lf 135250735710216) (lf 101166882300070) (lf 101166882300070)) (node (lf 14832738507) (lf 82470754238472) (lf 14832738507) (lf 14832738507)) (node (lf 16846348531) (lf 7305676347593705472022) (lf 16846348531) (lf 16846348531)) (node (lf 9297861658262689251352) (lf 1126035154961088580) (lf 9297861658262689251352) (lf 9297861658262689251352))) (node (node (lf 1466419) (lf 1098966829831716886) (lf 1466419) (lf 1466419)) (node (lf 134155184283858) (lf 134148204068872) (lf 134155184283858) (lf 134155184283858)) (node (lf 9372081034555501134042) (lf 97861098684452) (lf 9372081034555501134042) (lf 9372081034555501134042)) (node (lf 7896107270340352737310) (lf 1126029657402884204) (lf 7896107270340352737310) (lf 7896107270340352737310)))) (node (node (node (lf 113260302041231) (lf 9371927869829187059758) (lf 113260302041231) (lf 113260302041231)) (node (lf 105015911276715) (lf 1098976176418750514) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832804045) (lf 1107963581578412046) (lf 14832804045) (lf 14832804045)) (node (lf 3260709) (lf 1107976775717994534) (lf 3260709) (lf 3260709))) (node (node (lf 10478164998020239958036) (lf 9150666036628746534988) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 178125984563269) (lf 134151224066152) (lf 178125984563269) (lf 178125984563269)) (node (lf 13282196226605859799080) (lf 134148203773972) (lf 13282196226605859799080) (lf 13282196226605859799080)) (node (lf 3514795) (lf 8707773027779420438578) (lf 3514795) (lf 3514795))) (node (node (lf 128655344107691) (lf 141296774479886) (lf 128655344107691) (lf 128655344107691)) (node (lf 122609439694991) (lf 1062940778772611080) (lf 122609439694991) (lf 122609439694991)) (node (lf 136905641205941) (lf 1062931982679834646) (lf 136905641205941) (lf 136905641205941)) (node (lf 7379517368183718068248) (lf 1107994367903989830) (lf 7379517368183718068248) (lf 7379517368183718068248))) (node (node (lf 64324987412517) (lf 141303082745892) (lf 64324987412517) (lf 64324987412517)) (node (lf 122609976631495) (lf 765690004797292558) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445872513899808129212) (lf 137447141310500) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 9297996775047603634216)))) (node (node (node (node (lf 2617368583) (lf 8855220876281263800364) (lf 2617368583) (lf 2617368583)) (node (lf 101717107957927) (lf 91270270484518) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901657) (lf 78072305188878) (lf 8120901657) (lf 8120901657)) (node (lf 3227907) (lf 135247849914404) (lf 3227907) (lf 3227907))) (node (node (lf 17044108140551) (lf 9298140896832749518900) (lf 17044108140551) (lf 17044108140551)) (node (lf 12685058205) (lf 137447611514948) (lf 12685058205) (lf 12685058205)) (node (lf 778321) (lf 108856349065236) (lf 778321) (lf 778321)) (node (lf 3424567) (lf 8707755008982864412714) (lf 3424567) (lf 3424567))) (node (node (lf 1319065) (lf 9298276037806919712880) (lf 1319065) (lf 1319065)) (node (lf 118761216090310) (lf 78069889089544) (lf 118761216090310) (lf 118761216090310)) (node (lf 130307497500845) (lf 129749620686868) (lf 130307497500845) (lf 130307497500845)) (node (lf 3162491) (lf 909835981346619460) (lf 3162491) (lf 3162491))) (node (node (lf 61026049777679) (lf 141301337702420) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 1107983372787269640) (lf 1728595) (lf 1728595)) (node (lf 140204310192311) (lf 1062931982814380054) (lf 140204310192311) (lf 140204310192311)) (node (lf 7379454319987958022172) (lf 1107996566927245386) (lf 7379454319987958022172) (lf 7379454319987958022172)))) (node (node (node (lf 9740205152083657170950) (lf 9298086849239174463532) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1515577) (lf 909820594022334506) (lf 1515577) (lf 1515577)) (node (lf 12765570287955625001034) (lf 801718803561332750) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3244303) (lf 7748434242956652068902) (lf 3244303) (lf 3244303))) (node (node (lf 100066162573463) (lf 9298086856935755857978) (lf 100066162573463) (lf 100066162573463)) (node (lf 17114325175) (lf 945866983227408458) (lf 17114325175) (lf 17114325175)) (node (lf 2105553) (lf 1107976775717404692) (lf 2105553) (lf 2105553)) (node (lf 3293509) (lf 1098971775352242218) (lf 3293509) (lf 3293509))) (node (node (lf 12215189671) (lf 10805084168) (lf 12215189671) (lf 12215189671)) (node (lf 128657491853515) (lf 111055640625160) (lf 128657491853515) (lf 128657491853515)) (node (lf 62129856946281) (lf 891795194289356822) (lf 62129856946281) (lf 62129856946281)) (node (lf 7379454313390888255504) (lf 129749620686916) (lf 7379454313390888255504) (lf 7379454313390888255504))) (node (node (lf 3288702993) (lf 801729254424723478) (lf 3288702993) (lf 3288702993)) (node (lf 46734814781461) (lf 945866977925742600) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056315) (lf 1098969576328445988) (lf 2056315) (lf 2056315)) (node (lf 9297933719155262193694) (lf 1126015363751723090) (lf 9297933719155262193694) (lf 9297933719155262193694)))) (node (node (node (lf 17043571204103) (lf 9297996778346138517550) (lf 17043571204103) (lf 17043571204103)) (node (lf 16711622809) (lf 97867339956274) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675210) (lf 891790798524825614) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3391773) (lf 8707809049979369701414) (lf 3391773) (lf 3391773))) (node (node (lf 14698143901) (lf 9298086864632337252424) (lf 14698143901) (lf 14698143901)) (node (lf 1548449) (lf 1062964968028782625) (lf 1548449) (lf 1548449)) (node (lf 974919) (lf 97863514603540) (lf 974919) (lf 974919)) (node (lf 3277139) (lf 1098976173398458418) (lf 3277139) (lf 3277139))) (node (node (lf 12349472937) (lf 88520215789582) (lf 12349472937) (lf 12349472937)) (node (lf 1062970472298815690) (lf 4563697672) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16846315699) (lf 801723201607843862) (lf 16846315699) (lf 16846315699)) (node (lf 7822131139562495524888) (lf 909835983762571334) (lf 7822131139562495524888) (lf 7822131139562495524888))) (node (node (lf 168229171789875) (lf 141298384551972) (lf 168229171789875) (lf 168229171789875)) (node (lf 48934106587159) (lf 1099008059235991560) (lf 48934106587159) (lf 48934106587159)) (node (lf 9298289549712696230074) (lf 1062947375842476068) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 9371873817837565493278))) (node (node (node (lf 44531361898505) (lf 7822257255745224917044) (lf 44531361898505) (lf 44531361898505)) (node (lf 12550824107) (lf 108862456250436) (lf 12550824107) (lf 12550824107)) (node (lf 14832738461) (lf 9076897040647423164430) (lf 14832738461) (lf 14832738461)) (node (lf 3211559) (lf 7748434245155675324458) (lf 3211559) (lf 3211559))) (node (node (lf 34636696838159) (lf 9372062994310682837068) (lf 34636696838159) (lf 34636696838159)) (node (lf 43435608825863) (lf 141303082762348) (lf 43435608825863) (lf 43435608825863)) (node (lf 16846250187) (lf 108858631045140) (lf 16846250187) (lf 16846250187)) (node (lf 3244397) (lf 8707809056576439468082) (lf 3244397) (lf 3244397))) (node (node (lf 33538124898341) (lf 1157560353694859278) (lf 33538124898341) (lf 33538124898341)) (node (lf 999913480378728590) (lf 93463052107784) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 9298276040563618513076) (lf 7453376400973216923670) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 7527172385566955733016) (lf 9076861042636729712710) (lf 7527172385566955733016) (lf 7527172385566955733016))) (node (node (lf 134702591025331) (lf 141303619682340) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116164759) (lf 945833992576466958) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827243663423) (lf 108859033698340) (lf 69827243663423) (lf 69827243663423)) (lf 9150485872852442087464)))) (node (node (node (node (lf 79187223900077411688054791) (lf 7527109346167288709164) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 105015642841255) (lf 91270270533670) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564384921) (lf 6272640660667535507470) (lf 14564384921) (lf 14564384921)) (node (lf 3318163) (lf 134148204118052) (lf 3318163) (lf 3318163))) (node (node (lf 47830433718279) (lf 9371846809433940754486) (lf 47830433718279) (lf 47830433718279)) (node (lf 16980091037) (lf 909835985037639750) (lf 16980091037) (lf 16980091037)) (node (lf 1827037) (lf 129749620129812) (lf 1827037) (lf 1827037)) (node (lf 3350935) (lf 9224263843047671382058) (lf 3350935) (lf 3350935))) (node (node (lf 160532187643941) (lf 111061479989322) (lf 160532187643941) (lf 160532187643941)) (node (lf 50032947060747) (lf 1062927584632881160) (lf 50032947060747) (lf 50032947060747)) (node (lf 9298240007368015970476) (lf 137447141605396) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3277179) (lf 1098987168514752580) (lf 3277179) (lf 3277179))) (node (node (lf 105015105904807) (lf 141303082745876) (lf 105015105904807) (lf 105015105904807)) (node (lf 185823505580115) (lf 6979878920) (lf 185823505580115) (lf 185823505580115)) (node (lf 1144050661371592886) (lf 1125982378402889750) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 7379508363183486566428) (lf 1126010965705211978) (lf 7379508363183486566428) (lf 7379508363183486566428)))) (node (node (node (lf 1286289) (lf 8855419034664868462636) (lf 1286289) (lf 1286289)) (node (lf 8120639541) (lf 1157540564364312618) (lf 8120639541) (lf 8120639541)) (node (lf 138003542139091) (lf 8707664921597154050062) (lf 138003542139091) (lf 138003542139091)) (node (lf 3457297) (lf 945847186716393510) (lf 3457297) (lf 3457297))) (node (node (lf 1253401) (lf 8855419042361449857082) (lf 1253401) (lf 1253401)) (node (lf 516157) (lf 111059332300874) (lf 516157) (lf 516157)) (node (lf 1990885) (lf 891806189405683732) (lf 1990885) (lf 1990885)) (node (lf 3457353) (lf 9076861027243566923818) (lf 3457353) (lf 3457353))) (node (node (lf 31338833174565) (lf 141300800765960) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132458688581) (lf 134148203380744) (lf 51132458688581) (lf 51132458688581)) (node (lf 111225898279994892218925104) (lf 1107967979624366102) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 7379517363785671557136) (lf 137447141605444) (lf 7379517363785671557136) (lf 7379517363785671557136))) (node (node (lf 11879702697) (lf 891801246972297238) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400632852) (lf 1098989367538040840) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69827243499579) (lf 93463052107812) (lf 69827243499579) (lf 69827243499579)) (node (lf 7379508364282998194206) (lf 1108015258624950376) (lf 7379508364282998194206) (lf 7379508364282998194206)))) (node (node (node (lf 43433863536647) (lf 8855355985369596788782) (lf 43433863536647) (lf 43433863536647)) (node (lf 67623924949035) (lf 945853789087875122) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241869853) (lf 909805197034340366) (lf 6241869853) (lf 6241869853)) (node (lf 3359007) (lf 9224317884044176670758) (lf 3359007) (lf 3359007))) (node (node (lf 14631026844) (lf 9372062992111659581512) (lf 14631026844) (lf 14631026844)) (node (lf 2105529) (lf 1157559258746617938) (lf 2105529) (lf 2105529)) (node (lf 7584161865) (lf 1107983372787269652) (lf 7584161865) (lf 7584161865)) (node (lf 3424597) (lf 7748524321546269409330) (lf 3424597) (lf 3424597))) (node (node (lf 10994520702001000833034) (lf 1157518572252381198) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 61028197556239) (lf 129749620129800) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727597867093) (lf 801723204023762966) (lf 68727597867093) (lf 68727597867093)) (node (lf 7527046284777389129752) (lf 8707809067571555745862) (lf 7527046284777389129752) (lf 7527046284777389129752))) (node (node (lf 102266796671155) (lf 141299189956644) (lf 102266796671155) (lf 102266796671155)) (node (lf 65426781003799) (lf 135247849963528) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727732084829) (lf 108856349327396) (lf 68727732084829) (lf 68727732084829)) (lf 7379508369780556333096))) (node (node (node (lf 14026940559) (lf 8855337974269622157364) (lf 14026940559) (lf 14026940559)) (node (lf 9224227824150620029098) (lf 141301337702468) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8523604047) (lf 801723200399654932) (lf 8523604047) (lf 8523604047)) (node (lf 3244331) (lf 891806189405896746) (lf 3244331) (lf 3244331))) (node (node (lf 86441664369572614550765582) (lf 9150666037728258162766) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12027664488512367419398) (lf 141303619682414) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1941613) (lf 1107994367903711252) (lf 1941613) (lf 1941613)) (node (lf 3482023) (lf 1062947375842918450) (lf 3482023) (lf 3482023))) (node (node (lf 11068532865974057410602) (lf 17247272980) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 5436448841) (lf 1062942977795899400) (lf 5436448841) (lf 5436448841)) (node (lf 2023543) (lf 7748542320551616135190) (lf 2023543) (lf 2023543)) (node (lf 9298059816646293913624) (lf 1126008766681956422) (lf 9298059816646293913624) (lf 9298059816646293913624))) (node (node (lf 1098981675520925874) (lf 765703206922960934) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8191327264458147414166) (lf 1098956382188765198) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153061708849987774) (lf 945866977925742628) (lf 1153061708849987774) (lf 1153061708849987774)) (lf 9371864816135868874792)))) (node (node (node (node (lf 40133852209159) (lf 9371783753541599313964) (lf 40133852209159) (lf 40133852209159)) (node (lf 135801968418967) (lf 801734202965245994) (lf 135801968418967) (lf 135801968418967)) (node (lf 16711885001) (lf 747675610448707598) (lf 16711885001) (lf 16711885001)) (node (lf 3482023) (lf 765703200681836582) (lf 3482023) (lf 3482023))) (node (node (lf 47832447049751) (lf 9298140897932261146678) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341871) (lf 108862456528966) (lf 8523341871) (lf 8523341871)) (node (lf 1826977) (lf 137447141048340) (lf 1826977) (lf 1826977)) (node (lf 3473729) (lf 9076707904856236048426) (lf 3473729) (lf 3473729))) (node (node (lf 2751782919) (lf 10804690952) (lf 2751782919) (lf 2751782919)) (node (lf 1486237360290619402) (lf 1125977980355592200) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 7584211023) (lf 134148204118036) (lf 7584211023) (lf 7584211023)) (node (lf 3391869) (lf 111057654333508) (lf 3391869) (lf 3391869))) (node (node (lf 7010555477762724118670) (lf 141303619682324) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1089990970954121427) (lf 137447141310472) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 113643749955258445950943288) (lf 801731996492808228) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (node (lf 7896107269240841109532) (lf 1098993765584797778) (lf 7896107269240841109532) (lf 7896107269240841109532)))) (node (node (node (lf 1679517) (lf 9298239971626505338924) (lf 1679517) (lf 1679517)) (node (lf 12416639157) (lf 93465870680097) (lf 12416639157) (lf 12416639157)) (node (lf 122610245066955) (lf 891790796243107854) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293461) (lf 1107976775717650470) (lf 3293461) (lf 3293461))) (node (node (lf 84628054252200188107210772) (lf 9298239979323086733370) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 96718788214909369626001440) (lf 1098989370558283850) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16376496357) (lf 1062942977795899412) (lf 16376496357) (lf 16376496357)) (node (lf 3293515) (lf 9076897056040585953322) (lf 3293515) (lf 3293515))) (node (node (lf 26940786647049) (lf 10805428232) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124504285802504260) (lf 801723200399654920) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 16577896691) (lf 747680008495218710) (lf 16577896691) (lf 16577896691)) (node (lf 9371846788543219826704) (lf 134148204118084) (lf 9371846788543219826704) (lf 9371846788543219826704))) (node (node (lf 11879653521) (lf 88520753217558) (lf 11879653521) (lf 11879653521)) (node (lf 1098999269854716114) (lf 115456103563272) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139105067032763) (lf 93465468026916) (lf 139105067032763) (lf 139105067032763)) (node (lf 7379535385880762466334) (lf 1108019656671527016) (lf 7379535385880762466334) (lf 7379535385880762466334)))) (node (node (node (lf 113810124972175) (lf 9150539919346505515054) (lf 113810124972175) (lf 113810124972175)) (node (lf 138001394393267) (lf 1062947379399721010) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369885) (lf 9002956941965119864846) (lf 8389369885) (lf 8389369885)) (node (lf 3522847) (lf 1107976775717945382) (lf 3522847) (lf 3522847))) (node (node (lf 1286173) (lf 9150539935839179931724) (lf 1286173) (lf 1286173)) (node (lf 9445588753034933305504) (lf 1157562557281550418) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 66528037642313) (lf 115454224400404) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375457) (lf 9076689894855773044786) (lf 3375457) (lf 3375457))) (node (node (lf 1342104577880973322) (lf 909815644944941070) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 114912858300559) (lf 765703198936973320) (lf 114912858300559) (lf 114912858300559)) (node (lf 1675407239156768852) (lf 9224173760060007530518) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 7379508360984463310872) (lf 9224317901636362715206) (lf 7379508360984463310872) (lf 7379508360984463310872))) (node (node (lf 133053390700723) (lf 115459526115364) (lf 133053390700723) (lf 133053390700723)) (node (lf 135804250415315) (lf 1126035154961088520) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067245805) (lf 129749620391972) (lf 139105067245805) (lf 139105067245805)) (lf 7600896320263237877800))) (node (node (node (lf 46731190542357) (lf 9298077846437966217268) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009373) (lf 129751030005828) (lf 4094009373) (lf 4094009373)) (node (lf 17114587355) (lf 1062931982679457812) (lf 17114587355) (lf 17114587355)) (node (lf 3457325) (lf 1062942977796112426) (lf 3457325) (lf 3457325))) (node (node (lf 8191210140627843072142) (lf 9298239993616737894484) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14362984647) (lf 1157560360539963508) (lf 14362984647) (lf 14362984647)) (node (lf 68726792233005) (lf 1062960569982205972) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309941) (lf 1125997771565629490) (lf 3309941) (lf 3309941))) (node (node (lf 15906218155) (lf 141298653020180) (lf 15906218155) (lf 15906218155)) (node (lf 14027448525) (lf 97861098684424) (lf 14027448525) (lf 14027448525)) (node (lf 8121147479) (lf 945838392099880982) (lf 8121147479) (lf 8121147479)) (node (lf 9371864807339775852568) (lf 8707809069770579001418) (lf 9371864807339775852568) (lf 9371864807339775852568))) (node (node (lf 1499191) (lf 91270270189606) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 675618013994729486) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056889) (lf 1107996566926999588) (lf 1056889) (lf 1056889)) (lf 9298140890235679752232))))))
set_option maxRecDepth 524288 in
private def p25861 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f4e43487d309ca214a7f5c0f9016926c607c80dc8cfb19f42dd86970e3523d64648205041226c23bfca4905b60b2416b82d113f21dfc51047fb909a16cc43547f98b6616c47f547eb8ff21fec26f87ea9013181c30187f3101123ce07c806a9163243c40184e511a5224e302876b112616c444a45b78b6e16d43c448a990ce23d42d988f290cf181430188a9116216c4457480f8c061e2443385b510a1203640785231019239640c85b31071149e29685270f0d15a647288e309f6208a2b2c5650ad212ea83cc47f0bed0a5e14b85e6a0ef0e1c23184b28a6b180429a50758a960e9a839c2830bb50cfe1708377067d33260f381ed199141c62a385c89fc706640b4464f8c9e0ba2489c5491fc51be657889e703da265a31cc6f90dce18e246cc1b306fa01ca405caa113820f5456647898c0a180c30389130f0e0b6c16b9047205a23643c4814f101541be1f680b0a0db14fc56283a90ad941ae39186558dce1952831c53f0975197e302860320c51886310865ea0d3182430284bd0a25419e3048605097a13b428947e98f0e181c30188c309c21fa2832c36f05f5418e27485cca0c30e6c1e0505f8506117c072c10501c91c163038603043a1c1281ac6070c0640d2325c7090c951e1e16d82d7029e40b43c3505d93de267c0f28a68a0b71a7415f4787a08e1e1a36ac6d5057d1a4e386820d0c421a4a346c7250d1940b625582dd05ae032a7ffd02d01c923565508ab906a62b92402c6090c0e181425e856d0972144a3f9c6090c061fcc26f88048fe7182430187f311a918de24a80730dca187e30f86368caf1c9432b4ff9950a130453d4ac58c0e1814301853f0b22164c2b783cb03fe0784545c39512233ffc0e648f18c0e180c1f9859091d710b482747db8fb60ba2402c4e51009202e40584df11d523be545833915891fce27087f28f0f1824303860312221e1c40288d509ca23ae013893c919329ac7fc8a1c8fef146c173474185d6146e3ed8116804b181c30188ef0c1223ac28d882b0fee13848238039119224f4012874090570b6c16b814e8a37146c301860711de1814478860911d60b6c16b882b09f62b84270814f0fed228e0ff81cc8f57181c30284ab094a15bc2b8854307811dfe11482050ed51bd6173864f8fb60452324c64f0e4219222d2c61f0de9146e30286090a2e13dc303860311de23c42fc84ab05ba0b5c168803d0f56146c06588a30efe2204207823d0b4a15540fe451b8c0e180c477860911d6137c82388c88a2f146c25a85169147181c30188ef046e1814478855909ee17e425582dd05ae00f43d580cb0b4a103c3bf46b78c0e180c2c945758dee1ada2b8c575096e15c2382c54b0b2514de0d9837d0a6d1696141845f0b4a1774382871f8e421c7a450c2eb112f1ac433581188fb719a4357c6dd0d5d1dae30186071146182445082db05ae1dac270814f0fb51dae16b8603095e12ac16e82db0196053c189893d112e1daa82cca5d1476095c5764897912e009c3ed50579602291412b8a68a0ab09bc0eb50538a9e09cc0ef505180660c6a556caad06a62bf2827c257200141361cc86cf80061b3c3798612a09709cc06a504981f2035a823c4af09560c4a822c003005e182c312c7110c49410e1f682fea08307b408c503f89ba0ba281ec2bf0b461b5630e869c8773125436a83b8a077127424f82dea0730e041b7453d8c1214f24bbc97712ea0b7a81bc1dd0aa215141e150358a7e164a819c54b03b940c62a38590a05f095c0e846e98c421ba2383c129044d187630e8706a05b125432787210dc11b5637087210da940ae0de814e8c871c4c32150298262051a813c4e90a3140962a781de93e727cc4fa82dea047151c25d5021851a07d2284c5090975407e14681bd05bd031608780c492f710641c3831292f325e44bd82de9443288450f82de93f327dc4fc82de8d770e6435d8642a03b1bcc33c4dff9bfe13246fd497f92fa25fc16f40c9821e032280dc6a70d991c6636e8718a03313c425d501789e612ea34dc2830d3518be381862e92af13cc19845fb89e217ea34ac7250d2917ee13881688be317ec23b85f08d3717f422f82bf01ce1a6c3f2c7210c9d1f8e36687158e061c52368c54b09751b1639286c48c2f0e5c36885630c2e1bfa376c7110dd919163798644831f062c0c789568fbb182430387e50fba137c3f14ffb8a923fea80acfef063d183e3078002a02700d47f5c31f1fd6057a808c0310312057a30dc61b0cf91b2e33d86158006185c30a462d8e2618b235dc7130d951a9e38186ba8cef1a9c38886808c2319dc08a86110cc919ae30d866aa01f131c2668ae48ceb198433a500d9fca1b227edc0031fb6046231dc7110c75402e2ac85572013073c803cfff072d401636e86d0a0071bcc3675001873207447ffc6d10dba1a227fecaff075a2a2a7fdc6070c060b5c16485910b260fbc1134ff9840627227fbc6810cc31c443304ff58c0a0b5c16881f30add3fce0f381ce9fe31bcc3434fef80061aec381860e9fdb00d418e4feb8cf63fa636e86be9fcf1ae47f2c7110d4d3f8e303860307d616427f0c6090c06218c4338523063d3f7e08b8fdd80063f6e33087110c153f660b889ea9faf1c0c33b4fd589723f4e1f683a69fa313f427f89088cdf1c4c3374fcf85b60b5c09481489f9b12bc25582f9061d) (q (ReplayFast.packedGroup 6 0x44962a6844b0749448e0c39096a2430c0417e40fb938226fc16f406b81f60674035511f815e105c065511d87ae0e5288dcfd721d9446619c82eb063a0ea421383a4a22f07fc09751158d960572889c44b21914446006907aa21f0a340da82dea21b001483d510b884e3fb2884c6cb02b5441e1d68562a20b0fd405850c7875a32b2171c2e30d561a9c18d8351218e0bfa881c0031fca43aa880c0ed015107660ff81d8a1ff0e0c17d50fd8012186284ec309213943ee353831ca1f342cc84d42e385c60c0417e90c78796431a87bc39521eb0c041e582fca1e70dfc1b74a9b953604c2814d029025543c62618e0aa1df0ea41d250ed800e183a875c33905d543a60c3815ea0f7183c86186a720f5439e0e890e59fe2184a871cfdd022943862618f62a1bf173c2e482af20f143762e885c7051617a286dc305213943662618f9ca1af05741b9c373039d435685982eaa1a71abc7f482e720f741ec18d50d18b9e17a416085f6a19f130c71c50cd89863932865c661217143262a683a6a18f0e5436686c90d4e3f9418d907b05c5431618082faa11f423c1cc50c3a1660b9a860c0070c25424618f901b072d1b3e00286ce8b9b132484885cca17f035c08680eb096542f61d88394a177081c85a50718d9e0e522e6c4d120e1172e2e684b90b9542e609c8114a0e31324838415382a6074285bc427073142d60f381cca1673f9400150b182e20462857c18902b542b612886e8a15716742b050a98172001c05386450c25429e0028614a14b185434481cc84db0904115426584ca09b2851c1e9039909b613682dea14309440ae509f8dbe1a0284ec33905cd42660b89098a1370ce41d782eaa133050c08a509783fe04c2848c4c32122382a84ac31f21270f2c1a882fea12305c426784c31ec600d479883390e0e0d4417d830105ce1aac3588fd70cd61c0a847d01b1fd9423630780031fae1984845c15d02321b9e12886e6a11304cc09650878cd242160038614a1074014334508183ca1c8283fc3b103d22a2a83ec1ff20e704c40978187026641ca83dc30106a20bea839c61102b5407e1d786ee8e4b079c390c1cd0e273fdc08c4711843604c2384c21b20a51c1e0b8803506720c6c35c86c10cc2186c381c11502b61bf6099818702591bee0f280051fb51bde1d683948de7153c13981dc8ddf0e5480682ea8dcf07840ee45338a66169424a469b820a1a6a19fc459067d1b962fe90728dbb091480f469784821c1a2d1c5ff0b45167e2ff859e81c3041407040e3820a038a073c10501cd01c608480708b4317fc2d04073821201ca05fc107017d030608380c08bb317f42ec45dd8bfa17722edc5fd0bb514ce30085328cbb1b9c32e46198d2e1862345c6970d15190634b86408c571a5c315463f8dba18fa314c6dd0c511b0e37b86c28cff1bdc33f46d78e121b5a35ac7090d691a3e384868e8db71c8436d40178e4a005a36cc7250db11b8e37986fc8c7b1bcc31e46e18e061bba313c7130c4d1b7e38886fa892b1b9424a46a18dc6125234fc6e10929188e36f8494857f1a8415f460b8d3e0afa00bc623002d000e30580028c331864001460d8c1a000a079c10301e503d608180f481e3040c07840f7820603da456c4ef115941e63019078852f181414b48d98212236229bc6010a6d4086122902080f7044403d40ff821603fa29dc6090a7514e630485388197043c06540c7821e031a2f4c6050bd116b630385ac8bef180c2fb45ab8c0e16aa2d4c6070b5117d630185f48be7180c2f945e78c0a179a2f2c6050bc9178e30285e28d3b051415f869d0ce71c2433950718986396a80ec1d106e60572374c5d30b9d1a8e15f84950dd21a8a34cc699057d1a9615f86a50d451a1e0e8815f06e74074343436d81f2019a0d4c37309360db20d1c1a3058a06a2555c60515fa27ac5778a8515ee266c2ea83b503da222254dc1ff03a1214e4298aa509822a82429c4cb098a2b9238cc4f110a51afe2dd87190d7d27f6276817f02cd27262618ae4937b066447946138c26000a4dcc199026126ae57284c315f508261048aea91ef09d4454c6050c0641c2433c8670b6e22a2455c7870c12181445548cd8baa2ba2454c6050c0622a2455c8ab0b6623e2456c6050c0611342a385c6914f109c1289000913f12bc255830e90a71814301854f113d1ff67ec8a428f9f40b405747438f9e01443a142dd85ba12bc16d807a8fbf18243ef87fd09ca138446547fd8c12181c47b84e311991fae22483308e2f1bcc38b47b38ab24172399c73300a61eca3e9c8690fe6148c3e947d18c0e1f423efc6090c0e1faa3eec44d0b8d1f5630388a70fb91f4e43486070c0a1ff42d987df09c222b23e8c7d310a61f5426f87d0913f09c42e4476ba05a02c2104c5eb0ed61fcc50882091381200630386030f0e243427088009127224c2db86050ed6224c2d9889e916f18243028787121216cc45b48cf8c1218143c385b111f11ff63fe84e3119d23d60b0851291af13e401247d38c12181c3e948a789c2229a404c80911ea2aaa404c8d7101123d654d83d71371235e1e983db137923261e0856c916323d44d588c9040e27f2434c7f30c12181c42a85b30fba22f427288a490ab182430386051161202656e83d513911fce30386030f0e1fcc40484e311ad1f8e2dd87e30731214e27084e310a9) (ReplayFast.packedGroup 6 0x181425584a505b60b24287830105f60bf41b281a7100a144425d8333229e16343828913025e0efc09988310982136426b8ad5075a23f2418c555228a29744f181e70e81201601c82db0592143c18082fb06ca069c17e83cb0c72155430386030956129425b914f0e0a244c4788593077e07fc34b880509822b348a28a5d13c60e540f38910900b0b5c2aa82d103ea27ac56a8a6515ca0eb40f384dd0fb1143e30486050a1e2012408d151229e1c143a184c115aa40045324743959a400452e450f8c0e180c3a184b709d6453c2c981ff094a12ac31c855512260efc2c891510e0a143c0b5832d05f2204426089eb0e4a2992408c2d70aaa0b440fa914514ba278c0f388748ff306648a846398ff218e233ec67d02bd1fe627586050c121fe23fdc36503491fe625e91328eff13ac3b5c4bd0975197e01c86090c0a180c2e3865f096e23d201cc77f007212f431cc84b15ed00e689b88530c0e180c31c87fb1ff21fe457d876b1226164456a83cb075a0e543648661007204523fcc4c110a61fec7fc85550c12180c25584a515d61fe448983bf228a218428e885c807300e4304860502d620161a485168ff715dc26489aa8ff3063c01c8853147606344b387d186ca44a23bfc0390e8713ac89b84ba8c7327ac26089e28c234004528420989822b3201cc039031f13b40bf8164807344dc25784ab094a127416d82d70c22082427486390e86051c18984bb097a0efc01c836f031e1f4442c914514f500e63018605226e082427485c90b8e034c01c80648e8718e430888531226451a104c611041213045764611841244dc3028603157a290c57e8a8509d217242e38251084e27ac01a876b0e8605ac308815c8e87182430386050a2e41a41998af7063a2b9435c86611fca045c17582e70ab6157426b890e8413082455e8a43150a24341a889eb0ed61dfc0b5874313351dfe01a81150cd2423c332476b90222b923a1c6090c0a145c199831b0d723f9417583a9076a201457b473389aa2b92393c0350ff11ade30486050ff508263bf91370412455435b452782d61c9a104c2090bd6452a104c20900731824302803884131dac42991370efe20c4293891309561294032806901f2034c1d383a505f208241e486070c0a2192104c1d3026244f43f982088a4f244c257849d06de410c24e82c901fe12bc16d884d00f6180c293873310b5149e30185270e852136264896e906316bc3bf883110a6213440784a5093a113c50880ad00ca287601b80d69423214c255849d05b60b5c1fc821d121a0be40a387f31421243646c8852909b214c257849d121920c624e913710a6181c30184af0956164c41883f9109a24361b788d9a08e0bea426c0f90f9d20c6429880fa08e0bf23b5c77f226e077c31c876a807300e401d85168c7320ac09645378a6e18e446c476b909a20c42d78853095e129424e82d7059208b450e818b101e113c82183ed06de03e43b5484d8b5e214c252849d22b920c63bf913705b60b5c16882c910621adc10e8849899a27e2418c4c914911dfe2d7885305ae0b44418884d22761dfc8ac8131148a07d4424484d85920b4416b82db1062288451985af04ee44dc42986070c0a180c252849d12261adc2c8844f146e07fc1e5842d116e40041cc86d30d1607340f0884d121a415c432c4bd0add21362928864906316bc16882c904ee44dc42986090c0e181430184a5093a1324418884d12261adc2c8844f03fe0f2c7f08a551562413c2d8852110a31474435484d906229ac12b85210c12147442648318c0620c453582570a422142418c5af10a6129424e8913089e3f844188ab8a2bb244c2278521101d212625784ab05ae0b24115884907da456e18982fc90931e242d782d1059209dc30384af0956129424e83bf089e2124293886713620dba8acc4bd226140762608afc906320c47f0d13710a61adc30186070b220f2c0ff89130c12181401a8fe115aa296412b8687203a0744293816b0d12145c7f4833306353f8601a842d209e29941cc86cd0d4e0c7c2938fe0a2af130c2608afaa2ab08748a8d151142328445725151898245428a9c42d073145462638a18a29f45344d5508f9fd23f5c18f85b702b9217e2c6908e863700d418d45218a5614843c3484b89822ba2424c84b1092217a8a6c4c922971304575484b8aae1574425514989922bfa8a3c4cd143b132450e48658b6621928a2cacd075a2ba28a1c98f15ae0ebc4cf498f875a0ed44c748598c12180c430885d0a4621628a0c4c114231334508513f84ea05a289ec13105b60b5c0a448498ab221224a9cadd0bd62b7a0c7c2db05ae0b44164818f12a627e289dca4d0bd6292289cc26f02d144de3048605096e12e428980410a2144d625b8545226144ce1a48510a2630b5c16881f30f5544be0a7812c934326942f589a0a25b2bb42f58aeaa00f0bac35886ad0d16400c0e885b7072d243630386030f1224342ac8557200e0732895c5b32015423e255849d05ae0b24115855107f12a96216908e92a706340c58952901b1824301880c9063130455e47278666145a2d2c5a50e4d20b62628aa4902304ec099812d14312036416880d102120b629386090c0620b42928830a25313ac1a4832c8fa31f4429387de954313042658aa0928b2ba40a18944a24f068c0d281b7025d25764ad895d0965))) (q (q (ReplayFast.packedGroup 6 0x2464104816b0fba21e443084b7096a182430386050c0617e44f1817102ea05cc51d816702ca094444887890bd617bc57585931f9e1474487880304761b542cf4891896e181c30184fb0f0e17ac2d88aeb0b22164c1e581ff102108263ee887910c212dc30386050c06453c2c981ff04121e1c449852f159a22348a8870514f6278c52e900711221c82104c861112e082244fc8610411225e8a787dd10f22184304860505b60b2444f88a5112e16c4290851d0a52233c43587fb10a522968a7889f0fba21e443086090c0a225c2db85b10a3a20fc45f81610a4221aa44bc4b70c06181c2c883cb07321b3437088970a09227e3ee84b70c06181c8a78591079621e443084b506660cbc21383990d9a1b8444b851d0a01225e3038603096e164c0ff8591079616cc40848938f0e13e43c4489183c20ea42b8488d8f0e1e2429788cc8fbb1f7c25b84b50c0a180c3ee48798072130457048778bd61f8a434ca150e0a21962648af290c32134429485f88920cba42ecafb12262b5242dc6090c0a231427d88c6905b130441647e98a9e181430187e8909b244c8a7480789822bba3fcc03905b60b5c16882c915ea27cc0b88a4c8fe7151c1fc47f1895e12740cc836e8d470a0435147d596064064524472795920ce4548450f8bd62bda0cfc10504fe3ffa01cc19f0a1e00e455c8a73061224da271d00f140100e642984e3095e1f54287849d06de1fe401c44e390a6067c18082fd09c60fcc8a744e38072214c0cf830105fa0f2c16d82d7029e216c0ff885f0e4e138c3f888530faa0d440cf8039030e181430180350fe6252427485c70b92109c12890128fe70c244da90a9130d1c9e51d893d1382264c01a90a889c7214c3ea8351033e0c0401c81870fe6138c39387f1944e0c2449544e38602181c302885509c6137c40347dfa03a2bb23ead0c5033d149e0f6811685cb16448a7419f8faa067c1a888d8833f1f7c287819f15720b9451d85270d561f5453d914f1226451417447df8a1e067c55c82e51476149c3558a7b0c0e181425e87df097215b41d482e88fbf12f425d854522b1149e01a8039030e18243028fd70d4e056c293831a8fab143c257849d06d6067c3ea84ab095e0c3c304860311a2232c28e8ae48fab143c46a47d39fae0562172c7d3033e0b9457447d382fe419a172d14f0aaa067c53d850f1572214c4898acd228a1f9c1748aed0d5a10b48018396833f067c17289fc8d2f40341ca465fa2862a1c289c98f14ee0ec44c342e5a2ae180c30386090c0a067c276803902c2144c25b85910796145c42990670666244c13782e514b22944534898f0ddd0b962879157033e214c489803902c2419c30186070c1218142768513096e16441e5859303fe09bc28b869706660944288865f03a21a2434086af0cc20b944f7884d150d0b963e98a77131e0b923e9d00120fe10b44d2469794aa2b04558907f131514464298913094a127447b844e833f455c28784af0956129424e87df0fa6217443288a9033e2b245198ac104ae14443f087d5089e244c1874511838e143c01c86070c06144455885491ff604a42c945119152143c56482570072061c30486070c0a180c28885930b2e12dc1e5851302d6056433d8679200a3fc41ca81cf0aba156c46045118a1e00e409484c7140d067e8ab87d310ba21944548039030e0b6c16487f1033e144434b87e10252068234bc1ff10c22932288c86511521f7c30486070c0a180c2c98597096e15241e585130a220ccc80e81c70fc2408434b8ad7154a291234bc69709822b5234bc6070c0a10b434b88b90ab222ea0cfc7f122ae1f4c42e88651152071c3ef86090c0e18143019057033e164c25b85490a26407412b85b7112628dc0e4869720421f8234bc6070c0a180c446888f225622420cfc85d038e455c3e988650fe200e416d82c903fe21a409486971362067a434c85d22ae1f4c43288a90fbe071c82b87f10fc221a443b89a50c06181c2c883cb20fe2b7c489889e90ef22a44fa86090c0a12dc289816b0e4921a60e386090c0e0b5c16881f513ea079c43c87d709c221da3f8d1570fa6217443288a9038e143c01c86070c0a180c25784ab094a127422789130a923fec2c88593044a0f2c0ff8fcf061e1fcc3ea8869149a274c49585b302861fc2434c257006a272c4d290a912911f5630487d5114921960e3850f0072061c30386050c060b44164825104ee151c2e385910b26109c22583cb03fe40045588a3710c300d4343485da2ae00e416d82c903421c142608a648fa7455c28780390c0e180c25784a5093a0b6c16882c9097213a42c981a102521c1413b901d0fc2113c489836b113e1f4c53287d310d2290c12b87d48fbf143c01c86070c0a180c25784ab093a0b6c16882c9097a14fc81a85910ada0ea43ff84e9034204a4382827710021f845648a6d158a2b7c489830f06d62ab43ef4801894a12741cd844e8fff14fc3b547e984e617223f3c27513f91f863f087e90b6e20023f0c6090c0e18143f085b70b6222fc46084e10fcd1f8630288b710ba13843ff85b30fc121763038605121616cc45c485b85b60b2409781a090b30b9c7f3831a909b182430282e70666251428b816b0229212e89d8a428a1f143c429483184ae2016365815e8a1f143c7fc4639912e0b9a287c03909d618e42aa86090c0e) (ReplayFast.packedGroup 6 0x1d1e25584a507920e8a3a1c1730a9a406222ac7f102610a0622580d68193181430182810192033406785cb0aea181401f902d0ad21d0a1adc52f15f903261ad84af094a00e41a78281011a15d430284ab05ae11542b480c90e8726943be80b912911b16278827502cd115625582d7011a032425784a500720d3c14086050d8a1df40b9860505b60b5c16882c908aa25dc38e86f30f5621fc4c181e7133d1c760b986070c0a12ac25282d705a207f40f985410e86232222ac6050956129416b82d100fa01fc43f845511c11b1625582d7011a0324385840b02e600e4304860505b60b4419c898713b624c405c878509fa1d640c28719226229440fb81e50ec90d6e140808d0e16102c01c8605095e12ac25282d7069e1ea419c80c9130e1d1c05c893085031f841ad828105061b143ab85110aea05cc01c82db05a21c743bd856901b61e4c898826f03091c760b984318c0e181425584a505ae0b4438e435b8fc205cc30386050956129416b82d106b61444362875708621c762a0856f0ada11561e0874303e510c62aa877b0aea12ac252856915221e9c23a84550bb21c7436c8431071e26941e083af0f451dee2ba885302e6181c30284a5093a113c4898543160615a42b6857b10021e923abc5110e1615d430486050c0640b406680cf0b9600f44d28569129202e43bd84fb0ead1b1630286030d8a1e6406680cf0b951e66362851105ae0b443cc81fd0ab21bcc82e47998e16182416b82d103fa1e6c27c87988d8b15d43f088530d8a244c3fcc57916051b162ba8b010ab2155c385849d094a113c401867b0d121fe406d803f007a1b123fcc40b0aea09440e78a6d04de293401a87f902b9200e2ba863f011626923fac55910f51b1630482d705a215542ac81fd0d8a205427f887c8d8b13e427d881286b7117c06f87e10aea039432686550d8a1c8c2ec85550aae1564046849d059203fc42982ed007212bc25287f5069e011c30484ab094a0b5c168804500be0f240fe8883110a11dc1ba852306b51fd638586090956129416b82d100820f240fe887b09f222123f4c61f0ca51f8625784a500721c2c1a780248fbb14bc56a47438c0a180c22582730b951c9e0c38a9a8e1700e4385402591260092281c6090c0a140c411883909f220da281c16b0c1218147e885028aeb214c426840b0b5e129424e844f0aea2b342168727229e264c01c8ae10c0a0b5c168870514ba1d0c57481f70baa07a44474727a2822b942bac03909822bbc26084a50b5e1274227872715aa131c8ab85750baa286457b87050e8629922bac6090c0e18142ba474382e6181c302906c8e4f102c2168ad48e17201c57046e180722b4c19c8a76841300e410446d589e244fa308c6090c0a1e1c43585b110c5167e0b8908c8aeb242c26a89088ad300e43938af48a071824302856889bf086c057440b89be2af21c9c0250c12148428e88568617198408b42dd804a182428e882482e720ac0b9423b8c0e181447684fb104d05ce16e83930f1214741c986110b3e0bb42818173096e182430386050c06243c47c880304761b542bb859105f2234c42a840b1572168c385857506161b84474430b86ee0ce418546d5895e05cc30286090726140c01c84a5069e23a436a88ee8dc305cc288c039095e12941a74393895e05cc2528039069e140c16e839309f2147401243938dc212bc0b984a500720d3c308859f0a0612dc25a86090c0e181430182db05a21f742e385c9084e09448a785910b26244c1c98511079607fc3f48339030a1d0c47387f511b6209427282f910b51f76370859f0a060b748a78787095e05cc2528039069e182424e8913089e130453d8aed067216c447146e182e6137c16e46d589920b72308c4af02e6129401c834f0a060b7437086d50c211b8629487888dab148c46b46118a521e1a2cfcaa105b9140e43c82dc89c33fc40e644df89822ae21c9c6030c0a12d425b85c904a2171c21386070b22164c48983cb03fe29dc3f4861085bb0e4c4e48afb05ba2bf43038603096e164c0ff859107962b940b98abd096a214c288885d12261f84216825110210e4e4e48afb05ba2bf45728173094a12741c987e1089e244c416439385a20b2413b870522a10b763038603096e164c0ff859107962b9425a86050b8e17242138251105a244c40841758aee1bdc42e4173a29e05cc25b86070c06164c0ff817502d627ac8a8870514ca42044cd4175872605cc25a8a4310a6059c0ba8333065a0cbc1b282dd01a30344022417582ea05cc5428861096e181c301899b09be407c1e585910afe2bea26fca8500722bbc30384ab094a266c1e083af0daa20ca1c9d14f007205cc577839302ea167c3ee86070c1220f4302884109f22a1480f899a872705cc572817502e62a141c983af13350e4e0b98a850fba27ac26f84d9096a05cc5428175096e180c30385910b3e1f7401c8aef0c1220841748fcd0d561ab437090030a060e4c19984270651137e26f84e10c9d1f7601c81731fb22bba36ac6090c0e181448084fb11f9167e01c817315de3f640b983cb096e180c303859115f615fc1e58173096e180c303859115f6160c421405980620162104caf302e227c20bac17310c22b520b9c89f0982181c30184b70fba21e40b98555111a17ac575859303fe16441e591510e0a297483f899282e7)) (q (ReplayFast.packedGroup 6 0x4022104c03914c22bc40d58ad30fbe181425584a505ae0b44128899703ee0f0c1d890090b6222220d5c03903d2265a0b9c0250072180c25584a505ae0b44540817315a606ac5308997078215141d781fd0df2222a0d5c03913ce2b4c54086030956129416b82d1038e265c0f983c1075e0794445417380722bbc012854910c900960648173202e06ac01c8025147a1f7c0b986070c0a12ac25282d705a20b24530827704ae265c0f989e72262079457883c910e621c42ab886e8357009401c8aef0072133443440258fbe03240b986070c0a009425d8a4305ca06ac2ea8af70ada15bc1d481e105ba27ac4cd81190cd2199431f8fd702b205740c38031011602244b680df128202e44e288f301f20c9c06b41ab85ca009406481730976290c01c82db05a2061416e820906660c8c0d542098192181440e87df04120cac21380d30b721c3c38d86ed0c360d62104c6050c1220fc41483790c0e21043c480c912360c542fc84ab094a082423a8453205a2a144cd8759081e188c36c842f071e0ebc1e08834853f1abc37f41ab8f1218243038605108220fc282882f0de20dd430d81590af2135414f81ab07fa17c21acc78901920c543048605107e14140ac815d105e1ebc1bc829f006211dc1ac80f50c421b1a172c02502e60b9425d87df00720b6c1688431030a09440b984bb0fbe16dc16e878903ba03243ef860511ca112456a81e105ae0b444f581fd02e6181c302856d0752046427cd083072d10c62db80c90072180c16d82d10b6610c43c342e582e612ec3ef802505a20b2413b82e50072182416d8a651486095c27c8185103513e601280c90fbe13ec5218a6504ae0b44164827705ca180c27c84fd103e205c2d88325103113f601c82db05a2061227dc02514861f7c532825705a20b2413b86090c0e1814257c8bf0e6623021fec5a50a690b9616e8173097500960b984bb0fbe0b9421380c905a20b241fe85b10f0e009419184af04ee147c43344af8fbe0b941fe85b10f0e13ec0648025064612bc382914e895f00e416d82d1059206840c2880c87fb1e24304860505b60b2429083fd034221421fec5210fbe1e2417284270192182430284ab093a0b6c16484af09fe140c27e8611120a06941fe83650a52233a281c7890fbe0b942db86090c0a0b44164870504ee0d6a27fc5210fbe0b942db842709fa1f7c304860505b60b441648611117e069413b80f904361f3a257c5210fbe0b942db84270c12181416d82d105920f2c27e8611117e069413b84af04363faa257c3cb074e180c3038591095e0bfc40444fd8a3a1e22257c6030c0e0f2c2c887df01920b6c1648611034a0d941d3880885cb0b6c16482e5229a1c140d08173097612bc01c82d1030a08244068171099a273a271c52f225912be0b980c9097600e430182db05a212bc42587870f1210c6012818509f610c2257c2e505b60b5c16882c90e0a2122172c2e5098228ea172c7df05ca0b44164827708aa095c2608a5c88ab17543c486090c0a0d6e28e88be85cb181c301835b05c910c6192883a86b70d6c8a7440b8d16073a1adc3cb0fbe181c301859303fe0d6c5228a69209e2b5c48984cb154d0e4e35b878686b7181c0b98ff485bb032427987fc8413032419183270a0505d628d82e881930b74205870b10a614440ba89130e8615640b984310e16144442981750e86153448980c9081608243a383ed0b9a26b20bac4ab094a0f04385840b02e61824302871d0de61eac32f81750672261c5438a5103d2221427c888882eb181c30288e111be1ecc43d40c98e1600e430486070c0a0b6c168808d019205d41c984af09c6241c487835b08a9138e25783930e1605d4064808d0072182430382db05a213e427f8903107a0d6c0c244af82ea15d42b4445589fa0614420439390a60f2c407435b82e612ac24e87430fe6406216ec5750fbd08ee8608645014505d625784a500720d3c2ba82d105b600e438580c90c12181c473823b030a05d41ad8aec82eb0324046885302e6181c255849d05ae0b2438c87432032151c11583f9113a0bfc22a88b081930324385840b05ba1c140ba833909c505d606482dd0e0a1f8428988531226152c30186070b220f2c2bd871905b60b240d084af094a00e41a7817507262a120bac85312261c2c205817505ce43ac26c914482eb180c30385910796214c3569003072605d457b457b8aea2c04548856915be0eb437742dd8fc203242ba87f90e32153c2bd84af094a00e41a78579041315d40b987d515f600e416d82d1030a082416e451390a605cc2a287ab0a26244c38e87568af7102c3858559867223bc2e68a2681931f840468575007212bc25584a5093a0b5c164886101920d3c289853f0a820fe41158b030ad215ea289c1730c0e181425584a51191032606488610ab2151c30186070b220f2c2c981ff0e16102c28983390dc22944543907f130d144e43085590a8e180c30385910796144c56b8a87203e267a289c4a509560efc2578039069e181416b82d103ee144c3fa88e08ab315d401c8605095e12ac25282d705a22c0456f834f077e2a442b483ad11c215640fb887a81930b2416b808d0456218406487e10e1600e425784a5069e15f42bc88ee8afb129425583bf011a12741fc857b15ba3ff43e688dd013e22622bdc57b0afa226a3abc5750ff1) (ReplayFast.packedGroup 6 0x2564399c1f303ca1e5a38ec2d50222042c08682d9021e248c05c8021134e02bc38e878b0f1e051c09480650e661e5238ec10f0216248c05c89a7015e008416a811105b201f438e87d70f6e051c0948065108a1cce028894e8e3b043c08580af05aa043416781f303a6035238ccfe50cc20ba404081168e1f042c086870d84a20352385c2a10ef11c16085810f013602543a546f980fe01f40ba46ef895a129c83046ed8216043406b45c18b8217d2370c32708920c8431083f68dbb074c0f946d9895a0b54085810d094e0b6408789ff125e27640a3898502721e3c3a980b900fe26cc3f680d720c202c2363c309060624ca2e4c54f04be172235bc245047e04ba00fc63f0d5e1854044801f05d1143e0bd825d04550ffe00883550a1e183a1fdc3ff09320fea352c335066e1a82245c48b01fd19b620c841105f9197e24b84a306dd19261ca862ba01a0ba2311c2af0906163c2fb462186ca0cb22bdc57b21fe14ea308c2fb05fe104c18941bb83760f0c2bd82fa8c1313bc8114607844204c2302c3d50729180e32086b08a730e0c29c45f9848604ba2f9c3ad094911fe23f85c30be517c627982b3055205a22e8c4f305560a8c0b445b78b9617442a085e88b670a2c0b345b189e60cb44ab81eb85f60bfc23d81ea8b5717542b145a5885a42422cec18702c9163613a80da8afb0c24173457b871214ea2bac3f3016515be24385f48ad318ac358455987d616622abc30505cd0936126814e8a6b121c2fb402980a200a2298c24b015d148e05c802e8a3710b428d44e389c63f8a290c44721910a1e0b4828702c90b6e2e182da8a3f163c83c41eb882607aa28ec357063d146e18f901b0731144e27684ba84c7098c0b345118d56143e353905081a305fc06889fc8a0713cc27fc16909c704b40b282a30482138a27ec16909c60592056c2ad015a121624280fe89f713cc0b344e3837a0a1c0bd44df876a0ba226ac10b021e137a259c10b021a12be13780d489570444085849c894b11d4175449d8332019222ac0310c31108e0b5810b021a108c4ac845508ef058406a4475a01a0e5a22ac9d5021a00cc5298a4f0216035c213844914ae24b44c083af072e1b2433090b9022a42244fd443184ee0352217d0cb0cd9108e211819913f6133453144238222042c03243fd8aa20e8a1e1c383037614ea1dfc411072712040d54379888e0cba1bac54f03b90d6e19c831a86b3153c0ed42e5882a16aa16fc41107360fe216ec3ef0a920e8a16dc483055e163c2f942d78846093c06542d187e60bfa164c649017d099621185ac84131d443ec807f0f1907ee231846707490096012910e83f3009485f41f7804a09920f5c02520ed078e01286dc83570094259417b804a0b7a0b9c1fb059607e2064c02502ca04b4098817b04820b7a012c0c9004a22b48a740f7a1660ba201cc17120e50096012913501ee1e243ef803902e6009416882c903c606ac13b854b03d6175443241eb859205cc16881ab004a09dc2a587df01ee1e248a481e283571f7c07b878903c605cc01281ab03d6415c2a5914883d71f7c07b878903c606ac01c8173004a175451e825714c2152c43241e3807207ac57741ab81ee1f7c01c81ab111a2bc20d5c6070c0603dc461878903560e3c25584a50aae0f0c45940f78fbe00e40b980250c12181416882c9229e152c13b81e301ee28f4530825706b605cc01c80f7147a1f7c012914f0a96298412b81ab0a7e2bc40f182d1059209dc30486070b62402c28e88bc81ef05cc012914f0a96078c16882c904ee14fc3ef80c905b607dc07b85d5099614842948aa707261fec45541f78a3a078a07bc025229e152c07b81e3098205cc82c40f78fbe078c2f785ed05a20b240b98025229e152c13b81ab071e0324304860505b622fc29285230a5e213c45781a1034a046c023836500c61f0407b858d044a202c45a40f78c0a181c46085770c0612ac24e8597112a0fdc11a808d041a03dc32e869083c70b441648173004a453c2a582770a7e1f7c01c86090c0e18145778a4315ee29942ea8257095d06ae01287df007206ac0f185430a9208240fb8aef0bd62bca104c50f15fd07de0d58173004a078c2a4884b0fbe15440fb825705a20b2413b86090c0e18142ea88c1117e138c57d859d15c907de16e8a6483c706ac3ef803902e6009416882c9146e2b4c56a82090a7e152c56b827714b2095c22a41ab804a1f7c01c8789035614fc2a48ad70baa2b4a0d5c0250fbe00e40d581e315c22b9456685431119078e16882c902e609dc3c380250fbe00e4303860303c6150c0fb8a3d14c22bc457982570b3a230a0fbc7890f0e14bc0f5c5d515ed078e01c87dd15a506ae01287df007215442a28ad3111a2b520b9d151004a05cc0d585510a8a152c3ef80390c0a12ac25282d705a20efc32f81fd155645242ea8789111217ac4d081ed13e106ae01281730fbe00e425584a505ae0b448a785770a7e152481683bf03ee197c55581e315ae41740d541e38c12181c30285f90baa1e2444488ff12021e0c2f7852f0a6208dc083840f0b461c3435281eb03c6275a16ec5eb14d508264a98ad4835712ac252838f07861824301865f11161474442417380722bbc064802509721f7c0b985eb15e61c1429f854914c22bc456981ab0412059c0208a81065e0eb421386170b66)))) (q (q (ReplayFast.packedGroup 6 0x25dc4c2810b00de1eb4025c14700a612b424f82d50222042c16782d9058e043c0258129015e1eec4b980990f8e01344a58067093a25fc01a86e113110136088810b021a00c4019804d12fa26243e1808101a9012e088810b00ca1ec4025894a80df261416782d505b20b1c4bb81110216043425884a700a601244a580e300ce019406a86530cfe1b0c03786f502d609fc0d7804506420d3c4c484f7006a05da037c2d50222043416782d9058e0ccc1bd804502c225fc0c2803509ee0cea029c111021a000c8618661066603c408a405180a2252a027c1110692034200dc10f021a1d1416782d505b20b1c00b8977123e042c06b801b08922624029845b009d014e087810b0e96261416a82cf05b20b1c3b982e90dde1aa47f280b10eea189c4b9809d000600bc02480350272252c4be84ab12f1013e085810d01ae006c22582d5059e129c087804f0aaa07f42f2875f0aba1dda027c017021e04343a280e30ca6187c32886d70c9a195c00d838f02161d2c1db848d0926013c07a82bb00e5013e085810d01ae11244c48427021e1d2c027804900a6405200dc10d0216005c06a80d7021e1d2c3a28985095a127c08884a7131a0f043b9845b075a038c32a872300fa113c00d806f00a2014c4be875b0ee202060b08321008901f62d785bf0eee0a0c2ec406f802e043c0868745095a129c1e0877308b6038c3f2898d130a0eac08580d504a2035c213874b122a247c080844d1346006c028804900de19f423c869e8037042c086801701ae113406a810f0e96127c08882c71296019c04085f50e15005e256849f0222042c25884a7021e005c3a5801b0092020c37680710db2257403e849d00ce26cc511803514e211241b28a7514de0fdc1ea87748107043c08580170e9604343a2801b00920b5408882cf0176253c06b80d500ce0194213807d04a20d440c380f70ee6020c1d7875f13be07cc224826f13ba404c4e840f7934e04440858065030e019c1a8810d01aa094406b8427021e1d2c25682d5094e0b1c1e086ef08921dd44ee809f20261d9c4e884ab0966089a05dc10f0216005c3a5810d003601242568111094e02ec48e820b00ce035c06a8351084e094407b877305d20f0435884490c8224d4044901303ca249c259892c81ef0944213810f021a1d1416a82cf01060ebc3af893903e6112413789352026249a05dc10f0216005c3a5810d0e8a006c024800105aa0b3c06a80bb08b6020c3af81f303a61d9c14e80f704fe06bc072864d0ca6195c30f80f5091e01ca07bc10f002e1d7c16a82cf03e6074c00d80010232198c313802f0266050c09c812f141d02ee17486a90d62189c320802f011206c413d81130eaa01043b7845d06f603943f480728103043c085874b058e193432b80f508f21de42e1856e8037042c08680d50216043406b8081021e042c3a5810d0e8a01f405d80830ee61bbc3ba82390ea603dc04e801b124108e616a82d9029d02ee16a82cf05b2043c3af81f303a602ec4d38921029e043c3a98139025e26a205dc10f0ece042c3a5809b0006189433080bb02660514491812f139a04f44f0414580061984088810d2186046419980f182d6011205dc02f022e248a040c92f13b21bb4038825100fa26cc84280070d12000c312802f026604e44ff812f03fe42a41e582fd14de0f6c544821d149e07940e5407d821e04343a282d502160b3c05880af0dde1dcc04186dd0ebd01c6085810d01a9005e085810f0e3a005c4978019017200844d980b100e2020426a807d03ca293a040c92f017226cc25682d5021a129c16c89ff028e134c3c78a6f00fe0fb41e087ec80fb043c08580af03fe13548528a4e80e3043c0858017125e02e44d980af00421c74256849f05aa044416784b1094e1b6426a8a4f03e607943db87d7009204a4032895c802f1c74088810b021a043c0788021017601fc03e82e90d6219ac08c816b008a162c49080b1002e0204257892509a6134449983f3128d005e085802112420b541678017009e003c3db892509aa07ca00bc021036208e403886310c6a19cc08f8017098a05122c5c111021a1c7405d807d00fe0ba4358866b023205ac022827f01e206c401084ad05aa042c16784a70b1624942578081011e1c1400680970f8a1edc3dd80710f8e0f242b581f303a618cc37785550f961efc38f87c908be16d42ec44af8222042c08684af123a019c24e8927006a24d419080d6895f000416a810b021a0b3c257458b81e200842c544af809211543db8927095e07ca2c5c4cd127d082e088810b030e012c032891c817703c40d8802104721c7416a810b021a0b1c3c5820b0d221ccc490865d011e024c05d8925045a02043cf813b0aee162c02487a100e2168c30e86348e67082c26a821f124a13444a3469185aa0434167873312591976086810b0f1612b424f81111242023c049879f0102012448e8067093a249c01a89350dc2035a040c111021a186400190c30d62198419982e9008a02040b5811884170434085878b021e02bc3ce8091124103c638e82d50216043416782d9021e1be438c878b0f1e051c08d8743025202bc3ce809104660a7449080190e8e07cc0e3820b00061a4432e804901e11d1e086879703da07944e389af0a8a076a3a1c10d02161e2c38e82d502220b3c032879500a2247405c894d09aa) (q (ReplayFast.packedGroup 6 0x102618482e884c713c413143db898a303a1d9c21b07660efe35b81da8767086c0ed81df050a07f21bec22502610dee2a5821f03b50306060820d0d1a191a19dc3f305f90c9e22f85dc864b173c2e585470a690c660069014861f15241f583a6836706cc1be8532860f13ac1a4832e859305ac0b3423d847a103c81e42bf8216043406c42bb8a96077c2c79074857308fc11642b78cda06aa150c4c50996382a14ec2fb05fe0c041e5864885370a6c64d83af1bc50a6e1d683b1191909fe1898389070e145a13dc25b03b909ae26684d3098e3d8a11cc19b22b5082e01890ae835f0664096404f82e2013a0cdc2fd07020bfa0c9c15d02ef19d408c4157865e0dfc1984147806a440a0a2c4e90a82177c2e74129800a0d5c80a4101a006038207bc26f09f503d63f5844909720e9a079c19b032605ea078c1dd047e077a077c1e50232073c0b5825102cd039e1bf854d03f6153486483bf074903861d78396817b18f4333405189e60b0413585f10b6d008621384a7093e00841c78051089e042c08680bd01aa094413980e1006a294c4ee8a7101c62622070ca2313a2287c071897c817b09d406a405583420192028c05100aa0bb425684b10622005c18284cb127d0146028807301c22a7a029c3d710ed014602880bd06420434088804502160b64163805308ee0692029c2d505b244ba028c0bd06420c9c01082d5059e0b64163842700a618840d3805112a200c44fc84b302d227fc4fd89cd04a225e4071c1e5075e4022028c0bd06420c9c31082d9058e069c088810d099a25ac0188a41008a12cc0b4816b084627a412880511331038625684b1061e29bc3638016817b02f419683330042038453c8ae309962a7c17f83cb203e2642070c0bd00421314260832d06662a8c17f8a830796407c4cc40bf894e12c424f84ad12ba0c4c48e8309002d02f6088810d059e0b6427584f3064a061402240bb879602c204ec09d15521344501409d89a6133c50d4083875e129203fc10b021e0894057407d8222042c03340738222042c025c36500cd008603f802100960444086807300fa277c085898d01060c84022816b01aa12cc128805114ad020e2588610810317541da81ed0ac501ce039802080fb01f425684b1062201fc026893880ff1124010407d8042112454c406f89a6132c50b405589962a0a029caa3099a280a025c02100a6012c25682cf09620b6402a8185069213ac3108311002e01bc039c44914e901be2248a99060a24e202ac11102160434022832100cd014e0108031089228d2025c02108922582010c0210096014c01a803312a9014e517803112bd012e085810d084e012c5578abb0502277456380d50966094452989170202014c1998989126a29c40f281cf009e1a2434086850d5e198438a82eb05ce045c2dd85b9080a0ecc1838141027e17bc2f686a280a70444086804502d62624028c1e5009f1c4c0e7404b804212b424f82d50222042c08682cf0962129c16c82c7006625844b582810bea25c406a84b3129e09444ac804b12d214f4027804502c2252c0f9895d03ca0ce444088470a4a21f2027c4b1094e0d3a025c0330222253c21380d10666252c0f281cf0d121a147f48715063214a42dd40218042012c088810b00ca0444085810d08ee0112010c02100950136182801680970444085806700ca127c25882d9058e0dac0d0849f0216043416782c7009a00d451a8a410502132406a82770bea012c523404d893e042c08682cf058e2abc55d82810992035413b85f51586012e2a8821d0ab10086088810b00ce0d4419984270956008418c86bd1fe2043416a810b059e0b6416380d50966094402584cd139a25e402489fa809727a44cc8a63009307940e74021940a133455d401b8216043c83740198d4e0c6200bc1110216043408780170e561ca400c807f0e72006c37780d680370444085872d021e1ca4086872b05aa0b3c16c82c701621cec04989a7124226cc37c814301f50066088810b002e1cb40878729021a1cac16380190dda1bbc00d873912e6116c20480af0042012c079847901aa012439f404b8cb2196c3f2864b01ce0af405f40498b1e11fa010c2b705720b24073401b85aa0b3c16382d912ee247c00b8985003604e44bc8133025a061c09f811102161cb40878729011e02f400c8915021a1cac08086ef0e72116c010860f028a3f5c13d811301ce195415f80ef0536252c0ab849d12f900860868111002e1cac00c86ef0e72116c163810b0e5a043c39480910e6e038c32686570042147c39f8479054203d2010c10d0216044400b872d0e56035448f82cf05aa0b641638977130a006c09f810f0e5202f42538031006603bc4be89890d3609d402785e70e79006e088810b0e5a043c39480910e6e023c16782d505b20b1c4bb872f00a6051c09480650e6201544a540198222042c396810f0e5202c439d809312e5005e16a82cf05b20b1c00b891f130a25dc00d801900420144026849108ae116c0ba864f04f606bc0258053009201cc3f480e08097247c0108019059e0b5416c82c712ee261408587ad00961f22026c01700360144085810d009a035a028c91f00420b54085810d05b2043c3c5878f028e014409480af0f3a02444b94051821a042c3c5811100ca01443ca404d802e247c00d802100320b3c16a82d9058e) (ReplayFast.packedGroup 6 0x3d942608f728ea733bc2608cf28ea30eb41d78cf48e97132c3a4c4c51a211d1e2658f3e8e8b102400390b28e870a8439acded098237ba308d0fb0d5514ce2628c4084f712dc13d43f782f2059a0fac17b207612b41fb41b9837207d42c5434d869a06aa0fac4bf03ea1adc0fe82c1059a053c39a41f58d6e12d429989fd050a18440fa473f8d5e401439cd0f705d11cc61a181ab06ba0cb22bfc4d10afd1cbe19c907a8e5b12dc25a826703be0aac0b4425b84b60a340b3472b86c60d0a394c03521f11bbe1a4872f225105d6184814302e91a4614f80808cbb10441e446298c5219a2327c0150c2916fe2df8118825708740954635851a0a1427d461184ce1cb22dfc16b09f516a610f90528af30aac01242db860a05d20dcc4b703720ea432e848d05b60e8a2acc4c317e114de87281ce89230c14861434386861242247c13104da04b2246c48d091d136615184d88a6b12dc29a428b8b7e0a2a29ac3dd0cda0e8a299c0bf12c90a2e14585e487270cc40ab83928a630844298812e89b30a9409844d7892e12641e44493894612a41e4409390da1ed4049875c813f179428b4091813e1ee40488762813f027c04c874887b7031c3b043b3856203fa16dc3eb047b08f426484c318c508f663384c118d906e62c5823d0a6a12dc25f81b907b6124c16d82f90766135c1f68fd3074619b429b44d7892607340ff812f0266045c0ba86670dc613646328c012176319a1d9c6890d021abc36f82eb05d20ccc18084d905f61a4463242f9986a130c61e42db897e162c29a823d03720f6c1d982db07fa19b431a42db896e076c10785a90846124c1ee82f906660d343a083c905b50be625b81db07ba0f9c10785a9092613dc17c86b105d20c0417d865f09ad136626184d90ac231ba26bc3c909ae221c0d584d912c90be61ee84b703b6083c2d48423092619ac08c811702d604cc096853305f20b6c1e484a30c21136e61384c318590b6e44383a509b60b6c633857911150be617c83c310ea145c23483c88a67137428fcc670992318a249c493098631940f68bf08927156463741b9896e0fac2f782fd060206e432382e902ea1ac435681330d161b8c09781ff039a30ec2998c34837312dc6098be3180e147c0f486b10d5a1a2c37181cd0926158203dc1b900f5191e3778bf703ca30ea31ac3fd029a14de23083c8876712dc1d981db03fe1cac1a181fb0a6e0ff433683c88a6f0f2c1f383dd079206ac1d2894d123a252c01090a887b730542648c10847b18d4394858b07b612dc25f86470a6e17bc39c85370aee07b432781cd039e07fc1288299025e04c44fe8133030e045c0ba86690cca199c31f8fd70dc6022404585630ac20a0c2fe84d918ae309c11e803502da056a327c6890d021abc32782e90e62313a39ec1170e77138433347399862132c61c4737856617d239ac1a502591cb612d872d032205ea394c7290a6914de3918c550986313a26bc4a907020e141c183c9110a21d439a84d70a6d1cce0c1818102f51cc6262830516291cbe23e80d1070a0dc2396c25b02ca05e40bd472b896a217a394c4b7096a1fac224885f06fe0e9c24083708e47132c2678c6c8a6b162c32e85350e091c762608c5c8e1705ac12884fa8e0b317437cc4c118b11b9635886e18cd61a2c32645358dc212fc31885350dde1b9435886ad0cd61a2c37181170ac204cc26d812f114630d2372c6ef05d60ba4199830105fa0bec1e586910d920e52348c6610dbe045c08c8563026605ac2e9812d0c970f0c28b4535896e0ecc32586b10d5a19ac80186e30dca1a4429a8c008dcb12dc1ca83d70dca07b429385610bde136c633464b896e0ba418082fd07961be41ca86c90c76198432546f997e2130c37246ef83ce07b45f446e58bde2fe2370cc6b0982319236ec1e70c991b6661a84c118711aa65fa86a389822fc234dc6611fca1b7c08b82e909ca1582348c4b703ce07b45f483b317c119fe2658c5c8ce7427c2b1465d8caa194a32dc6690cb31a24326c64d022d195e35690030c09195626584c518c5194e62784c118a1193e3308fe5207e149a326c133222e0732323c64717d9192e0f68527011213740138b148c8f132c5fa463598a618ce2658c6a8c63304430fc4c1181d0f6e1ed8c0a8bdf08740ed45ed8da61ac41ca82f105d117762668bf48b87170c26684cb1835170e2e18c208bb3121c1b845c389a631422c5c5b50b1516de2668c5c8b6b13342638c628b3b162c2668c108b371184233832e8b1730842608c1e8aff131c633455d8afe158205bc0b7005d15660f68bf886f305ac2ce40e7888e0de407383308a7b11840d54535822e14ce26d85608a53131c62b45258d820c7228fd12105d10c5e18b83968a1f04740e643c784de0772185c30b0d010f161e384a10789140e2638c3489ff1b8c33344af84ae013a252c3cb092707fc2cd859484c705f41314491868e06aa247cbef076a317a246c3ad075e2fda23cc42708f1122e196847f83d60cc223cc333065d032627680c8836704240d9423d820e08f222ec2a30a1d0ffe01983fe833f11740cf447789fe04c2169c503026105362a883a682970534169814a85bf11ec16f437989de0de2238c26f01b9117e22f86e4856b13cc1974265856a122a127c24f04c9116e279816888af15440ef44238aa2077214bc471052d))) (q (q (ReplayFast.packedGroup 6 0x26962608ca69343130467e499f806a00cc60b499b898232524cbc4c11c21264e2608df8931f1154497498b875e0a722b4c309027a10242b48522930f13347ce4985899239524c1c343035610f4195497d84c205f40b1497989a234524bbc5cd1d5925ce2648dd28b5707a42d549718992383a4b7c4c91df925b635b802491bb0aa42fb4523800e148a2b6c00711b90b961ab9050849315cc2b6824905c910ee277843a92d7446c0ae475d8eba35c24b4c1e91be1259e2668d7292cb05ac362496186720ebc171495d89922e2a484c9091df9254e78084c91e05253e26084c31e0d25362608d4092970ebc20490fd0d612526335892e8417003c10549478982356a4a2c333056915be25b83f30b290ace159856e928313046df46cb8d96404249fc4c91b1524f62618d20926f362c2648d869263130c6ca492f875e214a495c4c71af12436261890c90df131c437491b84064292430c11b098e218248cc4c71d41245e2638cee922b080c8734913898632ba488cb3509922ce2487ce0f121b1324705490b8982373245ac8b51cb124262648ef8902f205c67e4907a246072a45cc8b91cb924166538903898232aa425c84b1d3524062608dec91ff22f477648fd9c0623e62608e0091ef13045dd434d9a121304682434b86960d3247ac8d50f9923c62638f7c91df05c40ad48ed971623a62608b8686b70d6c7f390ea91cf3a942608ea091cb19ac34586dc91c7131c74646b5876a32ea328c6b50ca123862648f8491bf001c18480b90286411246ec3090a45236e75584bd1d5d236663084bd18c9235e0a187dc91ab0ce486946358c6a1adc0f948d3831a057a3e2c6150f8923467b084bd1ec9233e1b48361035523361f888cb86d20bfa464c4cd118f131c7ce48c5828619a43ee48c3889a0c1a460ce4d0982394245fc4c11a1122f62608ef0917736a42608dac91731304732483f907e325218bc6af200a0c5c175488d911a373245bc8470f89184630882ea916b130473148b38c32214a197c44d065d22c61d68854915f36fc2608dc0915b384c2608e0891573d842608f6a9153131c738470382e21c0a452cdfb099a3692301c0b90c05228e26684c71f15227e774889d89823b9244dc4c71e9522660038b06912f210c74648939ce21304739420b8c2a082a442c893098e2212449c8931df122562608ed891271334718489186720b8a438c33910e1223e4058cce8883110476c488d89823742445c171110122162608e328883130476d443b8662110421d8730906b004c41a4881801a21fe0c6910890fb13346694879899a367a43ac4cd1dd121ce2668eda90e300d4171486f899a382a436c4cd1a2121ae019911090d321a426084c71c9121a67238849899a3e2a395c8491e950cc6198872b065d219e75684cd1c4d21960038b1490c732f42608cc090c334442668ca690bb2114720447f80e611fa42dc36500e616c242bc4c11cb9215622a88538da61ac439c4847875e1cfa04cc08901320e52420c8471082382a428ce27098238aa427c4c91be521361758479072d212e2608e9c909313047a748478982131c6d648458982131c721484389823a42420c4cd1b5120fe2608c988c43003422a41eb864207aa23fc62106ca11fa41ec3e10b4d20ee2628d0e90730ec41cb4837876a435241ac13b21c520ce2628d84905f13146a4482da0fa42023eac4c50fa920ae70484bd1c1920a612b815e904f361425e8d88820b04140838084904b396425e8e5c904705540e746d7a00a196a1dbc6d7076d20867cd84bd1f3d207e68784bd1a2520762628f8890373e2425e8f8c90333df42608f80902f13046804815899613147c54813898a3a6a408c3ad05e5203e1da869a901b3bdc25e8efa9017130466948098996201e2628ef890070ebc17988018c3217b23fec63b0d010bce17a82f30c910a4e14981668fe30ebc3f847fb875e0eb468d47f99fee073a3fac1e70cb51efe26287be8fe7079c0f28cc28fe30eb466147ed875e17b23f4c4c51d5d1f962628ea08fc3132c77847df889a0cc23eec1e5022d169e25b85a70b211f5626984cb1cb51f3e0f28fda8f9b05c4334867b0e051f2e33d815c841719ec10546e9884e1ba42b147c99e6612f479747c783ca12ba3e2c1e50cb51f0e0f290b08f8304c4120812c8f7f132c7dc47bb898232023dcc6d301c11ede10981308f6b12d4271c19909c626e23d9c19906f91ec609681310482053a3d7c4c517891eb626584c51e611eae1d78b228f53397c2608e668deb0c240a186f48f4f08940974741875e07943a047a59bde1e8e2668da28f43132c7d5479f83d202223cec4cf18911c6e345871a8a4f420c293479b974a13045d440bd817207b41d88143011202f4293401d803a02223ccc30509bd1e5e2628b968f2b0ebc1744417860a0eb420b4793898a3e3232bc305075e105e32b82e8818f105c063478f876a3e9a3c6c4c51ef909c613881668f17131463e4789898a35e23c3c4c519f91e162628b448f0713145d8477d892e128c1b5460383da0ed4044860305d51dee7ac877989823d523bbc00b002a2d0a3bac4cb098a3e723b9cf290ee31304796476f89963cb23b3c4c91f411d962658fae8ec73f7484c475f9e22130478a475d898235ca3adc3af0eb3050c00380b9061210242b4802e8eaf3da42608f768eab) (ReplayFast.packedGroup 6 0xb5408682cf094e043c1e481fd04122b9a3b0c95b05b20b3c0c284ad05aa043425884a7021e12f42d6814f06260f240fe801709ca2784573893b132208260f683b50ec2009c10444e585aa0b3c0fe810d021e0c244918943123e1f5c0f6888709ca08223f7ca390612249a3ebc3b5123e050c18487d70ab61fba4adc16b14e2288c01a8111021604343768a83084e0354128815d0cf63fa418f835106ae019c4ad4c13893e042c08684a701ae035413a844e95af0b5416c9028947f002456b4a29800a003c492495582ba2552363c6c712760c1454f4491801612422e2ca290216043416782c70dda17142a684308b8b127c085810d094e113c2e280d4945312b424f810b0962129c2a78551089e07e236dc0351fde0c6a349c6930b450a7e204829f215517ee24083f88bef06dc09882b102f50ab62a882a7055910de2f185e9086e11a45fb41b7825e06dc098414d8bee41e4241814c8bdf152c2f74579882211a40d5456985560a9416182c103fa07cc2a281de86eb0a442f2425f84be0dd2219c69f0db610ca1dec12d044d0ade51484cb147d09ee1de8b0084e308fc13885790bf5096e25a825b04f5024e1da8568812302440494267856e0dc20b4c4f304ce065c0b44bf78aa20e921c9c59b07252fbe1f7821f01692fa62a5821d0b311aee250844e8573115c15c842281531aec0544293852603525f0cbe11c6e38f41d88ca297c32f848638ca497c30ed41d78e5296870fec1fc841305f50ab615681de8a7715440ed438d871a14ea58ac54b03bd2c0e13781628e33189409c8719005d2c062a183a495ff02e4044439388220e4a57ec3ad0c912bee0c4818d1ca11ad61d686b4885f06d421743f787ee069a52ac3ad10990de6263837890cf0d943ef437989a613347058379099a219c27784eb14aa3dac7bb87c719e529561018a5510c1219e33784cd1ec611fc631466f8406004c33743798406004c08d8867099a0de45e241b38c0206ca28cc4bd0a31039e27780e695ef1d2c3a94845898a211257ac5490bdd09c627882708e63179c2b840d186920344183442f81ba0ac40d343318e62110c1984379827213cc1bc81d104a2116c0b3818702d610bc0934af3899a2c62337c0310c1a246c3378189024e044c1054af180b6109c1288aec95df109c06e4731866210f43984aed81da0372575c4cd1d5909b64dc81af1fc62b4c151826c8ed71504274876a89c713047ca44ab8956138a574c4c10986399a571cae31cbd2b962ef85c695a7066425587b715a52b8e2648e5a95c3131c6134adf89963e523dac4ab0f692b768748064859309441648fda8e170eb43854ad79fba42e21bcc1390d061a043378661024e0de485c470b89e61c2a48dc01312352b563708852894b0eb40f38561072a12940e64ad3835e06640ce84fc8e17079c385884d8da61ac44264acd899a36ca564c5df204d2b1e1e986488a3313c42ef817f0a312b1626784c51d611b5e36b80e095873d442648f4e865f13bc19747df89de1f7a55dd0e11ee91a562648aba84b31a5412c4ac18c2a1f320cec223033a04c223ac42d08e9164e09885930b2a120c39b447588ea43aa38dc4cb1d79161e29f90168b07161c2c1871b03a12af67ba8abb89823d9a377c6ef060d2ae626684d11ee92ac62658f968a2b13b428a4aaf89923742556c4c11df529260198a48853b0eb414e4aab93aa3c22553c4c91a9919f62f5867c8e371c6c2dd4aa5801a2a8e019861495433e842608fac952313445484a9b83ca24bc335868b0a1f143c3ee4a91899a3862544ca891c2914560bf83490a292a262648e12950f13046c54a85932e386a540ce190982383a53dc4c91d6529de0c68031100929d60068033146529ce6e184c91b8123961d688e510a529be2688a6d898e13347dd40a7800e02e40534a6b9f6e13247da4a69979213245e24a65801a186249ec4c11279298649b8931898224c21edc3db127129760f286e093ef27dc2668a4094b313b43ff4a5583ca0734345892e87b7023405c83da94a313347de4a4d899a3ed2524c619125d29160f3870a922b004c48a4a43932637ea51ece690982398251dc4c11cb1286612b88d2853b286414e4a37875a214a519c42d144f186482686c12129269626689a48e730eb439c4a21806a095c873452d8a5a16ea50fc035063d1b2e007825700621b2a50dc42d025300cc094498b875e262c50cc42d06a2424250bc36505a1279e4f38ef0942b39cc2648e7494233ba42648eea941f13342688f949407280c503c4cd09a23aea501ce2b099238b2500c9ff136b13244da49ff9d7627e62618eac928b0ebc1cb894505d527d64f984d1099a3eb24f9c9851ca11d9e3b390d91f591c2e335868b02321c2c0e7476789821d9a4f8c4c11f4527be4f489eb898224224f4cf0709863be24f3c4c91de9278e2608eec93bb07940d789b9026607fc39dc73b0fb9276e2668b8a91ab1f0c46a866893b3335c2648cd293af132478649d589823bfa4e8c9d11989274e2608f7c93a3132466049cf899a33024e6c4c11c99272e1b282fe9393132464049c789923af24e2c4c11cbd270675d89b589823ac247ac03511e926ce08d8867898e219a105c031041526be2608f8c92e313044b84945884e25124d6d0f11c3126ae1b2898a9353130471849a787ae4132489c913194d)) (q (ReplayFast.packedGroup 6 0x99a121c0170bed089e00b83308413005c1a541f7802e260a0f5c01703d507d600b848a83c7005c46741ab802e10ea073c01701cd05ee00b834282c3005c399415b802e1172079c01701e5044600b84fc821f005c2d8410d802e0b4a085c01708ed032600b80c8804b005c01240bf802e07da05dc01703c5028e00b81aa8137005c0bd4095802e0bfc23e819b074614d429e4091843e2c52043c0f91fd601f605880578486032a029c4e92045013630c86b305ed00a601480a280430fac8894017802e014c085810d01ae00841908053110e0ccc25684b100fa015c18990c305f61b1a00dc0b9218218f40424017802e00843764017802e155402983330dda109c00d809b0c3214943eb401b8216043425380530dda035412880170aaa221c15f8427095a0f2419980870b8a013405f83fd03b60f2c0ff80912152249c49a801b1fd9024625684a7002e15541e4810b021a014c37680d5110e0afc026904b04a2109c19982d5059e0b6416389a312fe26247f686bd0d821c5c30d85bb02be14ac4cc404d8216043406a8251084e021c2188209009a247c4ba800700fd013604384ad012a0ed40f483da802f12c402986ed002e042c08680d504a2044444380210666021c24f80bb126a28bc003804d2186201454a8301030e024205dc6ed0042109c0298333063a1bb400b810b021a0354128802100350246032906480371b0430d86a7010e044408590ed0c1e249c56e8056802f005c25384b100a60d3c2598c130a260b5416781f3010e006c08582c7021e150c2a4839d133a27b4533822b03ca024200bc4a70962014c443834f095a0b5416c84bd0626053c2d68ae70792139400b4083885a020a04dc0870222042c009800700ae1274492405780ae021a037c6a72215014e029832f00dd01ce1ea8015209901be029806f021604341408c1280e312f45644057800e003448e405380ae1c3c038810b021a014c03884b300df0444086892280a712cc05d80d7084e292c51a80870036127c16a82cf05b20b1c2fa8a4100a6291c4fb821d17d207d403991270261015e387809b02a2021c088810d008a1bb40b58057004201bc039891d22362552037c6ed0042021c41b893300de1f2a04dc087001a00c43878111021a0114047c16b222901c6085810d0e1a056c085810d00e21bb401080d5011e02ec0438a530222042c48a8a05093a257c00686150d121d340e8408f82b6221c3768021084e021c088810b011e026c4c080e10da61864009800d13f612744ac409b895a129c1e08095132213044cc4095810e042c08780e1075e1b4c345861903a2025404d874e811f1bb401080870222043452b804502d6277c49c892d131901c6085810d00e2008406b407182b6221c047833900e20444086804502fe05ac4f28a5f21022652038c15b00e2021c088810d03fe01140bf816114be080c509408f80e2023c113874d83fe0586088810d008a058456b42278222042c047849d010e1d3400690e7044d1d36088810b093a04344ac81d10d123fa43b0831c844f021c3a6895914ca1b02047c01b05aa0b1c113808f010e27ec3a680131fdd1d363b4831c811f021c085810f011e1da418e86c10c32025404d874c8ed3042c0868760811f021c085810f03a21ef43b48689011e1852496c0070f9d229e1d48610906f193c3e54835a24640ba324c0110c29135625e8512857f0b5416781fc81f7009c17440bb88921bb204ec5470b29021e00d82d5059e0b6416389c3098203ea037c01b210a26da011c023010d00b616f802c80ab0ebc324401b80aa12cc00d405580de296c2608a6280371bb4088810b05b20b1c41a84d500aa20d426a80bb02162fbc00d809c8177042c08780bb106a135445382bf001e002448e42bf906a13544538835057e20dc2688ad8914f00842138a0b12a228a4826483580de293c03784318042109c088810b021a0b3c16380d5041209dc52b844d1302015c52983af008a0ccc308404d895a12c41768311009901be41a806f0036042c08788a7015e0894218439d821604341ce80d6914f01bc0e382d502160b1c08788a7016120d6037810b021e02c41f788349247015c022473b83ca1cea490d0e52145229e05783ef045120d626584cf15f1142609c8fde85b70eb416d407fa1ca3fca037c50905da20d4284807f00dd221e53c84c1150520de2138021209920d6256849f0216043c88247ef89d21ffa284c5090216043c05780b1079607fc085810d01aa229c06b4761884e035a284ca990ec2142215fc10b021e0afa3ebcabf131220dc53847618216043c1f980b08a132b642618aca88632aa42618a9e85bf189c30642bf843e02ba104c10b021a0b3c16382810861056e085810d059e0b1c21840bf893e129c139844e80af0b6416785c50ec2256c0c2816b095a12c42538313002e1b1c3f782090612248c49a891f006a015c0f081ed03ca250c496850903b60f0400d8921106a249410e82fd05be1bb202bc0350222042c08c86690cca3fa47eb815d02b609440c382bf00ca109c05f831f00ae3f6a104c6c705aa0b640a7816b059e0b1c4f08ab51276264401a820912d604644438669075e42143eb496b932205ac25684a703c207942848a5b078240dc00d825112d626fa443c119003e19a23ebc0fb00362b2a284c5090ae508264c889e1095a) (ReplayFast.packedGroup 6 0x237420584b502ce236423f88d1123a203447788270f92207c32b857910412476345866b1056145440f416782ce2456002840b978e12f45e14167905619ac0b3816b0232115446d872d101a079440f416788aa236c41584b502ce0944396880d0816207a477c21b05a5237626988248e5b12dc25a872d055d234e30786190d4e233e3589118850b0a140ed488786ae06348094881896e12d486e43bf843a0b4e0db84b7077e0b4a1ddc20f01350d9e1b380a2873f0eec1ef839e818b092c06248658cd218fc57f45f98bf2004c44045f98bf22fec0048b048bf3003c0068886858b2194600424b849617e2115c1310f821ec4162822a919714d43d848a7800a1962443c00516792206006800716111ba625b84b50dd20e5a41bc033105300143e242c38586053a270c4c91d6100e60f287c30072199c0ff84e0827704ec7ee87dc8ff307943fc87dc8ffb1c5c12b83728cb3000c30a86610cb11fee2608d688fef130c7a047db9e72132479e440b83ca102a3ebc4cd1ad1149e29388388f97130479147bda10e126a3b4c49b214e19a23b0d097205d1d3e2668e808133003401884550c264294369863d01311d36860863d15fd1cde2668f308e671c646f045f18be217d238cc4c11bb91c5e01a8828850b0a140ef44b3844a02d224dc143022d0c4624d8310846700d425940c184660302339c031110100ae003802a883f15543394415883e1052389c0090e3112161d884848ab700d44774245848a40aa292c54d0ab5106620c852485171194145470f806a40520ddc1bb025900ae05c802a8483053c0a582410261129e0f484a68e1b104c1c580a28d870f8405142a385462c62339c6ed07620ed47634639880a3b746648dc8894f079470b4483898a3eea228c189031a396a12cc2590d31101620281e503ce33d2202c969191d0a8e09c8c208453120c46e41d383a6437c1518228871b10141c684a6848f1144123456b827a2e5c09d8b608a7b19cc0e744578e263fca1c8c5510d82186c35c866102e2422a15dcaf5043a115a157c26f227214f40b342a9843e152c04882a90975088e30c86b30d820e442f642138446084c04d41ef83de07c404d414d88964494379827320a615ac2e582af0576053227cc0311431127e35790050e7112562a483a6890b13e4820417d929a34fa0b2c2cb02fa0592208c44910be0cac25c836306ba0e941d382a7082211ac051435b806223ba177c35b02e20ce40a382ef0c7111661588484871b04e40a18ca68387070c1c6413d969e377409e8da0880b2ccc24f8b2287730ddc22c83b8867f116420284950d860cfa256c41d095a2da220ec13902762f12200c41d08023a9a376cccd19aa0eb466346c79926342c0f38ccc8a0f11b428385e68d6f154410d845703b51ad632087008b2b08942ca82d701651a862a084e915c9182e2a485988a7714ec22bc28508ad099e1b1835d04cd0a1614284d9036e1adc04d45fb843a414a1c0c3810716019a00cc3510031159e25b85950ace076a1d9c2fd0bf60bea17bc48900c60eca16fc30500160bdc18f83cb084e0ba41d483a080570b7c015410788ce028a081c619146d01861c28060814b041c081801507aa183432180a487cb13045df40cb89962de2057c0af07ca032a2fbc9c71d81178e62284c1188117162608e7c8b83133c754451d806614721c8c2f707220c7a2ccc3eb08fb0e9c230c3a305fe066c23e84610cda028a154c4b905fe166424382a90b8116f61f9821f0b2a0b5c2ba45bb8b7a40c22d9ca7b1d6d14560f2864c89f70c04291445b839a1ff457f43c38062234a012c1dd004a077a0eac18f0a2a0f0c894407b8a920e941d1843507be028a030c06100f5009611f845b09f6174401241d383a6075486f42a781ae0a9c06d42698746109c453426188961b1413a803d01b505960b3816504d209842cd45b187e60894059824f0b2916b618481430fed168609d81168b1b11342c64579896e11242bc83a68b37064404d4579896e12d422482bf0749025625b8095074d156e22383a48177077c0eb84b90176059a29ec1dd01e20092138c54f20a609c41e344158952105417e83708a6b0b0416681a48a5b11f41b7431986ae00cc18c42958bc60a542d9452b840a4292193c41301450a0e14183268773101417083b888ef3c6c12b8e768623232c1884407880e11da153c2a701fd14962338387014514062a483e9074d13f660e8afb1c4913960ab83ed06ca0d8c1d0859b04cd12ce21682570b4a0e5c3668fd70e2a14b40af44b19cca079c71944ad9cb6050c6d644a7990e04f464a449f82762c92222c4450b9d122e8678e3e88ef156c11b85a088bb05c4280443b8fb6046214dc29b1bb638141da8c9288631334766441d8d6a39ec1d88cb488031fc474143fd87fa07940f68efa87fb344c0f38cce87b7338c3fd8d06878306d40d043b7827204ec5ba439d8d86182a123c473072210041db86a08163091c0624057816202d420e8056872703e4058434b844a0fcc04e434384de077a149c2610525027617e81310472126420f809d0e6e165a198c1790322058a190c2d9169a2d6c0f48b2285b30b645c681ed16510b660f381e5166d0b560ff902e85a7077c0ed84d9050a026a167c4b71fa60fb404a4017802e25b2163c0170af10afe00b839284e3005c1384267802e))))) (q (q (q (ReplayFast.packedGroup 6 0xf8c0d18539008200ec01f81c501b602fc06180b3042a29ba2c6c11b098e170c2c688d11ec1257e02189b290430b9c1758301075210922c6cb1110422e9a021c32f0b1a010c362495b89822d524accd4706f239b24aac4c7178925463b5829a929b131c1ad8ef692870ebc48a884c8593185434481e705923fca49dc4c70e6d1a4e26684d11e81188e0b88a3e8bbf06241ad40ef8cd21a2407745938bbe07f212cc52104b20f9c1ee834084db131c78842598a4a14842a6844709de0c3c1f3869308d2173c31185c6849b09e412c422b849a164a110c199045504460d7826d137206641088221022104ae099812a923f095c48f493983da1d3249ac007144d24ce27a84ba925b1534230451986661462111c3050445249e0028033144d229e0f388a6924b10b418c49239546196a48fc0070ce9247612b8675806a2884303d12310090326064826c850f12740cc81af037e1ec2064c4ed0332181c14380c883c700d43e6407987ce0f7405181e3032a01e4034452383ce148c32d41cb84ae19d40ff81cb0d021a143308fd70e2f045c37e87168ceb04bc0988133030e045c33a87168d7f1afc50f49158cd61a2c07748f380121422477c18b006a20c246dc1e7075a40222b3c3af08e90aa60f281cc843f0fcc10f8567055112d61d684b491b3047c092873c823b3f7c08e90a491a305c40c4835b0cea42e238fc0110e3d108e244819b06dd0e460b8803506720e44211831d0752109c5fb480190020bf2467c00f1545228601a88d2816f02cc09980b6905700144c7482784ae00c403f43bf877e1b42412c54b043a0a12411d0a70f9920860b8820a849f0fcc12782a8903f07941d78a8a85a70c141694811a1661022406c30505d120060f182fa8fc71544230c3ed08c23f4a3e4c13904061cf23c7c3b508b50dfe01a870f21264132083c37f020d0a0e82f906b050514de12b8536864f11ec1934763806a146a0f1c3dd03c5040608086128833106417d42bf8a920e9415f849484d31524134471f80660d5402646c3806a057a233c35b0cea42621b3c6c310bd01ee2a4807b087e0e921afc35f06cd1046224885f06563f5420840b58aa211f203ec07d0169118e231846707411c4e6788cf90baa33d2373c3a70742150c26b46c389720e9234fcf771ed617547b9441186ca1042349d0dd045243421f8c3f10d85188e1f582288bb71b04467426987d609a418745a3876207a430b459b8daa13c4149859a8ad700340038b0a827b15ac09e85a3028638e21a2c4c718810d061a283410145172e5cb84c317390f6e1ed85cb1e560ec479d45cb875e1e3a2d1c1390279161609c81168b0700d43b1456389da12aa2afc42d04ae160c12b842d11d616143f1442385d6228435581e11fae428421144b59022200222fc45f20d6417a210c421062510de1d7843a849f087c127440b875a0f5c83842d3875a2b1a167c351030e23ca127c575049e15ba15ec4c5005109f62a781df0c46172a12fc4370522097a12dc273046f0cbc226803f01b508d6335868b0c32208c08c41db83ce12ba04ac3eb0129059e2b08299046a1a4a085c10b066a1a9434f861d0e3e059c2d182bd046e176c2b141678ac2157c13e85da821717f42ff855e8053059c40d82cf11b200a4468801106aa00cc3e487130c32042c410815384460b842f6410b82ce206c16788d9005223441aa80110f9200cc30c86b10d821acc16f840a80530b3c46c8915096a076c412802911b6042c0cb819102a6203412d83bb05a5054e40f882b0f92059c40d82cf11b200cc30c840b02a62472014c40b123a059c40d82cf11b200cc41587c90052203430c881f02a724bc0f2882100da2492014c0290816076c41288ef104e207c0b3881b123a0b3c46c803310561f2425b806d0dce2012014c40b03b620940b3881b059e23640198187026204b40ff813302a620344778827103e02e486080030c8a1894014415383b620940c3812d026604c40ff816710360b3c46c803310561854334868902a604520edc1db081524760b3881b059e236401987c9221a102a389c16710360b3c1ff88d88a4700cc32442cf8a460b3c412881f0816059c40d87b511b600d43e4849111a2247483d8007104d148e1678825103e1c4c34486691056247c205892311a2002c3e48305059e209440f816710361ed446d8035105612dc477882700da000c84686250226148a491c2cf104a207c205816710361ed446d803510561f2425b891d104e001c001862500da079440682d3211a07fc08990a921ea148a036c00706663f6c3a6801b02d60b8406f802b00da011248ec7130d1219a41678825124620aa389c40b02ce206c16788250f6a236c01a882b0f92207c842882711de20340f28615003e002c1d7891d11a10b3e167800908150b3e20584d311a2076e0ed88db103e20ac09c87c9059e2084396880d063f25243ee42cf905604e404a82cf0796209c396880d0fba080c3318643014d076e26988d110561f240b3881b027200d425b89270da61b0440f8613000641ec32286610e26045c3ee830105c2078440682fd05f6076c1e5835103fe0c7c0538427104e3f4c1ca8820924f059c40d80350c3124961678826924723bc48fc5151019059e3e481670af2208446e881e923b0b3c41048dd896a0ebc4264167896a059c46c847f11a2) (q (ReplayFast.packedGroup 6 0x2d4162825d07d62b8a04fc4530a6a06940da809e88a704b412082cd037a027a13fc27f08a10c4e23282c717ed09fe18984a308a604b412081bd059a09fa229c313094614d40d281b504ff179413f4421963a42a45fc437597fe2fac8548b0e84bb182c29d81ff016a0f2c35b803504ba13246c58d1521522f2212ecd8708422f12122c21708a20c4c2518387071209740ee837504fe005c122812c84bb083c12e815b0bca145c0de81b50259114625f8932858b10c41624433830e3fc43b0443187da0bfc18a83ed033614b4373836e881b429c34443b7801a2262162c3b7081a0b143058431047a003449f4431923a10be2648fc0883f13246cd42c59b0e107c00682c4883f24747de440d876e00d469f8c1f1cc21144006883084f710e413d43f7955e374a1dbcef90c1625ba126c24d161a003459f424d800a001c5fe4147892e03ac21c82a6801f134c00784c707ee0edc2a6844b224a0ea41308e8d197a3f4c0f28d490406116c5ba400f89a6003c26380411e96051c7be854d0b32283a007c4d3098e051c126800f00122eec2a6844b1fa62e92007c24d006a131c1fb8147001e10342a6844b22263f4c1f78ab8881b3d5468281e50a560e4c7d0424d806a131c206824d0026134420f424d87ee131c01a840d006a10bc59986130c8a000c31d91250752444c1e581e50a56022c126841e885f444c1e584cd09a2107c1018421a152344220fcd710042362a206c4c707ee051c6bf87411a090fde26984c7028e0fdc7768ed90c1616321fbc25f028e261a1dbc4cd118e051e2638737098e051c337811d10d90b5e3b58d0e84db07941d78174828f09b426383b705ae051c0098e711d9200d437480031fca184c8018ccf0e7243e477d876b1ded0ede16b814700823b147728b830eb6332a16bc147098e0b5c37981e1076e00d42668013083a3f7a1dbce7d197a0edc5ba83af10ca045a16bc0411091051e269814704db09c40d1424f898e170a0a3c14704da1a4c0a3c24f001e010416b8147115221d401a88730726355c4a58b3e87270fcc19d8345833610841c94147875e0fdc1a2840d043e131c01a8b45001223cc0a381ed1b0a1fbc6c4440d8b52259a1a2c041068a087c4954345808216a46b742d78b42281c16b84d1098e00d45e488f303c21bca136c43104da087c3eb424f90fa0d1412743f7898e3a3410f8d48868b151c2638cef0b7a31f2127c4c712f1087e10f824e85af0104507413b82763b32140c4d3122d09f6376841f075e3bca09ac1351de1093606f820322020a02114c4d311c5082e59881e511b2030a08ec11f023904ee2648ed081cb00d430c86131fb6435430a86b10c7a05bc19b83350cd20ba4044808b081a0394328813a840b0c5c33441cda1060e620c5c5c70452173a0bbc301087504de0f38456826b0ebc66941138272149a007c4d3001e0d14007811b026a044c0048137162624b42fc413780122c42089c113008205dc00785290bba030e01a80c2826b01040bb800f026a14a208fc125023e1cea089c00f02260d1409b8ae104c216da09bc177026b04d40048af2826b131c5f8811d875e079406183170cd21a24287411387ee003e020811d02260c34269800f09a2131c44d8f8f00423df2007c031001e186426684d31e9e24bc680411d808205dc08e8135026e13c401988cf031603bc5954137823a1d3a09ace7909e21b140b58cdd210207fc10182051ac63c942a3827d097615d416b856e823b01040bb81350066003c08e81e5139e131c0c58b32826b04d409b84c704c23df209bc137197104d62d784c715662adc09a8cfc826f16bc5168a31026a3a6426984d11d12008474f413583ca0ebc10086690d121f7408c8137026a0732100c6af200a0bac174839504160e5a0e6c1cd039e08041264403922a0ebc36986b101c20e5417582e9041711cc229840306ee10ca089c177031200c400788cf04162014338811d02260724093427d89a63c3a0c5c6c502d628fa0bbc6a102ee140c26386a102ee0104772800f0236062c73880331df210bc1ab84272029062e467850882ef05dc26380410de607841388c57184e318413e818b18c505de02082710de6078426381770bbe062413e8a4c8bbf09c44d941779f123a6c0bb85de8dd3134c76c46a1834616d412f84c7130e1bcc0f084c704e609c42a784e909ee29bc0488aeb099a361c31084bb0e6e1b4c3808029075a1ba2085c337021510be13a86d5085e1b122adc14504521a8213ec55b02ef05c40bb425fa226112c0a686f320a609cc13e823f03fa178412f47bb83ca1f222c8c4cd12a9106e20d85908e83079448d466f8082228a2e1c4d11b151686263858d89a23bf229ccfb50b9a3eea19fc377067d14260c4867b12990fde0208528861b131c78f4215903612ea09dc5090b420c32061c1e50239010607388c910de134c3ef804106ca09b4197844d01861f7c1b2825b10e60de44b340c3807e4122020c8c304b60104061813b08620d14105866f02e2359a09dc25b065e0ccc09d813903460de43a081c58f7631f20d1c11b110904ee08d85f913b60de45828b21168a00c409d40c38236068c061874e83470cbc1a3844d118613bc13a86d500a20fda061c04104b60cbc22687df008625641b1803f054d010608d814b12be010c197844d11861f7c08d858d0356) (ReplayFast.packedGroup 6 0xab404a80b507ce0f742a88021050a085c107807904be11441048161048a0bec400836101d60c4c02281c30a2d0dbe7588cc516f6353475f8dc305730ed43ac424980be3cd4263805f012a154471f80b506460a141e581ff057101e604a807904e202d40ee824885733a147928035057101e602f841100f229b415642b986de35aa156ce2d1c7e397c7258db1195e350c5b5803511bd09262a8826f057203c4156824880bf134404a805f07220776010815b833206bc3d881bd1605017e26883230a520e4404a855100420a1410b820f016a0f9c1ee807908a2091417d880106c207ec21c8bf708d605840fc805f008901e604a855100420a1410b820f016a09ec03c815b03de0772294c25f0129149626489f88a4338ec20fc4c11c710256537841f0042025411087a8883f29bc010809504420e46264841e87070e0c0f283908a13444c225912501b611ac32e439f801223ba04ac095073e29bc20fcae91cb50e7e04a839e882309ec0108449082220044bd8b00812b0c8c04a89e9012a27fc2908f951b2a3d047dd8035083e3f2428483b51a41142601a874517ad107e7a0854317ae001c20f88d30ed61422290c09501ea02544ff852109863e2c7de891f178914864ff852109863e2c7dc8e0b006a1fd48428bc48a431dac194c4c3083225dc7da4095812a0ca228fc0cf008911a61da8938812b27ac4da84c9012a0c8c28f846389823f02191c02108fe12e41914095936a132488983dd224a112c04a854d09823cd4234846287430e845ae451f89823e3c48e80071791144e036907a88df42140f144639c1e3e3c47a8fb6874323d45e8439f899a13244e240f581ea36521c3c7f71e610d7626484c11e69028e2608f36804300841cf80a284cf132407ac4c31b0d028e01084490822028c07a846304ce0e82051c021082211241ee83e7054e11bc051835d070e0bea287d1130896156a281c4c91d3d135612b9085100a1a2441a402189aa008430584e389c63e3a27fc4c714a113d65438d9489cb365c2608d8c89b713fc04044d580421066264841888fb130c7de44619f2a10662618f8a873f118425c8449073d0c8e2bc8411089211f425d83a507ce0c8c20c4447899213047c74329926224fa12ccf9909923e4a0c5cf2309923c9204ac44709de153425d80950a4214941f3818b0aca0b1c12c835d065111a63b584e9079211a40c542c3836e04bc16191268947130c6bc445793923212210c4c11a650ede2668b48872307a46d74383990e079c65643758ff635921b7cb9d215233a2162c9a91c6509fe2618d1684bb130c5e541a58a1e128a010c60b0041027e4a38d56804329bc04f80210c161f8c12e876b034a24c404f845704ba1dac0d280210aa21354305828503fe02d41e5827f058a00d426d42c58842156485484c9163109fe2a8828503fe02d41e5860b04fd0976010825f08ae008430580b50aa20a14056820f0fc60c540d2824909ea0b1412e84c31ad634dc1c88d90858b008422b80b50aa20a14056860b041e09240d281ff079609fc1628421006a30b2162c0210aa2115c30580b507960a140ff81a5015a083c124827f06de00d4162436f8042154422b860b0fc602d41e5828503fe0694056820f049209fc1ba836f076e234a1b7cbf321522c5a13fc03304fd027e04f825f0041027e272845700420c5404f427f898613045eb90a91a41027e05a8551050a02b4305820f0492085c1f383dd013e09fc17d409f86de43cc32f8383013d13960108457016a154414280ad041e182c18a824908a110c616688ca84d3050c2b6420783da05d2010c4310042115c218820704d208f21dbc007076e15ac47a8b0e84d309a43b5892d0a9a1394006893089cb00cc26084c3083f3d044698fc484d3253c11e892d12622a94272420788ae10c4103823d0ed624b42a68261083e37746b28f311e5e09a473e441f806629ac281841f11a5081e48484570862081c11e4503806623d4469800d1a65081e49682068863182c11e8503000a10c4288c4c309822f5a218c00d086224da281c503034a143e26087f68a07115c0d28503129e00cc2a188d30982130c284c509123a3f2a284c5431f8a12f42898eba8a07253c55184e58982130c70c87f51f91138628882e688af115c010846595d22b8a22bc60b15d20692229c3b515fd1056002882687d707b4407431189320c421cfc4e520850c4e24b8312819313b4064431989321052187c549073d074e11f81d284d300c4445423996d213245b54207806608e46998e0f1c1a32540068207124108e61fe82391b12229c5a24239801a19620d2c43104d2069422982391aae30d477c8319084e13241878efc847308e41f58457121e24dc28f85430aaa00cc006860f0006184c35386611fca3fc423284a39e6a13247984465a232193401481e5097632f42768d0e88af243c49b851f001a2a8c1fe865a84730c540cdc2ff03360dbc24c823888a7307c69f8e5b06321324213830f1cbd107e613800d1a910e6e4eb8f08855f107c6cb4269834a0e6c7138c1f04de396c1348e3885570d0c15782ab227109a6134833913fa3962134c03304d2132472f439b8a76083c05a80ad0c16114c124c55104de0f1c396847101aa144c1cd8297051e09240fe445389c23ab2162c4c91851097625d872d036b2a9c6a541a5858a))) (q (q (ReplayFast.packedGroup 6 0x95c6f5842d110e302c01a822b1be60d7c167867c818f031c1508901121625044cb8719098238046078c9509f2186c497438985421e92063c9930542139c280836505fe0f2c17d830107120c9c06343899b96322c02a8dc6818f0d9417f82fb06020f2c283899b04ae0d9417f83cb05f60c0428180c70712015447c438986ca0bfc17d84130fa2377c5a780b90992379446681f702f60e041c4832b1bba034c297876c8a0f32246de80551b6d140e6968d3100aa31ca193c0f904ee0e0421e83268a030a8448044e79bea381c6f389ab193d0fbe2668d9c836306c431b42dd88920c1a02bc3ef05ba03e402b44d188920afa23dc4490fd6055c1b884810dcd10ce279913901ee09bc0b4821b002e075a214c4990902122403e411189e6044216fc47b089e12841fa42a58d661b0435882de85132bb402d427781f226c48248289006e09dc1528064880f15241f78594875714040bd40b789d61ffa026c00b0c1a013431383cb044a02dc3d3437d87de12521b7c21b01f23fac298911e86bf095c2f586be845714fc1be82250f4e06541154341844a3faa18fc67b04ae057c219861285c30ec42d5428b84de27f20bfc17f13f907166d08795190d05fe8948349031e0c1c0bf828b0c9506ce275835f06820cb2092c35f065500b60f28922803b049421c80c900320074019852103660b8465381e5075e24bc3208afe803b006409280c9005a0714482892f0c8207941d7801d063d0b861368902838b008430c8a2720f6214c497842d06722f84654876b196106ce2c5839302f900b61248019824a10e406481c7005a00cc01a81b3116e239400c8d1317e232f429f8a5915a606640d787b5050e343c27887c10f6225f468b81bd037e0cc40f98475019a0ea402285070ae500662608cc117ea158c5698199035e346427887b1213a0ce469181bf0d5610b400c8068836700b401a80330213178c08484c119c2277473e410999ca2774740402d88720d2c092857701920dbc45b802d000e0712016c8e5116e185430c8a2720f619a434486eb10a610b4214842b06720b8432683ab05ae050c260802d021206cc27385ff080e187435242d79a260b5c68b43759a3e348c3b58d1886df10e41a5812506ea185433486890c9a07941b78ce086eb001c1ba41258192049426084d089b30b640e744d184a62da2092cb97024a2d92261ca5d0da5122e10680ee88b3136413b44518762157485e44398396032426684d10872047469044398d26072a12ec25d17bd0fb6216892687cf00cc886432384ae10b42f5887721261afa0e5c1cb08c9007e0f283af062e007a0e5c3e70192071c0e581a5116e239411e84110066001483d8a27067210b41f6893d064510462888a6887cf0f9c0648411091610e401a8e2704da328221cc3e70822122c064891303ca0ebc18f892f0c82007430c44118192069447288b7082223d449e8d151a1e344c264855f0ed6348a208c0c9034a22dc4e843ed9a5234743b58d2487cf032411c85cb116e2442129cb9b116e2cd2092c8b71665032606481250042032447c420d800a2a8a064c0211192008406488c0841700f422c80d482c313c425540c984160084064841118b1032608281c7019211440b0420b87ca04140e38021041610e4794420b820a071c01084390ee1072e110816d835e06643d881bf01f21272082c02111fa04141f384c3041600d4010816d11e613341f6416d806a05b40108ca503ca38dc08c90d70cd2095c00f8e5702df1dac5f0416d804200d471b8ca503ca072c69e816d000a3074010839313e905b60b7816d0042283450480350c263f7c8528ff10282073c1298e5120b61324347820c898704141f3820b006a008426181e511e638dc46a8e4e898732943118d06841700841058b6287cf00840828e2500422462127c02119be23d4683422f806a14741ab818d15e20f0a0e5c0070a2504161f283e7006a0084281824f020a3ca468281e51052072c62c8fa30ed61d9c7cf839308d235fa082c143006a046c010852903ca20a446b882d0e761ef43348667098605b40b781ff0c7e3fc40db812f020a073c0a78253045e0834346869915b6258c1c989ba8a53008445f4503804223d43b9424f80423cac7cd84c1049d114622883e50042140c19c852903ca27742d68c588a5300841a6450398b62774683445187ca10e6019800510521144397843888a300cc4148033004234242648d0d14b21b1c3b48d0488730084683441180421c721f2c02107ca2eea1f6c1e51a110f9601083e487cf008447343dd916e205a1c8c3af193903963f880e486df19a434484c10a2a33921b6c6e10e010d1648a892e86471324688406780420db417f806701fa2d0a092c0211c05048e09281230d0d0c4e2608f1e85cb130c67e42b98f963c7a156c0211f0200844e9425f804223fa127c0211c063e9447a8ea4849324ec29042458042232210bc02113cd07760518f4282c300843b940e58fe62b5205ac90d1501025619c82e480bf140c74e402180be0fb4010834505f9024e09c87dc80f33b342608ec880bf182c537809500f2017c0ee87a880f301e402f82ed049202d41b7809301ca0c8c5dc8f8f1afa3e6415c8d0281cb093c01a80e5098e34542348fbe81cb004c59c8bdb03da0ed407240939c1e34dc64e8b5d0126387205ac32300be) (ReplayFast.packedGroup 6 0x38c01783030e6a02bc57b8825010a04c409781870266025c0cf8441046707943fe419f806a3b846ba81e51e360ebc3a68bac812f3d4c76a81e504ae0c2c0e74085904a07fc0cf8035063610b41bb808501c21b4c801868b21820aa45c04085885a3b0c78a81e50f8e095c48e82a911d608cc3448685012e0ec431f8715010a0a0c2dc43779aa235cc11983af1ac10c6e7708d7503ca42940038bac833f2a5c76a8d6f03ca0aa434486810c7e1abc80286611e1e0ebc40f811905d60ba404583cf06ee067c23980e086070eec017c02f0fca038c18180af104a00bc150882f07aa204c38d84cb22a633042618e72860700bc562422b899e3aea017c303005e038c3bb878d045620943b2891d0fc10c0e01780af04550bd64708f80805f038c150802f104a02bc181803508b20bd2181c303098a1022181c3031aa50bd601a84e5085a0c6c17a8035123a0fd480a431b885a41341f7851a805f038c017807d006a0c6c22cc073085a132c210c4c51f79102678f8cfd0cae2ec203ec41915bd00be1b780f901c600bc03e89b101ae03a422c431b89960c6a181cd63060631ea1fac3531ab50fbe1a9800b168d0f662658d9687a3132c2628eac877b0cdc1ddc69515750ede2628f2e87231f1c7b540e381c620941c88abb104a1a521cfc17109b641021c8c0e3070f209419bc4cb099e120a115c4cb04550c6e2678d9481c7038c18d8def1ec63b6c7bb8e9119e6095c0f281cf0d02198446b8ba88637038c150839109d60e1c05787ff0eea201c1838427066e0c6c672438781c6201c3b382a101c60e1c1818af687230a840718219100e0b7c1818748866f079437086d3073220e41ea8d9286372cd464084171a3d0c0e0f286e10fd90b7e7a18ce51d021f1c79c422b899e3eb210ccd091de23a947d287c71f5d038e01180e30996070427583070ffe109c3bc84c11ed23a3476c8f111eca095c46d41ef9cee3c6c2578f1281c7008c265821903de0c1c21380e309923d72071c4c91d2a3b7c7bd8cf704ae038a10cc4c91e3107c65968cef196e426467841ef89923a5476f8f7b19ee1f1c7b741c59dae3d7c7458ced0f8e3d5a0e0caf709823da47468f610f8e3b620d8c19d0f6e04c41de87b1037e01a2078c303060a2ec2054c01507aa02a203ec2df089e1264043402f892e12841fa807c805700d48548035000e000c31290ed0d4e02e41e583d907a20bfc17e835106020c6c015802f066e0cd40d8405984de152c819834301e2086402c401781760434279816901ee043c0c8801705ee415414983ba817709bc10d8711025e065c05d40239082008c412897081e7086c161871081b3209423f89cb06ca12e417d8067050a104c10d83f9088603f450e409d89d2153c82982730de6083c86f80618522164a02cc1f103de03cc0bc8b0280470a8427c890b0a02016406480610046141c30f895b000a0d5c01989270c1a109c31682750daa061c14440598046141c280806100b2010c452405980b2031c5a98c911bf237640cd83af07961a5c2044059821a06440d5826312e20f84109809c8047141c280851303820fbc1db8035019208ac30c86130c1a1ac431e862d0b3a0d5c0c6812914ee016c02c842704a203b406c80df099a071464384e7004507062808513062a141c03081c103360f2c4ad80350192187c00284550da60e544a8839109820d2c2108c94838303246448b4b180a0e7c6db41bb837607042bd45139082141c280806113261f7c1b1832f089a00fc153834b12e1144660680c716a632446dd882b1bb1141e030850709e212ac420450792161404030895b1282219c06385070ed625444c9803512e20e4c4cd84c11c1a34cc0f4874c8a0f219c4c9803507220e4c4cd84218842001c30c84c1125e37721c8c391099238521c8c0350b9a37941c88890815f03e411284b30a6202ba281c3b10f3d11ee279847a89ab001c26a406180c20a8427cc021120112263368106845700140048c02818f03246fb406180c2031c2448dcb191637541158dc7075e11d46e7856310f112260308501018e21040648997091213e45918b4f160e0ebc1ab80330b4913e6216892718122f8c1d780e10d923f942048c0e891303240cc8563137207fc3d8833104a2074434484c10d5e377464a909b1c110e7e0028a48864710b449a42b587522bfa030c2b500c2264a068c83d0b0d0186063884109e604340fa863500c213cc0fa810d05660644255822702ca128418c866d01a2179c2b8824b0aa612fc25d424b84260f842cb40b384960f8c10880b2856b031c1508de906460a845a88c8f1bd6375c1d782b5084e03843648fe5081237b215ac4f3056a255c0ab8371091200fc06b43238542031c3d284f315a6213a115cdcb1baa2d3450d8c06818f0c8c11580c7073e36d46e58c8b1baa2d346cf8dc7006a10b487e87b8873f032456683ef0466139c1cf87ab169d139e64383af1b410d7e33d86c10c5a08ba191c22b018e0c8c6da8dcb191637545a68dc7006a10b41d78a270b4a001c1a88d2b05a225ca191c22b018e03241918c891b8a2d2c6db842d075e03843648fe5081236fa191c0c9132e095c19182330cea0e441a5835e87230e446f2435f89820b3e5aa80071a6508ae06382a1191e37246dc87a3054237ac6fa8233076237c45a8822b123e34ba115c2a11bea)) (q (ReplayFast.packedGroup 6 0xd2c16784c100d62d62023c039005e219c521402b805e00e44338161025a042c09d8ea31f523dfc79584391dde153c3848d81049e2b3c5688047050a07fc0158bbc825b04ec01781610b6604ec01c810b023604b40e5802f12a61c243ed8163099234741d08fb70eb636420b1c5391a322f343ad8d8e827700e4017816110ce04ec4e084c9065104ee01c810b025a23d40d2412d805e00e443380b882172a24017816114e600bc01c88671bfe17345404039805e058401c810b104a0eea085c387007102fe0b88504807300e43bd80390ee902be0b581810306084c8394063806a193c0f14039807202bc2204039807202bc031802f0e5604b42a3873509ee1dac3af80bf09823dcc0f383ad0dc21a6c36987010d02129205fc5770b5e2a747b281e7075a1b8436986b10e0202fc1cb86f705d635c421583cf021504b605783ba807302bc031872b112e1cd4455803500721d4a057c0af005e04b43b583d1006a131426587ad096a3ee2096c063102902be05783d0817f089407c84b3036e0f2c85b80f9017e26c2057c06305420cdc0578815006a13142658bc51f6a11bc6c3406380c61dec03187748213070c02240f58ed609f2031c743005e018c22084ef01ea042431c87510dc22132084c4ef0a8212ec57b81e50dc2237207ace7701ea230c78940f599b6079402780e384a208da06cc1e70dc22952031c8090e8600bc22687df065e00fc06b8063025a04c409981ff0e762bda067c49b1cf902fe29880be818f10e44f7406780ce0bd2062ce6f01923a6205cc41909c502a62658f42813f133c7a34087899e3a12042c0c9103101960638dca80bf10b41bf402f80ca00bc0ad808700be37446698b8b1de2356c77c875b1d99017e043802f0332056c02f810d010a03247c04085810e00bc0cc815b00be04b40868241037a058c128813103fe046c0e886890d5e027c00e80851a01027e0cc810d0ac632646fd8e1321363782043c02f02b6021c4f18087005e056c0718087005e056c02f8287033204b412081bd02c6033403282210362233401181990f8204340968241059a07cc1b081bf037a04cc25584b90ac61ed444e89d5085a149c0228489069e11b42b98aac810f008c017815b00be046c00e8023010a00bc0cc810d134102164ee802e80cb05b4017405f805e1d0c02f80651a122774778405f805e017c0cc8065010a33cc6918c8107aa021c68091530d923f940c78ce51a32436c59a408789e6133c5698d20810b00bc032805f0e8602140888287137203b40ff89dd1db6356c774842d015101960328af6810b00bc0328e1b13ba3c2202fc02f0222017a032c023005e2774265889480bf06644de80f900ca0e141b584990902021a017c02f00be00da03bc007017208ea01bc8250ecd00be02f834d00be239c017805f006e032447f40678192279a01bc05f005e00dc7c08e030fa2086201bc05f004600dc7c38ee3175e079412b81cf0d02198424d8f7c806f008c017805f0fa20d944e5803705f60f84466806703d610f41f8870d070201a40678195008a05ac0c282cb029e04bc0ff908113c5019e0bd832a80bf00bc033882500be274406c882500ee0214216809f06fe001c488409f86de209422b4077904a04ea02fc067005e0dbc06c882500ee017c2fb842d036a027c1eb84c91d020ebc02a830105f60ecc0628b7906d2128433680b9089e1e0204fc8251381017e41280d900bd01de033802f013e03d403b8035085a289c0038825082103d61b7882501ea13241b78825150d027e03b8035104a027c0848fcb1e860f5c1d79071000e0972084c825098210ba04fc36f104a0aba03bc82501b21184412844680cf00bc03b8109015e027c0338cb3199633645948c77006a0c8a033c09f005e01dc033811b003a205a04fc09f1126027c017807700ce046c00e884a813f00bc08480af00ee019c0c581dd046610b41bf809f000e23b2119ced31722357c3ad8efe83bb2e0c7628d53033f1d6c772418b805e01dc033811b116e00640f28b951e4e095c0e786810cc2126c78f41098212276401780770212019c21c813b85ca340a084c02f00ee019c0848a150872017a084c02f00ee04240cf839b02760bfc1888351031607741198035085a169451383af16fe001c6a742339dd60f5c6a941dd84ee1aec043413b86020f2c02a813a833f0bf417d83cb06a20e6c0c5c76314210426017807700ce22dc21c818a810b09fc6944077805e0d9417d830113960f2c033803700ee218c0238055021239aa03bc08500ee223a071c4c1199d01de07189cb07e60d9417d88cd08260f2c12b81f702f601dc1c0832b0362033c2138187008a0e640b587d30d99038e0428d23012f130468b408593960d9417d83010796021404b805500f1025e3e888b703ca1f1c12b81cf0d022e64330849b1e5d02164e5836505f60c041e5808500aa3b4a042c8b703b901ae0038d3480cf00bc0118c991c3637040338dfb16b200d42168a27000e34d405789ac80cf0d944e582fb07960c0402a8de0806f272c1b282fb0826019c0358085091e0fe401b805d0886035a042c36505f60c9c4e5402f81c600bc1818825010a37ac7af8e8b1e9233b476b81e504ae08cc0e781870d0204b43308133022d0216071802f010a3a2418188250e6a32dc7368e97085a39dc0f286d6810b) (ReplayFast.packedGroup 6 0x2d4c5ad83ad093e224442986ff0c822c8c190808b08be441a04ac01f013a00c405480950ed602ac85388291a02078c68c40ab823600745ca88b7165d02560188095000a229c3e28d1e812b046c00e80948153063401881510236066c01e801d079602b40ff868704a202a43b580dd084e41341cc8005200a1f345d940a98062025445389ae813b008404e88fd013a00c401080a90ed602ac5df88231f4902ae0108031031a08dc1288805000a23da054c031004202a45df88a71f5502a601080310152008445388f6815306347cf8bc108ce230c7d3409d813a00c40118de11c162d64184800521860ccc197409d8062027485388a70b5e20a405487cd06e902a633d818d09820d6c16b409d84a6054401e81ff00620634071868680c7229c7c1403f8d1219ec39386c2807b0b0c098401f803e110400f88930db2010c010803d1d8e01947768ee3170a0c246668ef106ae138419c8eef0ed603d41038ef2807b010c36a86c504ea05ac0cd83cb007e082c01e821101b604bc2138133039a0454446403f8daa06440cb859b029e02b4097401f803e22bc39a803f107d017600280330c1e18bc0948357084e0a2201fc02318220084021806500461ccc6fd8b590066001430c90f90da61ac470987390ed6385a00fc01f007e225c01080c500ba2f9c65a8cb9164e0394031876b197d017645b809d184620dc73c403f803e00fc18a805d196e39dc0f28a2b056e0c542d78e8b075e080432d403f90c6079437086b10862027427781f503560c641b181e5089a0cbc199803f01b60a9c06b825101660f8c0e782430d0202ac3308821019d02760108b6f116e2dca00fc043003e027408d801d03ca205a04ac021012a2e5204ec12d03361b1413a83cb02d600f408c80db0cd2109c8028399055902565d788e5176d01f65d587691ec901ee3b4879a803f010c278801f19b630fc787848b1725007e27885af00fa098400f8f4915262a5c201401f80fa13c400f807b091613c45d18bab075e2454358909b05d614645d3407b89e201f400f855502e60f1403d401f989a2c4400f80ee80f70ed40f284f100660b2400281a900f62ea203ecceb17da2cb401980050c1e1a9c3f38cf1012a33ca03dc3571105018e19c83e680bb008413080e71d110056404801500ba006413083d080bb0064023801522260fa41ef844b224a101c15080e7004201ec03184f700a61dac1e48509092608243be80eb04a207e40d8805d008a05ac09b82bc80c7006489283a900fa00d403184cb1a322f340f2874c80fb039c89283a9103a1e1c0f281710f8619a431f8aff172a03c421d407b8032011c00a911307d20f7c2259125080e0a84073802100f61dac1e48509092608243be80eb04a207e40d8805d008a05ac0578137006a35ea03dc019080e039c03d8c8118fe31ec1a9870718f101ee00c91250752101c0f2807b106600d40b882ef1fb6002c5a0407b81ce1e22035c4cb098a361a00ac2a1008e01ec00a83d113ba1d2a00ac019080e01f448e801500d501f601a8019080e0f6432786690d12132c32681e51a4501ee03e8815008e00640ce811100f602741e8407b8a9201ea04ec2a1008e006404e80a904ae20ec2a481e500921a24265863f179a2bfc22490ee818f184c7f884cb00923462054c7c70e9502761508047013a05c400c85490152132c5ec8d23060a079422490ef087502762658fc680fb0a8402380190a9201f43da90170f661e2203ec01900fa101c417407d803201f4203878880fb00642a4819d00fa01ee27582bf086a10fc0d985f509520f7c20d807a80fb006420383d910661f1c3c5406b80161e12033c0210775011e00c8021077900e607c80d4805f01f4561402b9d962dfc84c8ec8803300bc01584e9003200e41df87668073006401c802f00561dac0b08867018a0194023806b027620640648035170a3bcc6aa84691999011e017803910ce019c00cc02f0056006427483bf01390066017802b09d200e43b584f702c2219c0238019018e151c085812d1126219c27b876b09d2151c029810b037601ac01a80af04fa00a424f86ff05c60ccc28b85d3220e07b440583fc80532e3401487451ab9042e44f88e51f26130410a40c780720064023802f0056031c433876b1422239412c4019808e00e408d810b003201e2023c02f0072219c015876b02c2290c023806b115e00d40118dd1004632644a88b59094e1d3469a404787ee1ccc017802b0ed6008c64c895116b2386470b84a7053e382a015c02f005617ec023802f0072219c0b18f7f01923bba0b1c039005e219c023813b005623f40b080c500d623d46bb88f5175e3b8c67d87c30cc6189c1348f7c82773c740648ec6808f00e4015806b008e04ec412816302da2e246ac8cd10eb63bda0b6c039005e219c0158047027620940b1812d1dce22dc67f4163807200bc433802b104a04ec023811b1e420074765413b82c600bc01c81610056011c412816d11ea01ac09d8d4519662db43ad8e7082db219c412806b02da2e0c6a9819f199505b643383dc82c7042c0b1802b007200bc0b080470236209400e8e6a82c7042c01c802b104a011c035803503c604ec5bf90851a9d04ee01c8047025b046c00e410b807200bc43382b8808f22b40178161008e22ba035c3f30681011e0238733067200d401c802b20f6)))) (q (q (ReplayFast.packedGroup 6 0x13cc0c882b3044e05940118319049626b203cc01d003e2a12031ce1b18220fb45ac402784ae181c817401d803a110400e8653003a009c3cd803310522bda027c49b0c5209a2013c027003a1caa015c1e506da0b82013c0270056007c00e847b009e01e40318cf8809f009c00e804f00f313ac25e807c809f007400f8027005611ec027844900fe2c041d481e50f3605d47b087c71d19013e0f2804f09d601e203ed063077501e678d8bad1ed216b4199885e805700ac00e801f00f233e465b803d1659018e65b8cf1165a00c412b817100c501e60f2807909d60c1c213807d00fe02145d18e8b000a02260188536810b07941d780e1109a402436486410cd6095c7f280890fba03ec5b8407f83ca39dc23b8b93006210340e7407d9ebe3c6c74b8bad01c200c43674079809e07041c88e9080c7001488a404f9ee23a5c5d68cf9006205c437d402b803a2bdc3bd84f312861d7a013c01f003a00ac03c82dd0eae018c0f381ef0892079c013825104ae036c7478cb701be0ed404086b50115009e0f38027076a33c40278cb680f3007400f802b0eae01e42758307084e01f40f3807f010a095c23b8b71080205d4746408583ce236c80483b119b501fe7458415174501f67ad8f1717563a4c3a8800500fd01e600f801d00561d5c031801d003e079c0f781c502e60f141d6802704a2095c7478cb70baa168c4448427052e036a013c1e71fe614f434487130baa18fc35787f909be02240138ba680c72eac0028f6d1d2600c402ec25702e2445201fc5d503ce0ed4040853d0e02094433585be80570074015847b0ef500ae3aa870b0ebd007600e86d9003a00ac01088ff00f223b4002803f131e333a01fc021006202542608134805700ac00e86d8805700fc010801d005500fe00f801d00ba00fc00e806311d2130450d8ee480c72e2c1f68ee8807f008401588930042043408782b311da01e401f8ef9026a334c3ac8d5b069627ba01fc07909e613242608ccf1dfa0ebc1a5884d1aae190457f803f07f9017600f8aab003b007402e403d800a00c4853831e803b007400f806300fa0214010803102a200f40ff8097177e20a4684409784ae00c40e88689214e094a042c0211f5e22dc691407d9e86054401e81ff04ae00c40e88689214e2e6a031c15100c6095c1e186791fe20b5401e406380c600844f888b7012d018e0518257078619e47f882d502a200f202ec0210bc6017462e88b717e901762f180210df222dc351401d80ba0084042805d003a018c09688b71a01018e0968f22803b007409688b71341007608d801d06250176010805d11ce01740318e81116e3302031c5c5116e130465e405d803e01741f2802100c63cb47ce8d090ece235c1a586631b06189c13440638042043c08682b3032213cc26084c900c63e8202ec05d00fa027445b80291a3102760148f3880fb043408782b309e601f445b870b0052346c264822701a2347203ec02909823cba02ec10f09e613dc02e807d116e1c2c68f822702ca18d4250866d06321cc203ec10f021a0acc0c884f3044e059418c824b03490176086810f056613cc260807d116e1c2c264805c80fb043c08682b3032213cc1ae8063844e059418c824a80bb3454689803f81a2089a014c1d5097a05fa00fc01f007e223200fc01f007e110200fc03f0db200a43b5803f003e008402e8eef1dda3bc40c6846717090176014803f003e1dac4f7805d1dee3b2c5c4834b1ab21d6c668405d93de00c41a5824d158100a601f801f00ba00a461788f5186e13a40dc902305f100a601f802904bd00ae7768021117900a602e803f003e018c1a5824d006a2a8c22a80030cd2078c35886d3069600d4010802b00a601f404e873904fa00a204ececf1a9e3b2405e8cc680fb2e1c5bf8b8d07d62ca2015c02b1dee2e241ed809480c7017401f801f00fa3c2c7688063171d01f601a802112ba001410684550dfe1b4c358807d04fa41c487a82e880fb3b3c66381ed08a10176010803f003e01f477182170a8e16c46aa805d037600846198ef10ce605ac0d59129060e0d2418c83e10b76145a03ec03f0db2007c01f89ef0a8e01e42d8824d00fa115426086d30d621ce477d407f88aa213203ecb8b1e0a018e00288b080bb12fc304403f80ba00fc39a405d807e194c031803f003e01743cd876b013901ee029850e80bb00c403d8f651ec62e940c6805d000a094403f407b80fa079c03d406380c600fc395407d880a01f204ec031000a429c22a860f0d8219ec317822f1ed6160c7b14063807e018c6058c4f01ce313461f8b1104da2fb2031c03f00c61cd204ac0051021018e01f806301ce1dea031c01f007e018c2a0803109de05443b584bb0f36001485384550cd21d7c46e81f080c7007c01f80310f36001485384550d121bfc36986b10ebe0eec2a3832f094a0ccc2be8f64807f00fc0108705007e18c401f85e3116e1aa201fc021003e0544018809d007e04140328baf000a018c3b58ac11efd018e0108151020a2ebc032803100c500fe00f809d0062025401f876b0152001405587330c3241ec4978339192d02ae01081510a2102a60188b4f16a62d5c2e68339074241ec1a5800d167500fe04e8031004202a400280ab05360dfc30a8619084e00fc3698251072a03741e5842305fd02ae30c8dd9146e37f2054c5af169e) (q (ReplayFast.packedGroup 6 0x209400e402d81e60072015c25b003b007400582a0804f00cc1aa80110c32054c1ff400b8016025200fc4bd00f5002e005801e8047079421b400b803a008c005801100662a8c34486690c320c54265851500c9002e0058023003a00ac0088031005a1924344802700621924334802d099601fc3e18d00805b150c2bc84bb09d6039c0a8801108aa132c35882df00a21eba015c00b004600fc00e84c50996150c2bc90171d59008e00e800b0056008c016803d0022132c48e8fae805b0074005802b004600f41aa80310022155422a86490db61c3c3588333084e017401687cd177a2b445678f2b060a0cd440682470e3d00b6008802c807b00f40088455099e0d54387842d08561b6c36980310aaa01e40a98a8f1e8e2a345cf805b1ada013417883b9072900f6008803106aa1b6c199870f084e017403c803c80bb05140388251011d00f6018801106aa1b6c22a8153099e1c3c21586f10da619242aa803d00b60174387842b0db6078c53e8f3d1ace013419f82f1072901760f18b9880b70f54052860507721c7a01ec6010bfa117453f4023805600740058023002200c422a86490cd200f434484cb00b61e3425e84eb20c6133c7d982570092343202dcfaf00ba3e9201ec76b007a3dfc3e18cfa807b1504378844d065e13bc19984c500c63e6a011c0310c921a24008805b0046009e0138ab08047016c26580310c921a2433d86690022155401e84bd09d6418c01384cf0046200c694403d8e0600f202dc76b099600c4324867b0cd2004422a86b100b61c0c7908bb3101a0ebc67f405b8a821bc422687df065e13bc0ab833300b5018e0b880bf215a445202dc2ed06e2121c2e385d3017e3ce42488bcc807b3f1c12b80c68057007401583d1003a00f43ba801100660d542659015085a108201ec355002200cc306862d0daa061c02d80ed04ea2bbc80a402b803a205400e83d1003a1dd427982ed0f5a250c57b400b803e007400585230f7e0072005c01d005600c432486890cd2007426586dd00163e4a015c00b003a018c3c1803d005639e465c81e70dca1e62015c1e70056002c00e82611f2e3c8c0398f911a021a443cc407393fa094468081cf0cee1e62031c00b007a3e4a015c01f003a002c0088073005600cc265806280e71e4c3c6811b09963c8c03e8bb4807f205400e402b95461fd2005c01d0056039c224803f00e618cc0f383070102002c04e40819896076c621400b8016014411a86b080e700fc176847b010900fe01f803100e6112418380310022020400880e708aa025c35880508103112418380e71e8a017479d40738c921fd2028c3050892203417383a906660d9a01fc44905da00fc039847b0196021c04084b9074a0e9c562837d00a102061828449060e217c268833305ce1ab437184cf1d6e0204662408781ce1c6a039c44905da11ec2678e850a920df424a83a500a3051c32e403f85da11ec3f4402b803a00ac01f8051023601cc299867f075a01f458f82571fe61a2c2f640739636311c005864718be054404f823509d612344264051807e0cbc19984ef00a2079c03980871626002c18282350d620b9a043c1e7075a2954179823480e713bc2268157065e1f7c17688c3068e02a43ce4051865e13bc22681570fbe0bb44618347099e02a4637403f823600fc2798633148a14cc52a867e807f30945858c2b00fa308a015c01d00a201cc01580310c921a242658ff304ae3d0c25a8fae805701cc028801d0056046c04387e502fe132c7d28faf007e3422043c2ed0e160eb403e82b716fa24a42f681e70cd61a2c08c81171fe642d40d6827904aa08c4262869c805700743b7801d00a201cc3cb81e7062a0bb404382b71d0e28940158e7f06920c1c213817308020f1465a90090c2e21ec242852704f209542eb833d028204fc1ce402b805632d2043ca4502fe0edc38084cb1e860b84672407d860a079c16d807d075a105c1698afd02861ac435683cd0d161b8c7f98167216901ce043803100a2007400884550c921ac433d86890e8e132c055880d00e63ec412b81cf00921b1a039c49106660c1426783af015a028c196807306a2320c0268d24815b05c40ae82571a4d02ae01886490d122f7412b84d8814713ac7e14087803a1e8400e874709963ae427989431a3d014600e82ed09de11343ef832f02ae0ccc051805111860d1c054803103ce00447ed8171099e0f6c86a8f3c80a311342778157065e1f7c176808711860d1c0288ea31cfe2ddc05482d31d6d021e19787df089a13bc0ab82ed09ee0d1c02880a90b82036404340a989de408c2ec888081470cbc199801d014600c405488c31e7612445e740a9803a028c197833302e200c400884551fb61ac40f28ce70aae0b62051c0a31186014475a40a389ee1fa4028c32f068e1f7c22684ef04c609d402885e90649027e6158c69095e31c204ecb1703b62c7a04bc031002219243348689012e079c7f9811904ae05c45e9409797ba01745e74095803a00f44034085898a309a03fc76b1f2101ce248847900e501f61d6880c80f300c43e24065966a340467283550549018e0088f931e7e3eac5ea8355044500f6265801c80473d14831809e803f195400ec01d0e6a00744468021003a007c01e80650046018c6fd403d80f2007403e863100462d6401e8dc080fb007400f810d021e) (ReplayFast.packedGroup 6 0xc44cf8e2280ab12ac00e404380161d0a017c54d005e124c1d2402f8a9a0e9486484d7058d00a600c8d9c8047003c43740018016214402f8001116a05c419d830100420e4c011802f000a00c40148042805f30640178c1c80472d8c5b08023164900be0118be4800322d4005805f005e00046a0800700aa00c401a8c210096392202ac17100873f6c0f28caa8003017c005802f0086012c03380550002001c69d8d3912c231d202ac06700aa21a439489a480ab05c471a8ca3006a1f3a025c8cd13960d941f082fb03ee05ec1c583810656012c28f404382e217e4014858a805f00845b18b61164a25243e14029806221fa005c0550052006401080150016225402e400b802a0064010800b035e04cc4dc81ff005e101439e402f803206643d881af0a92066403a81bd0662127403480d301fa03341d2830f005d00a6442805500be010c52c802909622da471d8a591cca008472883ad02ea396a014c05f008600a4033824909da0202014c0290087015402f80431cc601fc7248b691956021c73480851c75021e5b480211ca2396c25688d70cc619a43139005041a454c61083930796350427d82fc810b396c19c89650de901fe021805f004239442798cab01de1abc80289451c75010e02f804300fe13c420f806701030d144d2407f80be010c033841f147613047238ca70ace3982033c02101923912021c0430492017c01084f3139a01543858857044e14fc80b849907c217c42d3405f80be390c2628e5a80bf21142658e4080ab00cc01f402783460154437859100be15fc0c480310272002485388f3100a19c40f08251004e049a02fc54b027200242da80310312429c479880503c219c412881d9024d015626384cd04d6017c1b289cb05f60f2c180893b00ce0154688405f8b2209ac43782450012003c08d886900be13fa03ec3af0c56038203dc27b089201ec187812480f7112418783aa80f301344784067809a2322032c0210451012e1b2804b00d20ac41e0405d80423b6a02dc4eb09a1014601a82570246095c01a8a2102422012026c02104d5011e08d8388808b0034151403f94de119201ec563003900de00c8da6802b005400e4033808e007200cc019003900be0838044805b0074420402b8a960aaa013c1ff03ad007600e8825016a003600e800d05760cdc00e800d0576019a008cceb056a2e82006c01d104a00340088aa0802f1bcc0748291209609942e44011802e003600e8825047a00fc0068027007a00341768011005d003600e8825003a013403f801d007e01340288037005600340a8801d005a1514142821b09e900b6019805b053a00b46cd405b805a3662006c033001a01f402d8f7b124a3dd202dc00d006618343168aa50cf618843608a7500b63f2a015c01d104a007401f804d00a200dc03d854f006600342cf805d043a00aa02ec00d006618343168aa50cf61884360805d00b63dd202ec00d006618343168aa50cf6188435886c10da61ce403c805b801a08ba028c04d007e004400e803700b601744128d7d04360a142a28051075a2ee4002885480b7016c2a5800d0062019402dc00d00623d4445983af1a0501464128f98809b133c0268577007e0044028808100b60eec0268085005a13246cb842d168e00141bf40858022007407984a280b700c42bb808d001a269c042805b085a00ba042c031001a0f5c83883af0992102c5608d0114ea0dd2040c051007e0074040857700f502062a785af006200341eb840b099241c42cf83af06e901362678151006f0144008803f003a00dc026801d104a00b46a6404d809a2dc474a8e891d22152c10e8a1b03be09cc74b404d801a209474f803314ea184c0018ec120f6400c7f283390e723adc3b58ebe806f014401b804c80ff209455e405d904a3d42026c01d104a02ec27a403780a2004400e803704e201347ba8f51124a3dea026c54b043a0d0a01bc01d002209c44128037009901462928011003a014400e80bb04cd01462bb83bb0aee09c420c80330992014201bc033017100ae812805d06b1004600880370039005e2bb876680230074412802b003a005c391801100620cdc03ec54b00cb0874032402b803a209400b801d00fe01f4562843300560f4c6ca407f8996005a03ec08d07aa132c115802b82d213cc89c80f7005606440b5842708860e6407f86c90526198404d8119041e078482a402b89e644e423882f712ad005e00e8825047a0eec00e803f005601f403f8081003a005c05d802c802f005c6a6407f803a00fc015807d00fe02060a8801d01e6298203fc01d007e00ac03e84c9003a005c0168d4a80fb01f41dd800d0062183c7eb80030cc21884381807f010215143bf8853075e3472040c6b10da61ce442983af1a4901fe00680310c1e3f5c00186610e06188435886d30e72269c88e84c9084e0ebc03f85450efe346203fc3071f8501f603f807d1d2a13cc07b82ab02d615147bc8a550cd6410467b407f811a0f5c03e83fb09923a4427982ab0dde151414a869f078a1d4447d407d802e280203dc70914c101e67e2876b1f9101ce0f0825100c501962f781df00bb078402e406382e2064a02ec251100a3f7c0c3812a80b73a5c7bb8f531aea00c400686210c1a2a8c1af404d801a016c0268fca80b70034026846280a3003423e804d946602e201fc1a5007b))) (q (q (ReplayFast.packedGroup 6 0x10e426384cd083a34443ee873b0cd2080c4678d870726318a000c2490042001c0008905002e28f4046800b04ae007c43487d10b1622ec018804903ca1a2400a884709f9007e00b8a3d120a02340e380351316007a000c0070016071c0118a03000200a2011c905002e28f445a87c71175005e003808d004621a40058003004a38a400b8028804b02341248057038e008c0018869004a21c40438daa804b015c01282488047015c1248021004600961d7890480470234433858b049222ec482802303ca22e404c876b02fa00fc45a833b02e205da011c03103d2040c04c8005108e24bc34486ff0c82428c0e785610a06160414c840f0181008600588508037001c1768019011900561b9815e8027001c025401193662144006c019000f0244010808d0042001c0068440800f008400384070779003640487d5000e101c19b40078026071c00a800700421d0a003c01103ca004c01280330a92008c00680e7003600842028b2d19b61dac00388a119e1003600881e5007600e4008801300660034010807b080900ee0108cf88073009400881e5003600d400881e500260094011802109aa2cb200dc02119d5004600980250066008c0108039002200f405b801b0076073c34086850cc23f5c38b872a807700847a9803500762eb200dc013006600e401e80b700220094011804d0042095c23b8f53006a2eb467c90ed003601b4037403d802200e4012801300661524006804d004200f412b847700f601747a9403d8072004c00680250066008c01e817100f6011a01ec1190cca199c7eb8ff1120e0562008c03900260094011876b007a039c010804702e2018c08c80350cd2449431f8010808f00845d38f4d000e00d47ef86fd100900f600980250072039c019876b0a92008c0108251224a112c1d480db01be00f408c817102aa2e9c3a68cf0807b0084334866b0c7e022c6758cf119b600d42ed40398042008c01c8f17175633d40278f64807300940098023007207fc0978133022e19a4333863f1fe23fcc12882570a1201340108bad08ee114c67c4039804a004c019802300421e6c3928171216a1a0c32186890a9200848428035007200f422d8055014d00f6010805b19e100e6787878f19d50096010804d0079004e01c805f0046004c01c8061008e1124183806503ca0092032c20300421f243908171174d01862698038802700e403087d5004600841018013008e01945108ba10f7633aa032c00f1ea6030c67c40478042011a030c7d5009a0084710805f809a019202ec0211aea3dc45d6800711410136026800a809723240054043806e002c00e804314b21682021c00f1dd23c245c58f05085a044a01bc043006e216c279800b023603dc025913880b329bc005404b809605e42e881a68097002c08d804309e603dc89c905502f215a40d34043806e002c08d888500860074016802109e6002c08d88c9122a1b4c35889450491010e279847f006f09ac005401d803a3444266800a804b0084140401d898e002e005801d02b600640108042801722ec005828b004a21a41248271147a012c19c8037085a2d9c654807d06123962025c02510d200dc0418904806f0094434805f003e01dc01b824900ee329402c804b011d016603b802505160212025c077004a21a4435858b219a39545b180590095015e03b88c080ab0f2c1d483a2804b009402a88c100ee01562798054804b00941c78018804b015c1378057004a152c01f4057801622ea029c6cb004d012e30188b8807b3a34010884280771ef47b440398042017a017ce25006a00c4434804b0b15008e010806b0eb9005e0e38016803f00840648e2e802f13dc0434003804600bc00b82ed003e000c442402f811a007e00f80e70031007e08d8017003a00cc00c8015007a008402b9125000635441d48e6d1db23b0c76a80350e8a2e02001c01f005e230c4348003087222ea001c01f005e005c4618869004205bc3f384e90ffe019c0a588b902e60f141c187d9071a04f401c800302fa0b441c9833b085240e201cc035062e00a471388c516bd000e3a68b4916ca0fac26e868100062bf405090b4805f008400c401f811a006401c854d003e00ec0fd802e807705ac00b84e9096e12f42868019224a112c1d485cf04a218e43a181371e2e2eac0ba8f64803f4494889801f0cb900be038801900664494225911307be00bc1e4851708d6042201cc0530065005e3799053047e0784138825b0a9e09cc27485af09ee025404e84bd078a07f400c8061059a0a3c14685c9012e11140a48427013e145c1998209002e00e403f858b00ba21a40b788b90136184422f813d0f21005e19986f320a608fc0fe82cd0582025400c83c504e2096c0e3822d002e163c2c481a101621094180803b00d20d440408027001e22ba040c019117202042f98248813f142c084409da0a613a42a786f3047e018404a801903a613a4368409b863a184471b86b90d7a1b7c8018839220e328a04bc4e90de6414c11f854f04e605142e785e103f902562a78273029a112c01785ce8123008403b88250779023e69e821f13e50236135805e80ef0084026805e8037094406d80dd01be03b400d81c900ed021e000843880e70dec0398090810b391419c8e4e810338dc72288591c490146028802680ff003c01640759a6a37841bc8e0280bb) (ReplayFast.packedGroup 4 0x384a002c00b006e13342638f8b001604e40098003003a0ebc25c8009078e07842c282051fbd000e01580588003000401280030042015c00d88b50fa20c1c2c58249084e00c448281010bf2001410f82388043000c02b801b001638a465083071c3e109c5af807d06120082001c90510d2008c01a8003147a015c4c582488047002c0084003800e230412480230006006c6544023875e006c00186f303c22d9c0ba8e58803709240058851003624140118001005a05c41d7887110d2096c51e839f117215144d5858b00621cfc014400180020b12016c007005a0004717402d800e00b42a2854f117228f41cf8ca4805b001c0b8802516c63944017802d0992395403990851a7900b60038e51001600b2017c0071ca2002c014802d805e2612014c6690cf6422a012c01b004709ac003801910b900860058e26803f001c00bc019002b0234000886f0002005400b80c9023a000400a8017001e1334691801d00a2330200bc4cd003e00840118d011292005a011c01f004213346fd4021800e1334010802d00ea285c54840219536218200fc007099a01e402080371f5e3a9447e8d090f8e095c7d287f900a61f4402240158002133400a830d008200dc6f08ce51e863a0408f81e50f8e022479c87d11889005e2668d0101262ed200ac00110de)) (q (ReplayFast.packedGroup 2 0x340008005000e006445d4005800e000c00b80268007000c008893b0015000e00880030b22002a001c0110016046c00184cd002a3744005811b002a13340018013000a00dc77440058016046c00a84cd0016003c00e80431e12159c7804003800613b401b800b04e2004c266801d075e00145428a4308ea) (ReplayFast.packedGroup 0 0x3e000401380028003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25861 : (runProg 6 (evenMask 217) (s25861,get4 s25861 0) p25861).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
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
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h57 h66 h67 h70 h77 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u70 (R u66 (R u65 Z62 65) 66) 70)
  have u74 := (R u70 (R u66 (R u65 Z66 65) 66) 70)
  have u82 := (R u70 (R u66 (R u65 Z67 65) 66) 70)
  have u98 := (R u70 (R u66 (R u65 Z68 65) 66) 70)
  have u6 := (R u70 Z247 70)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have good : Claims4 f s25861 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z5411,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1371,(R Z6412 u98 98),Z1371,Z1371⟩,⟨(R u48 Z2243 48),(R Z7062 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7546 u82 82) u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z475,Z5624,Z475,Z475⟩,⟨(R u32 Z1534 32),(R Z6552 u98 98),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2432 112),(R (R Z7184 u74 74) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3553,(R (R Z7648 u98 98) u119 119),Z3553,Z3553⟩⟩,⟨⟨Z777,Z5850,Z777,Z777⟩,⟨Z1818,Z6708,Z1818,Z1818⟩,⟨(R (R Z2756 u50 50) u53 53),(R (R Z7268 u74 74) u119 119),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3849,(R Z7723 u119 119),Z3849,Z3849⟩⟩,⟨⟨(R u70 Z1137 70),(R Z6190 u74 74),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u112 Z2061 112),(R Z6830 u68 68),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u51 Z3008 51),Z7378,(R u51 Z3008 51),(R u51 Z3008 51)⟩,⟨Z5037,(R Z7799 u119 119),Z5037,Z5037⟩⟩⟩,⟨⟨⟨Z158,Z5469,Z158,Z158⟩,⟨Z1403,Z6452,Z1403,Z1403⟩,⟨(R u112 Z2286 112),(R Z7103 u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3339,Z7569,Z3339,Z3339⟩⟩,⟨⟨Z532,Z5704,Z532,Z532⟩,⟨(R u32 Z1582 32),(R Z6580 u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2477 112),(R Z7215 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3618,(R Z7667 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u51 Z954 51),(R Z5966 u68 68),(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1899,(R (R Z6748 u68 68) u74 74),Z1899,Z1899⟩,⟨(R u51 Z2794 51),(R (R Z7288 u74 74) u119 119),(R u51 Z2794 51),(R u51 Z2794 51)⟩,⟨Z3875,(R Z7743 u98 98),Z3875,Z3875⟩⟩,⟨⟨(R Z1196 u119 119),(R Z6228 u74 74),(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6848 u68 68),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3075,(R (R Z7491 u82 82) u98 98),Z3075,Z3075⟩,⟨Z5154,(R Z7821 u116 116),Z5154,Z5154⟩⟩⟩,⟨⟨⟨(R u70 (R u66 Z292 66) 70),Z5506,(R u70 (R u66 Z292 66) 70),(R u70 (R u66 Z292 66) 70)⟩,⟨(R u96 Z1444 96),(R Z6478 u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2335,(R (R Z7131 u98 98) u116 116),Z2335,Z2335⟩,⟨Z3420,(R Z7599 u116 116),Z3420,Z3420⟩⟩,⟨⟨Z590,Z5750,Z590,Z590⟩,⟨(R u96 Z1643 96),Z6620,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u51 (R u49 Z2576 49) 51),(R (R Z7234 u74 74) u119 119),(R u51 (R u49 Z2576 49) 51),(R u51 (R u49 Z2576 49) 51)⟩,⟨Z3670,Z7687,Z3670,Z3670⟩⟩,⟨⟨Z1003,(R (R Z6016 u68 68) u119 119),Z1003,Z1003⟩,⟨Z1953,(R (R Z6769 u68 68) u98 98),Z1953,Z1953⟩,⟨(R u113 Z2924 113),(R Z7328 u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z4875,(R (R Z7764 u98 98) u119 119),Z4875,Z4875⟩⟩,⟨⟨(R u96 Z1245 96),(R Z6272 u116 116),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z6866 u68 68),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3146,(R (R Z7508 u82 82) u119 119),Z3146,Z3146⟩,⟨Z5266,(R Z7842 u116 116),Z5266,Z5266⟩⟩⟩,⟨⟨⟨Z336,Z5571,Z336,Z336⟩,⟨(R u77 Z1500 77),Z6516,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u112 Z2375 112),(R Z7158 u116 116),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3488,(R Z7622 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R (R Z692 u6 6) u13 13),Z5800,(R (R Z692 u6 6) u13 13),(R (R Z692 u6 6) u13 13)⟩,⟨Z1723,(R Z6656 u116 116),Z1723,Z1723⟩,⟨Z2646,(R (R (R Z7251 u74 74) u98 98) u116 116),Z2646,Z2646⟩,⟨Z3759,Z7704,Z3759,Z3759⟩⟩,⟨⟨Z1070,Z6142,Z1070,Z1070⟩,⟨Z2010,(R (R Z6808 u68 68) u98 98),Z2010,Z2010⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7353 u98 98),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z4984,(R Z7782 u116 116),Z4984,Z4984⟩⟩,⟨⟨Z1307,(R (R Z6378 u82 82) u116 116),Z1307,Z1307⟩,⟨Z2223,(R Z7037 u74 74),Z2223,Z2223⟩,⟨Z3193,(R (R (R Z7527 u82 82) u98 98) u119 119),Z3193,Z3193⟩,Z5368⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5416,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1380,Z6421,Z1380,Z1380⟩,⟨(R u48 Z2255 48),(R (R Z7085 u82 82) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7552 u82 82) u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5636,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1548 96),(R Z6562 u98 98),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2436 112),(R (R Z7203 u74 74) u82 82),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3560,Z7652,Z3560,Z3560⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5864,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1834,(R Z6735 u68 68),Z1834,Z1834⟩,⟨Z2769,(R (R Z7274 u74 74) u119 119),Z2769,Z2769⟩,⟨Z3861,(R Z7729 u119 119),Z3861,Z3861⟩⟩,⟨⟨Z1160,(R Z6202 u74 74),Z1160,Z1160⟩,⟨(R u112 Z2073 112),(R Z6834 u68 68),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3032,(R Z7385 u116 116),Z3032,Z3032⟩,⟨Z5056,(R Z7803 u116 116),Z5056,Z5056⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z5479,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z1408,Z6457,Z1408,Z1408⟩,⟨Z2300,(R Z7114 u119 119),Z2300,Z2300⟩,⟨Z3357,Z7573,Z3357,Z3357⟩⟩,⟨⟨(R Z538 u9 9),Z5727,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1602 96),Z6594,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2481 112),(R Z7222 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3633,Z7671,Z3633,Z3633⟩⟩,⟨⟨Z967,(R Z5983 u68 68),Z967,Z967⟩,⟨(R Z1918 u97 97),(R (R Z6753 u68 68) u74 74),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u51 Z2804 51),(R Z7292 u74 74),(R u51 Z2804 51),(R u51 Z2804 51)⟩,⟨Z4741,(R (R Z7748 u98 98) u116 116),Z4741,Z4741⟩⟩,⟨⟨(R Z1200 u119 119),Z6242,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z2136,(R (R Z6852 u68 68) u119 119),Z2136,Z2136⟩,⟨(R Z3100 u116 116),(R (R Z7495 u82 82) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩,⟨Z5163,Z7825,Z5163,Z5163⟩⟩⟩,⟨⟨⟨Z302,Z5514,Z302,Z302⟩,⟨(R u96 Z1452 96),Z6488,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u77 Z2339 77),(R Z7135 u98 98),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3433,(R Z7608 u119 119),Z3433,Z3433⟩⟩,⟨⟨(R Z616 u68 68),Z5760,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R u96 Z1647 96),Z6628,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7239 u74 74),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3697,(R (R Z7691 u98 98) u116 116),Z3697,Z3697⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R Z6028 u68 68),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u70 Z1960 70),(R (R Z6793 u68 68) u82 82),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u113 Z2933 113),(R Z7337 u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4924,Z7769,Z4924,Z4924⟩⟩,⟨⟨Z1255,Z6288,Z1255,Z1255⟩,⟨(R (R Z2188 u74 74) u98 98),(R (R Z6872 u68 68) u116 116),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3153,(R Z7513 u82 82),Z3153,Z3153⟩,⟨Z5272,(R Z7849 u119 119),Z5272,Z5272⟩⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5581,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u77 Z1506 77),Z6524,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u112 Z2386 112),Z7164,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3495,(R Z7629 u119 119),Z3495,Z3495⟩⟩,⟨⟨(R u77 (R u70 Z705 70) 77),Z5812,(R u77 (R u70 Z705 70) 77),(R u77 (R u70 Z705 70) 77)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6664 u116 116),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2712 113),(R (R Z7255 u74 74) u98 98),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3764,(R Z7708 u119 119),Z3764,Z3764⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z6150,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z2021,(R (R Z6814 u68 68) u119 119),Z2021,Z2021⟩,⟨Z2989,(R (R Z7358 u98 98) u119 119),Z2989,Z2989⟩,⟨Z4993,(R Z7786 u116 116),Z4993,Z4993⟩⟩,⟨⟨Z1317,(R (R Z6386 u82 82) u119 119),Z1317,Z1317⟩,⟨Z2227,(R Z7042 u74 74),Z2227,Z2227⟩,⟨Z3210,(R Z7531 u82 82),Z3210,Z3210⟩,Z5372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5430,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1394,(R Z6428 u116 116),Z1394,Z1394⟩,⟨(R u112 Z2269 112),(R (R Z7091 u82 82) u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3322,(R (R Z7556 u82 82) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z518,Z5646,Z518,Z518⟩,⟨(R u96 Z1558 96),(R Z6568 u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2462 48),(R (R Z7207 u74 74) u82 82),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3578,(R Z7656 u119 119),Z3578,Z3578⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5870,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z6739 u68 68),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2781,(R (R (R Z7279 u74 74) u116 116) u119 119),Z2781,Z2781⟩,⟨Z3866,(R (R Z7735 u98 98) u116 116),Z3866,Z3866⟩⟩,⟨⟨Z1175,(R (R Z6210 u74 74) u116 116),Z1175,Z1175⟩,⟨Z2084,(R Z6838 u68 68),Z2084,Z2084⟩,⟨(R Z3046 u115 115),Z7390,(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z5081,(R Z7808 u119 119),Z5081,Z5081⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5487,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u32 Z1418 32),Z6463,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2318 u13 13),Z7119,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3392,(R Z7582 u116 116),Z3392,Z3392⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5731,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1606 96),Z6604,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2485 112),(R Z7226 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3641,(R Z7676 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R (R Z5992 u68 68) u98 98),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6757 u68 68) u74 74),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2844,(R Z7313 u82 82),Z2844,Z2844⟩,⟨Z4816,(R (R (R Z7755 u98 98) u116 116) u119 119),Z4816,Z4816⟩⟩,⟨⟨(R u32 Z1218 32),Z6252,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2146,(R (R Z6857 u68 68) u116 116),Z2146,Z2146⟩,⟨Z3108,(R Z7499 u82 82),Z3108,Z3108⟩,⟨Z5225,Z7831,Z5225,Z5225⟩⟩⟩,⟨⟨⟨Z308,Z5541,Z308,Z308⟩,⟨Z1466,(R Z6496 u98 98),Z1466,Z1466⟩,⟨(R u48 Z2349 48),(R Z7141 u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3454,(R Z7614 u119 119),Z3454,Z3454⟩⟩,⟨⟨(R u77 Z654 77),Z5767,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1651 96),Z6635,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7243 u74 74),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3704,(R Z7695 u98 98),Z3704,Z3704⟩⟩,⟨⟨Z1042,Z6118,Z1042,Z1042⟩,⟨Z1977,(R (R Z6797 u68 68) u82 82),Z1977,Z1977⟩,⟨(R u113 Z2939 113),Z7344,(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z4939,Z7774,Z4939,Z4939⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6354 u82 82),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2199,(R Z6876 u68 68),Z2199,Z2199⟩,⟨Z3157,(R (R Z7518 u82 82) u119 119),Z3157,Z3157⟩,Z5330⟩⟩,⟨⟨⟨(R Z374 u6 6),Z5605,(R Z374 u6 6),(R Z374 u6 6)⟩,⟨Z1510,(R Z6538 u98 98),Z1510,Z1510⟩,⟨(R u112 Z2390 112),Z7171,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3505,(R Z7637 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R Z745 u13 13),Z5816,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u51 Z1773 51),Z6680,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u113 Z2725 113),(R Z7260 u74 74),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3817,(R Z7714 u119 119),Z3817,Z3817⟩⟩,⟨⟨Z1102,Z6166,Z1102,Z1102⟩,⟨(R Z2028 u119 119),(R Z6820 u68 68),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2995,(R Z7364 u116 116),Z2995,Z2995⟩,⟨Z5013,Z7790,Z5013,Z5013⟩⟩,⟨⟨Z1340,(R Z6396 u82 82),Z1340,Z1340⟩,⟨Z2232,(R (R Z7047 u74 74) u116 116),Z2232,Z2232⟩,⟨Z3236,(R Z7536 u82 82),Z3236,Z3236⟩,Z5380⟩⟩⟩,⟨⟨⟨⟨Z146,Z5459,Z146,Z146⟩,⟨Z1399,(R Z6436 u119 119),Z1399,Z1399⟩,⟨(R u112 Z2279 112),(R Z7097 u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3327,(R (R Z7562 u82 82) u119 119),Z3327,Z3327⟩⟩,⟨⟨Z522,Z5673,Z522,Z522⟩,⟨(R u32 Z1573 32),Z6574,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2473 112),(R (R (R Z7211 u74 74) u82 82) u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3614,Z7660,Z3614,Z3614⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z5930 u116 116),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z6744 u68 68) u119 119),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2785,(R (R Z7283 u74 74) u119 119),Z2785,Z2785⟩,⟨Z3871,(R Z7739 u98 98),Z3871,Z3871⟩⟩,⟨⟨Z1186,(R (R Z6218 u74 74) u119 119),Z1186,Z1186⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6843 u68 68) u98 98),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3051 u115 115),Z7395,(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z5118,Z7815,Z5118,Z5118⟩⟩⟩,⟨⟨⟨(R u70 (R u66 Z285 66) 70),Z5501,(R u70 (R u66 Z285 66) 70),(R u70 (R u66 Z285 66) 70)⟩,⟨(R u32 Z1430 32),(R Z6470 u116 116),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u77 Z2328 77),(R Z7124 u119 119),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3397,(R (R Z7591 u98 98) u116 116),Z3397,Z3397⟩⟩,⟨⟨Z567,Z5744,Z567,Z567⟩,⟨(R u32 Z1628 32),(R Z6608 u116 116),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u113 Z2515 113),(R Z7230 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3661,(R Z7682 u119 119),Z3661,Z3661⟩⟩,⟨⟨Z992,(R Z6002 u68 68),Z992,Z992⟩,⟨Z1930,(R (R Z6762 u68 68) u74 74),Z1930,Z1930⟩,⟨(R (R Z2887 u116 116) u119 119),(R Z7322 u98 98),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩,⟨Z4861,(R (R Z7759 u98 98) u119 119),Z4861,Z4861⟩⟩,⟨⟨(R u96 Z1235 96),Z6260,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2162,(R Z6861 u68 68),Z2162,Z2162⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7503 u82 82),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,⟨Z5241,(R (R Z7837 u116 116) u119 119),Z5241,Z5241⟩⟩⟩,⟨⟨⟨Z323,Z5559,Z323,Z323⟩,⟨(R Z1490 u13 13),Z6508,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u48 Z2359 48),(R Z7152 u116 116),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3462,(R Z7618 u116 116),Z3462,Z3462⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z5788,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u96 Z1655 96),Z6646,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u51 Z2636 51),(R Z7247 u74 74),(R u51 Z2636 51),(R u51 Z2636 51)⟩,⟨Z3733,(R Z7699 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z6126,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z2001,(R (R (R Z6802 u68 68) u82 82) u119 119),Z2001,Z2001⟩,⟨Z2959,Z7348,Z2959,Z2959⟩,⟨Z4964,(R Z7778 u119 119),Z4964,Z4964⟩⟩,⟨⟨(R Z1302 u81 81),(R (R Z6362 u82 82) u98 98),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2208,(R (R Z6880 u68 68) u119 119),Z2208,Z2208⟩,⟨Z3181,(R (R Z7523 u82 82) u98 98),Z3181,Z3181⟩,Z5345⟩⟩,⟨⟨⟨Z389,Z5614,Z389,Z389⟩,⟨(R u32 Z1521 32),(R (R Z6546 u98 98) u116 116),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2411 48),(R (R Z7178 u74 74) u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3522,(R Z7644 u98 98),Z3522,Z3522⟩⟩,⟨⟨(R u77 Z761 77),Z5833,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1796,(R Z6694 u119 119),Z1796,Z1796⟩,⟨Z2748,(R Z7264 u74 74),Z2748,Z2748⟩,⟨Z3831,(R (R Z7719 u116 116) u119 119),Z3831,Z3831⟩⟩,⟨⟨(R u70 Z1124 70),(R Z6182 u74 74),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u48 Z2044 48),(R (R Z6825 u68 68) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u51 Z3004 51),(R Z7371 u116 116),(R u51 Z3004 51),(R u51 Z3004 51)⟩,⟨Z5020,Z7794,Z5020,Z5020⟩⟩,⟨⟨(R (R Z1357 u74 74) u82 82),Z6404,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨Z2238,(R Z7051 u74 74),Z2238,Z2238⟩,⟨Z3264,(R (R Z7540 u82 82) u116 116),Z3264,Z3264⟩,Z5393⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z5413,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z1374,Z6414,Z1374,Z1374⟩,⟨(R u48 Z2247 48),(R Z7082 u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7548 u82 82) u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z478,Z5625,Z478,Z478⟩,⟨(R u32 Z1535 32),(R (R Z6554 u98 98) u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2433 112),(R Z7185 u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3555,(R Z7649 u98 98),Z3555,Z3555⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5857,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1821,Z6712,Z1821,Z1821⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7270 u74 74),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3854,Z7725,Z3854,Z3854⟩⟩,⟨⟨(R u70 Z1141 70),(R Z6192 u74 74),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u112 Z2064 112),(R Z6831 u68 68),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u51 Z3016 51),(R Z7379 u119 119),(R u51 Z3016 51),(R u51 Z3016 51)⟩,⟨Z5040,Z7800,Z5040,Z5040⟩⟩⟩,⟨⟨⟨Z159,Z5476,Z159,Z159⟩,⟨Z1404,(R Z6454 u98 98),Z1404,Z1404⟩,⟨(R u112 Z2287 112),(R Z7108 u98 98),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3340,Z7570,Z3340,Z3340⟩⟩,⟨⟨(R Z533 u9 9),Z5706,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1599 96),(R Z6586 u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2478 112),(R (R Z7217 u74 74) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3619,Z7668,Z3619,Z3619⟩⟩,⟨⟨(R u51 Z955 51),(R (R Z5974 u68 68) u82 82),(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1900,(R (R (R Z6750 u68 68) u74 74) u82 82),Z1900,Z1900⟩,⟨Z2795,(R (R Z7289 u74 74) u119 119),Z2795,Z2795⟩,⟨Z3878,(R (R Z7744 u98 98) u119 119),Z3878,Z3878⟩⟩,⟨⟨(R Z1197 u119 119),(R Z6230 u74 74),(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6849 u68 68),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3077,(R Z7492 u82 82),Z3077,Z3077⟩,⟨Z5158,(R Z7822 u116 116),Z5158,Z5158⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z5507,(R u70 Z293 70),(R u70 Z293 70)⟩,⟨(R u96 Z1445 96),(R Z6480 u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u77 Z2336 77),(R Z7132 u98 98),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3424,(R Z7601 u119 119),Z3424,Z3424⟩⟩,⟨⟨Z601,Z5751,Z601,Z601⟩,⟨(R u96 Z1644 96),Z6622,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z7235 u74 74),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3675,(R Z7688 u98 98),Z3675,Z3675⟩⟩,⟨⟨Z1005,(R Z6018 u68 68),Z1005,Z1005⟩,⟨(R u70 Z1954 70),(R Z6772 u68 68),(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R u113 Z2927 113),Z7330,(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4882,(R (R Z7765 u98 98) u119 119),Z4882,Z4882⟩⟩,⟨⟨(R u96 Z1247 96),(R Z6278 u119 119),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2185 u74 74),(R (R Z6869 u68 68) u116 116),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3147,(R Z7510 u82 82),Z3147,Z3147⟩,⟨Z5269,(R Z7843 u119 119),Z5269,Z5269⟩⟩⟩,⟨⟨⟨Z346,Z5577,Z346,Z346⟩,⟨Z1501,(R Z6518 u119 119),Z1501,Z1501⟩,⟨(R u112 Z2376 112),(R (R Z7159 u116 116) u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3489,(R Z7623 u119 119),Z3489,Z3489⟩⟩,⟨⟨(R (R Z693 u6 6) u13 13),Z5807,(R (R Z693 u6 6) u13 13),(R (R Z693 u6 6) u13 13)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6658 u116 116) u119 119),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨Z2647,(R (R Z7252 u74 74) u98 98),Z2647,Z2647⟩,⟨Z3760,Z7705,Z3760,Z3760⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z6143,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z2014,(R Z6811 u68 68),Z2014,Z2014⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7354 u98 98),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z4985,(R (R Z7783 u116 116) u119 119),Z4985,Z4985⟩⟩,⟨⟨Z1314,(R (R Z6380 u82 82) u116 116),Z1314,Z1314⟩,⟨Z2224,(R (R Z7039 u74 74) u82 82),Z2224,Z2224⟩,⟨Z3206,(R (R Z7528 u82 82) u98 98),Z3206,Z3206⟩,Z5369⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5417,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1381,Z6422,Z1381,Z1381⟩,⟨(R u48 Z2259 48),(R Z7086 u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3317,(R (R (R Z7553 u82 82) u116 116) u119 119),Z3317,Z3317⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5637,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1549 96),(R Z6564 u98 98),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2437 112),(R (R Z7204 u74 74) u82 82),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3561,Z7653,Z3561,Z3561⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5866,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1839,(R Z6736 u68 68),Z1839,Z1839⟩,⟨Z2772,(R Z7275 u74 74),Z2772,Z2772⟩,⟨Z3862,Z7730,Z3862,Z3862⟩⟩,⟨⟨Z1161,(R Z6204 u74 74),Z1161,Z1161⟩,⟨(R u112 Z2074 112),(R (R Z6835 u68 68) u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3035,(R Z7386 u116 116),Z3035,Z3035⟩,⟨Z5063,(R (R Z7804 u116 116) u119 119),Z5063,Z5063⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z5480,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z1409,Z6459,Z1409,Z1409⟩,⟨Z2306,Z7115,Z2306,Z2306⟩,⟨Z3359,(R Z7574 u119 119),Z3359,Z3359⟩⟩,⟨⟨Z544,Z5728,Z544,Z544⟩,⟨(R u96 Z1603 96),Z6596,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2482 112),(R (R Z7223 u74 74) u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3635,(R Z7673 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z5984 u68 68),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R (R Z6754 u68 68) u74 74) u98 98),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u51 Z2805 51),(R Z7309 u82 82),(R u51 Z2805 51),(R u51 Z2805 51)⟩,⟨Z4758,(R Z7749 u98 98),Z4758,Z4758⟩⟩,⟨⟨(R u32 Z1210 32),Z6244,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2138,(R Z6853 u68 68),Z2138,Z2138⟩,⟨(R Z3103 u116 116),(R Z7496 u82 82),(R Z3103 u116 116),(R Z3103 u116 116)⟩,⟨Z5164,(R Z7827 u119 119),Z5164,Z5164⟩⟩⟩,⟨⟨⟨Z303,Z5518,Z303,Z303⟩,⟨(R u96 Z1456 96),Z6490,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u77 Z2340 77),(R Z7136 u98 98),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3434,Z7610,Z3434,Z3434⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5764,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨(R u96 Z1648 96),(R Z6630 u116 116),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7240 u74 74),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,⟨Z3699,(R Z7692 u98 98),Z3699,Z3699⟩⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u116 116),(R Z6102 u74 74),(R (R (R Z1038 u68 68) u82 82) u116 116),(R (R (R Z1038 u68 68) u82 82) u116 116)⟩,⟨(R u70 Z1966 70),(R (R Z6794 u68 68) u82 82),(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R u113 Z2934 113),(R Z7339 u119 119),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z4927,(R Z7770 u116 116),Z4927,Z4927⟩⟩,⟨⟨(R (R Z1275 u9 9) u17 17),Z6292,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2189,(R (R Z6873 u68 68) u116 116),Z2189,Z2189⟩,⟨Z3154,(R Z7515 u82 82),Z3154,Z3154⟩,⟨Z5275,(R Z7851 u119 119),Z5275,Z5275⟩⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5582,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1507,Z6528,Z1507,Z1507⟩,⟨(R u112 Z2387 112),(R Z7167 u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3496,(R Z7633 u98 98),Z3496,Z3496⟩⟩,⟨⟨(R u77 (R u70 Z706 70) 77),Z5813,(R u77 (R u70 Z706 70) 77),(R u77 (R u70 Z706 70) 77)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6668 u116 116),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2713 113),(R Z7257 u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3799,Z7710,Z3799,Z3799⟩⟩,⟨⟨Z1095,(R Z6154 u119 119),Z1095,Z1095⟩,⟨(R Z2024 u119 119),(R Z6816 u68 68),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2991,(R Z7360 u98 98),Z2991,Z2991⟩,⟨Z5001,(R Z7787 u119 119),Z5001,Z5001⟩⟩,⟨⟨Z1325,(R (R Z6388 u82 82) u119 119),Z1325,Z1325⟩,⟨Z2229,(R (R Z7043 u74 74) u98 98),Z2229,Z2229⟩,⟨Z3222,(R Z7532 u82 82),Z3222,Z3222⟩,Z5374⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z5434,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1395,Z6430,Z1395,Z1395⟩,⟨(R u112 Z2273 112),(R Z7092 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3323,(R (R Z7557 u82 82) u119 119),Z3323,Z3323⟩⟩,⟨⟨Z519,Z5658,Z519,Z519⟩,⟨(R u96 Z1559 96),Z6569,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2465 48),(R (R Z7208 u74 74) u82 82),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3579,Z7657,Z3579,Z3579⟩⟩,⟨⟨Z894,Z5872,Z894,Z894⟩,⟨(R (R (R Z1870 u68 68) u98 98) u116 116),(R Z6741 u68 68),(R (R (R Z1870 u68 68) u98 98) u116 116),(R (R (R Z1870 u68 68) u98 98) u116 116)⟩,⟨Z2782,(R (R Z7280 u74 74) u116 116),Z2782,Z2782⟩,⟨Z3868,(R Z7736 u98 98),Z3868,Z3868⟩⟩,⟨⟨Z1177,(R (R Z6212 u74 74) u116 116),Z1177,Z1177⟩,⟨(R (R Z2105 u9 9) u33 33),(R (R Z6839 u68 68) u98 98),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3047 u115 115),(R Z7392 u119 119),(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z5093,(R Z7812 u119 119),Z5093,Z5093⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5491,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1419 32),Z6464,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2319 u13 13),Z7121,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3393,(R Z7584 u119 119),Z3393,Z3393⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5737,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1607 96),(R Z6605 u116 116),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2487 112),(R Z7227 u74 74),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3651,(R Z7678 u119 119),Z3651,Z3651⟩⟩,⟨⟨Z989,(R Z5994 u68 68),Z989,Z989⟩,⟨Z1924,(R (R (R Z6758 u68 68) u74 74) u116 116),Z1924,Z1924⟩,⟨Z2864,(R (R Z7314 u82 82) u116 116),Z2864,Z2864⟩,⟨Z4825,(R (R Z7756 u98 98) u116 116),Z4825,Z4825⟩⟩,⟨⟨(R u32 Z1221 32),(R Z6254 u98 98),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2154,(R Z6858 u68 68),Z2154,Z2154⟩,⟨Z3109,(R Z7500 u82 82),Z3109,Z3109⟩,⟨Z5234,Z7832,Z5234,Z5234⟩⟩⟩,⟨⟨⟨Z309,Z5547,Z309,Z309⟩,⟨Z1477,Z6502,Z1477,Z1477⟩,⟨(R u48 Z2350 48),Z7142,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3455,Z7615,Z3455,Z3455⟩⟩,⟨⟨(R u77 Z660 77),Z5784,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u96 Z1652 96),Z6636,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R Z7244 u74 74) u119 119),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3706,(R Z7696 u98 98),Z3706,Z3706⟩⟩,⟨⟨Z1044,Z6120,Z1044,Z1044⟩,⟨Z1989,(R (R Z6798 u68 68) u82 82),Z1989,Z1989⟩,⟨Z2942,Z7345,Z2942,Z2942⟩,⟨Z4942,Z7775,Z4942,Z4942⟩⟩,⟨⟨Z1281,(R Z6356 u82 82),Z1281,Z1281⟩,⟨Z2203,(R Z6877 u68 68),Z2203,Z2203⟩,⟨Z3158,(R Z7520 u82 82),Z3158,Z3158⟩,Z5336⟩⟩,⟨⟨⟨(R Z377 u6 6),Z5606,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u77 Z1511 77),(R Z6540 u98 98),(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u48 Z2402 48),(R (R Z7174 u74 74) u82 82),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3510,(R Z7639 u119 119),Z3510,Z3510⟩⟩,⟨⟨(R Z747 u13 13),Z5830,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u51 Z1775 51),Z6684,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u113 Z2726 113),(R (R Z7261 u74 74) u119 119),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3823,Z7715,Z3823,Z3823⟩⟩,⟨⟨Z1108,(R Z6170 u74 74),Z1108,Z1108⟩,⟨(R Z2029 u119 119),(R Z6822 u68 68),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2997,(R Z7366 u119 119),Z2997,Z2997⟩,⟨Z5014,(R Z7791 u119 119),Z5014,Z5014⟩⟩,⟨⟨(R (R Z1354 u74 74) u82 82),(R Z6398 u82 82),(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2235,(R Z7048 u74 74),Z2235,Z2235⟩,⟨Z3260,(R Z7537 u82 82),Z3260,Z3260⟩,Z5381⟩⟩⟩,⟨⟨⟨⟨Z147,Z5460,Z147,Z147⟩,⟨Z1400,Z6442,Z1400,Z1400⟩,⟨(R u112 Z2280 112),Z7098,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3328,(R (R Z7563 u82 82) u119 119),Z3328,Z3328⟩⟩,⟨⟨Z529,Z5674,Z529,Z529⟩,⟨(R u32 Z1575 32),Z6576,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2474 112),(R (R Z7212 u74 74) u82 82),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3615,(R Z7661 u116 116),Z3615,Z3615⟩⟩,⟨⟨Z936,(R Z5938 u119 119),Z936,Z936⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6745 u68 68),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2786,(R Z7284 u74 74),Z2786,Z2786⟩,⟨Z3872,(R Z7740 u98 98),Z3872,Z3872⟩⟩,⟨⟨Z1188,(R (R Z6220 u74 74) u119 119),Z1188,Z1188⟩,⟨Z2110,(R (R (R Z6844 u68 68) u98 98) u119 119),Z2110,Z2110⟩,⟨Z3052,Z7397,Z3052,Z3052⟩,⟨Z5123,(R Z7818 u116 116),Z5123,Z5123⟩⟩⟩,⟨⟨⟨(R u70 (R u66 Z286 66) 70),Z5502,(R u70 (R u66 Z286 66) 70),(R u70 (R u66 Z286 66) 70)⟩,⟨(R u32 Z1431 32),(R Z6472 u116 116),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2329,Z7125,Z2329,Z2329⟩,⟨Z3412,(R (R Z7593 u98 98) u119 119),Z3412,Z3412⟩⟩,⟨⟨Z569,Z5745,Z569,Z569⟩,⟨(R u32 Z1629 32),(R Z6614 u119 119),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R Z7231 u74 74),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3665,(R Z7683 u119 119),Z3665,Z3665⟩⟩,⟨⟨Z993,(R (R Z6006 u68 68) u116 116),Z993,Z993⟩,⟨(R Z1948 u6 6),(R (R Z6765 u68 68) u82 82),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨(R (R Z2891 u116 116) u119 119),Z7324,(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩,⟨Z4862,(R Z7760 u98 98),Z4862,Z4862⟩⟩,⟨⟨(R u96 Z1236 96),Z6267,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2165,(R (R Z6863 u68 68) u116 116),Z2165,Z2165⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7504 u82 82),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,⟨Z5248,(R (R Z7838 u116 116) u119 119),Z5248,Z5248⟩⟩⟩,⟨⟨⟨Z326,Z5565,Z326,Z326⟩,⟨Z1497,(R Z6510 u116 116),Z1497,Z1497⟩,⟨(R u48 Z2361 48),Z7153,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3463,(R (R Z7619 u116 116) u119 119),Z3463,Z3463⟩⟩,⟨⟨(R u77 (R (R Z669 u69 69) u73 73) 77),Z5792,(R u77 (R (R Z669 u69 69) u73 73) 77),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u96 Z1656 96),Z6647,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u51 Z2637 51),(R (R Z7248 u74 74) u98 98),(R u51 Z2637 51),(R u51 Z2637 51)⟩,⟨Z3735,(R Z7701 u119 119),Z3735,Z3735⟩⟩,⟨⟨(R (R Z1065 u17 17) u53 53),(R Z6130 u98 98),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z2002,(R (R Z6803 u68 68) u82 82),Z2002,Z2002⟩,⟨Z2962,(R Z7349 u119 119),Z2962,Z2962⟩,⟨Z4969,Z7779,Z4969,Z4969⟩⟩,⟨⟨(R (R Z1304 u73 73) u81 81),(R (R Z6364 u82 82) u98 98),(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨Z2209,(R Z6881 u68 68),Z2209,Z2209⟩,⟨Z3182,(R (R Z7524 u82 82) u98 98),Z3182,Z3182⟩,Z5362⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5618,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1531 32),(R (R Z6548 u98 98) u116 116),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2428 112),(R Z7180 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3524,(R Z7645 u98 98),Z3524,Z3524⟩⟩,⟨⟨(R u77 Z764 77),Z5841,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6696 u119 119),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2749,(R Z7265 u74 74),Z2749,Z2749⟩,⟨Z3842,(R Z7720 u116 116),Z3842,Z3842⟩⟩,⟨⟨Z1125,(R Z6184 u74 74),Z1125,Z1125⟩,⟨(R u48 Z2045 48),(R Z6827 u68 68),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3005,Z7374,Z3005,Z3005⟩,⟨Z5025,Z7796,Z5025,Z5025⟩⟩,⟨⟨(R (R Z1358 u74 74) u82 82),Z6406,(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨Z2239,Z7055,Z2239,Z2239⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7542 u82 82) u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5394⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z5414,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1375,Z6418,Z1375,Z1375⟩,⟨(R u48 Z2253 48),(R Z7083 u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7549 u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5634,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1546 96),(R (R Z6556 u98 98) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2434 112),(R Z7186 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3557,(R Z7650 u98 98),Z3557,Z3557⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5858,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1822,(R Z6732 u68 68),Z1822,Z1822⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z7272 u74 74) u116 116),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3859,(R Z7727 u119 119),Z3859,Z3859⟩⟩,⟨⟨(R Z1143 u82 82),(R (R Z6194 u74 74) u98 98),(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨(R u112 Z2065 112),(R Z6832 u68 68),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u51 Z3017 51),(R Z7383 u116 116),(R u51 Z3017 51),(R u51 Z3017 51)⟩,⟨Z5052,Z7801,Z5052,Z5052⟩⟩⟩,⟨⟨⟨Z160,Z5477,Z160,Z160⟩,⟨Z1406,(R Z6455 u98 98),Z1406,Z1406⟩,⟨Z2292,Z7111,Z2292,Z2292⟩,⟨Z3351,Z7571,Z3351,Z3351⟩⟩,⟨⟨(R Z534 u9 9),Z5713,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1600 96),(R Z6588 u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2479 112),(R Z7220 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3620,(R Z7669 u119 119),Z3620,Z3620⟩⟩,⟨⟨(R u51 Z956 51),(R Z5978 u68 68),(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1905,(R (R Z6751 u68 68) u74 74),Z1905,Z1905⟩,⟨Z2796,(R Z7290 u74 74),Z2796,Z2796⟩,⟨Z3881,(R Z7746 u98 98),Z3881,Z3881⟩⟩,⟨⟨(R Z1198 u119 119),(R Z6232 u74 74),(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R Z6850 u68 68) u116 116),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3078,(R Z7493 u82 82),Z3078,Z3078⟩,⟨Z5159,(R Z7823 u119 119),Z5159,Z5159⟩⟩⟩,⟨⟨⟨(R u70 (R Z297 u69 69) 70),Z5511,(R u70 (R Z297 u69 69) 70),(R u70 (R Z297 u69 69) 70)⟩,⟨(R u96 Z1450 96),Z6484,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u77 Z2337 77),(R (R Z7133 u98 98) u119 119),(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3427,Z7605,Z3427,Z3427⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z5757,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨(R u96 Z1645 96),Z6624,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z7236 u74 74),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3680,(R Z7689 u98 98),Z3680,Z3680⟩⟩,⟨⟨Z1014,(R Z6020 u68 68),Z1014,Z1014⟩,⟨Z1958,(R (R Z6773 u68 68) u116 116),Z1958,Z1958⟩,⟨(R u113 Z2928 113),Z7332,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z4911,(R Z7767 u98 98),Z4911,Z4911⟩⟩,⟨⟨Z1250,(R Z6280 u119 119),Z1250,Z1250⟩,⟨(R (R Z2186 u74 74) u98 98),(R (R (R Z6870 u68 68) u116 116) u119 119),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3150,(R Z7511 u82 82),Z3150,Z3150⟩,⟨Z5270,(R Z7844 u119 119),Z5270,Z5270⟩⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5579,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u77 Z1502 77),(R Z6520 u119 119),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2377 112),(R Z7160 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3491,(R Z7627 u119 119),Z3491,Z3491⟩⟩,⟨⟨(R (R Z695 u6 6) u13 13),Z5809,(R (R Z695 u6 6) u13 13),(R (R Z695 u6 6) u13 13)⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z6660 u116 116) u119 119),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2648,(R (R (R Z7253 u74 74) u98 98) u119 119),Z2648,Z2648⟩,⟨Z3761,(R Z7706 u116 116),Z3761,Z3761⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z6146 u116 116),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z2016,(R (R Z6812 u68 68) u116 116),Z2016,Z2016⟩,⟨Z2978,(R (R Z7356 u98 98) u116 116),Z2978,Z2978⟩,⟨Z4989,(R Z7784 u116 116),Z4989,Z4989⟩⟩,⟨⟨Z1315,(R Z6382 u82 82),Z1315,Z1315⟩,⟨Z2225,(R Z7040 u74 74),Z2225,Z2225⟩,⟨Z3207,(R (R Z7529 u82 82) u98 98),Z3207,Z3207⟩,Z5370⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5423,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1385,Z6423,Z1385,Z1385⟩,⟨(R u48 Z2260 48),(R Z7087 u82 82),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3319,(R (R Z7554 u82 82) u116 116),Z3319,Z3319⟩⟩,⟨⟨Z512,Z5644,Z512,Z512⟩,⟨(R u96 Z1556 96),(R Z6565 u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2457 48),(R (R (R Z7205 u74 74) u82 82) u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3572,(R Z7654 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5867,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1843,(R Z6737 u68 68),Z1843,Z1843⟩,⟨Z2778,(R Z7276 u74 74),Z2778,Z2778⟩,⟨Z3864,Z7732,Z3864,Z3864⟩⟩,⟨⟨Z1164,(R Z6206 u74 74),Z1164,Z1164⟩,⟨(R u112 Z2076 112),(R Z6836 u68 68),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3041,(R Z7387 u116 116),Z3041,Z3041⟩,⟨Z5075,(R Z7805 u116 116),Z5075,Z5075⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z5484,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z1411,Z6461,Z1411,Z1411⟩,⟨Z2312,Z7116,Z2312,Z2312⟩,⟨Z3384,Z7576,Z3384,Z3384⟩⟩,⟨⟨Z557,Z5729,Z557,Z557⟩,⟨(R u96 Z1604 96),Z6600,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2483 112),(R Z7224 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3637,(R (R Z7674 u116 116) u119 119),Z3637,Z3637⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z5986 u68 68),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1920 u69 69) u97 97),(R (R Z6755 u68 68) u74 74),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2807,(R (R Z7310 u82 82) u98 98),Z2807,Z2807⟩,⟨Z4774,(R (R Z7750 u98 98) u119 119),Z4774,Z4774⟩⟩,⟨⟨(R u32 Z1212 32),Z6248,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2144,(R Z6855 u68 68),Z2144,Z2144⟩,⟨(R Z3104 u116 116),(R (R Z7497 u82 82) u119 119),(R Z3104 u116 116),(R Z3104 u116 116)⟩,⟨Z5198,(R Z7828 u119 119),Z5198,Z5198⟩⟩⟩,⟨⟨⟨Z304,Z5538,Z304,Z304⟩,⟨(R u96 Z1457 96),Z6492,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u77 Z2341 77),Z7138,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3451,(R Z7612 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u77 Z647 77),Z5765,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1649 96),(R Z6632 u116 116),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7241 u74 74),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,⟨Z3701,(R (R Z7693 u98 98) u119 119),Z3701,Z3701⟩⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u116 116),Z6106,(R (R (R Z1039 u68 68) u82 82) u116 116),(R (R (R Z1039 u68 68) u82 82) u116 116)⟩,⟨(R u70 Z1970 70),(R (R Z6795 u68 68) u82 82),(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u113 Z2936 113),Z7341,(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z4928,Z7771,Z4928,Z4928⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6350 u82 82),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2191,(R (R Z6874 u68 68) u119 119),Z2191,Z2191⟩,⟨Z3155,(R (R Z7516 u82 82) u116 116),Z3155,Z3155⟩,Z5278⟩⟩,⟨⟨⟨Z353,Z5592,Z353,Z353⟩,⟨(R u77 Z1508 77),Z6532,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2388 112),(R Z7168 u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3498,Z7634,Z3498,Z3498⟩⟩,⟨⟨Z724,Z5814,Z724,Z724⟩,⟨Z1765,(R Z6672 u116 116),Z1765,Z1765⟩,⟨(R u113 Z2714 113),(R Z7258 u74 74),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3810,(R Z7712 u116 116),Z3810,Z3810⟩⟩,⟨⟨Z1096,(R Z6156 u119 119),Z1096,Z1096⟩,⟨(R Z2026 u119 119),(R Z6818 u68 68),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2993,(R Z7361 u98 98),Z2993,Z2993⟩,⟨Z5008,Z7788,Z5008,Z5008⟩⟩,⟨⟨Z1327,(R Z6390 u82 82),Z1327,Z1327⟩,⟨Z2230,(R Z7044 u74 74),Z2230,Z2230⟩,⟨Z3225,(R (R Z7533 u82 82) u116 116),Z3225,Z3225⟩,Z5375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z5439,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1396,Z6432,Z1396,Z1396⟩,⟨(R u112 Z2274 112),(R Z7093 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3325,(R Z7559 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z520,Z5661,Z520,Z520⟩,⟨(R u96 Z1560 96),Z6570,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2471 48),(R (R (R Z7209 u74 74) u82 82) u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3589,Z7658,Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R Z5887 u74 74),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1871,(R (R Z6742 u68 68) u116 116),Z1871,Z1871⟩,⟨Z2783,(R (R Z7281 u74 74) u116 116),Z2783,Z2783⟩,⟨Z3869,(R (R Z7737 u98 98) u119 119),Z3869,Z3869⟩⟩,⟨⟨Z1180,(R Z6214 u74 74),Z1180,Z1180⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z6840 u68 68) u98 98),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z3049 u115 115),(R Z7393 u119 119),(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z5105,(R Z7813 u119 119),Z5105,Z5105⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5492,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u32 Z1420 32),Z6466,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2326,(R Z7122 u116 116),Z2326,Z2326⟩,⟨Z3394,(R Z7589 u98 98),Z3394,Z3394⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5741,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1608 96),(R Z6606 u116 116),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2507 113),(R (R Z7228 u74 74) u98 98),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3654,Z7679,Z3654,Z3654⟩⟩,⟨⟨Z990,(R Z5998 u68 68),Z990,Z990⟩,⟨Z1925,(R (R (R Z6760 u68 68) u74 74) u119 119),Z1925,Z1925⟩,⟨Z2865,(R (R Z7316 u82 82) u119 119),Z2865,Z2865⟩,⟨Z4831,(R (R Z7757 u98 98) u116 116),Z4831,Z4831⟩⟩,⟨⟨(R u96 Z1229 96),(R Z6256 u98 98),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2156,(R (R Z6859 u68 68) u119 119),Z2156,Z2156⟩,⟨Z3115,(R Z7501 u82 82),Z3115,Z3115⟩,⟨Z5235,(R (R Z7833 u116 116) u119 119),Z5235,Z5235⟩⟩⟩,⟨⟨⟨Z314,Z5548,Z314,Z314⟩,⟨Z1479,Z6504,Z1479,Z1479⟩,⟨(R u48 Z2351 48),Z7143,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3456,Z7616,Z3456,Z3456⟩⟩,⟨⟨(R u77 (R (R Z665 u69 69) u73 73) 77),Z5785,(R u77 (R (R Z665 u69 69) u73 73) 77),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R u96 Z1653 96),(R Z6640 u119 119),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u51 Z2633 51),(R Z7245 u74 74),(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3708,Z7697,Z3708,Z3708⟩⟩,⟨⟨Z1050,Z6122,Z1050,Z1050⟩,⟨Z1990,(R (R (R Z6800 u68 68) u82 82) u116 116),Z1990,Z1990⟩,⟨Z2946,Z7346,Z2946,Z2946⟩,⟨Z4956,(R Z7776 u116 116),Z4956,Z4956⟩⟩,⟨⟨Z1284,(R Z6358 u82 82),Z1284,Z1284⟩,⟨Z2204,(R (R Z6878 u68 68) u119 119),Z2204,Z2204⟩,⟨Z3163,(R Z7521 u82 82),Z3163,Z3163⟩,Z5337⟩⟩,⟨⟨⟨(R u70 Z382 70),Z5610,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u77 Z1512 77),(R Z6542 u98 98),(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u48 Z2404 48),(R Z7175 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3517,Z7641,Z3517,Z3517⟩⟩,⟨⟨(R Z748 u13 13),Z5831,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u51 Z1785 51),Z6688,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R Z2731 u119 119),(R Z7262 u74 74),(R Z2731 u119 119),(R Z2731 u119 119)⟩,⟨Z3829,Z7716,Z3829,Z3829⟩⟩,⟨⟨Z1113,(R (R Z6178 u74 74) u82 82),Z1113,Z1113⟩,⟨(R u48 Z2038 48),(R (R Z6823 u68 68) u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2998,Z7369,Z2998,Z2998⟩,⟨Z5015,(R Z7792 u119 119),Z5015,Z5015⟩⟩,⟨⟨(R Z1355 u82 82),(R Z6400 u82 82),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2236,(R (R Z7049 u74 74) u119 119),Z2236,Z2236⟩,⟨(R Z3261 u119 119),(R Z7538 u82 82),(R Z3261 u119 119),(R Z3261 u119 119)⟩,Z5386⟩⟩⟩,⟨⟨⟨⟨Z149,Z5462,Z149,Z149⟩,⟨Z1401,Z6444,Z1401,Z1401⟩,⟨(R u112 Z2281 112),Z7100,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3333,(R Z7564 u82 82),Z3333,Z3333⟩⟩,⟨⟨Z530,Z5677,Z530,Z530⟩,⟨(R u32 Z1578 32),(R Z6577 u116 116),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2475 112),(R (R Z7213 u74 74) u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3616,(R Z7663 u119 119),Z3616,Z3616⟩⟩,⟨⟨(R u51 Z945 51),(R Z5958 u68 68),(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6746 u68 68),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u51 Z2792 51),(R Z7285 u74 74),(R u51 Z2792 51),(R u51 Z2792 51)⟩,⟨Z3873,(R Z7741 u98 98),Z3873,Z3873⟩⟩,⟨⟨Z1191,(R Z6222 u74 74),Z1191,Z1191⟩,⟨Z2121,(R (R Z6846 u68 68) u98 98),Z2121,Z2121⟩,⟨Z3054,(R Z7489 u82 82),Z3054,Z3054⟩,⟨Z5128,(R (R Z7819 u116 116) u119 119),Z5128,Z5128⟩⟩⟩,⟨⟨⟨(R u70 (R u66 Z290 66) 70),Z5503,(R u70 (R u66 Z290 66) 70),(R u70 (R u66 Z290 66) 70)⟩,⟨(R u32 Z1432 32),Z6476,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u77 Z2330 77),Z7126,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3417,(R Z7594 u98 98),Z3417,Z3417⟩⟩,⟨⟨Z573,Z5747,Z573,Z573⟩,⟨(R u32 Z1632 32),(R Z6616 u119 119),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2553 113),(R (R Z7232 u74 74) u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3666,(R Z7684 u119 119),Z3666,Z3666⟩⟩,⟨⟨Z999,(R (R Z6008 u68 68) u116 116),Z999,Z999⟩,⟨(R Z1949 u6 6),(R Z6766 u68 68),(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨(R Z2892 u116 116),Z7325,(R Z2892 u116 116),(R Z2892 u116 116)⟩,⟨Z4866,(R Z7761 u98 98),Z4866,Z4866⟩⟩,⟨⟨(R u96 Z1238 96),Z6268,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2168,(R Z6864 u68 68),Z2168,Z2168⟩,⟨Z3134,(R Z7505 u82 82),Z3134,Z3134⟩,⟨Z5249,(R (R Z7839 u116 116) u119 119),Z5249,Z5249⟩⟩⟩,⟨⟨⟨Z334,Z5568,Z334,Z334⟩,⟨(R u77 Z1498 77),(R Z6512 u116 116),(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u48 Z2363 48),(R Z7154 u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3465,(R Z7620 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u77 (R (R Z670 u69 69) u73 73) 77),Z5796,(R u77 (R (R Z670 u69 69) u73 73) 77),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u96 Z1657 96),Z6648,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u51 Z2638 51),(R (R Z7249 u74 74) u98 98),(R u51 Z2638 51),(R u51 Z2638 51)⟩,⟨Z3756,Z7702,Z3756,Z3756⟩⟩,⟨⟨(R (R Z1067 u17 17) u53 53),(R Z6132 u98 98),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z2004,(R (R Z6804 u68 68) u82 82),Z2004,Z2004⟩,⟨Z2965,Z7350,Z2965,Z2965⟩,⟨Z4979,Z7780,Z4979,Z4979⟩⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R Z6370 u82 82),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2217,(R Z6882 u68 68),Z2217,Z2217⟩,⟨Z3184,(R (R (R Z7525 u82 82) u98 98) u116 116),Z3184,Z3184⟩,Z5363⟩⟩,⟨⟨⟨Z471,Z5621,Z471,Z471⟩,⟨(R u32 Z1532 32),(R Z6549 u98 98),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2429 112),(R (R Z7182 u74 74) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3525,(R (R Z7646 u98 98) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u77 Z765 77),Z5847,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z6700 u119 119),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2750,(R (R Z7266 u74 74) u116 116),Z2750,Z2750⟩,⟨Z3847,(R Z7721 u116 116),Z3847,Z3847⟩⟩,⟨⟨(R u70 Z1129 70),(R Z6186 u74 74),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R u48 Z2050 48),(R Z6828 u68 68),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3006,Z7375,Z3006,Z3006⟩,⟨Z5027,(R Z7797 u116 116),Z5027,Z5027⟩⟩,⟨⟨(R (R Z1359 u74 74) u82 82),Z6408,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2240,Z7057,Z2240,Z2240⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7543 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5395⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z90 1),Z5415,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1376,Z6420,Z1376,Z1376⟩,⟨(R u48 Z2254 48),(R Z7084 u82 82),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7551 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5635,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1547 96),(R Z6560 u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2435 112),(R (R Z7202 u74 74) u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3559,(R Z7651 u98 98),Z3559,Z3559⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5860,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1831,(R (R Z6734 u68 68) u82 82),Z1831,Z1831⟩,⟨Z2768,(R Z7273 u74 74),Z2768,Z2768⟩,⟨Z3860,(R Z7728 u119 119),Z3860,Z3860⟩⟩,⟨⟨Z1148,(R (R Z6196 u74 74) u98 98),Z1148,Z1148⟩,⟨(R u112 Z2067 112),(R (R Z6833 u68 68) u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u51 Z3019 51),(R (R Z7384 u116 116) u119 119),(R u51 Z3019 51),(R u51 Z3019 51)⟩,⟨Z5053,Z7802,Z5053,Z5053⟩⟩⟩,⟨⟨⟨Z161,Z5478,Z161,Z161⟩,⟨Z1407,(R Z6456 u98 98),Z1407,Z1407⟩,⟨Z2295,(R Z7112 u116 116),Z2295,Z2295⟩,⟨Z3352,(R Z7572 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z536 u9 9),Z5714,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1601 96),Z6592,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2480 112),(R (R Z7221 u74 74) u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3632,Z7670,Z3632,Z3632⟩⟩,⟨⟨(R Z957 u17 17),(R Z5982 u68 68),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1911,(R (R Z6752 u68 68) u74 74),Z1911,Z1911⟩,⟨Z2797,(R Z7291 u74 74),Z2797,Z2797⟩,⟨Z3884,(R Z7747 u98 98),Z3884,Z3884⟩⟩,⟨⟨(R Z1199 u119 119),(R Z6238 u82 82),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6851 u68 68),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3081,(R Z7494 u82 82),Z3081,Z3081⟩,⟨Z5160,Z7824,Z5160,Z5160⟩⟩⟩,⟨⟨⟨Z300,Z5512,Z300,Z300⟩,⟨(R u96 Z1451 96),Z6486,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2338,(R Z7134 u98 98),Z2338,Z2338⟩,⟨Z3432,(R Z7606 u116 116),Z3432,Z3432⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z5759,(R (R Z613 u68 68) u74 74),(R (R Z613 u68 68) u74 74)⟩,⟨(R u96 Z1646 96),Z6626,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u51 (R u49 Z2579 49) 51),(R (R Z7238 u74 74) u98 98),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,⟨Z3688,(R Z7690 u98 98),Z3688,Z3688⟩⟩,⟨⟨(R (R Z1036 u68 68) u82 82),(R Z6022 u68 68),(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨(R u70 Z1959 70),(R (R Z6775 u68 68) u119 119),(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u113 Z2930 113),Z7334,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z4919,(R Z7768 u98 98),Z4919,Z4919⟩⟩,⟨⟨Z1254,Z6282,Z1254,Z1254⟩,⟨(R (R Z2187 u74 74) u98 98),(R (R Z6871 u68 68) u116 116),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3152,(R (R Z7512 u82 82) u98 98),Z3152,Z3152⟩,⟨Z5271,(R Z7845 u119 119),Z5271,Z5271⟩⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5580,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1503,Z6522,Z1503,Z1503⟩,⟨(R u112 Z2385 112),(R Z7161 u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3493,(R Z7628 u119 119),Z3493,Z3493⟩⟩,⟨⟨(R Z697 u6 6),Z5811,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6662 u116 116),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R Z2654 u50 50),(R (R Z7254 u74 74) u98 98),(R Z2654 u50 50),(R Z2654 u50 50)⟩,⟨Z3763,Z7707,Z3763,Z3763⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z6148 u116 116),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z2018,(R Z6813 u68 68),Z2018,Z2018⟩,⟨Z2987,(R Z7357 u98 98),Z2987,Z2987⟩,⟨Z4992,(R Z7785 u116 116),Z4992,Z4992⟩⟩,⟨⟨Z1316,(R Z6384 u82 82),Z1316,Z1316⟩,⟨Z2226,(R Z7041 u74 74),Z2226,Z2226⟩,⟨Z3208,(R (R Z7530 u82 82) u98 98),Z3208,Z3208⟩,Z5371⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5427,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1388,(R Z6426 u116 116),Z1388,Z1388⟩,⟨(R u48 Z2261 48),(R (R Z7089 u82 82) u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3321,(R (R Z7555 u82 82) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z517,Z5645,Z517,Z517⟩,⟨(R u96 Z1557 96),(R Z6567 u98 98),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2458 48),(R (R Z7206 u74 74) u82 82),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3575,Z7655,Z3575,Z3575⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5869,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1865 u98 98) u116 116),(R (R Z6738 u68 68) u98 98),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2779,(R (R Z7278 u74 74) u116 116),Z2779,Z2779⟩,⟨Z3865,(R Z7733 u98 98),Z3865,Z3865⟩⟩,⟨⟨Z1167,(R Z6208 u74 74),Z1167,Z1167⟩,⟨Z2083,(R Z6837 u68 68),Z2083,Z2083⟩,⟨Z3044,(R Z7388 u119 119),Z3044,Z3044⟩,⟨Z5078,(R Z7806 u116 116),Z5078,Z5078⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z5486,(R Z165 u2 2),(R Z165 u2 2)⟩,⟨Z1413,Z6462,Z1413,Z1413⟩,⟨(R Z2317 u13 13),(R Z7118 u98 98),(R Z2317 u13 13),(R Z2317 u13 13)⟩,⟨Z3385,Z7581,Z3385,Z3385⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5730,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1605 96),Z6602,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2484 112),(R Z7225 u74 74),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3639,(R Z7675 u116 116),Z3639,Z3639⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z5990 u68 68) u98 98),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z6756 u68 68) u74 74),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2841,(R Z7311 u82 82),Z2841,Z2841⟩,⟨Z4789,(R (R Z7754 u98 98) u116 116),Z4789,Z4789⟩⟩,⟨⟨(R u32 Z1215 32),Z6250,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2145,(R Z6856 u68 68),Z2145,Z2145⟩,⟨Z3105,(R Z7498 u82 82),Z3105,Z3105⟩,⟨Z5220,(R Z7829 u119 119),Z5220,Z5220⟩⟩⟩,⟨⟨⟨Z305,Z5540,Z305,Z305⟩,⟨(R u96 Z1458 96),(R Z6494 u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2342,(R Z7139 u116 116),Z2342,Z2342⟩,⟨Z3452,Z7613,Z3452,Z3452⟩⟩,⟨⟨(R u77 Z648 77),Z5766,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1650 96),Z6633,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R Z7242 u74 74) u116 116),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3703,(R Z7694 u98 98),Z3703,Z3703⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u82 82) u116 116),(R Z6114 u82 82),(R (R (R Z1041 u68 68) u82 82) u116 116),(R (R (R Z1041 u68 68) u82 82) u116 116)⟩,⟨(R Z1971 u98 98),(R (R (R Z6796 u68 68) u82 82) u98 98),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2937 113),(R Z7343 u98 98),(R u113 Z2937 113),(R u113 Z2937 113)⟩,⟨Z4930,(R Z7772 u119 119),Z4930,Z4930⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z6352 u82 82),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2193,(R Z6875 u68 68),Z2193,Z2193⟩,⟨Z3156,(R Z7517 u82 82),Z3156,Z3156⟩,Z5291⟩⟩,⟨⟨⟨Z360,Z5601,Z360,Z360⟩,⟨(R u77 Z1509 77),(R Z6534 u98 98),(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R u112 Z2389 112),Z7170,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3500,Z7636,Z3500,Z3500⟩⟩,⟨⟨Z741,Z5815,Z741,Z741⟩,⟨Z1772,(R Z6676 u119 119),Z1772,Z1772⟩,⟨(R u113 Z2724 113),(R (R Z7259 u74 74) u116 116),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3813,Z7713,Z3813,Z3813⟩⟩,⟨⟨Z1100,Z6164,Z1100,Z1100⟩,⟨(R Z2027 u119 119),(R (R Z6819 u68 68) u98 98),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2994,Z7362,Z2994,Z2994⟩,⟨Z5012,Z7789,Z5012,Z5012⟩⟩,⟨⟨Z1337,(R Z6392 u82 82),Z1337,Z1337⟩,⟨Z2231,(R Z7046 u74 74),Z2231,Z2231⟩,⟨Z3226,(R (R Z7535 u82 82) u119 119),Z3226,Z3226⟩,Z5379⟩⟩⟩,⟨⟨⟨⟨Z113,Z5455,Z113,Z113⟩,⟨Z1397,(R Z6434 u119 119),Z1397,Z1397⟩,⟨(R u112 Z2275 112),Z7095,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3326,(R (R Z7561 u82 82) u119 119),Z3326,Z3326⟩⟩,⟨⟨Z521,Z5671,Z521,Z521⟩,⟨(R u96 Z1561 96),Z6571,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2472 112),(R (R Z7210 u74 74) u82 82),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3613,Z7659,Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5923,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1880,(R Z6743 u68 68),Z1880,Z1880⟩,⟨Z2784,(R (R Z7282 u74 74) u116 116),Z2784,Z2784⟩,⟨Z3870,(R Z7738 u98 98),Z3870,Z3870⟩⟩,⟨⟨Z1185,(R Z6216 u74 74),Z1185,Z1185⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z6842 u68 68) u98 98) u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3050 u115 115),(R Z7394 u119 119),(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z5117,(R Z7814 u119 119),Z5117,Z5117⟩⟩⟩,⟨⟨⟨(R u70 (R u66 Z284 66) 70),Z5499,(R u70 (R u66 Z284 66) 70),(R u70 (R u66 Z284 66) 70)⟩,⟨(R u32 Z1426 32),Z6468,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2327,Z7123,Z2327,Z2327⟩,⟨Z3395,(R Z7590 u98 98),Z3395,Z3395⟩⟩,⟨⟨Z565,Z5743,Z565,Z565⟩,⟨(R u32 Z1627 32),(R Z6607 u116 116),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2508 113),(R Z7229 u74 74),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3656,Z7680,Z3656,Z3656⟩⟩,⟨⟨Z991,(R Z6000 u68 68),Z991,Z991⟩,⟨Z1929,(R (R Z6761 u68 68) u74 74),Z1929,Z1929⟩,⟨Z2866,(R Z7318 u82 82),Z2866,Z2866⟩,⟨Z4839,(R (R Z7758 u98 98) u116 116),Z4839,Z4839⟩⟩,⟨⟨(R u96 Z1232 96),Z6258,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2159,(R Z6860 u68 68),Z2159,Z2159⟩,⟨Z3121,(R (R Z7502 u82 82) u98 98),Z3121,Z3121⟩,⟨Z5237,(R Z7835 u116 116),Z5237,Z5237⟩⟩⟩,⟨⟨⟨Z319,Z5555,Z319,Z319⟩,⟨Z1484,Z6506,Z1484,Z1484⟩,⟨(R u48 Z2352 48),(R Z7146 u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3460,Z7617,Z3460,Z3460⟩⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),Z5787,(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u96 Z1654 96),Z6644,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u51 Z2634 51),(R Z7246 u74 74),(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3710,Z7698,Z3710,Z3710⟩⟩,⟨⟨(R Z1063 u17 17),Z6124,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1993,(R (R Z6801 u68 68) u82 82),Z1993,Z1993⟩,⟨Z2958,(R Z7347 u116 116),Z2958,Z2958⟩,⟨Z4957,Z7777,Z4957,Z4957⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z6360 u82 82),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z2205,(R (R Z6879 u68 68) u119 119),Z2205,Z2205⟩,⟨Z3164,(R (R Z7522 u82 82) u98 98),Z3164,Z3164⟩,Z5342⟩⟩,⟨⟨⟨(R u70 Z383 70),Z5613,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1514,(R Z6544 u98 98),Z1514,Z1514⟩,⟨(R u48 Z2409 48),(R Z7177 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3521,(R Z7643 u98 98),Z3521,Z3521⟩⟩,⟨⟨Z749,Z5832,Z749,Z749⟩,⟨(R Z1787 u33 33),(R Z6692 u119 119),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2734,(R Z7263 u74 74),Z2734,Z2734⟩,⟨Z3830,(R Z7718 u116 116),Z3830,Z3830⟩⟩,⟨⟨(R Z1119 u6 6),(R (R Z6180 u74 74) u82 82),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u48 Z2041 48),(R Z6824 u68 68),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2999,Z7370,Z2999,Z2999⟩,⟨Z5019,(R Z7793 u119 119),Z5019,Z5019⟩⟩,⟨⟨(R Z1356 u74 74),Z6402,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2237,(R Z7050 u74 74),Z2237,Z2237⟩,⟨(R Z3262 u119 119),(R Z7539 u82 82),(R Z3262 u119 119),(R Z3262 u119 119)⟩,Z5389⟩⟩⟩,⟨⟨⟨⟨Z150,Z5463,Z150,Z150⟩,⟨Z1402,Z6450,Z1402,Z1402⟩,⟨(R u112 Z2285 112),(R Z7101 u116 116),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3335,(R Z7568 u98 98),Z3335,Z3335⟩⟩,⟨⟨Z531,Z5700,Z531,Z531⟩,⟨(R u32 Z1581 32),(R Z6578 u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2476 112),(R (R Z7214 u74 74) u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3617,Z7665,Z3617,Z3617⟩⟩,⟨⟨(R u51 Z946 51),(R (R Z5962 u68 68) u74 74),(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6747 u68 68),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u51 Z2793 51),(R (R Z7287 u74 74) u119 119),(R u51 Z2793 51),(R u51 Z2793 51)⟩,⟨Z3874,(R (R Z7742 u98 98) u116 116),Z3874,Z3874⟩⟩,⟨⟨Z1195,(R Z6224 u74 74),Z1195,Z1195⟩,⟨(R Z2130 u97 97),(R (R Z6847 u68 68) u98 98),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3074,(R Z7490 u82 82),Z3074,Z3074⟩,⟨Z5151,(R Z7820 u116 116),Z5151,Z5151⟩⟩⟩,⟨⟨⟨(R u70 (R u66 Z291 66) 70),Z5504,(R u70 (R u66 Z291 66) 70),(R u70 (R u66 Z291 66) 70)⟩,⟨(R u96 Z1440 96),(R Z6477 u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2332,(R Z7128 u98 98),Z2332,Z2332⟩,⟨Z3418,(R Z7595 u98 98),Z3418,Z3418⟩⟩,⟨⟨Z588,Z5748,Z588,Z588⟩,⟨(R u32 Z1642 32),Z6618,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R (R Z2574 u82 82) u98 98) u116 116),(R Z7233 u74 74),(R (R (R Z2574 u82 82) u98 98) u116 116),(R (R (R Z2574 u82 82) u98 98) u116 116)⟩,⟨Z3668,Z7685,Z3668,Z3668⟩⟩,⟨⟨Z1001,(R (R Z6014 u68 68) u119 119),Z1001,Z1001⟩,⟨(R Z1950 u6 6),(R Z6768 u68 68),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u113 Z2921 113),(R Z7326 u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4867,(R (R Z7763 u98 98) u119 119),Z4867,Z4867⟩⟩,⟨⟨(R u96 Z1244 96),(R Z6270 u116 116),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2183 u98 98),(R (R Z6865 u68 68) u119 119),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3141,(R (R Z7506 u82 82) u116 116),Z3141,Z3141⟩,⟨Z5258,(R Z7840 u116 116),Z5258,Z5258⟩⟩⟩,⟨⟨⟨Z335,Z5569,Z335,Z335⟩,⟨Z1499,Z6514,Z1499,Z1499⟩,⟨(R u48 Z2364 48),Z7155,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3467,(R Z7621 u116 116),Z3467,Z3467⟩⟩,⟨⟨Z671,Z5799,Z671,Z671⟩,⟨(R u96 Z1658 96),Z6652,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2645,(R (R Z7250 u74 74) u98 98),Z2645,Z2645⟩,⟨Z3758,Z7703,Z3758,Z3758⟩⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z6138,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z2007,(R Z6806 u68 68),Z2007,Z2007⟩,⟨(R (R Z2967 u50 50) u57 57),Z7352,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z4981,Z7781,Z4981,Z4981⟩⟩,⟨⟨(R (R Z1306 u73 73) u81 81),(R Z6374 u82 82),(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2218,(R Z6883 u68 68),Z2218,Z2218⟩,⟨Z3189,(R (R Z7526 u82 82) u98 98),Z3189,Z3189⟩,Z5365⟩⟩,⟨⟨⟨Z472,Z5623,Z472,Z472⟩,⟨(R u32 Z1533 32),(R Z6551 u98 98),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2430 112),(R Z7183 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3531,(R Z7647 u98 98),Z3531,Z3531⟩⟩,⟨⟨Z775,Z5848,Z775,Z775⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6704,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2754,(R Z7267 u74 74),Z2754,Z2754⟩,⟨Z3848,(R Z7722 u116 116),Z3848,Z3848⟩⟩,⟨⟨(R u70 Z1131 70),(R Z6188 u74 74),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u112 Z2058 112),(R (R Z6829 u68 68) u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u51 Z3007 51),(R Z7377 u116 116),(R u51 Z3007 51),(R u51 Z3007 51)⟩,⟨Z5028,Z7798,Z5028,Z5028⟩⟩,⟨⟨Z1360,(R Z6410 u98 98),Z1360,Z1360⟩,⟨Z2241,(R Z7058 u98 98),Z2241,Z2241⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7544 u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5410⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25861 ok25861)
