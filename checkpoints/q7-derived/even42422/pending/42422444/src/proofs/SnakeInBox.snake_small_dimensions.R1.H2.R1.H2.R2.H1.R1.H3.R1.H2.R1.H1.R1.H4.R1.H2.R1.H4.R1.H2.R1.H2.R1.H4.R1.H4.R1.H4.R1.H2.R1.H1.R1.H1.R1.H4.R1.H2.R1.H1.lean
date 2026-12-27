import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s21404 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 9371900852629469298742) (lf 1138821) (lf 1138821)) (lf 3825655833) (lf 1794139) (lf 3350935)) (node (node (lf 14161240211) (lf 9003083041655174840332) (lf 14161240211) (lf 14161240211)) (lf 4228309039) (lf 17114587343) (lf 3293511)) (node (node (lf 98967322140804) (lf 130855977467986) (lf 98967322140804) (lf 98967322140804)) (lf 119860593524939) (lf 138554573168844) (lf 3391869)) (node (node (lf 1450033) (lf 135253487173706) (lf 1450033) (lf 1450033)) (lf 185823505596499) (lf 66528440295481) (lf 7822176178857304195102))) (node (node (node (lf 92369178460292) (lf 9372081009808703979598) (lf 92369178460292) (lf 92369178460292)) (lf 33539064422427) (lf 138003542139035) (lf 3408153)) (node (node (lf 7822230220957683957892) (lf 129752305074196) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1441185969646010416) (lf 2900074) (lf 3473749)) (node (node (lf 1342130966965354539) (lf 8560054946807259938842) (lf 1342130966965354539) (lf 1342130966965354539)) (lf 130305886871749) (lf 17114718415) (lf 9298086833846011674640)) (node (node (lf 16174686353) (lf 137454792163436) (lf 16174686353) (lf 16174686353)) (lf 64327135043605) (lf 67627146502203) (lf 9371900839435329765406))) (node (node (node (lf 42333143965709) (lf 111060070252556) (lf 42333143965709) (lf 42333143965709)) (lf 105015911276699) (lf 8389369947) (lf 3309861)) (node (node (lf 8043492070650799079562) (lf 97867541135396) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 116561924391109) (lf 16712016041) (lf 3228003)) (node (node (lf 97318390292645) (lf 97867943788586) (lf 97318390292645) (lf 97318390292645)) (lf 61028331806795) (lf 1085498367919587504) (lf 9297870667660967264284)) (node (node (lf 64324987297813) (lf 8781695107665167712298) (lf 64324987297813) (lf 64324987297813)) (lf 121510330671253) (lf 14020088513050675216444) (lf 7600959370658021179432))) (node (node (node (lf 95668115996810) (lf 115458116829196) (lf 95668115996810) (lf 95668115996810)) (lf 4094009373) (lf 6376087639) (lf 3424567)) (node (node (lf 1288081174635470874) (lf 111062083518506) (lf 1288081174635470874) (lf 1288081174635470874)) (lf 128107668906181) (lf 68727060930667) (lf 3482023)) (node (node (lf 6936768500368374268044) (lf 134152364916786) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 7583965257) (lf 1135043461982617780) (lf 7896107269240841109532)) (node (lf 9002839869819446395028) (lf 1777753) (lf 14093884496544902398014) (lf 9372080988917983051816)))) (node (node (node (node (lf 1155205) (lf 9371900854828492554298) (lf 1155205) (lf 1155205)) (lf 12416639157) (lf 67626341195859) (lf 3178765)) (node (node (lf 46731190542357) (lf 93468420816916) (lf 46731190542357) (lf 46731190542357)) (lf 8523341871) (lf 778329) (lf 3260747)) (node (node (lf 57728185999397) (lf 137454926381166) (lf 57728185999397) (lf 57728185999397)) (lf 119860593516682) (lf 1957999) (lf 3506557)) (node (node (lf 7583703087) (lf 130855977467986) (lf 7583703087) (lf 7583703087)) (lf 117661972979858) (lf 136905775554745) (lf 7379517371482252951582))) (node (node (node (lf 1155211) (lf 9372026969911710318676) (lf 1155211) (lf 1155211)) (lf 32439015923739) (lf 122610245001371) (lf 3293467)) (node (node (lf 118759605084308) (lf 137448886583316) (lf 118759605084308) (lf 118759605084308)) (lf 1548473) (lf 16510730472) (lf 3473755)) (node (node (lf 95669055742090) (lf 9003083049351756234778) (lf 95669055742090) (lf 95669055742090)) (lf 130306155323589) (lf 1144046262788145326) (lf 9298122862643030704144)) (node (node (lf 168229171789875) (lf 135256305746036) (lf 168229171789875) (lf 168229171789875)) (lf 119311307530437) (lf 140204713140443) (lf 9372026940224896368670))) (node (node (node (lf 95118293049483) (lf 84671790792716) (lf 95118293049483) (lf 95118293049483)) (lf 102816351084699) (lf 8389369885) (lf 3162411)) (node (node (lf 15944730714125) (lf 1392682) (lf 15944730714125) (lf 15944730714125)) (lf 5839118409) (lf 7449976939) (lf 3178857)) (node (node (lf 95119232770189) (lf 127554758180906) (lf 95119232770189) (lf 95119232770189)) (lf 131405666967755) (lf 2007157) (lf 7895963154052764991516)) (node (node (lf 134702859460787) (lf 8781532982476628590642) (lf 134702859460787) (lf 134702859460787)) (lf 9002984002601856041108) (lf 139105067245789) (lf 7896134297435675148328))) (node (node (node (lf 113261375897738) (lf 134149814779916) (lf 113261375897738) (lf 113261375897738)) (lf 12685107373) (lf 6376054815) (lf 3440961)) (node (node (lf 14966841503) (lf 137450362978346) (lf 14966841503) (lf 14966841503)) (lf 1663051) (lf 68727060930637) (lf 3277173)) (node (node (lf 8707709976289488437388) (lf 115461874925636) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14027448521) (lf 1684415537923154006) (lf 9298086840443081441308)) (node (lf 65424767508531) (lf 5973385241) (lf 140204578889951) (lf 7379517380278345973806)))) (node (node (node (node (lf 10000375941) (lf 9298122893429356281928) (lf 10000375941) (lf 10000375941)) (lf 12416622745) (lf 67626072694811) (lf 3375377)) (node (node (lf 117108525670547) (lf 84672327663636) (lf 117108525670547) (lf 117108525670547)) (lf 12819325087) (lf 1585318752055656528) (lf 3162451)) (node (node (lf 12416524453) (lf 111061009776666) (lf 12416524453) (lf 12416524453)) (lf 42336231399437) (lf 69826438094895) (lf 3408255)) (node (node (lf 7583703057) (lf 129757942218856) (lf 7583703057) (lf 7583703057)) (lf 48933972369477) (lf 136904835801273) (lf 7896107270340352737310))) (node (node (node (lf 1269899) (lf 9372081028500401651824) (lf 1269899) (lf 1269899)) (lf 94905178124558541550665754) (lf 138003407855771) (lf 3490077)) (node (node (lf 1270064576834273307) (lf 1261594) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 1613893) (lf 1621361844068098120) (lf 3375457)) (node (node (lf 26941055131685) (lf 111061680865316) (lf 26941055131685) (lf 26941055131685)) (lf 121509793800333) (lf 13577312605488510795824) (lf 7896134288639582126104)) (node (node (lf 100067639189650) (lf 8560172049193664806954) (lf 100067639189650) (lf 100067639189650)) (lf 134705007206611) (lf 139654890217658) (lf 7822203205952626606120))) (node (node (node (lf 112710479093893) (lf 90169349013516) (lf 112710479093893) (lf 112710479093893)) (lf 7010609527555859234970) (lf 14832853149) (lf 3326251)) (node (node (lf 103914386137229) (lf 1720402) (lf 103914386137229) (lf 103914386137229)) (lf 179226167328840) (lf 8255299691) (lf 3244397)) (node (node (lf 130303739125901) (lf 135251339690026) (lf 130303739125901) (lf 130303739125901)) (lf 16040714443) (lf 1675405039931916340) (lf 7895990175650529263644)) (node (node (lf 101716973625493) (lf 9003083072441500418116) (lf 101716973625493) (lf 101716973625493)) (lf 7986667603) (lf 1139548161054703836) (lf 7896161319033439420456))) (node (node (node (lf 1187981) (lf 8560054939110678544396) (lf 1187981) (lf 1187981)) (lf 12685058205) (lf 105785658223678075989245982) (lf 3547567)) (node (node (lf 160531650773029) (lf 127555295051826) (lf 160531650773029) (lf 160531650773029)) (lf 1486237360290627659) (lf 13429788193594314408012) (lf 3449251)) (node (node (lf 1360147564766560303) (lf 134153572876356) (lf 1360147564766560303) (lf 1360147564766560303)) (lf 14027432081) (lf 16712130775) (lf 8855401011470265925660)) (node (lf 135802505322675) (lf 16711885015) (lf 140204578693311) (lf 7896161322331974303790)))) (node (node (node (node (lf 13221666949) (lf 7896161339924160348238) (lf 13221666949) (lf 13221666949)) (lf 9150418326558640242840) (lf 104576584816600607743361050) (lf 3227925)) (node (node (lf 99516339626117) (lf 107762072190996) (lf 99516339626117) (lf 99516339626117)) (lf 17114325175) (lf 1810649) (lf 3293523)) (node (node (lf 1400875) (lf 130852219371546) (lf 1400875) (lf 1400875)) (lf 59928551661581) (lf 13503584176538449985582) (lf 7895891089861657165840)) (node (node (lf 11879686313) (lf 137454523727976) (lf 11879686313) (lf 11879686313)) (lf 46734814781461) (lf 2056315) (lf 9371873817837565493278))) (node (node (node (lf 13624369291) (lf 9002677717688710758412) (lf 13624369291) (lf 13624369291)) (lf 103916399583387) (lf 9224362949183415074970) (lf 3490079)) (node (node (lf 120409073885339) (lf 127553684439066) (lf 120409073885339) (lf 120409073885339)) (lf 178126521434181) (lf 16712081641) (lf 3514795)) (node (node (lf 59926403964965) (lf 130852890460196) (lf 59926403964965) (lf 59926403964965)) (lf 8707854109071898132620) (lf 132507192107185) (lf 6715326497336932417564)) (node (node (lf 33538661834789) (lf 8707773023381373927466) (lf 33538661834789) (lf 33538661834789)) (lf 134704470319253) (lf 68727732084845) (lf 7379517376979811090472))) (node (node (node (lf 7527046280383705464964) (lf 93467883945996) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 4094124085) (lf 16980353229) (lf 3277107)) (node (node (lf 990895282651873420) (lf 1998964) (lf 990895282651873420) (lf 990895282651873420)) (lf 7047028805) (lf 8255266859) (lf 3285391)) (node (node (lf 103915460010125) (lf 115460666966066) (lf 103915460010125) (lf 103915460010125)) (lf 5436465229) (lf 138555110105300) (lf 7822239228152575868956)) (node (lf 134702859460757) (lf 122060287959250) (lf 1139544861982818492) (lf 9298122875837170237480))) (node (node (node (lf 10403094675) (lf 8781532961585907662860) (lf 10403094675) (lf 10403094675)) (lf 16980091037) (lf 14967070879) (lf 3260741)) (node (node (lf 99517145063557) (lf 137450899849266) (lf 99517145063557) (lf 99517145063557)) (lf 120410416455883) (lf 139104396091597) (lf 3244411)) (node (node (lf 131404458746027) (lf 127556905664586) (lf 131404458746027) (lf 131404458746027)) (lf 50033618231379) (lf 1144050661371592886) (lf 9372080982320913285148)) (node (lf 135252682399922) (lf 16711885001) (lf 1148553160883421374) (lf 9298086854736732602422))))) (node (node (node (node (node (lf 1204357) (lf 9298239977124063477814) (lf 1204357) (lf 1204357)) (lf 8120639543) (lf 51133398278219) (lf 3482023)) (node (node (lf 14161436819) (lf 84672327663636) (lf 14161436819) (lf 14161436819)) (lf 4228309023) (lf 14966972575) (lf 3457353)) (node (node (lf 98967590576260) (lf 137453047332946) (lf 98967590576260) (lf 98967590576260)) (lf 981897982156300426) (lf 138554573168812) (lf 3416479)) (node (node (lf 3288719405) (lf 137452510462026) (lf 3288719405) (lf 3288719405)) (lf 120410953392339) (lf 13872496542763149099064) (lf 7895963155152276619294))) (node (node (node (lf 109962438246532) (lf 9298122900026426048596) (lf 109962438246532) (lf 109962438246532)) (lf 34638576115755) (lf 122610245066955) (lf 3162395)) (node (node (lf 1253401) (lf 130851816718356) (lf 1253401) (lf 1253401)) (lf 1564861) (lf 1958121) (lf 3490133)) (node (node (lf 1342130966965370923) (lf 9002776804577094483994) (lf 1342130966965370923) (lf 1342130966965370923)) (lf 112713566560397) (lf 17114718383) (lf 8855391997673941401616)) (node (node (lf 1466419) (lf 134156391448686) (lf 1466419) (lf 1466419)) (lf 102762974726248130400632852) (lf 13946306041455445884986) (lf 9298122870339612098590))) (node (node (node (lf 1206988891270283277) (lf 129751768203276) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 138001528610995) (lf 6241869853) (lf 3326245)) (node (node (lf 8043618171440365453450) (lf 107763145932836) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 112163609419908) (lf 136905372803273) (lf 3260771)) (node (node (lf 97318390292621) (lf 107763548586026) (lf 97318390292621) (lf 97318390292621)) (lf 7449731147) (lf 1085498367919390896) (lf 9371657643955939688476)) (node (node (lf 101716973740197) (lf 9003056036550084984874) (lf 101716973740197) (lf 101716973740197)) (lf 134704470204565) (lf 14020088513050138345532) (lf 7896107275837910876200))) (node (node (node (lf 113260302041226) (lf 127552744914956) (lf 113260302041226) (lf 113260302041226)) (lf 8389107757) (lf 6376087631) (lf 3359035)) (node (node (lf 157236471513119) (lf 129753781469226) (lf 157236471513119) (lf 157236471513119)) (lf 14564270277) (lf 68726792478797) (lf 3506545)) (node (node (lf 8707655931444491223180) (lf 135251876560946) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 5436416017) (lf 2023543) (lf 7822347314543632957468)) (node (lf 9002857884217955877012) (lf 5973401685) (lf 14093884496544365527102) (lf 7896161321232462676012)))) (node (node (node (node (lf 1220741) (lf 9298086864632337252424) (lf 1220741) (lf 1220741)) (lf 12416639145) (lf 67626341195851) (lf 3244301)) (node (node (lf 1243039680132481045) (lf 111060607123476) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 8523341855) (lf 761945) (lf 3293515)) (node (node (lf 1333122668064800809) (lf 93468823470106) (lf 1333122668064800809) (lf 1333122668064800809)) (lf 1679437) (lf 69826572574827) (lf 3539325)) (node (node (lf 3288702993) (lf 134154512400466) (lf 3288702993) (lf 3288702993)) (lf 119860996235410) (lf 136905775325369) (lf 7600878300367170224158))) (node (node (node (lf 10403029131) (lf 9372081013107238862932) (lf 10403029131) (lf 10403029131)) (lf 67623924949035) (lf 138003676356763) (lf 3326235)) (node (node (lf 1269787) (lf 8560054943508725055508) (lf 1269787) (lf 1269787)) (lf 1548465) (lf 1908841) (lf 3162463)) (node (node (lf 102266125508746) (lf 93469494558756) (lf 102266125508746) (lf 102266125508746)) (lf 114912724033677) (lf 1974385) (lf 7895909108658213191704)) (node (node (lf 168229171806259) (lf 137455463252086) (lf 168229171806259) (lf 168229171806259)) (lf 134704738771155) (lf 139105067032763) (lf 9372080983420424912926))) (node (node (node (lf 112710479126669) (lf 6567734521552385032204) (lf 112710479126669) (lf 112710479126669)) (lf 138001260109995) (lf 14832853205) (lf 3244331)) (node (node (lf 10478164998020038606868) (lf 1458226) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 647241) (lf 8255283307) (lf 3211625)) (node (node (lf 130303739125925) (lf 129753781469226) (lf 130303739125925) (lf 130303739125925)) (lf 14027448523) (lf 68727329169461) (lf 9371702679952213475356)) (node (node (lf 99517816152213) (lf 8560235103986494619698) (lf 99517816152213) (lf 99517816152213)) (lf 9003002017000365523092) (lf 139105067245757) (lf 8855364989270316662824))) (node (node (node (lf 1187857) (lf 135249326424076) (lf 1187857) (lf 1187857)) (lf 12685107357) (lf 8523604047) (lf 3473729)) (node (node (lf 122058542669978) (lf 107764085456946) (lf 122058542669978) (lf 122058542669978)) (lf 50033081294923) (lf 68727060930605) (lf 3309941)) (node (node (lf 1433647) (lf 127556503011396) (lf 1433647) (lf 1433647)) (lf 16174948559) (lf 1684412239320891446) (lf 7896161312436369653788)) (node (lf 65425170161715) (lf 8120901705) (lf 140204578889919) (lf 7822239238048180518958)))) (node (node (node (node (lf 11074117765) (lf 9298239987019668127816) (lf 11074117765) (lf 11074117765)) (lf 16711622837) (lf 67626072629275) (lf 3457297)) (node (node (lf 99516339658901) (lf 90169885884436) (lf 99516339658901) (lf 99516339658901)) (lf 17114325179) (lf 1827037) (lf 3195219)) (node (node (lf 128105521160357) (lf 115459056353306) (lf 128105521160357) (lf 128105521160357)) (lf 59929625469003) (lf 13503584177088541573198) (lf 3441023)) (node (node (lf 11879702701) (lf 130857453863016) (lf 11879702701) (lf 11879702701)) (lf 64327403610195) (lf 1121531563521933528) (lf 9298059819944828796958))) (node (node (node (lf 1400971) (lf 6051198665889813790732) (lf 1400971) (lf 1400971)) (lf 103916399648939) (lf 138003407790235) (lf 3522845)) (node (node (lf 1270064576834289691) (lf 93468823470106) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 46734412161093) (lf 1621361844068098088) (lf 3408225)) (node (node (lf 59926672416811) (lf 115459727441956) (lf 59926672416811) (lf 59926672416811)) (lf 130305886822541) (lf 13577312605488242360368) (lf 7896161310237346398232)) (node (node (lf 102266662445202) (lf 8707746001783609655338) (lf 102266662445202) (lf 102266662445202)) (lf 121510330785941) (lf 138555311210682) (lf 7895990182247599030312))) (node (node (node (lf 112711552966797) (lf 6567779557548658819084) (lf 112711552966797) (lf 112711552966797)) (lf 9224227824150619963546) (lf 14832804045) (lf 3359023)) (node (node (lf 846763051944411276) (lf 1900648) (lf 846763051944411276) (lf 846763051944411276)) (lf 1646665) (lf 7449960523) (lf 3309933)) (node (node (lf 97318390243469) (lf 137450362978346) (lf 97318390243469) (lf 97318390243469)) (lf 16040845519) (lf 1675407238955171892) (lf 9297942725255005323292)) (node (lf 134702591025317) (lf 135804250415315) (lf 1139548161054703804) (lf 8855392010868080934952))) (node (node (node (lf 11879456909) (lf 9076563773175485513740) (lf 11879456909) (lf 11879456909)) (lf 16980091061) (lf 14967070935) (lf 3178821)) (node (node (lf 160532187643941) (lf 129754318340146) (lf 160532187643941) (lf 160532187643941)) (lf 1486246156383649867) (lf 13429788193594314407980) (lf 3473785)) (node (node (lf 11879702699) (lf 135253084520516) (lf 11879702699) (lf 11879702699)) (lf 16174948553) (lf 16712130743) (lf 9298122869240100470812)) (node (lf 1107989974287311026) (lf 14564368585) (lf 1148555360443678942) (lf 9371900848231422787630)))) (node (node (node (node (lf 13221798021) (lf 8855392031758801862734) (lf 13221798021) (lf 13221798021)) (lf 1531963) (lf 121510733439179) (lf 3277077)) (node (node (lf 117108525670533) (lf 111060607123476) (lf 117108525670533) (lf 117108525670533)) (lf 12819226783) (lf 1810641) (lf 3342675)) (node (node (lf 32438747504683) (lf 134150754304026) (lf 32438747504683) (lf 32438747504683)) (lf 114912724082885) (lf 17114734831) (lf 9297861653864642740240)) (node (node (lf 11879686289) (lf 130857722298476) (lf 11879686289) (lf 11879686289)) (lf 64327135158293) (lf 69827377979499) (lf 7896161313535881281566))) (node (node (node (lf 13624500363) (lf 1146892) (lf 13624500363) (lf 13624500363)) (lf 138001394393259) (lf 9224371956382669815962) (lf 3522847)) (node (node (lf 120409073901723) (lf 130852219371546) (lf 120409073901723) (lf 120409073901723)) (lf 178126521466949) (lf 16175145161) (lf 3539297)) (node (node (lf 59927477723179) (lf 134151425392676) (lf 59927477723179) (lf 59927477723179)) (lf 8707854109071898083468) (lf 132507057856721) (lf 7822131141761518780444)) (node (node (lf 29140480991253) (lf 9002920928561263624234) (lf 29140480991253) (lf 29140480991253)) (lf 134704738771141) (lf 68727731888189) (lf 7822239234749645635624))) (node (node (node (lf 7527046286980976582794) (lf 97865930522636) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 4094124061) (lf 14832738461) (lf 3309875)) (node (node (lf 990895282651824268) (lf 2015350) (lf 990895282651824268) (lf 990895282651824268)) (lf 12101532535098593321028) (lf 7181262891) (lf 3375473)) (node (node (lf 130304812884133) (lf 127555295051826) (lf 130304812884133) (lf 130304812884133)) (lf 5436465225) (lf 138555110105268) (lf 7896026204447548293148)) (node (lf 134702322458773) (lf 135254427492562) (lf 2089087) (lf 9371909852132142661672))) (node (node (node (lf 12013707411) (lf 8560235083095773691916) (lf 12013707411) (lf 12013707411)) (lf 9298010295745849426076) (lf 14967038159) (lf 3293509)) (node (node (lf 99517413499013) (lf 129755928952906) (lf 99517413499013) (lf 99517413499013)) (lf 113813212455051) (lf 139104396091565) (lf 3277179)) (node (node (lf 16040452267) (lf 129755928952906) (lf 16040452267) (lf 16040452267)) (lf 1522266157846528083) (lf 2039929) (lf 6420223629252828135454)) (node (lf 1515577) (lf 14564270233) (lf 3187075) (lf 7896161326730020814902))))) (node (node (node (node (node (lf 1204363) (lf 9372080996614564446262) (lf 1204363) (lf 1204363)) (lf 3825639465) (lf 67626206978123) (lf 3514795)) (node (node (lf 945853788618653843) (lf 90169885884436) (lf 945853788618653843) (lf 945853788618653843)) (lf 8523341879) (lf 17114587295) (lf 3162443)) (node (node (lf 1384489) (lf 137454792163436) (lf 1384489) (lf 1384489)) (lf 113263389532298) (lf 131957301805228) (lf 3441021)) (node (node (lf 3288719401) (lf 127557442535506) (lf 3288719401) (lf 3288719401)) (lf 120410819158163) (lf 136905775554793) (lf 8855193846986918133790))) (node (node (node (lf 109962438312068) (lf 9371909876321398472788) (lf 109962438312068) (lf 109962438312068)) (lf 34638576050203) (lf 138003676356819) (lf 3244315)) (node (node (lf 1261056277933662228) (lf 134150351650836) (lf 1261056277933662228) (lf 1261056277933662228)) (lf 1564857) (lf 2023657) (lf 3359067)) (node (node (lf 102816082665643) (lf 8781532969282489057306) (lf 102816082665643) (lf 102816082665643)) (lf 130306960629963) (lf 16040714415) (lf 9298113855443775946768)) (node (node (lf 32439284441139) (lf 135255903092846) (lf 32439284441139) (lf 32439284441139)) (lf 102762974708232082422267924) (lf 13946297033705294348346) (lf 9371909846634584522782))) (node (node (node (lf 1207006484530069517) (lf 130851279847436) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 138001528610987) (lf 8389369941) (lf 3424553)) (node (node (lf 8043618172539877081226) (lf 111061680865316) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 116561655931012) (lf 136905372803241) (lf 3309923)) (node (node (lf 130304007577771) (lf 111062083518506) (lf 130304007577771) (lf 130304007577771)) (lf 61029271330891) (lf 1085498367650955440) (lf 6715371533333206204444)) (node (node (lf 134702591025331) (lf 9076861027243566923818) (lf 134702591025331) (lf 134702591025331)) (lf 8117540287063797563540) (lf 14020088509751603462204) (lf 9298059825442386935848))) (node (node (node (lf 113261375783050) (lf 129751768203276) (lf 113261375783050) (lf 113261375783050)) (lf 8389107741) (lf 6376054863) (lf 3350935)) (node (node (lf 12819095707) (lf 130853293113386) (lf 12819095707) (lf 12819095707)) (lf 15638012101) (lf 68726792478765) (lf 3539313)) (node (node (lf 8707709976289488486540) (lf 137450899849266) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 7583965201) (lf 69827109511255) (lf 7896134290838605381660)) (node (lf 9002857885867424645268) (lf 5973401673) (lf 14093884494345342271550) (lf 8043735273822407524396)))) (node (node (node (node (lf 1351813) (lf 7896161336625625464904) (lf 1351813) (lf 1351813)) (lf 16711622839) (lf 67626072694859) (lf 3293453)) (node (node (lf 1243039680132513813) (lf 134150351650836) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 12819325111) (lf 761937) (lf 3342667)) (node (node (lf 11879653541) (lf 97866870046746) (lf 11879653541) (lf 11879653541)) (lf 59928820162635) (lf 69826572574767) (lf 3359103)) (node (node (lf 3288670225) (lf 135254024044626) (lf 3288670225) (lf 3288670225)) (lf 119861130453138) (lf 136905641238745) (lf 7822239229252087496734))) (node (node (node (lf 11476770955) (lf 9372026971011221946454) (lf 11476770955) (lf 11476770955)) (lf 67623924949019) (lf 138003407855819) (lf 3391773)) (node (node (lf 32437673631771) (lf 8781532965983954173972) (lf 32437673631771) (lf 32437673631771)) (lf 1515697) (lf 66528037642313) (lf 3293535)) (node (node (lf 102266259726474) (lf 97867541135396) (lf 102266259726474) (lf 102266259726474)) (lf 130306155323533) (lf 62129856946281) (lf 7895981166252251250712)) (node (node (lf 102816619602099) (lf 9002812842170206535722) (lf 102816619602099) (lf 102816619602099)) (lf 119311307530389) (lf 140204578660539) (lf 6715398561528040243240))) (node (node (node (lf 112711552868493) (lf 8559982881516640485388) (lf 112711552868493) (lf 112711552868493)) (lf 138001260109979) (lf 14832853197) (lf 3260715)) (node (node (lf 10478164998020038557708) (lf 1605700) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 712777) (lf 7315742795) (lf 3359083)) (node (node (lf 103915460059277) (lf 130853293113386) (lf 103915460059277) (lf 103915460059277)) (lf 131406606491851) (lf 1675407239156768852) (lf 7895981168451274506268)) (node (node (lf 134702322573477) (lf 8781695112063214223410) (lf 134702322573477) (lf 134702322573477)) (lf 9003002018649834291348) (lf 139105067180253) (lf 9298086847040151207976))) (node (node (node (lf 1225023082331250700) (lf 137448349712396) (lf 1225023082331250700) (lf 1225023082331250700)) (lf 16980091067) (lf 6375989279) (lf 3506497)) (node (node (lf 1351717) (lf 111062620389426) (lf 1351717) (lf 1351717)) (lf 58829174317131) (lf 62129722466349) (lf 3211639)) (node (node (lf 61026184060971) (lf 129755526299716) (lf 61026184060971) (lf 61026184060971)) (lf 14027432137) (lf 1684415537855774774) (lf 8855392004271011168284)) (node (lf 1396180759832100919) (lf 14564384981) (lf 140204578824415) (lf 9297978763947629002798)))) (node (node (node (node (lf 13221601413) (lf 8855392030659290234956) (lf 13221601413) (lf 13221601413)) (lf 16711622825) (lf 104576584825608357357961242) (lf 3490065)) (node (node (lf 99516071190661) (lf 93468420816916) (lf 99516071190661) (lf 99516071190661)) (lf 12819292335) (lf 1827033) (lf 3227987)) (node (node (lf 15637749925) (lf 127553684439066) (lf 15637749925) (lf 15637749925)) (lf 59928551710733) (lf 13503584177088541573166) (lf 3506559)) (node (node (lf 11879702697) (lf 134155988795496) (lf 11879702697) (lf 11879702697)) (lf 51132995625029) (lf 1121531563521802424) (lf 7896134291938117009438))) (node (node (node (lf 1663115) (lf 81373255860236) (lf 1663115) (lf 1663115)) (lf 103916399648923) (lf 8191345281055680184474) (lf 3359007)) (node (node (lf 87421711769747) (lf 107762474844186) (lf 87421711769747) (lf 87421711769747)) (lf 1459212463857270853) (lf 1621357445551554600) (lf 3473761)) (node (node (lf 33538124898341) (lf 127554355527716) (lf 33538124898341) (lf 33538124898341)) (lf 130306960629901) (lf 13577312604388730732592) (lf 9298122867041077215256)) (node (node (lf 102266796662930) (lf 8781532978078582079530) (lf 102266796662930) (lf 102266796662930)) (lf 134704470319301) (lf 139654822838458) (lf 9297942731852075089960))) (node (node (node (lf 6346382602072256233604) (lf 8560027917512914272268) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 9224218816401005428890) (lf 16980353237) (lf 3162419)) (node (node (lf 990878240020267148) (lf 1933420) (lf 990878240020267148) (lf 990878240020267148)) (lf 5436416069) (lf 7449960491) (lf 3211631)) (node (node (lf 130304007577765) (lf 107764085456946) (lf 130304007577765) (lf 130304007577765)) (lf 1071978771065200842) (lf 136905641074869) (lf 7822230220953321111580)) (node (lf 103915996881045) (lf 135804653068499) (lf 1139548161054572732) (lf 9371900844932887904296))) (node (node (node (lf 1450129) (lf 7748434228663000907788) (lf 1450129) (lf 1450129)) (lf 12684992669) (lf 14967070927) (lf 3195205)) (node (node (lf 160532187676709) (lf 130853829984306) (lf 160532187676709) (lf 160532187676709)) (lf 1486246157188956235) (lf 13429734148749316948012) (lf 3187075)) (node (node (lf 131403519221931) (lf 137452107808836) (lf 131403519221931) (lf 131403519221931)) (lf 16174948497) (lf 17114783959) (lf 9371909845535072895004)) (node (lf 135252279746738) (lf 16711885013) (lf 1148555360443547838) (lf 9298122879135705120814)))) (node (node (node (node (lf 13490135185) (lf 9298122896727891165262) (lf 13490135185) (lf 13490135185)) (lf 33539064487979) (lf 138003542139091) (lf 3293461)) (node (node (lf 117110136348821) (lf 115458653700116) (lf 117110136348821) (lf 117110136348821)) (lf 17114325167) (lf 1777873) (lf 3375445)) (node (node (lf 58827831877675) (lf 135250265948186) (lf 58827831877675) (lf 58827831877675)) (lf 130306155323595) (lf 16175194319) (lf 7600815242275805528080)) (node (node (lf 16174686381) (lf 134156257230956) (lf 16174686381) (lf 16174686381)) (lf 48933972254741) (lf 69827377979451) (lf 8855392005370522796062))) (node (node (node (lf 1155085) (lf 93467883945996) (lf 1155085) (lf 1155085)) (lf 138001394393243) (lf 6241869909) (lf 3178789)) (node (node (lf 120409073868947) (lf 137449289236506) (lf 120409073868947) (lf 120409073868947)) (lf 117111747322053) (lf 16175145129) (lf 3162467)) (node (node (lf 59926403964941) (lf 135250937036836) (lf 59926403964941) (lf 59926403964941)) (lf 1695823) (lf 132507057856689) (lf 7895918118056491204636)) (node (node (lf 64324987412517) (lf 9076707904856236048426) (lf 64324987412517) (lf 64324987412517)) (lf 119311307415701) (lf 68727329366077) (lf 9297978760649094119464))) (node (node (node (lf 13892968593) (lf 107761535320076) (lf 13892968593) (lf 13892968593)) (lf 8389107771) (lf 16980353181) (lf 3326259)) (node (node (lf 1302559) (lf 2048122) (lf 1302559) (lf 1302559)) (lf 128107132035269) (lf 109412288176133265261412394) (lf 3408241)) (node (node (lf 130303739076749) (lf 129754318340146) (lf 130303739076749) (lf 130303739076749)) (lf 7583965263) (lf 136355885252788) (lf 8855256896282189807644)) (node (lf 6936804533563976614036) (lf 135254830153943) (lf 69827243729007) (lf 9298239969427482083368))) (node (node (node (lf 14161191059) (lf 9002956940865608237068) (lf 14161191059) (lf 14161191059)) (lf 1564735) (lf 17114587351) (lf 3342661)) (node (node (lf 98967590600869) (lf 137452510462026) (lf 98967590600869) (lf 98967590600869)) (lf 120410282221707) (lf 132507057627309) (lf 3309947)) (node (node (lf 16040583343) (lf 130855440597066) (lf 16040583343) (lf 16040583343)) (lf 185823237144659) (lf 66528440393833) (lf 7379454321087469649950)) (node (lf 3825655861) (lf 16711884953) (lf 3252619) (lf 8855392018564662329398))))) (node (node (node (node (node (lf 9799024772) (lf 8855392020763685584954) (lf 9799024772) (lf 9799024772)) (lf 3825541145) (lf 52232909905995) (lf 3547567)) (node (node (lf 1220629) (lf 1212436) (lf 1220629) (lf 1220629)) (lf 4228243487) (lf 778333) (lf 3244363)) (node (node (lf 57727649128485) (lf 134156391448686) (lf 57727649128485) (lf 57727649128485)) (lf 119860459298954) (lf 138554371571884) (lf 3473789)) (node (node (lf 3288719377) (lf 129756465823826) (lf 3288719377) (lf 3288719377)) (lf 119861130461395) (lf 136905775554777) (lf 9297915704756752678942))) (node (node (node (lf 109962438312080) (lf 9298239993616737894484) (lf 109962438312080) (lf 109962438312080)) (lf 67624193450027) (lf 138003676356811) (lf 3277083)) (node (node (lf 14564139161) (lf 135249863294996) (lf 14564139161) (lf 14564139161)) (lf 1564849) (lf 2023663) (lf 3391835)) (node (node (lf 102266259734699) (lf 8781695098869074690074) (lf 102266259734699) (lf 102266259734699)) (lf 130305886871693) (lf 140203773255855) (lf 9371900831738748370960)) (node (node (lf 168228903354419) (lf 137454926381166) (lf 168228903354419) (lf 168228903354419)) (lf 102762974726246480931749908) (lf 13946306040904549089338) (lf 9298239963929923944478))) (node (node (node (lf 1207006484530167821) (lf 137448349712396) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 138001528610971) (lf 6241820701) (lf 3522857)) (node (node (lf 1286173) (lf 134151425392676) (lf 1286173) (lf 1286173)) (lf 116561924366468) (lf 1117024664621220008) (lf 3342691)) (node (node (lf 103915460059301) (lf 115460130095146) (lf 103915460059301) (lf 103915460059301)) (lf 12322920488879407095882) (lf 1085497268139327664) (lf 7600815248872875294748)) (node (node (lf 103915996995749) (lf 9076870034442821681194) (lf 103915996995749) (lf 103915996995749)) (lf 9003002018649834406036) (lf 139105067245805) (lf 7822347321140702724136))) (node (node (node (lf 113261375897744) (lf 130851279847436) (lf 113261375897744) (lf 113261375897744)) (lf 12685107381) (lf 8523604055) (lf 3375425)) (node (node (lf 14966579355) (lf 134151828045866) (lf 14966579355) (lf 14966579355)) (lf 1044953874766045380) (lf 59930564993069) (lf 3178869)) (node (node (lf 8707709974640019669132) (lf 111063828348996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14027448525) (lf 69826975031351) (lf 8855364982673246896156)) (node (lf 1499191) (lf 5973385289) (lf 140204578889967) (lf 9298122878036193493036)))) (node (node (node (node (lf 1613957) (lf 9298113886230101524552) (lf 1613957) (lf 1613957)) (lf 12416622761) (lf 50033349713947) (lf 3326221)) (node (node (lf 99516071190675) (lf 137448886583316) (lf 99516071190675) (lf 99516071190675)) (lf 12819325103) (lf 729169) (lf 3457359)) (node (node (lf 128104984289445) (lf 107762474844186) (lf 128104984289445) (lf 128104984289445)) (lf 59928551710789) (lf 62129856700463) (lf 3383707)) (node (node (lf 7583703081) (lf 137453047332946) (lf 7583703081) (lf 7583703081)) (lf 1744981) (lf 136905641238713) (lf 9297978755151535980574))) (node (node (node (lf 13624254603) (lf 9372081014206750490710) (lf 13624254603) (lf 13624254603)) (lf 67623924883483) (lf 120410684874907) (lf 3473693)) (node (node (lf 50031738724379) (lf 90170288537626) (lf 50031738724379) (lf 50031738724379)) (lf 104466222612656) (lf 62129453998121) (lf 3318163)) (node (node (lf 1417261) (lf 107763145932836) (lf 1417261) (lf 1417261)) (lf 130306960629957) (lf 62129722695729) (lf 7896107267041817853976)) (node (node (lf 102266796671155) (lf 7453367404769078444074) (lf 102266796671155) (lf 102266796671155)) (lf 121510330785989) (lf 139654890217690) (lf 7379481348182792060968))) (node (node (node (lf 95118293049477) (lf 9002704739286475030540) (lf 95118293049477) (lf 95118293049477)) (lf 138001260044443) (lf 16980353243) (lf 3309867)) (node (node (lf 86322065875085) (lf 1654858) (lf 86322065875085) (lf 86322065875085)) (lf 712783) (lf 7315742763) (lf 3178861)) (node (node (lf 130304812884139) (lf 134151828045866) (lf 130304812884139) (lf 130304812884139)) (lf 14966972619) (lf 1675407239156768820) (lf 7822203199355556839452)) (node (node (lf 134702322573461) (lf 9003083062545895768114) (lf 134702322573461) (lf 134702322573461)) (lf 1761367) (lf 139105067180221) (lf 9371873823335123632168))) (node (node (node (lf 149538950479889) (lf 7231889365801174908940) (lf 149538950479889) (lf 149538950479889)) (lf 12685058221) (lf 8523603999) (lf 3522881)) (node (node (lf 29140078370853) (lf 115460666966066) (lf 29140078370853) (lf 29140078370853)) (lf 12175328519692063703115) (lf 68726792233005) (lf 3252619)) (node (node (lf 61027123585067) (lf 130855037943876) (lf 61027123585067) (lf 61027123585067)) (lf 16174948557) (lf 17114800375) (lf 9371900838335818137628)) (node (lf 135802102669491) (lf 14564384969) (lf 140204578824383) (lf 9298059828740921819182)))) (node (node (node (node (lf 11074183301) (lf 9371900864724097204300) (lf 11074183301) (lf 11074183301)) (lf 16711622809) (lf 104576584825608357357895706) (lf 3178773)) (node (node (lf 117110136316053) (lf 97866467393556) (lf 117110136316053) (lf 117110136316053)) (lf 12819292319) (lf 1827025) (lf 3277139)) (node (node (lf 1044936280432255140) (lf 129752707727386) (lf 1044936280432255140) (lf 1044936280432255140)) (lf 59928820162573) (lf 13503521126143666798638) (lf 3539327)) (node (node (lf 16174686383) (lf 135255500439656) (lf 16174686383) (lf 16174686383)) (lf 64327135158341) (lf 1121531562716496056) (lf 9298086841542593069086))) (node (node (node (lf 11476885643) (lf 6567707499954620760076) (lf 11476885643) (lf 11476885643)) (lf 138001394393267) (lf 9224371956933029675162) (lf 3440927)) (node (node (lf 120407060603027) (lf 111061009776666) (lf 120407060603027) (lf 120407060603027)) (lf 178125984563269) (lf 1621361843598065704) (lf 3490145)) (node (node (lf 24741897609229) (lf 129753378816036) (lf 24741897609229) (lf 24741897609229)) (lf 8117504253868195217548) (lf 132507192107217) (lf 9371909843336049639448)) (node (node (lf 1482805) (lf 8560199070791429079082) (lf 1482805) (lf 1482805)) (lf 117112149942421) (lf 2072701) (lf 9371729708147047514152))) (node (node (node (lf 7526974222789667537028) (lf 9002749775282748817420) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 9224227823600260169882) (lf 14832803997) (lf 3195187)) (node (node (lf 990895282651873428) (lf 1949806) (lf 990895282651873428) (lf 990895282651873428)) (lf 5973286981) (lf 8255266891) (lf 3244399)) (node (node (lf 130304007577741) (lf 111062620389426) (lf 130304007577741) (lf 130304007577741)) (lf 1712209) (lf 139104664330421) (lf 9150395794262824747036)) (node (lf 134702859460773) (lf 1108007568621101266) (lf 1139548160517701820) (lf 8855401018067335692328))) (node (node (node (lf 1712273) (lf 9002812825677532119052) (lf 1712273) (lf 1712273)) (lf 16980091053) (lf 17114587355) (lf 3227973)) (node (node (lf 99517413531813) (lf 134152364916786) (lf 99517413531813) (lf 99517413531813)) (lf 1486246157188972619) (lf 13429788191944845393964) (lf 3219847)) (node (node (lf 12819226795) (lf 115462277578826) (lf 12819226795) (lf 12819226795)) (lf 1728595) (lf 17114783927) (lf 9298239962830412316700)) (node (lf 135252682408119) (lf 14564368537) (lf 1148555359906676926) (lf 7822347328837284118582)))) (node (node (node (node (lf 13490266257) (lf 9298239990318203011150) (lf 13490266257) (lf 13490266257)) (lf 67624059232307) (lf 138003542139083) (lf 3326229)) (node (node (lf 7822122132367603810436) (lf 127553281785876) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 17114325151) (lf 122060556402896) (lf 3424597)) (node (node (lf 1342130966160048171) (lf 137449289236506) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 121509793849541) (lf 16175194287) (lf 8855220860888101011472)) (node (node (lf 16174686377) (lf 135255768875116) (lf 16174686377) (lf 16174686377)) (lf 64327672045637) (lf 68727731871803) (lf 9298113863140357341214))) (node (node (node (lf 24740957921293) (lf 107761535320076) (lf 24740957921293) (lf 24740957921293)) (lf 105015911276715) (lf 6241869901) (lf 3260709)) (node (node (lf 6862900449933387776138) (lf 1343524) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 117111747289221) (lf 16712016073) (lf 3195235)) (node (node (lf 59926403915789) (lf 137449960325156) (lf 59926403915789) (lf 59926403915789)) (lf 5436465227) (lf 1085498367919587536) (lf 8855148809891132719132)) (node (node (lf 64324987412501) (lf 8707908131370195288106) (lf 64324987412501) (lf 64324987412501)) (lf 134705007206597) (lf 14020088513050675347548) (lf 9371765736944066543656))) (node (node (node (lf 13892968607) (lf 111060070252556) (lf 13892968607) (lf 13892968607)) (lf 8389107765) (lf 1826911) (lf 3359031)) (node (node (lf 157234323775514) (lf 97867943788586) (lf 157234323775514) (lf 157234323775514)) (lf 14027399365) (lf 1941613) (lf 3457393)) (node (node (lf 130304812884109) (lf 130853829984306) (lf 130304812884109) (lf 130304812884109)) (lf 5436448841) (lf 138554908508340) (lf 9297978754052024352796)) (node (lf 9002857885867424759956) (lf 135254830145746) (lf 69826975227967) (lf 9372026945722454507560))) (node (node (node (lf 12013756563) (lf 8781695091172493295628) (lf 12013756563) (lf 12013756563)) (lf 4228341807) (lf 14967038111) (lf 3211591)) (node (node (lf 94569275629700) (lf 127557442535506) (lf 94569275629700) (lf 94569275629700)) (lf 120410416439435) (lf 139104127393965) (lf 3375485)) (node (node (lf 1071961176731410602) (lf 134153975529546) (lf 1071961176731410602) (lf 1071961176731410602)) (lf 185823505580115) (lf 66528440295513) (lf 7600815249972386922526)) (node (lf 3825655849) (lf 9150562459341049888920) (lf 3318163) (lf 9298113876334496874550))))))
set_option maxRecDepth 524288 in
private def p21404 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b8609c8a3b09421b0454b8a230c962c1409046d9881e0bda368c1b701e91b3607a86cb836e06ca35cc40f070106960d288d48d33160c35841a58d3204e436086830c96283409081a501e91abe1378ac08d1700e4345467180722bca332c20f149d18ce33886328c731ae431c465d8cca1972315c6650c55187e332861e8c1f1994307466d8d5e19b2314c6af0c511876357861c8c1b1abc306468f8dc21a3a34fc6f10d3d198637886608d4f1c0c35344dd8e1e1372352c70f0d491b2636c86e88c4f1b64313461b8db2186a362c6ef0da1182e377860a8d771bdc36546b58dea1b9a359c6f50d91137636684dc89431b1425044918d761242358c6b509211ab635984908d571ac424844718d5611c2336c6ad08e10a8633682a095970d84565444380360b12092c269024902be22180ae95f7136c17a4a5b805a2bea3dfc27514b519a601d83088c8b042c15086690de21912376c5b70b6519be15084910f7e19ba35fc3c30c411a6625086c50d5e1a6435f86f70dda06ac582c21b07a22c0e2b683810bb62c0620085b48e1b176c20084070b6a178c10d870d02421c3c09d86678cce0a82525c2a10ce219ba32cca4b0cb12bfe014807100b12bf6038806293af291c1c046d78942275c36b4ae5861e281a329c6db0e1e194a37ec40105ed1a2e57283088b4f169c37e868a95f705440954af9806601a257bc32306092bd62be856a95e710bc18446fb8db21bea578c249036929e609c812093ef134c4fb463d894229e431e4aef8992284a576c6ef0dad2bae26885dd0df12ba626b841305ed1be62d385fd8bfa1be2573c41115bd2b9605d806895c704dc0904a418b4e29041c04ae187a22b7e361838095bb13644ec46d58dee1b52363c6c709412b6e0978a4895b3004c07f40b580ae02d40304ad7802a0b0a56ac4db0c59292626d8a4895a7133c4fd4ad185b20ada567c34305e52b3620984d713e12b2e0c784af0a692b2600782c4958f11dc2fc43d788fa0f5a562c36d089a127a298c1890a6129a62ab84550ba904960928a689587066c0b24ac1855e070c0b04abf81060e322e1c2650b852af6242829f094a17e2502c00f14092aee249849706712ae61f7847b0c270da424f425b8922184c07140af84b602bc0654ab7802e0402066c261007e033255ac07d07720e2a30ac6e307d71ae430a42db86c212b41f582da94ef06dc2ad463b805629da04ac3c300320b12047c08f012a001a2e2c449153a18ec2e24aa780562a9a559c44904ca1714558c0cb0c771c24318c6b90c61181e303863a955f08bc0904aad8016001a555c03b000d2aa60198006954f0044552c079000d1a8e33482a08c0b1814351465f8e1e197a551c1890a692a8601a8006953f01e45384a9d84ca033254dc07d0711184e31a86b08c07180c3094a998db618d6387863494fb29f434f462180320b1a052c0a50c42033254bc6f70dd92a561be8a93859a0ae253fca7f0571281617282c28de7020c00346df83b6005c08146bd8ce60aea341c6bd094118b62508a0505e5188631687030c41160e30186de85b7160c16d86f30dc21a0a548c009000d2a3e0068006951b00b400346478c0e191a545c11501fd2a260178006950f00e40034a8583220d9429a47018e061c02540ca8105752a0e25085fb0d792a0633e864301e929fe320867b8d5e19ea53ec6f10e0903de07b811694f70adc339c4a10ce629e637a86bc94ef02040034a75849a01fc0da4a73810229c6018800694df070407a4a6d8902127a535c4910bc2295c3584a6983260592533c02b000d29961f983c694c70fcc1634a6186e6151a52fc44b089a0b1a52ec52d0a2d296652c82a08f7f181c35d47ad8f7e0a243d64a5b88b6014c06c46b78c0a1adc2484a598cce295e387870c94ab0be421a4a5387f2165a312c6ef0c4929460cc826f01ee0582527c26f03320aba526c9550452250a525c6d90c99292617989f593ea0482523c6870d291bf635786fc8cc71c3c3314a45849604b2335c53305421b7c370866a94870edc1c54a418d2a28fe37786f88bff1a642a985ff0dd528f632486cf8dea1b3a51dc6bf09411a0635786808ca3037405946018c02194251cc00d01fd28de00782c2946b003c00346878dde1a1a519c1bd01e928c61cb8a1e8c8718043214a2f802a0c8c16345fb8bf618f407a4a2d81ea28343244a2b86fe28a615d8a2793ca1a42311c019000d185e06480b1011a188c37a8616944b032405849ff835227fc1bf4a238d5e1a62510c01b058d1b0e36184a0943f12841bf86c38d861a5e36c8696943b0c842804a1b85fa001a4ffc6990d5e196a0d5c4a113fe06aa50cc0170141285e00d8100942b03240464a138d861282508c1bd1412283e07a8655141b1bd431e4a0b941227fc2504a09837a06a2304c6f50c11281e26689f0940b275c3434a03837e280625081a913ff1b0c4fec6d90cb127ee4ed812093f30c2c4f849ed93da0bda4fbc4a106861b144f982f693cf279c15b49f58c9e27ce357868a93e327b417a49ef802a27724f6c5fd0d0d27ae18789e985ea0aec4f3c68513cb1bd433949e3805201c403249e18192011a4efc00913bb00a4003467f8dee19fa4ecc4a113b2048a325c6ef0c9517f62fe86c18d8212824edc4a113b3192c4ebc6ef0d8127561a182f693a70d840c784af0a65) (ReplayFast.packedGroup 6 0x10f412f854b167d13a61e7838c861b18f40d284e916ee12ac09c811916921b0451d864b0d0e1b1454b8121023e2cd410d827f061a2d8c366838d0b6a16cc1e785db0b6e15a42b684f30406079c0c481b50cd608744aa46cd823204e4360864b02422d8c10d8431121e1b345264b6381022dc25a4c13909462db4360864b0d0e04845b1838b08022bec185831516920b1a5bbc4a313112dce1c58387000611f45b982c496c32d841c54b7387de0f72527cb730b6113a627481390d821a0c3258687141a048408f816b149e25bc5b18b6d0716100457d82f7062a0cf44f1886696db0edc1da8b6c96c7020404189190452257a580c41d084a127a527c4e9119a1b04362864b0d0e2cd418581390242086c2b1800f16020b0c1638a4f07060fbc2da85ed07b9293e16986c10d8a192c3438b3506162c1c09c811f02421a0c35a8a3b0d762d945bb8b63071e0e144f78a4f10c52dde0b5821b0b6a0e342f685ef000a2dd60408b5f81d601a259dc08101062cea580c33d0a422c0417b44e9834a25a40d28b5f02721b04325811f02d6048410d86830d6a28ec35d86c50d0e26140078b3506160b0c16382d305be0b8c1c784e913160efc24f85ed0b6a16c423a8b738b6e14a429584f296e3020c526890e96df0a8c2fc4b6d934629bc4514b6b8d9e1a0a5b4c22912b52d9e22a85b296cb0ed45b1c38916c3000c1634b5f834a26225aec34316852d6e1b7854296b318340234b578d821a1c5674b55948e0dfa5a2c5b709e52ce629684b493a70e6c1be46e9837627f40d44407881e1ba219fca4705ed069645f833f167206941b0c3431689069609c84df034a25bc255830f13a6101c08f83610d05101e187864f0c9219ec4f98a0d0d9e0aec15b840705e5274e18781390242292432786490cf627cc50686cf05760adc203c2f501e213d41c8839506b6274c203869896a70adc0228b4b8c1e19f21b0c27f141a279436780f501e20adc27a8259040a06141b0866a867f2ce419f893907a20d0c51d84a10cfe27cc5a782f305a60c2c18a82c3002a21422efc16f0bbe145219fc1390ac60f4451d84a10d8219fc4f98a230c961b1459a8121023e09fc2548b4b09560cfa5a5ca3b0cfe0c2c37a838f0582194e1698b4e867f0e045a582f309ea0cfc0c4853302e3194c0b84b4b96960bac5a8c2d305a12d3e1a182d0969b0bcc28784f496970c2c18a82c3169300544334b3582722cd206ec33d01ba01a2347c68f0d612d1e57d821b16012d164668b43861e18b25a0c015058a0b0c1f68453093d2cfe4e985c10e021b7259cc4a316712cf620086ec9677232c11488b09673142459bc4df03492cd6376840105e92cce09c80f4966301c401146ed824213dc10d86ec965f006c51189f3081e2bec596c37f16570c2c1c782c6964f006c0978b271653041407f4b27861613b416182d309692c9600d830b058e0b0c1c782d309d12c8e2be85508deb1bd42504b21846e06ca58fc6c11426192c4fe81a6963b0c3c58dc40f13e12c5611e8b14963316d42d985ef0b960aba58bc33d0c592c5612382ae83ab07540814b0f84360482584c6b50ca92c0e009833186620b1a579c1b703512b060e7870e8e1b0c3c1cc82ba8dd30bdc52386b88d970484351c0f504361b2a2b5c1890d4514be51186408807183432741eb84ee17620f4c3990dcd06960d288d4834f08a458641a591a6069458181a70942288c4f98a3b0cfe0f4435c890d03d207ac1be439384d205920f5c4a114461ae436086c514762a5c1c781eb123615f41cd856b1122079c03d81cb036107ae0e6855f0b6e2b0427b8849025e2bca0f4c6b906160c541878849121e004c163838f06f60bac37441a79606128451189f314762a5c33f859907a21ae41be8381080e100c0d3891b0afa0e4c1cd83970ad615a4448890f03d6005c2f18b170dd1069e2508a2316060f4435c8a3b152e0df41c0840708060e3c50989fd0d821b1432589f30cfe2c24179833f0a5e07a42bd857f0b0215642ae84910b6e06dc27b81a7027607ac52541e98b3215ac2b481eb03d21c32297c52f026613d2584c30f05d62c2448780130dd12c0e1e88b0f094227cc5118b1515f62c0c0f38a7511952c0e360864b0942288c51d8a970b3215b42b58b030b02086c090812302660a243864b1586fa0e3c58a4b178e2a0cfc35b4b0f894227cc511838106fa0e3c58a82f30806101c19f8a1313fa1b043258b0f035204840db812f027a040c009883a961f1284511838108021b043628a3b152e086c10e8223160616cc2da81e90b6e176c5874b1586160c3c5848013058e2332589c5b70a5613c2588c1cd0e1d2c3e27885690a5e15fc3374b0d835204840db8b0b825e040a584c30b062a0c3c510885c960f04f418a8ac102422bec2db821b080216ca582c57d07361542579c01302052b0609e831509ed293e43484e98afa153427484b0834b069445f470f849a1c0e03f81b28def12841e886f594460df2378c6c30d711bbe00d81028dd30b4417982d306160b0a373ca2906f91b860158079019e030a331c31505e508c632e868c834b0694118895d1476128454b8a2307a21ae448b824d14ea079c5814231834a166409c86e103ce128436086831446192c506811f02420f4435c86e715060a040fe82590462198c333810701e11b9e4ad8a751229)) (q (ReplayFast.packedGroup 6 0x1a0c35a8a3b0d761664354866b11fd1aa60d2801b02461b0436286870c96047c5a6830b058e0e3c37b466b8a5a2c9425884f30b0215962e0851394961c2a275c52d096215942894415806221320efc6cd023d048e0d284eb0036005c009800303be12ac0918b3706ee166436084a10c161a1c33d856d10f222b409e831513c210522b6c30f0cd5153e1c78401071513ae0d28123166e1b0432586870d8a2c1c50989fd0d82192c4348867034e22044af44158d8a1a1c325813d062a0bcc20a82f489d304f44fd441588c6047c27b84f5088206241ae84150a66160c35441df834a00342b181a5166e048c43f86c10c961a1c51d8a9709be077c090812f020606dc2b684eb05ea10044af808317022da4274838d16be090c5a444eb8d061ad451d86bb0d82192c18784eb164e13bc5b4854f13a115b60d286c10c96077c090812f020606dc50041df834a2cdc09186c10c9628ec54b84df0436077c27488f489d70c3c27544e98ac6020c5b48659036a2e3c0f38b3f0bb616a4274856c89d70c2c4e48b25058e0ed44e741df8436069459b812310fe1b0432586870d8a2c1c34186b514761aec26f81a3045213ac17a84010b661bb4097810301fe083c0ef85570716020445d44eb861e13ac43c863b124921fe493801310fe24a6360864b0d0e1b1458349278d82284c32586870d8a27f4583887f0c76249c0d389cd1103020c4ee4869923218ec43344eb86160c5459282c7076a220431d8928895b0b1c1c785528247128c0d2800d10d22cdc52786c10c96048c10d86c10d0e192c3628b0714762a5c250867b09d62d1c18782f5080216d42d985db0a4616dc27884ad000a020458944ad871a0e2c1e7838f0ad212b415a4b63886202041c64a4f90d22cdc275896b061e1b0432586870d8a048c17a8b07043610045278a618a4616d2434cb3714c221a2594c12f16512d7e2d78b6307152c4e2f685ef0a422d7a585cb0b024129860d2800d0d821a1c32586c5160e128433d816b09d6069426f811916e22d1c1878b4305ea0cf42008a610dda17bc09780ff0206083c5398b1301060e2c1c782d905692d1e50989fd0d82192c0d28b470106001c014885c96e31b04343864b0d8a2c1c50989fd02d604645b48b47061e2d0c17a833d08021bb4530812f0bda17bc08181d714e609442ab838b000a2d7a5b4c08316e12d1e4aa885d0c76069c4874b3d83320592589c1df0b66099c12841df84e6077c4634a618a522c4c2d7486982d62cdc2758868949f25ac4318b43067a278a0efc43d03bd21a64b58b430d820cf432586870d8a2c1c4f1886289d721a40d28a4f0d8228ec275864b0d0e1aec291811f02462c9c5a34a4f90d2069400d84df0ac6293c36084eb0c96148c08f8123025e086c5c78102949f006c5308b95039a06dc59e8a4f02452cf64ad864d13fa06a45398b6894c30ed4221801b0202157410a8a52949f086c5b484310b6921a60b584eb89be069436086870c962de43628b070d061ad451d86bb0036158c527812f01fe040c0828a61036e14a42f685ef172a2e4c434857d0a9e13ac2594a4f89be069436086870c962de43628b070ac6048410d8a4f0bda17bc5c98b3d10d20ed45ca855f0b522dca434cb7510d12cf634186b514761aec36086c50c9606945928b3d140d2e561da81d308862dcc52985a90ab12e4e4318b7593de00a45ba4b9184de064c1574b8f8b6a16c422788c6971b04bc54544b78afa12da5c5c40115f5155e2ab85b297130e5c2a9454f8afa153a530c01b14c2067c1618b8786de151a5c2c39711492e0e18a830f10b92e060e38b20966f2cdc46b4b71839a2dc259bc4a3166d2dfe00d8b70966f2cdc4684b7d825e072c0814b7b87a20df25bcc01b067a148417982f70616100416385b50b5e086c13684550242176409785570205296652c85e296e3040c0d9812f161d2dbe0e681b094c3006c530819f033a03fa5b6c1131677074c0804a4d871e10041bf49d5965e193c32d81a6918704f4022425f86160b1a101c57b0ab1069612f86c10d0e2b3c0d28203061e230a42ac3430d9b0bcc2768516834b097c3608687159e097c3608687034a080c18588550102020c03e834305ee1b3420088eb876a2d8242ac3150616097c1018a0510aa0d0c0d2825f0d821a1c17b840107160ed41d78aed0a12137c2b1852d0a26176c5268b6c916b020c0da485593de215216dc2d31671080e12f86c10d0e04e4362864b023e2d341878121034a27541018081010622d411488ea8407097c0d286c10d0e04e4362864b023e2d341878121043628ec54b84a10d022bb428484df0ac60d0c17b840107160e342da85b3079e176c23e85f908aa2d3c28985690ada0a8c10185d90a920b6a4eac1a504be1b0409c864b02422cec36086870272192c090821b0a12137c2b18b6d080227525b6c38b071a16cc2da83af076a176423e8b6e96d32da448a41a5834a2342564c2e515912d8e22a85d8969311f42fc4b3f8b6616c414c8ac6966b16d4526c5af04da1762463c2730bb122be10685948cb3020c0d941f9824219640d441f583f20a940fa46cd910a231c45788c10452280a12fc25f117d19ae17a840107160e3c15d443d80fa0ecc1c5430d876a0b1a12fc59902720c3418786c109421a0c34386c50cf6283417a84f709ea0adc15d80f501e2) (q (ReplayFast.packedGroup 6 0x141a614c38f0141309e26a84a0984b07342af4c23801a2aa2610c17702e60aba198c0150661307e03f8c1d836608240da4c1b8376306607a81a9025e086c09542ff85f20bfc5ed4ba3851a040c5d1810096f304b42da817702f617e212ac36704aa0e345bc838a982f0ea41624c1587320dfa609c4c90d05304612181f11169303e09b8a1501ea186e30d863e981b2ce423a83069817171c2d985b1053a148c5634c0983de07140d74c07843627fa602c1cd02010876264821c915b13444564c0389a2284a507ca0f035130062dc884c93eb2bec26d89f497ff09942e04baf802605740814ab783962ada0b3c111055e051c5d7812a81b702fc22880da82c7058c155816696a70c445a94bfd84120402567c4d3159d0f7e0c883650a650f6e1ef849507b52fee14380e297f310441bf4ad786462b5a0adc15b02aa0aba0a9c15302b20aba5fbc37d144e0ae25fac35106092fce30f867c97e300b40a4812a9777000407f4257829204a4095825717752fbe25384a516252f8622c8be097db0b241c04beb8292052c19d4be988ee16b42fa4be7853a0a4c43f4be587f20fd42214be3852a0a3443f4341853a0d025e6c01b00762f0408180ff0256099c5e64be1966e175c136812a97bf0d444af4bdd80762ec45edc01b058e0c1c12e83f308ea112c30943ef88e60fba5ecc52d09e92f5e18882b69793052c2834bbb8026052442a8bbb1792040a5eac5b90aa52f4e2dd85c097a310341bf4bcb825604a407f81031782099c5e54bc984ce2f225e7c24f0b652f36440812917970a3c5e4c195055d2f1e22d80da978b115c06d4bc3801a2f0608880fe977f2b7c5914bbd801a04440804bbb8292004c42a820f02052ee61f683dc976f18ac3464bb586e615125d9c0ff04de04025d8c03b06092ebe1338102975b09c4081434189020d025d5c2d905712ea6216838c87df0fbc5624ba7829e08ee11d812a974b113419b405b82a2296c02d892704d602e400880d69747082c5cf4ba1825a04a45cfc19904d20aba5cec3a105712e6e1bf8b998c3e1a6a534c01b04e613e453482c6972f140c282827308b217525cac497093622d453a84349727141c2818b8f86de15125c6c07d16ff002c1db8621058a0e241c582e308e62b1229fc3730a7d2de61f68b7588f6127a0d5c4d903552dce216830696e30a4423c80bb01d52dae0e681ae96d300a40388009124a015c13a80d696bf0fc42cb4b49825a04a4134819b02d12d1e267811e96730c841824b3784ee13fc2eb4b29839206ba201c13d1186100c08f4b27885a0c1c002838a964b0ccc56b4257805a04a4147812a84ab1134229838a83c70954151825683c3078c15481e0962f0f441684b138a8a14fc0cb8b07828a04a257fc33d06092b761158adc95ef0aec375c67b0dd52bb62a9837f15bf288c375452f8a5e0dfa500c22b14012b6625a8b2909e929ae1918a0494bb0e6c50f4a4f88de0a2c53545e38516178a337c46f051619ba524ca3b0d762ce208dc4cd0235290e09e8a489483093c09549d18c0618ba4e7c01b01fd273609c80f1141a133c34149cb8dae29724e4c07d1485249e0168058924b002457f48ff941a03ca47ac40f06fd23c600880cf00f2028245dc6c509e922e601a8068915b17745204881807604aa43fc03b025921f60178af690f713343164879899a2c5a43ac4cd16ad21a635d8a3a90ab052456c484f80320b0a426cb6b09ed212e35a86828ddb04dc53746e3849e296a36dc57d0ad1026e04d80da8c9b1bec32646cd843616c2354c3970de919ae0a8802d0251177e188862c8b771c0435645818ce60ae22bfc30b071e28820d5c22b0355159620683808a63103456f44eb806e093c09644b3849204b2220c1890a621b6c37186e514ae292c35b85bb0bc5105620085ae86c300bc1938304868b0b6453d43418a4e17e202fc03b025a017c182431380f6072c0d9425d80360b0a111c27502c908762968b6b09e9077e218816d81020e2a09dc57d096504ce360864b0d0e2bb40ef411b82360d84091411b834a006c091811b171a128451186c10d8a1a1c325801b023e2d3418582c7071e2dec468411b82461b0451d86bb15da1b1434381a50036046c10e816d025e04cc09d80ff020a088c12e88ff0a5a2c9c25985df09e20bcc17a85810afe11041a283410cdd09763608687082a2b3a111c07f14761aec360868711e22c9c567416d843a046c09186830d6a28ec35d84a114461b0457686c50d0e192c0d2801b0b32048408f816f02da2d34185831305860b4c111841504ba261220ac01b06160b0c16982c7071e28ec35d84a114461b045768b2f06fa0dfc17584eb1171088e00d830b05860b4c163838f062601fc11189cb04bb14b459284b109e6160412e856484470df41bf82eb09d623c210ec11b024628ec35d84a1034a006c003821d025e04f408180ff020a00c40148223165e21ec43a852d096607342be887c8447212c20a81cd0a5a12cc2be884e843b069400d80070236048c36086830d6a28ec35d86c50d0e192c250811f169a0c540188029043a2cbc43d8875164a2dfc0e6887c843b212c20a8b7f164a0734427411b82461b0450989fd15da1a1c0d2801b043a04bc08181b70352046c42a421d834a006c09186c10d8a1a1c325811f169a0c2c16182d3062605b40908223043a) (ReplayFast.packedGroup 6 0xc46488d719e634ce26a8b1e945328a460a4d319a562352697cb090d8d01664d084d11335007e001800502ba316c00f805898f30e5c63c4d2d82ba2492695c003000a2f2e0a58bca9a53103c4c14d279152135c44d4d258622210a278c3f50789080e10184f09a4701fc4584d218732346a19ac39906fe0cd415d4c19800a190c32e8c189613190c32e80f5161206a268fc22f15d5347636784f29a37001463b4d1991962bce03d8886928b217c12b89448c0f1324303433588020cd256cc5b70abd07560a381d491bf2bcc2af4717899e2c7a303c52d15b117962f280e30c0e1c5a447c8f900f6223a45ec8bd00fe23e2459c8b300fe237a445c8ed00f6222a68bc41305e931a62ae8c690ab52f560df8bd49a2b16bc689c2930bf1344622c833a83af075c08142038b6e080a687c21316bd31162db8c449a1b1ad459149eb881e13344f5488380f601fc441490181062402685ca0d11810cd61858c6a81a709ac069432d865a0cd25f9c1c107420c445f94d0987422852678c4cd19e133ee2678cfa9a0f10cc1834d058822287a681c37702353406038805699ff001433d8a2318c70aec631837e8ac303bc2b04cfd861608722b0c57b09e616dc2b04cfb8272330265fc00506a232fa57ccb7115f131fe33c869718fd15061cd837e8a7f150429f81a1033e008a67cc245025933de18589248ca305ec3284cf591a201f44434cf3910e01e44584c9589b63252328c005025a2be410d865099e313244be4cef87321602676c2cb056d18f6267863c99d7136c674c40f094227b451182cf0d7123d61cb88f497e72fcc50a4ce7872e1392672c4cd061e0d12671c21b1865338609e8cce96972d2c0234cdf890603aa66ec1850c89336e09e89e091ef0e641cb88f6816f02dc06a4cd9827e29ba274c4cf09d1335e18c86bc98df034c1358275025517f626585fd19491a2e619817b06a21a2a41cc229026e283a372c35118dd191e0dd88388217042c32386e499ab0e5c5d54cd3929604fc42c4cd18c52196a649c1bf1925333e267812089c70e840e084e2999b10cc1844ccb837603ca386c6430e19332626781391505331e2678139045227ea31ec63d118133160b584ea918306ec5994885910a01ec4604cbf997e0c22661c4cf192923de446807b11ed33061148120997f30cc0bd8b7100d132f626488a0997708b42658a0a9973092c0954bf397e60aea65bccaf004122ee45d8676996b0e8435e4cb38822134450f4cb1800a01c44f1806309db0a6c07544b587361bd2078c2d9141a279435980f115a213b425a4caf81520fec0114cad80aa016422d80d6866b0cd424f46eb819e027a2a8c6eb0aa132ae26c86829953031c05843cd87da0f32628c5b909963142653c40f09cd32962dc85a4994707840f2824b041222d2650c2951721327e26a86c6993b284c4f68697059e0e0264dc2291459325e05c8c9699330a341574c9784d6035a64ac2291415324e11481a896bb13245ae4b75861230c45ba4c91892612541e64c8f893612741e64c8d899212820a6c02d0299322e22785d082bf057c0ab82ae961304bc10d88808aa72c242a94c89881e0bd2386c65d183519ce26686730e19321e04181b0990b086c32c4c838496296a640c44b08a60c1a177c30f05dd31fe2078c1485ef136c17b4b5588e60f7258ec24b0cb11c0e2168b7304ab095418444ef899a2c721e5c2490e050f261e584990791139e5aa82f489cb133418786bc89c713bc27182bb0cfa19e432186c909ca03d2271c4e709c603d463f855289df284c36386bd0d92190c2a984ef01e92fb6206830f17d931fe364863e97db12844f9867b14261a5c1778bed056d31f616c858098f7103426b89ea94f3103426b8a1e945b04e45168a78847728344fe8c18829b053411d4c79837a27fe116841113fd28ae1828309061610045154c77943e1af4631c40118912d362668b4c82cf00340b349cb8992272a21dc20b08752de60198b7894931324524412389b6048a099c4cd02652d0e2668b4280b700b402d4b4980762d225edcbdb0609069626681a48b8b09942e24c5986ce318a0c4c18918b12ff61058bfc981b0c846064bff88922ffa63ac2e1182d2d1e09e8b4698e7136c17944b3806e12ca2e1c4490b852a762248a9c8bef0a4c2fb4c33806630ca520c037148131c6041838897d30a4c5f44b3788b22cda637c30b060931b60a5800d020531ae01d830698d309dc633c4550bad31960eb80fc98c70da41614c61876a0e2462fc003058910ee14a81f6887310ec249843898bb113c2ea4c5b8026057407f4533831214ca62cc50f0a65315e18d82c306d20c122fbc5ad08ee17da34cc3650d322a1262ac4a70a89314e0a581268bff06f42ff837c98a31a0c35a8552989f04dc5414c4d86a20c22625c02f064e0c1a624c30b060d27464e8806c988f0e3c622c1b70abd145636a851493af275c17a4c01881a27c2333c4cb1801150e2a185478946151a2f1c46f0bc517d62fa84a70bed197e333865f03d9310e1e889d282d3064c0b44c4180fe08d40d94c3f846606cc002812a987b04dc0784c3b88a2036261cc4a30bf130de1dd83bf093d30d6190830694f3133c53c4c3382f604b2272c4e50aa530c61838367061130be2e385b2985b113419c4c2b8a3a0dac2a24a6982ba2ebc199850514d2)))) (q (q (ReplayFast.packedGroup 6 0x231626a8c4e8caf231446488850732022c32b824b119e31fc15d831111aa296c41d465786ee02ac32b8884918b232469888c911aa22141cc808b19fe190400288c5197204bc1bb8c03010e0ac453780f5036e13c446c48c5910a03bc4ae80ef125a022c69d8399010e03bc0028377056231e430f885b142a06dc0e084f112c122160778d188c37186c50a48558a02146c2d746e58b8e2e4a354c4a7133d03be07781a306ee02ac32bc0870109181e2e385028af70b6449a44158cb6306a203c4d3080d03be20a83d101de233c35c8ce90d261a4433f89e50af6234c16c8ad105da2c5a2bdc0ef119e33a426984a311ad10560778909119e0ad62698ce881df068c055808b00060ddc15a80ef0c0e10542bd88c911a618fc38b838f11aa171c2af81db010918fe16c85ff87a22fda2bdc607056a000c25188c91a66235a20ac0ef07a20ad4464841509aa235c46c83970af5105635488d881df0ad407788bf1a6a142448442b5882a181c04582b50ac6001415884a906a205ec182830900ca04a420f837117d51056303808b0bfe105415a83d10ac6000c00282b10946235c2648a1313fa1a5c1c08401060e30c4184834f16f2086c12281a9187206dc2d781030b922faa303c0ef117d17fe46c8415056a0f4435484c9072e235c2bdc0050dca1b9a20ac11901de329215ac0ef11b6221446a8003094a23ec46988bf05b2304c15a8a490d661b3c46c81050c0e040442a831903b620d215ac397000a13246098a3113ca100462482b481df03bc20a88d5198e2322077c41501da03bc2b1857b095200140bd835102520c14032804d169115ee04588df01de0f4420a80050946235446b84c915de1b1c68d8c470d2e30641c785c9070206dc200855d18620c242c684dd869e127a077c41511be242446d84a511a6235416c8c130a5a132452486cf01de1b1a20ac08b09ba18fc1e885ff0b8e23141c7855f0ab206dc2bd88c9045206a432b865b152e288c2b483810bb61052462c08b0b8e001463c86e70c860c2c18285010a0e06740978c2b01ea12e453b45ff8bfe0e5c46c45ff8c7e0f4426e800518f233fc373864306160c1446281bd0bfe03d4366c5b70d9923164738c2706a2241a31fc4dd01162324114863f11b2171c48484d514262a4c4fe88c49213236c47dc4a711ad18fe1cb8a090cba31e22fdc2a704a1137626f82e901160464682863f0ac60f4446f85c71816311c10d85fb0116166446984a905b2142426e86ff17ee0e3c1ca855f0ab216fc1098a5316be20422fdc08b0b8e23ec1c7855f0ab206dc25c81a90a06195409785fa91f7022c2e38c790dce306418581b70a0212e42ad48df9a0a236231fcd0511b2236c04585c7000a129c252863f11a60b6446f838f0abe06dc07a812f1a81237e0458c790572306433c81b70d2e156c1bf856f082923161c788de9167136c58f46cd825e141a31fc08b0c8218fc67f89fd071e157c2ac81b70ade1b340d442038a5a080c25840ef9612311c0778b449107171c283408b91ba220c04588ca8b430e64549408b8b42022c11584d91166000c36388e10c0219740d481b703762c2c46248e1873229e22d0c8b31212022e04588b30732168447088b30732001447d84cb18f6231412b8cd7108123ee53c88c51a5623ea2d0c08b11660e642d088e194f223822d0c8b303760e6460c869b0cfa2a52045c08b0b4200144598a291a4213441a888e48b4322cc6228d20811722cc1cc81bb18f233fc30f86430cba06a425085a1182a1a444f282b905a6022a051c399037632ca045c0030376332c045810501460092459c8b319e534161cb81bd1967306463c48b39166237263cc67d0d3600146314bf98992269a459cbf9116610444418c790732305434889e505720b646a584a312b531e64598d1897f322cc2088d451a3122b61e888ac91672fe463c84d91165329660188c8916708b420888b298f32fe41168411119222cc26b84d1119e32fc46b4bf988222fe426c8a3111b12fe6464841117f223645188c458996300e44288d497f331e446c48fd82a234f245ec8bd06fd22ce4598a1e8b0b16142ac48f78996329245ec38f111d22ce1c78a13111f27f437d81a9188a1692442cd2b117d220e45988851105222608a8c5a910b22cc5fc807b0346222444784d9082208bc50f84a10d8228c41c788f70c52192c51f80b1024216942db8c25110a04e409b85c4916723f41cc8bf9034622cc45e84d91525242626c8d2091fb2fe448483991806238447e84d91a09300e6a18ce892132fe4601839919662424549c6830dea27945494cb391d232cc4724c03800a0d44514440787a20d0c2034bf995e62fe41cc88dd14f2233a5fccc0309460e6403f8bf9061631ac2008c150d22279415c82d911a5300e03f8bf9061631ac2008c150d2e235c60188dc97f30e6415d86790d2e22c45fc88dc9a972594268895e8473171c280414f829e08e40954d4983e22daa484c4d509b224226a3c5c7185e16c45c982a7158d35163618c149a87136c26b88e89a8304a40b98b9289e3171c2784d3f87422c8a69ec3270a0d34ee0a88a5b18960c9c2d5850685e30cf41784d398b8e345424085ae98170014605812c89e3157c2ad8c8109e1311e3638d1b188e306268ac5c71a2a30ba514c399060a0c241858401145134de2e3855e9a6b) (ReplayFast.packedGroup 6 0x2e4c60b85928bef0b645fb42bd90fa2abc5178369057915e645a8579094e17da6dcc423153136de1da838a9b6b354401a8c3706962ce26d9c0350e0536c61d7849e9b5f212c5914aed873607045764da380f600640e58da2819b062c0664dad86960c1267fc3b5058233fc1624d5789ae355a6d5c02f1ad936a60e781b09b4f0e5c31f4da5839606cc6d1cba30361368626c8a009b3f020c5ef4d9d855e054c53ec10f01fd09ae13580b901b117062e08a7d074531e61338c789b3711d41b3849e9743065415682a7174136660178702857b30dc15e8427060d365e18c813d09ed36561258be383662f8c0da4bc787160e2420d83d3093d19c6217832306360c7c01c83b70752127c5e384830ce12f1e06280c104d62f1a6c9c03904ab10bc12a420d841a15cc529c4bf14a53646625836108ea0c9c00a8d0518b20b1c1f98a5f093d2f8e104887f11022f8c5c841ad835a2cfa6c7ca17004a025c2214a2b802e28aa6bac039060d34961908bf4983f00ec3814b4f861e3492565c24f18652a6655f8b4f1889274603f81b3183e2e421e5c03714ea313c1e544c588ce35d2066c0cd007e2742257c19f098a31520f6c1ff03d9042e56584af0215179623785110bc906260c482871531363612185b5053206d26c5c28308da038a6c4c3af16c1361e253855f0ab2074c2cb4d8584da0aba30ac3df0c2a358a5efcbdf16dd09a613482af048a05926c1c46b06b61ada2ddc4490b76170a6c0c4c314a535fe17082c49afb163424f4d7b8c1219526bcc01113b92e1e22c84f9170e2b2419d4187830e01ba12dc46d04b535de1b6849e9aeb159c2f04d6386ca358a6b9c3d5071935c6133828f055d152e4fe86970df606a41bf854b0b4935be1d4849e979f10cc5e74d6d86462f6a54cca9901c535ae46d83d111a135a61de82c49acf0ccc1634a7f94fe03d241bc1c1106d118e327862901610d1e231835905d60d1a6b2c13710c9358e0c8806e9ac310c453a8c990e1d357e09b80f48a2b14b428a8a3a9abb34ac5554d5b85ba0b0a6acc3b5156d2d06161832b1681355e20689ec956f2adc1c44d5584ce0aba273c39709cd354e0008304989b06745da49d789ae10344eb4555806a313227ec01b01fe285c12e82c509fa131c25283f50aaa084c2ca4d51806a30326a7c00914cd35361908b3900020b0a6a5c00f154135165d4842d000a0c226a0c1b70ddd2ba61a18ae899ff000c67f4d3580060e141634a8b801a2a2a699c3b9039e157a5fac03517e91b4609b86d09a6318a45124d2980fe29c2331c4cd0cc5348e12581b49a43092c45a4bf787322fda68dc38f18e11b6626986d89a0f04e44264d0586420b0a67fc2bf0715080e264820299df0c5409e866699bf136c08f49f5861627d21dec3bd0782127a666c1cd0ab9328600d810d1942009a665c31113d102fe1208031017d174e2e985d9083a1154622409787ee025a353c2e7001e0b1a22bc3ed08aa127a048c2730ba9012622b82750092035c0488006882f1ab435384169983066c0b0445b851a07da025c04b08b503ae23c80ea996700140d94aa580162a92652c141021a03fa30cc60b0c312f7e0e68bde844706641114ca1833603fa64cc1ad0106311404e8c7f8062030a63dc271178931e61048c9898c714e45cb4b9b87362e6c50a4c4f841232e46508a449893171c61785b108ee112c21a4097812e02a20bac17902e9311e4bd89670632217a488c911131e244c20989769223311c208840d1221311e694891e988b020c1c54b4f99022d3a61cc03b0251306e0e680fc982b2e144b48971073622625c2cc15170a227260ac3a10732262a605ca5f086d151e2a38528817f01fc05f82970369300e24c83dc97d7018466f806488bb0dd42a240d988ba036222dc45b01b1024e04980d697bf2e8c0d94b9387f2164a5bac55f0ab20fe4109859696bf0ed41c4425584aa0c1a5a7c3ed16e92d2622583ed08e6127a55bcab705892d1618882f496630dcc2804b0b986229b41844b09841208342ad4aef89a62d5a523c6b9148e32221f7c3ef063e2ae41844ab7858e0fbc1c54aaf86460b0a54ac115156d28ae0ed810081330d44515405180a202645e34167821a059a201c4cf080529de26c8aae83ab005c0ea418986ba062252dc0391a0d292601c8ccc829f00dc0a74a0980122cc22b6c4cd0ad9033e06780be82eb05d415749eb84d20942484c5c70b5d23ee26a8c9f0c023302292c3970a49095e016825691cf002c55448df822a00340804885806604aa292c03b037a2c24077c69b0cfa318a045c0ef011614941cc865791a618fc46d408b8946022c46780ef11ae236c159c3d109a60d0c25086f50d022d3c159862c81df1294253808b01de33cc46988cf11ae0b642698cee811703bc04580a39a46232a045c0050a4a28a41cc8cff11be028c292808b01de001446482571a42195c46d83d103d20c2c68388491a560c6448b4657894e235c695811d89922352051c525073222fc0dd8c790146190c32e80f50352232408e8d1a8a4b33cc077c65701de22141cc89eb119d03be473808b000a195c4428a290732346c26480ef1192235c2928a4481df00144428a2901de2f7a32bc0ef0cae0e6468c465791f6195c549890789b6233a47dc8e70cad237e61388de91cf22140028a291a42135446fc35111ad)) (q (ReplayFast.packedGroup 6 0x2f62c3840104360ddc46581a90cb6288c044cd6b0701012e44185c70a060dbc2ac8d370096113423b849f0b1a161c581404b9106171c281836f042630bc1338293055e14f429c804b0ade3452025c49510ad00762e385030ab212e400e85b30b6215bc581403f88f2019a00ec01d079e00fc54d88d0807f34dc13385c70ab2140c00e83cf1106084c025803f18e2093412182af032e06840448093889a11d452a408981d6019a01fc8831a6e171c2ac85030096113413384b9003a0dbc10981dd007e12542c38be5011214e458a809301f202f4216801f066d03363c587890f1e11941ad85ba817b113421a80a5810a286a049c3cf01fe000c1c48d6a811311341b78545033e03fc62d8001066e10cc128403f9106113469b82670b8e156428184b906de084c24f85971b0e10ac257803e803b220c2e3850306de156469b82130096113400e8d9b093e11e425c859718aa01b60cb81a100cd00fe5dd8250803b220c2e3850306de156469b858d003a0aac13385450a3616c200ecd370b8e1564281801d0096171c2ac858707e20fe41fe858d07c2220c226850306de34dc10984df0a92166458185b1192e00fc1578c2b18f235c42a282910a1201b441188250fc61fc440687330ed620643fd879b04ca060c224808880db2c6c2f1806d0ee61dd43b0872b0e9a1d443b2875b0e7a098c0c1808986b60804337406d81121cbc39b87350e6216fc6c18708807f06040cf81970342024c58d806d0fce1cd43ec87290ee6081c01f826101120292036c5bf0e0a1c1c385869f0c060e8c036872b0e9a1d243a88263040e292c144877480db0224397872d0e3200fc1b1806c8127208c41287e30fa21fc4399876b04c6081c14485130b85012e1098909185e0a4c13382af0a7a14e42b78597092a345200ec5c70a06156469b821303b202f41f0801d121230bc14982af0a7a15bc2cb401d817a122c24483e11a6e076404388830b8e140c1b785590426137c2a48599089a127c23b847908e60074411879b104a16fc37f84b914ae165c2b1828a803b0dbc1f0844d093e109c239842b091e122c2a4859907ce0fa400e85bf0e0a1c1c384869f0c0618c41d382b1066e00f454e80cd0126012c3968719031601b2066c76109860b9a00ec8110fce1cd4049801d0ee6033439440bd9a6e076c0e781d9010e220c2e3850306de156410984df0a92166405e845f14c60ac404a83331b02130c2b185e912121edc215847908e611d461d8c55041a06040cb846f091a0e9434e860514ae1c242df87a3051620ba246c7fb0fe2208c40c88250fa21f8c142851104c607fc52c446f891a2c6c41185bb0ed502f669b81db039e076404388830b8e140c1b785590426137c2a4859915da113424f858d07fa0fe41f88587012a2a6c58185b1017a10d417e8251064e142429c851f18761edc157827d052211bc2f18b1b888e11143b945e38bc60e8a237c7f110461e6c41287d10e661f8c0c2826308de081c52c45e38d3a181452b87090b7e1e8c2f1882e84a315141538b1304a102f622680bd017210cc04f8011066d2c0e2e3850317d2146c6a34aed9a6e07642e385030ab2084c4848c2f05260abc29c856f0bf1298e44185c70a060dbc2ac8d370426125453189090be2215c29e82ae94c7125424988830b8e140c1b785591a6e084c2158477084e16c419b84b90b2e315415381970cd609422a9c5530351282603d8b7e93a313245ec487981061a343008685141a133c09c86ca909f34846278b1c825700dc12484b313a204aa0e2c1c503920aba2abc43103be1c3c1268556906710b4180452f8642298c68240a986422ce460680a888c7068c32381bf037a20ca073c315043902d653b822f08c5025e57686cd012d02a6310884f06d20ef204bc52f14dd023e5028ac905ca2a2c46f8115009a009c1088096803f277c00f88cd011e282200fc0b5145e233c05480b50886007c46a8a2f119e28841858b0305be2c6c458887901cd2c6e468801f11aa02d451788cf099a28841858b1a8153003400f88d5099a02a450440b5816a282612b88c8816b001405a8d6d119d02d61c7801f11aa003426d80a911a202d437b88da815318ec04180a8803f2c94199801e816b136c002800d094e235c1a184a10c5a04cc597830b02d601c405a88b0815322c458f88ca811f2d7446784db002634b4469802900e2237c08a80211412023c10883fb01512d765ae88d7002600bc003808b11a202042aa8351084632c25aec01309aa1b04363864b0cba2d74467802f000e022c46880830102232c0d388b096bb13545ae88d31a5b33941a288d5061634b25aeca8b02ba2d7446a4dc5838a07bc0d84dc3862233b43164dc198ae30dc1634dbf832a0a540bf40e7806201c4171806301ce127a27ec11505ca13f26dec01100260772659c24b196629122e4c5c70b920ce2626c5c70586220c626850089db018c27680649b7700140008d58985318244f280470576031c6144c178272337a43bc23d0b61215e2f485ed0b2e0ab42a24287850e17923dbc19f022d119e23284670f9d085e1fe82170b2d1eb63d6828505021eda2bdc57b125d191e42b864710ed0a2e14585e080a309c4028454386ea06842a14bf7958a109c55d43d9892e12741ec4b9d8cee1a1c5674b41802a2d025c9c31b093d2abe16c8b9c8b27) (q (ReplayFast.packedGroup 6 0x2e4236871d150a1f2a05cc78515461dea029c0530e8e1f0438e87cb0f8e1f3422483e70d31014e05c80530fba1ed40c4878681731e0405c87b080a709840cb86ff07ce18d43be8bfb0f5d012e01f85c70ab212fc02985c71a6e1564109803f094612ac00e84df0a92166405e80e306ae012c0c180cd0f921e0c3e187d10fb211b407c40cd819a1194234877e819b038406687cd05921f12070c7810f621f1c05cc1890fa5012e0718357009600fc25180bd0b8e34dc2ac82130b0a0294280801d09be15242cc85b1013e02e43d6815708ce0514075819f0ace1d143dc80e10f75067e12887d482af1f243ed87c30fa21f6423580f987ce065a071c03f094602f4071804b0b8e14042c2818b1a6e156410980a50b1a12ac00e84df0a92166424f845f08ee10ac2d887bf013e1eb40a28337007a067c04380f90f921e0c3d981890fad03e607585c50e96159c3a240eb8fc2159c3de40e3959200fa025c03f094602f42e385851a6e1564109801d1a2a012c0cd8092817b00fc2e38abd0b622dc448440a5835a2cfc14681f28127171c00e85591a6e084c04985b100ce027e1478b90812734dc2e38559042600740c1806680a700fc2e385590b1a140418e8325093e109c01a8308807f171c2808d37003a09bc2ac8213007e165c10b8d0f16ea024c0c1809f014a014c19380bd004e19945f38a50817b066c1578035053e01a2029cd370b8e1564109801d04de03ac24e849900a60cdc149815e814b34dc2e3855904260074049803f16ea085c13781cf184a02f4149824b033e199405240bd8b8e140400e8d37184a156401f8d0f0426024c0c18597092a12645ba821704de16cc05e832710fe294405240bd98e2060c137843514ea13ac14c866502be02966608026813f024c2e3803f16ea34dc2ac8d0f042e084c2cb8501003a02942d982f900a631c41038521167e29d2029cd37003a09bc2e38559042603ac106815d1b7a014c0ee8a9b013e01e410340a58126171c2ac8d37042600fc2cb8495052614842fc40938b8e156469b8213007e165c24a849d09322dd46878501003a16c448480e3017a029417c809318c20cda052c5c70ab2007401f8b75042e02940cc819b004d029669b85c70ab2084c00e8501007e343c2cb8499092a16c44848b7501c602f413782af048a090c0b080eb03b603ec1068d450149038e48485c70b6234dc00e826f0ab2084c219824d162a03ac0ab820c817302e43df40bd864e067c54d8434807f171c2808d37003a09bc2ac82130b0e03e401f82af0bd616c44848d71052211346cd80bd093e0dc403340bd9a6e171c2ac8213003a14042c380f9007e03dc13782af0bd616c412387bf121211346cd82911ae231e413e856309be15242cc845f08e605140f6826303b20f8c05e84470506038c3d5883106ba096a071c5e10e2a18e435b835d01c61e9a141c7f910420a0c2f041d987c6098437f8a570c6a178407187430f5207643cc426384de084c157827d0a92098c13086ff14ae18d42f080e30f49098e3fa87a3105e0a1c40e410b8322042a0f6c26f04260abc13e826303fe0a0c2f0876f0fe620ac414826503da19842b542838e2619840f6426390021e343f582870fed05160a282510bc21c4438a87010c7209843de87871b161f32128c7db0fc21f3c3ef874b07c607661ae85ba828b1f543c087b1050e1f1a07cc31d064a127c21380bb8bd2242201fc01d0326066c2e385590b0e140405d832f0652127c2f489091b3600fa05dc5c70ab202ec2b785b0819b0f8c0cb40bb8176033400e8199032605540ab85c70ab2161c2b185011a6e09bc10984df0a9216642b785730ae224240368145084202e46cd80ab049a0cdc0ee8357010e03e44118811105e2c6c1f38a4e81f32acc3a487610eca1d6c3b587710ea21dd40ff83e708da0a0c28784408177033400e81570b8e15642c3850109be16642b78571121201b40a28421017602e46cd83370f2a1cf43d287910f461e6c1ab846b01c30f9c2dd40cd8b8e156428083cf028a15bc69b801d04de171c2ac821302aa09340ee808703be02ac0cc81930b0e158c28084df0a92166448480f9084210ac05c849f1b362b141ab857303b20f8c07080cd08d2065c3fc87ed050e2012066c0cd0e7103860708251050a1314388870104c21e4c164879684c311142df42518f562acc3a140e187c611a4141819701c202f431a84470d5507660ec846904a20a0c07086370c72198438a84c503da1f52128c75915661ffa0ecc73b15661e7a0cbc445032d051600e814502ae0a9c2e3855913d631c40ec856f1211083624c849d066d081e2d985b108ee10d424c849b089a165c28085e7040306742a2406d80da0db459841d9889a10d424b8336833f09bc0ae815f048607720cbc6ad0e0216fa0c5c493089a34520c1c29d1721042e0ff810a8303171c0ce8b15055e16cc2d885ef0be217ac2108181093a14ec2cb41819afa151207cc5c70b6224242268479017610d2036c3f905cd012e4848c2f0be2355200ec5c70a06156425c8883009624242268d370b8e140c1b78559042600742cb8d9b093e315423c806c817b1da43bc87410ea61d7c14285e4803b171c2ac83f907fa012c2d885031a6e007412181c5033e0684013401d8b8e156402589091a6e16c400e81b7017903ae04a844303b9) (ReplayFast.packedGroup 6 0x16fe20684d7094227b45118565859e1592175c2d9068a0bac58b451d973a2b4221ec02d1521107620e843c84170c4409b89db0242147410545bb861e169e1a18ad48b1b135c2d382f68a83287c1c7854084070b4c18582028b0b333c32688f68ae71c3436345718a36348a2b6c3431aad15ae61b855882670d0c09945678d2e22f22a0c9f9058d14f60c28b2b14f114ee26b8bec8a63135c1e885308a6f0c4435e4535862227c42a786bc86af04e418783568a3b06dc642451b8496313c0d9435790f20d5c17a8515871e100462245138d2e2dea288c3970ded12b633385b9061612b226ecda3062513160068bde8987005c0e584b8897f36ec37944b9990e2e8c32c41d183a22ef2201c2e3080512be1838c311a210cee19d8339076a0ea45858b34891f0d0c2ef4481890217ca246c33316d1122e0a588848913071c15742798ba2322c1d78c4481b309e406c4487978e108c1c54373860207b61a481ec84db09b4633436b86d60dcc6a64485876a2d9455c82c0890708b40d44355943a30d41aa850488f30d2c26e435584ee3172030c06109060d5223bc41b1b1111be0028ba887d30ebc0cb849f060e0fa4002838c870b0e1462f446d88a635ba235cb01070d118e2ae84630ab111a60078a7283c7078c5b8866888cf020c5f14465966e175c13986ee88c709cc2eb445f819202d222ec4850be911361da838687270fb46d8419983320e4a224c0131511111624f8c81178d0cc600a83b5061a0cc46bb82c486630ebc19844418b6605142d7443599520282201c2df093d05a61f983af1066184c161416382c605a409643ef9b7623ac1f78cfe830f00540c343fd8c1a27821f9c31f17250fa6239847b06010f8e01a8dac87c31474280436985820b1c1b48d5287b30ca416f8a3687af0ed400e43a7865e0ebc20e8b60874b0ca46ad43a383c2328c69082a904e60292145c68d05150dd618c837484cf06d413381b086eb22ec15b41978846065a18ec325063a127a1b8cb4b056d0d9e307869a86c729f4157435d806a0c842978c35058e297c6da83c686af0aec5408677036e192c5878658867f073c0d9420b81ea2a04320838f13e62e2c622416788922f4a08bc20b032a0a546df81170066059a0bbc17302ee2e446b88884866f0abc610803300ea2faa0ecc5dd03b10be641f8b4f10810bbe1cb85fe85cf0f3c68d409d813a2f12164c03b1531030e04185d304e62c82028c003000209343878a5b0866014406142bd87a22b9a14ecc45010222d432c80c3193231ea149c03901021c0a148c39715250a3e0048a88851719f42b64289851e3612143c20f1ae10a1613b84ff02d1098e1088b90819f00c4034405790fa0d2c131402b8056033a02ac05500ae04bc4fa4283862a336a13ecc31060e0c9424f4263800a28bc56b887d04c332041f984dc84b728bc191838518d5094602e8926840f133c36341ff86462fd20f6c34d093d07662648514835b0c8c52d41a1867e15020cfc1c11189066e09e80e6832f106c24f418f893e0f1419485370a01063600b807b1b49062e0078d8e8313312400e4187805e0af20c2c4d71801060e1b78b868097099402541818102364a0b0c4cf1b2d055e040867081f7133417740f986c6061a07bc07f15e103ae0068ca481c7003455540e187b22d2205ec4db130502e616c8614813f0c64201409387321bda033c1a108b9014e1a88a48809b118c323883710a5012e5ff8449156100fe580838c804b10ac24f401d8b8e156400e803f033a009425c8c2a804b34dc00e803f033a171c2ac821304de0abc02682910526242412282430302014c0498375097231542cb82171a1e126424a80f70096077407d802480a700742e38559007e06742618b75094e2ed2026c5c70b6217ac2f784b90a8a12742cb404b84de076c54d816106c210d201fcd37003a09bc2e385590426137c2a485990a0200fc25585850b1a02e402984c10096128c25f80a500ce16cc2d880cd157a060c563849f009a09f41ab831d172a03ac1eb837703be1efc04f80e3017a021c0ab40bd888e03e4070818507461a7435086350b0602f43d38d8b1005061624483e70f26204c0c487ee81f3111c07c82650b8607fc2e086ff09120f9c31a878917f61fa2075c5c71a6e1564109803f0b0a128c05285010172163403380cd093e0c742d98b950b622b1c153801d04de014c0c1804d065a12fc260815703b62a6c075816082af09bc10981dd01f6008a07cc2650b861c1c3858583149602f40c2818d0e3d038e07c85c30dfe1c1c31a8583017a038a0a2c47d1a25042e484847d1a2903e640788270ffe042c39240e390361e746c587fc813f027c07c80e10e361ddc071875281f316fc13084870eda1d8c3a781890e75027e37f87070c6a160c04f80bd831e14d204fc7670eba362c39f40678b8e156469b8213003a027c2e385010ab200fc2c685850172014c69b8213003a09bc02684a3017a019a075c4eb086901361b8819b009a127c1578ac9066e03a445c40e38a1e1852070c80b0ff21c84085881e819b16cc23b85b08173128c0c5405386ce366c53689088097171c2ac803f0b1a16142808d37003a084c2a4804b094612fc0c5805316aa2422029c4ab09be166455e818308fa0f5c24f81df06ae0dc43df8053090e02e436e87010b7e1f3423687868173))))) (q (q (q (ReplayFast.packedGroup 6 0x18841e084028ecb006418f831b080635a2256c10101fe06dc09784ac8cc300d4330456b892a15aa229c0291a0100ae03c802a8677114c19d457180f615c23b1c401081e22c41278a6109d51d8600c831b063e1d7e1de8d7f093d1d7626780830a9d1d6e64388b5036e086c5164383870613642678904870723a426588e286d728741b583828a570c54521437386e6100a28bc52b0a2d1d3e6218adf037d1a9e1ec800f1a0a14bc19083830e9e1a9c2e68a648eb335fc1f9471389b21c4a2c2c413045e16123a9c25b06d11cd626c87348ea304bc10d8a0e8d47104411686a28e2708ac389474f87b2171c1c1474d8642296a0dfc1bf16091d2e207866e8c9b00ec32646e9862230a206cca1304521ba2069c327124901ce0398cac816f036406980b70b651d26267854e8e8f17940424745800632242078b2c8e8700742e380cd186d1d061a186628e7f173c43b4729884e1ca21c1c3830402287239ec3330d7d1ce626b87388e7733dc57d4739800617aa39bc13915a51cd61158ae2891f136424747158622275a351c53919a22892333c25f13c117de1e885f68b9301c40048cb688bf04dc22f454f82721a8a130c27304c10cc600783b5061a317c16f82e3160211ac1ea8575066217242d744639b66015c31b437181920c441b843f985b2134c2a743ef882627da1b4c36908c50e162be875684b7307c12d863686d30ed41d783ef067e0da438a83f90709118e1d7846284ab00dc12a432b8656356a1c9c3d507262d0212ac08104a9106e01d83af186a3034190866708360c741d482e105811cce00a8a8c88c70ed41f78733067e317c1b483f98846127c1fc84628e670ed46db8b5f067e108c1ee83f108c503ee1a18c8d13e603ea355c40d0d5515ae2c3856a879b104411688ac8217042c1e6454f8a9e27da398cc4517722afa2a7c54f0b011cbe1e88a1309421a5c34082eb070107160e281b08e5b2bfc168439385ba0e4a070c3cf16a1030607083dd08fe03021abc321006a30d41ab8d3514690d5e38e8a3482d30c845b98b2706ae000424b81688e571c746a54729806a11e4184466187760efc61b84790cc11c961628a530ab91c8665585b91a3912ce2598c9e8e3f0e6c5ea447788ee06d238ec00306b91c6e0ce8238875f0c846dd833f075d00fe1d4803e8e330c8400783d906ae0b1a333c03b009e0dac5894485878628ba1d6c3ad090d0ebe2428b3886070c2c3334157885e311455f83ed00720ebc0ab83028e2b0ed41b48486863b00d423c831d06090c0e23c83028e2704dc0fc462380f2188a384c39b0e11088e0ed82228e230c540c2469d98421a72385c31103091c260df8dae8e0b34ac6114701882608bc51240bd89b202f2351c6c10d8e192c32186a3199d082e26d820a89db04f409f892a80ef01dc276423b8d0608ec50946f392f6134c4cd46ed825625f426889828dd725d4268896e80b301642658bf88dc301f43114465801a2f2a1f4c3e90376119236ec96110b6225c376892c879b2d8c21881df079a173422046d9821a28e2085cb630862042a32dc00d1b3d15e62178039153114e60dd84828967197464944778362099c0f282a504a511960df893a87d3224c0de88a48447286408082230205030e061869a84cb2e0c43d41218cb6193c1158121035204bc6a040c3962210c412680c30b65059e132816682d30ea40b4435787520fa21aac4db06ad013e19083548093013c024445d806614e213cc0c304f10da618d8368853f0a7c22e445988b21192228c579157d0e0e1908506867f0c7c23b40e18706038214ac4d71a2d02de22880b684e301ec6d4409d84e20272143c07b067d06560ca8286812f0e6c04b40a584120292095c4d709a6269a07bc0f702560a5425946d78826347a365c9e718e51ade0058a9e8d5b04bc10e46ab899a1502350c07d15591a7e2c4855c8d3b00cc096406198b2018231dc40f0a8118660188a34891f1b04341864b141a177a230c453078910fe269848e882f285430c89e087cb136c29a435f93be20f214dc40113ed098e008863a80570044370802b07ca100414d837f04c60e3c37542bb8cf6288c15d82b906fa0d7c1bf43e591e22934370435f88c210fc1f2835f082d036e02381bd0095031606d80c48b4f0c2c2d345178dae145a34dc4310aae1c3c53a824d1ac216cc10481e50b9e030a28fc3330cd6054428f85048d330d0c36c467182ea33e415745d98b62113c2ec466f83822e6a31bc42d000a000c5b983090c6e0c7c1c38ab90589199615b82bb05a60e3c1ff402f802a00ba330c4270611014601c807f00a1181e3038a5a80a30144003460789d629041428bce8a732e9c1578c21160d10d60e285390c0d0de61c783790869196603d8d948c9b0e6438680ee8c8f01ec556463980fa307a1b9c42706e518de18d8453064210b431b8005067518de2168db717520e4c23e8b348c630ff425044158c82105230acc130c1227821aec03501520d72309c4c919ad09862e381e4805f00bc56b8a2f10fa315c1304605884e19a21f7c3ef089917fe1ea8c91070d17d62f68b348be7133c66b45f1806605ec09445eb881a15022f2c3c30039178e0978cfc8bc30b4c58b451b9a4600cc28d45df826e1b2a2e9c015066631322e8c3b5001e2ada2e1c0151acd16562ca88af042606c22e0c3331249) (ReplayFast.packedGroup 6 0x3ec29d88d481f712844f98ae9116210fc20a84e501f60e3c200816d19ca12944c2441590ca261c046c00914e500464658011119e023426988d6869f27cc1a186fd1b6d023646d8011011a0e8c46b88cf09421a0420a88d9037a0d3a20acb8d012a35ac32943a38746221a193c3a3113907d61f4823a811b00440fa88d7011a0c9c20a83a31131105621f83fb87f600b411d81bb19ea10f21fdc835074706ec1a7c03304750c9e3638643113606ec07a812f0d8e19740d4821b110907d60fa83268677128433d8dc2864f021c67a88e68567233c21f883a83eb235c008808d919e0acc46640119196004404688db064e0cec0fa8d2e86771284340800f06490c9e193803b047606f4468875311b10c9e00c84a10d020c9657086f708020e3c3348aab067a178462f408d802201c601d808d00e10a3e0dd8886811b1574046425b8c260c6409f838f15b2213210cc169083507d607681bb07d21d4c44e408d810e00ec67a8aac80e315cc44340119196004423c805b91fa0c9c625844f00e2016a008c011011a016412880f384b60cea046c0ed0022023401d828f082a10b45b984a903ea19a41928d39069e0c741d183e916f2086c12281a90bf2117432a85af0b22283427c80f3020a131c1fd8218882b0044468428f91ba134446b4251931213244c3408d811a18e4468408d8076023426886a113110236350898e802302340088251097a193414742519a763644222401180220944147c48b00ae1cca128c08b051d004600881510cd60c9c1288360811b00ec0768567092a016422c860708de12f420a81bb0c9a032430e848b011a0e3c56484a8892b0ddc39580ed0ace0ddc01d84450c0e2e9c077801d0b8e13c41c78c81078a06dc0ee8495054a34542fc8401180e16c2222c6eb0c9a11122b3c479007602a42aec8cd007614960458aac897b32f4451448b92de13244b6447991aa132446b446f9232132448b445990ce132443244459146134445440ef81da00ec1f48c15088a1054386861d01de217450a890e888b2294292889887630f4c2224055890e0eac222402980e200240148413045e0152068c3511171028600888f101a2028204cc397006a0262068c0d104a5083e005820e84d7193c32085de841f0a1c0e7807b1a660ee455a826b0141015602a80c7016202d4313812f0d121cea0f6c20f098d075e0db859682b70034257815a83a700742e3842d03ae0ec44848b0b0aea11ba0b9c22d0acd051e5e6814702822f7418f831b0076006c33881d3167608542ae83bb186e07b430240e9979a051c0a08bdd063e0c6c00d817308b212bc2b582af01d20fca144c31b186e1d620ebc587075615620b9cbdd0636006c33085c903a61a7a074c03b08f203a46108068822730dc3bc40fd829603f42458033025205cc610828903ae319207ec1d3022603f20ebc4bd0a050186038802900c2278a0adc15b03ae1dfa2e4c03302ee150e0a08ba101fd05de019817704d3051c134417782ee040a257c11116750cee01d8b73085a19a461884af0b660cec1c385af0a4215d40a240eb81d6003461c8881178635c40814085810a352a109c11511be0b940c582130422131c2a1802688db0c6c23687788b83178c5e64597871e31421b6c00d0ecd0ce616282c715760db4616833918060e1a2c7c15d0b811516115827b89b61762062c07f0062031211bc78b0efe056c11b81c70b9e09ea260c1c317fa06c220ec78b170206643bf4159894e07340c386ef142e04440ac42978496109420e85231966049c0e18141052d10960e38147187d0a5e21282ae836b04542e48544818b2e0453a870f049a03140e1829703ed066612181b48167103c0594153801a1e2c081810102a6056659e8199054607dc0d7415382a6056424cc243084909b60098a66821f07340bc810f0006301408184c118d1043e08781cd16de06cc11f8233055e2c242c7826d199905e60e68c6d001a03ac3c58103028e31a41578499047e35242cb409182960034075878b1516040c0e38b970efe024411f817918a5038e04580e285870b0c53282c6893312641fa85d718491e2e0e18bbc8f13070c08981008bd7136c00d85ea836b07c40da4787849a10c4018829c8a2b335c28a8ae48f0b00345384783838e310230bc413045e185a0aac15518c51e0618884d71969043e0a0810f18350a2e145860f05051dfe157815b0db11df600984b903863672039c0290026054c03982ae8ef70abc0a986d8848309040da4779858e0b1417183f2804713f401145678822159a2a2c00d022a2a2c46f8bb30a8a2b0c1088cae8047003408a8a8b05ca2ecc561802282431364090471f8996212c38f432f865e0efc16347778bda063a34ec32117b511861d08c7c841b0834230454581fe2ecc5618020812315145c7849b01222f222ecca130d8e27f43008b0c8a9708ac2a544258bde1072134c2690d3907560ea80eb03a20aba20ec5d90b690ede4e48425083a0edc00c840305891dd626d89288e5312543944773862a21d21b1c15b06c508c614a823109051dc601a86e08ec30d3c605417782ee04a21dec3a507791d7e1b58bb50556175222dc1b108b606ca1dec0190ebd0b763b0825d14420b741de476b845633820c5c11505ca062a2bfc9f314462bec2bf8bd08ed308ac2744767997e2aa21e0c76504ba)) (q (ReplayFast.packedGroup 6 0x2a8204cc4a71b4e25446d382d9072e129c2c084db0132260204bc4a70946025c60a810912e225cc44c896912d603ec621892f0d2207046864109820e26344c2889d131615f416c8aaf0b0219d433c86bb0d9212dc2588b230a9a041427081c1130e316c49941078116277a04bc4a70946025c60a80fb020e229444e889f114e33542898678820f128c253809701f630540838995135218fc4c5410791a2128c253809701f6305425384a3020e218c4cb83d103d20c4404c8978820f129c66a86790d2e35ac1be40fb982a25c44b9889912d225ac2be8c4307a21a4c34886f5152e1ad457a86db164606fc2a681e7036e25542cd800d177a06bc4ba81030202090c5cf4097894e128c60a8097125e25c44b9889912d225ac077c1c1177e310a04bc4a3094e042425184a7020e305404b8995135217dc4c54097894e128c04b898d126626142be81c10aa22aba04bc4a70946025c49a80ef1279025e25384a309c603ec431899713220f440f4830b0622025c4bc84011ae903ee0e084a709460b6455782ef14fe19f4435813712a203dc01b870d01f5041e60a84a3094e041c42e892f12e2226448789690e9619bc4b3811d88021552083c1070213229444e889f1b4e229a083c10705b20ae433e86790c3e1a5c364810913522dec4c54109823a34fc084886a823b070445f41099a7e342448e4107922a26144ca8863126a265c62181c11732342207dc95512b2225c4b185f712b503be66a8a27188503a600888be81b721fc3348323063e0c842da85b3068207ac0748284815302a446a81690e5502a601784cf0152118c46880db094a236c37b838f1591036e46580511162036c41d88bf11a6232c09c84cf0a9e273427486c11a32042408382250442182c06482a113c2010c1f5831700dd036e2678dab107604f405488cb09ba014444388b1006a2f6c1858630815300d405488bf00361a7446a80db11a603bc46e8dab10762f6c09e830b043a1c5c46b8053116103be01a80a9117e1a7446a80db11a6133c1158a0109d228ec0db883b0d76285c0ff8ad7020a0b6c46b40db81b6129446d40db815222fc01a869d11aa133c2b180db11ba03bc535883a81df08ac267813d03f206dc46f40db806a006c23188d11ad62f6c18f872905ba0a2444384b511b102a605488d703fe2fd441d830b0642235426781370d8e341c4fd8a83198e18f4307822b01b502a626a80ef11ba08ac50080a9141606ec41d88d9090a221a077c0a91076061c0d68d9111b222c466188d4815304dc46288fb037622c46798618812b095c41d407180fa121c1d683b3093e065c6b9405b99d2028a016c43f10b500ae01d8bb118d611d46e040119196235c01588cf0022129402d8011005a01c4252803b01520864353405b802200b4038805b012a03b4303803b01f631bc08e83c907d230540f080ef0eaa218448980c911390476076805b0c0e00ec5d385c7003a13c41c78c81078a06dc0ee849d055a2fbc3728501025e0c2c07a8a810c82217448783fd113103ee2ae88d0812b03b401d86390e0610b45b9830b03a60fa42ff827d07a60e1c1fa83f7183219f433288cc80e300ac467811d00221294016807101da00ec04a85731142227c0078a3500ae20d462b823b027e0fa410e866104bd025646986830d9e28ec35d803b047606f446a88d90d7e0f0c101809480e300b401d807104aa2332038c6c7007618e4381814d183206ec44c402d8056233c01684d111b900b600884a5005a00ec038836b181a30d41908219089e10dc0a785d5001e3702078c49b092e127418e402d80b200ac01688cf007608ec07d803b047606ec0db80f1110d03ee0de88d881e300ec35f83c317c2157a016c059005603ec466802d01e200dc12a40f18d8e197412d898312f622dc0a1897901e2120a12dc03b04ab08ec0dd81f5037a235407888d883eb07d444f40f1836e1a0c3678a3b0d7614b416c8c7d01e212c41c7856083eb14944c2402d919a00b412a808112f20d146a78c46805b2334016814d807603b411d81bb02da053435083e8829b00ec350814c82db1a84450414d807608ec0db837704b60fea016c983116e25e4509834513fa311c29c802d0d42226a0a1c98312f632ec4bf40fb894a0042015c8d7002203ec015814302da0d0c2698a3b0daa0534458824f09d605ac28c85db053616d20a6c4d3094227cc34c88d08287050c26982e9119a23441598ce90dc622c20a1c4a511a60ddc26988cd03ea0fe2095c3310ba100ae01584a50686134c25086c70d0627cc32e86cf11aa04ac016814d11a6272c296816b025a13ac094821b048a22c40978143141606a4157869909e6262c0db85890b6e156a015c02b02db134c4fb840113920e8a015c16d005623546728327894a234a0b6c37709a605b40fac005047606ec67a416d93ee10041c5838f11aa139446640e7827e039a095c3430cc62184431869913963314458402b89a6128451189f3068625b44b486630d322174458802d1482093c27585730056226207dc8d701f60d3c09588dd0ada12844f98ae9116205b419380790c3105b607684a113e62ba44588037171a05b40fa434f82560d0c5ab830b069e20ec18888cc869f0544335850502d6145a07dc0fb11ba15b409588d1094227cc5748469116105b6040834e81f704ac00888cd11ba) (q (ReplayFast.packedGroup 6 0x2844452414d92ae28444bf404d809a025c42d414797e60dc416c8994825315ec497893110a20dc444941278166041c08e812500a62b2c2db85c7028e19ac093812f006630cc10d824511b22fac035812907d228442a9892f0742224a094c95b12ae216c4aa82d916a5049e09381290b560014096c12d191e0e2a0a3c17b016504b61c5838d1922115a092c8d5099a233a08ec24b1865044e4278052820f02cc46784a301f703bc45f84d300220f2c45880331906219c1e5824b0ae2213c0c488a313121d2c4d140ef99e21bca059c8c90166241a01fc03f07110376149874d12d102ce46480b309b21554029842d11b902ce46484d511ad019601880648113087c0dc81a880a702cc02988d1094e02642aa840101121a5c50984cf119102ce05988d480a7014c467409798661d442f84053894e236c059814f0166235446883d10942288c35c8053012e22c401886c70c86003c30c8a9f0146221c2b988c11191014e02988be8167014c45f8097022602cc06e88cf0032041a06ec4a70166025c07780dd1a4a2602077cd251135037646880dd0166025c2518d2512f225fc1cd80ee81bb02cc08988d1012e179400e83bf0b8e0eec06e838f031e1ddc066890904361004213889b11620dfc34a8625144a123442f40b3894e236c46883d1012e044c05986f1116200c406e86f70c4623641cd888681bb179400e83bf0b8e0eec0c7877708562422059c8d107a2025c08984db01660b4c464876302f60e04275869511621894343800f146e03ec18582f08167234426d811311920f443b1803302f630cc1c084eb04361a4c34a88b10cfe189458b80dd0165044e04b872b012e003c46888cf012e01a629e88dc80a701a446780970036044c3bc8053069a00e4214830880a7025c00d811300a6234425382c70642235445888db02122372089c09700360d7404c805311a2129c1c78555080235ac1bd86970706284a029c0970036234425384a3023a041c02986930d2e2a5c2aa8a5f084e10cc3bc840304ba0c6c17e83f3186e0fdc0928ca10bb617bc2918be9025a044c3c5848902a5044e0a68a1307a215a4089857d1322133c4a44113933a133c4a74053812e006c08e88d100a604942908113061200145504113812e04744688053003636ac0838a4d0225049604b801b1b56041c08981470782056417f8a5f05860f1c532831b07ee32842a3815b0b6204944e781950ddd056e0f588c70ddd05662d784551669051e24984271669044e16282c70ef20b8c5fb831f0be9014e00d81071b56129c25184af028e05640298113029a0f445bd8381071e100416282c70ef22dd439285ed0b96056c2fd85b482b7060c58c8d710a5105364b18951123a1c5c4cf411386920d34089411d80d2233a083c3211a0a14bc1b9841f0b9a0f841804091824210342bf4069894e236c04b88d10122041c00d811d00d21c140a689d51161053600d863b1215050e10d874280d3128c469806900f301e43c24069910e1c241ec801b00622364197815b02fa03940348353080630dc221411d89b62324382810791a2129c04b801b11b6007c46a883b099a1c4431d88dd1162340c56588c881f719445544091894603ec26d84cd0122041c4ae894b0f16109414b8175039a32ca083c0fb09b61c14464409189ae13346a189650122268207dc09711a203ec08388ca812305e4048410785d2006c69489110a8103ee04b88d1020e007c07d41078036137431d8a9f121903ee46588d1094e025c00d863b018a22c205ec13701ea303c320838f0c1a199a04bc8cd020e234425185090116025c26c80bd07a2128404985310dee1a04511839507220e0420480fb05b20d1458b83590d1e0d1a07dc0fb113d02f625384d90946265c16c8a7b06162fd44c0840d1939025e4688097094e128c05e899707a22fd401a830b03d207d205ec2d9017a0f4408e82b706162fd208ec6790d2e04741c040bd8116129c1a8803514522ab44534097820e234425384a3012e02f44c189ab0e5e266204bc8cf11a2050c207810709b6025c25384a3116212842d08681029a227c17588a6829b136c0a6801d071e2a4a0a6c4db094219ec5538b4f19da2b520a1c10709b632744684107820e23440a1808b01320d4401a8a29155a22520a1c1070132250a084c4cb0579041e46788d1094e050c4668097094604246b58106821325444a4863f0a620e3c4a9801d19ca252a083c8cd020e0e641be869113ca2eac0844107919a041c0a6414f899a23520a6c4a7021205340a78715123e1adc454414f90d614c4436414d90760c4467286e7071e007446a4109894e128c48a8acb0211050e25388d1012e128c46688cf081e050c08482d919d2135c4d583d1029904260848996828713bc045814305b2265c4a48991087a0f4400e8863071e0c44373414389de103c0a1899f07a233a40a6c3810d261a4433f89e5162e0bb415b4143803a0e3c32b41098a62266204cc17b18660d4457c8554812f025c04c8969131604244bb84a3130a021c0a1894709b60d141888cf513be21820a1c4a3130a33944c385f1006630cc097814b043624cc508864712b1042604c8097010e002c67a8aa08133025c46680990116239a04cc08b0132253c0058aa114e225fc675891a8133022c25384a3072e02644cb89490dee136c07dc9790016) (ReplayFast.packedGroup 6 0x4aa14ac00f061904ae14a812b0d110216042836885732374042c3b5001e0b1416f82e308d636ec04283dd057211fc23d8afc8573174400783b50c6e0f5c19c41d3801e12fc465412b845a074a042c00f1ab2317c17182df010a04aa159c60b02ed0a860978cf6853706dc053429786160652148c14711b10a261878b430596041a13ec397042d09de1cb8194804b297c012426b80622a944434269842a233a11dc11d119d0086010823a84bf008413540938042024a02dc02100b5096e010833a82e700840b940d98042036212ac0210649094601089fa849f00842a5424980421452122c02113a909060108d06844b0084288422380422b8a110c02115c1087e0108744843300843904217804214da10ac0210c75084e0108cca842300842a04203804216820ffc02119ad07e6010858083df008429a41eb804236ba0f4c02106e9068601081a083cf008415e41e380422d120f0c02113b1077601086f883af008427341d58042291a0e9c021111d07460108a92838b008465341bf80422c7a0dcc021146106be01089e8835b008464441a980420d120d3c02114b9065e010884c832b008435e41938042282a0c7c021143d060e01086f482fb00844f8417b804218b20bcc021142505de01086c082eb00840d341698042280a0adc02109e9056601082f282a7008417a4151804213da0a7c0210b49053601085a2823f008408f405f84360c4a027c0210ae501061d78321067e00d41f18d51009e127c020805e8273334c09c8d64817b070405e414b837a357a0a4c0210d8d051e01082908283005c11140d181a2274a09dc02118f9044e27e821281fb00cc00d80fd0a862db40bb40ad822607c40564129803612e40eb8ab6824f25dc1878986824b0d0c365411d804233a208cc96905b22612089c78b0f061dea088c02110d204ea083c02114f503ee0108a3a81e7008437b40ef941a038e010868281b70e6406640d580421282068c0210d8503360108c76816f006c25640b3855e2c240e240ad80fe0902053c0211505025e01083a113da0b2c2c04085861a11b40cb83d5089901f6010846080bb00844ed4059871e007460a404185c21d7a010c02100b2017402084cb13050106020805900ba25ea020c0b300fa1194020407d806602ca02cc04101660db402c406d9532065c04183b10b1607bc228405f86420ea4160404180ba0104467405d8042135c46e4041808202cc010805d0d1630cc0bd835103c6034202ec05f00820174059405f89a201040598021002224fa020c0b30082026402cc05f11ad010605980410042349c01986468083010426b88ce808301640598033004228d40208c330be20924097843d1162260c436897506e20b64251899880bf134401088dc80b3009c04180030042010402c805f004e240202fc083004e010401084d11206000c0108059811601641ae86ea8083008437640278106014a010c0210166009c020805f00da0914127824b012e094403e81d50109025e12b80f280db2fc4079825100da01f6071848a80db2fc4079825100da12f422c8881025e00345ee80db0616100421384330ef211bc1c789e106ce0dfa036cbf101e6094444080e309162f7406d84270ec9017e01080270166010412b80f300a50106059802100da19a4020802700be21fc293847880db01040108027016616b443f817b08f1017e02080210166092c2d680e90a4219a2020c021016600ec0208cb901d201042f880b280bb004449c4041804202cc01d8041085a213c334835101d101060108027016600ec020805d1b2a092c02b85b104ee058a02ec0b3009b014c0744041808600ec6ca811304a2022c24540278166008469d803b004e181c1ab80431b2a092c32c8113109e291465c80b7117e01340208989011625ba026c03b197204bc5228193109e044c32c824b06ae2e9c69d8be7055e01342d980cd083e2b1c18e84a5181215d42bb856f093a029c60a83c9035e2c4c1ff81b70a020b4c1858a7f10ba243c20b8898809b13fc2d48c6a808334ec2d885c709fe13ec60a83c91762017c02e804d0a161db43ce8815100e0104391404d902e1dbc39387a11012010602080ad1091010e04c80e8804f02cc010800d1ab900860598033004e01342f8817b1866044c09781490296050413484eb043600cc08c800d022204040e881b704220084035806d099a25144ab88b70086226a036c8651142257448b8043819206a46bd8042809b02cc23280ee804f02cc01380fb006603bc498804d0346092c1e5851b1906213c65c88b11116217c0c48977025e25fc53781c10736186a026c0111261009e059802700a6002c03e8aa8804f014c08380b3023a049456588b1004e003c28f804d094e0f5c1d385931076035444383e903c203243ab806d126a24ec2be893c80db025c059404d894e24b44ad889712c6216c064805307ae0e9c2c981e112c203540e08384804f02cc083811d024a2b2c4588127028e009c4ad8957112e0b642f8812f02a20dc442d4027823a2b2c45884a7009a051c01985f102f630cc5d38b070ce204bc0a8821b0252283c0db81bb0ab6226c44f883500da085c10a82d9004e01ac5a9414792aa24bc44c81bb012d013608e8acb1162013409785f0809b01340bd866a809b30cc10d8129009a05340a7814712aa28444b8414f912e)))) (q (q (ReplayFast.packedGroup 6 0x9c00888cb11922354663863d19e50106020871c80572334015806b81160166458808111a100ae01388cd1196022c67a802b117e06ec02c88c90452326c507883911aa04bc069883a80b3009c0018767002100ae0458cf50006007c41d802b119234ac3b380eb11aa235c09783190c2900ae01388cb0053000c0df4027804e020c0d188d10116233468c80a3005203b446b8059094a236c6b58407119e1c7446a810901a2237401588d880b3235c04181a311a2022c46680a30006234c02c88d50e3a09a202cc0830346234404588cd0146000c13480290106068c468808b119a015c41d813f1a3203b403f8003000a029c10e81c106162364182830700561d82014c8bf005234ac46a8059011623340d18d190146000c01388d700d6233c02b8bdd179a20ec185812f13c2183436989d111a61e240c5406b917e00a4695805903463464051840f034e01ac46c402b8052092c0028a451972020c001871d030e00ac0b1828505460aa459485b10aee07da035c10f000630140148027000a29141258b6b022e129421d4029919201fc458809700b2020c001802900a6023405a88cf15e601ac46b8699080e0d0c34688db0342180425288d90ba60312035c029016a233c579808d0106014c04b805900f6000c41d88d700d61a641a188d50d120684052862711b2050c51240b5805202a404b408d8052025c02c840f0152233a014c0590052104446e4029812e0234014805703463464064883a805302344678af301922374014883a811b025c02c8083016a1c7404640b5812e016405a808d919e2374117808d016102d604b80571076237446a813d0169031646788d5003e22fc60b816b00c102ee46b8ae9176e1c0204bc05901162332046c6250c4e1a54344821e80d7103c14183150c121a1457d406580060852031c2b3008d016604188d080a304dc50686d10dd100b602888d9005a00940a388cc80a3018c0328059094a292421984a31a7100b6016805905262342016c05100c600944ac895505261294251810b119e257c131802c80c700940288063052601644aa895b03be0e3c09d406380c6019602888ca80c7009402c8063119a296c1858a4905f603340d4839903e9018e02c8a5b061602ec06e4059919e0194035808d003a0e3c0e88059011a018c468408d852202344684059954e1004218805911b206e446c80971139016621888d1154e0094218805908020dfc3488a0d0d2a1a1c2e3801d08420f141fa855b036e054c1858883025e057407a88be80d700944664063803a2d8c1d5806280cb0094466802500d61adc03280ad119e016410b40bb83522612035c06500d62184056c0810f0901ae012885d00cf051c46c801d071e0742032c83b119e009402888bf00ca236412d81bd00ce01ac565894280d703bc0a54067802225bc462894280cb0094466801d071e085a022c33d008a047c035812c80c7171c617890908fa15d40a2832d10a90096012806511b200741c7806308d22342032c46911a20094135839b00c703cc46d405b80a612a2012c6b7015a129c45f8031094a014402d801d004a0afc4418239033a30ac033806300ca0044072817e804b00741dd8469014a30dc01280ba80b701443a688cf08d21864062805b12b103160568469094e1d3445f88cf001e23640bb86870326086c0e9830b159e235a056c0ad003629ca056c0ad00362a7a056c01b014a02b400e85c700a630dc3a1842b047a091c2d785e909522db41b140ad82262364056830b0e9a233c02880c5094e234444388cb11a61d3c46d40c591a2031457788a2818b0e6c0c182cf02f502b6029801b014a0b1c12e80ad05861154283850109760802056cc4d097608e2052c49b074a0ca416180531899014615c80a5049a0c4c553870f036e0f2c028892f128621740778d5e80a302b40528d61049a2b0446c8051119e031c553870f14ea06dc1e5831110c203142db815f171103162d985b1018a140414c819d0d5d057e3648178815b02946b0824d06262a9c56088d907960144467870f036e02b2096c16b00c9031e0528d61049a0c4c5608aa70e1e06dc1e580510616233c46c80ad825a24bc4a1885d1abe04dc05686410802183402380c7057904b61e58051119e1c3c0db824d00fe02b420085b3057a16dc063812d126621840968947026e2d6412f412d872e2bdc5c440ad82a61a1450680ad025a357c43081d710b904b649981d7125d02b64a381d712850296096870f14ea08241e58051049a02b416082610b620a6405280c504de1abc0ce81e50472083400e40c58a0e140c1b78ba4814b29d4126870f041202b413085b1053204b40628053014903163878a750412057c05680c50bce10d439f81e4818b09343878a75041202b406282af04e60a52062c209055607942e38294815b02b403f841d018902b6056812d00a6222425442c18e1e29d4104824d00fe30bc2d98d8d0b9e1dfc0f242bd849a01fc63f412d849a01fc2ab8431025a16ca15cc2b90d36163c3c342b98e1e29d4104824d00fe014c14a85cd05720af400c84a9077a10ac6c681f6857b1c3c53a8209049a014c14a85c70b9e0ae40f2858f01890ae61268a750aee16d4200805300a2233c4fb88d6852b02942bb85b083a70b0c163844b16cd04ae0e982950616021415c83b50ba2020446788b10826) (q (ReplayFast.packedGroup 6 0xc46540d780f6216a005c0d704ea2eb2001c0030016060e0068024801702d400188bf119e01ec0a580c310761c4c005828e82d70034061414b919e042e07288dc804b030c4674003800600340018025015a22c2012c00300220092001c0b5030605ac15881a3117e221c0a5810b001622c441d8229000619241114183834622fc0dd816b0562052c03d88b1107220ea0b5c8bf119a04ac46c8c95022e22c208fc137023d056603d80aa829701ec465826b119a20ec0dd806b0c82357a087c8cf0022232409588cd01ef01ec07ac14b107503be07680e980f620ea05ac011119102ae105835510c9026600888bf00f62324466820b1075025e03d885c809b025c07a81ec807725b41a18264802300ec00880ab009900ee04c803b01ee08ec458409980222342045c07b10c101de1878b4f154e2282036c11d1161014620781b88087006c003403381de29ba008c0110066042446640118022128c03d80d50cf600ec46788d305b22f5c41d403780f62d3a008c03701ee004201bc0e9002200dc0ac40118156010c01d88b1119e00441f788dc802322fc0878010808700cc01d88cf00f6219c076810912dd00ee02880430af222c4045888700a2026402182c9084615e4233803b0802086c11f8233016a23740b588db066e01b41a5807682d701ec0b5417f80f621aa0b5caeb01aa34c44334043808600ec0ac408b80760312028c08b11a1000e001805082d3000c22d4163800609b20a0c0030281057e00184c48167000c059415980062a3a094c0030251054e001847680ab000c02a403f800600fa050c0030141052e00183e4828b000c0cc414380061302099c003083904b6001828a8243000c247411b8006371208bc0030c31030600180c08227000c3a4410f8006146a085c0031af104260018a3481fb000c1af40f580061652079c00306f103b600181ee81d7000c13340e5800636ca06ec0031b1903660018d9881a7000c5ef40cf80062ada066c003164103260018a86818f000c4ee40c580062ab2061c003154102d600187028157000c61140a980060e22052c0030715028e001838c812f000c0d84095800606ca046c7191199022e001803b01c6279404280d514460cd45568886810b2334041c0031a9502064308aa7113901fe12d88ce801300240018a8880f7000c4ef406b862219ec4f98bd705960562032c00308910186151849880b300b40c44057802a0caa027c12b04f1012601680c28083000c60e402f800627ba003c003000d00ae13e88d8805304e414d4027805e250a010c8ff01c5001615682a902ca2f02001c005119a01ac04180210056000c467828911aa34ac012c1bf1191008600288cd0116020c01088bf004a33d2010c08b0106232445f805901b233d2002c027119601044648021000a01243708081025600a445888bf19f6330c3248d0b111900a60248081005222c2010c02111a9012601588cf0042235402088c9009e012408d88da809f008401580270006013c4688041004200ac46788d511ba2324048822b0e6e22fa027c8ed11e623bc35588f88093008425380410056000c46a88c9064e233c46b813302d6066c030883a808300ac4678049008201944584049804e01244688cf5119604ac46c8ce302d1012601588cf004205dc3438027002222fc46b88d50e820252020c0ab00b201fc01088d500820204029404191ae142404080ab004e01040248011117e095c67988d3094a03f46b580d111b1012639c88dc80830d0c284802b000632344e5853d13e605ac3a084eb00c2211a012c005009d00860138021008222fc008802b119e009c46588c90082008445f802511ba235c115819311b204ac2b688d0808300140018bcb00920096001800500ae0ddc03d8bcb0082009401080271162232c46c8cf511ae12cc464407b805601ec467407f8056233a03dc041004a008401388bf1162004446c88cb192a232202bc025004200ac45888cf11a20ad446b4041804a009c09587468043000c002802117960104024ca690056009c46788cb1192237441d8121012218a402c870119e90106002800300422f2c0158027004a233c46588c9116622c2010c0210b860ccc001805308a624940408048804320ec0138003000a22fc465805306ee04ac370805919ea23641f480bd00422322017c12b11b100ae015802f1a4a2354020802b005e236409580528083137c2a48083005600bc02b8003000a01045ed830b00f61d9c464407b81520232020c08301c628340158057008220ec45f84ed1465010665f802f804e232c020802b005e0014370807b010222c446e822d02d2221a03dc02b005e021446c402f810600bc020802b00fe01ec46888d711ba235446d83d1079a0f6c67988b10e3e236446b802f11b6010446e85dd005601fc46a8003095e062c469853f0a5a0764416816b09020a7c067407b80f622fa041c02711950106015846300fe00bc00188d111ae235405488db191a23243408254805f00ac017871d094e0102017c0830056001445f84a7005e12944698bdb11ae2354054830b012e2322017c02f094e020c45f802b000a12945ed88d711aa23242e088d2812f1ab45e6402f8056009c01788cb11ba23543b4883a811b237446c88d5107616e409e876b147a0542041c4a700f700ac03d807f8e3a0106231804080f7) (ReplayFast.packedGroup 6 0x1cc000803a811b0004008894b1286012c42c40738002266c4b7804b10cd01c60388115000d01c603880070022000408080ff1766082425281f3054e007c0b24071800600044ae8013003601be42d804b12a9018e252800680bb311455f829d0e620fb406082350926026a013c343184e27dc577868108020c2c05180e104b9001e00388cd0006232c031802711ae000402e806f11ba04a446a406f984e1a042cc814b13ee2bbc200830b014609741e7865280c7000c00088bf0022018c03d813880c7009c003800100ba22fc031896d12ba01ec432812111ba019601983b71141018e03188cf000e235c45f88d301ce2334017883a80c7001c01388d70002017445f801105d200d40a581770c9601ec09c803314ee018c0b6852d0431018e4b5895b02ae245202ec05d117e236409580070cb6000c4aa405d804e001c00088d9025625b4001811312a9009e008800100ba009c4a5405d80222532013c01100c622fc032805d171a03544f9801b000e009c0018941025212e40e181c711ba052c0248c110e8201cc42c405d8002004403280d513e6018c45f801b00ba271c4e2801f018621cc3a089bc80bb004400088e30022017403188bf00ca001c472852d01c61ad435980d513e6009c2be81110962041416980b704ba052c1858ace80cb018c45f8007002226d4008801f10de00044d980d513e61d040b589ae80c701740038062804f004401340638022253400889430002004401788591296039c02fc083119d017600880071362270402e88bf01aa038c4f98a0d005e004409589c3000226fc438874119b226dc3b888aa80bb000400889bf003600bc06188710ee626da003c011000e2524001805d000e017c4c98063117e01942dd88ce80c7001c4ad805d00be0d5400488ce80bb0174431800780f6017406c807b00be0174037884500e200d4003800d00c501c616c80010562210417c812480df004407e4063822622fa02fc05d00be0024000884280bf0004467899b132200dc28e405d809601c202ac001122d012e02a813d0632012c01e820703fe041c0cb860f0c020e7c1d085bd1186011c065862f0c0601ba02ac03d00220154200805d119e10bc485405d863205f202ac055188a025a025c04b00ab0e3c0ff404b8632041c02a85b705b2012c18c801100be0544097813f12922a2c45f4055809600f400880d513e60154491805d188a000c4d6405d8022100421781e31375015616c803d014a02a4200847303c60154252855907e20f7202ac011136e10bc490404b863204f403185f3007a0ddc02a8447027a0c6402e804b17fe0e743838603011a0adc0f486770c16358c461408d97fe1c1c2c186030dfe1a9431a8319027a0b5416c8167011a027c461860d0c12193c369868505960b34670815b0cc609fc299841901be1434238408d827a01bc32486cf1ac6056a037c0f9168d017609e83190566230c02e815b00bf1b140bb405d89d201742ce859f044e0c6402f82b705ae0d940c88447168e01bc05c86110c06309c28786350d62037c166866c80bf064418c86770cf6192c6138b4719c209fc0d4817107bd00f601e808d00060ac403888cb02960264035812d0c9e221c02f8ce0811b00f446e80e500220004046825b1371023601e8289029501f60008011025e04e45458936807b061c05a822f007a01c409e831919c2193c324860d0d9e27840b085b911b2083c44340718002235202ac13d0632065a005c22f04a100060008071030e02841074001830e00044678071025602640c3865b00e100060788035030e01ec000800b016a22fc0c088dd1532100403e40018022002c0c38181008201c406981cd000205a46dc805480fb20ec443845f116101c603d8187011a02d403888cf0016237441d8121117e063405684a7110e02ec4584071811a01c40c3808d001602d40b588bf0e32129446e88d90242217441a807d10c50236076808d1199010615282a904a60102046c187171a01ec04680b50016237446780f5003612e406781b7110e0e3c07d809d0316185c458409d80f6061c07a801b0972033c04e838f171a221c0e381b70286023446788d9017e03dc41d40bf830e006c25c81c7017e0d8a07bc0f70efd03ee03d818701ea006c25c80cf013a0e3c5c68887038e06dc0a1808d119e236400584a302aa03a415780f78016061c05a88dd02ee189438080bf123a07ac48a40f580f620ec0c380b50016237409088be811b0234076c18701da0b640d480fb061619fc07a81f9071e31c401a83cf0e5903d607b80b501ea233a07bc0ed01f619fc16c818701ee0d8419e813b05ce0b42076c0ed031203de05a80f7119d062e433886b0dae21220c4c187094602d400588dd00f606240058187016a23740c0886710d621242ee822f03ba00d42008a9881db062c076800910c5062e0768187016a002c46e8189824203be0b588be81db233c076807b10c502860c3800b00220a1c0e7827107720a34050407181e201c2063c6cd029d02f606a88cf125e01ac07740978022000c4a0400b801622fc04b800f171a00b445888870256236400880c7107602f446440dd83ca05a2005c097074e2e34016801b019e002c1d48187046e0f6458080dc81b3000c42d4097812e23342cc80ed0295025e06c809681df01ec42840d981de233c06c883a830f))) (q (ReplayFast.packedGroup 6 0x8c46681d1071e051c46c8203003a2354663826b1161008e0178955004600ac467803501b600ea017c05f0047008c015c00111a1008e0748023005600bc46e811d116200c601688d4805f103439a864f13e6288c2b282f6805704dc18a8cc7040e21ec458860f0c020112011c25b12aa0086084811d00622432005c38f0281001600080050956016a002c00b001a01ec01780110042233c00281170046085448a40058042233c005802f000a05fc4b9802b12c5001603d800510b621740af822511b100161e8803d12aa256c1128311022a23640ea8a2b121a225c38a8673000900f61e8815f11b208944b58a9501a22262015c15f0055002e01088cf005e00f408b88b1081e0884008899712a224f40bf8a050616002c4f981ac807b00844678011007a254449e817f12e601ac005403d8042233c017811d1162008405e802f0042233c03d803d12aa096c42d403d805214c446e402980221c3c0168028805f0084000807b005e218403f89688067008c02d402f80020044467894700a6016c4c485a71409008604280210002263401a80c50406229a010c085004200d4017816b012600cc01dc0c5112d00ce25188bf000f05dc3258011006a01ec0628895114620d41118007118900be000801100f6030c006893312b2251c4308027826e029c00382508043000402d4015881a093a005c64f0c8230f46af8223023e081412c827f19b900264248baf122d001e0db821b012900164ae802d11b9000e115822f1219000603d80010022001400489370272001c174800b11ba000c4ae8049021e009c03288d88017001c0028001001224dc03d88650022252c005896d0156257439a806b0c9d002e008800100f6001400489370272252c0848031001622c2003c0050002002449b807b10ca00444a58007119e052c2aa8035085e1004013891708be1b844504009800a01ec00380010022005409588d9001224ac09c802f00f600440048859062a0004002892b0272005409588d9140e00cc20089c91129002600a800500f6008401d803d11ba0694004893c807b21440958cef11b100ee03d80050042214409e801502562364003802f919e052c1818bf48043005409588d9000e0084467814b17ea16e4185824080430044000807b0272005409588d9004222c4017858511b900be00281a500f600243ba886a8043045c00ac07b000601bc0028015125e1d740464015809603a2002c00300f6001c0008011001a29cc061810f11b200540db8005004e008c0678991071e07ac3544005802a0034061810f00f6000400880211196001426181c7007600bc157403b91b2001c000806102522372010c007001a030c0878015119e29cc03d8001170601bc0a181cb038e00ec157806111ba2b34010890e80770034017c075021a32da00ac00d0029009e000886512da00f448b402184922b3442440158972232a004c4a7000f004446480070076061c0178009116a090c0758011002a1df40114015800e00ec0c38a0900020054450804d11b200fc0048c87036e22d410d80eb095622fc0f28033004207ec0f08135026205bc3224015802a233c01f8343030e018c00488b5043614ac0bf802f007e00ec00a88cf004e069201fc02f00c6005446780010022266c4a68123134900ee0008015119e061c004803f0076010445f403b802a00bc4678009030e22d4121821b01d6321c003800103861df4157807300762d3c36c834315b50136095803f002a233c0c38009190e073409588bf000201063ad815912d900be0008011030e00240758c87000e00bc0958a09094a2814172800f18ea01040f28043811e008a020c2ad16b60132017c007094a00bc03d8072805f00fc46688dd002a233c1a18009030e22d410d80011686267c36b85dd00aa16345398031080201ec02e4015800200544cd802f11b2042c0048187190e06dc45a821b18a217f41c78401014900be0088015129a00044cd8009030e321c0db804e802b00540048187190e06dc000802f01c62834020812b039a25b459988be8083038c506802f002a03940048187190e06dc0008011008222fc0218a0902ae054a021cb3312d9010601788cd006a010a017c01501ca23740048187190e06dc45a821b02f21bec020802f0bba05342dc88d9009f073466488be808300540048187116a086c003807b00fa0942017c007009612940bf401580f60004008894b01ca23740c3808d10b204ac50488d9025213b444a8033117d002600a800900e222fc00180111282257c4aa812b11b200bc42d8041119e00d40cf86e1112d01060018009005e216c00a89550256257c0388011128200044ae87410d0a2e3450686dc805f00540018009005e255200ac009000600044ae804b01ad00260208015009e0024046404f8002015c0278071117e0104004812110c9015e038875d117d013e0858041919e01c400a88bf000200fc03d815900e625b404b885c807f01ec046401580e204ac504801505460a940f880dc802b001c02088dd08c6233c02488b1025623645048001009e026400a8057019e00fc1c98c751602110204cc071117e00040088139013229bc320860d119220ec14188d4813301c445f80010022225445188a1106a025e43c87408083001c2528599002207dc08b804080e301c400384c3000200443c581b48077) (q (ReplayFast.packedGroup 5 0x6540b18b4e8017004445f8007010e0034553807704ee065400588d8801b22fc002800d000e003c46c86df025e02d400b817702f2192c4fe8013122e05d44ae4013816a00040bb864b19be1b1434384ef061e2d340298918801b003400388dd00262c4446c8163169e09da009c00f02be2362007c05119ce245a006c00711ba00b40c68009823a080c448400782d6233c00080d50cf601ec430831117ae2bbc5bb8118800b22fc0068025000202d400280070e16238441a801314f22e140698545112d001e05a8001000e25640068544800f000400282e90b32057c1e48c15000e10e44888213035e2184093815d05421f92003c001000a057c46c889d0f02058c4304005816a00040028017010e05dc06a860b0d0e19ec00380810622078c5eb819502f6101420583e706b612443198009045602bc4ac8b7d008d002605a8001002e09440978103039615144ac4007816a00040bb8a3f0c960014174859912262444566822f14ee0c2c0638126800b02d4043840d030a05dc06a817915ca0c443128a3f144601e4002800903b6072c46c80151219001605a840d045e23d40144003805e0044013894b000a000c01688dd0b7e233c01c80c9001e1adc0188894800b00040028011000d000e00080050022000c003c023128d000e0028011003a000c00380190046242a00cc02f002208b40c988d9004e252c01a88590d46225400c83c30c420c2c19088cf046206b40e281d5036e1a2431380f2806b00bc008894b0b861cf41c78895037627fa013c0050045000e00e8005005e00440138955128224340018411029205dc12881b9031e18ac51f8137073200a605885c5029d009e00e80050022008c4a1890b082205e40dc817311b10076002802f00220074011894a803b001c46e802700da233c0088029003a019c4a1401d8452064c46c801d0b8e0e3c128812f026e34f4283829710b900a646e802700da243c06a82bb071e0e5c00e88d8804f01b402f4007807600160038005119e009c01a802911b900d603d8007119a001446780270e1620ea003c005119e009c08b806c800b020c01381a3000a00d446680db094e001a018c0db1285009e000808b00020044013894680532334018802f006e228408e88b1154e00a201bc00105d200b4458840f028e236401e80590b8e007412180b3071e06bc185803e8063068c0178399028e2364002803d0236051415780311162103c0d7830b006e00fe38d8882807b0724066403b8022008c4a0402f8022232408980238056008c01788cd02921974101803b11ba08ac0d58add1b42022412881fd050204c413588b103ce197a01dc02f0056) (ReplayFast.packedGroup 3 0xc002800d022e0004253802b01de233c08e800b001203bc4678917122a21240038918801b001408b800f0022003446e4011816a00ac45f800501de233c00d8001094e04cc48c824512bd003e002802b117e03bc467801b00020044007813300d1004605a802b117e001407788cf0036000404888dd04222bbc13d84010616086c2d9825d0b6a17342f48402801f00ac00280ef0042233a006c0b5000a22fc01580ef0bd6233a005c01f117d002600888bf00860012003c19b0169000600288bf0022000403d8032800b233445f8183117e001446e800900ce001a004c8bf000e002c004800d0ce6221a006c8a10732))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21404 : (runProg 6 (evenMask 217) (s21404,get4 s21404 0) p21404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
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
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h35 h50 h51 h57 h75 h83 h99 h115
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u35 (R u3 (R u1 Z92 1) 3) 35)
  have u7 := (R u35 (R u3 (R u1 Z101 1) 3) 35)
  have u11 := (R u35 (R u3 (R u1 Z103 1) 3) 35)
  have u19 := (R u35 (R u3 (R u1 Z104 1) 3) 35)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u16 := (R (R (R (R Z6241 u11 11) u19 19) u75 75) u83 83)
  have u80 := (R (R (R (R Z6242 u11 11) u19 19) u75 75) u83 83)
  have u64 := (R (R (R (R Z6243 u11 11) u19 19) u75 75) u83 83)
  have u128 := (R (R (R (R Z6244 u11 11) u19 19) u75 75) u83 83)
  have u68 := (R (R (R (R (R Z6766 u4 4) u11 11) u19 19) u75 75) u83 83)
  have u71 := (R (R (R (R (R Z7055 u7 7) u11 11) u19 19) u75 75) u83 83)
  have good : Claims4 f s21404 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5692,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u32 Z1419 32),Z2295,Z3328⟩,⟨⟨(R u65 Z450 65),Z7031,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1577 32),(R u112 Z2435 112),Z3649⟩,⟨⟨(R (R Z933 u81 81) u114 114),(R (R Z7379 u11 11) u75 75),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,(R (R Z1918 u97 97) u117 117),(R (R Z2781 u114 114) u117 117),Z3874⟩,⟨⟨Z1201,(R (R Z7610 u19 19) u83 83),Z1201,Z1201⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3061,Z5201⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z5837,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,Z1474,Z2331,Z3433⟩,⟨⟨Z510,(R (R Z7222 u19 19) u83 83),Z510,Z510⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3712⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z7428,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,Z1956,(R u115 Z2830 115),Z4881⟩,⟨⟨(R u96 Z1247 96),(R (R Z7626 u19 19) u83 83),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2156,Z3125,Z5297⟩⟩,⟨⟨⟨Z262,(R (R Z6924 u11 11) u75 75),Z262,Z262⟩,Z1504,(R u48 Z2351 48),Z3495⟩,⟨⟨Z666,(R (R Z7309 u11 11) u75 75),Z666,Z666⟩,(R (R Z1759 u97 97) u114 114),(R u115 Z2663 115),Z3769⟩,⟨⟨Z1122,(R (R Z7567 u19 19) u83 83),Z1122,Z1122⟩,Z1980,(R Z2888 u128 128),Z5071⟩,⟨⟨Z1327,Z7674,Z1327,Z1327⟩,Z2180,(R Z3181 u64 64),Z5374⟩⟩,⟨⟨⟨(R u71 (R Z347 u67 67) 71),(R (R Z6964 u19 19) u83 83),(R u71 (R Z347 u67 67) 71),(R u71 (R Z347 u67 67) 71)⟩,(R u32 Z1533 32),(R u48 Z2402 48),Z3575⟩,⟨⟨(R (R Z748 u7 7) u16 16),(R (R Z7335 u11 11) u75 75),(R (R Z748 u7 7) u16 16),(R (R Z748 u7 7) u16 16)⟩,Z1858,Z2736,Z3830⟩,⟨⟨Z1142,(R (R Z7585 u19 19) u83 83),Z1142,Z1142⟩,(R u48 Z2047 48),(R Z2998 u114 114),Z5151⟩,⟨Z1357,Z2242,(R Z3234 u64 64),Z5417⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5737,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u96 Z1440 96),Z2307,Z3372⟩,⟨⟨Z472,(R (R Z7176 u11 11) u75 75),Z472,Z472⟩,(R u32 Z1581 32),(R u48 Z2457 48),Z3666⟩,⟨⟨Z1004,(R (R Z7394 u11 11) u75 75),Z1004,Z1004⟩,(R (R Z1923 u97 97) u117 117),Z2787,Z3878⟩,⟨⟨(R u32 Z1210 32),(R (R Z7614 u19 19) u83 83),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R (R Z2133 u97 97) u121 121),Z3082,Z5248⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5849,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1483,Z2336,Z3447⟩,⟨⟨(R (R Z614 u75 75) u80 80),(R (R Z7226 u19 19) u83 83),(R (R Z614 u75 75) u80 80),(R (R Z614 u75 75) u80 80)⟩,(R u96 Z1648 96),(R u115 (R (R Z2626 u83 83) u99 99) 115),Z3738⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z7483,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,Z1962,(R Z2837 u117 117),Z4892⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z7630 u19 19) u83 83),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,Z2164,Z3134,Z5309⟩⟩,⟨⟨⟨Z281,(R (R Z6933 u19 19) u83 83),Z281,Z281⟩,Z1509,(R u48 Z2364 48),Z3517⟩,⟨⟨Z676,(R (R (R (R Z7320 u11 11) u19 19) u75 75) u83 83),Z676,Z676⟩,(R u35 Z1770 35),(R u49 Z2682 49),Z3793⟩,⟨⟨Z1127,(R (R Z7572 u19 19) u83 83),Z1127,Z1127⟩,Z2006,Z2946,Z5082⟩,⟨⟨Z1340,Z7693,Z1340,Z1340⟩,Z2186,Z3190,Z5391⟩⟩,⟨⟨⟨(R u71 (R Z352 u67 67) 71),(R (R Z6968 u19 19) u83 83),(R u71 (R Z352 u67 67) 71),(R u71 (R Z352 u67 67) 71)⟩,(R u96 Z1547 96),(R u48 Z2408 48),Z3616⟩,⟨⟨(R u71 Z770 71),(R (R Z7342 u11 11) u75 75),(R u71 Z770 71),(R u71 Z770 71)⟩,Z1871,Z2748,Z3847⟩,⟨⟨Z1147,(R (R Z7590 u19 19) u83 83),Z1147,Z1147⟩,(R u112 Z2061 112),(R (R Z3020 u51 51) u57 57),Z5170⟩,⟨Z1364,(R u48 Z2255 48),Z3249,Z5522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5777,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u96 Z1451 96),Z2314,Z3392⟩,⟨⟨Z492,(R (R Z7189 u19 19) u83 83),Z492,Z492⟩,(R u96 Z1601 96),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3697⟩,⟨⟨(R u68 Z1029 68),(R (R Z7415 u19 19) u83 83),(R u68 Z1029 68),(R u68 Z1029 68)⟩,Z1931,Z2807,Z3882⟩,⟨⟨(R u32 Z1221 32),(R (R Z7618 u19 19) u83 83),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2138,Z3098,Z5271⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5871,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1489,Z2340,Z3456⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R (R (R Z7294 u11 11) u19 19) u75 75) u83 83),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z1712,(R (R Z2649 u50 50) u51 51),Z3758⟩,⟨⟨Z1096,(R (R Z7493 u19 19) u83 83),Z1096,Z1096⟩,Z1968,(R Z2864 u64 64),Z5030⟩,⟨⟨(R (R Z1304 u81 81) u121 121),Z7646,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,Z2168,(R (R Z3153 u117 117) u121 121),Z5333⟩⟩,⟨⟨⟨Z291,(R (R Z6946 u19 19) u83 83),Z291,Z291⟩,Z1513,(R u112 Z2378 112),Z3525⟩,⟨⟨Z714,(R (R (R (R Z7325 u11 11) u19 19) u75 75) u83 83),Z714,Z714⟩,(R (R u35 (R Z1786 u33 33) 35) u51 51),(R u49 Z2692 49),Z3813⟩,⟨⟨Z1131,(R (R Z7576 u19 19) u83 83),Z1131,Z1131⟩,(R u71 Z2019 71),(R (R Z2970 u50 50) u57 57),Z5109⟩,⟨⟨Z1347,Z7763,Z1347,Z1347⟩,(R u35 Z2203 35),(R Z3205 u128 128),Z5397⟩⟩,⟨⟨⟨(R u71 (R u68 Z380 68) 71),Z6976,(R u71 (R u68 Z380 68) 71),(R u71 (R u68 Z380 68) 71)⟩,(R u96 Z1557 96),Z2427,Z3620⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z7347 u11 11) u75 75),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,(R (R Z1893 u5 5) u33 33),(R Z2755 u50 50),Z3861⟩,⟨⟨(R (R Z1173 u7 7) u19 19),(R (R Z7594 u19 19) u83 83),(R (R Z1173 u7 7) u19 19),(R (R Z1173 u7 7) u19 19)⟩,(R u112 Z2071 112),(R u115 Z3033 115),Z5179⟩,⟨Z1399,(R u112 Z2274 112),Z3253,Z5566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5817,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1463,Z2320,Z3415⟩,⟨⟨Z502,(R (R Z7217 u19 19) u83 83),Z502,Z502⟩,(R u96 Z1605 96),(R u112 Z2477 112),Z3704⟩,⟨⟨Z1042,(R (R Z7419 u19 19) u83 83),Z1042,Z1042⟩,Z1943,(R Z2813 u51 51),Z4745⟩,⟨⟨(R u96 Z1238 96),(R (R Z7622 u19 19) u83 83),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2145,Z3105,Z5291⟩⟩,⟨⟨⟨(R u65 Z238 65),Z6914,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1500,Z2346,Z3465⟩,⟨⟨Z654,(R (R Z7301 u11 11) u75 75),Z654,Z654⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u115 Z2659 115),Z3763⟩,⟨⟨Z1102,(R (R Z7497 u19 19) u83 83),Z1102,Z1102⟩,Z1974,Z2870,Z5061⟩,⟨⟨Z1312,Z7662,Z1312,Z1312⟩,Z2172,Z3163,Z5353⟩⟩,⟨⟨⟨Z296,(R (R Z6959 u19 19) u83 83),Z296,Z296⟩,(R u32 Z1520 32),(R u112 Z2388 112),Z3559⟩,⟨⟨(R Z721 u80 80),(R (R (R (R Z7329 u11 11) u19 19) u75 75) u83 83),(R Z721 u80 80),(R Z721 u80 80)⟩,(R u35 Z1821 35),(R u49 Z2699 49),Z3823⟩,⟨⟨Z1138,(R (R Z7581 u19 19) u83 83),Z1138,Z1138⟩,(R u48 Z2032 48),(R (R Z2993 u114 114) u121 121),Z5131⟩,⟨Z1352,(R (R Z2237 u75 75) u99 99),(R Z3210 u128 128),Z5406⟩⟩,⟨⟨⟨(R u65 Z437 65),Z6997,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u96 Z1561 96),(R u112 Z2431 112),Z3637⟩,⟨⟨Z923,(R (R Z7352 u11 11) u75 75),Z923,Z923⟩,Z1899,Z2774,Z3869⟩,⟨⟨Z1189,(R (R Z7606 u19 19) u83 83),Z1189,Z1189⟩,Z2084,(R Z3048 u121 121),Z5192⟩,⟨(R (R Z1412 u75 75) u83 83),(R u112 Z2285 112),(R Z3262 u128 128),Z5685⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5703,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u32 Z1420 32),Z2300,Z3335⟩,⟨⟨(R u65 Z452 65),(R (R Z7173 u11 11) u75 75),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u32 Z1578 32),(R u112 Z2436 112),Z3656⟩,⟨⟨(R (R Z934 u81 81) u114 114),(R (R Z7382 u11 11) u75 75),(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,(R Z1919 u97 97),(R (R Z2782 u114 114) u117 117),Z3875⟩,⟨⟨(R u32 Z1203 32),(R (R Z7611 u19 19) u83 83),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2110,(R Z3078 u64 64),Z5202⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z5841,(R u68 (R Z190 u67 67) 68),(R u68 (R Z190 u67 67) 68)⟩,Z1477,Z2332,Z3441⟩,⟨⟨Z565,(R (R Z7223 u19 19) u83 83),Z565,Z565⟩,(R u96 Z1643 96),(R u115 (R u113 Z2602 113) 115),Z3713⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z7431,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,Z1957,(R u115 Z2831 115),Z4885⟩,⟨⟨Z1254,(R (R Z7627 u19 19) u83 83),Z1254,Z1254⟩,Z2159,(R Z3127 u57 57),Z5301⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),(R (R Z6927 u11 11) u75 75),(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,Z1505,(R u48 Z2352 48),Z3496⟩,⟨⟨Z669,(R (R Z7310 u11 11) u75 75),Z669,Z669⟩,(R (R Z1761 u97 97) u114 114),Z2671,Z3771⟩,⟨⟨Z1124,(R (R Z7568 u19 19) u83 83),Z1124,Z1124⟩,(R u35 Z1989 35),(R Z2890 u128 128),Z5072⟩,⟨⟨Z1335,Z7675,Z1335,Z1335⟩,Z2182,(R Z3182 u64 64),Z5376⟩⟩,⟨⟨⟨(R u71 (R Z348 u67 67) 71),(R (R Z6965 u19 19) u83 83),(R u71 (R Z348 u67 67) 71),(R u71 (R Z348 u67 67) 71)⟩,(R u32 Z1534 32),(R u48 Z2403 48),Z3589⟩,⟨⟨(R (R (R Z749 u7 7) u11 11) u16 16),(R (R Z7338 u11 11) u75 75),(R (R (R Z749 u7 7) u11 11) u16 16),(R (R (R Z749 u7 7) u11 11) u16 16)⟩,(R u68 Z1859 68),Z2742,Z3831⟩,⟨⟨Z1144,(R (R Z7586 u19 19) u83 83),Z1144,Z1144⟩,(R u48 Z2048 48),Z2999,Z5165⟩,⟨Z1358,(R u48 Z2243 48),(R Z3235 u64 64),Z5488⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5766,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u96 Z1444 96),Z2309,Z3375⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z7180 u11 11) u75 75),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R u32 Z1582 32),(R u48 Z2461 48),Z3668⟩,⟨⟨(R (R Z1014 u4 4) u19 19),(R (R Z7411 u19 19) u83 83),(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,Z1924,Z2789,Z3879⟩,⟨⟨(R u32 Z1215 32),(R (R Z7615 u19 19) u83 83),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R (R Z2134 u97 97) u121 121),Z3088,Z5250⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5852,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1484,Z2337,Z3449⟩,⟨⟨Z618,Z7232,Z618,Z618⟩,(R u96 Z1649 96),Z2628,Z3750⟩,⟨⟨(R (R Z1093 u81 81) u117 117),(R (R Z7489 u19 19) u83 83),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,Z1963,Z2840,Z4915⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z7632 u19 19) u83 83),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,Z2165,Z3141,Z5312⟩⟩,⟨⟨⟨Z288,Z6935,Z288,Z288⟩,Z1510,(R u112 Z2375 112),Z3521⟩,⟨⟨(R Z694 u16 16),(R (R (R (R Z7321 u11 11) u19 19) u75 75) u83 83),(R Z694 u16 16),(R Z694 u16 16)⟩,(R u35 (R u3 Z1772 3) 35),(R u49 Z2686 49),Z3794⟩,⟨⟨Z1128,(R (R Z7573 u19 19) u83 83),Z1128,Z1128⟩,(R u71 Z2007 71),Z2965,Z5087⟩,⟨⟨Z1341,Z7712,Z1341,Z1341⟩,Z2187,Z3191,Z5393⟩⟩,⟨⟨⟨Z353,(R (R Z6969 u19 19) u83 83),Z353,Z353⟩,(R u96 Z1548 96),(R u48 Z2409 48),Z3617⟩,⟨⟨(R (R Z773 u75 75) u80 80),(R (R Z7343 u11 11) u75 75),(R (R Z773 u75 75) u80 80),(R (R Z773 u75 75) u80 80)⟩,Z1873,Z2749,Z3848⟩,⟨⟨Z1148,(R (R Z7591 u19 19) u83 83),Z1148,Z1148⟩,(R u112 Z2064 112),(R (R Z3023 u51 51) u57 57),Z5172⟩,⟨Z1373,(R u48 Z2259 48),Z3250,Z5525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5784,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1452 96),Z2315,Z3395⟩,⟨⟨Z497,(R (R Z7202 u19 19) u83 83),Z497,Z497⟩,(R u96 Z1602 96),(R u112 Z2472 112),Z3699⟩,⟨⟨Z1030,(R (R Z7416 u19 19) u83 83),Z1030,Z1030⟩,Z1932,(R Z2808 u51 51),Z3883⟩,⟨⟨(R u96 Z1229 96),(R (R Z7619 u19 19) u83 83),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2139,(R Z3099 u128 128),Z5275⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6903,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1497,Z2341,Z3458⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R (R Z7295 u11 11) u75 75),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,Z1723,(R (R Z2650 u50 50) u51 51),Z3759⟩,⟨⟨Z1099,(R (R Z7494 u19 19) u83 83),Z1099,Z1099⟩,Z1969,(R Z2865 u64 64),Z5036⟩,⟨⟨(R (R Z1305 u81 81) u121 121),Z7647,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,Z2169,(R (R Z3156 u117 117) u121 121),Z5334⟩⟩,⟨⟨⟨Z293,Z6948,Z293,Z293⟩,Z1516,(R u112 Z2385 112),Z3536⟩,⟨⟨(R Z718 u80 80),(R (R (R (R Z7326 u11 11) u19 19) u75 75) u83 83),(R Z718 u80 80),(R Z718 u80 80)⟩,Z1818,(R u49 Z2693 49),Z3816⟩,⟨⟨Z1133,(R (R Z7577 u19 19) u83 83),Z1133,Z1133⟩,(R u71 Z2023 71),(R (R Z2971 u50 50) u57 57),Z5113⟩,⟨Z1348,Z2218,(R Z3206 u128 128),Z5399⟩⟩,⟨⟨⟨(R u71 Z382 71),Z6980,(R u71 Z382 71),(R u71 Z382 71)⟩,(R u96 Z1558 96),(R u112 Z2428 112),Z3632⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z7348 u11 11) u75 75),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,(R (R Z1894 u5 5) u33 33),(R Z2756 u50 50),Z3862⟩,⟨⟨(R u71 Z1177 71),(R (R Z7595 u19 19) u83 83),(R u71 Z1177 71),(R u71 Z1177 71)⟩,(R u112 Z2073 112),(R u115 Z3034 115),Z5181⟩,⟨(R Z1408 u83 83),(R u112 Z2279 112),(R Z3258 u128 128),Z5571⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5819,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1466,Z2326,Z3417⟩,⟨⟨Z503,(R (R Z7219 u19 19) u83 83),Z503,Z503⟩,(R u96 Z1606 96),(R u112 Z2478 112),Z3706⟩,⟨⟨Z1044,(R (R Z7420 u19 19) u83 83),Z1044,Z1044⟩,Z1951,(R u115 Z2818 115),Z4766⟩,⟨⟨(R u96 Z1241 96),(R (R Z7623 u19 19) u83 83),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2146,Z3107,Z5292⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R (R (R Z6919 u11 11) u19 19) u75 75) u83 83),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1501,Z2347,Z3467⟩,⟨⟨Z660,(R (R Z7303 u11 11) u75 75),Z660,Z660⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R u115 Z2660 115),Z3764⟩,⟨⟨Z1104,(R (R Z7498 u19 19) u83 83),Z1104,Z1104⟩,Z1976,Z2878,Z5066⟩,⟨⟨Z1315,Z7664,Z1315,Z1315⟩,Z2176,Z3168,Z5356⟩⟩,⟨⟨⟨Z297,(R (R Z6960 u19 19) u83 83),Z297,Z297⟩,(R u32 Z1522 32),(R u112 Z2389 112),Z3560⟩,⟨⟨(R Z723 u80 80),(R (R (R (R Z7330 u11 11) u19 19) u75 75) u83 83),(R Z723 u80 80),(R Z723 u80 80)⟩,(R Z1844 u4 4),(R u49 Z2700 49),Z3826⟩,⟨⟨Z1139,(R (R Z7582 u19 19) u83 83),Z1139,Z1139⟩,(R u48 Z2035 48),(R (R Z2994 u114 114) u121 121),Z5132⟩,⟨Z1353,(R (R Z2239 u75 75) u99 99),Z3211,Z5407⟩⟩,⟨⟨⟨(R u65 Z440 65),Z7016,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1570,(R u112 Z2432 112),Z3639⟩,⟨⟨Z926,(R (R Z7372 u11 11) u75 75),Z926,Z926⟩,Z1901,Z2775,Z3870⟩,⟨⟨(R u71 Z1190 71),(R (R Z7607 u19 19) u83 83),(R u71 Z1190 71),(R u71 Z1190 71)⟩,(R (R Z2105 u9 9) u33 33),Z3052,Z5194⟩,⟨Z1413,(R u112 Z2286 112),Z3318,Z5687⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5707,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u32 Z1424 32),Z2303,Z3337⟩,⟨⟨(R Z455 u75 75),(R (R Z7174 u11 11) u75 75),(R Z455 u75 75),(R Z455 u75 75)⟩,(R u32 Z1579 32),(R u112 Z2437 112),Z3661⟩,⟨⟨Z989,(R (R Z7391 u11 11) u75 75),Z989,Z989⟩,(R (R Z1920 u97 97) u117 117),(R (R Z2783 u114 114) u117 117),Z3876⟩,⟨⟨(R u32 Z1206 32),(R (R Z7612 u19 19) u83 83),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2116,Z3080,Z5204⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z5842,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,Z1480,Z2333,Z3445⟩,⟨⟨(R (R Z591 u4 4) u16 16),(R (R Z7224 u19 19) u83 83),(R (R Z591 u4 4) u16 16),(R (R Z591 u4 4) u16 16)⟩,(R u96 Z1644 96),(R u115 (R u113 Z2603 113) 115),Z3733⟩,⟨⟨Z1070,Z7449,Z1070,Z1070⟩,Z1958,(R u115 Z2832 115),Z4887⟩,⟨⟨Z1255,(R (R Z7628 u19 19) u83 83),Z1255,Z1255⟩,Z2160,(R Z3130 u57 57),Z5302⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R (R Z6928 u11 11) u75 75),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1507,(R u48 Z2360 48),Z3510⟩,⟨⟨Z670,(R (R Z7312 u11 11) u75 75),Z670,Z670⟩,(R (R Z1762 u97 97) u114 114),Z2672,Z3773⟩,⟨⟨Z1125,(R (R Z7570 u19 19) u83 83),Z1125,Z1125⟩,Z1991,(R Z2891 u128 128),Z5076⟩,⟨⟨Z1337,Z7680,Z1337,Z1337⟩,Z2184,(R Z3184 u64 64),Z5380⟩⟩,⟨⟨⟨(R u71 (R Z349 u67 67) 71),(R (R Z6966 u19 19) u83 83),(R u71 (R Z349 u67 67) 71),(R u71 (R Z349 u67 67) 71)⟩,(R u32 Z1535 32),(R u48 Z2406 48),Z3613⟩,⟨⟨(R u71 Z764 71),(R (R Z7339 u11 11) u75 75),(R u71 Z764 71),(R u71 Z764 71)⟩,(R u68 Z1860 68),Z2743,Z3832⟩,⟨⟨Z1145,(R (R Z7587 u19 19) u83 83),Z1145,Z1145⟩,(R u48 Z2050 48),Z3005,Z5166⟩,⟨Z1359,(R u48 Z2247 48),(R Z3236 u64 64),Z5489⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z5768,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u96 Z1446 96),Z2312,Z3378⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R (R Z7185 u11 11) u75 75),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R u96 Z1599 96),(R u48 Z2462 48),Z3670⟩,⟨⟨(R u68 Z1027 68),(R (R Z7412 u19 19) u83 83),(R u68 Z1027 68),(R u68 Z1027 68)⟩,Z1927,Z2796,Z3880⟩,⟨⟨(R u32 Z1218 32),(R (R Z7616 u19 19) u83 83),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R (R Z2135 u97 97) u121 121),Z3092,Z5251⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5859,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1485,Z2338,Z3452⟩,⟨⟨Z621,Z7253,Z621,Z621⟩,(R u96 Z1652 96),Z2645,Z3755⟩,⟨⟨(R (R Z1094 u81 81) u117 117),(R (R Z7490 u19 19) u83 83),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,Z1966,Z2841,Z4960⟩,⟨⟨Z1281,Z7640,Z1281,Z1281⟩,Z2166,Z3147,Z5328⟩⟩,⟨⟨⟨Z289,Z6940,Z289,Z289⟩,Z1511,(R u112 Z2376 112),Z3522⟩,⟨⟨(R Z697 u16 16),(R (R (R (R Z7322 u11 11) u19 19) u75 75) u83 83),(R Z697 u16 16),(R Z697 u16 16)⟩,(R u35 (R u3 Z1774 3) 35),(R u49 Z2687 49),Z3801⟩,⟨⟨Z1129,(R (R Z7574 u19 19) u83 83),Z1129,Z1129⟩,Z2017,(R (R Z2967 u50 50) u57 57),Z5096⟩,⟨⟨Z1342,Z7719,Z1342,Z1342⟩,Z2188,Z3192,Z5395⟩⟩,⟨⟨⟨(R (R Z377 u7 7) u16 16),(R (R Z6970 u19 19) u83 83),(R (R Z377 u7 7) u16 16),(R (R Z377 u7 7) u16 16)⟩,(R u96 Z1549 96),(R u48 Z2410 48),Z3618⟩,⟨⟨Z883,(R (R Z7345 u11 11) u75 75),Z883,Z883⟩,Z1874,Z2750,Z3852⟩,⟨⟨Z1152,(R (R Z7592 u19 19) u83 83),Z1152,Z1152⟩,(R u112 Z2067 112),(R (R Z3025 u51 51) u57 57),Z5174⟩,⟨(R (R Z1385 u11 11) u19 19),(R u112 Z2269 112),Z3251,Z5530⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5798,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z1457 96),Z2318,Z3397⟩,⟨⟨Z499,(R (R Z7215 u19 19) u83 83),Z499,Z499⟩,(R u96 Z1603 96),(R u112 Z2473 112),Z3701⟩,⟨⟨(R u68 Z1031 68),(R (R Z7417 u19 19) u83 83),(R u68 Z1031 68),(R u68 Z1031 68)⟩,Z1934,(R Z2809 u51 51),Z3885⟩,⟨⟨(R u96 Z1232 96),(R (R Z7620 u19 19) u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2141,(R Z3101 u128 128),Z5286⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z6904 u19 19) u83 83),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1498,Z2343,Z3460⟩,⟨⟨Z645,(R (R Z7297 u11 11) u75 75),Z645,Z645⟩,(R (R Z1733 u33 33) u50 50),(R (R Z2651 u50 50) u51 51),Z3761⟩,⟨⟨Z1100,(R (R Z7495 u19 19) u83 83),Z1100,Z1100⟩,Z1970,(R Z2866 u64 64),Z5045⟩,⟨⟨(R (R Z1306 u81 81) u121 121),Z7648,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,Z2170,(R (R Z3157 u117 117) u121 121),Z5338⟩⟩,⟨⟨⟨Z294,Z6953,Z294,Z294⟩,Z1517,(R u112 Z2386 112),Z3553⟩,⟨⟨(R Z719 u80 80),(R (R (R (R Z7327 u11 11) u19 19) u75 75) u83 83),(R Z719 u80 80),(R Z719 u80 80)⟩,(R u35 Z1819 35),(R u49 Z2694 49),Z3820⟩,⟨⟨Z1134,(R (R Z7578 u19 19) u83 83),Z1134,Z1134⟩,(R Z2024 u99 99),Z2988,Z5120⟩,⟨Z1350,Z2227,(R Z3207 u128 128),Z5402⟩⟩,⟨⟨⟨(R u71 (R u68 Z385 68) 71),Z6985,(R u71 (R u68 Z385 68) 71),(R u71 (R u68 Z385 68) 71)⟩,(R u96 Z1559 96),(R u112 Z2429 112),Z3633⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z7349 u11 11) u75 75),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,(R (R Z1896 u5 5) u33 33),(R Z2757 u50 50),Z3866⟩,⟨⟨Z1178,(R (R Z7596 u19 19) u83 83),Z1178,Z1178⟩,(R u112 Z2076 112),(R u115 Z3042 115),Z5182⟩,⟨(R (R Z1410 u75 75) u83 83),(R u112 Z2280 112),(R Z3260 u128 128),Z5575⟩⟩⟩,⟨⟨⟨⟨(R u68 Z185 68),Z5826,(R u68 Z185 68),(R u68 Z185 68)⟩,Z1471,Z2327,Z3418⟩,⟨⟨Z504,(R (R Z7220 u19 19) u83 83),Z504,Z504⟩,(R u96 Z1607 96),(R u112 Z2481 112),Z3707⟩,⟨⟨Z1051,(R (R Z7421 u19 19) u83 83),Z1051,Z1051⟩,Z1953,(R u115 Z2819 115),Z4791⟩,⟨⟨(R u96 Z1242 96),(R (R Z7624 u19 19) u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2151,Z3109,Z5294⟩⟩,⟨⟨⟨Z247,(R (R Z6920 u11 11) u75 75),Z247,Z247⟩,Z1502,(R u48 Z2349 48),Z3488⟩,⟨⟨Z663,(R (R Z7306 u11 11) u75 75),Z663,Z663⟩,Z1749,(R u115 Z2661 115),Z3765⟩,⟨⟨Z1105,(R (R Z7499 u19 19) u83 83),Z1105,Z1105⟩,Z1977,Z2879,Z5067⟩,⟨⟨Z1316,Z7665,Z1316,Z1316⟩,Z2177,Z3176,Z5361⟩⟩,⟨⟨⟨(R u71 Z336 71),(R (R Z6961 u19 19) u83 83),(R u71 Z336 71),(R u71 Z336 71)⟩,(R u32 Z1523 32),(R u112 Z2390 112),Z3561⟩,⟨⟨Z724,(R (R (R (R Z7331 u11 11) u19 19) u75 75) u83 83),Z724,Z724⟩,Z1856,Z2705,Z3827⟩,⟨⟨Z1140,(R (R Z7583 u19 19) u83 83),Z1140,Z1140⟩,(R u48 Z2038 48),(R (R Z2996 u114 114) u121 121),Z5134⟩,⟨Z1354,(R (R Z2240 u75 75) u99 99),Z3222,Z5413⟩⟩,⟨⟨⟨(R u65 Z441 65),Z7019,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1572,(R u112 Z2433 112),Z3641⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R (R Z7376 u11 11) u75 75),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,Z1906,Z2776,Z3871⟩,⟨⟨(R u71 Z1194 71),(R (R Z7608 u19 19) u83 83),(R u71 Z1194 71),(R u71 Z1194 71)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3054,Z5198⟩,⟨(R u32 Z1414 32),(R u112 Z2287 112),Z3322,Z5689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5734,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,(R u32 Z1430 32),Z2306,Z3339⟩,⟨⟨Z459,(R (R (R (R Z7175 u11 11) u19 19) u75 75) u83 83),Z459,Z459⟩,(R u32 Z1580 32),(R u48 Z2456 48),Z3665⟩,⟨⟨Z1002,(R (R Z7392 u11 11) u75 75),Z1002,Z1002⟩,(R (R Z1922 u97 97) u117 117),(R (R Z2785 u114 114) u117 117),Z3877⟩,⟨⟨(R u32 Z1209 32),(R (R Z7613 u19 19) u83 83),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R (R Z2130 u97 97) u121 121),Z3081,Z5206⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5848,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,Z1481,Z2335,Z3446⟩,⟨⟨(R u68 Z611 68),(R (R Z7225 u19 19) u83 83),(R u68 Z611 68),(R u68 Z611 68)⟩,(R u96 Z1645 96),(R u115 (R u113 Z2612 113) 115),Z3735⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z7475,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,Z1960,Z2833,Z4888⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7629 u19 19) u83 83),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2161,(R Z3131 u57 57),Z5308⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R (R Z6931 u11 11) u75 75),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,Z1508,(R u48 Z2361 48),Z3515⟩,⟨⟨Z671,(R (R Z7317 u11 11) u75 75),Z671,Z671⟩,(R (R Z1763 u97 97) u114 114),(R Z2680 u114 114),Z3774⟩,⟨⟨Z1126,(R (R Z7571 u19 19) u83 83),Z1126,Z1126⟩,(R Z2001 u7 7),(R Z2892 u128 128),Z5080⟩,⟨⟨Z1338,Z7683,Z1338,Z1338⟩,Z2185,Z3189,Z5390⟩⟩,⟨⟨⟨(R u71 (R Z351 u67 67) 71),(R (R Z6967 u19 19) u83 83),(R u71 (R Z351 u67 67) 71),(R u71 (R Z351 u67 67) 71)⟩,(R u96 Z1546 96),(R u48 Z2407 48),Z3614⟩,⟨⟨(R u71 Z765 71),(R (R Z7340 u11 11) u75 75),(R u71 Z765 71),(R u71 Z765 71)⟩,(R Z1865 u99 99),Z2744,Z3842⟩,⟨⟨Z1146,(R (R Z7589 u19 19) u83 83),Z1146,Z1146⟩,(R u112 Z2058 112),Z3018,Z5168⟩,⟨Z1360,(R u48 Z2253 48),Z3248,Z5497⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5772,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u96 Z1450 96),Z2313,Z3380⟩,⟨⟨Z488,(R (R Z7187 u11 11) u75 75),Z488,Z488⟩,(R u96 Z1600 96),(R u48 Z2465 48),Z3684⟩,⟨⟨Z1028,(R (R Z7413 u19 19) u83 83),Z1028,Z1028⟩,Z1930,Z2797,Z3881⟩,⟨⟨(R u32 Z1219 32),(R (R Z7617 u19 19) u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2136,Z3093,Z5256⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5862,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1486,Z2339,Z3455⟩,⟨⟨Z628,(R (R Z7293 u11 11) u75 75),Z628,Z628⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2647,Z3756⟩,⟨⟨Z1095,(R (R Z7491 u19 19) u83 83),Z1095,Z1095⟩,Z1967,Z2853,Z5015⟩,⟨⟨(R (R Z1302 u81 81) u121 121),Z7644,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,Z2167,(R (R Z3152 u117 117) u121 121),Z5330⟩⟩,⟨⟨⟨Z290,Z6943,Z290,Z290⟩,Z1512,(R u112 Z2377 112),Z3524⟩,⟨⟨Z702,(R (R (R (R Z7324 u11 11) u19 19) u75 75) u83 83),Z702,Z702⟩,(R u35 (R u3 Z1783 3) 35),(R u49 Z2688 49),Z3810⟩,⟨⟨Z1130,(R (R Z7575 u19 19) u83 83),Z1130,Z1130⟩,(R u71 Z2018 71),(R (R Z2968 u50 50) u57 57),Z5108⟩,⟨⟨Z1343,Z7727,Z1343,Z1343⟩,Z2189,Z3193,Z5396⟩⟩,⟨⟨⟨(R (R (R Z378 u4 4) u7 7) u16 16),Z6972,(R (R (R Z378 u4 4) u7 7) u16 16),(R (R (R Z378 u4 4) u7 7) u16 16)⟩,(R u96 Z1556 96),(R u48 Z2411 48),Z3619⟩,⟨⟨Z894,(R (R Z7346 u11 11) u75 75),Z894,Z894⟩,(R Z1892 u33 33),Z2754,Z3854⟩,⟨⟨Z1163,(R (R Z7593 u19 19) u83 83),Z1163,Z1163⟩,(R u112 Z2070 112),(R u115 Z3030 115),Z5177⟩,⟨Z1390,(R u112 Z2273 112),Z3252,Z5549⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z5801,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u96 Z1458 96),Z2319,Z3412⟩,⟨⟨Z501,(R (R Z7216 u19 19) u83 83),Z501,Z501⟩,(R u96 Z1604 96),(R u112 Z2474 112),Z3703⟩,⟨⟨(R Z1037 u83 83),(R (R Z7418 u19 19) u83 83),(R Z1037 u83 83),(R Z1037 u83 83)⟩,Z1940,(R Z2810 u51 51),Z3886⟩,⟨⟨(R u96 Z1236 96),(R (R Z7621 u19 19) u83 83),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2144,(R Z3103 u128 128),Z5290⟩⟩,⟨⟨⟨(R u65 Z237 65),Z6906,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1499,Z2344,Z3463⟩,⟨⟨Z651,(R (R Z7299 u11 11) u75 75),Z651,Z651⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z2652 u50 50) u51 51),Z3762⟩,⟨⟨Z1101,(R (R Z7496 u19 19) u83 83),Z1101,Z1101⟩,Z1972,Z2869,Z5046⟩,⟨⟨Z1307,Z7661,Z1307,Z1307⟩,Z2171,Z3158,Z5339⟩⟩,⟨⟨⟨Z295,Z6956,Z295,Z295⟩,Z1518,(R u112 Z2387 112),Z3555⟩,⟨⟨(R Z720 u80 80),(R (R (R (R Z7328 u11 11) u19 19) u75 75) u83 83),(R Z720 u80 80),(R Z720 u80 80)⟩,(R u35 Z1820 35),(R u49 Z2698 49),Z3821⟩,⟨⟨Z1137,(R (R Z7580 u19 19) u83 83),Z1137,Z1137⟩,Z2030,Z2991,Z5124⟩,⟨Z1351,(R Z2236 u99 99),(R Z3208 u128 128),Z5404⟩⟩,⟨⟨⟨(R u71 (R u68 Z386 68) 71),Z6989,(R u71 (R u68 Z386 68) 71),(R u71 (R u68 Z386 68) 71)⟩,(R u96 Z1560 96),(R u112 Z2430 112),Z3635⟩,⟨⟨Z920,(R (R Z7350 u11 11) u75 75),Z920,Z920⟩,(R (R Z1897 u5 5) u33 33),(R Z2759 u50 50),Z3868⟩,⟨⟨(R u71 Z1188 71),(R (R Z7605 u19 19) u83 83),(R u71 Z1188 71),(R u71 Z1188 71)⟩,Z2083,(R u115 Z3043 115),Z5188⟩,⟨(R (R Z1411 u75 75) u83 83),(R u112 Z2281 112),(R Z3261 u128 128),Z5680⟩⟩⟩,⟨⟨⟨⟨(R u68 Z186 68),Z5833,(R u68 Z186 68),(R u68 Z186 68)⟩,Z1473,Z2329,Z3420⟩,⟨⟨Z507,(R (R Z7221 u19 19) u83 83),Z507,Z507⟩,(R u96 Z1608 96),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3710⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R (R Z7422 u19 19) u83 83),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,Z1955,(R u115 Z2820 115),Z4822⟩,⟨⟨(R u96 Z1245 96),(R (R Z7625 u19 19) u83 83),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2153,Z3115,Z5296⟩⟩,⟨⟨⟨Z261,(R (R Z6922 u11 11) u75 75),Z261,Z261⟩,Z1503,(R u48 Z2350 48),Z3493⟩,⟨⟨Z665,(R (R (R (R Z7307 u11 11) u19 19) u75 75) u83 83),Z665,Z665⟩,Z1756,(R u115 Z2662 115),Z3767⟩,⟨⟨Z1114,(R (R Z7500 u19 19) u83 83),Z1114,Z1114⟩,(R u35 Z1978 35),(R Z2887 u128 128),Z5069⟩,⟨⟨Z1317,Z7673,Z1317,Z1317⟩,Z2179,(R Z3179 u64 64),Z5362⟩⟩,⟨⟨⟨(R u71 Z346 71),(R (R Z6963 u19 19) u83 83),(R u71 Z346 71),(R u71 Z346 71)⟩,(R u32 Z1532 32),Z2401,Z3572⟩,⟨⟨(R (R (R Z745 u7 7) u11 11) u16 16),(R (R Z7332 u11 11) u75 75),(R (R (R Z745 u7 7) u11 11) u16 16),(R (R (R Z745 u7 7) u11 11) u16 16)⟩,(R u68 Z1857 68),Z2734,Z3829⟩,⟨⟨Z1141,(R (R Z7584 u19 19) u83 83),Z1141,Z1141⟩,(R u48 Z2041 48),(R (R Z2997 u114 114) u121 121),Z5136⟩,⟨Z1356,(R (R Z2241 u75 75) u99 99),Z3229,Z5414⟩⟩,⟨⟨⟨(R u65 Z449 65),Z7023,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u32 Z1574 32),(R u112 Z2434 112),Z3644⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R (R Z7377 u11 11) u75 75),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,Z1912,Z2780,Z3873⟩,⟨⟨(R Z1196 u83 83),(R (R Z7609 u19 19) u83 83),(R Z1196 u83 83),(R Z1196 u83 83)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3060,Z5200⟩,⟨(R u32 Z1418 32),Z2292,Z3326,Z5691⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21404 ok21404)
