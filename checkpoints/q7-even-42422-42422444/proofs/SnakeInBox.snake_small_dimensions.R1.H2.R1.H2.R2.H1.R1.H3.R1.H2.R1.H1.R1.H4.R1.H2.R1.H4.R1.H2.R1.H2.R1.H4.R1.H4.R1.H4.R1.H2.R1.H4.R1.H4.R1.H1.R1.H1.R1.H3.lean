import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s32228 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 57349) (lf 57349)) (node (lf 999903581619609750) (lf 9150512885654113337368) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1630403) (lf 1125988426656464904) (lf 1630403) (lf 1630403)) (node (lf 778329) (lf 945846087204503578) (lf 778329) (lf 778329))) (node (node (lf 92919001391241) (lf 3211631) (lf 92919001391241) (lf 92919001391241)) (node (lf 10994520702001000833034) (lf 7379472335485979164702) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14832738445) (lf 11007172644) (lf 14832738445) (lf 14832738445)) (node (lf 138554572898476) (lf 14093533226) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 113811198713999) (lf 1144031966183538774) (lf 113811198713999) (lf 113811198713999)) (node (lf 16241868980) (lf 9372026945722454507560) (lf 16241868980) (lf 16241868980)) (node (lf 1531274456747122770) (lf 1157559258209747018) (lf 1531274456747122770) (lf 1531274456747122770)) (lf 140204444672243)) (node (node (lf 100615985504407) (lf 6862900447727854010392) (lf 100615985504407) (lf 100615985504407)) (node (lf 4094124085) (lf 9372080996614564446262) (lf 4094124085) (lf 4094124085)) (node (lf 67626206978123) (lf 111060070252556) (lf 67626206978123) (lf 67626206978123)) (lf 9445881518900173848766))) (node (node (node (lf 2483101701) (lf 3457325) (lf 2483101701) (lf 2483101701)) (node (lf 3557105701) (lf 8043492070646436053020) (lf 3557105701) (lf 3557105701)) (node (lf 8486466157489772093634) (lf 88520215707662) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2105561) (lf 16778215450) (lf 2105561) (lf 2105561))) (node (node (lf 2885804043) (lf 3277175) (lf 2885804043) (lf 2885804043)) (node (lf 12684992677) (lf 9371783745845017919518) (lf 12684992677) (lf 12684992677)) (node (lf 114912858300615) (lf 1157540564095877158) (lf 114912858300615) (lf 114912858300615)) (node (lf 9372026984762366017742) (lf 115462009143366) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 44531361898505) (lf 8043483056850111528976) (lf 44531361898505) (lf 44531361898505)) (node (lf 16443154597) (lf 9297996778346138517550) (lf 16443154597) (lf 16443154597)) (node (lf 52232641470487) (lf 9076428662987640897544) (lf 52232641470487) (lf 52232641470487)) (lf 113643749955258445950812216)) (node (node (lf 10268893321) (lf 7600815246673852039192) (lf 10268893321) (lf 10268893321)) (node (lf 12685058205) (lf 9150539933640156676168) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675210) (lf 9529671694) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3285391))) (node (node (node (lf 2617434119) (lf 3227975) (lf 2617434119) (lf 2617434119)) (node (lf 1324087980348203014) (lf 9150368772665060474908) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 972891882211819656) (lf 1157555955648282638) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1892519) (lf 111061680865316) (lf 1892519) (lf 1892519))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458746023) (lf 9298140884738121613342) (lf 131404458746023) (lf 131404458746023)) (node (lf 8781650092016033906830) (lf 141303216980010) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846348531) (lf 137454926381166) (lf 16846348531) (lf 16846348531))) (node (node (lf 7674638256168252850312) (lf 7527055287578597376016) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 105015642742935) (lf 9371900848231422787630) (lf 105015642742935) (lf 105015642742935)) (node (lf 118211661586583) (lf 9127149576) (lf 118211661586583) (lf 118211661586583)) (lf 139105067229371)) (node (node (lf 85232590831888008332066826) (lf 7822203197156533583896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325103) (lf 9372062995410194464846) (lf 12819325103) (lf 12819325103)) (node (lf 8389369885) (lf 7748542316153569624078) (lf 8389369885) (lf 8389369885)) (lf 3293455))) (node (node (node (lf 22541129293829) (lf 3227987) (lf 22541129293829) (lf 22541129293829)) (node (lf 10920724719606218145800) (lf 9298140883638609985564) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8634058124478226456770) (lf 2105370) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136355549610152) (lf 9224443983734231646244) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 7526974222789667537028) (lf 927848736091652124) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702701) (lf 7379535391378320605224) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 17248977012) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028021) (lf 8781596046065551425610) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 116560313385092) (lf 9371927853336512643088) (lf 116560313385092) (lf 116560313385092)) (node (lf 12416622745) (lf 8043618184630142189620) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 7305550241306580729868) (lf 5973385241) (lf 5973385241)) (lf 14020102025498824769596)) (node (node (lf 17044242358287) (lf 8043600154838469885976) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564861) (lf 1157502079175065608) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 115458787917846) (lf 6376054863) (lf 6376054863)) (lf 3244315)))) (node (node (node (node (lf 155655) (lf 3457321) (lf 155655) (lf 155655)) (node (lf 270367) (lf 8043744270026546003992) (lf 270367) (lf 270367)) (node (lf 47834058006599) (lf 88520081489932) (lf 47834058006599) (lf 47834058006599)) (node (lf 729169) (lf 91262283989018) (lf 729169) (lf 729169))) (node (node (lf 6198790635083801870468) (lf 3309935) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1342104577880973322) (lf 7379481342685233922078) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 44535523139599) (lf 909817295487451172) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129856700463) (lf 16778215466) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 113811198828687) (lf 1144052856904466556) (lf 113811198828687) (lf 113811198828687)) (node (lf 1387172460931514421) (lf 8043618180232095678508) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 134704738771155) (lf 1157555960211685458) (lf 134704738771155) (lf 134704738771155)) (lf 140204310421719)) (node (node (lf 118209782161559) (lf 7822131139562495524888) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094074925) (lf 9371864826031473524794) (lf 4094074925) (lf 4094074925)) (node (lf 67626072694859) (lf 135249326424076) (lf 67626072694859) (lf 67626072694859)) (lf 1056889))) (node (node (node (lf 11074084997) (lf 3424565) (lf 11074084997) (lf 11074084997)) (node (lf 99517413531813) (lf 9371657643955939688476) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489704943750) (lf 747686058359308302) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9445732885817342951584) (lf 747687700915863588) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 5033517067) (lf 3424633) (lf 5033517067) (lf 5033517067)) (node (lf 1433647) (lf 7896107270340352737310) (lf 1433647) (lf 1433647)) (node (lf 131405532717255) (lf 1107976778603741222) (lf 131405532717255) (lf 131405532717255)) (node (lf 9372026984762097385646) (lf 137452242026566) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 82209907429036952849072136) (lf 6862900443329807499280) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 34638307581975) (lf 7822320302841473335342) (lf 34638307581975) (lf 34638307581975)) (node (lf 65427317907479) (lf 675614713715015688) (lf 65427317907479) (lf 65427317907479)) (lf 16712130777)) (node (node (lf 17044376608787) (lf 8855193843688383250456) (lf 17044376608787) (lf 17044376608787)) (node (lf 16980091037) (lf 9372081006510169096264) (lf 16980091037) (lf 16980091037)) (node (lf 1126020867820241098) (lf 9076536752677232869390) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3350935))) (node (node (node (lf 10134560903) (lf 3375433) (lf 10134560903) (lf 10134560903)) (node (lf 127004935774343) (lf 7527109337371195686940) (lf 127004935774343) (lf 127004935774343)) (node (lf 1486230763086635018) (lf 1157562552718147598) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16577781959) (lf 135250937036836) (lf 16577781959) (lf 16577781959))) (node (node (lf 112709673787531) (lf 3506557) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176731410598) (lf 9372080983420424912926) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7583965261) (lf 141304022384682) (lf 7583965261) (lf 7583965261)) (node (lf 2056435) (lf 7748542346939895201862) (lf 2056435) (lf 2056435))) (node (node (lf 5570256915) (lf 9297942718657935556624) (lf 5570256915) (lf 5570256915)) (node (lf 3825655861) (lf 9371909855430677545006) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061571270) (lf 111059801817096) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 140204578660539)) (node (node (lf 33537051025421) (lf 9297942723055982067736) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819292319) (lf 9372026971011221946454) (lf 12819292319) (lf 12819292319)) (node (lf 14832853149) (lf 90170020102166) (lf 14832853149) (lf 14832853149)) (lf 3457297))) (node (node (node (lf 40133852274697) (lf 3391829) (lf 40133852274697) (lf 40133852274697)) (node (lf 92919941079177) (lf 9372080982320913285148) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634058124478159274122) (lf 141300800765978) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846282987) (lf 108862791794726) (lf 16846282987) (lf 16846282987))) (node (node (lf 1171471) (lf 927848736225869854) (lf 1171471) (lf 1171471)) (node (lf 11879686313) (lf 7600959370658021179432) (lf 11879686313) (lf 11879686313)) (node (lf 1522266157846528083) (lf 16778535034) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1135043461982863540) (lf 9076897073632771997770) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 17044108140551) (lf 5829873772398985314328) (lf 17044108140551) (lf 17044108140551)) (node (lf 16711622809) (lf 9371864822732938641460) (lf 16711622809) (lf 16711622809)) (node (lf 14564384981) (lf 9395453964) (lf 14564384981) (lf 14564384981)) (lf 9445872513900345000124)) (node (node (lf 52228882915343) (lf 7379535382582227583000) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105535) (lf 88519813054472) (lf 2105535) (lf 2105535)) (node (lf 6375989279) (lf 137449020801046) (lf 6375989279) (lf 6375989279)) (lf 3375389)))) (node (node (node (node (lf 1138821) (lf 3195179) (lf 1138821) (lf 1138821)) (node (lf 1319071) (lf 9372062965723380514840) (lf 1319071) (lf 1319071)) (node (lf 1468220762757849094) (lf 10805673996) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1827025) (lf 1125991174495322138) (lf 1827025) (lf 1827025))) (node (node (lf 7379454317793767399558) (lf 3441009) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 24741897609229) (lf 9371729702649489375262) (lf 24741897609229) (lf 24741897609229)) (node (lf 61028197556295) (lf 141298384584742) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648386740299874350) (lf 1107994367903711274) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7600842271574581174410) (lf 7600743184681767469072) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12685058213) (lf 9372080991117006307372) (lf 12685058213) (lf 12685058213)) (node (lf 16443416787) (lf 1157559260625666158) (lf 16443416787) (lf 16443416787)) (lf 9372063017957968363734)) (node (node (lf 963857191877664902) (lf 9150296712871999160344) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8389107757) (lf 8043735281518988918842) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357961290) (lf 8781596011980690964492) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 2105593))) (node (node (node (lf 1105927) (lf 3375425) (lf 1105927) (lf 1105927)) (node (lf 98967322140804) (lf 8043537106642709839900) (lf 98967322140804) (lf 98967322140804)) (node (lf 12101460473106039095304) (lf 10805690382) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1990891) (lf 9076545771971115532324) (lf 1990891) (lf 1990891))) (node (node (lf 111060205011083) (lf 3187075) (lf 111060205011083) (lf 111060205011083)) (node (lf 61026049810447) (lf 8043699237328807100446) (lf 61026049810447) (lf 61026049810447)) (node (lf 131406606491847) (lf 1318954) (lf 131406606491847) (lf 131406606491847)) (node (lf 1657395039200477232) (lf 135253487173706) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 114908697059469) (lf 7895918111459421437968) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639127) (lf 9371846805035894243374) (lf 12416639127) (lf 12416639127)) (node (lf 119311441748119) (lf 9127018504) (lf 119311441748119) (lf 119311441748119)) (lf 69827377979451)) (node (node (lf 32437539397651) (lf 7527046284777389129752) (lf 32437539397651) (lf 32437539397651)) (node (lf 8523341883) (lf 9372026965513663807564) (lf 8523341883) (lf 8523341883)) (node (lf 6241869901) (lf 945833992576647182) (lf 6241869901) (lf 6241869901)) (lf 3514795))) (node (node (node (lf 11208351879) (lf 3260747) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981531660455) (lf 9150422815860589019164) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 129206509478091) (lf 1157559254720086038) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712081609) (lf 9224263839749136498724) (lf 16712081609) (lf 16712081609))) (node (node (lf 95117487743109) (lf 963877532305375248) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664227982) (lf 7600869298665473605672) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965201) (lf 13557309514) (lf 7583965201) (lf 7583965201)) (node (lf 68727597867093) (lf 9076743949046417866822) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12147957893) (lf 8043618164838932889616) (lf 12147957893) (lf 12147957893)) (node (lf 3825541145) (lf 9371927869829187059758) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061472918) (lf 135249057988616) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9372081034555501134010)) (node (node (lf 10478164998020239958042) (lf 7600869289869380583448) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 17114325151) (lf 9372026973210245202010) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 9224110709665224228886) (lf 16980353229) (lf 16980353229)) (lf 3227927))) (node (node (node (lf 92918464454791) (lf 3318163) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168335497) (lf 6715371534432717832222) (lf 101716168335497) (lf 101716168335497)) (node (lf 12249052440094493458444) (lf 141303619682330) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16980517069) (lf 134151559610406) (lf 16980517069) (lf 16980517069))) (node (node (lf 43432789794827) (lf 900827139535339566) (lf 43432789794827) (lf 43432789794827)) (node (lf 16174686353) (lf 9150485872852442087464) (lf 16174686353) (lf 16174686353)) (node (lf 120410953392339) (lf 1157555959406379078) (lf 120410953392339) (lf 120410953392339)) (lf 2023543)) (node (node (lf 30238650327059) (lf 7379400274593406222360) (lf 30238650327059) (lf 30238650327059)) (node (lf 67624059232283) (lf 8043618185729653817398) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368585) (lf 90169349013516) (lf 14564368585) (lf 14564368585)) (lf 115457138711704186097745982)) (node (node (lf 52231030431759) (lf 7600959361861928157208) (lf 52231030431759) (lf 52231030431759)) (node (lf 2105533) (lf 17248092168) (lf 2105533) (lf 2105533)) (node (lf 17114587355) (lf 9076689879462610255894) (lf 17114587355) (lf 17114587355)) (lf 3490077)))) (node (node (node (node (lf 1597579) (lf 3326251) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 6862900449926877265948) (lf 1351717) (lf 1351717)) (node (lf 118210990497927) (lf 945844441829752844) (lf 118210990497927) (lf 118210990497927)) (node (lf 1810641) (lf 14093533210) (lf 1810641) (lf 1810641))) (node (node (lf 1812045835) (lf 3539313) (lf 1812045835) (lf 1812045835)) (node (lf 97318390243469) (lf 8043618172535514284062) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232104501263) (lf 1157533967026012198) (lf 52232104501263) (lf 52232104501263)) (node (lf 140203773485263) (lf 1098993765584617514) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9346855575561) (lf 6420169578360718196752) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443154597) (lf 9150404811357684154414) (lf 16443154597) (lf 16443154597)) (node (lf 1761367) (lf 1157560360539963508) (lf 1761367) (lf 1761367)) (lf 9372063017957162926262)) (node (node (lf 1253401) (lf 6641584554839210524696) (lf 1253401) (lf 1253401)) (node (lf 12685107373) (lf 9298140900131284402234) (lf 12685107373) (lf 12685107373)) (node (lf 122610245066955) (lf 6051207674188580175886) (lf 122610245066955) (lf 122610245066955)) (lf 3219847))) (node (node (node (lf 4764803079) (lf 3506497) (lf 4764803079) (lf 4764803079)) (node (lf 10846928735012546469894) (lf 7527055294175667142684) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 14564270279) (lf 909815644944941070) (lf 14564270279) (lf 14564270279)) (node (lf 958501) (lf 945846087204552740) (lf 958501) (lf 958501))) (node (node (lf 42333143965709) (lf 3277179) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318524477583) (lf 9371873817837565493278) (lf 97318524477583) (lf 97318524477583)) (node (lf 8191291231262545068174) (lf 141300532297770) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577896691) (lf 135254024044626) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697043081) (lf 7600833256674315042832) (lf 114908697043081) (lf 114908697043081)) (node (lf 16577454263) (lf 8043708253324154880046) (lf 16577454263) (lf 16577454263)) (node (lf 122609976631495) (lf 7748371176069194350600) (lf 122609976631495) (lf 122609976631495)) (lf 1702428837122097210)) (node (node (lf 50029859659795) (lf 6862972505321892069400) (lf 50029859659795) (lf 50029859659795)) (node (lf 4228243487) (lf 9298140911126400680014) (lf 4228243487) (lf 4228243487)) (node (lf 8389369941) (lf 130851414065166) (lf 8389369941) (lf 8389369941)) (lf 3244301))) (node (node (node (lf 13356032135) (lf 3457357) (lf 13356032135) (lf 13356032135)) (node (lf 1384489) (lf 9371864809538799108124) (lf 1384489) (lf 1384489)) (node (lf 129207314800843) (lf 141298384551962) (lf 129207314800843) (lf 129207314800843)) (node (lf 136355549855944) (lf 9224281854147646013476) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 112711552868493) (lf 878297595049787416) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703085) (lf 7822239234749645635624) (lf 7583703085) (lf 7583703085)) (node (lf 14027448465) (lf 17248698450) (lf 14027448465) (lf 14027448465)) (node (lf 8389566549) (lf 9224444002425929318470) (lf 8389566549) (lf 8389566549))) (node (node (lf 14295670917) (lf 7600977371862391160848) (lf 14295670917) (lf 14295670917)) (node (lf 12416639145) (lf 9372062977818008420398) (lf 12416639145) (lf 12416639145)) (node (lf 5973401673) (lf 9224263824355973709832) (lf 5973401673) (lf 5973401673)) (lf 14020102025499227619420)) (node (node (lf 14832345229) (lf 7527091320773662916632) (lf 14832345229) (lf 14832345229)) (node (lf 499761) (lf 9372081032898448162936) (lf 499761) (lf 499761)) (node (lf 6376087639) (lf 909809593067323414) (lf 6376087639) (lf 6376087639)) (lf 3424537))) (node (node (node (lf 110512261111943) (lf 3473761) (lf 110512261111943) (lf 110512261111943)) (node (lf 11342749833) (lf 7822176178857304195102) (lf 11342749833) (lf 11342749833)) (node (lf 114912724082829) (lf 141304022384666) (lf 114912724082829) (lf 114912724082829)) (node (lf 138554573144268) (lf 9224281855247157641254) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 81605370723237347941498886) (lf 981897981551394894) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16308986039) (lf 7896161319033439420456) (lf 16308986039) (lf 16308986039)) (node (lf 1089990970954113218) (lf 1157562556476244038) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 69826975031351)) (node (node (lf 84023517438318590189256710) (lf 6346391613663047041048) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16845873339) (lf 9371900852629469298742) (lf 16845873339) (lf 16845873339)) (node (lf 14564270233) (lf 9395585036) (lf 14564270233) (lf 14564270233)) (lf 9445881521099734106334)) (node (node (lf 105014031999119) (lf 7600977376260437671960) (lf 105014031999119) (lf 105014031999119)) (node (lf 1450145) (lf 1071945231127920648) (lf 1450145) (lf 1450145)) (node (lf 14967038111) (lf 90162772344858) (lf 14967038111) (lf 14967038111)) (lf 3309861))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 90117) (lf 90117)) (node (lf 999903581619609742) (lf 9298086838244058185752) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1663171) (lf 725157614727577612) (lf 1663171) (lf 1663171)) (node (lf 761945) (lf 1071946878649925658) (lf 761945) (lf 761945))) (node (node (lf 110511187435657) (lf 3244399) (lf 110511187435657) (lf 110511187435657)) (node (lf 1342104577880981547) (lf 7527046288075924013086) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 990906280989769868) (lf 11006910500) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1957999) (lf 15972810794) (lf 1957999) (lf 1957999))) (node (node (lf 96217938911371) (lf 1080983770423492698) (lf 96217938911371) (lf 96217938911371)) (node (lf 16241868982) (lf 9372080988917983051816) (lf 16241868982) (lf 16241868982)) (node (lf 12544308438262711230546) (lf 1157560357721391178) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 140204444672231)) (node (node (lf 118208171548823) (lf 7379409281792660979736) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124077) (lf 7896107285733515526202) (lf 4094124077) (lf 4094124077)) (node (lf 67626206978075) (lf 115458116829196) (lf 67626206978075) (lf 67626206978075)) (lf 2105473))) (node (node (node (lf 2483134469) (lf 3506477) (lf 2483134469) (lf 2483134469)) (node (lf 2751766533) (lf 8855148809891132719132) (lf 2751766533) (lf 2751766533)) (node (lf 7896134315035445444742) (lf 141296773840910) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1777825) (lf 909835981346619418) (lf 1777825) (lf 1777825))) (node (node (lf 5033287691) (lf 3309943) (lf 5033287691) (lf 5033287691)) (node (lf 11611185293) (lf 7527172388865490616350) (lf 11611185293) (lf 11611185293)) (node (lf 114912858300559) (lf 1071947981584711718) (lf 114912858300559) (lf 114912858300559)) (node (lf 9372026984762366017710) (lf 130855172161606) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 44531361882121) (lf 9150287701274697891856) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 9371783754641110941742) (lf 1499191) (lf 1499191)) (node (lf 65426781003847) (lf 6051171642093026263048) (lf 65426781003847) (lf 65426781003847)) (lf 13872528070710259286072)) (node (node (lf 14563877015) (lf 7822176175558769311768) (lf 14563877015) (lf 14563877015)) (node (lf 16980091061) (lf 9150548940839411433544) (lf 16980091061) (lf 16980091061)) (node (lf 999920078253867210) (lf 945833992576516110) (lf 999920078253867210) (lf 999920078253867210)) (lf 3293443))) (node (node (node (lf 4764917767) (lf 3260743) (lf 4764917767) (lf 4764917767)) (node (lf 100617059377319) (lf 9371729701549977747484) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 1157559254183215118) (lf 1663051) (lf 1663051)) (node (lf 16577847527) (lf 115459727441956) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017453136196747268) (lf 3416479) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131403384938639) (lf 9371927861033094037534) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465229) (lf 141303619682346) (lf 5436465229) (lf 5436465229)) (node (lf 16577880275) (lf 135256305746036) (lf 16577880275) (lf 16577880275))) (node (node (lf 7674638256168252833928) (lf 7600842263873569800208) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135801968320663) (lf 8855401021365870575662) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 891787497708011528) (lf 135804116164759) (lf 135804116164759)) (lf 139105067032763)) (node (node (lf 85232590957988797898440714) (lf 7895990173451506008088) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12819325087) (lf 9372081009808703979598) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 738672804676976662) (lf 14832853205) (lf 14832853205)) (lf 3326223))) (node (node (node (lf 40133315338245) (lf 3277139) (lf 40133315338245) (lf 40133315338245)) (node (lf 10920724719606218129416) (lf 9371927859933582409756) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8043708269824413548682) (lf 108862456250394) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958123) (lf 9224480012531250675748) (lf 1958123) (lf 1958123))) (node (node (lf 7527046280383705464964) (lf 981891931620196380) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702697) (lf 7600896320263237877800) (lf 11879702697) (lf 11879702697)) (node (lf 16174948497) (lf 16509747233) (lf 16174948497) (lf 16174948497)) (node (lf 136905641074869) (lf 9076743951245441122378) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 116560313417860) (lf 9372026932528314974224) (lf 116560313417860) (lf 116560313417860)) (node (lf 16711622837) (lf 7822320306140008218676) (lf 16711622837) (lf 16711622837)) (node (lf 8120901705) (lf 82472767504396) (lf 8120901705) (lf 8120901705)) (lf 16980599029)) (node (node (lf 34636696870935) (lf 9150404799263056248856) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564857) (lf 725157614459142152) (lf 1564857) (lf 1564857)) (node (lf 8523604055) (lf 130851950936086) (lf 8523604055) (lf 8523604055)) (lf 3277083)))) (node (node (node (node (lf 155659) (lf 3506473) (lf 155659) (lf 155659)) (node (lf 270365) (lf 9150548914451132366872) (lf 270365) (lf 270365)) (node (lf 47834057990151) (lf 141296639623180) (lf 47834057990151) (lf 47834057990151)) (node (lf 106390194915959185433296928) (lf 11140382746) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 7379382255801213173892) (lf 3342703) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1417261) (lf 7600842271570151194654) (lf 1417261) (lf 1417261)) (node (lf 61028331806791) (lf 909817293339967524) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826438094895) (lf 909835981346619434) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 6420178585566483398790) (lf 5756068777307456864272) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11363716799950966136868) (lf 9298140892434703007788) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14564368595) (lf 1108000967859552338) (lf 14564368595) (lf 14564368595)) (lf 140204310421687)) (node (node (lf 118209782210711) (lf 7895918115857467949080) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074909) (lf 8043708259921224646714) (lf 4094074909) (lf 4094074909)) (node (lf 50033349713947) (lf 137448349712396) (lf 50033349713947) (lf 50033349713947)) (lf 1056881))) (node (node (node (lf 1155205) (lf 3359035) (lf 1155205) (lf 1155205)) (node (lf 810742502202318980) (lf 6346436651858344083484) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1646665) (lf 1157516373229092878) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 91270471270436) (lf 1925351) (lf 1925351))) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 25841409253391) (lf 9150485867354883948574) (lf 25841409253391) (lf 25841409253391)) (node (lf 113813078204559) (lf 1157560355305472038) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372022478413690945710) (lf 115462277578826) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 82209907429036952849055752) (lf 7379409277394614468624) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65425170161687) (lf 7896107279136445759534) (lf 65425170161687) (lf 65425170161687)) (node (lf 65426780905495) (lf 82472499068936) (lf 65426780905495) (lf 65426780905495)) (lf 9445854497302812229816)) (node (node (lf 17044376608779) (lf 9150341748868272947224) (lf 17044376608779) (lf 17044376608779)) (node (lf 1564735) (lf 9371873843126332932172) (lf 1564735) (lf 1564735)) (node (lf 1126021967331868874) (lf 9224110705267177717774) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3416479))) (node (node (node (lf 11208302727) (lf 3490121) (lf 11208302727) (lf 11208302727)) (node (lf 100617059360903) (lf 7896044218846057807900) (lf 100617059360903) (lf 100617059360903)) (node (lf 1486237360156401674) (lf 141297310711830) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16577781927) (lf 137449960325156) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049483) (lf 3359103) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071953480082833550) (lf 8043555127638289121320) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436448785) (lf 13288874054) (lf 5436448785) (lf 5436448785)) (node (lf 1990867) (lf 8781560015069509140550) (lf 1990867) (lf 1990867))) (node (node (lf 1234031379621265427) (lf 9371729694952907980816) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 8120639543) (lf 8855419035764380090414) (lf 8120639543) (lf 8120639543)) (node (lf 8191327264458147414166) (lf 115457848393736) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 138005018534075)) (node (node (lf 51129237069837) (lf 9371729699350954491928) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325175) (lf 9372062999808240975958) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 7453223278585886048278) (lf 14832804045) (lf 14832804045)) (lf 3490065))) (node (node (node (lf 40134926016521) (lf 3424597) (lf 40134926016521) (lf 40134926016521)) (node (lf 11342766245) (lf 6346436652957855711262) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 115459526115354) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 111061815083046) (lf 16040943819) (lf 16040943819))) (node (node (lf 25840603766799) (lf 981891931754414110) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879686289) (lf 7822320299542938452008) (lf 11879686289) (lf 11879686289)) (node (lf 1522263958689046546) (lf 17249026170) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 1117027414004367540) (lf 9224480033421971603530) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 30238650343447) (lf 6198808653873847435288) (lf 30238650343447) (lf 30238650343447)) (node (lf 1531963) (lf 9372026952319524274228) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 891789696731136012) (lf 14564384969) (lf 14564384969)) (lf 2089087)) (node (node (lf 52231030431771) (lf 7600896311467144855576) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548473) (lf 747686057956655112) (lf 1548473) (lf 1548473)) (node (lf 8523603999) (lf 7453376400973216923670) (lf 8523603999) (lf 8523603999)) (lf 3391773)))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 1597573) (lf 1597573)) (node (lf 1319069) (lf 9372080980121890029592) (lf 1319069) (lf 1319069)) (node (lf 118211393167559) (lf 17248124940) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105567) (lf 344090) (lf 2105567) (lf 2105567))) (node (node (lf 7379454317793767399556) (lf 3457393) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 90671650296583557193433100) (lf 7379508364282998194206) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 43435743043599) (lf 11141390374) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192090831) (lf 1126008766681628714) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7600842271574581174406) (lf 7895891089861657165840) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1548469) (lf 7379508373079091216430) (lf 1548469) (lf 1548469)) (node (lf 16443449557) (lf 1157560360137310318) (lf 16443449557) (lf 16443449557)) (lf 9372063017957968363702)) (node (node (lf 963870386419859607) (lf 9297870665461944008728) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107741) (lf 8043744288718243676218) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439179) (lf 9076743917160580661260) (lf 121510733439179) (lf 121510733439179)) (lf 2105585))) (node (node (node (lf 1006706695) (lf 3408193) (lf 1006706695) (lf 1006706695)) (node (lf 98967590576260) (lf 6862963500321660567580) (lf 98967590576260) (lf 98967590576260)) (node (lf 1477229061658451976) (lf 17248141326) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1925315) (lf 11006197796) (lf 1925315) (lf 1925315))) (node (node (lf 1155085) (lf 3195259) (lf 1155085) (lf 1155085)) (node (lf 34637770711055) (lf 7896134291938117009438) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609439662223) (lf 1056810) (lf 122609439662223) (lf 122609439662223)) (node (lf 1974511) (lf 137452510462026) (lf 1974511) (lf 1974511))) (node (node (lf 97316511015049) (lf 8043492064049366286352) (lf 97316511015049) (lf 97316511015049)) (node (lf 16577405111) (lf 9150503890549486485550) (lf 16577405111) (lf 16577405111)) (node (lf 135804250415303) (lf 891787497707880456) (lf 135804250415303) (lf 135804250415303)) (lf 68727731871803)) (node (node (lf 50029725442067) (lf 7895981166252251250712) (lf 50029725442067) (lf 50029725442067)) (node (lf 4228309039) (lf 9372062994310682837068) (lf 4228309039) (lf 4228309039)) (node (lf 8389369947) (lf 108861181181966) (lf 8389369947) (lf 8389369947)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3293515) (lf 13355835527) (lf 13355835527)) (node (lf 1035923583082487942) (lf 9297996768450533867548) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 113813212455051) (lf 1157560354231730198) (lf 113813212455051) (lf 113813212455051)) (node (lf 16712081577) (lf 7748542328248197529636) (lf 16712081577) (lf 16712081577))) (node (node (lf 112709673787525) (lf 981891930814890000) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288719377) (lf 7896017203845363302440) (lf 3288719377) (lf 3288719377)) (node (lf 14027448525) (lf 13557047370) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867061) (lf 9224317901636362715206) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14295441541) (lf 9371783738148436525072) (lf 14295441541) (lf 14295441541)) (node (lf 8120639529) (lf 9150666020136072118318) (lf 8120639529) (lf 8120639529)) (node (lf 9076798001593970114710) (lf 137448081276936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9298289549712696230074)) (node (node (lf 85837127663781805736280076) (lf 7896017195049270280216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 9371806279240076607646) (lf 9372063002007264231514) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832738461) (lf 91269531746326) (lf 14832738461) (lf 14832738461)) (lf 3277079))) (node (node (node (lf 110510650499207) (lf 3375457) (lf 110510650499207) (lf 110510650499207)) (node (lf 12416524455) (lf 6862945487022662680606) (lf 12416524455) (lf 12416524455)) (node (lf 12249052440094493458444) (lf 135250735710234) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16980517037) (lf 135251071254566) (lf 16980517037) (lf 16980517037))) (node (node (lf 43433863667727) (lf 963877534721294388) (lf 43433863667727) (lf 43433863667727)) (node (lf 12550856885) (lf 9298059825442386935848) (lf 12550856885) (lf 12550856885)) (node (lf 981902380739748034) (lf 1157559257941311558) (lf 981902380739748034) (lf 981902380739748034)) (lf 69827109511255)) (node (node (lf 47830836371475) (lf 7526974227183351070744) (lf 47830836371475) (lf 47830836371475)) (node (lf 67624193450027) (lf 7822320307239519846454) (lf 67624193450027) (lf 67624193450027)) (node (lf 16711885013) (lf 7453223273088327909388) (lf 16711885013) (lf 16711885013)) (lf 115457138711701987074490430)) (node (node (lf 86441664369572614550798358) (lf 9150485864056349065240) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1515697) (lf 891801246032773128) (lf 1515697) (lf 1515697)) (node (lf 14967070879) (lf 9224263832052555104278) (lf 14967070879) (lf 14967070879)) (lf 3408159)))) (node (node (node (node (lf 106661890015364) (lf 3375405) (lf 106661890015364) (lf 106661890015364)) (node (lf 29140078370853) (lf 7379409283991684235292) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023109831) (lf 1157540562351046668) (lf 127008023109831) (lf 127008023109831)) (node (lf 2105565) (lf 15972810778) (lf 2105565) (lf 2105565))) (node (node (lf 2885787659) (lf 3211639) (lf 2885787659) (lf 2885787659)) (node (lf 11879686309) (lf 8855274911780210950174) (lf 11879686309) (lf 11879686309)) (node (lf 61028197523471) (lf 909818394999078950) (lf 61028197523471) (lf 61028197523471)) (node (lf 131407411798191) (lf 1108000964973576234) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 26939175854093) (lf 6862891436130552741904) (lf 26939175854093) (lf 26939175854093)) (node (lf 2007221) (lf 7600896323561772761134) (lf 2007221) (lf 2007221)) (node (lf 48934106587207) (lf 1157562559563251828) (lf 48934106587207) (lf 48934106587207)) (lf 9372058511608756486326)) (node (node (lf 10330573028833030774806) (lf 6715371531134182948888) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12685107357) (lf 9371927876426256826426) (lf 12685107357) (lf 12685107357)) (node (lf 138003676356819) (lf 82472901722126) (lf 138003676356819) (lf 138003676356819)) (lf 3227907))) (node (node (node (lf 1543626759) (lf 3522881) (lf 1543626759) (lf 1543626759)) (node (lf 1324087980348211239) (lf 7600842270470639566876) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 13490512009) (lf 1157536164438687758) (lf 13490512009) (lf 13490512009)) (node (lf 1958119) (lf 1107975676205809700) (lf 1958119) (lf 1958119))) (node (node (lf 42334217707533) (lf 3309947) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403519221927) (lf 8043735266125826129950) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781587041621250719886) (lf 111061479538730) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16846332147) (lf 137453047332946) (lf 16846332147) (lf 16846332147))) (node (node (lf 114910844559497) (lf 7895981161854204739600) (lf 114910844559497) (lf 114910844559497)) (node (lf 12282290327) (lf 9150512897748741242926) (lf 12282290327) (lf 12282290327)) (node (lf 135804653068499) (lf 8781388844198808289288) (lf 135804653068499) (lf 135804653068499)) (lf 1702429936633724986)) (node (node (lf 50031738740763) (lf 7379481339386699038744) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341871) (lf 9371927887421373104206) (lf 8523341871) (lf 8523341871)) (node (lf 6241820701) (lf 134149948997646) (lf 6241820701) (lf 6241820701)) (lf 3293453))) (node (node (node (lf 7305658333200028598407) (lf 3490125) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833174565) (lf 8043735265026314502172) (lf 31338833174565) (lf 31338833174565)) (node (lf 120410416439435) (lf 10804871194) (lf 120410416439435) (lf 120410416439435)) (node (lf 136355549855912) (lf 8781596025174830497828) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 112711552835717) (lf 878300893584719896) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288670225) (lf 8043600163634562908200) (lf 3288670225) (lf 3288670225)) (node (lf 14027432137) (lf 15973228654) (lf 14027432137) (lf 14027432137)) (node (lf 8389566517) (lf 9076897071433748742214) (lf 8389566517) (lf 8389566517))) (node (node (lf 98966516727940) (lf 7896125277042280857616) (lf 98966516727940) (lf 98966516727940)) (node (lf 12416639129) (lf 9372080992216517935150) (lf 12416639129) (lf 12416639129)) (node (lf 8120901719) (lf 6051171644292049518604) (lf 8120901719) (lf 8120901719)) (lf 14020102025499227619388)) (node (node (lf 14832607389) (lf 7600878297068635340824) (lf 14832607389) (lf 14832607389)) (node (lf 1056829) (lf 1319041) (lf 1056829) (lf 1056829)) (node (lf 6376087631) (lf 945838390623158294) (lf 6376087631) (lf 6376087631)) (lf 3473689))) (node (node (node (lf 92918464454789) (lf 3490145) (lf 92918464454789) (lf 92918464454789)) (node (lf 11879653513) (lf 8043537107742221467678) (lf 11879653513) (lf 11879653513)) (node (lf 14832738507) (lf 90170758348836) (lf 14832738507) (lf 14832738507)) (node (lf 138554573144236) (lf 9224317884044176670758) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 81605370723245044522893318) (lf 981901280086278228) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12483739828) (lf 8043744278822639026216) (lf 12483739828) (lf 12483739828)) (node (lf 1744981) (lf 1157540566511796298) (lf 1744981) (lf 1744981)) (lf 1684415537923154006)) (node (node (lf 84023517546404981246148614) (lf 6420178589958019465240) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16845889723) (lf 9371909859828724056118) (lf 16845889723) (lf 16845889723)) (node (lf 16711884953) (lf 909804095509184524) (lf 16711884953) (lf 16711884953)) (lf 9445881521099734106302)) (node (node (lf 122606218043535) (lf 7822347312344609701912) (lf 122606218043535) (lf 122606218043535)) (node (lf 2105521) (lf 1157559253780561928) (lf 2105521) (lf 2105521)) (node (lf 17114587343) (lf 11006148634) (lf 17114587343) (lf 17114587343)) (lf 3211559))))) (node (node (node (node (node (lf 155653) (lf 3408169) (lf 155653) (lf 155653)) (node (lf 8191210140627843072142) (lf 9371873814539030609944) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1728707) (lf 1157503178955145228) (lf 1728707) (lf 1728707)) (node (lf 761937) (lf 1107975676205760538) (lf 761937) (lf 761937))) (node (node (lf 110512261177481) (lf 3260783) (lf 110512261177481) (lf 110512261177481)) (node (lf 1342097980676988938) (lf 8043555122140730982430) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 1695823) (lf 17248321572) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 16375513130) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113810124955787) (lf 1144046259834699888) (lf 113810124955787) (lf 113810124955787)) (node (lf 1482805) (lf 7527055302971760164908) (lf 1482805) (lf 1482805)) (node (lf 1531287651155091538) (lf 1126010968322555978) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 140204444672183)) (node (node (lf 100615582834823) (lf 7526983234382605828120) (lf 100615582834823) (lf 100615582834823)) (node (lf 4094124061) (lf 8043681238323460374586) (lf 4094124061) (lf 4094124061)) (node (lf 67626341195851) (lf 130851279847436) (lf 67626341195851) (lf 67626341195851)) (lf 1056895))) (node (node (node (lf 9463472261) (lf 3359023) (lf 9463472261) (lf 9463472261)) (node (lf 3020201989) (lf 9150296715071022415900) (lf 3020201989) (lf 3020201989)) (node (lf 8486430125394151096454) (lf 738678859104550926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2105553) (lf 945864778902454298) (lf 2105553) (lf 2105553))) (node (node (lf 2885902347) (lf 3342711) (lf 2885902347) (lf 2885902347)) (node (lf 12684992653) (lf 7600959365160463040542) (lf 12684992653) (lf 12684992653)) (node (lf 131405666967751) (lf 1157555957258895398) (lf 131405666967751) (lf 131405666967751)) (node (lf 8855513644349823500462) (lf 134153707094086) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 44533509398537) (lf 6346391609265000529936) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339772698647) (lf 7527172397661583638574) (lf 31339772698647) (lf 31339772698647)) (node (lf 47834326425623) (lf 78074452492296) (lf 47834326425623) (lf 47834326425623)) (lf 13872528070710125068344)) (node (node (lf 14563877001) (lf 7895963151853741735960) (lf 14563877001) (lf 14563877001)) (node (lf 12684992669) (lf 9372026963314640552008) (lf 12684992669) (lf 12684992669)) (node (lf 1126021967399051474) (lf 738668407033200654) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3318163))) (node (node (node (lf 4765048839) (lf 3293511) (lf 4765048839) (lf 4765048839)) (node (lf 96218610196615) (lf 8043591149838238384156) (lf 96218610196615) (lf 96218610196615)) (node (lf 50033081294923) (lf 1107974028549603342) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911047) (lf 130852890460196) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321394720907) (lf 3441021) (lf 86321394720907) (lf 86321394720907)) (node (lf 131404458745999) (lf 9372026940224896368670) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583965263) (lf 135250735710250) (lf 7583965263) (lf 7583965263)) (node (lf 2023667) (lf 137455329034356) (lf 2023667) (lf 2023667))) (node (node (lf 1812127763) (lf 7895990169053459496976) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 9150548926545760272430) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976533143) (lf 1071931485487185928) (lf 122609976533143) (lf 122609976533143)) (lf 140204578857179)) (node (node (lf 85232590957989897410068490) (lf 8043564126041450856472) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17114325179) (lf 9372026969911710318676) (lf 17114325179) (lf 17114325179)) (node (lf 14832853197) (lf 10066542614) (lf 14832853197) (lf 14832853197)) (lf 3408145))) (node (node (node (lf 40134925950981) (lf 3293523) (lf 40134925950981) (lf 40134925950981)) (node (lf 97318121824421) (lf 9372026939125384740892) (lf 97318121824421) (lf 97318121824421)) (node (lf 8634004080183119200394) (lf 141300532297754) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2056427) (lf 11140415526) (lf 2056427) (lf 2056427))) (node (node (lf 7527046286980976582794) (lf 878294296917508126) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702673) (lf 8043618178033072422952) (lf 11879702673) (lf 11879702673)) (node (lf 1728595) (lf 16510099574) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 9224317903835385970762) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1237015) (lf 9372062961325334003728) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 7896107282434980642868) (lf 12416524441) (lf 12416524441)) (node (lf 5973286937) (lf 738667307118837772) (lf 5973286937) (lf 5973286937)) (lf 16980598973)) (node (node (lf 52228882915351) (lf 9297978751853001097240) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564849) (lf 1157503178686709768) (lf 1564849) (lf 1564849)) (node (lf 6376054815) (lf 134150485868566) (lf 6376054815) (lf 6376054815)) (lf 3293467)))) (node (node (node (node (lf 1161938600137375748) (lf 3522857) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 270361) (lf 9371909843336049639448) (lf 270361) (lf 270361)) (node (lf 1468216364308684806) (lf 747686058225090572) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1827037) (lf 909818389160312858) (lf 1827037) (lf 1827037))) (node (node (lf 7379454313395251101828) (lf 3375473) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941055131661) (lf 7895990176750040891422) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523106831) (lf 1157536165915082788) (lf 44535523106831) (lf 44535523106831)) (node (lf 1648386740367253582) (lf 1071965570347876394) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 7600770206283894702214) (lf 6346364587667236257808) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1515701) (lf 9372026947921477763116) (lf 1515701) (lf 1515701)) (node (lf 134705007206611) (lf 1126015366369067090) (lf 134705007206611) (lf 134705007206611)) (lf 135805995245751)) (node (node (lf 118209782145159) (lf 8043492068447412797464) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107765) (lf 9298086856935755857978) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694811) (lf 7748524300655548481548) (lf 67626072694811) (lf 67626072694811)) (lf 2105599))) (node (node (node (lf 11074117765) (lf 3277117) (lf 11074117765) (lf 11074117765)) (node (lf 98967590600869) (lf 6862945485923151052828) (lf 98967590600869) (lf 98967590600869)) (node (lf 44535120453641) (lf 88520215838734) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990887) (lf 7453232293481722200100) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3473785) (lf 13624254603) (lf 13624254603)) (node (lf 61026049810471) (lf 9298059819944828796958) (lf 61026049810471) (lf 61026049810471)) (node (lf 122609439694991) (lf 1157562554328760358) (lf 122609439694991) (lf 122609439694991)) (node (lf 1974385) (lf 130855440597066) (lf 1974385) (lf 1974385))) (node (node (lf 79724190736521) (lf 7526983229984559317008) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633159703) (lf 8043681231726390607918) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 7453160220494521352200) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056315)) (node (node (lf 32437673631771) (lf 9297915701458217795608) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341815) (lf 9371900864724097204300) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 91268994875406) (lf 1810525) (lf 1810525)) (lf 3449251))) (node (node (node (lf 13355786375) (lf 3195211) (lf 13355786375) (lf 13355786375)) (node (lf 127005875364007) (lf 8043618171436002656284) (lf 127005875364007) (lf 127005875364007)) (node (lf 1486237360290619402) (lf 10805755926) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 15503777959) (lf 7453376408669798318116) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093899) (lf 3383707) (lf 112710479093899) (lf 112710479093899)) (node (lf 1071961176731410574) (lf 6715425583125804515368) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965257) (lf 17248600134) (lf 7583965257) (lf 7583965257)) (node (lf 2007157) (lf 9224281872839343685702) (lf 2007157) (lf 2007157))) (node (node (lf 12147990681) (lf 9371765723749927010320) (lf 12147990681) (lf 12147990681)) (node (lf 3825639449) (lf 9150566940944269787182) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061571222) (lf 130851011411976) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 138004481663163)) (node (node (lf 51131384569883) (lf 6715425574329711493144) (lf 51131384569883) (lf 51131384569883)) (node (lf 12819226783) (lf 9372081014206750490710) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 7748371183765775745046) (lf 16980353237) (lf 16980353237)) (lf 3391763))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824393) (lf 6420223629252828135454) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388921869) (lf 141301337702426) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846250187) (lf 115459861659686) (lf 16846250187) (lf 16846250187))) (node (node (lf 43432789811215) (lf 900827139132686376) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879653521) (lf 7896107275837910876200) (lf 11879653521) (lf 11879653521)) (node (lf 1522266157712302098) (lf 909835987185123398) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 1135041812513849524) (lf 9076870056433054236754) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 47830836387863) (lf 6346382606463792283672) (lf 47830836387863) (lf 47830836387863)) (node (lf 33539064422427) (lf 9372062981116543303732) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711885015) (lf 909804095509053452) (lf 16711885015) (lf 16711885015)) (lf 69827243729007)) (node (node (lf 34636696838159) (lf 7896044216647034552344) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548465) (lf 88519813185544) (lf 1548465) (lf 1548465)) (node (lf 14967070935) (lf 8781541974282720559126) (lf 14967070935) (lf 14967070935)) (lf 3440925)))) (node (node (node (node (lf 1138823) (lf 3260715) (lf 1138823) (lf 1138823)) (node (lf 1319065) (lf 6198817663272125448220) (lf 1319065) (lf 1319065)) (node (lf 127007486189767) (lf 891801246301208588) (lf 127007486189767) (lf 127007486189767)) (node (lf 1826977) (lf 13288128538) (lf 1826977) (lf 1826977))) (node (node (lf 1138699) (lf 3482023) (lf 1138699) (lf 1138699)) (node (lf 11068316686594672508940) (lf 8043591150937750011934) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 61028197556239) (lf 17248337958) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507192090799) (lf 1071967769371164714) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7600842271574514024582) (lf 8043465042451602014224) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16443220149) (lf 9371756733043346669614) (lf 16443220149) (lf 16443220149)) (node (lf 16443482325) (lf 1126030759531855982) (lf 16443482325) (lf 16443482325)) (lf 9372063017957968232630)) (node (node (lf 963870386017198214) (lf 9371657641756916432920) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 95509714816837451367415836) (lf 8855419042361449857082) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 138003542139091) (lf 9003083041655174840332) (lf 138003542139091) (lf 138003542139091)) (lf 3162371))) (node (node (node (lf 1543577607) (lf 3440961) (lf 1543577607) (lf 1543577607)) (node (lf 1368103) (lf 8043555121041219354652) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 891801246435426318) (lf 14027399367) (lf 14027399367)) (node (lf 1990851) (lf 891802890870800420) (lf 1990851) (lf 1990851))) (node (node (lf 15944059559941) (lf 3219847) (lf 15944059559941) (lf 15944059559941)) (node (lf 61026049777679) (lf 8855364983772758523934) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532684431) (lf 2105386) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194289) (lf 130855977467986) (lf 16175194289) (lf 16175194289))) (node (node (lf 114908697059465) (lf 6346436645261274316816) (lf 114908697059465) (lf 114908697059465)) (node (lf 12819292327) (lf 9371864819434403758126) (lf 12819292327) (lf 12819292327)) (node (lf 119311441649815) (lf 738665108498317320) (lf 119311441649815) (lf 119311441649815)) (lf 69827243499579)) (node (node (lf 50031738724379) (lf 6641611576436974796824) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309023) (lf 9372081008709192351820) (lf 4228309023) (lf 4228309023)) (node (lf 6241869853) (lf 111060204470286) (lf 6241869853) (lf 6241869853)) (lf 3383707))) (node (node (node (lf 11208417415) (lf 3342667) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981128999046) (lf 9371783744745506291740) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 129207314784459) (lf 90170758299674) (lf 129207314784459) (lf 129207314784459)) (node (lf 16174882985) (lf 8781559996377811468324) (lf 16174882985) (lf 16174882985))) (node (node (lf 95118293082253) (lf 878288798956634136) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288703017) (lf 7379517376979811090472) (lf 3288703017) (lf 3288703017)) (node (lf 14027448521) (lf 17248632906) (lf 14027448521) (lf 14027448521)) (node (lf 8121131093) (lf 9003083073541012045894) (lf 8121131093) (lf 8121131093))) (node (node (lf 14295670937) (lf 7600959357463881646096) (lf 14295670937) (lf 14295670937)) (node (lf 8120639513) (lf 9372026949020989390894) (lf 8120639513) (lf 8120639513)) (node (lf 1777753) (lf 7453376393276635529224) (lf 1777753) (lf 1777753)) (lf 9372076526007534436538)) (node (node (lf 10478164998020239958028) (lf 6863008534118911098904) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 516153) (lf 9372063014101892137072) (lf 516153) (lf 516153)) (node (lf 16980353181) (lf 10066673686) (lf 16980353181) (lf 16980353181)) (lf 3326231))) (node (node (node (lf 92919001325703) (lf 3408225) (lf 92919001325703) (lf 92919001325703)) (node (lf 11342766217) (lf 7379454321087469649950) (lf 11342766217) (lf 11342766217)) (node (lf 1495245659191222284) (lf 141303753916442) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16174915757) (lf 137450094542886) (lf 16174915757) (lf 16174915757))) (node (node (lf 81604190059559036492267526) (lf 1144021519950659638) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16308953269) (lf 7896134297435675148328) (lf 16308953269) (lf 16308953269)) (node (lf 1089988771796639938) (lf 1157560357452955718) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 69827109511223)) (node (node (lf 47832447049751) (lf 8043483061248158040088) (lf 47832447049751) (lf 47832447049751)) (node (lf 67623924883483) (lf 9150485880549023481910) (lf 67623924883483) (lf 67623924883483)) (node (lf 14564368537) (lf 7748371178268217606156) (lf 14564368537) (lf 14564368537)) (lf 140204578889967)) (node (node (lf 86441664369572614550798350) (lf 9298059816646293913624) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1515681) (lf 909815644542287880) (lf 1515681) (lf 1515681)) (node (lf 14967038159) (lf 7748542320551616135190) (lf 14967038159) (lf 14967038159)) (lf 3490079)))) (node (node (node (node (lf 1089541) (lf 3391789) (lf 1089541) (lf 1089541)) (node (lf 24741763391493) (lf 7526983236581629083676) (lf 24741763391493) (lf 24741763391493)) (node (lf 118211393151111) (lf 1157559254048997388) (lf 118211393151111) (lf 118211393151111)) (node (lf 1810593) (lf 16375513114) (lf 1810593) (lf 1810593))) (node (node (lf 5033271307) (lf 3228023) (lf 5033271307) (lf 5033271307)) (node (lf 11879686285) (lf 9150422816960100646942) (lf 11879686285) (lf 11879686285)) (node (lf 61029271330831) (lf 1157536166049300518) (lf 61029271330831) (lf 61029271330831)) (node (lf 131407143362735) (lf 1108016358136594474) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 44531361898509) (lf 7600761199080276983824) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416622757) (lf 8043618181331607306286) (lf 12416622757) (lf 12416622757)) (node (lf 48934106587159) (lf 1157562559697469558) (lf 48934106587159) (lf 48934106587159)) (lf 2039929)) (node (node (lf 84628054252200188107210760) (lf 7379454317788934766616) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16980091067) (lf 9298239979323086733370) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356811) (lf 738668406630465550) (lf 138003676356811) (lf 138003676356811)) (lf 3252619))) (node (node (node (lf 2617368583) (lf 3547567) (lf 2617368583) (lf 2617368583)) (node (lf 1324083581899038726) (lf 7895990175650529263644) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 14027399305) (lf 945844441963970574) (lf 14027399305) (lf 14027399305)) (node (lf 2023655) (lf 1125990074983727140) (lf 2023655) (lf 2023655))) (node (node (lf 42334217674757) (lf 3342715) (lf 42334217674757) (lf 42334217674757)) (node (lf 131403519221903) (lf 8855419026968287068190) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092566125297806) (lf 141300800765994) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16443662547) (lf 134156391448686) (lf 16443662547) (lf 16443662547))) (node (node (lf 7674566190327676371080) (lf 6862972500923845558288) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16577388711) (lf 9298086850338686091310) (lf 16577388711) (lf 16577388711)) (node (lf 122609976631447) (lf 91268592222216) (lf 122609976631447) (lf 122609976631447)) (lf 140204713140467)) (node (node (lf 50031738707987) (lf 7527055291976643887128) (lf 50031738707987) (lf 50031738707987)) (node (lf 8523341855) (lf 9298239990318203011150) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 135249460641806) (lf 8389369933) (lf 8389369933)) (lf 3211535))) (node (node (node (lf 1122313) (lf 3359055) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 8855419025868775440412) (lf 22542605918217) (lf 22542605918217)) (node (lf 129206509461643) (lf 17247322138) (lf 129206509461643) (lf 129206509461643)) (node (lf 131956832010408) (lf 9076743930354720194596) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 112711552966797) (lf 878288799225069596) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703081) (lf 9150404808059149271080) (lf 7583703081) (lf 7583703081)) (node (lf 14027432081) (lf 17248927854) (lf 14027432081) (lf 14027432081)) (node (lf 68727329169461) (lf 9224471024023693590598) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 116558702772356) (lf 9371864802941729341456) (lf 116558702772356) (lf 116558702772356)) (node (lf 16711622839) (lf 7379517383576880857140) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 639588115719241740) (lf 5973385289) (lf 5973385289)) (lf 114852675792889672658288700)) (node (node (lf 990895282853224588) (lf 7822239225953552613400) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 466993) (lf 141303619682337) (lf 466993) (lf 466993)) (node (lf 8523604059) (lf 108861718052886) (lf 8523604059) (lf 8523604059)) (lf 3490073))) (node (node (node (lf 110510650499205) (lf 3514795) (lf 110510650499205) (lf 110510650499205)) (node (lf 6789194545579406164104) (lf 9150341752166807830558) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 121509793849485) (lf 141298250367012) (lf 121509793849485) (lf 121509793849485)) (node (lf 131957100478636) (lf 13288128554) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 113809185431691) (lf 981902379597906006) (lf 113809185431691) (lf 113809185431691)) (node (lf 133053390700724) (lf 9150548923247225389096) (lf 133053390700724) (lf 133053390700724)) (node (lf 64327403610195) (lf 1071967772794011722) (lf 64327403610195) (lf 64327403610195)) (lf 1684412239320891446)) (node (node (lf 84023517546408279781031942) (lf 6641539518842936737816) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 137451705696443) (lf 9372026953419035902006) (lf 137451705696443) (lf 137451705696443)) (node (lf 1794139) (lf 1107962482066276364) (lf 1794139) (lf 1794139)) (lf 9445881521099733975230)) (node (node (lf 855771900802154638) (lf 7896134288639582126104) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 2105505) (lf 1107974028146950152) (lf 2105505) (lf 2105505)) (node (lf 14966972575) (lf 891802890870751258) (lf 14966972575) (lf 14966972575)) (lf 3227943))))) (node (node (node (node (node (lf 90119) (lf 3424553) (lf 90119) (lf 90119)) (node (lf 1318945) (lf 7896161310237346398232) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1157507577001721868) (lf 1630279) (lf 1630279)) (node (lf 1056861) (lf 1125990074983677978) (lf 1056861) (lf 1056861))) (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (node (lf 1342104577746755594) (lf 6862972508620426952734) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 44535523139655) (lf 891802896977936420) (lf 44535523139655) (lf 44535523139655)) (node (lf 69826572574767) (lf 16509747242) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113811198697611) (lf 1144050657881211000) (lf 113811198697611) (lf 113811198697611)) (node (lf 1387141674337476644) (lf 7895990184446622285868) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 1531287651155116117) (lf 1157562556744679498) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 136905775308983)) (node (node (lf 118207768879239) (lf 7600770210677578252312) (lf 118207768879239) (lf 118207768879239)) (node (lf 8389107771) (lf 8043699252721969889338) (lf 8389107771) (lf 8389107771)) (node (lf 67626341195803) (lf 134149814779916) (lf 67626341195803) (lf 67626341195803)) (lf 1056893))) (node (node (node (lf 1122437) (lf 3391797) (lf 1122437) (lf 1122437)) (node (lf 10773132750418941878276) (lf 9297870667660967264284) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 8486466154191170060422) (lf 1157515273717448718) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1712289) (lf 1126008766681628698) (lf 1712289) (lf 1712289))) (node (node (lf 5033385995) (lf 3408249) (lf 5033385995) (lf 5033385995)) (node (lf 846773498580074636) (lf 7822320294045380313118) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912858267791) (lf 1157559255793827878) (lf 114912858267791) (lf 114912858267791)) (node (lf 9372026984762365821102) (lf 135253218738246) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 82209907429036952849072140) (lf 6420178585559972954128) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 65424767508503) (lf 7600959373956556062766) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003799) (lf 6051207670890045292552) (lf 65426781003799) (lf 65426781003799)) (lf 16712130805)) (node (node (lf 7969822190145161576584) (lf 8043537104443686584344) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091053) (lf 9372062992111659581512) (lf 16980091053) (lf 16980091053)) (node (lf 1126021967399051466) (lf 90169483231246) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3326211))) (node (node (node (lf 9597689991) (lf 3342663) (lf 9597689991) (lf 9597689991)) (node (lf 100616656707719) (lf 9371765730346996776988) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175256455500821782538) (lf 1157560353694859278) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040911015) (lf 134151425392676) (lf 16040911015) (lf 16040911015))) (node (node (lf 95117487743115) (lf 3473789) (lf 95117487743115) (lf 95117487743115)) (node (lf 855780697969049742) (lf 9372062969021915398174) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465169) (lf 141303753916458) (lf 5436465169) (lf 5436465169)) (node (lf 16846315731) (lf 137455463252086) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570224147) (lf 9150368766067990708240) (lf 5570224147) (lf 5570224147)) (node (lf 1515577) (lf 9298122879135705120814) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 108860778528776) (lf 135804116066455) (lf 135804116066455)) (lf 140204578791611)) (node (node (lf 1286173) (lf 9150368770466037219352) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 9372062998708729348180) (lf 12819292335) (lf 12819292335)) (node (lf 16980353243) (lf 6125057705276382412822) (lf 16980353243) (lf 16980353243)) (lf 3440913))) (node (node (node (lf 22541666230281) (lf 3342675) (lf 22541666230281) (lf 22541666230281)) (node (lf 101716168335525) (lf 9372062967922403770396) (lf 101716168335525) (lf 101716168335525)) (node (lf 8634058123378647646346) (lf 111061479538714) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925323) (lf 909818389160345638) (lf 1925323) (lf 1925323))) (node (node (lf 7527046286980976582788) (lf 878304192522305566) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16174686383) (lf 7527172394363048755240) (lf 16174686383) (lf 16174686383)) (node (lf 50033618231379) (lf 17248993398) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863572) (lf 9003083075740035301450) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 17044108140563) (lf 9372080975723843518480) (lf 17044108140563) (lf 17044108140563)) (node (lf 16711622825) (lf 9371846808334429126708) (lf 16711622825) (lf 16711622825)) (node (lf 8120901657) (lf 76968632729612) (lf 8120901657) (lf 8120901657)) (lf 16980549853)) (node (node (lf 34636696870927) (lf 9371765728147973521432) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564833) (lf 1157507576733286408) (lf 1564833) (lf 1564833)) (node (lf 8523604047) (lf 135249997512726) (lf 8523604047) (lf 8523604047)) (lf 3326235)))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 1106053) (lf 1106053)) (node (lf 270353) (lf 9372026936926361485336) (lf 270353) (lf 270353)) (node (lf 1468220762355195910) (lf 88520081621004) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1827033) (lf 945847186716147738) (lf 1827033) (lf 1827033))) (node (node (lf 7379454317793297612932) (lf 3408241) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538124898341) (lf 9150368773764572102686) (lf 33538124898341) (lf 33538124898341)) (node (lf 52232104534087) (lf 91270269976614) (lf 52232104534087) (lf 52232104534087)) (node (lf 1648379043718479918) (lf 1098987168514752554) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7600842263877932630150) (lf 7526956208386795044880) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443187381) (lf 9372062976718496792620) (lf 16443187381) (lf 16443187381)) (node (lf 14832804051) (lf 1099009159620100206) (lf 14832804051) (lf 14832804051)) (lf 140204310192311)) (node (node (lf 819742003801809030) (lf 8855148807692109463576) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 4094009373) (lf 9371873833230728282170) (lf 4094009373) (lf 4094009373)) (node (lf 67626072629275) (lf 9224263826554996965388) (lf 67626072629275) (lf 67626072629275)) (lf 2105597))) (node (node (node (lf 1351813) (lf 3350935) (lf 1351813) (lf 1351813)) (node (lf 94569275629700) (lf 7379454319987958022172) (lf 94569275629700) (lf 94569275629700)) (node (lf 48933166964745) (lf 141296773971982) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892547) (lf 7748380198661611896868) (lf 1892547) (lf 1892547))) (node (node (lf 13624270987) (lf 3506553) (lf 13624270987) (lf 13624270987)) (node (lf 34637770743823) (lf 7600977379558972555294) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405532717199) (lf 344097) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380161132323012656) (lf 134153975529546) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 97316511015053) (lf 7600770206279531741200) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639143) (lf 9150485876150976970798) (lf 12416639143) (lf 12416639143)) (node (lf 119311441748167) (lf 8781325793804024987656) (lf 119311441748167) (lf 119311441748167)) (lf 69827377979483)) (node (node (lf 50029859676187) (lf 6420241640352802766872) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341791) (lf 9371927886321861476428) (lf 4228341791) (lf 4228341791)) (node (lf 6241869909) (lf 9529802766) (lf 6241869909) (lf 6241869909)) (lf 3482023))) (node (node (node (lf 10134610055) (lf 3244363) (lf 10134610055) (lf 10134610055)) (node (lf 819750800968704134) (lf 8855274910680699322396) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 120410416455883) (lf 1157536164975558678) (lf 120410416455883) (lf 120410416455883)) (node (lf 15503794345) (lf 7748524313849688014884) (lf 15503794345) (lf 15503794345))) (node (node (lf 112711552835723) (lf 3506559) (lf 112711552835723) (lf 112711552835723)) (node (lf 8781505959783715618958) (lf 7379508369780556333096) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5436416017) (lf 13556596769) (lf 5436416017) (lf 5436416017)) (node (lf 8389599349) (lf 8781596043866528170054) (lf 8389599349) (lf 8389599349))) (node (node (lf 14295474329) (lf 7896044212248988041232) (lf 14295474329) (lf 14295474329)) (node (lf 8120639541) (lf 9298140893534214635566) (lf 8120639541) (lf 8120639541)) (node (lf 9076770979996205891734) (lf 134149546344456) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9372081034555501134042)) (node (node (lf 10478020867438799962124) (lf 7379508360984463310872) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 17114325167) (lf 9298239996915272777818) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 9076536757075279380502) (lf 14832803997) (lf 14832803997)) (lf 3211543))) (node (node (node (lf 79791760605869319544422404) (lf 3359067) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11879653543) (lf 6641584558137745408030) (lf 11879653543) (lf 11879653543)) (node (lf 51132458688525) (lf 141303216979994) (lf 51132458688525) (lf 51132458688525)) (node (lf 15772262573) (lf 130853024677926) (lf 15772262573) (lf 15772262573))) (node (node (lf 43433863553039) (lf 963877533915988008) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686377) (lf 8043681228427855724584) (lf 16174686377) (lf 16174686377)) (node (lf 1522266157846519826) (lf 1157536168196784198) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 1135043461982617780)) (node (node (lf 47832447000599) (lf 6862891440528599253016) (lf 47832447000599) (lf 47832447000599)) (node (lf 67624059232299) (lf 7379535399074901999670) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564384921) (lf 738667307521572876) (lf 14564384921) (lf 14564384921)) (lf 115457138711704186634616894)) (node (node (lf 52228882882575) (lf 8043618169236979400728) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548449) (lf 10805641224) (lf 1548449) (lf 1548449)) (node (lf 14967070927) (lf 9002902903167637831702) (lf 14967070927) (lf 14967070927)) (lf 3473693)))) (node (node (node (node (lf 1597575) (lf 3309867) (lf 1597575) (lf 1597575)) (node (lf 1319057) (lf 6346391615862070296604) (lf 1319057) (lf 1319057)) (node (lf 113812943986823) (lf 909815644810723340) (lf 113812943986823) (lf 113812943986823)) (node (lf 1810649) (lf 13556596762) (lf 1810649) (lf 1810649))) (node (node (lf 1006739467) (lf 3506545) (lf 1006739467) (lf 1006739467)) (node (lf 11068316686594672459788) (lf 7527109338470707314718) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 61029271330887) (lf 891803996489564198) (lf 61029271330887) (lf 61029271330887)) (node (lf 132507191861423) (lf 1071972167417741354) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1187857) (lf 5829873768000938803216) (lf 1187857) (lf 1187857)) (node (lf 1482917) (lf 7896026214343152943150) (lf 1482917) (lf 1482917)) (node (lf 1098999269854716114) (lf 1157562559160598638) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 9150697582724241866934)) (node (node (lf 963870386419851398) (lf 6420223625954293252120) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12685107381) (lf 9150566947541339553850) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139083) (lf 9076870017950147264524) (lf 138003542139083) (lf 138003542139083)) (lf 3195139))) (node (node (node (lf 2617319431) (lf 3473729) (lf 2617319431) (lf 2617319431)) (node (lf 30239724216359) (lf 9297933718055750565916) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455614601) (lf 1157533965415399438) (lf 114912455614601) (lf 114912455614601)) (node (lf 133056612319426) (lf 909817289648717860) (lf 133056612319426) (lf 133056612319426))) (node (node (lf 24740957921293) (lf 3244411) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943850287122169894) (lf 9150512888952648220702) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125297862) (lf 108862456250410) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974449) (lf 134154512400466) (lf 1974449) (lf 1974449))) (node (node (lf 97316510998665) (lf 6420241635954756255760) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819292311) (lf 7896134300734210031662) (lf 12819292311) (lf 12819292311)) (node (lf 135804250415255) (lf 90169080578056) (lf 135804250415255) (lf 135804250415255)) (lf 1702429936701104218)) (node (node (lf 32437673615379) (lf 6715398552731947221016) (lf 32437673615379) (lf 32437673615379)) (node (lf 8523341879) (lf 9371909873022863589454) (lf 8523341879) (lf 8523341879)) (node (lf 6241820749) (lf 115458251046926) (lf 6241820749) (lf 6241820749)) (lf 3211529))) (node (node (node (lf 13355901063) (lf 3391821) (lf 13355901063) (lf 13355901063)) (node (lf 1035927981531652230) (lf 8043699236229295472668) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410282221707) (lf 91270269943834) (lf 120410282221707) (lf 120410282221707)) (node (lf 16711753897) (lf 9076707901557701165092) (lf 16711753897) (lf 16711753897))) (node (node (lf 112710479126669) (lf 878294296514854936) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288702993) (lf 7600878305864728363048) (lf 3288702993) (lf 3288702993)) (node (lf 16174948559) (lf 14094180434) (lf 16174948559) (lf 16174948559)) (node (lf 66528305913909) (lf 9076870049835984470086) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14295670941) (lf 8043681215233716191248) (lf 14295670941) (lf 14295670941)) (node (lf 12416639157) (lf 9298276001523035996206) (lf 12416639157) (lf 12416639157)) (node (lf 5973401685) (lf 8781541966586139164680) (lf 5973401685) (lf 5973401685)) (lf 2072701)) (node (node (lf 12684861581) (lf 7379517368183718068248) (lf 12684861581) (lf 12684861581)) (node (lf 516145) (lf 9372081028500401651824) (lf 516145) (lf 516145)) (node (lf 1826911) (lf 891795194289405974) (lf 1826911) (lf 1826911)) (lf 3408153))) (node (node (node (lf 110511187370119) (lf 3440993) (lf 110511187370119) (lf 110511187370119)) (node (lf 12416524453) (lf 7527028273677414498334) (lf 12416524453) (lf 12416524453)) (node (lf 14027432139) (lf 137449758998554) (lf 14027432139) (lf 14027432139)) (node (lf 16980222125) (lf 7748542329347709157414) (lf 16980222125) (lf 16980222125))) (node (node (lf 81605370651179753903570950) (lf 981891933633462330) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16308986037) (lf 9150512894450206359592) (lf 16308986037) (lf 16308986037)) (node (lf 1089990970819895490) (lf 1126008769299300422) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 66528440148023)) (node (node (lf 84022336846697872777953286) (lf 6198817661073102192664) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751533025091626) (lf 9371846809433940754486) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16711885001) (lf 91268860657676) (lf 16711885001) (lf 16711885001)) (lf 140204310388927)) (node (node (lf 86441664369572614550765582) (lf 9371846792941266337816) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105529) (lf 945844441561317384) (lf 2105529) (lf 2105529)) (node (lf 17114587351) (lf 9076870023447705403414) (lf 17114587351) (lf 17114587351)) (lf 3178789)))) (node (node (node (node (lf 872488965) (lf 3440941) (lf 872488965) (lf 872488965)) (node (lf 3020234789) (lf 7600770212876601507868) (lf 3020234789) (lf 3020234789)) (node (lf 127007486173319) (lf 1125988426924900364) (lf 127007486173319) (lf 127007486173319)) (node (lf 1777873) (lf 16509747226) (lf 1777873) (lf 1777873))) (node (node (lf 1812062219) (lf 3252619) (lf 1812062219) (lf 1812062219)) (node (lf 103915460010125) (lf 9297996769550045495326) (lf 103915460010125) (lf 103915460010125)) (node (lf 100948774286038799349235726) (lf 945847192018108454) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203773255855) (lf 111063962566726) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 26939175854089) (lf 7895909104260166680592) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685058213) (lf 8855274920576303972398) (lf 12685058213) (lf 12685058213)) (node (lf 48934106488855) (lf 76974940848136) (lf 48934106488855) (lf 48934106488855)) (lf 13872528070710259515480)) (node (node (lf 10330573028833030774792) (lf 7527028270378879615000) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12685058221) (lf 9372026955618059157562) (lf 12685058221) (lf 12685058221)) (node (lf 138003407855819) (lf 78068144357390) (lf 138003407855819) (lf 138003407855819)) (lf 3260675))) (node (node (node (lf 4764852231) (lf 3211591) (lf 4764852231) (lf 4764852231)) (node (lf 1324087979945549830) (lf 8855220867485170778140) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 14564270217) (lf 1071945231530573838) (lf 14564270217) (lf 14564270217)) (node (lf 1892551) (lf 108862657576996) (lf 1892551) (lf 1892551))) (node (node (lf 42334217805837) (lf 3375485) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015105872015) (lf 9150566932148176764958) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125265038) (lf 141301337702442) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007283) (lf 135255903092846) (lf 2007283) (lf 2007283))) (node (node (lf 7674638256168252850316) (lf 7379481334988652527632) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16577388695) (lf 9371873826633658515502) (lf 16577388695) (lf 16577388695)) (node (lf 135804116164807) (lf 7748380183268449107976) (lf 135804116164807) (lf 135804116164807)) (lf 140204713140411)) (node (node (lf 85231410240267290920763402) (lf 7600842268271616311320) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325111) (lf 9372026966613175435342) (lf 12819325111) (lf 12819325111)) (node (lf 6241755165) (lf 137448483930126) (lf 6241755165) (lf 6241755165)) (lf 3244303))) (node (node (node (lf 13745036271621) (lf 3195219) (lf 13745036271621) (lf 13745036271621)) (node (lf 89462576903014139050622984) (lf 9150566931048665137180) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 129207314768011) (lf 1318938) (lf 129207314768011) (lf 129207314768011)) (node (lf 136354878521512) (lf 9224317882944665042980) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 6346382602072256233604) (lf 878304192388087836) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7583703057) (lf 9371765736944066543656) (lf 7583703057) (lf 7583703057)) (node (lf 16174948553) (lf 16375881844) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028053) (lf 9224480031222948347974) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 116560313417880) (lf 7896134284241535614992) (lf 116560313417880) (lf 116560313417880)) (node (lf 12416622761) (lf 9371765743541136310324) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 78074720927756) (lf 8120901717) (lf 8120901717)) (lf 14020102025499227422780)) (node (node (lf 1302559) (lf 7896026202248525037592) (lf 1302559) (lf 1302559)) (node (lf 96718788214909369626001440) (lf 725156514947497992) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087583) (lf 111060741341206) (lf 6376087583) (lf 6376087583)) (lf 3195163))) (node (node (node (lf 92919001325701) (lf 3539297) (lf 92919001325701) (lf 92919001325701)) (node (lf 32438747504683) (lf 6862963501421172195358) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758980237) (lf 11006148641) (lf 13758980237) (lf 13758980237)) (node (lf 138554170245292) (lf 13556596778) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 113809185431687) (lf 1080981571400237142) (lf 113809185431687) (lf 113809185431687)) (node (lf 16241836212) (lf 9371927866530652176424) (lf 16241836212) (lf 16241836212)) (node (lf 64327672045651) (lf 1157555959674814538) (lf 64327672045651) (lf 64327672045651)) (lf 1684415537855774774)) (node (node (lf 87421443301511) (lf 6715326495137909162008) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548349) (lf 9372062982216054931510) (lf 1548349) (lf 1548349)) (node (lf 67626206978131) (lf 108861046964236) (lf 67626206978131) (lf 67626206978131)) (lf 9445881521099197104318)) (node (node (lf 999887088878010510) (lf 8043708241229526974488) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 9445588753034933305504) (lf 1157560353292206088) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 17114587295) (lf 909817289648668698) (lf 17114587295) (lf 17114587295)) (lf 3260711))))))
set_option maxRecDepth 524288 in
private def p32228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19b417f83171c953b967e28fa90d8a1b243658eeb0a4e3b927e2ce2d1916016428f8e4c9f87008402e801d1f713f0610883c303f93efe001800101f611247dec7bd116a21327ddc24704613ee66588e651d1238cc364831705fe3ede7a6815b065e12727dac62f0c96192402d801a9f673d943fd4faf909e218245dc87111753e8e192884090573be442647e99ece13ba3e9c6450c6d1dce2268fa5109a0dac3cc83030f9e0c8c0bb4607862e3d340ad82310aea0d940d3452187263eba24ec575034d0dde07d87fd064b227c3df42398472181c159c01f1af108e6030805f03c21f4c30381c7023e083c08b8239056a0acc077849d10560ddc00f8005000600047d2844d070a213442887990f421f3c45c817902ee0c943f48faf0f6a1cdc46587850bc61dca1bbc05f041e000c1bb844c8a3b148428e860a86ef007c00280030002213442887990f421f3c3f183769057018402f87d30afa162c2c78fa310553ea618b82fe9f4700647448e831d0e3e8636486690c8618da415c06100be1f4c0318117003a000c070846b1f4220ac41f8799109a11227d0ce891d0e39f474086c910db100429f84f8893b071c010801d093920ae000840c86ef07140bb838506ee1fa4466882a8fa70014000832d1f410ca63348636847301840f08003000221b4194806100be078411c832d0646181c0e38117004200740028001093a1254249858f047a1ffc3d087d302f2146473e8fa31d123a0c74386c51f513eae31d8fa98eea1c6a7d1c6450c923a72194c06103c2000c000832910db03ec296c7bf0f3a1ff411e449d893a037c7d580e0893b02b47d483171c6d0ca603081e1000a000c0008329070a3e8a210c40108410ca6303806103c2001400180011f46007c107811f00c2017c11c87e90f6a232c436882b064a0ca47d7832d000a00041bb8fb3093a126c11e87fb0ffe1e643d0885f11661f4c39b81790f0a0f7c41987ab0fd6075430185bb0a593ece11c8329065a00047d887371e7622ca7d8c7850bce1dca7d1cfa303893e563c287728fd31fa44188f949f5f1e1c2e083df03aa20cc46187ea9f5b1e2c3578f9f87be224c44a88369f2b3e547cf4fab854611fc71b4fa9815a38dc7d3c2a304653e960028003038a1f8c3d08851089922de461888e90df21842c8c89f116d147e292851f0b22182c43788cd10e53e8e79d87de9f4305dc3e987a10ffe08fa7cfc32506520f7a7cec6c50c6d3e6e7958f368c0f181c03082ab000600047cc82848c0f047c107801f00420e3c30381d50fde1ebc41082969f333cec408460783c2017c03082ab04720c94194838f0042007c107811f0c0e0f7c41987ab103a0a5a296c4ed0a593e5e41388290f561eb441987ed07be3e5630381d484730014000823902ee3e4e3ff8f91910e1f4a5dec7930f1e1e345e1868717793e2e15682b5185d3cb62c68f68902708d43c9878f0f1a186c30983fb07d2204c33486c90e9e3e2c35086a3058e12bc79685a29f1f21c44224f8d889a3cac1444f8b8c76204a7c4c0a105560a227c3c04702191ea63d488189f0b205c3d2c00d0f471e943d14f83889a3cac7854f819e3610327bfc7a910053df640184111ef71ea44234f79916a1ef27bbc54100ae065a7bac0450f261e4432c865b08560964206823d108a21c44004f738c7619627b8c02f00353dbe2778f6708213db631d86369ed71e4c3c6863b0d413da629184111de63d9e41f8f65916a217a427c89f109d204e3c7878d0cca204c364874e9ec73384790c6391909204e409861b0c263c842d18f6188063d563328cd98d9218da409cf2119b2199430d86131e42168c66e857d1eaa3184409863d0c7e1e746738ccd10c2148c7794f5f8092006a7aec87110c93d6e3c9878f1eb3113c33c4f57808a08fa7aac7930f1e19e433d847f051631846098099196a3d4e15682849ea300f415a82409e9f344c2488cf49e431994363859f0f1e1e3479087509e9b00bc0b14f4b8f261e4431286210c7e3d262208660916318fc25b47f791621fda7a3c7910f1e14443734f4588963d0e006884f1e83227c3cd4f3580e60502790c36b0afa1e4c3c78f21198231bc79a86789e7f04b402380ab021d3cf618b82329e773be411e4f3599fe02943c9878f08d63cdc42987a5102e3cce1438f23851619ea790cf2d0f261e3c33c846b0afa0dac1f4823507f60b24799879d0ffa210479a857d08d63c8440b87a510a63cdc31e863f1a060ab43c987910f1a33bc0228f23047a0964330842b081e1bdc79cc6f916b13cde054844a9e6b0dac799879d10821ff43128613197a18fc25b8cb9008a1244208840d085618f465c80450f261e443c68cc70cc2096411f86f90dee2f02799c813109e3c8462e8cbd014e112a778c0a91de13c960558f249e630c643744f2f9e521132796c4050c6d3cae40b8f2990e2214a793c0a708993c96029801a9e470ab477e8f21855a3bd414480a918d13c7e2488f1d889a104478dcf0710993c663c8878d0a7e1c4278bc28b05093c56027801a9e270c6c3744f11804a18cc787c0ab008e006a786cefb05113c2e05282889e13205c1444f07916a20fa782c89f10253c0e0228efc9e0309043ce87fc9dff3bd477ec2411df7204477cc8b50ff53bde24884109deb029415682889de705242774ef189221132777c0450481) (ReplayFast.packedGroup 6 0x3222539c3eb07c60d94795837d14e51fb60e288610fc3227c3f0428180ba017c0b28e2f03c2018c00e8021003e083c090806104720a044c189770fda0f947e2831704fa190432b831719093d3602c8440990b2644719837513020efc1e282f712fe265438986f51c911fb602e805f1c5e071c010851d062e0c4c396837d13020dd4719471f990a32041ff451d803a056a140c72d038e05942ed85550c2e18842ba85790af615bc3f6816315522a9c55583e10b761e2418b82810d9a141c43487ab10ea229c30585290e3d0a063b48e470da22ab211cc1e102ca017c03080e9003e008400e828104720f8c71681c71e9a0fcc1f5836106ca14741158d708a3b08c41534239803a0174010801f041e0484030805f00c608e414081651c5e078428e8fb89f8f199433f4fc5838e056a7e1c37b066a3efe36483028a3b071c0b285db0aaa15d42bc857b0ade058c53a8aa9154e2aac2dd87891f7e2a041c7851c9f7f08a46b84fbb8cae26427dcc9771ae209ac6bb4fb78cca19f2733c2e9073e08a415347ed838e05942ed8e670aaa15d42bc857b0ade2a045548aa715560e3c2dd87890a3b07543f587ed0f561eb443a886b0a3a1402775c38b1dd53ea610a85db0c420ffa7cbc6570dcd3d9636086369c5f03a410881fd1a0a06d47174f4d92ee0d7c0ad4f2b870a0d1c1b0836506b629bc5388eeb875a3e5c1834ee58c9a18da733c2150bb618842ba857902c629d4726c39f05d20ffa717c3e701d207fc1e6860f0be617f42ed89c501de27fa716c21103f9343633286369a0b0f9c07481ff07860f3430785fd0bb627ac07789b8991329cc1b2898098fb1fc41ef87b110712bce4d68c8d15e531ee6478c9107fd29b632086368ee70c74133823085332a24646897a85030a640e381e102ca017c010805d003a001400082810d8a1b2436587731cc6397c29381790f7b13bc7b287ce8ee70c5c0ad8f4d04620d9424e451f8fc6221c40a4281853208e40e381e100be03a4002800300021ef428f828101de1dca140c16500be018408b8021003a0014001800105020c8c0bb87cf0f321f7c408884d038a0dac1808c8906ae000c145839f050a38a463d8c7d066a07f453683fe8503018408b801d000a000c18182ff06d63f040e287e30f4220544288c89072e0dac0108003051629b41408e3d18f631f41bd830d07fd3226073846b08951ef6010851f0f7a02b47204a6d85c20ba453647bd8a3e071c08b8021003a1ef4070451f8532078402f8005000600047d4832302ee1f3c3cc87df038a0dac222c31706010a6611c81c702ca008402e801d0532162c22286c90d96397c73d83170462056c7a68267093b15d42ed44458532162c22280ef055206d42be8239038e07840b2805f01d2008402e801d093a005400c851f1c6632047158e43056213dc722850b0c8e095c19783350bb607f40ad82f31301147e0f081c7047206d422280ef0532059402f81170042017400e8005000600047d4832302ee1f3c3cc8811109a3ee428f8449051611ac0734607862e056a28fc003050d12760b281170042017400e80df01c20a2c2358fb900060a7e2248f2b050d0a6622282a90472071c0b2802100ba007414c862d0d920a7c0568e791a0a396424e851e853f1b2431a801b1c961b2473a862d053e0bd47dd429f9cea33a414f451f9cf2341414fc251062e099c14f4299888a06d411c81e1004200743038015003202b414c8f3d1c5a38dc72c82b11caa19a43238636893b0c5c7db429f82b612747a6429980be0084002800300020a2c644832302ee1f3c3cc88111a1a0a2c001829f05320a1c7338cbb197a0cbc28f4607838e045c010801d01c2181c3de4d0d850e38da3dec47f1c81181e0e38117003a037c14581b5047207840b2805f00420174002800300023ea419181770f9e1e6440882871f71147e19a83fe888b071c0b2802100ba007428f858b088a1b243658d0d0c0e397a222c1b50472071c0f0816500be008402e801d000a000c0008445064605dc3e7879910220a247dc44458a3e162c7728019002a06d42be8239038e07840b2805f022e03a4010805d003a0c0c17f8fc1088a039c2358fa91f720014001800105123efc4088485092a124c3cc87cf02f2146427c8e2f1cb6393c3238428888b018c02f80610042017400e800300020a2c0678e4d088a03ec3de879910220a047dc4e4d94ee2614551835f191b08542bc81a68bb708540d3451f9dca02b400a81b504720784010801d0bb6147c31686c91cf2396412b831704660bec14f8c8b87820df22edc05f004200140018001064605dc3e787991022176c64582891c6d322e00e8f3c8bb7000c14582811cce32ec71b8cbd065e0cd414f829907fd147e77280ad003200542da81b50472078402f8121041e0084002800300020bfc18b8e2d1c6e322c14488110f321ef43e780fb02f212142ed85190a3e3934326842899130c0c17f83971f5238b472c8c8d19120dec18683ff05c20ba41274ee58b6a06d411c81c703c2059402f8121041e045c010801d000a000c00080df05163f0c14088110f321ef43e780fb02f205dc1918ee50802100c20286351dd6162c2498ea09dd73ea47204ee58a32176c242857d00363bac772858b09263f1436486cb1cf601647694fc589f20bfc18b8e2f00b2393a775c4690c62)) (q (ReplayFast.packedGroup 6 0x25dc17b83e502ee141407180ad03b2055c4c489850b6e25e40b28005000600041ed8383072226040df8993078a0f043ef899505321e6407787cf130e05e42f18501131a17bc3a185a68493078402f805d0042007c1078121023e01840318239050207f400e896912ee0bdc1f083e502ee14144bc815713120eac109898311aa059407485d309b60774066801b190a3eb44c384170e7e08d41248247048a0a64228836b04fe0f4c14985fb103612fc3da8683104a0ada228c005000600044c081bf078a1f7c4ca87990f0a1f3c0bc85e31dd6136c25c84bf08a219543514fad8756260c10780ef05320f1c1e7897f132a195432b898f13221a141a58fac990b0174010801f041e048408f806100be018c0f08239050207f446a896902ee007417b83e10426174c0ee80cd003625dc1f2850512f2055c4c4898302ca03a4002800300020f6c1c18981037e0f141e087df132a0a643cc80ef0f9e261c0bc84170bc63214775c5ef131a16bc2804c8589b611fc25c450583c2260c46a816501d208a413e864f1ae2032c00d8059048a38fc14c80ef130e1354220860f0ad612e425f898b0cd6149429586371c861b0c72444718426174c06e81dc82ef0174010801f041e048408f806100be018c0f08239050207f44c1816505ee25f47e4829901de261c1f483e112d2084c4bb801d02ee25e41c48655131e3bac68281dd0b9e174c4c48823130905de17b83e103c2017c02e8021003e083c090811f00c2018c11c828103fa25a41098c85131205dc0ee85ad0b92174c2ea898d130a264c7e687870dba3f3c399875d118a231c3d687af10d62164282858b08e105de0f0805f03fa0174010801f041e048408f806100c608e41408c851312260c0b282f71f920a64077898709aa0fa44b48213000a000c00081d901ba26142db8fcd1f9e0dac7e8899507a61e1419181770f9e1e643ef81c10bba14044c5856b0bea18a2280c55709ce182c2808fd390ea21a646188689fa313541f483ab079617ec4bf86290a5215dc3c489909f9f0eac0028003000226040df83bf078a1f7c4bf89950f320d243c287cf07be05e441c85570bc621ee3d8887b0c153f261e08fc913013f362db82f7075607f402e8021003e083c090811f00c2017c03181e104720a040b28005000600041ed8381130206fc1df83c507821f7c4bf899505321e6407787cf02f2155c2f186f90c1621cc43a87b50f56232c42b876f08e23f2e2c78fa4990b0bdc1f483e103c2017c02e8021003e083c090811f00c2018c11c828103fa25a4109898312ee23540b280e9003a173c2b881dd0196006c642836b1f920a64077898709aa1cfc31482470bf60f4a7e4c3ab078e0f3c4bf89951f731e142944c8580ba008400f820f0242047c030805f00c6078411c828103fa260c2b882f702ca26041e0829901de261c26a841708810bde0f0805f00ba008400f820f0242047c030806304720a040fe8969190a0e84109898312ee23540b280e9003a055c4c48f2b12f2207c1ff82e3053203bc4c382f7104626142e98f4d03b9208e2db88229e9b033400d826f0e7f105c02d42f780ba017c031816500c225dc4b483a104260ffc171829905de263c01088d502ae3cac4bc8989000a000c0008383072226040df89930fbe17543cc87cf02f205dc28c831b062e0bdc3b484f50cca1d0c39f898d132a139c34386f91cb6397432186a2903f1e3c3c88993132216e41c886d10abe141c14b886b1156207a795c3a105d208a438f4c8583c2017c02e8021003e083c090811f00c2018c11c828103fa25a400e8c85074a075c1198d7090b715542b585770ae2262c4c88989069e1b5c2dc82ae90470a5c23a882310fa216a642c20f023e017c0f0823900ba008400f812100c2018c14081fd12fa32144b48213130625dc0b2801d07fe0ba417782e312f2263c14c83890f1603bc4c38eeb1a0a07742d685cf0baa26244c986dd052e1d844108895118d341610981d91a093bae3c58389003e008400280030002175c2f785fb0bea26344ca898b07761a1c77581770f9e1e643ef81bf04fe1cd41498771119a206a775c3490df238be1ef8f95106320c4466c8cd1195341626a86290ae20582642c021000a000c00087830f1a1e3c3c88995132626441c686d3069e0c2c41387ab10660f7c1d883b7037e05dc3ef8aad916a1f3a555c7830f1a1e3c3c88995132626441dd8aa9871a0d3c50dc6d3105107f602e8021003e083c090811f00c2017c03181e104720a040b280e9042207f40ff83c9079a0f4468283ab0c1e18442fe8a7315021e142948a1b13e22aa44cb80ef134127c64dd80ef13e12aa61f2805d062e09f43278f4d04ad2a9e37a86f914152a8e72f858b1cb114a61c0834907be14a41834a939186209a540c9cb01de2812539c9b701de276a50dc9b501de2742140c16501d208542ed85550c1e185c31085750af215ec2b781ff14ea2aa45538aab14361e240a68a930dae0d3c14082af0b6e16e45518aad07520ffc0ee83ab01ba2a041c4882986160f7c294c827118620ca157c7890a0e21a43d58875114e182c294872085030ba41718a8105320e24185882710521eac3d68833103e0f7c1578292847307840b2805f00c2047c10780e9003e008411c872d05020d1c1f183eb1c5a29cc4bb835f06b225f44bf8eeb06fa) (ReplayFast.packedGroup 6 0xffc15789e10b6e26dc4ec45d993fa0eec43f428185c605943ce85d909aa195c2eb83bb0501175e2fa84130bae20a6202854a8503084c14089df14161e2415b89ed07360f041ff878d0e2a283437a8c74850305d44f1830b05021e344f387150de631d2140c21307fe0f3c1e089e713aa1bcc14089e10f6717244bd430b869e1e241bf83a907be279441986d30f56209c18545d985c6084c1dd89db06921ecc32b8a010f120adc4f5839b07fe1e3c2ec8a028f670f3c1e08a051f7227aa3cec16511b627442eb873f93a605d44e683bb878e0eea2ebc4d50bea104c2a58551097e1b0c31e869b0c6d0e260758165041e232c4da84d50712155430b856b0aee15c44e189c713821e241a786d704720abc4e285b7137a113c24180dd046637ea1c4c4d501d607bc0f6820f0cae271c3c4834f0a52270c0ba88310bae0e243c789c90bb30e3450d438984260e2431445d78b92173c4e2823913810e262ad834f0f1217bc2fd89c513961bcc14089b90d3e0ba44d7838907be0f4c41a4281869e1e243d94249803a0174010801f0242047c030805f00c607fc0e7827302ee083c074897d04920aa41718fc9077625fc7dd81cf042607fc02f811f041e0084002800300021e241a782b70502260407d839b0f7e0ffc3ce878f0fa2264c0bc838d0da6156c0fe43bb85c60a6612182c685030d3c3c48213056e26041cd83ff0f1a1e3c3c989951326263c1db86f5071a1a1439f8fb08493059410788cb053225f455582130492183c30b885b13260ea468281dc8493084c4be8aab0cae26443c484d50a52262c14083bb049218a21ddc34f0f12175c2f785fb131a265437983bb0bb21a7c4c087b387021cd43d9469f84260e6c1df83fe8bb30eec1a7878905d20bbc4bc898f07121a1c717452989aa29ca140c97d04262aac32b89910f120d3c26a898b0ab60a044c486d7055e08e42d6897b13190a064c8897f13161bdc26a82130b9e18a42fd87de84e7059410785db191a05340a785550c1e185c2bd856f050203ac0f6869f05c614a42ec88f104e60d241a78b748bb30f1c12185d884e723c44b582730f122e8c0ba8b748a530e6c1e08fa884e714a4139838116ea1b5c414496b96de05d45c148f196ba05d45b2469f841e20945948b2b11e22c4c59786d7069e1e2415782390b6e2cb4592851d889e13ce27985a28503071c14041cf83fe05dc031805f00c2047c107801f0a3a0d1c0e7869f133a29d4517836106d207b45678aa515e11a7e1a3835f06ca0d9c4e7898312e22c9c4f941cf8a3a0fcc1f1834703fe05dc0b2805f00c2047c10780e9003e008402e801d151231f44bb896b01d607b40768997134226a40e7838b13320d5c1b1899b058e0b340ba86470d3e269412a856b0bea104c2a880150f9d26a63c4878b135619444d44c7d86c208c46fd4ba187d60f8c5b9c37d16c71b2417f4b2783da2a961c58789039d2a2628e817700422a0613b8dfa94f30f041ff4a778d7618da539c413088127de41f840e92f717bc31448cb92f6232a4f8c5ed0c5127a66088c1307fd275e309861507fd26fe2e58482936f17bc26a83e907ce17142278629087212e24bdc0ef01da0a62228c3cf07820f1c22848cb930e03ac4df488d90660f7a28ec51d02ee00842bac3171bf514762ba851c90ff05d44ed483192fe03ac4db457582ee0594010805d003a176c2ba8dfb062e058a279c4f309ea1b1c2d34825904a03bc0768a88904b2a940758b26904709f432082568f671dbc39fc83107bd0bde308860f080211020ffc2f70422059402f806101d21cfc1e681ff132e03bc3d989a083ff08440b280e90f6607fa40dc8cb0f6a223435741ff8e7e0f441e683c905ee05dc031805f14e627c454081ff0bf2195c55387df8e2a387a0ffc21102ca03a40ff47cf8e2a3ed438986350d86006c20c854a8f6717f40ff445188a227da3a1c21103fd1d06200841700351cfe0b280e91c591c6613783448e2b1c5431687188bb30d142e9c6c5060114163c28789142114063d9887e88a31e141edc9d7139e0adc4f442f782ca03a402e82f707c638b21e9c723075b1eb4454432b8c161fac461887485ef08440b285db0c1e07fa139cba116c62dcc3c48528847316bc11c41cf98fa073a124c5ad0b92173c4c68989047317642804177841e048408f806100be018c0f0823902ee03a40b283e31c5a09244bb836713220004002800300420d7c4be835912fe1e2415b81bf0fbe1e643e781790ab61464644898311aa25a41fb83eb068e09cc0fe86cd0dae1b4c4c489930b9e15c43b487410e8613e428b42b7875a14a2139c20f0242047c030805f00c6078411c817701d205941f18e2d049225dc1af897d130625a41fa83eb00ba00741c4838d12f2264c2ea81dd019623541f983e301d2006c149897b01de261c139873e85270914163424987d60d1c0108005000600041b0836506b60da450a8a7114de29f40a78a790dae157c0fe8389070229ac0df84710fbe29dc3cc85b70f9e0abc0bc41fd8f120c2c41387ab1066229c1ef832b0e4105de0bb82f707ca0f840f0805f00ba008400f820f0242047c030806304720a040fe8969042625dc00e8157131214144bc8249130a208c1c88293132617540ee4293822e092400e805d0042007c02f8063041e048408f806103c208e414081fd12d2))) (q (q (ReplayFast.packedGroup 6 0xd3c4f3814d16bd1aa61c985c10e4a1d8445386a7918623022f3c62507fa0fec2f3464f9e96196a2f3c0d902851766368855f0b721c942818869114d175e2eb87910f26196c316878d0f222dfc3c78b811e8e1b3c67045d78bae1af47a345d78f1a1e445bf82590f1e15545c088f50d9618dc181836b0d9e190431e863f194e34646798813008a346c11f87fb0ffe1e643d088b311421cec37f857d0a3213e22bcc64f0c6d15d63c9878f0c4a186c1fd83f1054e120c34045558cca18c428ec3f107d21472294c1b50e6631e228ec37d0605141601582a31e7913ce354862b0d4d114630d83fd07e2077220ac1d10fe21ec4464876087b7028c22443d399f2124468b43b38f261e3c3318678875713bc1c4c00d10c6221c3cf43498c861a821a3c64502ed0c2e7828860856f200c157cf7b081d0a661fd83e900b2014c163428187f60fa402a804f058d09ce2a081768493015c0bb42478b1213b211cc78d0bf618a2115c5c903b907fe1e1820283fb0ecc1a483de83df0ba4114827c839f073c1c38383146d073e519839114a505de200842882eb136c220411786560752030c3e90c26080a02fc06300be018408f8121041e03a4010805d003a05dc0ff81cf022e0d1c1fb81ef150225dc4ce80eb01da265c4d089a909aa07f44d182810aaa185c2b58577134a26ac0ba82391336269c1ab89990dae0abc2db899f089e120c06e822a83fb13541fb82130b9e15c431485f5134a05d44cd83f307c60cbc16341ef841e0d841b2835b06d207f40f780ed048e2b3c56a8af10f120adc5d08ae0848f0da41ad836506c20fdc1a38579029e091c26a824904e614a45698afd15f22bec3c4855f0dae16bc1bf427382ea2b6c5668ad915ba16bc2af86d7055d091e57b8ad115ae1e2415b8ba115c507f61b4835b06ca0d845378a7114fa1e2415b8ba11911045e0e781ff02ee0594031805f00c2047c090820f022e03a4010805d003a07f41238977133a03ac0f681ef01da265c4d0827305321e0c3c7879115e626ac0ab83ab13450a661d088d7042626a40ab89a30502183c30b856b134a05d411c899b134e0f1c1ff82e1042613cc0ee845b089e038a139c165133209cc3c1878f0f222bcc55489aa84e726644ce84d511ae084c0b289a904e6268c14085550c1e15ac2bb89a5135605d411c834f0dae266c4d382af078e16e42db89ad133e0ea422783ff097212f420a869b057618dc36283448503268c26a82490a52269c11c89a484e726742b8899d09aa084c2e786290bea26940ba899b078e09cc1ff82e1045509ce1d2822b845637ea123c165041e176c646814d029e155430786170af615bc53a88ed159e2bac5788aed01da1b5c3c4834f04722ba41578aef0b6e147457341fd839e07fc0bb806300be018408f8121041e03a400f802100ba09cc0fe898301d607b44dd857505c6084c4e78451048e0ffc3c1878f0f2227d455489f2848f1144171839b075227d43c3829907b507f600e805d0042007c090811f00c2017c03181ff039e09cc109817702ca07f41d082810616183c30b86210ad615dc2b8824705c60ffc1e783c70e2a0e244ef8a0d154e387a1c4c3cf078e1c541e9424781d6059410780e9119623644e189c7138205d43c488310472091c4e2430b81da07bc0f68165041e03a418583890f061e3c3c881570a0a175c5008a0313f60eae2af83aa8a0b0eec3c8878d0e2a14144ef8a0d154e31d2282c7910f1a0f4e0ba89e713c61bcc70f438985c60e84109816507fe0f3c1e083c70cae14142ec85d7140a27ac4ed8a010dea0d2c0ab89fb0abe0e244ff85c90bda18a426d89f90b6e182c1e988768bb30e8410982e307fe0f3c1e083c70cae14142ec84d50492055c2f389df141628344f68a071412157c55383888bcf05d44ee823913c10c2e0f780eb02ca083c46585291386055c4e0855706161e0c3c787911392271c1d5c6d10b720dfe3058fd30a0d0c2e26a8249138a08e43c48657138d0a061d08213041e03a41bf82e3077625fc14086210ad615dc1ff898b13220f3c37b87de85030eec4bf83ab130e175c4c5865713221bdc185828113150eae1dd897f07561e0c3c687910f2626544c8898f0bce0edc37a868510363e521d5c3bb12fe0b8c1d0821307fe0eac1e783c1132a26042f387b30cae264437a81571312157c3ce8389131a17244f843898f0a16bc39a860b07121dba3d9c3a104260b8c1ff83cf132a0eec4bf898b0df2195c3ef479d8bce1e1426d84df130a263c2db86850e7f182c7ca8389919a21ca1bfc8d5041e045c07488cb06fe183c30b86210ad615dc2b8898b132226243c48239131a1cfc1c48247848e116c27943899322262c46a897f0dee0e243ef473f91aa0e8410983ff1c9a084c0ee84f3015a3d34071438989aa0e8410981dd09e602b4227874101c612fc11487771c090dfe26a85291316195c4c8878902ae262411c898d04920fa440f8f2b12f1091e3a0801b048e016a185c78d0e2a31d2140c9910f121354124898d0472055c4c4424984261eca0fec01d00ba008400f8121023e018402f806303fe073c1398177041e03a412481ed03de03b41c482810aaa18842b585770ae21cfc2ec83bb05c6084c18589df1416281c1a487890dae0adc0fe89ed06fe29e2185c2e3042605d44f189dd0f120d3c18586d70472) (ReplayFast.packedGroup 6 0x1e443c7878d0f061894310861b07f60fdc1f4897b0882196433084510c5618bc31d86410c7a236433c81ef043200bc15182c90bce120c46d890717aa2f1c4b28b6d16b2133410782df071a1ac444788930f561ebc413883703fa15541a28307069a28440a7818514ce266c00d49078c421894220863b0c82236c1f483fb05921e342b18907162a261665a8cdd055a3252483c783069e235a46dc3e907f60b243c8878d174e2d9c59886d31986329c1568d108fbf02bc028801a8f9306242ed47998726075236ec6d30f310b6616c86d1132d180e3c987910f1e1b9c318867a88a31e4c3c8878f0cb218ac33d42d98fbe16e427d87930f221e34312862117aa263c36e8a110ac2180c007815d02c2241c22880b308fe037406b8b0f12ca0b643e4804711b6110431586588f931e443c687830c4a184c1fe806109722b1c5e085e901da182c09387c910f1236e3c9878f07ee011c02888db03de19ea36bc62507fa0fec36b49078f1a1e443c98bd50c4a0ff41fd84c509a226145e0896508fe1b5e07f813e8c07180c013890709f6186c1fe83f103ba0572301c78d0f2228443c987df09f61e3c31286210c360ff41fd844111b62e9c48384830286199c4b280690c0619ec46c8bfb0dae2622483c7910f1a241c3ef802b1326033400d499389f6057236ec98f0f221e3448387df0b72189430d83fd1326299c1c989970dba2db40a8899900362654563899b090626760558060932b1e443c686250c360ff41fd899d00ba267c241899508a602bc6118bc1027e03b44b2499f8f1a1e443c98bd50166033c06481d5161e25943f782d909a204ac3e4c7af0f9126763c687910f262f543c186250c42186c3098441174e1574266899b090602cc0558117097217a45e0499b932a31824ccc7910f1a299c3c98bd50f06189431083fb07ee0fc41f4817f158e26642208fa9174e061c2ae84cd1796179408b80b30c4a186c24187910f1a05fc563899b1782113c5e981af18c1266e3c8878d0c4a18841fe83fb07ee0fc41f489990882050c7d48ba712ca061c02780ed1796102461b49998f221e4c4c8c077132105fe30983fd07d205fc1004997919633824cac7910f1a0ff422b80af17a601840d78ac693271e443c6896b029a2db436e8ce0932301d4330498f8f221e34105820d14ce28444b5814d17ba262636e8b6c930f18ec35149858f1a1e443c98bd50c4a184c26284d11782259407f84b88fbf25e43c787930d0213ec3c8878d0cf218ac3198ce10da21b745b687930f221894310865b0cb2399c22080250fbe01e40ae80cb0035260e0cf886903a9226e45a889a92ff06840ca497d818e006a4bdc6210c4a11043c987910f1e198432c88d90c5a3cc2465c7910f1e232a4bcc31b10e525de31886e692e3050c4b1496b8f221e3c0a7814d0ddd25763c8878f0f1a2f6437b8bcc929b182c39283ad10ed23d6007832102b601d4118464f8c9e21ca43fc3fb07ee0fc41f4804b00aa3ea2327c32110fe193c02c88f191b2236e3c987910c4218947a4464f8f261e441fd83f704fa193a43fc7930f221e3c43f88db0cb123b63c987910cc121fe3c987910f1e01e443f48db8c5619e240ec7930f221e3c301865902ae207246cc7930f22189431083fb07ee09f422086410cb1235e369838d06121c9441388c3114d23563c987910c8209d432d48cb8d7e3c4a45bc07b00fa198240ec62d0dd10a5e16c8391052e1ac445b881c91670f7c41a87ad11521c92448c783114e1c92418c62507fa0fec0428142903f1e4c3c8864104d6196a40dc81f10621e3c3c986810f22206c114887f8cf218ac32d481f9062207c3c7878d0f222ecc5da8b6910e61b4c40d83b3046209ac6888cc30f1a0fec1f482c9194e0ab459a481b8f1e1e4c40d868090e71e4c3c8878f0dd218c433c48698fd6230c3eb48318f221e345d9878f176a21a4369883116d121a63c787930d0202cc3c68bb10f06189430983fb07d219e41d986650cce21a452c80d512ba083c16f84d10d62225c3d887cb024e03a416684bd166a03bc5d548698f1a1e3c5da87830c36184c1f883e9041617041c9876111921ec43f881d306fa169c5c481b5175d216e3d7889290631e343c78bb50f222ecc3688bad0f26055c52c83930b821e0c10580b303aa1fc43d888c90ebe19e4333872d0f1a1e3c5da861b0c260fc41f4837d0b4e2e243998bae903f1e3c3c98681005600bc40dc3fb07e20a9a3efc7930f22196c04386588f6701c400d46d78f261e4411486608c071e4c3c8878f0dce18b432c45d78abe1c922aac5550f1a1e445bf879316fa1e3c5c087830c42186c309867b0cf2175c36b86030c12156c2af856716f62de44f385170d9a053c0aa8a470dd20e4c35c87610a9a23040d087ab0bce223c4a682df0d611b5e2eb878f0f1a1e445bf8b810c42186c36b86cd0da2145c5bc479d8b1e33ea36bc78d0f222dfc3c98b7d0f1e2e043c1862507fa0fec36b8a47041617041c986a90ec20f741a983551182232456f89e70f561ec444787f10d62075426684d101662ddc4a6808702851b5e3c9878f0aaa19e433d878d0f222dfc5be87830dae1c9445388a9115e1eac3d687b1118222443ee879d13ce08340cf805d0bce25343d0c2df09a21ac23cec78f0f1a2e043c1814f029a2de45af85b90f330e343b046d786aa)) (q (ReplayFast.packedGroup 6 0x60c0c48ac50aaa0ed41ef81f705b6047c580808717c1045e3c687930f222f541a7878f17ae1b4c44840d5869e082c2b3819a819b1e4c3c680cd0f1e045c01580d5120a006c7e2821a82af1e443c6864b067a1b143894117805603543c687910f262f540668a0f06aa241418d801b015a055c08b8bc482af1e3c3c6879317ae1e445ea87830c36184c36885d918e23404272858b0b462f4208bc7910f2607f4320865911aa045c3c6862507f60ff401580d5120a0c6c00d80ab0282258c1c682d9158a2f540668a0f06aa159c10680b30f1e2f5c3c186210c36055c28b8a6507261e643f587ab0fae066c0b68bc9082613c45df8bd1098e074a08bc78d0f2618941fd83fd00560354482831b003602ac0a08963015a0e3416c8ac50f222f540668a0f0ace0834059878f17ae1e0c309811709722efc2f480ed0c16310c43a86d10f5606145e243b9912a20221c8c20d13050e363c7878d0f262f5c2e085b914ca055c5e242d9852603543c68793120a0b4e015801a85270ff44ce41fd8f1a1e4c14980d5120a006c3c9878f0f1a0ff41fd83e9015607f4163806116aa2b1407589630192031c34042938f261e44312862107f60fdc016802504fa23b4220825f8c7e196a0fec78f0f1a1e4c5eb861b0c260fc41f480ab015a30ac409837d0b4e31240f8cb9f0e662f420f7c6630d4101ce33186a280e31e443c9862507fa0fec0a0807300e219820f6c7930f223dca0bfc3fb07d20a4a092c2db00ce1e343c8879317aa0d542b3820d0f061f6440388a9033a059409282610e4608d43788186824b005400787930f1a184c1fe83e90e82014c5df8be5040a03b456240dd8c76196a06ac78d0f221e4c5ea80cd141e0d542b380b30f1e2f5c1fb83f101ba0f641c9838d072229945b58b0d08e2035440d8963099607c402e8067160207bc114805911b103763c687910f262f540668a0f06aa159c059878f17ae1e0c1fe81250c0a17042dc85bd14ca2f1440d815701ba035c5b58b0d12c61b4c16b817f00c22b140f6872483e308340cf812b0fb222ac3e341ed841a22a445787ad0f621f1c41a87dd024e0f7c0f6819a82ff1e3c3c6879317ae1e445ea815716d61b4c507862100a6011c0ba8ba5103a01a45fd41258f1a1e443c98bd5019a283c1aa85670f0604940bf805300a207f439187250de21b340c381f083fb1e343c8879317aa033450783550ace0834059878f17ae1e0c310861307fa0fa445388af0f561ec43f587dd0f32066c5328201158a05b45e4854b09ca176446b8bc502ae2daa0c3c7930f1a188430983f707d215441a28bc902de15520bfc1250f1a1e4c0668a0f0c42184c1fe83e9040a2b140bf82d302da2f2412f85510de21e343c8879317aa033450783550ace0834059878f17ae1e0c0fe82d900ba061c5e242d38f1a1e443c98bd5019a283c1aa8567041a1e3c5eb87830c36184c627819b03e21f5c36687ab11821d7439685a71896163c5e8417f824a11fc0bf4187833e1ebc3eb86d3030d097e3c9878d0c4a0ff41fd841d009a10645df8141174a258c03480ed17c905fe3c687930c260fa41fe8205158a00540668a0f120a1e4432781f102da2f2412f846308ca05fc31584190cb1097e00a878d0f2624143128613083a05fc25f866b08cd07c63c687910f262f540668a0f06aa159c10680b30f1e2f5c628819b0da21b4c3eb8bc5030f2dac3d5818582ae1fac3cc8a6482ff1e343c9861307d20ff41028ac50f1e2f5c3c88bd50c42152c2788bc50da231c462181e118a104963c687910f262f540668a0f06aa159c10687830c4a188430983fd07f60594024804f00ae066c0a087d912c61eb441a887700c22b1408b860b0bd217945df8bc9097e06342aa83b507be11041698b550d3a196208bc78d0f2618941fd83fd0282258c31084cf08822e92066c0b30f1e1e343c98bd70f222f543c1862507fa0fec0f880cd02fe01240c28187009e097c56285550e2a2f240a08a6504120d2c1da855b0bca1bdc4b185c10726148408b812517fd0336059802b0f261e343c78bd7120a1e0c00d80cd14ca082c2e083930f321fc43d888c90ec20cae3c7878d0f262f5c3c88bd50da21b4c5e2815516d50b561588ca484bf1e3c3c6879317ae1e445ea814f12d62f14368825e83e30fec1fb83f107d207c47d4425f8f1a1e443c98bd5030a061c2aa871517921bdc68c40cd8f1e1e4c06641f1804a1e4c3c689050f2207c44c8801a83e30ff43c7878d0f26184c1f480ab040a2b140f8821b94ca033606680cb0d0107c610480ab00ba02cc3c7878d0f262f5c3c88bd50f060fec1f485c107261e643f587ab100a20cc1958b0d03e22c041a982d507be0ee41da83af16aa15545cf82c7046a0bcc12f821b16d507c63c687910f262f540438081174a258c16b81f086571e3c3c6879317ae170410480b30f321fac3d587c5015601741fd83e9018e033c4b1881b099604ac1698b5507660b320f8c7930f1a1e3c5eb85c1099e1e0c2b1820b10ea182c2f28bc910661f141c9862107ee04ac093805d00d207c450783df0bb60d2c0c4855483a7082c0d785df0656074a413c7930f1a189430d83fd07f60fc42418457015e114c5e8813f03ba01845df896314ca2b1407681af18451ebe1aa8721033e22bc2f3c87d0fb90c1e64c8cb9055a33c20fec2d90f26) (ReplayFast.packedGroup 6 0x12fa20cc2df09a2049a20ac16d07bb15445e643d98f221e3431e871087af15440b743d586a60d54581808714250e3613e825e82a3054400d434f83ee1b9a1a5c6b90c7a18da195c541032105be3c7878d12ba05bc5e642d98d7218da157c4010c7e10a212fc7930f22097a0b7c16f18a5086e20086bb03fb18fc68641f782b2006a0c1c18314c629540dd8a288307060c55081af173507c6200863f0c6d074e03e814283a31afc18d8300835706ec63c41878f1e1e3430d86130b4e168c33286c70ea106167cf86b0830706d40d68ac2823f1e3408f8a4282d732b462c8c9102a70dd414341258f261e3432286a0823f1e3c3c68b5b16a214a4591411b836a31e206ac375164503363c6879307fa033430d83f101aa077453240d5819a1e3c3c6879317ae1e445ea862507fa0fec1fb83f107d203540b2811f02863ea44b18a0f0236206c05c8be100ce2c044bc8c1d0da62dac091ce670d01046e3c687910f262f5431280cd02361e3c5eb81230da226fc5e241238f1a1e443c98bd507f60fa41f883f701aa059408f8fa9141e0d542b3878f17ae1e0c354411f8f1a1e4c02e8125178a054c507878f17ae17041c9811f0f222f542b3812282a7047c3c7878d0f262f5c1c985c104161e0c0a9411f823603540b287930f1a186c30983fd07d2080456281ad035e2e7c5e885a70b461d343a5811f141e0cac7a38ce0824b046c06a81650f1e1e343c98bd7072617043c88bd50f06186c30983fd07d21b442af816b04022b140d78bd10b4e168c39684e50eba23143d6812482d71e343c8879317aa1e3c5eb86d10726170410587830829048e1058355033e21a40e8411d854e19ea08dc0d502ca03343c9878d0c260ff41f48201158a046c5e881af0bbe302c08e8a0f0f1a1e443c98bd506aa159c3c78bd70726170410580cd0f0618941fe83fb03a21fac3d587d710ea067c305805d024625c208ec78d0f260fa430980d502ca0ff41008ac5035e0cac4658c7082371e3c3c6879317ae0e4c2e0820b0f06046c08e8a0f02a70cac20a411d82361e343c983e90c2603540b283fd04022b143c78bd70f222f54310861b02da05ac5e48555023a054c5e284f10b4a1534336870d0ea1054e3c8878f09f6054a08ec78d0f261e445ea811b0f1e2f5c08e811f178a054e3688c7106361bba092c86b0a05046e3c6879307d2184c06a816507fa080456283f1035a2e7c08d8bc5024a1cb41be411b8f1a1e4c1f4861301aa05941fe8201158a06b45cf811d023e283c0f0832b02a6046c057845712f2310a08dc78d0f260fa430980d502ca0ff41008ac5035a2e7c08e89050236006a08fc78d0f260fa430980d502ca0ff41008ac5120a18840b6816b17921554278811f0a9904963c7878d0f262f5c1c985c10f222f543c186d10abe1d7446281218f5a21ac283411d87e20fa4336837c82371e343c983e90c2603540b283fd04022b140f080cd120a0fec1fb83f10242047440d84650dae258c05c8c05008e01447d48be104fa046c507411d88861e4c3c6844f023a2efa090c0d503c205940e3862107ee048409285db065623d46214125801e071c303412182ca1e4c3c6890507f60fdc1f883e9008e014c0288fa9141e05b40b581871792155408fc63d0e1a18da08ec0310f1a1e4c1f4861301aa05941fe8201158a06b45cf81ab028a07940f080cd0c4a0fec1fb83f1023a22fc46088c50f6a1eac3d6885d10ea047c023805102863ea413e8963141e2c0409288ec823f1e3c3c6879317ae170410580cd0f222f543c1862507fa0fec09f8c05184e258c01184c7001a182c24f87a70ab6158c157411d8f1a1e4c1f4861301aa05941fe8201158a03543c7878d0f262f5c1c985c10f222f543c186dd0ec22dac179832b0aaa05ac50740d58f1a1e4c06683fb07e2047c06a82a7161903563c7878d0f262f5c2e0820b01aa1eac3f587830f222f5446086dd16d60e4c3b087990da22f140ac80cd120a18941fe83fb051602dc4b1813f0286011c08e801a823f1e4c3c6878f17ae1e445ea80d50f5623042e087830dba0c5c5b5411d8f1e1e343c98bd7072617043c1861b0c260fc41f480af0cf61d7c33285a706fa07c208dc0671601045e10581d481ab1e343c9820b0f222f543eb80d5141e159c1aa819a81ab1e343c980d516d6045c195831b18a1045e066878d0f221e4c31283fd07f6045c4b181430102020c33041178f1a1e443c98bd5022e2f242ad88750fe61e3c5eb85c1041603343c1811b07aa0d2c2aa818103422b142f2860b03ee048408e8be08237229c3c6879301aa2dac3c88bd5022e2f242ad811b10661e3c5eb839304161e0c1ef832b0e421bdc2aa8181158a0ebc1798b9e82370f743c687910f262f543c1832b0e49045e3c6879301aa2dac453879117aa1e0c0c4855506960cac0aa85d71789035641987f30fae1e3c3c6879317ae0e4c10580cd0f222f543c1862507fa0fec369834f01aa283c08b86010ab6157c2b18bc9178a2e940c2818303122b142aa83b507be07dc074813f12c6046c08f4185819a1e4c3c6890507f60fdc1f883e91f5231440a9897900ee209c00d411b8f261e3431083f707ae0b6c08d8b0103ee021c56281830bb5047e3c687930f222f5408b8563174a156c5e486010fae0354507834f10661fcc3c78bd70726082c0668783180e)))) (q (q (q (ReplayFast.packedGroup 6 0x19ea1ebcb090e622c2a167c41d01560b3c40983d6859f10740558c230c76110c65a861b0c260fc41f4837d0b4e312416783750b1e2e2a20ec28b196a0254316862b0f261e3c3c6867908d610743a8874f06d615f4214cf9b050d10761f883e906fa0fec153862d0889105e221861b0c26169c79b844907ba046e08d84158d161a24066411b8f26047c3428b1f147e1cd408d43dd98de163c68b43d998de0dd468b43d78c8230aa1eac64119390e464a0895901e624b21c6c1830c961db468142cf8f1a0fec1f48c4118463124248858f186e193432482cf188e1db4066868916a10d4e3c9878d15722ad43438a8a85bb317465e878d0c36184c66485a70b1e1db45dd4293829213b2141c62b0c4a184c04986450971098632682c884bf20944aa4245828a078401d81ed81f600347a087be81271e4c3c683fb07d213cc3508647058d0206007879316a61e3c5ab878d16b21e0c1fe86250c360fec1f8802b004e07740a18a41128e0e4c2e080931126225446387ef0ebe02043978b33169a120c2278b3b09e6043c3428061188203b454740938f262d4c3c187a08123024c007809083ab1a3c2248f291111069e2f88780833f2c6479c8b44833b3bec141417f866e0c0c1e1818e82df138c178814082af136c2e28628824b1e2c357411d8dca17343b440d98cc61aaa064c6510ca60232063c04f0215021601782308103083c05c85bf03a901e635e84050a2213da038c0710f1e1e34312862107f60fa4040804700a6014422081ed00f10206040802b00e202ac06340818102009c30d8625010a120c03880af0102011c063c78f0f1a242400d40858f1e02043c983fb07e21a0415386790c5609e43c887930cb502063c6878f01020fec3c983f107d21a0415383b3103e01e2040c62507f60ff40a180710f1e1e4c30d83f107d2120c05786670102014c255810f024a0b2440f811c81031e343c7862507f61e443c9862107d211044788659103e18ec03cc2c9130a2d6a03bc2b7047d01d6324807880e301d40388c27119618e4621407187fa184c1f4820300ea01dc040843b07ee0fec1c6878f0f1a2b2404080770c4a0fec1fe843b0282259c0768bc308260fdc3108085034e01c40cb80eb16b6090c12f40858f1a1e3c31283fb07fa01dc040843b0282259c03a86210c260fdc1f48a13010a2fc40338b0304fa055c06382050a9a2b240b780eb1702090c5ad40c780ea0fdc1fd8077010210ec3c6878f142618941fe814112ce2fc40338b0304fa01c430983e90676080c0c740858f1e1e34509807707fa01c430983e9010a15041018190810b1e343c7862507f60ff403b8081087605044b3861307ee0fa41028ac901d603b45ad8bc308262f34063816d02de2f9c5c08067068a090c58140759866207c038878f0f1a2424017801b019218941fd83fd010a05044b383e90232304c1498075159103260428bf0818f1b0c1ec408580ee10ec040c0770f261e4431f865880f31b0c78c40778f1a1e3c31283fb07fa01dc0a089670f261e44310844111e2207c06340778f1e1e343c88bd900ee0f5403b8081010a1e343c780c912ce083c02e80d910fa05fc44c883d101a1f743c88bd900f22c0c0438a130ace067a0bfc0cd0f061ac203cc2590f261e44130823501ba01e206cc78d0f1e03244b38077010a020402e879117b203343c1880b112e1abc3418079046a09d4581835304c1032603b80710f1e1e3448483fd0c4a0fec03e813f019203644be8b1081b31e3c3c9828b0d0103263c7878d1212032400d40d78b760e42042c05d0f1e1e343c88bd9019a0ff431283fb0c12181426884c912ce2ed409f80850106036406b80b31606284c5888a6906a60e3c1c84081819a1e3c3c682dd05be2c0c042896680ef1e343c7807714261e443c9866104ea02044b380c79ee601e6312861307f60fa403c40778f1e1e3403889090332009c045801b0c4a0fec1fe813f018e114203ac0eb058e2d6a038c78f0f1a184c1f483fd02fe01241028ac90412012c026805d019a1e4403b8ba9099a1e4c3c1862507f601c4330896700ea0b7c509819d0d5e1a0c03cc4bf059e01e20cec78f0f1a1e445ec83550ac6033426687830c42184c4498897112a21f445687db10961c8c0ce84310de214ac1ee417f8f1e1e3403b8ba907fa1894310861307f60fdc1f4814112ce05fc02c8057034e08145098ac900d22f9407581ed059e2d6a0bfc78d0f1e18941fd83fd0282259c03b87930f22184c1f4866103da12fc03c8245059d01e63c7878d178603345ad8689098901de0bf8417050205fc20e8683082e03343c6878f0852259c26882df041e1e445ec878307fa188430983e900ba012403c8077040a2c0c5098ac906a6159c3578893112a22b43ed8723033a1bc420a42818c4a1884220417f8f1a1e3c214896717860f5c0bf8281098b1e3c3c68bc30f262d6c27980ef188105fe3c7878d178613141eb842912ce1e4c1fe86210c260fdc1f481a7040a284c56480ed17ca310403384f302fe2c0a262c3d7019a13143c6878f0852259c16f820f0f060ff430983e900ba01241028ac901da1abc09484c7912e127e43e87ca88530ff431283fb1e690f5e00780150f1e1e3406687910c42184c1fd83e90d061a245ad82cf10fe092c02a804b00b2284c5c087cf07ad10763128613082e) (ReplayFast.packedGroup 6 0xb5464846059932148c6504601997e148c65c45e98822179678388108bb3125424d8cee8baf33c42918d088b7f124c67f45bb8b761e7463645bb8b1a162463440cd8f261e3c0668bcf0e622e5228ec51d0821158e44f88828abf3d0c226455b8b163da22aac76d0e7514a6053858f0899148600687a310010b3e02282ce8a3b2104281c76d023f227c44186908103020408f864107f60fa41fb83f1102631ea08fc63d023d13261488286823f190408f44c58676065a141c0a91f05074e29280430a0d047e040863f0c561e34316878f0ea21d3c2be863b023e0dac3c9881318b232ac64c80a503a632742cf8ca10292148c2778863110e205479941d389220a0a08fc813194902061fd83e9023e18ec0408c2f098a193416481d2898b18f43208cc11992331c3b68cb90f1a0fec1fb83f107d20b2463d80450a3a140c19184c90a4232fc29184c48a4318bc31683f107d213e4227837d0a41147604986210c2614642a8804f0a060c8c0c586ff022a228c24284528a0718b428e44c5819a2d2437f86891146114e7c7841088471cec43784ee860f010c295850683a7024c317862b07fa189430d861307f60fa4255805308d2119408781150b4a08042a0801b0846034c0e940818c82020206ac8190e7620bc45e40818c7a0fec1f4863b0592114c1f8837d023e1e34040863f0a420c1c2628ca518b2035465544c5890a18ac3c9878f0f1a131429483230aaa2c8c3b68f590a0515561ec83750eda319434880451e02220a262c62d18ea33d41ba80450989105e120835386460c0a183c3f107d20df4049862f0c5a1e34310861306a60c1c20b8ca518b21db41ba84c9089e2e6c2c68ca109f213dc18183010aa206340fb441786a612141f883e906fa024c317862d07ee0ab40228c6f1e5a34241818301068a013c20b81f709ed105e3158f5a81ab1db406a4081812618bc3c883f707d2345c6568d1d082e18fc67c80450a4212142948323068a090402788011006006c438882f108a222c20886910de60202294c62d06051486049862f0c5a18ac3c9879107fa18941fd83f707d211941818345009e043c00d80d3116e050a283c411099b003441f88b50f2d132631587930f1e19e2229c3f107d20df431d878d07f6312462082cd1846190431e83751856311c7c5876d1645107645a89f6882f345c1568cac87bb1db4348419f8f221e340cf83dd0dea1bcc58b43dd8f1a1e440cf85550dee2d221eac84d0d220f4e45a8880871b121422643539a260ab465542cf9efa090214fc51908210a0e31587930f1e19e433d846b051604120d5c7350e6601c208fc61b0c260fec1f883e906fa169c08f816b199232f462e858f0c763304141864d0c920b240d58cc68507330465e878f0f1a18943098cb9096e1244130c11b17761cc45dc416b8c36184c2d383f107d20df431d816b1a0e33fc1fd83e90c8218f416481ab1a0505ae31f816b0c76186c30985a707e20fa41be878d0c4a0fec25b82610236190431e82c91e9e2c74591876d07b909861f883e906fa0fec1ec83750c8218f41648c7503571db4081416b815218ec1f883e906fa18ac3c9878f07f619e433d846b08e20a2c142881710e2214c224841704c20f4a08fc61b0c26169c1f883e906fa047c6648cbd18ba163c31d8cc1082a06ac0b58b8a8357189430988b082d710543c68bbd0e622eea08fc2a907e20fa41be862b0f261e3c31d811f015219e433d846b08e20a2c20b885310e2205c14383d9055a19040b5411f8c36184c2d38d0718d233fc1ba82ad082a3274264811b8f1e1e345c58b8f0e5e2e32082c0a9053d024e316862b0f261e3c3c680930e9e0a0c0498813071a0f52081c78d00e22d443998b22812718ac3c9878f0cf6040c074862b0f261e3c049841d059d024e22983f107d20df41fe810301d201841fd8093059a32d43c7861b099a02b40ee81ab023e140c08d8353167a2ce40828b1a8a071e3c68b83d90a05046e08f879302361a145a541ab8126040c0d58cb4899b0fc41f4837d07f6040c0748093059a0e3465a8cff0162032c26644538c561e4c3c7861b0c26169c141c4570cf1024e08180e90c561e4c3c78283083a024a1c6c62b0f261e3c33d810301d2110c1418cb5012a18ac3c9878f051619e42358453071a0f6a229c10301d2110c1418495092618fc678438d90a621c440b828503570ac415586411949041639881aa8207040c1c68453015e132464e88130209132631286130c8e193425b410588a602bc05586250c360fc4081838d18d20ff40ee81050f1a184c1f4837d0b4e341c0c1863b19fe12dc3b686491a05114e081838d0c561e4c3c78c3b083b114c33c438d8c4a184c221863b11610b3e3128613050612f2081c2cf083a02bc264810310260f52081c0af19fe31a430d83f107fa02ac0ee8cb50f1a184c1fd83e906fa169c68384cd0592040c1c644cd98d2341c1ba861b0c26169c3c784cd0eda340c3258c9d055a140e58e872f164113363c680cd023e1a245c744c998d232d431687930f1a0fc41f486470c8a13cc64e8cef0552204c022837d1a0e0dd4262cf0b1022114645a83030ff610c61918240883b0b3c3158093188230ec61183fd00c2186c1f880ad03ba18b431587930f1e1e341f4867908ae1d3c624837d03061db431e8c46859f18ac3c9878f059e)) (q (ReplayFast.packedGroup 6 0x1192465c04b04a5232604d8284918b199c03087930f221e3c312862107f60fc432c867b0cf2196c220847f04f20a9a039c0610f261e3403948c38cce11921d0c1dd07420582460c39b03b922ee2e185a6917302bc00d44458d92111245bc05904ad22d616582cd00b20b8c12a48b1879a080a455c5710ad21082454cc31186618a2450c037008234aa44fc42b0cb9225618082ff06d60c8c77f4893822a0434448c2e50285221e2488448910717ec25b48819f0a0a1a43fc6691ed921f6130879b038121e6100811490ef0e7c17083fe90eb19142124871983630641ff486f98da31ac1ff486b9f0a0a12434c6010ffd2176320885c875b0eb43924865808208fa405c1470a4e0cb4405486389ae109242ec26b04a5216618c82fe90af09e421d865c90a70ab41588e2b00a2369a403c80710a9212e3d4888a908b18fc212483f8922024a073c54104e6109c26a8427104e10e42cd40e581ce0044072483d8d8e13dc27a852f0b3520ee0a2878090731d4c3a883cb034d19861218660906f0d743954835894a10d421248339e0a0a1a417c50f09ed20b62be8519104d166e2ca859b0c51209e36384f88f831f042774821889a3ebc276481d8042353240dc6410576206613782528f8b162c3e2481382d6205a406c38909d5202e020817c90130cb40208240900f1ea4142480586aa1402401c2b105091fee155803d04811fd677e82848fe3011420747eb8cba19641b387e78ada1caa3f2c1a10fc7009c04747dd804234f23edcf0505090d4e1b583528fb31b2433487b988021f4a37ec2ab05090ede37e86fb0f0a0edc3dc87708faf00cc3d247d590aa11223e7c57b02c11f36021840e8f97146424281768f8f162c2128427090a14643e2c44d1f5e1ed23e1c58b0f6a1f067d78f368f7f0b0c1294799890a1092060c0330232007c304879901811eee364833b06051ee643d88ce883b10743bf46a9807e1aa23dbc76b0df51ed62c58ef28d53124c20846858f0e1aa22b0c6830d09024e021809281af158406b42978f0e0a5a3d8c35f1c991c963c487248edf1e143b747718f0a1dc23adc7870eb504ae107812a824f083c093419b841a066a3b0c7870ec11d663c387588f5f21f43fa4781905e1e023d6c82f0fcd1eae41787d48f4f21c43f247a390e21eea3d0c89510b11e7e44a88208297230c0a5479d9186215a1cac88707291e6e44387e28f33227c3dc4797916a1eda305c8770c151e5643a860a87bf20e41ef4783906e0f7a1cac82d0729052e3e6814a801b1e5400647818f4e00323bfc797001907ce10481f283eb08240fa4129841e04a20d3c78d034d04763c7811c8833083c20c477d8f161e82139c05704e505d62b881748457084c11541ff842207fa3bdc4db137d1dce01787728287085c0a1413d842e04f20a0c217028104fe10b813e83bb084c0ee446588061192102c21104090806108820089eb101427a44278802109a212c401084913de20284f689f3101427c446188061182234c40308d1118e201846288cf100c23347798f1a1e02395c7910e55080e10882028ed31e343bf475f8f1a1df23aec78d0ef51d2e3c687788e831e3c3b4416f842e05ba238c3a508e11c8e024897e8a030f7c305850110751c861ef883d10751c5632284b50e1b014c0bb44bb815604b407140078a46162425d800700121bde22684c19f5e13ba25dc5230b1212ec0058f6e8977148c2c48f1c85a3130430884ba85970b2c1f282d0848b027c12246f383c22a2a377c2430cb501de02280768dbb13443058879112a224c3d046d780c21e4c3c886250c42196446a84408da71db467346d18d8e18da262c05509891ac601f8f1c8d5f1cec45d88528d0b067c2488c3a8c9f00fc24d8f6e84c31e7c006411b823606ac3c7878d04c1175e08c80f889d301847ba43fd8b1a13ba1ecc3230a320b3a16ec82f0f8505ae43887c081e3009c7af40938a561042040c58d1de50186320863f010218ec16a86130c4a03a425f83fb07d20b1c316878f0f1a0fc40b5809306fa18f4181832300c22cfc59e8b1b05ba1cc468e406181020b54274803d04821fec45a881100c233e424d8d1680c3175c1f883e906fa0ff4074806101e20f641ba849b18c9175e65c849b198103c616a83fb07d203a416387930f1a2c7c5918a870d0a03c41448cc085bb1e3c3c68b3f167a2c6c2eb8731195a0b3c67c416b810218ec16a862d0c561e3c3c6819f02d61d443a7881306d615f46488c59193a02847c1416b810218ec0cf82d50c26189407484bf02d618f466082dd198d18263cd800c8c0b1b445a04093812618b4315878f0f1a167c3a74601910e22822ecc8871171024e31f80928baf1e443c68b3f0de62cea049c641012516fe07780f31261024e31e809289d3326424d8ca4833f17642df8cf08127020407486250c260fec1f4809319ea32ac163863b097e344c24d88130f1e020466382ab167a1e3459f83f107d23474398837d1635024e31086130a920204074862b0f261e3c1fd83e9058e18ec16a819f0646024c2eb86010c0a02847a887fb116a204479182848127067c19186130c4a020407484bf012618bc316862b0f261e443c7878d166e2d0c5a48b47168a1a146528cf11a1200f41208493100233fc438846910ca15f427484fb0da21b9c68842d585aa0aac15a8cc085ab) (ReplayFast.packedGroup 6 0x4460888015022523e621d804d0849138601f84930a0d023e04780890ad6138431448e9802e006417682e3021d154e16f84d10249153e2a9860f0a9d182e26585b70c15238647488f9035e23820c5c6cb03160c0c7e083c3040614f44e2418b8d960f240c58203138b17cc27c49c18c6218ac4dfc25704aa0bfc18183c105c60d7c18a83fe937b15c42b484269377193402c85a90b4e17bc29c81769373183430c84bc85370a8414d83fe823b0e8c08e46a5815e12ac23244f382ee1a9427986690e1d1efe02886470f7d26de320865c936b19ac2578464935f01541a0825689d7149427549ad89b217bc25f40e3805a11fc15180e2935709a4014804b0c8221741188071135309541e3835700c1269e49881770ad615324d2c3d10bfe080a080c2e5020204fa4d1c5f10e921d7a4d0c5fb133f0f2c3af497f8bda25fa4cec5f9116120862c4882093371eb442a493180b224c24cbc02904d2265a4ccc0510c8e0b0c12b4997845e0e7c11849958a8e06524c9c26b0c8208bc0078254932301640bb498f8b1213ba4c5c4d3097922de32688b68def162437b49898a461f124c2c59f104d260e13a88ca92ff15ac0ab497b892a1132442c601110908161ac896a83170f240c585f9040925e624a8971889a3ef407d496b85d20e641ff49678b1e1cea4b2c26b0c82197a4b1c217042a012c01489628b77084410a85ba92c709a40444607805e084c10a860692bb02843c04959842608540ae4913842e084410a89fd122603b44c549558d9613d24a3c67b0cfa0e8c4a0c5d10e8124c63268424921317e43a149078f56211a482c5690bea18a247ac59f08cd23c6364830091db148411f48c58d4204043514877815e19b423348738e0e20da41ec6690c7629da419c39f07320c02418c5430d8613d2387c5f70e1d207e2fc818b07920802387c3cb0e1e1d7a0ffc5f903fd204e317865a900f1acc31d87f9079e1a823fcc63b0d661a923e3c5c50b9613da240c66309021ec6359867c80c3018443b40e780c2039a3c9c0611079166e030859a82af01840ab479180c21ec234fc0610d3d18a6030862887ff01841ff46f98df21a423c7c03f08191e362be848508d1184e3098ac08df706bc529445588aa18da36bc3bd0ee11a1e50b8a85036a29fa312c12d011518861ba82888c3714ac19680768c272e640d68a608c07150427c42838b1e0dd414145bb8676063a25dc025097515d679487f889d3016412a43fb814203e21f8c00904810fa63b684228767204c07d434f81a6050a14cc493007e3e041ed41f780b2109a03ac0a70f8d01c6014807080e71db437d407184d208ba030c07105520fec1f480610dae0b241f884850dae33342748c9480c301cc03882a900c2100403a881f069e11ac7908cd5196a338405481f7051619bc142863714ee205c35e8ceb1e5216ec79b41f78f261e440388299080215d43c783fb07d219ec30186310cc61ba416680ab03ed0d3e03a881f1ec615d403883fb07d20ecc16680ab0f1e1e4c33c86310f220a64200834f10e515d6039857511da207c03a456181523e3220ac485059d048e054812287e301843c9878d03dd0b56191830505fd06ae33186368247201c224407580e201843c9878d07f60fa416482c70cc612d43504073918a199c03883fb07d201d40918f2100e5067e0f080fa80eb01843c9878d09521a82039c07300ea338206ac0d50511061e2ec881480eb199c0c380750d7a1cb40cf861b0c2602bc16a419f8cce3dac03883fb07d20b320c3c07107f60fa446284a909560b32039c667080633840398cea8247207c16440758cce100c03a407380c229da038c0730cce01c208dc2b5007a08f2081c04d019b009c00d407380e61994038c071033e100403ac0610c6d01ce675807319ba01d439687930f1e0fc41f4837d030e03340d5872f173a1a1c59040cd8f1e03343438621163901d639683f107d20df403a40d18d4e1e5203ac071060601d419d8061033e01641298071080201cc3c9878f0c4a184c1f483010246061c1008103082a046c25e80ab0216006c06880d30d01048e3c9878f0c4a186c241812287ef1df4263841880eb01d465a872d0c36184c1fb83e9068a158415685a7020515860cf8cb50e5a01c430d86130ac23274396878d0c36184c2d08ca10b122e6c1ba8c5880eb01cc396819f0c36184c03a833d0b42261408146218d0e20c2302cf2f102d15862a085a709f10a06054844880e318143c9878f0c6219ec33c86250c3601c424182a31e4101c6030819f10660164129807105021e4c3c786310cf21894310861b0c2611fc2b088a9056232d2419c07100e62612369c83310c1181635f8ce080e31b4c3c8878d16b201c4310861b0d7e1b2c67085170c091b4e3648ceb05021b1436948318e622d3a2b0c061015e12ac08788310849030604b80c085ab1694234428180e633720cfc8c511da158403988c519e21b5c652819f18821e443c980610cb2189430984b71e7e0a020cfc19f05a91586462856111d90b5616a84e891db1e443c980610cb619643128621088209e42ba45618f221e4c030865b0cb2231431280730c2612dc14082791e7e23b47c58561199923b636b8c948ac31e443c980610cb60fec1fb823509d209f479f856091b709e422048d985e608ca46bc2691195235633380ad08fe))) (q (q (ReplayFast.packedGroup 6 0xd240e78760852f317c4b7812b13020d542b38a370451072662f896f025626041aa85670f12085c1088207035e16d449481c906920a5c2c7858705b22a5c33886dd15350b6626580b90f2a1e7423942978422085c494822914061b3462f82130e4a22b442d877d153619c433980e5152e1a1c05d8c1e8393317c4b7812b13020d542b382290d9a1a12095c2291406317c108821302560a5c16d81af11ce0b640c181c90df633a216dcc5f052e280c36682110426085446f82d9030628bc108821314320ef42ef8217123625bc10a83490df616cc3ac88bf118e233442d876f0ee21bc4341877d149e194c32883b914590a5e50186cd18be085c1088213042a06d40dd891711ba25a416c81830e6a17741d881c9144e0e1c3ad88bf118e233442d876f0ee21bc4341877d1446194c32883b91429072610a8213145d04ae1148a0318be185410b821104260f9c095898d0392072c3c582970ebe060c1d8834d12420b7c3be82db1132223c3538351070e0e041848a60869b1e2c62f898d0d9a085c1088207035a0e1449982df0efa226444787210d4e0d3454a86e10c26275c3b043518d9a081c109875b0e4229841a683098dc2291216dc2110426317c50188e305b2060c51083af131a1b3410383710e5e1b84522834d111a2a4c18441c9825608a450187270391072e108821314ba06b455e41c98422084c62f861507ce1d7c0c1898d042e085435986530ca202440e482db00ce01b44ab41c98422084c51881ad14f504ae1148a0318be084410988f705b2060c0958b950e4e0f5a095c2111532084c62f8229140623dc16c81830bd61e14382821712a208544f78a4d040e0b7c268877d112e226424f81c915ca195c5c280690aca04ac0e5887a8393019c1a8812b03921c821ebc21712a208544f786b30ca6194457283b98122019c16dcc0117fa1db45fc42d98c2a0f9c3b4875f0e06198c16c42978e4e08a61fa83ef0c3a0fe41f387ed0e82337c31c87330c261b3c13182290e3d098e62f8883172d08a666f83ef0c3a1fb43a087330c261b6436d87870c72317c10b8211040e084c10a88e10306236c52689ef12a21c145b0839304c62b9432b827904522e140348c0084c70b6c03383510f060ee41314229842e25441098a4d0c26195c3298229170a2e541eb84cf016e0a5a46dc2110426317c3f6873319be0fbc30e87410c261b6447081830e5e236a470c3f50c461cac31e86150c3a0f9c3b487010cc618dc202851711f5236e3f68ce88c27317c10882130c251cce1f7861d0fda1d0462f88db0e6633a246dccdf0c720fbc30e87ed0e82317c31183f506921b3c4c0872b19d218f462f861507ea084410983ef07f20f9c37d81830ed21c0433186b30cf619e438f86270c3a18dc151840309051fb666f83f50c461fb4395863911c2199430a83e70d921d543bc86230c4e3db431d86b30802196c46d865891c30fd41f783f907ce1c7a441c211042628a23f6c7ed0eea1b0462f82110426189c31e8d0d19b6100c2008cd11106332c24888e094ab084410a800f0321294e01d855e930f198c359898694a3190c0d5486d8d8621b2523c4af13f929063628a3e824b0b7c0924a3f8cc63db2402c5671009283e3b686fe8daf199c056847f08cd179e13c822e8a031c9c32c44c18e4e196a20cc4c108950f7e24a82b1024507ae2f586d6833707ac26882df0a020f7c0e5849f0bce10640f0819a83d70b7c0f581e507be179c0cd470591ee084454c8213077a0ed40c18b710c4618541f38705141e20da51bc6cd0e4928ce2928ef2945f1b8436f815e8e67084410981bb036a1ccc51349818422084c54e81af14a10d261088213069125be1088213042a25bc0d789809453297c0d68abe93af06b42e08ac0931b08441098215131a06b44ba472f8422084c39a87310c251bee10882130e5e0d2637d8a9e85fb0cf436282ff0d8a0cf43ba86470e260d8c323833d0d8a0bf412a80171a190bf6323833d0d8a1dd4389866914520dec17e89990ca609bc31b834907fe275c20184010c4e12e2514c33d13971b1418142fd86f2272c1d182fc943715f423446fd81421bf2509c14502f12846158868e941f1d7c41e8778941b02943c04a0b808a1e02504c03908211f1605387c4940f028c24a844d1402213402f8f7901f125c624a82b512e1281621384d502ed0e9e1d382e1054d1fb636086650ea90ece1d9828887fb0ff42c687ec9407199435d87630ea5280601984950abd27fe42a844c840b0efc11982050461241626986c70f8e1b1c413890509ed27f6335846893f7009478749f980a604324fbc217042600b407049f58a4e0fa24f9c217042627624f8c775069127b610b821107f20f9c088810d00a20b224f5c18f0326015c2a449e7809e04324f2c42b04b2197a4f1c21704223e1a4f0c2170422274e02984ab021902564ef80951962029404d8c09042e084c23f89d301c122a631186150c4e187445449d9805603824eac9d913a90cae10882150655277e4ef8cbb014a319a4efc0a70152316a4eec7270dd1276e00b86430d8618da4ecc0a90136305a4eacc0f013a32ea4e9c02b182107d62f583bd03e92746393865e939f1afc17f49cd890a04323a3c7470ed1272e36483790ea127261ad82548203136408049c786be0d5c12a49c5805a3e9a089c3170109) (ReplayFast.packedGroup 6 0x8ba47ac32d047d23ae4e3806091cf0f143bc48e3896a0b0c279899891c3215479b46d18cda1b4246fc495118d23760528ef500823e123fcc03d0ff1236e1458894918f0ac412248bf8a42046a259c4b3094e18a2459c58b10ce21543da851902ee121479348af813635b23fcc7a50ff121ae01d82b110d51e3601d878c915b1e6c0e248a78706229a0edc1db02bd22ae01d895c914f1a9425589310b6a0e0244cc0a709261e7c4ff420187860802358c4930d61225e28c86a8912b11ac25d488f8a4a1ed2205c40b0f69223602184cd0e69220e7c0844890170784405487b8bfa080214fc485053d21ce3ba875490b7025c6ce42d985da0b6242bc0970f4920ee01c80431a5520d624d82b50489202e295817c900f3de407a48058086126c15881e107651fe640b86fc8eb712143ad47ed807e01146d647e9807e027c3d247cd9f26202a3cfc03f0f191e7609680de8f1b027c3c04677908e219c33b47898a4a1fa439a47878a46103a3c1c58b014e13b23bec60d0c3212da3b8c2e507fd1d2602087488eb70aa479f47598a4a010c2084749855a21aa3a0c3cd04011cd629287cc8e67148c208472f8bde22ea392c0a9014e367a391c5190701031600a802b0ade15ac0ae80c501151c861b0856f0bb51c7e109821701bd1c160e381c28e07051c23ec52500863dba23cc47908f91bee1df83c1116d1b961e082568dc3012c12a46dd8be61d0a0ecc02b0a1e07640b146db842a084c0ad41f78a5e10e40fb46cf897217bc2fa849e8d9b0a9414e83fe8527162c14944eb828e13aa343c33d05fd1a1619d82fe8cef3bcc3c684108ceb0dd477a453580ae10e429a84268ce7029c41d46718056058232bc53109e9194e208878d09dd18962cf83af120a11a2309c57d093d182e026843b084d177e2c580a71e89177605482868b830c8c38b447d88fa18a22dac97f08d116ce2cf86d68b6322ac28b45ab890a235224ec15b093a058a276c38909d916a615688948b0f083440245838066281a2b3c78b0db90616107818489c3028c27043b381420eca073c63f01cd1596053898889e7191427943fd82920ff214ac63b0529049616f8124885302a42144501804a1892265c63d0a01130631e84c0893f1b2c27c44738cd227c21ebc0af13a5038e05680e28773198c3fc43b18cc6201a1d7c66d11e90eb63608faa8727011411e438f8c7e215a1c5c6451069073602a81cc82570f14095432b80ae0caa1c1c0af13c10e06326899086e318fc47c41f78c9a07da1aac96313550d462b68872869b0f144d143498d960c0a184c6cb06010b6e2be851909f10b6626c813e85af100477242958d66196a093c49b056a0b3a092c4d1024e131c09242638b5618342d4422987320f9415342078c8e015415d825683ff00540d0872303fe063a0e7c6910ac61ff20e6c64b0686095a0e5c6c5067e0bfa0e4c6bf0dd506d62e3874083370b841634183805a0a8c117412b8e9204862f8876881a3317c10b8211040e084c10a82290d9a280c09581b504c61e240e781cb11ee2a644f789510392159c0c185eb01a20e3c1c581cd07262c245b08b990dca19dc5c88b870242182a068c1b50422072c54c821318be08a450188f70392060c1de812b04c608544f783550ace085c4a887890d9a081c0688b0905ae22ca068c1b50396081c62f82111532085c4a881cf042a27bc09582630f120d541098229140623dc0e48183077a159c0cd8b950bd61b3433986750c262e1c2e08761099603420e5c1cf025606d413182290d9a317c4c6856706aa072c34286128397317c0da82070256098c0e78385131a0d5410b8211035a24cc1098229140623ac0e4818307620b640e587890ce219cc558868701ca02e416b8c1f0f060dd43cf829485b31e240c2c2df09a206120e7c12b036a098c3c4822914061b3462f82170422081c109821511c6293449089751442159c1aa81c9030617ac0e78383070e0e0451a8a61148a19dc3728a5714b60eb430541cf85b2084410981b51442317c1148a0311c607240c185eb149a0ebc0958263042a25d41aa8567042e24843c486cd040e0b6c16b82df039e28d40e586130cea1d6c52b86a7099616f43ca42db8f12081c45942d98422084c62f8229140606d447181c90306293451083af0256098c10a897506aa159c3c486cd040e0dc439788b3039f084c10b8921149a317c16b82df146a19cc0e541c98c2a0f9c16c41b58452280c62f86150422084c1f381c9036a06ec46e81cf0e6a060c16cc7690ebe0a5e35c8a50839f317c0e481b50422085410981bb12d204ac51283550ace1e2410b89170452280c3668615040e0f9c0e78a1d099616c439288ad115e216c43d877d0bba288c0c186b30ed1073e1088215042625a451283550ace1b343928213042e084448b88a7115a1a9c42d82d9144e19c43be8a22839304ac11486cd18be085c109896f1302159c1aa81c91236073c14b8a490e4a229c45686a710b61df4527867106920b662d98758852f08441098a190bbe085c48d896f06aa159c3c48207099616c44a641cf8422084c0e48a190bbe085c48d8c5f12de04ac4c083550ace1e2411486cd040e160c0e78a49099625320e7cc5f0b06084410981c91432177c10b891b12de04ac4c085670f1208a43668207052e229c45786a710f6134452786710cea)) (q (ReplayFast.packedGroup 6 0x226464982d7199515d61088213042a0514626819109e20572091c63919bd036e30a861d0b4e24aa067c3f907de0a9c145846b0cde036c0678c8119a232c42d0812317de00844418c9304ba15d42008a6f0c6e30c432283df19b515d62d08cb119a2276c1b580d1060215f41828f370aea089a4edcc5f199632c466886230c2a085c1088ae5020a15f42c58485092612444958cd71862336c41389e7021a276c2a8488387f20fbc1538c81051611ac06d80cf02462fbc01085bb15d2313414cc14518bd048e10b82150246012c13a80888247334465880a90532005c023804d0b4230c46658a3f02450a666498217042a022c215843b1996011414c8883186212144f14ae9851611ac6268cd1196200d405487810f4a215440b8ae895df126c20849e7842e08444f348ad828a22b220fc6150c4e107c32184be95db1854313863f0c7612fa540c1471501097e10b821104bd22e620188b895d712bc164493f85560e4a495c0d107de0f9c1be48259f0a054a12fc82504be24fc079892a84bf085c108825e95d33cdc1438ae78afa0dac06845a18c2a0fbc30e83e70d921b2c2d0837d01a1048e24983df02460aac6514ae5996210a4668499580ae2652571c6c505fd22e602388b890b31afc42c4a958bea153232fc42b0cbd208e181805507ca0f040bf8a950342208a570cad904ae0f341ff41018202024256fc577106d2b762f8849e8ad3127c55585690bea154256dc64b067a2b6612a82e304ad1de61ce837c834f1de40d385f7093d1a1e36286869583015456045d58baa0ea44e281dc95af15a42e6862895ab01240c745d18906174433d4ad386f223c2511cad31c46288c7644ad395a63b4c2c78e2495a7162c2c48e2685cb0b941664ad18d6618ec32e4acf815a006a101c2030c1a0772566c0270b9d1dc61e3877085d70bac15344e38b160702178c4e305e12a3e35f8319151d215e01e8856959302b40784a898a1a2a2255fc35b157d1f261ad87c8958f05243d249bf8d7e18bc00b89be94070ab411e47518ec6199450187510be2170c2d14ac586660c3417f42c1858226ba3e7c63505fe0c041ac869e86870d0c02a82548d4b144454486bd09ea1a942f687cf0aa1173e0ad81610b9e0772561c6bf06012b06342833b0c5a095255fc56f0f912af62e185f10c5104ee09d827b087a02424b4c09f028a25a255acab5157a162c2c68eb2957b3aec2c78eaa956b388470c85891c2d2a8e5518e071c0216246ff4aa39546163c2c68e5295630cd41274929925239ec707858f1ced24a6494858d0b123832494c9291c212aae36584f6845b0c641164aa9867e1c6a418c8310a860cfc0e5815503252a9e362833d0c961c6a552c84d153f0f4c1ee47bd8f7a05f254ec33106c2063a54dc34906061b24131487b821621ec0874a998d960bfa54bc5d503b92a5602a833b049d0bc6178813e9527003c35f831905fe2a3e102830095131af427b42e7878e0b9c1ff47cf8f9e1baa374c5890e6d0d761ab835d0dd12a1e1b5873890c710d44318658950b3a0c15a8e649503163445645d7864a175a53fc279022529f61b88d3494f718fc2da478b812e35ba358c84710ce194a2b3c0a30d6103162b480c4841f083c2b341858f1606124b8c0a312e1039e02b80e693e319344f846d188061b42038c04b00e11896336862494f31b0c343472581461c92280c0470a0114d631f85348c1718fc30545bb80aa16ea53ac025025a011c0464a7385de0d7c13e4a718806014c45c41578872055a537c4011e4929a635d866505ad299e3b1874e868f12a41a34a658876197a531c26b0305298633988b294bf19041b8860b087609d42fa865f0ada1532453c667114d297620186410cda29da370c64104ea1b8252dc2a9090a0ee2081c401020527c602c89f094b3013403a45b5815e12ac02985b493e30dc421d8275004e27c23efc4030fbd1c36255870c914f02bc4534997932e227a52bc7631f8d293e3598658949b1d8c33d4a4989221592207cf67081d227e0228f071df2103444f8392948b11a43a286a093031aec4c04a37865a1fea447c043111d28d631e8f64833b08c411982590516067411e4a318cce3a2a517c589092211f2516c4af0771223e0538389111d28a629183e893bb1ae44ee434b8cce0d2a513c2c3077108be320822e82a702940a94a2584f2060a33fc6630cfd288e2c68ecc9443200408d4a198ec619e250ac58b1e4d281e0f083fc94030cb4293880913ff21a450749f184a60404046414185da05024f7c5f70e95275e2c6837513ad278635f863693af0ac44d549d38b1a0dd44d5c76d01a926a61548620913f096444f43d187a21de24d1c2b10c41265e356868e91c71acc47149918cca29da4c6c03d013e26262908f5093031d8c376495d807a25724bfc2a9077125be053809f1b8125a60f081c492af0ac41444951815211324a6c7a9116524ce0518a009253162c73c47db855a1f6a310c0a50c4124862fb87689237027c01d81e111f723ec13049058646064a2dac4250b6a05da3fcc0a10ff122b604f803b03c222b413048fb9f2205f246bc601141d1c46336846880e3258c03846a58d721c9c37545b5870612ac2da86a486531c9c38842698d920ca2038c99711ae09a4038825504620b841e389c707fd23e625a8370845f217413582311352) (q (ReplayFast.packedGroup 6 0x84410a818f05e601ac08ec0110db503ce576863680d7019c0688211042a063c17c8403147e019c06883e707de08441be866d08d2100c10a818f05f2064403486150c4e12fc20d863680d3085c10883f907ce013c05780c7021a12bc2dd82c880cf085c10883f907ce16ec0358067009e02bc0638aeb0219019e6188067023a01a42dd806b0656167c36583e707de0df4181832301e61b2c1f383ef0b3e0df418183231962049c20182ab0ff61ff4782814b0c42317a0a5ca3f1a2904762dd8c9280d316ec0358067042220c410a851914aa064400a8031009201a464940f3996e318c61a8cf706ea2be2034c3e707de167c1be830912aa047430a875f07f20b1c65886cb07ce0fbc2cf837d06060c8c618859f012a085c10982ab0ff620043fe8f0500d23e24079814b180231dc08c801f123206c43d2414b842e0dd45f4811912921cc44a540f38b3e30243108c1e80cf085410880670a32064402b8193067e03cc66b410785e61b6a079cce50a46332a034cf170e3d019e033802700ce00ac2dd8c9300d200f401b8be280d316ec0338c93003a32c40348bf7020e05245f4406980ce00741fc83e70b760b1c10b83ef00d203cc08381491842181c15582a718aa302408c8291126d041e04a857d075503ce1fa82170422084c1f783f907ce30f4438886f0556046448c81ad124d01a61088215001e063c1918939003a05941fa821704260fbc1fc83e700d230f443882ab0232090448c8927127a20041a68857129606a40a585eb077a1fcc0f94069803a02542be83ab0292317a033c06b042a188c30a821100ce0c8c4f58069031d019e035806700d224e2077c4030cd6190c7ce4069802a1b142018069083e116431b40698c7a230c201845480cf0fe41f385bb058e01ac20186230c2a085c10882130c4e08544f58067015a038400d8f5f089e015c0c68cb1192630c45f7844112260aac12f80691289019e1fc83ef00ce03b630382a680cf08543118615042227ac1fc83e70b760b1c0358403042e084c0338c29181a03b4227845b00363d7c0c68beb0232247c49d80bf12b503b620185bb042e0844075845700363d7c0c68beb059e04642df895e80cf041c10a86230c2a08444f583f907ce16ec163806b080615f403381910036152422b845f08b603b461e8c2d18423bcc42f8ef911361bfc3b580ef055a30fc32286aa81df085c10a8241047600dc12c808917c503b60758c19181e30243fd8fb31de503ae10b8211042603cc1c880eb160a02dc51c40eb81d603bc557406787f20f9c2dd82c700d6085c108821300ae01240c68067185a303c5f682cf023216fc48f893b12be02fc227895a80cf085c0768c3518062f8c1678067127609fc148894f11b23092033c215088e26cc034806700ed111e109827f052202dc61288d914950b3e10b8213147a251405b8b0681db085c1088213055628f45468945160e03b405b82cf1829041e2dd8d0b198a32a462287fb10023d742be8ef318e501ae30a861d0b4616ec1088215065601ac6768c9b0d3608442dd832b00d633b464d8cbb0d961014302862707f20f9c10a86cf058e30e415584470a321a740c78323020e0b3a34ec605080a1b2c195806b0c4e1b3c1fc83e70b760b1c64d8cbb18720aac22384f1001e2562223cc3919da085c108821514aa064400a80490e3e2fd460b81191286041e51f8a1e80d70cac30285bb012a15f41fa821704220fbc31383f907ce08540838cb718f61a7436782c7185a124c48e844715ee213428c8f071df2064c0c8878f064601247ab8bed00d601b4488491d842e084c23580f301ca303a34ec3e707ea0fbc2dd83f918f60cac65b8211042a1a6e0278191031e14642788323125e105602782170422031c20a810c820f08442dd832b042a2474027819109e21b2c20283f907ce2bec1648107125e279a083c1070d361a7431b4afb8422013c10b810b125f00444ac491d8656084430285bb0afa085c109862707f20f9c10a86cf058e30c457d8c9718ae124c2b3851914aa064400a80490e3e2fac6068119003e247449781a911312bee195857d042e084c1558afb16023cdc23580f301ca3052580c84d10aa3be43d487fb1f122bf6191836b06912bee04a857d09261134482884c95f3325c4f9c9f31f112bde24986a91e36111a296c52d01f12bce12e823c95d3317c2c58cd08e9b1d3453b49db8fb2036a34dc615042e084431384b90d36042a49cc211042a2ba2079c217042224e44ed8af3017e2494079893695e7085c1088213123203cc48b49db8422084c05d80ed0172285a49cc9390172276a49cc217042624e405f891c95e3125415883dc84a309ac320825094a31b0c5284ae9867e063a572c46b0851287e249849b19f927e637e89f39df61fea4f1c6c910fd10561548414920b011410882151e0e3be42088eef0a3224124edc211042628ec0758a1e92570dac2144883842e084425a89f88c0b181c06745758c0a0a12067c0cf07f20fbc153828b19a232c405489f30022005400c80ab18be036c61886650aea03441b585a1050e204478388830b16335c24f85190c6e1aa431f8cca910732c414580a9050e205c7948c31089a19be24a849319b61f4c66545758cca317c66886150c3a15f42d186c70aea320410b82150cde00845f78579811615e4044466f8ff2) (ReplayFast.packedGroup 6 0x85c10a822704b21d64048843b199503b605f857d00f2048a060c0c101763342060c0b908d61f54033867318bd02fe0828c11018230c405580bf0c0a03b2060c105182202e423f80b919a20304235806718be05143c688e11961030600e81051822030466b8405017e181406dc71f002a036c2d086650c0e320408e83f4817f02fc082c4550182335c30e8627017202cc241810519960e0c0a5836b082a167c0684105820a030466b861d0c4e02e4059848300ce010c14c8c5f0132199c2cf898501a214641b5814b015e0cac23441059962187431380b90166120c20a8447029503ae36585110319030607580c1016613942eb8958818302e40758067028e11ac62f8099020a30c46588027005e2fbc6408291018104160078011003a187431380b901d602cc2418067028e085c1088383021a332c24281d281db00ac38f40eb982200ac27286230426187410a86db02ba0c6c28b40bf982202ee23f80b980ce085c10980eb017219b462f80bb186202fc60880ad01c227dc232801d190212141228cb10c720aac66f8a5d192502fe05f83ef07f202cc07640bb81720a6407580bb00cd02fe07580b918be0a64033844f03c230c405dc0af0706117c22d8877075e332c242857d08fa335a05cc067042e084c10a860501ca113c60880bb02d20e4434e80b9017e243205dc1050afa085c10980eb0c2a30c430280e5182211540338c5f089e078c0f28cd11962029c0a28bdb0422116450687a506d60db40d68855102e2a6c34e8f37089a05b4236846f090a044452b82a9050a0a3405d8587123e0d444914105842e084c30a8c310c0a03946088455089e33446588c5f014e019c0a280d106d61a6c0d7869d02d21e9440b8105050d1a7610b8213042a0e444b680bb12151a6e068836b00ce085c109821508b205a41c889750172245230acc5f00ce0784302844f842e084c072844f182106fe033803b04c21e6c0df45e7817e070a2ebc62307de187410a85170636173a228c14500822374156877f06d611422dfc5250a0d113e2df844e8723084c10a8973042e08544d880b7121d06fe0f081bf15ce0e422dfc2170422084c2df8a1d016e24b22dfc2170422084c05f80bb122d16ee01485e68af3163c45644b98a4a0eaa22fc0af1369116e05789ec856f18f438d40eb9962085c10980eb056e3042075c0eb01b5116610b82110f02107c42a82a9089a121408844578a4e0eaa082c2910209113e10b821104262a0c50b80b9124903ae0338415088e30c401d82990806115404d841f05520ac40758cdb090a12a42278cca88ab008c082444f80ce22ac423809314823392223c2990136019c10b82110706332c021844700a2011c6498bef003e107c15482ad022212bc66d42998532019a223c0670706332c02180af0c2a085c10883f907ce04340858485095e0aa43b482c90512204478380930822339428c8aa681d702cc07583ef07f203b220fc7a51e110ade07282b70c09106e33187d2882b317c674837519610fd60108bee872300ec0f0887c8657121428342cf8bae182215bc217042602b44ec427f8eae277212fc291050907ce00c80130e3d06c610b821101560434007871e831b0c6c376406780ce31320a5c06718be30c44568c4c823b085c10a8578820f149435841058c0e3202079ceef008a0ada035c0450a420e4a034c4951429019e03380d1042208540348011002a041c0c740698b7603cc034860500ce03441b58215020a0cfc49c8995001e013c38f8c03182a303460b806b181d04162dd80f300d2181403380d106d6188c30a8211042a0474082871f182a303460b8c0f00d6300c0278191003610142a44105823a01a410880670b7603cc068836b042a003c52a818f0a320c8c0158104823b047403482110426277c2dd80f30c0a085c10a84010656015c00d81910a3233440a58c8f181a327c072846b0319052e00e802b029506363e18c5e8297302460c8bdf0292162c01b83aa823b03cc1fa83ef07f20f9c08e84011ebe00944f4411d842a084403480490322146456a8323127216ec079806701a20dac31186150a9210147af8025020b30546068c17181e01ac20a8c0281e7188c30a821704220fe41f3821501e6013c0c885bb1272041408e80c70592220c2a4840501e1047603380d101e6084410a804f0296063a082c211042a01a4079804f031e0c8c05989d500ce03441b583f907ce063415482c9023a04145f582f90512204477c8eef17e6064e2008a3e820b04741fc83e7031a0b241548215042201a4079804f032214640c780b313aa019c068836b020a0be414488111e0e064c4f38883090a282464b4193803228fa082c11d07f20f9c0c682c90c0e0fd413e8211042a03cc027818f00ce03440a58211042a01a4079804f031e0c8c0c885190c0e181403389e7110610542428c8705220974082411d87f20f9c0c682c904220854079804f031e0c8c0c8851900ce03441fa83ef18f60bcc08e8883082a32da0c6c211042a03cc027818f00ce034410b810b02970044083410581a20dac10b821104262b2c5358a2b126a02e40d7810518cd03ce454806907f20f9c2dd82c70c3a189c05984830c0a185407584b913b612f2035c49305563e24482881080d3019c06883ef07ce100c034806b002a0df4364866d01e611a2035c06701a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa6209ec1050ade04fc09e82ed011d0fb61f682c891870a443f548c189f622a2458c57d1e3d22be31c8ee8915b18e475e46738bee239a091c4d30ce6048c3cc48a9863626022d1c3c100c1120e2e285a30c22120a210c6490a7e1082441c33f01a2150c09582b68f1f29e419e864b0f1d0ade36582b690ff17b42a886170b4d1a6602b8401067e1b1406886490d3218da43ec1490b1624ca30ec61d09e921de187831501d921ce0128a6e8ce30c6c561851100f2057c33885c9118109ce15a827288af051c22b48718cae0ac4437ca9f10210ffe0a9837507fd1ece056802d03061ecc071485b9e0a054a42cc6b304b2130241cc05310e91fd60058009055a3c3450147f3808e02ac096887a8fd701143e946fd85561bf401e8f9884870b8c1e3824305911f9602c864d04a512c601784b08faf00e400f87a48fab028408d8efb10051f4e5018efb04991ebe295832d024d1e160d080b88e8304343a0810e8edf101452847618a463dba39fc0210fad16e62dc87608173004405c45e38bc61cfa372c0170c5e0efc372473f8f0a1cfa1a7cda704ba349203ec07d069d0ef61de876e8f430154365833b0f1e0bfa227c56b089d11162228317035a2d8a3ccc6bb0cca299a3c9c147145d1e4654c878f8f1a0d220f7c63b03dd0f1638b8713078a24823c6cad904ae271c296477186262b4a3b4c0af03c91d7e21d8d4089c7109c54a84248417068456a42098416082427144b180aa0812223c4b1088d172e2e581048eab0c6c0e5420d828e083410480430a4a1dfc55681788e8f0c6c4e74721862e1b1439083170ba51cc618d8ac305fe0dac19189f28e5f0c5c1808721835a0bfa33ec1e11f950afe15f89ae863f17b42d342a3863e03b20b7c66311aa11fc15180e3095e05bc33e471f8d8e101443f46db8936231a2f9c0a9014a22ba1eac3d50e3504262f986db0b4a098c05781090b8a119238dc0a312f51b6e2f988b08d9f1b14562804b0d0e192c19e8adb060614b412b46cd8c9214fc34ec4f90bdf13d40bb8a050bde170c4de81048d3318c432481770e3617ec1e286990e8d1a6e1cd8a968ce717bc26981048aef15dc395466f828e1dfa194c63d0651093e15c824e87c32184433884f0f0211340188798858f0f841f682c68c0b190c30246578142255a327c4930f1d18ae2018ac88c53142c32b43fd813e078429283fc8c4f200c24d85e50f1d0bd6364831b0ec6144c376424d855a2322125c2f305ea20e211cc24b049a08e2274c64d09d1189602487e48c47015c21243a18742057230ec72102b913de2cf84f684c3052404c801f04c1074e0a381d28c2b062c4184607867622da177c2ef06b203b2302c7750cd21a8a20ac66d082917e61bd875507960c0a166c3e107da0b322ebc4950146294a1e7c3cf0ebd0e9e33c83a70cf9070e4cd81c28aa70efc0b644c7873a03b2094c553098e04a2006c00d10b116ee317865d0cb20b8c2d0c36701d915ee35e851109e90da61b4857b0bb5166e2e5859789b60412268c57b06d21caa094c4d10251161e361853b09f114b61cb83c101d9145e320805506761afc0c682450c6d08e61e3823883df1acc0f744cd8c561faa259c491055a1582252c0a90fe911f6196852b02f511e6291864e88eb05241d5446f8132216a22dc49b056a14b222cc73b05121dac15480d883eb233c3d781f488ab14946f3444f8ada293a223c4a5020901ae12e802100d5106614880231f0a232220ac59708cd0ffe40b87a703850b7e3d0847482530b7c0944381828a1e32157c5ef055d0dde3268381140a17bc08240cb802206840ad80cb074a2b32139c03d101207841bb40e78c7e09cc2a080e707210fe62f985f9093d0fd602082411f2605f21f7c495154a11321f3c76d06ea0ab406a419183420642138c37501a909b6136827101d90f6e361833d06050ebe360866910e50e4627a872f09f10e0e20286c71a190db60268401004a16ec13c897d011b10ec026808c86a300bc0d642e787d60d7c2e7429b813e384a14ccf7d072500360068a8e851b00345494245801a26fa11cc00d11d508be0068770842f003456b4215801a0b9a109c00d157908460068ae082af00340ab4205801a08ba0f9c00d09650796006862483c7003423c41bf801a1b320d8c00d0535023e006808e835b0034102418d801a27020b6c00d12d50186006806081cf00340734169801a1e4a0a5c00d0b35048e0068238823b00343c84105801a18a2076c00d07fd036e2c4841881a30cfc4e540cf815e291a060c0a3092600fc266878e817f192c7ce40bb89260f6a05cc015011502de2488528812b16242254067865a3d5a006c0b90c4e18740338095001a007405b84830c0a07cc06d40b780ce025400680bb08aa3042033c0b900ce189c30e8041008600d401d8c9319962fbc61889630706033c241802501561c7a006c00d090a02fc05c86270c3a317c05b848319a21814574858f03e606c466b8ce918621b1c332866e816f003424280bf0afa03441f783e706fa19b42348011015a181c4ac8c8101da175a006c6070c3a189c05c80c109060a643c08847017e15f4033800d0706332c28387590a32127c66b400d9862320406082990f02211c3048325001a1fdc608806707de085462f81bf03c203dc05b811917de009c0768cd7020a0c142e7410580ce) (ReplayFast.packedGroup 6 0x7cc21348139bf61b246868b6306060dec40988dd8c723872409c66511520c3c43b86e30d6e293440981bf1ccd235e1c18e1890bb10ac53a469988d61a62418c519093d1c2e12c8ad08687261c38583b8832b063c4ce8194839b192c1a181cd0396034413789389013235c42147f19f86252a343c6c50d0d1c8e13a843b15a11a6614587b08a8f1214391438f95a22b7c14a436d90ee2b0a18cc01f0f010c262a3869884f3126c15a813e826f04dc13d808881fb00a413c837106da0e3c04680fd05e10a361f5849c845b09ac3b98319051a08b418488dd10b906b6017831703590ade24f895506920adc2f8812b0eea22ea1fcc49f12aa220c19f8831075a0fe2128c2510b46264a298c0451e0e3be43f889e5047d04ee298814b123e068409d46a590120c6c01386a492e700f44c441f383e610922f7c6cb0a82015c2f7860292e309ac08941ad953206b4184487595320c241df834506b20d6c3f148698d8621a21a5c40306951ede46781ef0e3a1eda3e5c04d020a111c21b8874801f02a4007801d0d42172e3e583aa89a7134c2e547198e3203b20f9c52f03e5099e14882668bf717ec3a5496d808a3df47ab470b8bf61c2a29ec6470a7925ae158841e8a8b151420f4805867a1b144b582fd1a6234ac6a6878d00b201441818d471a4a0dac4028d408f1b0cf43628303067a192c3c68ae292d70cf4362864b00aa258e342878d1f7d1cce01f8732923b0a4437e457181520a2226ec4370209128e24283dc87f30fe445d43ed87820fb41be437789462472176c6cb06ed034e2b8856b12a901ee17684dd01a601ec0a1495f86461b8223dc435015e11ec23181e30e8100b6016892c8223077c08846e78d7a01e42e386e691230d8c3f347058e0a058a43cc2ad0dfd1d063a0814311220f9443c495b865a0fd24acc63f14ed147e1ba86210a3e25a24abc63f0705253e15485fe8a7b1af40d5414b8d8e04140a5853d09f124d633187b107721acc1d881b1074d20260d0867089eb0dd40a4880886ef193427a837709f10d1e31f8a05068e109a434c64b10da14fc1bb84f490cb14942b3481b9efe1ea43fd48098b1a108a3dcc36b06051c2e385899e8e7b16340a483750102108c430876b1e0a26a4355459986ea2a022c9c303072e0bfa23dc5990b2511de23d847702091bfe19686ff10111c2619685eb0dff21a437f4701865a238a311c6230046007c69b46239ae2008468f4597814202946d0456d9d02151605080a51b4512a605080a51b3910e631182490a8a165a0abc4a90cd618fc1dc81ef0d6615b40ab83cf0f721cf44328679002a11dc23d8845068f10e40824157895207bc2018157068e1c2420d41578c7e12a40f786b30ada19ac201801513fa119420d81570e02233a2b6c4a90cd614cc2f88347002a27f2133c2ad1e060932132c26504ce03b222dc0970232116a0c6c6bf00b2063440d832f066a03b443b8301073a1bb2268c72b09a215b40ca45a185d216820fdc0af08be033c25785c5022a07ec2d243f583c20aac1fa420187f208020c0c1810215246e49a891a8ae715cc4aa472f805e1cba1bbc05906ed076e189850f03b5253629c850d0209252e43b892292933bec14347fb9f120d4c3fd470f8e1e26840bb4945828e1bda4a1c03f093617a432b493d8926001a49dc025125923d647a82fe898f0f042634115809e0452414c401105124e61af852c926f0d84030493586b20d7c54c411d87820e642a9811d16e524ce2b5854a922b0f9448a47b18cc61ec2497c47f08bd232e13688ca925b100c56740e181420aac79d877e81bf037c070828b15c9249e24a82b10ac1249624d809292472b4c5b1832f01d9248636483030ea60c041d1835701d9247e3b880ed061a0cc45b1491d895a041248dc27b01d924660cc8500922f0dd4438491585da21ea0cfc09f0076067a3a1c9090e8617f40bb491386ca2722488c4950f89243e4a68620921b0084695490b929a054a1d7c36b0afa0eba482c3c3021515d648285751b59241654282ab056239ba30ec61d02c5164e2c9810482431c9c194871707960482324c64900b21a1e343833d11eb1e3418140dd8d6a03720bdc04102f63e4c12043778b8626f41bb44df89be110220cc09b08311d463a888a890470cdc411480b8086202a435c0a110d50ffe05283fe84e7027c13948eb814625e21eac49507a909c6052827088b7011422d43ef81460fba23ec04108f90f9e05283e691cf051c4fa48658c5a2192471c145123522360a3888c8f13051c3c445df8292177a3c1c1490f051c8601787208413029c10448e18d8a2aa23dcc66d0f7117e636485f88c4f0284313425f813a097a1bbc05906ed23761e081b09007014447147b3807a25c2227c63b089d136e20187b280fb136c03e45eb808223d21dec5eb07790ca635c8328849f014412744f78d8e13da1a8c0a110050646024819086430c841a848d981520a12467c63b149d01c601480708aa70d642a94839896a20e22cdc5710b3517fe32089828583191c16043d18bfe0f42432c66b14891a86054855e842715c4361853f086a0ca410984f883eb015419d819480db3c1c01c87f11df22ab40bd806d10c904f62fa85f70d55022e09e808a83d707d40f545338bea17dc35044b78bea041429984b68aeb36e41568dae853302a42ba413f808a)) (q (ReplayFast.packedGroup 6 0x1b243368e8113ea3752510ce810b3e127c28c85070936287e38f8e8293b7052402280210efe09740708a090c7a0a7c4ed4a0982920084022825d01c21cfc505840313c6282474e4a1786de01144ea8a17029208d42018daf1abe10644f18574942f19b42018a3513c6285c0118223044a361413c86fd0a4635f250bc66d080628d40a480451366100c50b883d143b18e47424a178292282c7438a09908e1ccc24d8e828e0314ac3804a058c860a7a4fec33f03fe03424fbc82f027527d62cf8985105e17e409d49f38a4619da4f6c52308e927ae01b803d1a4927a6020803d1b3522fe04f88be93cf18e46a749c7806e271a1b7c36f13cb18fc7b049c7814a271a4efc6391b0d277631c8dba93b73504741873f1b5d27660ef820a93ab0264052809f1ab90dbe1b784030cda29dc4d449af805624b21b7c36f135e26c60118d7e935f26bc4d849cb808237724dfc04108ad26be4df836f135e02bc0a484031afe39f415680cd0832272601b8d46937f0dbc4d789bf1cfa271c01e8db2938f2b1c400821f902e280c10f8f52937f026404f8d6086df26bc20180ad06de00040108d4701e227ec6ee8e7d1b6626fc75186431d4e2706293895a937f18b44dec5a9063626a21b7c9b1135e26f40a484031cfa02944fd836f1a8d26f60a48e7d1b6626d601e89b38ff2087c07049b18c763a8a4d7cf610c7e26ba066c047019926be7508f610c7e3d842cf866d0bf226bc31e863b034e1e624d7c9af0c7618e476a49af8b3e19b42fc86830c7e18f40d38799135318e475249a1809a24ea39fc25d0e7e28824cec0231b05266e0118d78932f10ec312495b828a256a4cac09d0046157a4c9c2b507dd2646794895091df00ac78a4767856a0f7218fc0eb00f215ec3b3831e8fe301e43f8857a8fb7097420d45039c2e02fc3ed862d0c8218f431d863f1c16387c70d8e151c26140c71047db9c2e02fc31d863f0c7a19044778dfb1c16387c70d8e151c263864022849101520ab42918ef7027e210410f87da931325543f88aaa91e702740548d6691df37ec31c8e1d1163144445448378e5620dc1b182fe8fe3146445846878ed60362263c4c707131acc33d42458676015447a41f78a4e263a01ac03508ad02fe70b824503ee03541c48e151c2602a46fd86871c421fc470d8663017d1fc63c981cd1b891a1e4b182fd1b8a386c0a3852500861244343850700960e2a1c4c24501aa0164343426f8b12157a05fc687002e02fa122c1f701aa385c1c48e1f048a388449e83d5000e36844c18e1a848b03540fb83891bf6387c291840709ca258c2a786c90c7238744c887510fe20914179826f11e60884477481980a20ae440c4983890a289a1c4cdfb1c2a07dc06a83891c2d260601980a30abe151c1d543899c2602a44c08e210712237628b88dc8713387c2728dc514be149c0a38d31131e008401a8388930329a446e48ab828e22aa4bec1470b12175a373c03b08ad14ee14582a911b107de70c897d03ee37ec31c8e1d0e4e144403c857b0dce14ec2d3482d8a0e20b42af497d83ee10143618d0c92c71b2402a833b12c51f2e015831303ae07643e5849c91af165441741f783ee386241fc48508561eda0fbc1f711ae035470b8e151c3e388470984050d961e8451f8dc51c3614ac0218491107e147442182b10c023684507805106461e420fbc1f71c3110e62238438929b09d453241f791ae07dc6fd438b804234c20fbc0d512fa23720c6c059071626040fb82ed129a06324c0c6bd03e125f603c80eb0b8e26ea357c6af12a125ee082843503e512e602184b881ab0354705429f9df23c1c3ba8669008a3d5c1c9832305520eb414f86aa9243204c35445f78d8a0f1418140d58bee03546fd892111b925e60bf837c92c3146438b424781520e24123441786d6105a490c1d10ef30c6c3a389dd06721de22fbc0d51c2e384c33286c103e238541d785f71c351ee60158a6e8e2f0cfc38b46ff855a12442a943f98a860fe21d7c0a90eea1acc0f78987090a0aa444f8811109a15c41d7844c8bef02a433282ad0922154c408884d0ae23d4c140844d06d60a2c235857d1f6e17e435b89208aa70f4c4cb441b85221f4a1eac491000d0f3e12e8491055a148c09f436f806e09742908a02845f0c8c25240d59c2e154c6fd8e0b0dfe139413186391c3a38842c48e1f0d7e035470a80070a4612142488e1b147e0ee40f788fd0bee0f3a06ac6391c3a1afc71085891c3e100420d8e1b1c261db405482ad01aa0f541b9836f1b42014c1b586bf0f720c043878357062a2d441178215048625845e88aff04b6061237fce1f1c16154c70b8e190dfe38547058e191bf6101470f86cb1c4218e470e89391c26386c281c2ad0a06124419183dd0f72222c3d485708dff101471086cb0bde371437f857d093e14640d58e131c3621e63b688788dff17bc6e286cb1c42385c0f886631c26386c3b682ad07de1bfc6d0851900a60e440bb43e18c1610ec28c83e1131d09260f783b9049214cc1e74975877226844c3494b855216ec21580f292731afc0d54503808a0ab4248850304810bee145836b128e0bea418c4910a07140c3fe48138afa20c22a9c8131bf6154c46e46bb81560b4a2a9c66507061aec45487630ea20efc1ae837901da1adc52686790aa606fc3bd865c884f15f455541f380a6) (ReplayFast.packedGroup 6 0x233a061c40103c500560618769002a03846fd41fd8c021eda0c2c03d0ca503860c280e101861b1c2cf801509f214646d381fd0e3e3912110c1450ad907f6022849b08a6116a0c2c0c3002a061471f40e1802a38ca061c01501c2390a00ac0c30ed20052061c0c30b66005607080151c31030e070801503fa38646d08d690d8e167c148822109f21464061840313c6386a110c1851c2907f600a8e12830b18fc3684127828e16fa070c1fd1bf6161c05681fd08060384093814711de3712093c1fd0b0e049c022866d080628d446a86d705ba387a093c6ab01c3161c05681fd0cda03840008005071636843158dc5030a149470981271c36088451b825a824f1ebc09389431c3e0c8c1b586c1060506164d08e1481c3161c0fe866d080606142f480e1028e36846e2862b1a62097449f88011f1e235424287330c4d03862f481fd0b0e061402285971b421dfc15580e11c3618ec46a86b3090a227a070c49b01c1096e1de8e1e830b02b42018185028e38541b78dc4830b1c1446a84851c263684070c2ad007a02843fc81ed12ba03843bf8973051e0ed4445825b1ef228440c283fa8e0b38540ab8e1a8b0f161c0fe8dfa8b0f07f46b4858703fa1c142f480af08061b240668d3104ba230c51f8e1a8e0b161c355c1fd0cda29ec70a46538936114c03345878b0e07f46b4458783fa36842f486c90522161c0fe866d080628fc51a8e1b1c3e148c0614627946a387a2f4c1fd1c25161e2c381fd1b4238546b48dc502ae008c0a38e131c360a4443545ab8c7225646dd41ed814200f415581ec8b0f07f42c38da11c2a35a47098d3102ae0a4412e87d51c35161e0fe8da11c2a35a4709803d02ae0a4470d87d304b2265a2b6c7a500cd133e050896a83fb13940fe4433815e100c78a43bd88063e821a6c099013e356a0fec0151c8607f42198403002a38cc36480af0cda0d3400e8f151b920ef4292804508b63e3c7ae8411090a286c519434d814a05243648045015e00543368a0d158e27cc22d834c88d33d747c785230ca50d36201834c886707f400a866d14f638fa20bc2ad082e107a0fec0151b4e07f400a872d0806027c72186c91c66018c1dec9e31c890dbe02b82d2869b39147d08e4880c70aac0a480450936116c7c7816b0fd21ccc208840d01f203ec28d8063099e10cc42488cd077a1a4440d888a83fb00544f28e3e83c71b240fe40679002205c3fd4015802a16cc00a856d00ce0dbc1a6802103c610fc6a5434d815a100c1a6814500563c546f0434d9d0202940f1843f1a960974022866d0f4a1dfc035880105523d5c1918a031d6a18ec25780cf053e1aac3a2834d060510fe21f81a50a011056196852b12d9078e056866d082a1194234859d03c5105605684ad06ee078c20a456d80ce0054056836f080616cc2b68db71d021b242d58d4b01e237842c385bd8556116c24d816b033d16ae1558045080609740358393100205ac46a8a3f090a3ad407d81b70fe9139e6d888351d2d1146052845085bb12142be8760811f052427d84e70e09019e1b7801505ba16ac0338403015a033433685e90042023c51a8d50811f02b43134067815a100c066866d1a820974033808e8b570dbc00a80ad05ba00ac2018f150b56100c066890d029201143368403141a27cc51a8de68b5702b401584031e2a37521cac6c906720dec18142dd802a02b41b783950b7a17a43d180450cda100c3d58a3505ba02946de81e1055616ac07d47ab815a1494022866d0ced1e8e33686278446019a2f4c525029202b4022834f8cda0d3a2dec0a5015a011433684030bd2008431389f30b79189e3d48f7f0d92189c31587fb1a49189e3d48f7f0ff6366a2f4c045014a19b40568149141a27cc20185bd946a36f46f38a090c5635421cac015015a0dbc3368403072a023c0a4804513e60cb43d5880b1b5d0e566d78dd5013e18ac4ed8d40869f283433b4015802a0d3c1ca87691b05116e40b8801055a3bd41a98eee872b0d3c00a80af06de100c1ca80cd0c450e563368045015e35e40a48a0d13e60e546c4434f802a0dbc1a787690806116c6a58e8104ba230c2c3c9e31d69116e057840301990d3e00a836f0cda011405780230132052450589f3158e205c2018a35069d0e56336840314690d3e7438291049a278c75f42219efe1ac2033c04513e63dfc03341e98c723ada0f3c6391d850796242896c835318e474c408f946a3a1a00ac36f002a36bc04786c90806357c1a788c3147e36e2047c36f142e00546d789d50d9219b46db8d5f0b3e261401182910bf2023c0a289f71b35023e02287a5102e093438f8db8802b285c00a808f0352360c2cf807913bd06a60d48d4b0b3e01e44f341a984ba2472061c045093617a4126408f802a0dbc2018d411af2097422d89e31d05005650b89d514420dbc00a814503ca0a440a2800505561b240228403123a23244fc89e304b608844088817102a0c8c0478f071ef20f4c3d183030936189c20880fb01f21a3c1b5855903d2079c0d4820f030a030c2de839483cb1b243368d8313ea358a047c6c91bc63ad402481a10b3e26140bf89f6802b26cc00e80230d9219b46c1859f03ca261427b8771105e17e400a8519123604ec6b1895b07ea3624191858716c6055404749b3808a26ca510ca1713aa0dbc513899b008a2882513ca17028a))) (q (q (ReplayFast.packedGroup 6 0x8400180010292266c6ea8d41015614940668f1f1d061e247b7842b090a3cfc16286b30b75032605580cd0c5e011c096874703a20c8c1df80c90fe50a7631f829c85eb00844cd81371a810bbe00a850300c60bd473f814905de39f44478dd485df014c31f8dd500822982064c2a9129603cc06482ef0cbd0bd600a850300c639fc2c580a7009e052417a8045141627b430488670fc23a1c068833f06d607140ef81970a321ed217ac0c31cf90b66081837108761e1416c862480c70054031850283ab199452b8a4d08d61ab40ea42818926028c359863b0556227c408884d050a1a6414042798cca22a43b1877b0cf109ce3568a10818b18f4062422187760e3a0ddc3cb130d06e63e685ea8297124450a41239f46067a08dc78110aa2852031c123008a046c03181b9014e052a0dcc11b05e9052e4ee8405107a1fc46dc412380c6046c4ab8db2823700540318123023600840a58d49013e00f40dbc9e7080a1fc441e8d4c8297046c09180630042255c6a3411b8246018c00a811b0372052c24981bb0d8e09741108a1e8297005403181230296046c0dc818b0e3e0974203823505a20b2c73f8ead0556126c3fa81b7151506e66a484930376350208dc14b0246018c00a814504e6097413c811b0e3e1b1c75180e71bc5046e04f803d056a12540dc811a84f3255c74f4273828a1b1c139871f04f109ce0a28272837320040b58f2901f606e438d42799aae039c69742738d8e09cc24a81bb1a86039c69442739aaa039c69641ed888e10820a5c12300c600540f6809f007a1dfc77c814b04ba24fc7ab83230e8e28720a5c09f007a052c6a441ed80c6255c0f64221823609e440085191e5213e42be871a843718e46f24203947e378a0a5c4931059048e09180630d8e005410d82210406124c0c584070d8e101411a814b1baa078451f82d1059615d4545422180c60054363814b1cfe377c2de871f1d59086e03180150436124c0dd814b044205146ea42218926027c01e882c8437018c00a809f007a1b1c0a5821b0442377a10dc6c7080a28fc10d42038406019c2be8f8f112e13e210dcdd9106a3a520ddc09f007a06ea091c06312ae018c00a818b046a048c73e8ddd0556078438f8e9f05a20b2c7518495151506462a0819083db00f404f87a50d8e086a0dec1450bad06ee15581bd03da107c0dd855e829702ec363840501e218a4058814b087a04e43c2413b892a09ca091c0bb0d8e01240d0817f0276064205dc6c711ad018e0318db700c602ec0108d2500c602ec01180030002005409183ac87eb3ecc2f541b3892206cc22d43d98a3616dc1bf43b59e52116a091cd5f1b6a162c09b8d9b0a4a3c7c4ee8db9046a048a1d6c063075a06a46d943ad80c60bd600a8db4818b1c9c19483d90e25018e0318e810d921cc40f440638176005403180c48407124c1558202858f067c7d18758853f089411186fc84070a644a8821d109a3be449f40638042008c36480630926162c0f18d411af2219409b8dd483c7264403340638d92008401180050e5a36046a48e7f00c63ab433487710d92101c31d81371bbe14944ad83f51d620c8c3ba8ac5072a0eb438980ed0e521ad4299854a80c7000c03141a9809a10ec31f8074818b031405d81a9002a078c2c5823504050a763af8a591a81080e36487750042008c0618a3f130e07bc73e8d7f1a8e0aa41638485026e2b141ca80ed05323774716827b043a078447241e38fb23a7a062c0bb018a06a20d9cf29142903163348021004618ec06286c90042008c0f88ea71afe351c09b89c11bb9031673e8d791a821d7c09b804d06de182c06284e2835306a40d980c31d4506ce034884d1df2088c08d41a9802a03060618e9e81770ed46db80bb03c600541da8eab092625bc02280c1028a06f46ed81cb063606a2060c0bb03c600541da8eab018210ac4b780450efe282c445863d03661c2c14f41b38c7a138428c8045092606cc24984e71d2e376c15a86910ed623820dec2ab037a3de407d81b7037215820dec811109a06f47c441b385561a840f681bb0a8902ee0f18015076a3aac4b782f50d92124c4b78045040602ec74d8eed055606cc22d42038d92124c4b780450c761acc74082ab00ce227c0b5881101f606dc7c440bb8d92124c4b78045080e08d416882cb01763a5c1558067036705ac79480fb0372113205dc665028a1b242498045056a15b4408884d01761134235857d037206cc2fc80fb151628ec19287fd0ff6376c3b8891f04061adc14e8fb68adb0ad42498f071df20f4c35486f91ea10bd60228a0b0efe1e9444586c900ce3a6c060842b09c2146477c84930e020bd431d86b3147e2b4444f801704b20aa41558f57130e376c19189a5032d0bd60338e97056a1be44c6419b8c7a2742091c6b30cca1b2445487510ec6293417a851506f619e40cd812307710ed60f183b5002a36d402286390f0623046dd43b5802a0ed40f145538c723b9a229c1490b1622621dec49b056a154a1dac6c902921fa403381490f3e215473f8493142906f60de8950811b00941b8860b011a17d409c84bc826f1b2401281a1009205fc09b891e86df1004012804d0035086e0338e7c83c7078c750821b03d1078e0f18db3051f100433285aa83c7005406181e284b718e475741e3807a3a7c3c184fb115226a2070cad10b42) (ReplayFast.packedGroup 6 0x142c2ed81671c8a15d407d4167859618e42ba8ebd01f7125407d41218b8614fc09082130a1207b207dc0a3089a157c4268f7901f605cc0b389c2842f110c10b831f0621085e10b8443063d085e3658193074639247228e4b042e38ca1d1c6391d8a3b0c74282171d790d1e10d8dc8862327746d342658c2e183c297834684970cbc19a84d701da0e8c12541838306271418882648a77040c3e580b0857703b415d88ca8a630ac447542a3854608ca0dec1bd1c9501860d68060842f085c15885190c260fba102c02f040903f6242852880531004026802901fa006a030c95700c1048631e81208a431afc398451b807a22fa286c3590e3113ce2008cd889730b8c48a4365828e12e2173c36505cd12c6258882289cf0514405418d8c1a063226dc99b1c65135e7e18922855f17b415744cd8d861b3225ec0a711e51096202853c82df136c0b744138d8a2b12031c21900c506de29781b685af18fc4a641bd8c723b12073c58f037901860308e650886140c6d782ed0a3218fc02c87910646238c22186cb01ce3752153c4730a05085e24a851b15fa21c2030c4430d96039c03085031ba639d42398dac842b20cc0df82a705c2232a0c6c5c7042e2aaa030c05910d219343c8870f05da14bc3658061031a20dc10a841305ae1a5c33042d788261934212869305ad109626686a2842b01643268425042a195416b869504a5085602c864d0dde13ca030c64d00b21e4419a832f05da14e443487a10d96110c0308413097a26e44c584d713762aac10a88630cba1b7c38c88330d010856326805905da14bc43486cb09cd0186434864d00b21e4419a832f05da14e429786cb080a10941b884350f9204143e3821513c22a2428685c70dda25dc7cb865104a6018434042158d9620dc3c88335065e1e840ed82148a37283c4428af089cf20dc43144c39c8a3924247c2b107dd085638c8253042a196a241c6391ce111ce1ba857888b7212c12f411b814e052408d44478bce0a1a21fc43f01d9105e235892a83d735e44fd8d408373149c38481eb03710fde29385eb1f661ed21d8c147111d087e3bf87a51df2087a1d7c63d0dfd0a762158918836f18fc29c897a82d3121409f40e191f20dc421d816881930ab425240c18afa1e62031c01500c6140c06080e101920084011800300020a741d781b71a910ebe0708023002a018c28180c1019210144fd8d811336008414e86c702ea1c7c6c2429d880a0a744fd8d7f0c7e10ec05d81f281930084011801d0006360c6a58eab01923a0209bc3230a622042064c9fb0c6a29bc75081370ee203245628395076203b43f98eb505c222541d740c99bc229bc7508eb90a5603240f443bb8c7236521dac521082d0ebe1da888681c303841d780150a060eec1fb86c702ea22c450e43f78d8e101445883d9947e22b21ddc8b104b50de6055801a82eb029c022849108b63e3c7948ef705b61132099c0a5013235ea070c133075e030400a85031d02352c12e8eab014e1b2402284070c723adc3a880e106d63ad422d87f50f49038635986650d921d444548763149a0dec1bc867902ea03821aec0ab11dd09e612c885c82670054031850301820ebc75580471d0209e40a281331bc109e636480a7008a1e9422d8eb503d21acc33286c90ea229341bd837901c20d7413c43af81860ebc31c88b11d490ebe0608ea082d3129c31f86c703e614fc0b485950b9a19943a786730ea50a7600e862314de351a104c0371a81030614e80c104120084011801d0d9200542818063077606cc1fb83af07b2188a21fc2bd0d6a18121ecc6690d660d744f343af81d2011c09983d9087e27ec09683ae87631dc43648446875f18ec33483af07621156291845487b30054281858b0ee213940748d630a4a18ec2038015075e1acc7aa854f07b223f417584830f610fde3b88d851a9a011c0998de30a4a032445643bb8ee20084011801d1a92360402381331bbe1494064825a876318bc35983d90a6620a2104c023003a005428180630762082453781a90c45082601080230d9235fc6a389fb025a011c099820907ee0eea223cac5072a10843f943f78ee21b2407486b307ee2b141ca860508430af407643f789ca3a9c2a7852707b323441fb88fe877700044de8ea287633a7c5378d8085eb148c177c5650f6a1f0c093c48510c211ac782838e818300540318503053a030436480c3024e28fc1dd8017008a00dc02082099a8e04cc6ee4127802a018c281829d0182049c018804505de030c031813305e9049e06186c9014a05243c08ac710ce200420b8ea3024e162c5198de2824f0524052858b0abe123c4f686090fc208243648ac71002105c2ef84c30f02219c09386390f061ed468783d8824f1d1c19f8ebe818310843648771014a1acc51f80c1002e01145638801088e35240998ddf111a049c215848507720ec42dd444784ba3d5c31c83230e8e3aba210c6c9014a03040228ac708b63ab21e5c04f02650d76364874703a21d8c52683bf06ba06fa1ddc58b014a0524563855f0bbe205c1d6c48508d60e3a099c0270d9206840bf891f04f604cc044438f877214ec3d842ef8b161b2405281490186377402084570abe0bbc24286b308e63a9a17acd47138e3a8a177c0a502922b1c40084171d450a7600a850300c60bbc01087711cfe0bd414e8e7d0b16)) (q (ReplayFast.packedGroup 6 0x2b1c40b853b0a7238aa29dc0150cea392a29cc04f015e0cec0e6864111ea13e4318867681f334dc6d38dc90936028407c40f78d8a18f420180f68a1f199c4f0442f8cce10b632089e080e7392c6e4836f0fbe01443c68e49005600742928d3718fe320c6b8809b0fae22340e98365101a228c217842d092e16bc03986d506fd0ef67258da709360ac428781cd01a238ac1b5863d0cae0ef4408452f86d6074228ec6bf06210b3e23d8d711a6e369c04d849b05620b3a287c4f90a3a392227cce430a463922223c58b10c909862c58149007202a400f82610fae177c3cd8817088d138e1b58942886f12444a8884d1df212cc57e843689bb19043d044d3864619043c844cd83be1464262423986d627640e241b3892215942c58e31036612cc3648238894f0dd435740f981f2074a163c49b05620b1a07cc03909360ac402f87591f4603e2250c49b05621472244c03f0086366223dc03f0072348a167c01f059d11de04d8d7288cb162c2814377815e0ddc38844398936025c0e9411f8ed6047a21bc2ad1ddd10d633386b087d3051c3a443c58e4e0f121f0c52b10f10e8e022849b056a14721b7c0390086349a199c14510490c7e24d8916861f1b2c40d888b0617126c3b342df8936284216bc09904c90abe185808084cb16344f642399cc60dd4702415d8666057210dc01d11710806191874683b7199c057837708ee11920dbc6cb1bf637246d385bd1c6506366d5876d1b51057e3658543110613e20a1c5890277172c2af41398b121db41f485470d5d040635985d10f61032621c87b080c302c403040bb8b1218fc1f0408b804e0134008860b08760dc416c85f509c6187c04540298052140a058c60b0dc21c1c16b408b8ade185c045408d938a02c2030c0110c1610ec1b8872314be1b8413a85ff0312023408040118272018402984cd00c2014c365863f0d3a06dc29c82650176032400884b50276050a064c06100a61b2c31f869d036e20bc2be821b035a02fc3dc80c906e208e42428e731bce39246c48eb1008205144ca40c9835a03220aec30f05fd0326365806100a6032431f869d0a7206dc0af895700c2014c365863f0d3a06dc0ae82350192050a0afc4b500231864365806100a61ee4287882f0e821724008861c82871864365806100a61ee4287882f0b921874008815f0b260c0c10083ed06fa042c1f2814282bf2afc40f815f061a0d141f283c70286042a0aec15d12ae0aba0aec0c900c2014c365863f0d3a06dc132813b91ea04ec19a81db0c7e014c47a832f0a1a03b415c87e481c3014c15c84b90fc9032603082df11f2182c28c80e1019238cc7228e4b10f23722064c60b0d9618fc0ae806106e2129c0c6848501c2146421d88f910e6086c18f836f052218e40648ddf1bc637a415682830a050326020832d019221e40758ebc81933acc0648ec086df358c6c588791b090c7e31f8e831d1237543b6832d0e12283c12c889d0cba158c356868c85db39fc0ab8e8285bf018430580e104720abe10d8e2b0c720c7c738423980c221cc4f841d9828a0dd450688bd03b1086e030805304ca18fc255870d108a0dc429c847a842b27bc2fd817683e702a40528e1683b31db44b3415d80c2014c0ae869c8323199c2da415d8a7214bc03084dd03e501860d68060829f025c0508d668277244c2ed41398c7e17ba030c0610d96045e33381f0820b128421a893081f727bc56e874a80c30184720806101ca096a07bc6670c6d02e62bb865a810736040118e4080c306b403080830c46040c22180b08107020c3658192810706b405c808300c2110c10b83a301f6015c07b886d0afa140c08280210a7a152c6a641059b92152c72240f780c2020c05c821701f6015c22180f70a0503ee1d186cb0886133428180f70a82180c4aa857d055e22ec07d80631c8903de1d1844301ca03dc010821b1aa204ec6a640f79b92391409d8e4881cb22c418f40b981061b2c03080050002110c326805905da23d439782450a320c8c55f82170a0614f433881e102fa1f4419280b913ce34da05cc0030002008402f8e45092a03da041c1ad0c7e020c026818b032213341b786cb0d3a14bc29c80b9155620bc2b0810481731b2c026869d0a7214644ab844300c20074281831f03160644059857d1176169c2d685c902ba06641888347000a000c00081e114261f443f0884f12d20704225844d070a122408b82df0fdd020e026818b03221b2c221864d05da23d42978539066a0cbc041853b0575020e02686cb0c9a23d4197833505da14e4297895706de020c555882f020a10dc09c89310172134c10a814f01c9020e02686cb0c9a23d419a82ed0a72018400e8443137622ec3e385c903b226e40ae83131262020c465823901c9158621b813910ea055405c454b83c21eca2a2c9090dba209a29fce2b004635da29ec90d1b91147e72580211aa5059e0b38d3085670acc6a045099a7a007c6bb44319a82008471943a38fba38aa18ecd5f003e349210bcd250042369a109cd63003e34aa0f6cd53003e362a0b9cd51003e36220b3c01f1ad104862c7851e80c306b403040fb856a00f438d87b3109a077c77c84311eed021618e808480c3255c030821710da14fc4aa86cb02420c42030c21710da15f4266804d006214fc4aa86150d96018411a840102420d1c51f82cb0826) (q (ReplayFast.packedGroup 6 0x3912070c06f00fa200c0708e5480df05d421a850300de266416180510f1a25d2037c26300a21e3455a83bb00de39f47518ea7082226a428b8ddc80df01443c6840b095e07cc35d806e895f14ec73f440b8c5e18d4122854f09c6149447e406f80a21e3403787470676138c1b2802309ed0eee7548eb31d822924763406f80a21e3427a840b0776365c03784af1a410eee20584b1077513d61ba88af0b1a05245148552895b18e476e443582ea01443c684350a06141c16186471c82392471f8e330a46001c27a84850d0d10d672c8e631ca2381c2b2898300c905d6028878d08061f7c05782d3003a009c03d843502ea15040a4858d0a863a1c73e8d791a82148c04c84ac8a8716340a480a506ea150c7518d7f1d4e061e25381870aa9150e2a18d85145236222a1c4a7102e20543eb85d91a9a15546a845418806190431c850f1c3905d60ba8e32886b3aa47108e891aa63b1c0a480390a46283421a4133814e04ca29dce8307aa3a1a205c3750046129c20588168a73026c7c284a68a0f019471f41758fbe01ec71f81751c8913e62c4803489ef3604278c7931b09138e6ef8de307aa379a269c58906c913260328e4e836f163c1ba876d036e26ac2428689055224c45e886550fc9102e0538f291eba2b1c2058528812727ec055812d004a23dc06f86e5012512c624881b6895f1244204c94f050501be2c581490072008408d877f07620eac24884090f2e01bc6fb4089825a009404444ad80720eaa254cd891d8e0a440a944a781361322244c9e1135111ee31c81bd1d86387474284778b1a0dd405289aa84a7190440c40b98172197203dc64700f5043e0a3810e80f702bc25782c300f6117a087c0430a4a1ef203dc051021e01ec129446f8b4a02bc30884ad112509064ff824088cf125401e811a88c702a423b44378b1a1042213c52710f110461ba88e687af12a46e88d991b86275c6e743c18d7e045a138c66708cd038602c878d00fa396471b8e570a062a8c1ba876d04e2239c15486071b9501f602c878d0c9a29c42da870d095602bc318893111ea15ac19d881f0a9a03841eb85ed00fa118a1dec04b12750e0e31f813a869f0f8c1a7437989c20b6c2af434f87e60cc41b7434d8292140a1a0c1d1068d0c3e35f8346849f111c281411f869a11bc6b240c59dde031408f87fc8367202477b4185814e06120c6c5650a05027604e801f0abd06162c58f1e82eb390c72584f91c921db427a8dfa80f3206c0f18847124101960328e4480e71d1c2bd81890ce101967198065080e01cc2218491049e0b440d980790d8e140c0c58175030a0ac40c682cb0de6371a0c6c06502be01e20c2c8b1062101e612781b300e6019403c818d1c561b2c21b88130309063624480a9131214441884079815201e415884431b92392c090850280f312244c48d9900f229e419e864b0bee1b8c18840799312101c22182d1092203ec0c68da90a562edc27880790621093e039844300ca093c363830f02be093e365824f08860c3e71581750a050b3e0a28502849f056424884431c9639240db8502847300741bc8622836701cc0d98064836f1db42c784a68367110c365850302ea08e20bfc49b118e140a0afc64107050566028878e82ab0cec26283490a32138a03fc6cb00aa0cec342818b031e055427b807e81270e6c1be407f8d960cec34283490b260c34258837c80e7019472080731b92056400e807f1172369c1588093036e38aa049c8b91b4e126c3678e491bf6048c492407f800a39046e4807f1c9605fc00e8623125a214c69b80430fbe369c24d805f07f60c940b588411112024c20886911c9214643b58aa682b339046e4815f1b4e1da40ac8e4b02ff38ac1f080f71c91057e24d88c71bf505667258dc9008601443c78e490a5606cc0ac81451bf505663c78e490f0222942698a0e80ff1da42d982ce80e70564032840502be392403f8e2b002a392c18780731b4d01fe365833b06920dac03f8769130a369c28c894280ff37ec19d85930092392c1be831f07822ac40bf8da700fe22e20acc06502be39243658d370072101426e8e2b002a392c1878da7015e3c546fd85a907ce0564213423989ba38aa0d9c0a51bf501967228e43036601947198dc90086149411c8e410152093a11ccdc9004e22e46d382c71bf5086e0ef89cc8367390c719821b08860194054834f0a0605240a5858b0366214419f80d10f3608e2172c0270342012437082750bfe0d0417280888437086c7204255834225e210dc21b01ee01942018e3b0a460ef471480151c7a0e8c12a43bd869e019210dc21b00c90dbe43b89ce843715041a78e2b008a00541de821b008a18ac6b8809b1bf63e1429d434f86761b82157c03f0936141a12acda500e702bc07840659c8a38cc039806506de02a47218dc90a4a093e78f858b1bf5019603984910886390c69b80390a06052c2b2811b109a39247838ef9081a019450181cd1c5503e62c484b280e7093c7208e431b9237ec29280731c56005429d82af1c9501ce1b78dc91c8603e40578525028e1f7c039801d069d093e720824f08f6369c1de80151c5607343dd84f909c5093e29c8e4280df1464027833b098a07d40fc819900de0964560824f04aa0d84316859301d914e629c8541829237ea29cc403015e013c00d801d1a6e37ec01c80a5141a) (ReplayFast.packedGroup 6 0xfc04b8023004202c429180910c8e19ac134829b030e0ef41228d6900fb01f439e41878cd60084201863913c2353a048c097004600840588031030e0242058cd51009602c2048c0210a460a6c1c683bd05ca02421c6cd4d03ee354a14dc4db077a10c204bc031012e0a6c0a488dd07590a6e335864708060a6c4f0803f0efe226c7838639071a3b0a1d6c149028e3712134c647080609a204bc031030e025c0a48e131c42387c1d68e1a812f0a6c01f86091e0a025c7638ebf1c3e268c7434097853600fc291809707de0eaa23cc149028e384c70d83b31b89025e15784790142025c2be86d71af10fbe760858d1c350f4629184551d0e0ecc75f43818702211c183c9250a561aa477041718922101c0b283070a56153c0d98bb702e20f4455943b38562126c01f87bb06d60ecc2668942875b148c0fb432f82921e7a0fbc03f094100c60188003000a07dc15f89b11d42012c36783bd1d4e3a7c73e832f0c8e0a3c754858907de2184782884f089a0eb422543ef8236263c6ee81f58a3206840fa432f9d4e36cc751849505ca377429387c51c290aee2938a0683ef00c4010864d00b207dc0ab8723042e10c46a580b71a62162c45987ad0186147c1ba890f12d20aa4303853c851f1b247e1877111ea0cbc15d41f780b200c40108061042e188c2188d4b1a9a0ac44d780b70a0612542c58225053102c64d78d888123008c26d82451ac635a421b8d8480c302440304031806202c46d9411b828e07da058c05900621e341478dbf1b5e165c6de8db713ba1afc28b811714be366c6da84f91a4900c60588ea10162046c01881cd1d52377473e85991c2900c605880310c8e046c7548ea7095e26a474f8517014616243738ddc8573027c2c684748163100401886470162095e49c81e8844308844ba40b18062055c02c84010c8e046c15c83ef0b1202c451f82570552243c28140b18e46055c0588d4087df055c20086471272096a15cc4010c8e24e40de403185723a8415c811b09ae123c36281cd067a0fbc3c68ea300620c0c1b584ad0b1225f44938dd6895b3a2c6f58147099d123e15c811b09ae12b431c848f1dae3b2c76a80a30b12145c3738dec891f3a7c2c4897d0e3621341e9848f0a2e3a3c5788eda891f37c42478dd6895b0fbc28b84ac89af0ae432084af8806143c4d4447b8806143c6f743ef9d263b647668df311be389a15cc4af08f6046c15c8ebb1d6a3aac75c8e81156a123a15cc11b08f6018415c84d709ea13dc2c483ef1bc6145c45643ef891e0fbc6ea850d8552181a27bc1bd0a2e37a227acddf0a2e096a26bc3bb156a1b9a15ccebf1d620ae46a8447b823612bc23d811709931afc0f444bf93c207a2257c6c50c9111ee08b86bf143a22b4158847a8237061c08d864705fa258c3ec8e9f1d4237747538e7d1156149c43387b50a0512a602c89a68237061c320896301863a7c7518ea11bba125401d811b0a05116629388e2886b392c17c8e4088233cb429184850e790a9601f82a484af191c12b440b8a4a02021efc4930ab50eee05080a31cfd04e609c8a1c829f027c0a7429b81420a6a1d4c9d5029d0e7e42388a507190a3635986630f6219ec4a3894107520a321bcc493014600fc1bc42dd91aa0b7436b438d807e148c399883f0f0d0a96051849304dd06d63d88679054a06d21bfc49b03a50dde24987c486873ab475a84471bc50be6249852884af0d0c12b42f1946204e20f7c76b03dd09d602a89ae83131acc25f40b1869a2602048c0110162182c13a86e10876297c0c48091136e18ac1784273828a21aa0eac665092a0ac405081d505160d441ef881108d60f4c1398a18857f00846a342b990fa140a129c0231ac5092e0118538848b008c6c541db802239f20dbc49110dd05d624883dc80f7029c2c7807a8273101435e8a6c806b04e40ba8034827300d43328138830f19047b041758c8e258c33487bf133201443c68fc304a61acc28684d70eca0e7c33d413980a21e34364864104a6092c47a40fd80ca38d2070c0211a9502de0108d48812722a4289851503b616741bb407d890a3cb203acf29071901be2bf837e806b014401a806f0f72200c03a85031d0219343c682150266098c75d8eab1d7206dc75a4075914e01be01a80750a0601f4028878d00de3a0475d80510f1a098c05b86bb0c5e18d412288f50a9e0cbc19a875d01260384764409380a21aec01583750b1e024c47b82f306fa0e6c24e40e19dc23b8c6fa876d0a56240205bc3750f1a02dc7678d8d1446061c76840b786ea1e3475580e1016e129a070cd910962364a05bc8171e5202dc75a407d806a01d4281826300a2393c72f84c91546266471c83750f1a0cec72e854f1b9a14ac47e8b9305f228fa03dc0fd08b101d601a87df00f613243ef802700a2100c35d8ebb1d4238647408d4b1b0602941ba84a7102e1f5c0a281e90a2e3782037c2c312ea266201ac0510f1a01bc3dc864d100601f4281813301c22ad40ba83bb00ea22cc3d482b902723a1c4cd8dd5006a1d7a09cc14906ea12a409c84a71b090ae6028864d11661ea4401878d0c0e0cec15f82a905720dbc310847b1d050eee73f8eb11d5a36041ba818682eb04cc3268eb31d12362c45982910f520a1c29781bc81c301bc03e82630a061ee409980510f1a1934401821501c239247198e4b036e))))) (q (q (q (ReplayFast.packedGroup 6 0x390c01880330a060164326804b0676181c4b182a9032a2a8c48982cd0422131428c8ef310c2213c722809f1c92039c0348e36809700c40198e450a0601643268e49012e0c8c47a86c91546012c29e8431086e392a025c09f0dce012a04bc0970a7a39042938910812f1164025cdcb10fa349a019c0590c9a00c4025833b04ea181c4b184e907520aa445a8105042a050437d83cd098a14640198e5b1c0239746ba8e391a72397c08c876d06ea254a019c623012e392408f8e031a7600cc730411f9bf6039e4e98e4a812f37e469a8e3d006700cc15c404b8062391402c8031135e047c3118e330562012c7008dcd1aea34e40a281e100760464403877e8097016401889af0c4619340258f6107ad012e7b08dfb0b32392a018c0310096048c025809713ba145c6cd409781ce00c40258097002227746d98db51b72010c05487f0824710944ee40e7809636ba070c9d51b3d02c632386cb080a06aa025c04b019200c2025c0b1009600c40738615067a04ac1a4851906d603844a18de281cf038401880b10096057c07384dd1bc5039e0c581551b8a37a418f8de681c300c405884dd1ba902c601880b102561464070804b067a0d241b589430d9e2074018804b01620384095851901ee140c0a280a1030d02c605880e1009600c428180e70a3214ac24f857d1d7e078401f85311d61039e02580b10a06038409180e71d5a3b042c7856681cf012c07080b10a06048c75f804b01c202c4281812300623ab424986a9120e039a091c49b0562048c09c40b181c2012c01881710a56387c75f852b01621b6a0b8c0a1007e057c0b88e1b028a3b041ba824b1b0a0ef46a6802102ff0cac46a417189360ac409c8841064a067c70f81f71c4104ae19e8349093e04ac55340e1806205c407086cf067a012c3658503056e027c0a2851902fe3a546a2802106f105fe21882ae82e303dc0704139807e2bba070c0e11d0d02c60118021016103860258031002214ac070844309261aa416888431f22039c07d852b02ca00440c5850303c2139c55c8ab306461bd443f8a99156e2aac371889081cf0044168852b02ca10147e185450a06069c0f084e715722acc19186f515320d2455b88910dc619043a68aaa81c339fc01886670271012e018804b01931b2c03fc405147d012e025803100220322025c04b088600c403f80e10a0600440738ed91dae3a3436784730042355a073c1e10076004424a80e7004205c42c7867d0a620dac1ed8e9081cf125446380e71d2505c60088edf0d9e3562070c03100fe1bc407d80110096110c168818b0a063a8c0f08011092a2ae43b68ea880ff057c018404b809600c4008807f09ba37aa064c4dd1bb901fe018801100fe18e4320847a809700c400880c900963a7c018801103b605c407086cf057d05c60c28170809700c406480111d3e1bc407d8011031605fc0118021009607840ed81b306ea3a8c158876d15222a841668c8a83670044754417f802205fc70a8185814200ec00881450f4a205c0c2829110d6054c76c418580223a8c050803b028a1e9440b88c71346121446a8d8e82ff004431c82f11d1d05c60088e1481c3004475340c980223a7c00885b31afe26c47518e7d1c2a0a4413940b7890214d40644091828a2832025cd33077a35aa018c031012202dc6db8eab02e2012c0e6818505fa378474082a71d75012e3238eab092605fc070804b051e3aec70c84091d0105fe0bf8de106760b04103836f03d105fe75c8eab0a560b3c2704171806202dc6db8091080e3ad41688171039a37840c2817f1d01061636780e082e33aac75a80a3007e3ae40c28ebb0eda07546f0852b02e206cc4af80e083ab145c0f441859d723ad40c280e11f861dc413681d51d723ad47558493080e059429583070a9e2bd4420821d1e0a0d4474041859d6a06140eacde107663a020c2c3810a0502de0488031016e36d40ea8dbd039a366c0218525028e06146dc82fd0e4a36fc2c483ab0d9e085a0c2c1cd1b36149402181851b4107566da852303aa36e432381f5000a085c025828f1b7e140c6d7898f10c2089442d41f583aa36e40fa8d9b06760b04103836f062107d61d88da083ab12442b28da0816f024401881d5039a07d405b820d08a6140a106c2fd039a3acc6ef8e7f0b32140a0fac1d5039a024401881f5016f083405b824f0d9e14f2127c493000614944a286cf0a3d02de36780b6841b0084367880483eb0734281809f08a63ab41bf8dde83ab00c401f8091041a00840ea82bb0926093c0028ab50a061d843e28d5103ea379a15dc0031cfe3ac4759850309ea07fe1ba82ba83ab08340108005006200fc04881d5058e124c0ff84650ec107fe32381ff1aa10b1e32380b703ff012c14741d5841a0074048803107a20b1c0ea80550676258c3dd862f0a06006c1bb81ff016d07566f18ddf1baa07541a342c78062024428181650686111c1638e7e841b00c4048820d05c90be6249894485cb00fc55a8503065e027c4f688551d620be4763429b89c637a2106c29b0c8e258c22a820d1bbe114c05f420d828e08342708eb0841b00fc1dd866f11363c1c10681470d061cb440686e70e661e1c2ae85af0932123421583b70e3a233a14dc3bb07a211e40c3c4e1055e3ab2048c0910806199c21681e88123024404bc403085e2772048c0f70062) (ReplayFast.packedGroup 6 0xf9c0ce81191b09007e1fa811a8003051409e803f0002007c25e802f062e08c4119828b0e42027c53f812304b202342c480c111420272060cdbd1b3627ac22b408d9bd20fa40a9401f827a051401f8001097a047c0178317046208cc145808d009e030404e80371a8e007c698409d84b21f4c04e80e38292209204ece1b1c2a12d404e40c182463aa46a98037156a38840a48382811b00bc18b809f1b661004046401f8c7e242a000c02f062e08cc145823104b2000400f87d301c61c84017831704620964119828b00021f4c04f801f018229fc10983f71a6103060178ea71b7a354475f883905420302071c02f062e08cc1458123023e351c0f68d4d00ae19144858166807f051425e8123027a1c84022814f007e3b14761858913da387201fc13d024605140a7802f062e027c119828b046209643f584bd0e4200fc0a9858906ca379c6cd8de301fe001a01fc13d024605140a7802f062e027c119828b046209643f58045097a1c8408f81410b1200fc00389ed090a368404ec0e31c3500fe017831704660a2c11882590fd61c846a88ce3007e052470f403f8b1201141238a0b110202741d584ff09fa1b6445e8373090e00fa0a0cec70a4605040a48e20829f00bc18b8233051608c412c87eb0e42048c53f814e82a737a476383f70371053e00f80051aa635340b98589000e148c3e0812709dd047e18b811e828b048c09e802f062e08cc145823104b2360404d809f1b6a29fc6a4801f028a00dc74f87d31d5a2ad470b87150a3211d20a2c1450292385a0a2c7211d62148c022812302832ad41d5413d805e0c5c118825904661c840918e7f1d0235e47448e87097a16240a08e7d027a05140298e1305ce05241fb81b11baa0cdc08f82ff1a8218b409088b2828b100473f84bd0e423a1c7408317005e36bc3738dd5011b015c046801a82833a1c74081231d12162425e8045027a27b4709413d94fe0aca08cc2a901eb03d41dc876b090a2ad435740ff890a038e07383b8805b046401688d501fe038a09cc1eb1b5d04ce73f84911d0504ae56885770529027e118809f0465048e0178444810b0214050809b1abd048601b8318823305bc08c411f834200bc11989c50542173a08cc8d501c626b436b4105855a124414c40f5930e039e025802f058a0af40d882a281c30aa425240d7827a154206ac777130d030604385ce816f02dc4158a02816f162477840b5826612f470b40a38b123cda04fc28b04b21bf2045c0a50665022631f808a810b053c070407d848a392a03cc0110d4901a6008856880c3011c04440558d720572025c277010900d601a8030807719ac7b6400f9b4e00ec0078e42807f178c39b400f80aa003c2908e32801f00fc71f80c3007e38fc01e804b1c6618fc725858900d2003c03080a300f201f426186c503c61254722407d8c7e1004520808b0c460a3414587f880f318fc02b82d90c4604ea034ce330096392c2c4814700d20d1c18484c280d3051c1a3830900c2012c7258589014600c433186b3044201e4242844d00d2215203cc6b30cc618fc12440618096110c1a6863f1c9616240308503035201f402b8079068d01f64598e450f5219d471940798062391469b85750b05018601584430802140c0d48079068e0a34145806080f318fc02b80b711660a2c3d481531c65018671989f9065a2904724404b9c8200fc71f81570806012c0568e4b1c6603dc7228e4905a6109c02b83468097392c025803f1c7e055c0188e3301ee39142ba8e4913a637ea01fc03b007e390a02cc66b0c76278201fc0311c560164030803f0926110c0c685211c7500fe01d805900c200fc03280590eea03043ba85670a320ca201fc07d08860d342498443007e01e472440978b12078a03ec443069a019432186b90926110c01f872700fa2a8c4328f6f12c2374203ec0650c86028c24985890dee219428c87171b9101e6551876080c3016472080650c76100c33589e080b3015402c8015006201947158e330502390202cc05901ee00c401d80591c86019432180d51546052404f8e4b1c8e390421a8493088e20844288dc90db2176454380d080b300c403080650cd600ec11080591c9201943598e43073e01a63d48e2b1c6635c415588c905f63e22030c03b1c863924720893d1c95017e28583a080b31acc23f81b50dad01560188e2a8077004406485068067124c3658078806300c40198e4300aa00c401d4055806600c472180c900c900ee0088e3e806700c40198da70d8a00ec03286491c7d00ee17e8055007614947258e33014203bc17c8e4080ab0bf419e864b007638fc7258e3302ae22dc72082a9024202fa01dc1cd1b9100ce0188da70062392427280330c8e00c4034803b007e02fc1ef8e408077139403e80690066191c01880bf0076392c6e48e411c7e38cc02a850d121d00ee01880690a06052404f807d04c62a8c019864702ca00ec29381e10dce3bcc42f88611ef22ab43f0817d02f225a40e08323064e0e1403080590e8622dc154819f01ea121405a805f0952035c3068abb0e8e16c203ec033006219a432384f31c7d01a60198069012e00fc3358647006238cc2918dfb00fa392a04bc0310066055c71f406984d200ca030cdfd1c6a07fc7284033806600c46d340338062019471f8061006201940198e3e809702843c540338062)) (q (ReplayFast.packedGroup 6 0x94055816702660cc41be81bf0736044a099c59302e104c609686831d7202cc074854f1bc214ac46881250d6623fa095c0631d72352c12e803f1bc204ac0f486bf069e2b0c1818315066e10844ba412b9d72018c6a5825d007e378433181e9069e1d1c19b8975037e0af4263403f8a5617ac30d8415007e1ffa043c0630d8a021c75a82ad092207a4393863d018a0c8c2fb4087810e1d540f441278d6621dc13d84c0810f049c4fd802503d21acc26084cb04f6021c18d87cf02b5049e36280ab000208d40f486b3147e01542608017017b12e413e400d9d56018c75d8d830522003475c80bd1d6a0ab40db824c817b018c755800d1b060a4405e80e109920c0a070c045064603844ba40bd9d56360c4ce800d017a352c031829100020dac25381e90cc61afc045825915a210f4080839901eb08a41be40bd80c60a4412e81e90d7e022c253825f06d60aa44ba8302811720444078ef90fee3d5c16a8226801b360c148899d1d56003475a808b1bc2072c068830506d6129c40787f703d22164113400d85220034126408b808a360c148899d00c63aec0458e18802b00ec0008507024e005449780011c8638fc72485230a0e39041778502802b00040938e491c7e011401d8e430a0e02f400a866b029e392c31684111bf502f60008e431c7e141c09880bd01ea0f2c69b40f5800239047248e4301ea35c429181451f7e0c8c198891f03a20af41dc813302550516000836b04c2140a05ec0011c8235c404d8e431c7e392429180451c9616240ae8001028a026c002898f017a036a0aec4751bf504c60008e411ae2026c7248523046a372408d8e4b02623efc4788357068a0b140dd4131813600041b585030b160ec43e18ef3017b02f4369411b828e00042c4801f023626fc3c4825910be188c2158aad008e11f40cc87e2824f000401d850702ba03bc05580010a0e190c3628e431c7e390409381cb067e03441cb8131025a059c0b887750e260d8c21f417186fa059e16283c3018d04c60008e410a0e05bc068836b03960e5c02780ab0002141c36282351c9625e42c4836102a2004c0a681a301be04bc098827d08822b420a8c04f01560542093c0011c86372400081710a4a051c0548945131e049c06d415d8002141c3628e3f0076390c0a78e4102ba059c0e580d1072e0f2c023825482cf00046e4816702e3392c0b7c3950ee2104c21f41678a4a051c6b8809b02cb251406d848508d6104c49a414f8806053a0aec0011a6e188c6b885071c7e39040ae8dc901a20dac1308dfa82bb026c36280450002051c292866f024201b44338323131e0c0c725836b140a08dc20f409d809e027203fc58b13d901ce125835311d900ee01d80e5015e01ca03dc56309462352039c4050a220c6c3388073019a0da40e4406b91860f8412e8d2a807701ac202815d015e033403f8001002a00ec49788ad0c7206f476186d70afa0f9c70e403b80f601fc0aa86cb080a00ea0aec6cb00d6101403f815d13f60f640318001055a18e40de825b13523b0c6c3845b02e9057603f807b1352057406488ac82bb018c15689e70c7209747578ec51d8620c45014155915a050c3ed89e680ff1b2c000807f0a0d054e7608e1b1b0a378c148808a80d703dc035414f800200ec283406b880a000403580631c7e3e84032406b81ca1dbc361840500020fe4283806b13f622b428189df0002008c228834680d700043b7850700d602a412d406b8002141c4d488ad055a00044f3825d00d61fd40de814586ea140a0a1c0011b0e18e46b84133890a04ca09eceb1052e3ab2099c25912d9046624882ad01520464408884d11b2236c224411f8926211c42a86a905b6254208ccef91e0e011420682790725044e055879c82133a0473f8e7d1d0e384c09985648197011406540ff8b16071207ac37b066e3efa073c1f11cf9032e01b8d42818335fc6c28d89055a148c120409f9d8201ec1da409d8cd6033c22f81fb0b8a0424237408d808a272a03dc0451391017e1ba8f05109e164403d405b8cce29ea025cdbf028636d2000c1ad000100b60d2861700bd00361d7881080030c5c000802f001a29c40168e81013e36da016c001001a00bc538812302ae1c8418b804b011a00b2025c2350aea012c04f8dbf1b3636f42138db880973a1c6ea8e8914023a0a016c001001a00bc538815700ae24b404289eb046a15d418b802f022608cc12c828b047a1ff478282851b5e3a0c70982b30292146a006c3170002100c091802f005a3a0475d8ea1013e36dc0578f151bc21c8475c83e1001a3ad2016ca7f013a000402d8001015e00bc18b804b046612740168471074a08ac138405b805e08d402d892d005e0c5c0258233093a175423883a504560774333867908c2183430c8188813b0c5c000802f0866027473e809f1b650276000809d005e10cc4f58721062e048c04f8dbf1b7a00b46d08085063a099204ec02f08661c840918e871d1236bc29183a31d0600bc2198daf005a0e7c159832f1c25023618b802f0466100c06580f0801b039c5164001805e00342828000807f10ac24281fc8003000401783170466048c75d8eab0e423ae409e809f1b6e08c455a8e1905ce0dd41f381b11d6a0b1407a4001824604f401783170462096439081450002362c6c48589013e357c00f8d63023e347c6b4803706ea) (ReplayFast.packedGroup 6 0xcb446a825d03c9015603180af0806011431c805901360a4402a826708360c8c12e80cd00d71d1c6a74055880602bc02a8433003a018c0228ec101c6386a02cc0451b1603041008d8680ab018c022805500b2379c6f48de3019a01aa02cc06300aa008c04d8147043e054a02acd891b1636142138d62808f24bc03180af0806011c066809c808f033c2be800d008a115431c80470136008c1d683aa808f100c02c8d86801b02bc201804500c63aec75c800d1d6a0ab40238d8313f6352c12e823d00f61ff2023c2ad01360a44133824d064607a440886670d7e0f4c18183dd06d6121450d89aa801b19ac201863b097d001607b800380c6003400180051d663ac40238ead055a11dc70b40478006001475880631d660034022863b0cc6104470b4013889e14cc2a44005801a018c00182350026013c0238055000a02ac08c812d1d7e3b0400384851e7e04340d083cd05920b8c0304005808a018c0028ec71d82362c2918291049a179477b4005815201142c4800500de362475f829102090156031800100aa01f405589fb004a04b431a8073066e0cc40de8975037e0af408980ed07360db203ec0630002362c148863b037a1afc331893901c200640398593026a0bac08040558d06017403180e90b1201544fd812d04c6234c09480778d66240a039c133060501562c480a9008a001402a89ed00db00042814005815200140118d890a4613bc098886106d63c141128286808f000c0068063008e01b47638ec1079e354a036c0a9008a1624039825d004201dc0368ebe80ef011405b40739aa20f546a6406f8b120f54036c9ed1c35011e00980a9001a018c00180450002011c0a0800100c601140238589015201b44f6850280db02a431d8e1f0292017c30440558c72018c6c48ec3052203843a34047809e008428f82391aa218bc31984110715004e054800d00c6000c000854f00260a6c023806f00aa046475f832d01a9011e0318001017a011a009c4550152018c009806d13f6098c47e85891d8e37a419680d500dd01b60548063008a01b40378d631bd20a440718dc480df2ad41b2406d80c6000403e802304a6046c6c440138152018c0008013008e0c3c0318de90b121154341820304c623f2023c36500da16241968ec68027018c0008021121a147c6a88223003d000e00980030eaa096a001c00d00c6004c0228ddf028e14940018ead055a10646c0804713f618bc12d87270bee0c8c0bd829d01e5011e1568525028e018c7598ccf19a601146a4825d0c72280c09f8801092e122c7c78f5d0e6a13ac277855d00dd000e00680131bbe1b14039800306060ce412d836d0e4e0372001c6430d8a051c2928047000601141b581f3025501ce32186831bbe149436286f11a92097412d8727027a233c21582f71266170403b400380060dac0e8825a8007000c292825b044a1d1c3938137050d011e02280010be63604041841d00e610ac3854013801a004c043804701a20dac0318001011612cc2c487550379022e3aa88ac808f02ac05486c5008a022c1818323013e011c09681191bc6035407a409f8d8a000404f8de3068e0ab424880c48117018c054836b0116051c292809f02323b042c480db0dee1e242358485085612ec79f811d14e9027e0318001017a02a40a383650b12027a05ec021121a147c3c98d4c810f1b14031808703960344027839712f20684022875502a9021e362808706d60c0c19180bd1ac6099c6f140bd8002021c1b5863d0289021e000806300aa0114043808b9bc603e46f4405580fa008c278825280271b1400680630002190c04580ab00aa072c068804f072e25e41b5836102a218cc0098755029a06f42c486b301be251c4628777037d015605580a90d8a011400080550ba60c0c1918339017a011c09680d5024e03d60a3852503a6086c47d40d5808a018c1128223094a3d5c15488011e7e3e3c79484850eb225442c48de8817b0c0c191835700c6000405e806d068102f6486851f062614942c4894501da043c242812f057a044202ac0ab01520114031800106d602f44fd8f11004a04b407a812b1bd2162406f834700aa1c9c14a827b0f9e14b406a88768257051c0e9875b083d03d6096802506d602ac0318001000a03d46f4858901be08940e383ff0a0503d632180630002149407a812b037903d60548945090a1cf405f40bd86d602ac34186c500c6000411a814f01ea0d1c10180550e4e005c05e829481eb02a426980f4829f02a4002890d0a3e14942c48945084612140f7412b80c61de207ac14700c60114000851f03a6296c20f408b81ea022a06ec27b01b903d60e580d1072e018c00087550cc61acc07a89468117190c36280010256022c1b585d306060ce40a28127824e0d1a0a2c131076202fa098c02303a2277a045c00100c60114362813104a6358c14884a7011621641a341318152051c292808702ca01f2095c68301521b1403180010c4604ac1b585d306060c8c19c806d04060d1c31986b3098221dc26582e911d21354080406d808a051c292866f06ca01b42c48d528257018c02280010c46021c6b18d2b0522129c12e808a810f02a40a38365049616246c5400d80c63aec755800d010e3ae40958eb509623862095c063010e04ac4fd8635026205141818301066e07a44ba82bd10ed05164fd8635025a))) (q (q (ReplayFast.packedGroup 6 0x1d417084bb022611ac0e38e6b014e162c0e1844a80f70fcc1f2812d002e006401284b905c605b447481a1021612ec2fe85010b36058203cc06b00e218d417f827b07e60f9403080770b4606843f94077804a05340894075825a005c00c81810fe501c631a807105fe01ce039835b06b20182039c3bf004a1a7c0768399022501c6096801700320e5c038852d120a03b2038c36106be0182037c405008e39b2033c0170032019a035c06b080a011c0e8848280d710140238e2a80cf0f1c1e4810a80b3000c73e40478c5e011a00fc06700b2007c02bc05700610166035806f1b76016400fc01f1b5901be03c806b80d636b4000800f0c72019e0338dba80d70044018877300ce190413580b900d6259406984de80d71f9c2b9872a80cf019c116803080cf36b40018dae80b30d5401840578ee60cf453c8251069101360008063001d012e01a86470f41011e038803480830144102403d806a38a201dc40f131d00ce0218106805300e4005cdd301e234f2004c009000603bc73f40098012000c00586b300c63a2473e8589143a132c215878900471d546ea400b80061dbc7404009800600160008e32800700cc001803b00120014026800b005226bc0368149136a008a014c005009a0a7c6d089af004706a46da400b800600cc01d800910e6001620087b913d6008c01e800b0142001431f8028807b1ee401189eb000218e401e81470292010402b89af0a0500f610f8005136a055c6dc402380020a7c10b4005936a00146da4009807600cc0318003080200f40268009010a18e402c80230c7e0dc4081808905b23e744f4845d0082051c4da804a808337942908d9a8053143c4ee4009800600cc01d803d00c600041b884ab0012011c7594009800600cc01d803d06e212ac47c80091d5a06a40144009800600cc01d803d0c72019c305851906e212ac242843b0c7e0a44011809b009a0ab41268811101e3be41e987f70d1e1ab432e865904b20d9c20d822704760024020830506461bdc6ef89cf15c61342033cd870d7e045c6c081a91ad100f6200803d13d618e402c806704ba247420d8dbb1b7218fc49c40679a4a14846a740599abe14846c3403d80ce00dc12e803d00b2106c456874703a20c8c1b5823f1df6129a02ccd8502860ab450186bf0ffa045c78280591b0100f631c840102ae191425a806b007a25fc20c406b9272361a033c63900a6018c2008d531a3e353c148863f127206446a68d49055a09342c48811102e0a6477c8f5d090a05dc035851906460fc44c7403b8066018c00180110076019c75d8eb503d2386415683710d7e121408b82831d55019e00180330076004475a8d4b03d20ab401b825d0d7e08f408b87fd1d563c1402cc52f0ae100ee00884010c8a095a019c0030066000402d800e8067000c0198001001e014c20086bb0c7e00042318e41001e014c0618e4b0b1200ec01e813b006e34dc023c1a90a0500f6000834c8077188c0d48dfa8067000c00880011c850056015816303ae0df2003c747000e19c42bd8027157d003619f8046800f074418d80eb0a221a6c0b140038002000c007800700660034001800700661484000800f002a00ec31c81e90292387201dc40300c60004365881b111618e407b8a3f0a4206f4456830b1d8500ce000800f00c608d46df8db3008a00cc6db80f71b7a148c01d85751b720904191874713b900ee201851d147d00ce0228001001e018c6df8403046a1b2c0c58da101ee28fc6de80fb059615d46dc876d07ce16a4548857d035e277418a8a890dae077452140078006000400780071b6a148412d40078002003c01d8007001b14844d4400780c6000400385210379001e01984930a42003436281e9000e079a006c03309260aac01e881b00ce078c0068847111605ac2c285810c9e1aa41fd82810ab23ad410782de807736cc01d8db700b2011400281491b410016000800f00c636fc054821f000a36e202cc001001e02a44ee822504461d1c0e8832306d625247ab403b8002003c07289dc803f000431c800e802b0a7c4da400d8926025a002c0a90019000e01d801500c6000c7548ea1003e3a9c0028ea3055a11dc70a400580060014201866b0c76122200fc0f7000b000c75080631d523a7c2c480051d4e007c75183e71c29007e00180631d523a8474f80a9000a3a9c00f8ddd00b226a435f834f0cc6004c023833712ea06fc15e838901da0e741b640598006018c7548ea11d3e02a40028ea7003e37742c480011afe0a444d486bf0cc61acc0098047066e25d415e83a7082e0db2023c04f0b260c0c0cb81f906f9004e35986630c76004a00fc589003e088c4df400580063a7c75080630d8a0014023833f01a226a402ac63d0789011e75182ad015202346ee8147043e26a4112822f0e8d001600180050eaa26a2002c0031d423a7c00280b30d06018c754858901d22904023812d04c6234c0928076808f37740a3808d0152018c75482bf001b09bc3c087a5090a215440b838f08d60252002c6c500c63aa42c480a91afe0a4400281cb067e0344027859306d625e421484a706c211ac40b8075126900160318ea91afe26c4054808d1bba051c20c8a5b04dd000e0018403000a0034023805513f60d74031845500b20ab4039806f1a56109c6a940739aa201be46a825d02d1016675f8de31a9a) (ReplayFast.packedGroup 6 0x3a0a00ac0070432004450e8019003600d40068431008a10cc00a85028037001c10c8035001a10c4022800f00c63a2435c863d0e4e0d2c73f8589003613ec375801f08561e2401d89611ba9007e0038035033629cc265401b800e086401a800d008a1e0c281400f8292384a006c00d003e0864014400d8042019c35f8e6b0036007c006802703a20dac73a8589032635dc0078e6e804f001c20086391ce21afc7328021001a24a473a8a3f03a20c6c737836b094e20542ec855500d61ce2010c639078239c2006c007043239b40068e0a803f001c736401380b2001c00980351cd1004e00089711cd1002e0058a7f003d002e00480210026140c00380350015007e0038009003e00d469e401f8012010469e4013800e002400f80131a7d007e003801f1cd9009600084da8013008400180088043008400180af080603346a04021815e100c0668007015e100c69e80570069007e00383550069003e49387b91b5900260088e7f00123a0c00d8017001e002400e800101fa018c00381091cfa3a243c980230049007600081a90c7e10c423382090b16029c0a4813b00a636ba00dce65002f001c009c9710069003e0368e088013002473280070012003c4b8803c801f001c10c80351cc90026000801709b610c4059805d00260064026800f1cfe3a2409c801f000e3a04203893d00123a1a00bc0010a06006c05a8017000e000431d801f1c72003c71a8e371ade052402984b51166048453e401b8002006c00e801f846a198c03386bf01cd007600787b91c69006e0008503002f101c02280110012005673f80211d0d00467408007800e00443b780170022006c00a80031ce2010c31c8064802f1c84008c02d002e0d540088ec30c723922008c017005a007c1aa8031008e009c008801d00a2198c323804b13320b0c02480d701b2127c2f8899e80a300b400b8355008e140c0218015004e01940de88ad0962096a016c0c900590126365802700920e42016c047002a000c0218027005a137473a8e6b1ce6382c2588e6e805b007c02380150086009c41d81ad00ca188c2818347037a18e4456825b03b23b0a00fc047002e00b400f825b14c63902016c0b1002222b45318506803f014400a80430d96007c018811f0562060c3d4857106d600b2028c40500a21aea023c6670d96101431b8641002f019c0d6804e802b032400a80471cc9005600b81ad00220092003c015000d011e0238043000208d40648065002a019a023c001008603240328235000e019a021c043046a015200ac02703a20c6c3a38511077e0052021c047035a005c00880431c7d009e09186c70022101402f815f00c618e4013405f947e141a02bc0511ee101560088e7d000639a2027ce2b000638ca024c01110fe01a2023c0111cd1010e00889a8806700dc579402d866a0c0a014c00b1c15009e4588e708043029c03f401d804e00b200dc15900ad005e0e88747064200d42028061000e1aec018400d8186002e7348e2b001a100c00b80ad1cca029446a86d7090a15f400d80210e06002a00dc6d70afa011c6e9862b1a7a00e44f6801a802f38ac00b863b0806007200bcd77013214fc2018e2b1cde399414880331ba6005c05780431cea00a407140438a7e35dc7378e651c5600cc6e980170126019a019c6670292010c21c80911b5a02bc01940479cca010c2928149014a05fa00bcdad0806005c24d8e6f0c7638ac00ec93900cd005e2018e2b002e011c00e8f5f0fb9011e6d681490f3e211c399801b81ee39ca00bc7ed1b5a0524056853f1cca1e7c023884706d61ccc0688e72801b39a40a48e2b1cd6162c0068dad0fda114c22384930ec21f7429f8dd31ce601244fe8016801b399473580a71cd20524715800d1cde052c248884d10a221542b28f070f361ea473987591ba6013c19f81cb01a20dac07f84a70ae2077c6bb82a9032e063c54e80ab0a6e006c063877d09b212da006c00d1cea0bd40b78e72801b1cb402a863b1cca017c4308081081614642918dd31ce61b1400640558e5a38ac73783d50f2639cc6e986390d8a0cfc06880551ce101ae13f8e7280cf18e47388003143901860288030808f38ac1258d76804b2874283401b803204542ed4019802627ea00bc0250036004e5128405008e005c200801900d6000c009806f00e201cc096806710f60d1400480fd00c604b40338405008e18d412182c907da01841708077060101ce00184011cfa0134001840508062ad46d78e811cfe21946ea4071802601ac00184030c5e02fc31a830306d601cc038804d080a3a246d78e8107fa3752038c63506060bfc00b801900e212e41f280610fe624dc03b407380d6000c2008e7c80df0c341f583f307c601ac31a82ff060201cc026837c802701bc068806b000601d4719840300d6000c0098e7e80eb01ac00184051d0101be0358003080a3a04035800300de38cc03580030c6a10040318013067e002402a8a1c802710040018e7d0806101403182630c5e02fc2c581091d0e148c00988fc80df01ac00184031cfd01ae2018405008e39ac201862f017e01ac03a8405008e36b403c806f02920dac200858b1cd21fb424988990ec23e9473981df067e082a03ccdad080610042028dd31cda39ac2238e6880eb01ac1b584030c5e02fc2028047004a01c41f2806f029201e4179807b00c2)) (q (ReplayFast.packedGroup 4 0x1e5435387a51002121445e80330c720aa41dc8e830d161ba439d83870b71002e00380190016004c0048219006a0034008800f002a35e46a08daf010a048439f8a1d1d060d2c1cf8e868033001c00580130012086401a800d0196004400780af1a82097450e801b0cce3a1c2348801040208fa005c4430016001c07480090022003c00a8219006a00346a082ed010a1cfa005c05b1b5d0026003800b00ba00440078219006a003400a802500c63a2400c8e7f0176004c15280091b5d00660038403043200d400680631d1200546bc8011001e009400c8daf10ae222403386bf01ee28fc08b8e871d060c2c0094019800e086401a800d00ba0022005c00700ba005410c80350032021403386bf022e002a00cc0b5002b001c10c8035001a018c7448011143a0054009863f00323a1c00e8daf003e39fc17689a111aa1db415a8d41090a073c019401f800e3a1c2008219006a00340318e890b12264c49c8e82803b00543dc80128033001c00a8013080208640088a1d006a00341a582971cfe3a0c00e8502802b001c10c8011001e287401a800d00c63a2402280151b5e0064743834b1cfe16244328022803324f40104015800e086401a800d002228740318e890032350412e801b1d0e148c00f8dd500560052010c2dd1cfd007e384803f0eda) (q (ReplayFast.packedGroup 3 0x2428280050002001c0918e7506ea382a003c02f000e0014000800b1cd635dc04d8e6d024639d4494800f10c20c5c119828b0bba205c3d38e0b0526023c3da400f800e00147368f05109e164414382890146113439d8739051611ac34587570cfe39ba005c007000a199c0008e6d01ee39cc005801302ae030c53d8e6f0aea39d423b8e0a801729fc003800101ee39cc6bb8e6d0a1234f401c81231cea0b5c7054009800e00d40274003800600160048017000a3992004c0071966004400a800b016a086401a800d004a00246a0803700c6003c7448e7f0b1213b41d58557195e09bc2f08d790242215404a85b708da) (ReplayFast.packedGroup 0 0x6005c006800912e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32228 : (runProg 6 (evenMask 217) (s32228,get4 s32228 0) p32228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6691 := (m.poolC false [54, 57] [63] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  intro h34 h50 h74 h77 h85 h89 h98 h116 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u74 (R u65 Z440 65) 74) 89)
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s32228 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z773 u77 77),Z5033,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6026,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2457 48),(R Z7404 u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z184,Z3820,Z184,Z184⟩,⟨(R Z1063 u17 17),Z5212,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨(R u118 Z1970 118),(R (R Z6362 u34 34) u98 98),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R (R Z7645 u34 34) u85 85) u98 98),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z336,Z4692,Z336,Z336⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5414,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R (R Z2158 u10 10) u34 34),Z6620,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,Z3026⟩,⟨⟨Z544,Z4926,Z544,Z544⟩,⟨(R u32 Z1520 32),Z5707,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2303,(R (R Z6993 u34 34) u98 98),Z2303,Z2303⟩,Z3262⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u50 Z898 50),Z5068,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1812,(R Z6110 u77 77),Z1812,Z1812⟩,⟨(R u112 Z2482 112),(R (R (R Z7452 u34 34) u77 77) u98 98),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u1 Z206 1),Z3855,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u118 Z1139 118),Z5267,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2004,Z6424,Z2004,Z2004⟩,⟨Z2834,(R (R Z7734 u34 34) u98 98),Z2834,Z2834⟩⟩,⟨⟨Z360,Z4763,Z360,Z360⟩,⟨(R u74 Z1353 74),Z5540,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2202,Z6729,Z2202,Z2202⟩,Z3075⟩,⟨⟨(R u74 Z593 74),Z4944,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1557 96),Z5771,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2342,(R (R (R Z7072 u34 34) u77 77) u98 98),Z2342,Z2342⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3645,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z962 u17 17) u51 51),Z5112,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R Z1866 u98 98),Z6156,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R (R Z7523 u34 34) u98 98),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z270,Z3874,Z270,Z270⟩,⟨Z1192,Z5305,Z1192,Z1192⟩,⟨Z2029,(R Z6480 u85 85),Z2029,Z2029⟩,⟨(R u113 Z2930 113),(R (R Z7765 u34 34) u98 98),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z404,Z4817,Z404,Z404⟩,⟨Z1403,Z5571,Z1403,Z1403⟩,⟨Z2230,(R (R (R Z6819 u34 34) u85 85) u98 98),Z2230,Z2230⟩,Z3138⟩,⟨⟨Z640,Z4972,Z640,Z640⟩,⟨(R u96 Z1600 96),Z5836,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2364 48),Z7145,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3388⟩⟩,⟨⟨⟨Z153,Z3701,Z153,Z153⟩,⟨(R Z1014 u52 52),Z5185,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1918,(R (R (R Z6312 u34 34) u77 77) u98 98),Z1918,Z1918⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7563,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z295,Z4160,Z295,Z295⟩,⟨(R u96 Z1229 96),Z5363,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2074 112),(R (R Z6560 u34 34) u98 98),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2985,Z7799,Z2985,Z2985⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4897,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1451 96),Z5603,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2255 48),Z6892,(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R Z3184 u54 54)⟩,⟨⟨Z735,Z4997,Z735,Z735⟩,⟨(R u96 Z1643 96),Z5956,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2406 48),(R (R Z7355 u34 34) u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3512,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u48 (R u32 Z787 32) 48),Z5042,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1770,(R Z6042 u77 77),Z1770,Z1770⟩,⟨(R u48 Z2465 48),(R (R Z7411 u77 77) u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z188,Z3824,Z188,Z188⟩,⟨(R (R Z1068 u17 17) u53 53),Z5225,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1981,Z6370,Z1981,Z1981⟩,⟨Z2797,(R (R (R Z7651 u34 34) u85 85) u98 98),Z2797,Z2797⟩⟩,⟨⟨Z346,Z4732,Z346,Z346⟩,⟨(R (R Z1330 u10 10) u25 25),Z5459,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2165,Z6640,Z2165,Z2165⟩,Z3037⟩,⟨⟨Z548,Z4930,Z548,Z548⟩,⟨(R u32 Z1530 32),Z5724,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2312,(R (R Z6999 u34 34) u98 98),Z2312,Z2312⟩,(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3566,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z920,Z5072,Z920,Z920⟩,⟨Z1817,Z6118,Z1817,Z1817⟩,⟨(R u112 Z2487 112),(R Z7489 u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u1 Z213 1),Z3860,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1148,Z5271,Z1148,Z1148⟩,⟨Z2015,Z6442,Z2015,Z2015⟩,⟨Z2838,(R (R Z7740 u34 34) u98 98),Z2838,Z2838⟩⟩,⟨⟨Z378,Z4773,Z378,Z378⟩,⟨Z1377,Z5544,Z1377,Z1377⟩,⟨Z2208,(R Z6767 u85 85),Z2208,Z2208⟩,(R u116 Z3086 116)⟩,⟨⟨Z619,Z4948,Z619,Z619⟩,⟨(R u96 Z1561 96),Z5788,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2346 u77 77),Z7093,(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3652,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z972,Z5139,Z972,Z972⟩,⟨(R (R Z1894 u33 33) u53 53),Z6168,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2615 113),(R (R Z7529 u34 34) u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z277,Z3878,Z277,Z277⟩,⟨(R Z1196 u85 85),Z5312,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2044 48),(R Z6492 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 (R u89 Z2937 89) 113),Z7769,(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨(R u1 Z424 1),Z4824,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u32 Z1414 32),Z5576,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2236,(R (R Z6840 u34 34) u98 98),Z2236,Z2236⟩,Z3147⟩,⟨⟨Z679,Z4977,Z679,Z679⟩,⟨(R u96 Z1604 96),Z5859,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2378 112),(R (R Z7310 u34 34) u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3395⟩⟩,⟨⟨⟨Z159,Z3708,Z159,Z159⟩,⟨Z1018,Z5192,Z1018,Z1018⟩,⟨Z1923,(R Z6320 u77 77),Z1923,Z1923⟩,⟨(R u113 Z2718 113),(R (R Z7588 u34 34) u98 98),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z300,Z4224,Z300,Z300⟩,⟨(R u96 Z1238 96),Z5374,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2104 u33 33) u57 57),(R (R Z6566 u34 34) u98 98),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z2994 u114 114),Z7815,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z517,Z4904,Z517,Z517⟩,⟨(R u96 Z1458 96),Z5624,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2269 112),(R (R (R Z6936 u34 34) u77 77) u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3207⟩,⟨⟨Z739,Z5002,Z739,Z739⟩,⟨(R u96 Z1647 96),(R Z5970 u77 77),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2410 48),(R (R Z7361 u34 34) u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3519,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z5055,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1791 u33 33) u51 51),(R (R Z6062 u34 34) u98 98),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2474 112),(R Z7422 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z192,Z3828,Z192,Z192⟩,⟨Z1101,Z5234,Z1101,Z1101⟩,⟨Z1989,(R Z6404 u85 85),Z1989,Z1989⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7658 u85 85),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z350,Z4743,Z350,Z350⟩,⟨(R u89 Z1338 89),Z5508,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u74 Z2172 74),Z6692,(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3046⟩,⟨⟨(R Z560 u73 73),Z4934,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨(R u32 Z1534 32),Z5733,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2316,Z7018,Z2316,Z2316⟩,(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨⟨Z88,Z3614,Z88,Z88⟩,⟨(R (R Z933 u81 81) u114 114),Z5083,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R Z1843 u52 52),(R (R Z6130 u34 34) u98 98),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2515 113),Z7499,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z3866,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1164,Z5280,Z1164,Z1164⟩,⟨Z2020,(R (R (R Z6454 u34 34) u85 85) u98 98),Z2020,Z2020⟩,⟨(R (R Z2866 u52 52) u54 54),(R (R Z7746 u34 34) u98 98),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z383,Z4778,Z383,Z383⟩,⟨(R u89 Z1389 89),Z5550,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2219,(R (R (R Z6783 u34 34) u77 77) u98 98),Z2219,Z2219⟩,Z3109⟩,⟨⟨Z624,Z4957,Z624,Z624⟩,⟨(R u32 Z1576 32),Z5813,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2350 48),(R Z7111 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3666,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z984 u81 81),Z5145,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1900,Z6284,Z1900,Z1900⟩,⟨(R u116 Z2671 116),Z7538,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z285,Z4028,Z285,Z285⟩,⟨(R Z1200 u85 85),Z5344,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2050 48),(R (R Z6538 u34 34) u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2958,Z7780,Z2958,Z2958⟩⟩,⟨⟨(R u74 Z499 74),Z4854,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1430 32),Z5580,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2240,(R (R Z6846 u34 34) u98 98),Z2240,Z2240⟩,Z3153⟩,⟨⟨(R Z694 u10 10),Z4983,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1608 96),Z5865,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2388 112),Z7319,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3425⟩⟩,⟨⟨⟨Z173,Z3756,Z173,Z173⟩,⟨Z1023,Z5196,Z1023,Z1023⟩,⟨(R Z1946 u34 34),(R Z6340 u77 77),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u118 Z2774 118),(R (R Z7594 u34 34) u98 98),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z315,Z4384,Z315,Z315⟩,⟨(R u96 Z1247 96),Z5379,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2110,Z6588,Z2110,Z2110⟩,Z2999⟩,⟨⟨Z524,Z4911,Z524,Z524⟩,⟨Z1476,Z5658,Z1476,Z1476⟩,⟨(R u112 Z2279 112),(R (R Z6949 u34 34) u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3235⟩,⟨⟨Z744,Z5013,Z744,Z744⟩,⟨(R u96 Z1651 96),(R (R Z5992 u34 34) u98 98),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2430 112),Z7368,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3525,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z883,Z5062,Z883,Z883⟩,⟨Z1800,Z6074,Z1800,Z1800⟩,⟨(R u112 Z2478 112),(R (R (R Z7446 u34 34) u77 77) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u1 Z199 1),Z3832,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1133,Z5263,Z1133,Z1133⟩,⟨Z1995,Z6416,Z1995,Z1995⟩,⟨Z2827,(R Z7670 u85 85),Z2827,Z2827⟩⟩,⟨⟨Z354,Z4754,Z354,Z354⟩,⟨(R u89 Z1342 89),Z5529,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2189,Z6704,Z2189,Z2189⟩,Z3050⟩,⟨⟨Z565,Z4939,Z565,Z565⟩,⟨(R u96 Z1547 96),Z5745,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2332,Z7054,Z2332,Z2332⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3618,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z957 u17 17),Z5106,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u116 Z1852 116),Z6138,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7505 u85 85),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z262,Z3870,Z262,Z262⟩,⟨Z1180,Z5291,Z1180,Z1180⟩,⟨Z2025,(R Z6460 u85 85),Z2025,Z2025⟩,⟨(R u113 Z2921 113),(R (R Z7752 u34 34) u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z392,Z4805,Z392,Z392⟩,⟨(R u89 Z1399 89),Z5561,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2226,Z6799,Z2226,Z2226⟩,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨Z631,Z4968,Z631,Z631⟩,⟨(R u32 Z1580 32),Z5830,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2360 48),(R (R Z7133 u34 34) u98 98),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3675,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z989,Z5164,Z989,Z989⟩,⟨Z1911,(R Z6300 u77 77),Z1911,Z1911⟩,⟨(R u116 (R Z2675 u114 114) 116),Z7545,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z289,Z4068,Z289,Z289⟩,⟨(R u32 Z1216 32),Z5356,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2065 112),(R (R Z6544 u34 34) u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u50 Z2963 50),Z7793,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨(R u74 Z505 74),Z4868,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1444 96),Z5585,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2247 48),Z6855,(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R Z3179 u54 54)⟩,⟨⟨(R u74 Z715 74),Z4993,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1633 32),Z5872,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2402 48),(R Z7335 u85 85),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3434⟩⟩,⟨⟨⟨Z177,Z3761,Z177,Z177⟩,⟨(R u116 Z1031 116),Z5201,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1954,(R Z6348 u77 77),Z1954,Z1954⟩,⟨(R u118 (R Z2781 u114 114) 118),Z7611,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z323,Z4632,Z323,Z323⟩,⟨(R u89 Z1293 89),Z5397,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨(R Z2135 u73 73),Z6600,(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3018⟩,⟨⟨Z534,Z4922,Z534,Z534⟩,⟨(R u89 Z1499 89),Z5692,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2286 112),(R (R (R Z6972 u34 34) u85 85) u98 98),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3258⟩,⟨⟨Z767,Z5021,Z767,Z767⟩,⟨(R u96 Z1655 96),Z6014,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2434 112),(R (R Z7399 u77 77) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z774 u77 77),Z5034,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6030,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2461 48),(R Z7407 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z185,Z3821,Z185,Z185⟩,⟨(R (R Z1064 u17 17) u53 53),Z5213,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z1972 u98 98),(R (R Z6363 u34 34) u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2787,(R (R (R Z7648 u34 34) u85 85) u98 98),Z2787,Z2787⟩⟩,⟨⟨Z340,Z4696,Z340,Z340⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5417,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R Z2159 u10 10),Z6624,(R Z2159 u10 10),(R Z2159 u10 10)⟩,Z3030⟩,⟨⟨Z545,Z4927,Z545,Z545⟩,⟨(R u32 Z1521 32),Z5711,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2305,(R (R Z6994 u34 34) u98 98),Z2305,Z2305⟩,Z3264⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3533,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u50 Z899 50),Z5069,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1813,(R Z6112 u77 77),Z1813,Z1813⟩,⟨(R u112 Z2483 112),(R Z7453 u77 77),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u1 Z207 1),Z3856,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u118 Z1140 118),Z5268,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2007,Z6434,Z2007,Z2007⟩,⟨Z2835,(R (R Z7737 u34 34) u98 98),Z2835,Z2835⟩⟩,⟨⟨Z366,Z4765,Z366,Z366⟩,⟨Z1360,Z5541,Z1360,Z1360⟩,⟨Z2203,Z6734,Z2203,Z2203⟩,(R Z3077 u52 52)⟩,⟨⟨(R u74 Z595 74),Z4945,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1558 96),Z5776,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R Z2343 u77 77),(R Z7075 u77 77),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3647,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z967,Z5114,Z967,Z967⟩,⟨Z1871,Z6160,Z1871,Z1871⟩,⟨(R u113 Z2612 113),(R (R Z7524 u34 34) u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z272,Z3875,Z272,Z272⟩,⟨Z1193,Z5306,Z1193,Z1193⟩,⟨(R u48 Z2032 48),(R Z6484 u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2933 113),(R (R Z7766 u34 34) u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z405,Z4818,Z405,Z405⟩,⟨Z1406,Z5573,Z1406,Z1406⟩,⟨Z2231,(R Z6820 u85 85),Z2231,Z2231⟩,Z3141⟩,⟨⟨Z643,Z4973,Z643,Z643⟩,⟨(R u96 Z1601 96),Z5837,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2375 112),(R Z7293 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3390⟩⟩,⟨⟨⟨Z154,Z3703,Z154,Z154⟩,⟨(R Z1015 u52 52),Z5186,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1919,(R Z6314 u77 77),Z1919,Z1919⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7566,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z296,Z4172,Z296,Z296⟩,⟨(R u96 Z1232 96),Z5365,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2076 112),(R (R Z6561 u34 34) u98 98),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2988,Z7801,Z2988,Z2988⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4900,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1452 96),Z5610,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2259 48),(R (R Z6922 u34 34) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u118 Z3189 118)⟩,⟨⟨Z736,Z4999,Z736,Z736⟩,⟨(R u96 Z1644 96),Z5958,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2407 48),(R (R Z7358 u34 34) u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3514,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u48 (R u32 Z793 32) 48),Z5044,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1783,(R Z6044 u77 77),Z1783,Z1783⟩,⟨(R u48 Z2471 48),(R (R (R Z7413 u34 34) u77 77) u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z189,Z3825,Z189,Z189⟩,⟨Z1095,Z5227,Z1095,Z1095⟩,⟨Z1983,Z6371,Z1983,Z1983⟩,⟨Z2807,(R Z7652 u85 85),Z2807,Z2807⟩⟩,⟨⟨Z347,Z4733,Z347,Z347⟩,⟨(R Z1333 u10 10),Z5501,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2166 74),Z6646,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3038⟩,⟨⟨Z557,Z4931,Z557,Z557⟩,⟨(R u32 Z1531 32),Z5727,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2313,(R (R Z7000 u34 34) u98 98),Z2313,Z2313⟩,(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3589,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z930 u81 81),Z5073,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1818,Z6120,Z1818,Z1818⟩,⟨(R u113 Z2511 113),(R (R Z7491 u34 34) u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1160,Z5274,Z1160,Z1160⟩,⟨Z2016,Z6444,Z2016,Z2016⟩,⟨Z2839,(R (R Z7741 u34 34) u98 98),Z2839,Z2839⟩⟩,⟨⟨Z379,Z4774,Z379,Z379⟩,⟨Z1379,Z5545,Z1379,Z1379⟩,⟨Z2209,(R (R Z6769 u34 34) u98 98),Z2209,Z2209⟩,Z3101⟩,⟨⟨Z620,Z4949,Z620,Z620⟩,⟨Z1572,Z5795,Z1572,Z1572⟩,⟨(R Z2347 u77 77),Z7094,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3658,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z979,Z5142,Z979,Z979⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6236 u77 77),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2616 113),(R (R Z7530 u34 34) u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z281,Z3880,Z281,Z281⟩,⟨(R Z1197 u85 85),Z5322,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2045 48),(R (R Z6534 u34 34) u98 98),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 (R u89 Z2939 89) 113),Z7772,(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z4825,(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨(R u32 Z1420 32),Z5577,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2237,(R (R Z6841 u34 34) u98 98),Z2237,Z2237⟩,Z3150⟩,⟨⟨Z680,Z4978,Z680,Z680⟩,⟨(R u96 Z1605 96),Z5861,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2385 112),Z7312,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3397⟩⟩,⟨⟨⟨Z160,Z3710,Z160,Z160⟩,⟨(R u116 Z1019 116),Z5193,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1924,(R Z6322 u77 77),Z1924,Z1924⟩,⟨(R u113 Z2719 113),(R (R Z7589 u34 34) u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z308,Z4236,Z308,Z308⟩,⟨(R u96 Z1241 96),Z5375,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2107 u33 33) u57 57),(R (R Z6568 u34 34) u98 98),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R Z2996 u114 114),Z7817,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z518,Z4905,Z518,Z518⟩,⟨Z1466,Z5649,Z1466,Z1466⟩,⟨(R u112 Z2273 112),(R Z6937 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3211⟩,⟨⟨Z740,Z5004,Z740,Z740⟩,⟨(R u96 Z1648 96),Z5978,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2411 48),Z7362,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5056,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1796,(R (R Z6064 u34 34) u98 98),Z1796,Z1796⟩,⟨(R u112 Z2475 112),(R (R (R (R Z7424 u34 34) u77 77) u85 85) u98 98),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z193,Z3829,Z193,Z193⟩,⟨Z1116,Z5237,Z1116,Z1116⟩,⟨Z1990,(R (R Z6410 u34 34) u98 98),Z1990,Z1990⟩,⟨Z2816,(R Z7659 u85 85),Z2816,Z2816⟩⟩,⟨⟨Z351,Z4745,Z351,Z351⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5511,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u74 Z2178 74),Z6696,(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3047⟩,⟨⟨(R Z561 u73 73),Z4935,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨(R u32 Z1535 32),Z5738,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2326,Z7020,Z2326,Z2326⟩,(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z934 u81 81) u114 114),Z5091,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R Z1844 u34 34) u52 52),(R (R Z6132 u34 34) u98 98),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u113 Z2516 113),(R (R (R Z7502 u34 34) u85 85) u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z247,Z3867,Z247,Z247⟩,⟨Z1165,Z5286,Z1165,Z1165⟩,⟨Z2021,(R (R (R Z6455 u34 34) u85 85) u98 98),Z2021,Z2021⟩,⟨(R u118 (R u116 Z2867 116) 118),(R (R Z7747 u34 34) u98 98),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨Z385,Z4779,Z385,Z385⟩,⟨(R u89 Z1390 89),Z5556,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2223,(R Z6784 u77 77),Z2223,Z2223⟩,Z3115⟩,⟨⟨Z625,Z4960,Z625,Z625⟩,⟨(R u32 Z1577 32),Z5815,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2351 48),(R (R Z7128 u34 34) u98 98),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z985 u81 81),Z5146,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1901,Z6288,Z1901,Z1901⟩,⟨(R u116 Z2672 116),Z7539,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z286,Z4032,Z286,Z286⟩,⟨(R u32 Z1209 32),Z5346,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2058 112),(R (R Z6539 u34 34) u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2959,Z7781,Z2959,Z2959⟩⟩,⟨⟨(R u74 Z500 74),Z4858,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1431 32),Z5581,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2241,(R (R Z6847 u34 34) u98 98),Z2241,Z2241⟩,Z3156⟩,⟨⟨Z695,Z4985,Z695,Z695⟩,⟨Z1624,Z5867,Z1624,Z1624⟩,⟨(R u112 Z2389 112),(R (R Z7322 u34 34) u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3427⟩⟩,⟨⟨⟨Z174,Z3758,Z174,Z174⟩,⟨(R u116 Z1024 116),Z5197,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R Z1948 u54 54),(R Z6342 u77 77),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2775 118),(R (R Z7595 u34 34) u98 98),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z320,Z4448,Z320,Z320⟩,⟨(R u89 Z1281 89),Z5380,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2131 u73 73),Z6592,(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3005⟩,⟨⟨Z525,Z4912,Z525,Z525⟩,⟨Z1481,Z5665,Z1481,Z1481⟩,⟨(R u112 Z2280 112),Z6951,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3236⟩,⟨⟨Z747,Z5018,Z747,Z747⟩,⟨(R u96 Z1652 96),Z5994,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2431 112),Z7369,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3527,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z894,Z5063,Z894,Z894⟩,⟨Z1808,Z6076,Z1808,Z1808⟩,⟨(R u112 Z2479 112),(R (R (R Z7449 u34 34) u77 77) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u1 Z200 1),Z3852,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u118 Z1134 118),Z5264,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1996,Z6418,Z1996,Z1996⟩,⟨Z2829,(R Z7671 u85 85),Z2829,Z2829⟩⟩,⟨⟨Z356,Z4757,Z356,Z356⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5534,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨Z2191,Z6708,Z2191,Z2191⟩,Z3051⟩,⟨⟨(R Z588 u10 10),Z4940,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1548 96),Z5746,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2333,(R (R Z7058 u34 34) u98 98),Z2333,Z2333⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3619,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z958 u17 17) u51 51),Z5107,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u116 Z1854 116),Z6140,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 (R u113 Z2602 113) 116),(R Z7510 u85 85),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨Z263,Z3871,Z263,Z263⟩,⟨Z1181,Z5293,Z1181,Z1181⟩,⟨Z2026,(R Z6462 u85 85),Z2026,Z2026⟩,⟨(R u113 Z2924 113),(R (R Z7753 u34 34) u98 98),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z398,Z4807,Z398,Z398⟩,⟨(R u89 Z1400 89),Z5563,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2227,Z6802,Z2227,Z2227⟩,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨Z634,Z4969,Z634,Z634⟩,⟨(R u32 Z1581 32),Z5831,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2361 48),(R (R Z7134 u34 34) u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3378⟩⟩,⟨⟨⟨Z139,Z3677,Z139,Z139⟩,⟨Z991,Z5173,Z991,Z991⟩,⟨Z1912,(R (R Z6302 u77 77) u85 85),Z1912,Z1912⟩,⟨(R u116 (R Z2676 u114 114) 116),Z7548,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z292,Z4072,Z292,Z292⟩,⟨(R u32 Z1218 32),Z5358,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2067 112),(R (R Z6554 u34 34) u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u50 Z2964 50),Z7794,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4870,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1445 96),Z5586,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2248 48),Z6887,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R Z3180 u54 54)⟩,⟨⟨(R u74 Z716 74),Z4994,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u32 Z1635 32),(R (R Z5915 u34 34) u98 98),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2403 48),(R Z7336 u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3436⟩⟩,⟨⟨⟨Z179,Z3762,Z179,Z179⟩,⟨(R u116 Z1034 116),Z5203,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u118 Z1958 118),(R Z6354 u85 85),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z7617,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z326,Z4656,Z326,Z326⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5403,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2136,Z6604,Z2136,Z2136⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z536,Z4923,Z536,Z536⟩,⟨(R u89 Z1505 89),Z5697,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2287 112),(R Z6974 u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3259⟩,⟨⟨Z768,Z5029,Z768,Z768⟩,⟨(R u96 Z1656 96),Z6020,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2435 112),(R (R (R Z7401 u34 34) u77 77) u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3509,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z775,Z5035,Z775,Z775⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6032,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2462 48),(R Z7409 u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z186,Z3822,Z186,Z186⟩,⟨(R (R Z1065 u17 17) u53 53),Z5217,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1977,(R (R Z6364 u34 34) u98 98),Z1977,Z1977⟩,⟨Z2795,(R (R (R Z7649 u34 34) u85 85) u98 98),Z2795,Z2795⟩⟩,⟨⟨Z341,Z4720,Z341,Z341⟩,⟨Z1307,Z5422,Z1307,Z1307⟩,⟨(R (R Z2161 u10 10) u34 34),Z6626,(R (R Z2161 u10 10) u34 34),(R (R Z2161 u10 10) u34 34)⟩,Z3032⟩,⟨⟨Z546,Z4928,Z546,Z546⟩,⟨(R u32 Z1522 32),Z5712,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2309,(R (R Z6997 u34 34) u98 98),Z2309,Z2309⟩,(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3536,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u50 Z902 50),Z5070,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨Z1814,Z6114,Z1814,Z1814⟩,⟨(R u112 Z2484 112),(R Z7454 u77 77),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u1 Z211 1),Z3857,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u118 Z1141 118),Z5269,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2009,Z6436,Z2009,Z2009⟩,⟨Z2836,(R (R Z7738 u34 34) u98 98),Z2836,Z2836⟩⟩,⟨⟨Z372,Z4769,Z372,Z372⟩,⟨Z1368,Z5542,Z1368,Z1368⟩,⟨Z2204,(R (R Z6738 u34 34) u98 98),Z2204,Z2204⟩,(R Z3078 u52 52)⟩,⟨⟨(R u74 Z606 74),Z4946,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1559 96),Z5785,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R Z2344 u77 77),(R Z7083 u85 85),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z968,Z5122,Z968,Z968⟩,⟨Z1873,Z6162,Z1873,Z1873⟩,⟨(R u113 Z2613 113),(R (R Z7527 u34 34) u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z275,Z3876,Z275,Z275⟩,⟨Z1194,Z5309,Z1194,Z1194⟩,⟨(R u48 Z2038 48),(R Z6486 u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 (R u89 Z2934 89) 113),(R (R Z7767 u34 34) u98 98),(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R u1 Z417 1),Z4820,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1411,Z5574,Z1411,Z1411⟩,⟨Z2233,(R Z6825 u85 85),Z2233,Z2233⟩,Z3143⟩,⟨⟨Z644,Z4974,Z644,Z644⟩,⟨(R u96 Z1602 96),Z5849,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2376 112),(R (R (R Z7297 u34 34) u77 77) u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3393⟩⟩,⟨⟨⟨Z157,Z3704,Z157,Z157⟩,⟨Z1016,Z5189,Z1016,Z1016⟩,⟨Z1920,(R Z6316 u77 77),Z1920,Z1920⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R (R Z7568 u34 34) u85 85) u98 98),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z297,Z4192,Z297,Z297⟩,⟨(R u96 Z1235 96),Z5368,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2083,(R (R Z6562 u34 34) u98 98),Z2083,Z2083⟩,⟨Z2991,Z7802,Z2991,Z2991⟩⟩,⟨⟨Z512,Z4902,Z512,Z512⟩,⟨(R u96 Z1456 96),Z5611,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2260 48),(R Z6932 u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R u118 Z3193 118)⟩,⟨⟨Z737,Z5000,Z737,Z737⟩,⟨(R u96 Z1645 96),Z5960,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2408 48),(R (R Z7359 u34 34) u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3515,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u48 (R u32 Z796 32) 48),Z5046,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1788 u33 33) u51 51),Z6050,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2472 112),(R Z7415 u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z190,Z3826,Z190,Z190⟩,⟨Z1098,Z5229,Z1098,Z1098⟩,⟨Z1984,Z6372,Z1984,Z1984⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7656 u85 85),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z348,Z4736,Z348,Z348⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5505,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2168,Z6650,Z2168,Z2168⟩,Z3041⟩,⟨⟨Z558,Z4932,Z558,Z558⟩,⟨(R u32 Z1532 32),Z5730,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2314,Z7002,Z2314,Z2314⟩,(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3602,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z931 u81 81) u114 114),Z5077,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1825,(R Z6122 u85 85),Z1825,Z1825⟩,⟨(R u113 Z2512 113),Z7493,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3862,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1161,Z5275,Z1161,Z1161⟩,⟨Z2018,Z6448,Z2018,Z2018⟩,⟨Z2840,(R (R Z7744 u34 34) u98 98),Z2840,Z2840⟩⟩,⟨⟨Z380,Z4775,Z380,Z380⟩,⟨Z1380,Z5546,Z1380,Z1380⟩,⟨Z2210,Z6771,Z2210,Z2210⟩,Z3105⟩,⟨⟨Z621,Z4950,Z621,Z621⟩,⟨(R u32 Z1573 32),Z5801,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2348,(R (R Z7097 u34 34) u98 98),Z2348,Z2348⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3663,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z980,Z5143,Z980,Z980⟩,⟨(R (R Z1897 u33 33) u53 53),(R (R Z6254 u34 34) u98 98),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2617 113),Z7531,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z282,Z3881,Z282,Z282⟩,⟨(R Z1198 u85 85),Z5340,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2047 48),(R (R Z6536 u34 34) u98 98),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2946,Z7775,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z497 74),Z4848,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1425 32),Z5578,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2238,(R (R Z6844 u34 34) u98 98),Z2238,Z2238⟩,Z3151⟩,⟨⟨Z681,Z4979,Z681,Z681⟩,⟨(R u96 Z1606 96),Z5862,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2386 112),Z7313,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3403⟩⟩,⟨⟨⟨Z161,Z3716,Z161,Z161⟩,⟨Z1021,Z5194,Z1021,Z1021⟩,⟨Z1928,(R Z6324 u77 77),Z1928,Z1928⟩,⟨(R u113 Z2724 113),(R (R Z7590 u34 34) u98 98),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z309,Z4276,Z309,Z309⟩,⟨(R u96 Z1244 96),Z5376,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2108 u33 33) u57 57),Z6570,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R Z2997 u114 114),Z7828,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z519,Z4906,Z519,Z519⟩,⟨Z1474,Z5651,Z1474,Z1474⟩,⟨(R u112 Z2274 112),(R Z6938 u77 77),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3222⟩,⟨⟨Z741,Z5006,Z741,Z741⟩,⟨(R u96 Z1649 96),(R Z5982 u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2428 112),Z7366,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3522,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5057,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1797,Z6066,Z1797,Z1797⟩,⟨(R u112 Z2476 112),(R (R (R Z7444 u34 34) u77 77) u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z194,Z3830,Z194,Z194⟩,⟨(R Z1119 u54 54),Z5242,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1993,(R (R Z6412 u34 34) u98 98),Z1993,Z1993⟩,⟨Z2817,(R Z7663 u85 85),Z2817,Z2817⟩⟩,⟨⟨Z352,Z4746,Z352,Z352⟩,⟨(R u89 Z1340 89),Z5520,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u74 Z2181 74),Z6698,(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3048⟩,⟨⟨(R Z562 u73 73),Z4936,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1544,Z5743,Z1544,Z1544⟩,⟨Z2327,Z7031,Z2327,Z2327⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3616,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z936,Z5097,Z936,Z936⟩,⟨(R u116 Z1850 116),Z6134,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2518 113),(R Z7503 u85 85),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z258,Z3868,Z258,Z258⟩,⟨Z1167,Z5288,Z1167,Z1167⟩,⟨Z2022,(R (R (R Z6456 u34 34) u85 85) u98 98),Z2022,Z2022⟩,⟨(R u116 Z2873 116),(R (R Z7750 u34 34) u98 98),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z386,Z4784,Z386,Z386⟩,⟨(R u89 Z1397 89),Z5558,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2224,(R Z6794 u85 85),Z2224,Z2224⟩,Z3121⟩,⟨⟨Z628,Z4966,Z628,Z628⟩,⟨(R u32 Z1578 32),Z5816,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2352 48),(R (R Z7129 u34 34) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3670,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z986 u81 81),Z5147,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1905,(R Z6294 u77 77),Z1905,Z1905⟩,⟨(R u116 Z2673 116),Z7542,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z287,Z4056,Z287,Z287⟩,⟨(R u32 Z1212 32),Z5353,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2061 112),(R (R Z6540 u34 34) u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u50 Z2960 50),Z7791,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨(R u74 Z501 74),Z4860,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1432 32),Z5583,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2242,Z6848,Z2242,Z2242⟩,Z3157⟩,⟨⟨(R Z697 u10 10),Z4991,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u32 Z1628 32),Z5870,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2390 112),(R (R (R Z7333 u34 34) u85 85) u98 98),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3430⟩⟩,⟨⟨⟨Z175,Z3759,Z175,Z175⟩,⟨(R u116 Z1025 116),Z5198,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1950 u34 34) u54 54),(R Z6344 u77 77),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u118 Z2776 118),(R (R Z7596 u34 34) u98 98),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z321,Z4512,Z321,Z321⟩,⟨(R u89 Z1284 89),Z5391,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R Z2133 u73 73),Z6596,(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3006⟩,⟨⟨Z531,Z4916,Z531,Z531⟩,⟨Z1486,Z5669,Z1486,Z1486⟩,⟨(R u112 Z2281 112),Z6952,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3248⟩,⟨⟨Z748,Z5019,Z748,Z748⟩,⟨(R u96 Z1653 96),Z5998,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2432 112),Z7370,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨Z35,Z3528,Z35,Z35⟩,⟨Z895,Z5064,Z895,Z895⟩,⟨Z1809,Z6092,Z1809,Z1809⟩,⟨(R u112 Z2480 112),(R (R (R Z7450 u34 34) u77 77) u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u1 Z201 1),Z3853,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u118 Z1137 118),Z5265,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1997,Z6420,Z1997,Z1997⟩,⟨Z2832,(R Z7683 u85 85),Z2832,Z2832⟩⟩,⟨⟨Z357,Z4760,Z357,Z357⟩,⟨(R u74 Z1347 74),Z5537,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2193,Z6712,Z2193,Z2193⟩,Z3052⟩,⟨⟨Z590,Z4942,Z590,Z590⟩,⟨(R u96 Z1549 96),Z5748,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2335,(R Z7068 u77 77),Z2335,Z2335⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z959 u17 17) u51 51),Z5109,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u116 Z1863 116),Z6142,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7511 u85 85),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨Z266,Z3872,Z266,Z266⟩,⟨Z1184,Z5303,Z1184,Z1184⟩,⟨Z2027,(R Z6464 u85 85),Z2027,Z2027⟩,⟨(R u113 Z2927 113),(R (R Z7763 u34 34) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z401,Z4815,Z401,Z401⟩,⟨(R u89 Z1401 89),Z5564,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2228,(R (R Z6808 u34 34) u98 98),Z2228,Z2228⟩,Z3132⟩,⟨⟨Z637,Z4970,Z637,Z637⟩,⟨(R u32 Z1582 32),Z5833,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2362 48),(R (R Z7135 u34 34) u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3384⟩⟩,⟨⟨⟨Z141,Z3680,Z141,Z141⟩,⟨Z992,Z5183,Z992,Z992⟩,⟨Z1913,(R (R Z6304 u77 77) u85 85),Z1913,Z1913⟩,⟨(R u116 (R Z2677 u114 114) 116),Z7550,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z293,Z4124,Z293,Z293⟩,⟨(R u32 Z1219 32),Z5360,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2071 112),(R (R Z6556 u34 34) u98 98),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2965,Z7795,Z2965,Z2965⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4875,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1446 96),Z5588,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2253 48),(R Z6889 u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3181⟩,⟨⟨(R Z721 u77 77),Z4995,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u32 Z1636 32),Z5942,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2404 48),(R (R Z7353 u34 34) u98 98),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3437⟩⟩,⟨⟨⟨Z180,Z3763,Z180,Z180⟩,⟨Z1036,Z5205,Z1036,Z1036⟩,⟨Z1959,(R Z6356 u85 85),Z1959,Z1959⟩,⟨(R u118 (R Z2783 u114 114) 118),(R (R (R Z7643 u34 34) u85 85) u98 98),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z330,Z4676,Z330,Z330⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5405,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2139,Z6614,Z2139,Z2139⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z538,Z4924,Z538,Z538⟩,⟨(R (R Z1516 u77 77) u85 85),Z5704,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2295,(R Z6980 u85 85),Z2295,Z2295⟩,Z3260⟩,⟨⟨(R Z771 u77 77),Z5030,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1657 96),Z6022,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2436 112),(R Z7402 u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3510,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z777,Z5036,Z777,Z777⟩,⟨Z1765,Z6040,Z1765,Z1765⟩,⟨(R u48 Z2463 48),(R Z7410 u77 77),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z187,Z3823,Z187,Z187⟩,⟨(R (R Z1067 u17 17) u53 53),Z5224,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1978,Z6366,Z1978,Z1978⟩,⟨Z2796,(R (R (R Z7650 u34 34) u85 85) u98 98),Z2796,Z2796⟩⟩,⟨⟨Z342,Z4728,Z342,Z342⟩,⟨(R (R Z1328 u10 10) u25 25),Z5425,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R (R Z2162 u10 10) u34 34),Z6628,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,Z3035⟩,⟨⟨Z547,Z4929,Z547,Z547⟩,⟨(R u32 Z1523 32),Z5720,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2311,(R (R Z6998 u34 34) u98 98),Z2311,Z2311⟩,(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3564,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z904 u17 17),Z5071,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1815,Z6116,Z1815,Z1815⟩,⟨(R u112 Z2485 112),(R Z7460 u77 77),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u1 Z212 1),Z3859,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1142 u85 85),Z5270,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2010,Z6440,Z2010,Z2010⟩,⟨Z2837,(R (R Z7739 u34 34) u98 98),Z2837,Z2837⟩⟩,⟨⟨Z377,Z4770,Z377,Z377⟩,⟨Z1370,Z5543,Z1370,Z1370⟩,⟨Z2205,Z6765,Z2205,Z2205⟩,(R u116 Z3080 116)⟩,⟨⟨Z616,Z4947,Z616,Z616⟩,⟨(R u96 Z1560 96),Z5787,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2345 u77 77),(R (R Z7085 u34 34) u98 98),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3651,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z970,Z5137,Z970,Z970⟩,⟨(R Z1893 u33 33),Z6164,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u113 Z2614 113),(R (R Z7528 u34 34) u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z276,Z3877,Z276,Z276⟩,⟨(R Z1195 u85 85),Z5311,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2039 48),(R Z6488 u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2936 113),(R (R Z7768 u34 34) u98 98),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4823,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1413,Z5575,Z1413,Z1413⟩,⟨Z2235,(R (R Z6839 u34 34) u98 98),Z2235,Z2235⟩,Z3146⟩,⟨⟨Z671,Z4976,Z671,Z671⟩,⟨(R u96 Z1603 96),Z5851,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2377 112),Z7307,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3394⟩⟩,⟨⟨⟨Z158,Z3706,Z158,Z158⟩,⟨Z1017,Z5191,Z1017,Z1017⟩,⟨Z1922,(R Z6318 u77 77),Z1922,Z1922⟩,⟨(R u118 (R u113 Z2713 113) 118),(R Z7570 u85 85),(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z299,Z4212,Z299,Z299⟩,⟨(R u96 Z1236 96),Z5373,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2084,(R (R Z6564 u34 34) u98 98),Z2084,Z2084⟩,⟨(R Z2993 u114 114),Z7812,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z513,Z4903,Z513,Z513⟩,⟨(R u96 Z1457 96),Z5616,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2261 48),(R (R Z6934 u77 77) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u118 Z3201 118)⟩,⟨⟨Z738,Z5001,Z738,Z738⟩,⟨(R u96 Z1646 96),Z5968,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2409 48),(R (R Z7360 u34 34) u98 98),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z5053,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6054 u85 85),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2473 112),(R Z7416 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z191,Z3827,Z191,Z191⟩,⟨Z1100,Z5232,Z1100,Z1100⟩,⟨Z1988,(R Z6402 u85 85),Z1988,Z1988⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7657 u85 85),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z349,Z4742,Z349,Z349⟩,⟨(R u89 Z1337 89),Z5507,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u74 Z2169 74),Z6691,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3044⟩,⟨⟨(R Z559 u73 73),Z4933,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨(R u32 Z1533 32),Z5731,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2315,Z7008,Z2315,Z2315⟩,(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3613,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R Z932 u81 81) u114 114),Z5078,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1827,(R Z6124 u85 85),Z1827,Z1827⟩,⟨(R u113 Z2513 113),Z7494,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3863,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1162,Z5277,Z1162,Z1162⟩,⟨Z2019,(R (R (R Z6453 u34 34) u85 85) u98 98),Z2019,Z2019⟩,⟨(R Z2865 u52 52),(R (R Z7745 u34 34) u98 98),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z382,Z4776,Z382,Z382⟩,⟨(R u89 Z1388 89),Z5548,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2217,Z6775,Z2217,Z2217⟩,Z3108⟩,⟨⟨Z622,Z4952,Z622,Z622⟩,⟨(R u32 Z1575 32),Z5810,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2349 48),(R (R (R Z7108 u34 34) u85 85) u98 98),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3665,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z983 u81 81),Z5144,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1899,Z6264,Z1899,Z1899⟩,⟨(R u116 Z2664 116),Z7532,(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z283,Z3885,Z283,Z283⟩,⟨Z1199,Z5342,Z1199,Z1199⟩,⟨(R u48 Z2048 48),(R (R Z6537 u34 34) u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u50 Z2957 50),Z7778,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨(R u74 Z498 74),Z4853,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1426 32),Z5579,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2239,(R (R Z6845 u34 34) u98 98),Z2239,Z2239⟩,Z3152⟩,⟨⟨(R Z692 u10 10),Z4981,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u96 Z1607 96),Z5864,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2387 112),Z7318,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3424⟩⟩,⟨⟨⟨Z165,Z3733,Z165,Z165⟩,⟨(R u116 Z1022 116),Z5195,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1933,(R Z6336 u77 77),Z1933,Z1933⟩,⟨(R u118 Z2770 118),(R (R Z7593 u34 34) u98 98),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z310,Z4292,Z310,Z310⟩,⟨(R u96 Z1245 96),Z5377,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2109 u33 33) u57 57),Z6572,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,(R Z2998 u114 114)⟩,⟨⟨Z522,Z4910,Z522,Z522⟩,⟨Z1475,Z5653,Z1475,Z1475⟩,⟨(R u112 Z2275 112),(R Z6947 u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3234⟩,⟨⟨Z742,Z5007,Z742,Z742⟩,⟨(R u96 Z1650 96),(R (R Z5990 u34 34) u98 98),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2429 112),Z7367,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3524,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5058,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1798,Z6070,Z1798,Z1798⟩,⟨(R u112 Z2477 112),(R (R (R Z7445 u34 34) u77 77) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u1 Z195 1),Z3831,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1121 u54 54),Z5259,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1994,Z6414,Z1994,Z1994⟩,⟨Z2823,(R Z7669 u85 85),Z2823,Z2823⟩⟩,⟨⟨Z353,Z4751,Z353,Z353⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5526,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R Z2183 u98 98),Z6700,(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3049⟩,⟨⟨(R Z564 u73 73),Z4938,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨(R u96 Z1546 96),Z5744,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2329,Z7032,Z2329,Z2329⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3617,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z941,Z5100,Z941,Z941⟩,⟨Z1851,Z6136,Z1851,Z1851⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),(R Z7504 u85 85),(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩⟩,⟨⟨Z261,Z3869,Z261,Z261⟩,⟨Z1170,Z5289,Z1170,Z1170⟩,⟨Z2024,(R Z6458 u85 85),Z2024,Z2024⟩,⟨(R u118 (R u116 Z2879 116) 118),(R (R Z7751 u34 34) u98 98),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z391,Z4799,Z391,Z391⟩,⟨(R u89 Z1398 89),Z5560,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2225,(R (R Z6796 u34 34) u98 98),Z2225,Z2225⟩,(R (R Z3126 u53 53) u57 57)⟩,⟨⟨Z630,Z4967,Z630,Z630⟩,⟨(R u32 Z1579 32),Z5827,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2359 48),(R (R Z7130 u34 34) u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3672,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z988 u81 81),Z5160,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1906,(R Z6298 u77 77),Z1906,Z1906⟩,⟨(R u116 Z2674 116),Z7544,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z288,Z4060,Z288,Z288⟩,⟨(R u32 Z1215 32),Z5355,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2064 112),(R (R Z6542 u34 34) u98 98),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2962,Z7792,Z2962,Z2962⟩⟩,⟨⟨(R u74 Z504 74),Z4863,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1440 96),Z5584,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2243 48),Z6852,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3158⟩,⟨⟨(R u74 Z714 74),Z4992,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1629 32),Z5871,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2401,(R Z7334 u85 85),Z2401,Z2401⟩,Z3433⟩⟩,⟨⟨⟨Z176,Z3760,Z176,Z176⟩,⟨(R u116 Z1030 116),Z5199,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u118 Z1953 118),(R Z6346 u77 77),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2780 118),Z7605,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z322,Z4536,Z322,Z322⟩,⟨(R u89 Z1287 89),Z5394,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R Z2134 u73 73),Z6598,(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3009⟩,⟨⟨Z533,Z4921,Z533,Z533⟩,⟨(R Z1488 u25 25),Z5671,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2285 112),(R (R Z6961 u34 34) u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3255⟩,⟨⟨Z749,Z5020,Z749,Z749⟩,⟨(R u96 Z1654 96),Z6002,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2433 112),Z7393,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3530,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u50 Z896 50),Z5065,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1810,Z6098,Z1810,Z1810⟩,⟨(R u112 Z2481 112),(R (R (R Z7451 u34 34) u77 77) u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u1 Z205 1),Z3854,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1138,Z5266,Z1138,Z1138⟩,⟨Z1999,Z6422,Z1999,Z1999⟩,⟨Z2833,(R (R Z7733 u34 34) u98 98),Z2833,Z2833⟩⟩,⟨⟨Z359,Z4762,Z359,Z359⟩,⟨(R u74 Z1350 74),Z5538,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2198,(R (R Z6721 u34 34) u98 98),Z2198,Z2198⟩,(R Z3073 u52 52)⟩,⟨⟨(R Z591 u10 10),Z4943,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1556 96),Z5749,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2338,(R (R Z7070 u77 77) u85 85),Z2338,Z2338⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3644,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z960 u17 17) u51 51),Z5111,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u116 Z1864 116),Z6154,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R (R Z7522 u34 34) u98 98),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z267,Z3873,Z267,Z267⟩,⟨Z1191,Z5304,Z1191,Z1191⟩,⟨Z2028,(R Z6468 u85 85),Z2028,Z2028⟩,⟨(R u113 (R u89 Z2928 89) 113),(R (R Z7764 u34 34) u98 98),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z403,Z4816,Z403,Z403⟩,⟨(R u89 Z1402 89),Z5565,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2229,Z6811,Z2229,Z2229⟩,Z3135⟩,⟨⟨Z639,Z4971,Z639,Z639⟩,⟨(R u96 Z1599 96),Z5834,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2363 48),(R (R Z7136 u34 34) u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3385⟩⟩,⟨⟨⟨Z152,Z3699,Z152,Z152⟩,⟨Z1010,Z5184,Z1010,Z1010⟩,⟨Z1917,(R (R (R Z6310 u34 34) u77 77) u98 98),Z1917,Z1917⟩,⟨(R u116 (R Z2678 u114 114) 116),Z7551,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z294,Z4148,Z294,Z294⟩,⟨(R u32 Z1221 32),Z5362,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2073 112),(R (R Z6558 u34 34) u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2984,Z7796,Z2984,Z2984⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4877,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1450 96),Z5597,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),(R (R Z6891 u34 34) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R Z3182 u54 54)⟩,⟨⟨Z724,Z4996,Z724,Z724⟩,⟨(R u32 Z1642 32),Z5954,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2405 48),(R (R Z7354 u34 34) u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3443⟩⟩,⟨⟨⟨Z181,Z3764,Z181,Z181⟩,⟨Z1044,Z5211,Z1044,Z1044⟩,⟨(R u118 Z1960 118),(R (R Z6361 u34 34) u98 98),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 (R Z2785 u114 114) 118),(R (R (R Z7644 u34 34) u85 85) u98 98),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z333,Z4680,Z333,Z333⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5411,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨Z2142,Z6616,Z2142,Z2142⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z543,Z4925,Z543,Z543⟩,⟨Z1519,Z5706,Z1519,Z1519⟩,⟨Z2301,(R (R Z6992 u34 34) u98 98),Z2301,Z2301⟩,Z3261⟩,⟨⟨(R Z772 u77 77),Z5031,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1658 96),Z6024,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2437 112),(R Z7403 u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3503⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32228 ok32228)
