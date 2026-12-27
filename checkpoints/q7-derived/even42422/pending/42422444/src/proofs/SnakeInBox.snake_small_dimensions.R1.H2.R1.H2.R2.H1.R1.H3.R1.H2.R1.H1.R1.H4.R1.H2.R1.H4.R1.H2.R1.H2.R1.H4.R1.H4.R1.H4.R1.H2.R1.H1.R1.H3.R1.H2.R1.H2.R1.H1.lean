import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s34142 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3359055) (lf 111060607123476) (lf 2113540)) (node (lf 33538124898341) (lf 9150566931048665137180) (lf 1108013065238806602) (lf 33538124898341)) (node (lf 42336231399437) (lf 141300800765960) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846250187) (lf 115458116255752) (lf 16846250187) (lf 16846250187))) (node (node (lf 1187857) (lf 6420169578360718196752) (lf 765696603612069914) (lf 1187857)) (node (lf 16174686383) (lf 7600833269868454576168) (lf 16174686383) (lf 16174686383)) (node (lf 8855378520966094717072) (lf 141303754113038) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507192074449) (lf 135251339067400) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1270046982769180699) (lf 7895963151853741735960) (lf 1108015261711958052) (lf 1270046982769180699)) (node (lf 138001260044443) (lf 8855364991469339918380) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733373595) (lf 1071946882073083940) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056889) (lf 1125990076191637516) (lf 1056889) (lf 1056889))) (node (node (lf 1319069) (lf 9372026936926361485336) (lf 137453047726122) (lf 1319069)) (node (lf 1548465) (lf 8043699252721969889338) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 1157552660871446598) (lf 1827033) (lf 1827033)) (node (lf 3227941) (lf 1125991175837499406) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1630359) (lf 3490145) (lf 1107975678353244182) (lf 1630359)) (node (lf 130304007577765) (lf 7379472335485979164702) (lf 2048210) (lf 130304007577765)) (node (lf 1062970472097464460) (lf 725164211797442572) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057823949) (lf 1071934784021839880) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1220629) (lf 7600833256674315042832) (lf 8781541976481743814682) (lf 1220629)) (node (lf 11363464596172608667668) (lf 9371756729744811786280) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1761367) (lf 1157516373765963798) (lf 1761367) (lf 1761367)) (node (lf 1144050661371723958) (lf 135253218344968) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 51129237069845) (lf 7600842268271616311320) (lf 135251070844966) (lf 51129237069845)) (node (lf 8389107757) (lf 9371846805035894243374) (lf 8389107757) (lf 8389107757)) (node (lf 1810525) (lf 1157554857747251238) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 115458116714508) (lf 3326211) (lf 3326211))) (node (node (lf 1368103) (lf 9297870667660967264284) (lf 137452241600580) (lf 1368103)) (node (lf 1630279) (lf 9150548940839411433544) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 13557309514) (lf 1925351) (lf 1925351)) (node (lf 3309867) (lf 8560199055398266290190) (lf 3309867) (lf 3309867)))) (node (node (node (lf 42333143965709) (lf 3441009) (lf 7453376400973216923670) (lf 42333143965709)) (node (lf 61027123585063) (lf 7379535385880762466334) (lf 137455464202350) (lf 61027123585063)) (node (lf 131405666967751) (lf 1157554856002420748) (lf 131405666967751) (lf 131405666967751)) (node (lf 69826572574767) (lf 1062931982679457800) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 47830836387863) (lf 6198808653873847435288) (lf 747687702660694052) (lf 47830836387863)) (node (lf 1107989974287311014) (lf 7822320299542938452008) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9076798002144061472918) (lf 141304022614038) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 138004481663163) (lf 135255768793096) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 8117288054694580748428) (lf 7822239225953552613400) (lf 1108015261846175782) (lf 8117288054694580748428)) (node (lf 8523341883) (lf 7527091336166825705524) (lf 8523341883) (lf 8523341883)) (node (lf 16980353237) (lf 115460130480170) (lf 16980353237) (lf 16980353237)) (node (lf 3293455) (lf 111060070252556) (lf 3293455) (lf 3293455))) (node (node (lf 22542605918217) (lf 6862972507520915324956) (lf 15972810820) (lf 22542605918217)) (node (lf 57729259987013) (lf 9298239990318203011150) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 15570575464) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424565) (lf 16778379278) (lf 3424565) (lf 3424565)))) (node (node (node (lf 43432789811215) (lf 3416479) (lf 1126027460258627606) (lf 43432789811215)) (node (lf 131403384938639) (lf 9298059819944828796958) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465169) (lf 141296774184974) (lf 5436465169) (lf 5436465169)) (node (lf 140203773452463) (lf 11006148616) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84626873552489231146975240) (lf 7822131139562495524888) (lf 7453376408669798318116) (lf 84626873552489231146975240)) (node (lf 12416622761) (lf 8855401018067335692328) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 141303754211354) (lf 14564368585) (lf 14564368585)) (node (lf 1720445434923434046) (lf 6124985642184786214924) (lf 1720445434923434046) (lf 1720445434923434046))) (node (node (lf 105014032031895) (lf 9150485864056349065240) (lf 8560181056392919564330) (lf 105014032031895)) (node (lf 17114325151) (lf 8855337975369133785142) (lf 17114325151) (lf 17114325151)) (node (lf 17114587355) (lf 127554154201156) (lf 17114587355) (lf 17114587355)) (node (lf 3522841) (lf 945838394649526286) (lf 3522841) (lf 3522841))) (node (node (lf 1044936280432255142) (lf 7896044218846057807900) (lf 8781695123058330501190) (lf 1044936280432255142)) (node (lf 1486237360290627659) (lf 88520215609352) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 136905372803241) (lf 141304023335022) (lf 136905372803241) (lf 136905372803241)) (node (lf 3227975) (lf 945849390168621076) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 4630585349) (lf 3424597) (lf 135254024290324) (lf 4630585349)) (node (lf 59926403915789) (lf 6420223629252828135454) (lf 1108016363773739082) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 129753177489416) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 135249325555720) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 26939175837705) (lf 6198817656675055681552) (lf 8781415875692177211418) (lf 26939175837705)) (node (lf 11879653521) (lf 7600842277067709333544) (lf 11879653521) (lf 11879653521)) (node (lf 14363033811) (lf 738678859507204116) (lf 14363033811) (lf 14363033811)) (node (lf 9445818464106941382832) (lf 14093418504) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 102815008792731) (lf 9297915701458217795608) (lf 16510124068) (lf 102815008792731)) (node (lf 9224227824150619963546) (lf 7600878309163263246382) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610245066907) (lf 765703206922960934) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105593) (lf 1107976777193799692) (lf 2105593) (lf 2105593))) (node (node (lf 29140078370853) (lf 6346391615862070296604) (lf 129753781469226) (lf 29140078370853)) (node (lf 1515681) (lf 9371873833230728282170) (lf 1515681) (lf 1515681)) (node (lf 1810649) (lf 1157555959406379078) (lf 1810649) (lf 1810649)) (node (lf 3211559) (lf 8707628892800135020558) (lf 3211559) (lf 3211559)))) (node (node (node (lf 22541129293829) (lf 3309929) (lf 1125991176374370326) (lf 22541129293829)) (node (lf 130303739076749) (lf 7379481342685233922078) (lf 1108016365787005032) (lf 130303739076749)) (node (lf 52232104534087) (lf 1157516373094875148) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507057627309) (lf 738671705165299720) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10182836931263069331460) (lf 7600842263873569800208) (lf 14094123034) (lf 10182836931263069331460)) (node (lf 103366442524836) (lf 7896026211044618059816) (lf 103366442524836) (lf 103366442524836)) (node (lf 119311441748167) (lf 1157533965952270358) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050110474928310) (lf 1071967769371164680) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 85837127537679366701088780) (lf 8855220865286147522584) (lf 108862791794726) (lf 85837127537679366701088780)) (node (lf 12685107357) (lf 8043708253324154880046) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 135251071606822) (lf 6241869853) (lf 6241869853)) (node (lf 3482023) (lf 137448349270028) (lf 3482023) (lf 3482023))) (node (node (lf 161631833489447) (lf 6641584557038233780252) (lf 1071967769371164740) (lf 161631833489447)) (node (lf 179226167328839) (lf 8855365009061525962828) (lf 179226167328839) (lf 179226167328839)) (node (lf 15906676901) (lf 141304023040074) (lf 15906676901) (lf 15906676901)) (node (lf 3440941) (lf 1126010967047094286) (lf 3440941) (lf 3440941)))) (node (node (node (lf 9887797121270329483268) (lf 3539313) (lf 108861718052886) (lf 9887797121270329483268)) (node (lf 97318524510375) (lf 7896044219945569435678) (lf 97318524510375) (lf 97318524510375)) (node (lf 131406606491851) (lf 17248124940) (lf 131406606491851) (lf 131406606491851)) (node (lf 1648379043718479918) (lf 84666958954504) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 1252047977422454807) (lf 7526974227183351070744) (lf 91270471270436) (lf 1252047977422454807)) (node (lf 3825655861) (lf 9150485872852442087464) (lf 3825655861) (lf 3825655861)) (node (lf 8120901719) (lf 891801247240732698) (lf 8120901719) (lf 8120901719)) (node (lf 9372081034554964132026) (lf 2015240) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1302559) (lf 9371765728147973521432) (lf 137455463612454) (lf 1302559)) (node (lf 4228243487) (lf 9371765743541136310324) (lf 4228243487) (lf 4228243487)) (node (lf 16980353181) (lf 1071950180607967274) (lf 16980353181) (lf 16980353181)) (node (lf 3440913) (lf 129751768203276) (lf 3440913) (lf 3440913))) (node (node (lf 89464347826477860678582280) (lf 8043564128240474112028) (lf 2048068) (lf 89464347826477860678582280)) (node (lf 57729259970569) (lf 9150666042126304673878) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 137454524047464) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440961) (lf 7453160227091591118868) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1216014782356914191) (lf 3539325) (lf 130851950936086) (lf 1216014782356914191)) (node (lf 8781442908838841073806) (lf 8043708244528061857822) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 5436416017) (lf 1157536164438687758) (lf 5436416017) (lf 5436416017)) (node (lf 9372026984762366017710) (lf 909818389160312840) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 101715094462613) (lf 9150296712871999160344) (lf 8560199067492894195748) (lf 101715094462613)) (node (lf 16711622825) (lf 9372062974519473537064) (lf 16711622825) (lf 16711622825)) (node (lf 14564270233) (lf 1157516374705487908) (lf 14564270233) (lf 14564270233)) (node (lf 140204578889967) (lf 1107966881589002252) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 122608365592731) (lf 9371864807339775852568) (lf 1107994371393372202) (lf 122608365592731)) (node (lf 516145) (lf 8855364996966898057270) (lf 516145) (lf 516145)) (node (lf 14967038111) (lf 557089) (lf 14967038111) (lf 14967038111)) (node (lf 3293467) (lf 84671925010446) (lf 3293467) (lf 3293467))) (node (node (lf 163830319906859) (lf 9297996768450533867548) (lf 129755660517446) (lf 163830319906859)) (node (lf 120410416455883) (lf 141297310679048) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150666052579048063144) (lf 2105594) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490121) (lf 1107978976753958932) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 2483200005) (lf 3359067) (lf 8707556839604143472662) (lf 2483200005)) (node (lf 97318390292645) (lf 7379454321087469649950) (lf 137455463907402) (lf 97318390292645)) (node (lf 121509793849485) (lf 2105352) (lf 121509793849485) (lf 121509793849485)) (node (lf 1639371844329504812) (lf 747675606019325960) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 82209907429036952849055752) (lf 7379409277394614468624) (lf 1044919782925172762) (lf 82209907429036952849055752)) (node (lf 450613) (lf 9371729708147047514152) (lf 450613) (lf 450613)) (node (lf 12544200349672429617172) (lf 141297176838164) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 140204444672183) (lf 16509337608) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 102265185861787) (lf 7527046284777389129752) (lf 7453250308979743342630) (lf 102265185861787)) (node (lf 4094124085) (lf 8043618181331607306286) (lf 4094124085) (lf 4094124085)) (node (lf 138003407855819) (lf 891803996489564198) (lf 138003407855819) (lf 138003407855819)) (node (lf 3195139) (lf 945849389631750156) (lf 3195139) (lf 3195139))) (node (node (lf 99517413531813) (lf 6862900449926877265948) (lf 16510173226) (lf 99517413531813)) (node (lf 2105505) (lf 9371927876426256826426) (lf 2105505) (lf 2105505)) (node (lf 1777873) (lf 141303754571846) (lf 1777873) (lf 1777873)) (node (lf 3326247) (lf 115458250932238) (lf 3326247) (lf 3326247)))) (node (node (node (lf 40133852274697) (lf 3342701) (lf 1125993375397658646) (lf 40133852274697)) (node (lf 8707709976289488486540) (lf 6715425577628246376478) (lf 137455464153192) (lf 8707709976289488486540)) (node (lf 61028197556239) (lf 141296639967244) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127393965) (lf 115458653192200) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136348821) (lf 9371765723749927010320) (lf 127553684439066) (lf 117110136348821)) (node (lf 3825655847) (lf 9371765736944066543656) (lf 3825655847) (lf 3825655847)) (node (lf 122609976631495) (lf 1157552657650221078) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872528070709319761976) (lf 129756465823752) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 86322065875085) (lf 6715425574329711493144) (lf 8781559997477323096102) (lf 86322065875085)) (node (lf 16980091061) (lf 8855401021365870575662) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 93469293445162) (lf 8389369933) (lf 8389369933)) (node (lf 3383707) (lf 8707754992490189996044) (lf 3383707) (lf 3383707))) (node (node (lf 127005338443943) (lf 7895963154052764991516) (lf 1720388) (lf 127005338443943)) (node (lf 14430052551) (lf 9371927886321861476428) (lf 14430052551) (lf 14430052551)) (node (lf 15638257863) (lf 141303217799278) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 135254024241166) (lf 3359023) (lf 3359023)))) (node (node (node (lf 112711552966797) (lf 3424633) (lf 111060741341206) (lf 112711552966797)) (node (lf 131403519221903) (lf 9297996769550045495326) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405532684431) (lf 725162012908371982) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192058031) (lf 10334978056) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12282175639) (lf 6346391613663047041048) (lf 93469494558756) (lf 12282175639)) (node (lf 8120639541) (lf 9298077839840896450600) (lf 8120639541) (lf 8120639541)) (node (lf 5973385241) (lf 1044923634571608090) (lf 5973385241) (lf 5973385241)) (node (lf 1711438235534327868) (lf 6272532573176966791180) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 34636696870927) (lf 7896044216647034552344) (lf 1044928579018194986) (lf 34636696870927)) (node (lf 12819325103) (lf 8043681235024925491252) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 135251340042282) (lf 8523604059) (lf 8523604059)) (node (lf 3277077) (lf 666610814739972110) (lf 3277077) (lf 3277077))) (node (node (lf 128104447402149) (lf 7379517370382741323804) (lf 8781560015069509140550) (lf 128104447402149)) (node (lf 1044953874766045382) (lf 9372081032898448162936) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 132506789404873) (lf 17248911468) (lf 132506789404873) (lf 132506789404873)) (node (lf 3547567) (lf 6272640663966070390804) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11745239183) (lf 3473791) (lf 137455463481366) (lf 11745239183)) (node (lf 3288719377) (lf 8855419026968287068190) (lf 3288719377) (lf 3288719377)) (node (lf 16174948559) (lf 1157552657113350158) (lf 16174948559) (lf 16174948559)) (node (lf 9372022478413690945710) (lf 93463052107784) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 972865490711134356) (lf 6420223625954293252120) (lf 1126010968523489316) (lf 972865490711134356)) (node (lf 34638576050203) (lf 8855220876281263800364) (lf 34638576050203) (lf 34638576050203)) (node (lf 51133398212635) (lf 141298250580004) (lf 51133398212635) (lf 51133398212635)) (node (lf 140204310388927) (lf 84671790792716) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8191210140627843104910) (lf 8855364980474223640600) (lf 8707773023381373927466) (lf 8191210140627843104910)) (node (lf 466993) (lf 9150666024534118629430) (lf 466993) (lf 466993)) (node (lf 778333) (lf 17248993348) (lf 778333) (lf 778333)) (node (lf 3473693) (lf 7453223274187839537166) (lf 3473693) (lf 3473693))) (node (node (lf 129204361732267) (lf 9150485866255372320796) (lf 1126030762014785606) (lf 129204361732267)) (node (lf 1053962173398221003) (lf 91270269943816) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 9150666052578913616040) (lf 675616911396012040) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3260747) (lf 1071938082557165588) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1237135) (lf 3375457) (lf 7453223278585886048278) (lf 1237135)) (node (lf 130303739125925) (lf 7895963155152276619294) (lf 15839412332) (lf 130303739125925)) (node (lf 1062970472298815690) (lf 725157614727577612) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 139104127639757) (lf 909805195020582920) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 936836693155233932) (lf 8855148803294062952464) (lf 135250265538586) (lf 936836693155233932)) (node (lf 1482805) (lf 7822230227550390878248) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 17248190484) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204310323383) (lf 1044943972181000200) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 119859250970779) (lf 6715398552731947221016) (lf 1044926379994939430) (lf 119859250970779)) (node (lf 4094074925) (lf 7896107279136445759534) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029675210) (lf 115459862306854) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 93467883945996) (lf 3260675) (lf 3260675))) (node (node (lf 1026919682631073957) (lf 7895918118056491204636) (lf 115462009045060) (lf 1026919682631073957)) (node (lf 11953868503918762827780) (lf 8855365006862502707272) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1712289) (lf 1157552661139882058) (lf 1712289) (lf 1712289)) (node (lf 3162411) (lf 945864782928986126) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205152083657170948) (lf 3309935) (lf 1071939182068793366) (lf 9740205152083657170948)) (node (lf 25841409253391) (lf 6863008537417445982238) (lf 16510713964) (lf 25841409253391)) (node (lf 100949364644900102929432590) (lf 115459526590476) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298240007368015970476) (lf 765694402843820040) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 116560313417877) (lf 9371864802941729341456) (lf 130852219371546) (lf 116560313417877)) (node (lf 135802102669479) (lf 7896044225443127574568) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 17248206870) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854497302006923448) (lf 15570108424) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 121506572230797) (lf 6863008534118911098904) (lf 14094221350) (lf 121506572230797)) (node (lf 1564735) (lf 9372026949020989390894) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 909820594022334506) (lf 14832853197) (lf 14832853197)) (node (lf 3244301) (lf 945866981818056716) (lf 3244301) (lf 3244301))) (node (node (lf 15503581351) (lf 6862963500321660567580) (lf 137454523580484) (lf 15503581351)) (node (lf 15503843527) (lf 9298276018015710412876) (lf 15503843527) (lf 15503843527)) (node (lf 16040911015) (lf 16778936481) (lf 16040911015) (lf 16040911015)) (node (lf 3195187) (lf 1108015260235563022) (lf 3195187) (lf 3195187)))) (node (node (node (lf 112161730035853) (lf 3187075) (lf 14094090262) (lf 112161730035853)) (node (lf 105015105904783) (lf 7822320294045380313118) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125297806) (lf 747686058359308302) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485263) (lf 90164517175304) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14429905047) (lf 6862900447727854010392) (lf 1071946878650187812) (lf 14429905047)) (node (lf 12416639157) (lf 8855364989270316662824) (lf 12416639157) (lf 12416639157)) (node (lf 14564384981) (lf 1157555956453589018) (lf 14564384981) (lf 14564384981)) (node (lf 9445872513899808129212) (lf 8707502790911056789516) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 52228882882575) (lf 7822320290746845429784) (lf 135251339280426) (lf 52228882882575)) (node (lf 12819292319) (lf 8855274924974350483510) (lf 12819292319) (lf 12819292319)) (node (lf 6375989279) (lf 108862456250436) (lf 6375989279) (lf 6375989279)) (node (lf 3408153) (lf 81373390077966) (lf 3408153) (lf 3408153))) (node (node (lf 128105521160357) (lf 7379535384781250838556) (lf 1044950575559278662) (lf 128105521160357)) (node (lf 1044953874766045382) (lf 2105377) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 132506789388489) (lf 17248927854) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293509) (lf 1125991176240152596) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13892837519) (lf 6420151563962208682000) (lf 1125990077131161626) (lf 13892837519)) (node (lf 7583703057) (lf 9372026940224896368670) (lf 7583703057) (lf 7583703057)) (node (lf 14027432081) (lf 1157555955648282638) (lf 14027432081) (lf 14027432081)) (node (lf 111225898279995991730552880) (lf 1044928579017981960) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 32437673631771) (lf 7379454317788934766616) (lf 127554355527716) (lf 32437673631771)) (node (lf 138001394393243) (lf 8043618180232095678508) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733439179) (lf 115459728089124) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445881518900173848766) (lf 738667309266403340) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 270365) (lf 7896161310237346398232) (lf 1044950573680230442) (lf 270365)) (node (lf 1564849) (lf 7822320309438543102010) (lf 1564849) (lf 1564849)) (node (lf 1056857) (lf 1157536168196784198) (lf 1056857) (lf 1056857)) (node (lf 3440927) (lf 1125990076325855246) (lf 3440927) (lf 3440927))) (node (node (lf 128654538801323) (lf 8043708243428550230044) (lf 14094516298) (lf 128654538801323)) (node (lf 128657491869899) (lf 17247535112) (lf 128657491869899) (lf 128657491869899)) (node (lf 15906726059) (lf 765688905285599240) (lf 15906726059) (lf 15906726059)) (node (lf 3391821) (lf 7453376399873705295892) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 872488965) (lf 3457359) (lf 1107996568940265492) (lf 872488965)) (node (lf 24741897609229) (lf 9298140883638609985564) (lf 1126027463748288586) (lf 24741897609229)) (node (lf 59928551710733) (lf 14094180360) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250155) (lf 1044912086343319560) (lf 16846250155) (lf 16846250155))) (node (node (lf 9346855575561) (lf 6862891436130552741904) (lf 7305676349792728727578) (lf 9346855575561)) (node (lf 11879686313) (lf 6641611585233067819048) (lf 11879686313) (lf 11879686313)) (node (lf 120410953392339) (lf 137449759162382) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507191877809) (lf 137450362322952) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1270064574955225115) (lf 8043537104443686584344) (lf 130852890460196) (lf 1270064574955225115)) (node (lf 855787295844155546) (lf 9298086849239174463532) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 138003542139035) (lf 1157555957124677668) (lf 138003542139035) (lf 138003542139035)) (node (lf 1056881) (lf 6272640659568023879692) (lf 1056881) (lf 1056881))) (node (node (lf 1319065) (lf 9372062965723380514840) (lf 127554758180906) (lf 1319065)) (node (lf 1548449) (lf 9371864826031473524794) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 1062958374515998790) (lf 1827025) (lf 1827025)) (node (lf 3309861) (lf 765690006542303246) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1630375) (lf 3514795) (lf 1125990076862726166) (lf 1630375)) (node (lf 130304007577741) (lf 8043555122140730982430) (lf 129757942218856) (lf 130304007577741)) (node (lf 1062970472298815628) (lf 738678858970333196) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 132507057823917) (lf 9529573384) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 15944596496389) (lf 6715398548333900709904) (lf 108861986488346) (lf 15944596496389)) (node (lf 101716973625493) (lf 7379517376979811090472) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 765700457405693974) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144050661371592886) (lf 137452241600520) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 33537051025421) (lf 7822203197156533583896) (lf 137450094100518) (lf 33537051025421)) (node (lf 8389107741) (lf 7600977388355065577518) (lf 8389107741) (lf 8389107741)) (node (lf 6241869909) (lf 1071947981584711718) (lf 6241869909) (lf 6241869909)) (node (lf 3350935) (lf 1071933684510654476) (lf 3350935) (lf 3350935))) (node (node (lf 30239724216359) (lf 9371657643955939688476) (lf 115462277513284) (lf 30239724216359)) (node (lf 1468220762757857351) (lf 9372026963314640552008) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15705358564) (lf 17248632906) (lf 15705358564) (lf 15705358564)) (node (lf 3326251) (lf 8781559984283183562766) (lf 3326251) (lf 3326251)))) (node (node (node (lf 42334217707533) (lf 3457393) (lf 8560181045397803286550) (lf 42334217707533)) (node (lf 61026049777679) (lf 7527109338470707314718) (lf 2048246) (lf 61026049777679)) (node (lf 122609439695047) (lf 1071945231396356108) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129856700463) (lf 10066509832) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 47832447000599) (lf 6420169582758764707864) (lf 7305658340891777351716) (lf 47832447000599)) (node (lf 1107989974287310998) (lf 7896107275837910876200) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1777753) (lf 738678859909857306) (lf 1777753) (lf 1777753)) (node (lf 1144052860663447770) (lf 15972810760) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 8117414157133615939732) (lf 7896026202248525037592) (lf 130853024677926) (lf 8117414157133615939732)) (node (lf 4228309039) (lf 7896026217641687826484) (lf 4228309039) (lf 4228309039)) (node (lf 14832803997) (lf 1044928582843695146) (lf 14832803997) (lf 14832803997)) (node (lf 3326223) (lf 14094008332) (lf 3326223) (lf 3326223))) (node (node (lf 57727112241189) (lf 7379481341585722294300) (lf 135255903027268) (lf 57727112241189)) (node (lf 40136939708425) (lf 9372026966613175435342) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 17248878696) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 137455463415822) (lf 3350935) (lf 3350935)))) (node (node (node (lf 43433863553039) (lf 3441021) (lf 8781713111068560949270) (lf 43433863553039)) (node (lf 131404458745999) (lf 7600977379558972555294) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436448841) (lf 891801246435426318) (lf 5436448841) (lf 5436448841)) (node (lf 131407143362735) (lf 137449959620616) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 84628054252200188107210772) (lf 7895918115857467949080) (lf 8707755005684329529380) (lf 84628054252200188107210772)) (node (lf 12416622745) (lf 9150548923247225389096) (lf 12416622745) (lf 12416622745)) (node (lf 16711885013) (lf 137449759260698) (lf 16711885013) (lf 16711885013)) (node (lf 1720445434923302974) (lf 6272559594774731063308) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 122606218076311) (lf 9298059816646293913624) (lf 8707755008982864412714) (lf 122606218076311)) (node (lf 9371806279240076607646) (lf 9150485880549023481910) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967070879) (lf 141302814277700) (lf 14967070879) (lf 14967070879)) (node (lf 3195163) (lf 1125982379744346126) (lf 3195163) (lf 3195163))) (node (node (lf 1044936280432255140) (lf 8043618171436002656284) (lf 127556637229126) (lf 1044936280432255140)) (node (lf 181424653697099) (lf 141296773742600) (lf 181424653697099) (lf 181424653697099)) (node (lf 132506789159081) (lf 2015393) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293511) (lf 8560054943508725055508) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1409392645) (lf 3539285) (lf 129752305074196) (lf 1409392645)) (node (lf 90671650296583557193433100) (lf 6641584558137745408030) (lf 1126030762283221066) (lf 90671650296583557193433100)) (node (lf 130306155323595) (lf 130852689133576) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930605) (lf 137448348811272) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 82208726765350394861289480) (lf 6346391609265000529936) (lf 93468823470106) (lf 82208726765350394861289480)) (node (lf 16174686377) (lf 7895990182247599030312) (lf 16174686377) (lf 16174686377)) (node (lf 14631469267) (lf 1157515274120101908) (lf 14631469267) (lf 14631469267)) (node (lf 9445818463007429755056) (lf 127550328700936) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 120407194837147) (lf 9371702677753190219800) (lf 16778559524) (lf 120407194837147)) (node (lf 1126003273486385306) (lf 8855256906177794457646) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 138003676356811) (lf 1157518573862993958) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105585) (lf 765688907030675468) (lf 2105585) (lf 2105585))) (node (node (lf 1315075283132653572) (lf 6420178592157042720796) (lf 1126029660624093226) (lf 1315075283132653572)) (node (lf 2105529) (lf 8855419042361449857082) (lf 2105529) (lf 2105529)) (node (lf 1810641) (lf 13288874054) (lf 1810641) (lf 1810641)) (node (lf 3227943) (lf 93468018163726) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40133315338245) (lf 3342697) (lf 7453250300183650320406) (lf 40133315338245)) (node (lf 130304812884109) (lf 7600842271570151194654) (lf 1126030764296487016) (lf 130304812884109)) (node (lf 61028197556295) (lf 765700456734605324) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127590605) (lf 81368424022024) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 99516339658901) (lf 8855220860888101011472) (lf 135254024339482) (lf 99516339658901)) (node (lf 103366442524820) (lf 8043600163634562908200) (lf 103366442524820) (lf 103366442524820)) (node (lf 135804250415315) (lf 1157536164975558678) (lf 135804250415315) (lf 135804250415315)) (node (lf 2039929) (lf 13556596744) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280084) (lf 9150368770466037219352) (lf 1107994371124936742) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 8855364992568851546158) (lf 16980091067) (lf 16980091067)) (node (lf 6241820749) (lf 141303754309670) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 7453376395475658784780) (lf 3514795) (lf 3514795))) (node (node (lf 161631833538599) (lf 6862945485923151052828) (lf 13556596804) (lf 161631833538599)) (node (lf 118211393167559) (lf 9298086866831360507980) (lf 118211393167559) (lf 118211393167559)) (node (lf 129757943210148) (lf 141302815146088) (lf 129757943210148) (lf 129757943210148)) (node (lf 3457325) (lf 1044950571801182222) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9887797121271134789636) (lf 3252619) (lf 8560199059796312801302) (lf 9887797121271134789636)) (node (lf 97318524510351) (lf 8043618172535514284062) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439694991) (lf 141303754096652) (lf 122609439694991) (lf 122609439694991)) (node (lf 1648386740299874350) (lf 891797393312530440) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1252047979033067543) (lf 7600761203478323494936) (lf 1125991177313894436) (lf 1252047979033067543)) (node (lf 3825655833) (lf 9298059825442386935848) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 909815645750247450) (lf 5973401625) (lf 5973401625)) (node (lf 1135045110511911098) (lf 2048008) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 17044242358287) (lf 7379535382582227583000) (lf 891806189405896746) (lf 17044242358287)) (node (lf 8523341871) (lf 8043618184630142189620) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 1157555957527330858) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 130851279847436) (lf 3457297) (lf 3457297))) (node (node (lf 89464347826477860678565896) (lf 6862999529118679597084) (lf 16779231300) (lf 89464347826477860678565896)) (node (lf 99135754527527676485861384) (lf 9372026971011221946454) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500509225) (lf 141304023285864) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473729) (lf 693635711039127572) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1216014783430656015) (lf 3359103) (lf 1126030758793560086) (lf 1216014783430656015)) (node (lf 8781505959783715651726) (lf 8855364983772758523934) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 7583965201) (lf 115459526606862) (lf 7583965201) (lf 7583965201)) (node (lf 8855513644349823500462) (lf 1062940778772611080) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 119307280507029) (lf 9297870665461944008728) (lf 8781559996377811468324) (lf 119307280507029)) (node (lf 16711622809) (lf 9372080988917983051816) (lf 16711622809) (lf 16711622809)) (node (lf 16711884953) (lf 765702107411333156) (lf 16711884953) (lf 16711884953)) (node (lf 140204578889951) (lf 675616914483101708) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 7010483411371519295630) (lf 7822347312344609701912) (lf 1126008769902854186) (lf 7010483411371519295630)) (node (lf 499769) (lf 9150512902146787754038) (lf 499769) (lf 499769)) (node (lf 17114587343) (lf 1318980) (lf 17114587343) (lf 17114587343)) (node (lf 3375389) (lf 1125984578767634446) (lf 3375389) (lf 3375389))) (node (node (lf 163831125213227) (lf 9371783744745506291740) (lf 1108015263993659462) (lf 163831125213227)) (node (lf 129206509478091) (lf 88521021014024) (lf 129206509478091) (lf 129206509478091)) (node (lf 8855486620552901755048) (lf 17249026294) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3162443) (lf 909808493555908628) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 4630683653) (lf 3391835) (lf 84672461881366) (lf 4630683653)) (node (lf 97318390292621) (lf 7527028273677414498334) (lf 1062977069502005352) (lf 97318390292621)) (node (lf 130305886871693) (lf 16510099464) (lf 130305886871693) (lf 130305886871693)) (node (lf 1639378441399271468) (lf 765690004797243400) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 97316511015053) (lf 7526983229984559317008) (lf 1062934181703090202) (lf 97316511015053)) (node (lf 483381) (lf 6715425583125804515368) (lf 483381) (lf 483381)) (node (lf 1531274456747122708) (lf 909815645347594260) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 136905775440055) (lf 16777773064) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 119857371906203) (lf 7600833261072361553944) (lf 8707628905994274553894) (lf 119857371906203)) (node (lf 4094124077) (lf 7527172397661583638574) (lf 4094124077) (lf 4094124077)) (node (lf 120410684874907) (lf 1157533967026012198) (lf 120410684874907) (lf 120410684874907)) (node (lf 3219847) (lf 8560054939110678544396) (lf 3219847) (lf 3219847))) (node (node (lf 125905692598437) (lf 7379409283991684235292) (lf 16778608682) (lf 125905692598437)) (node (lf 9445588753034933305504) (lf 8855355999663247949896) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105561) (lf 141304023007302) (lf 2105561) (lf 2105561)) (node (lf 3424553) (lf 1071934784022282254) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40134926016521) (lf 3211631) (lf 891795194289618966) (lf 40134926016521)) (node (lf 8707709976289488437388) (lf 7379508364282998194206) (lf 130857722298476) (lf 8707709976289488437388)) (node (lf 61028197523471) (lf 891801246301208588) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298240007368016167116) (lf 9932275720) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 98966516727957) (lf 8043618164838932889616) (lf 8781713113267584204826) (lf 98966516727957)) (node (lf 3825655831) (lf 7379535391378320605224) (lf 3825655831) (lf 3825655831)) (node (lf 135804653068499) (lf 1071945232067444758) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775456473) (lf 1720328) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 103914386186389) (lf 7379508360984463310872) (lf 111061815083046) (lf 103914386186389)) (node (lf 12684992669) (lf 9150548926545760272430) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 141298653233194) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 8781541968785162420236) (lf 3178761) (lf 3178761))) (node (node (lf 12282306727) (lf 8043537106642709839900) (lf 16510500932) (lf 12282306727)) (node (lf 15503794375) (lf 9150666036628746534988) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 1720481) (lf 15638257831) (lf 15638257831)) (node (lf 3408175) (lf 137453047496718) (lf 3408175) (lf 3408175)))) (node (node (node (lf 94568470151309) (lf 3449251) (lf 1107996569074483222) (lf 94568470151309)) (node (lf 105015105904807) (lf 9371783745845017919518) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781650092566125297862) (lf 1157507577135939598) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203907735759) (lf 137449288450056) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14429659287) (lf 6420178589958019465240) (lf 891802890871013412) (lf 14429659287)) (node (lf 3825541145) (lf 9371864816135868874792) (lf 3825541145) (lf 3825541145)) (node (lf 8120901705) (lf 1157552657918656538) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025498287898684) (lf 639588117464072204) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 52228882915343) (lf 8043618169236979400728) (lf 1062942977796112426) (lf 52228882915343)) (node (lf 12819325087) (lf 9371864822732938641460) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 141303754342442) (lf 6376087583) (lf 6376087583)) (node (lf 3211543) (lf 7305577264003856629774) (lf 3211543) (lf 3211543))) (node (node (lf 128104984289447) (lf 7527091322972686172188) (lf 111063962566726) (lf 128104984289447)) (node (lf 118761216090310) (lf 10805583880) (lf 118761216090310) (lf 118761216090310)) (node (lf 132506789404841) (lf 141303754883180) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178821) (lf 747678906567671828) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13892722831) (lf 3506559) (lf 738675005847797786) (lf 13892722831)) (node (lf 3288702993) (lf 9150566932148176764958) (lf 3288702993) (lf 3288702993)) (node (lf 14027448465) (lf 1062938032275816462) (lf 14027448465) (lf 14027448465)) (node (lf 1974385) (lf 891806189405683720) (lf 1974385) (lf 1974385))) (node (node (lf 972878685320454294) (lf 6641584554839210524696) (lf 14094204964) (lf 972878685320454294)) (node (lf 3959775259) (lf 9371729710346070769708) (lf 3959775259) (lf 3959775259)) (node (lf 52232909840411) (lf 891802896977936420) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310257855) (lf 1125984578633416716) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 8191210140627843072142) (lf 9150512885654113337368) (lf 8781559999676346351658) (lf 8191210140627843072142)) (node (lf 96718788214909369626001440) (lf 9372026953419035902006) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778329) (lf 16778534980) (lf 778329) (lf 778329)) (node (lf 3490077) (lf 8707601871202370748430) (lf 3490077) (lf 3490077))) (node (node (lf 129205167038635) (lf 9371846795140289593372) (lf 16510402630) (lf 129205167038635)) (node (lf 119860593524939) (lf 141298384551944) (lf 119860593524939) (lf 119860593524939)) (node (lf 16040960235) (lf 693631310173929480) (lf 16040960235) (lf 16040960235)) (node (lf 3293515) (lf 9932668948) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1368207) (lf 3408225) (lf 8707601875600417259542) (lf 1368207)) (node (lf 103915460059277) (lf 8043537107742221467678) (lf 135255769628780) (lf 103915460059277)) (node (lf 990906280989769868) (lf 1157503178955145228) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139104127639725) (lf 115458250489864) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7674638256168252850316) (lf 6346436645261274316816) (lf 137449288794138) (lf 7674638256168252850316)) (node (lf 4094074917) (lf 7896017203845363302440) (lf 4094074917) (lf 4094074917)) (node (lf 121510330785941) (lf 141303754162196) (lf 121510330785941) (lf 121510330785941)) (node (lf 140204310192311) (lf 1062958370958917640) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1286173) (lf 6862972505321892069400) (lf 1062940778772856870) (lf 1286173)) (node (lf 4094074909) (lf 8043681231726390607918) (lf 4094074909) (lf 4094074909)) (node (lf 8191345281055680184474) (lf 141301338390566) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3285391) (lf 1125993374726569996) (lf 3285391) (lf 3285391))) (node (node (lf 125355869667493) (lf 8043492070646436053020) (lf 1071965570347876420) (lf 125355869667493)) (node (lf 1459208065542299652) (lf 9150512912042392404040) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 9445732885817342951584) (lf 1157554860163170378) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3195179) (lf 8560181040999756775438) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1155085) (lf 3342703) (lf 10066886678) (lf 1155085)) (node (lf 61026049810471) (lf 7379517371482252951582) (lf 16779149420) (lf 61026049810471)) (node (lf 114912858300615) (lf 141301338177548) (lf 114912858300615) (lf 114912858300615)) (node (lf 9298240007367613317292) (lf 82467935666184) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954862087519273109) (lf 9372026932528314974224) (lf 16510042138) (lf 954862087519273109)) (node (lf 135802505322663) (lf 8043618178033072422952) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116066455) (lf 135250735972374) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058409375531192) (lf 135255500324872) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 103914386137229) (lf 7379517368183718068248) (lf 8707908129171172032550) (lf 103914386137229)) (node (lf 4228341815) (lf 9372062977818008420398) (lf 4228341815) (lf 4228341815)) (node (lf 16980353243) (lf 1157536166317735978) (lf 16980353243) (lf 16980353243)) (node (lf 3326221) (lf 8560199054298754662412) (lf 3326221) (lf 3326221))) (node (node (lf 1035927981531660455) (lf 7379472334386467536924) (lf 1071986461069115460) (lf 1035927981531660455)) (node (lf 1035945575865450695) (lf 9372062994310682837068) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16577781959) (lf 17249026258) (lf 16577781959) (lf 16577781959)) (node (lf 3277107) (lf 130851414065166) (lf 3277107) (lf 3277107)))) (node (node (node (lf 918828892453732493) (lf 3219847) (lf 135254024306710) (lf 918828892453732493)) (node (lf 131404458746027) (lf 7896107270340352737310) (lf 131404458746027) (lf 131404458746027)) (node (lf 8781650092566125265038) (lf 1157516373229092878) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773485231) (lf 891802890870751240) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 963870386419859607) (lf 7379409281792660979736) (lf 11006410788) (lf 963870386419859607)) (node (lf 12416639145) (lf 9150512894450206359592) (lf 12416639145) (lf 12416639145)) (node (lf 14564384969) (lf 10805788698) (lf 14564384969) (lf 14564384969)) (node (lf 1153060608667254972) (lf 78074720927756) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 86441664369572614550798350) (lf 7896107267041817853976) (lf 137450362535978) (lf 86441664369572614550798350)) (node (lf 17114325175) (lf 7822320307239519846454) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 141300532297796) (lf 8523603999) (lf 8523603999)) (node (lf 3424537) (lf 1107966881723219982) (lf 3424537) (lf 3424537))) (node (node (lf 828759099802173604) (lf 7527109337371195686940) (lf 1071972173323550790) (lf 828759099802173604)) (node (lf 127557846040777) (lf 1319041) (lf 127557846040777) (lf 127557846040777)) (node (lf 136904835899593) (lf 135255903445102) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342661) (lf 765693305077186580) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13892968591) (lf 7526956208386795044880) (lf 747682205102555162) (lf 13892968591)) (node (lf 11879702701) (lf 9372080983420424912926) (lf 11879702701) (lf 11879702701)) (node (lf 16174948553) (lf 10805690382) (lf 16174948553) (lf 16174948553)) (node (lf 111225898279994892218925104) (lf 1062942977795899400) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 50029859676187) (lf 7527028270378879615000) (lf 1126027461198151716) (lf 50029859676187)) (node (lf 105015911211163) (lf 7822320301741961707564) (lf 105015911211163) (lf 105015911211163)) (node (lf 138003542139091) (lf 1044925284308811812) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105473) (lf 7453223273088327909388) (lf 2105473) (lf 2105473))) (node (node (lf 270361) (lf 8043744270026546003992) (lf 1062964972189745194) (lf 270361)) (node (lf 1564833) (lf 7896107285733515526202) (lf 1564833) (lf 1564833)) (node (lf 1056849) (lf 115462009790534) (lf 1056849) (lf 1056849)) (node (lf 3490079) (lf 747675608032788494) (lf 3490079) (lf 3490079))) (node (node (lf 128655344107691) (lf 8043735265026314502172) (lf 8707908148962381332554) (lf 128655344107691)) (node (lf 1679437) (lf 108862456250376) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 76970377445384) (lf 16846282987) (lf 16846282987)) (node (lf 3457357) (lf 8781541973183208931348) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 1409359877) (lf 3539279) (lf 1044950572203835412) (lf 1409359877)) (node (lf 59926403964965) (lf 9371927859933582409756) (lf 129755928952906) (lf 59926403964965)) (node (lf 59928551661581) (lf 127554154201096) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 1071933684510195720) (lf 15772246187) (lf 15772246187))) (node (node (lf 26939175854089) (lf 7600761199080276983824) (lf 8560054946807259938842) (lf 26939175854089)) (node (lf 11879686289) (lf 6715398561528040243240) (lf 11879686289) (lf 11879686289)) (node (lf 119861130461395) (lf 141304022548494) (lf 119861130461395) (lf 119861130461395)) (node (lf 9445818464107210014896) (lf 108856349327368) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1270064576834273307) (lf 8855193843688383250456) (lf 1108016361223602212) (lf 1270064576834273307)) (node (lf 1126004373065261226) (lf 9371873825534146887724) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 122610245066955) (lf 17248321572) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105599) (lf 747674508521160716) (lf 2105599) (lf 2105599))) (node (node (lf 1319057) (lf 9372080980121890029592) (lf 1126027461600804906) (lf 1319057)) (node (lf 2105533) (lf 8043708259921224646714) (lf 2105533) (lf 2105533)) (node (lf 2105567) (lf 1157554859894734918) (lf 2105567) (lf 2105567)) (node (lf 3326245) (lf 7305676343195658960910) (lf 3326245) (lf 3326245)))) (node (node (node (lf 108862792450190) (lf 3539297) (lf 6272640665065582018582) (lf 108862792450190)) (node (lf 103915460010125) (lf 6715398556030482104350) (lf 1126029664784842856) (lf 103915460010125)) (node (lf 1695823) (lf 1157515273583230988) (lf 1695823) (lf 1695823)) (node (lf 139104396091597) (lf 135249459789832) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 29139004497941) (lf 7379481334988652527632) (lf 1126008768829112346) (lf 29139004497941)) (node (lf 103915996881045) (lf 7600878305864728363048) (lf 103915996881045) (lf 103915996881045)) (node (lf 1540282755513507862) (lf 1157518572789252118) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 1117028512710705334) (lf 1044946171204288520) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 51129237069837) (lf 7895990173451506008088) (lf 7453376409769309945894) (lf 51129237069837)) (node (lf 12685107381) (lf 7896125293534955274286) (lf 12685107381) (lf 12685107381)) (node (lf 6241869901) (lf 1157555957258895398) (lf 6241869901) (lf 6241869901)) (node (lf 3416479) (lf 9395798028) (lf 3416479) (lf 3416479))) (node (node (lf 1324087980348211239) (lf 6346436651858344083484) (lf 1044946171204288580) (lf 1324087980348211239)) (node (lf 179225630408775) (lf 9372062992111659581512) (lf 179225630408775) (lf 179225630408775)) (node (lf 15906709733) (lf 135253487525962) (lf 15906709733) (lf 15906709733)) (node (lf 3375405) (lf 111060204470286) (lf 3375405) (lf 3375405)))) (node (node (node (lf 42333143932933) (lf 3482023) (lf 8707754997987748134934) (lf 42333143932933)) (node (lf 91277957943850287122169894) (lf 7600896314765679738910) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405532717255) (lf 1157555955514064908) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826438094895) (lf 137449019981832) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 47832447049751) (lf 6862891440528599253016) (lf 7453232293481722200100) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 8043681228427855724584) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401685) (lf 747686059164614682) (lf 5973401685) (lf 5973401685)) (node (lf 1144052860663447738) (lf 135255903027208) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 8117414157133615939724) (lf 8043600154838469885976) (lf 16510140454) (lf 8117414157133615939724)) (node (lf 4228309023) (lf 8855256909476329340980) (lf 4228309023) (lf 4228309023)) (node (lf 16980353229) (lf 1157552658992398378) (lf 16980353229) (lf 16980353229)) (node (lf 3375377) (lf 135254024224780) (lf 3375377) (lf 3375377))) (node (node (lf 57727112241161) (lf 7527055294175667142684) (lf 137454926282820) (lf 57727112241161)) (node (lf 57729796874311) (lf 9372062995410194464846) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 135255500791912) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375425) (lf 6272568606372032331796) (lf 3375425) (lf 3375425)))) (node (node (node (lf 43433863667727) (lf 3473789) (lf 129752439291926) (lf 43433863667727)) (node (lf 7010555477762724118670) (lf 8043699237328807100446) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436448785) (lf 1157533965415399438) (lf 5436448785) (lf 5436448785)) (node (lf 140203773255855) (lf 765703198936973320) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 84628054252200188107210760) (lf 8043492068447412797464) (lf 108862657576996) (lf 84628054252200188107210760)) (node (lf 16711622837) (lf 9298140890235679752232) (lf 16711622837) (lf 16711622837)) (node (lf 14564368537) (lf 141304022646810) (lf 14564368537) (lf 14564368537)) (node (lf 14093889002892771967038) (lf 666609715228344332) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 105014032031887) (lf 9371846792941266337816) (lf 8781541985277836836906) (lf 105014032031887)) (node (lf 516157) (lf 9371846809433940754486) (lf 516157) (lf 516157)) (node (lf 14967038159) (lf 141303082745924) (lf 14967038159) (lf 14967038159)) (node (lf 3244315) (lf 693632412504244238) (lf 3244315) (lf 3244315))) (node (node (lf 1400875) (lf 8855274910680699322396) (lf 1108013064970371142) (lf 1400875)) (node (lf 181425459003467) (lf 88520618311688) (lf 181425459003467) (lf 181425459003467)) (node (lf 136904835670185) (lf 2105590) (lf 136904835670185) (lf 136904835670185)) (node (lf 3342663) (lf 8707628896098669903892) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 2483134469) (lf 3424599) (lf 16778428436) (lf 2483134469)) (node (lf 90673421238059478307651596) (lf 6715371534432717832222) (lf 16510435402) (lf 90673421238059478307651596)) (node (lf 114912724082829) (lf 141303216979976) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129722466349) (lf 693632409685573640) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82209907429036952849072140) (lf 6420178585559972954128) (lf 891797393312874522) (lf 82209907429036952849072140)) (node (lf 16174686353) (lf 8855220874082240544808) (lf 16174686353) (lf 16174686353)) (node (lf 14631485651) (lf 747686058761961492) (lf 14631485651) (lf 14631485651)) (node (lf 140204444672231) (lf 130849266237448) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 120409073885339) (lf 6420241640352802766872) (lf 765703200681836582) (lf 120409073885339)) (node (lf 1126004372998013082) (lf 9371765740242601426990) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 122610245001371) (lf 91270270189606) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 7305676342096147333132) (lf 3162371) (lf 3162371))) (node (node (lf 1315079681179164676) (lf 6641539521041959993372) (lf 130853293113386) (lf 1315079681179164676)) (node (lf 1450145) (lf 9150566947541339553850) (lf 1450145) (lf 1450145)) (node (lf 2105565) (lf 17248600134) (lf 2105565) (lf 2105565)) (node (lf 3260711) (lf 1125993374860787726) (lf 3260711) (lf 3260711)))) (node (node (node (lf 40133852209157) (lf 3244397) (lf 945849390302838806) (lf 40133852209157)) (node (lf 6936768500368374268044) (lf 8043564129339985739806) (lf 16510681192) (lf 6936768500368374268044)) (node (lf 43435743043599) (lf 1157518572118163468) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104127590573) (lf 891794094777597960) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 117108525703317) (lf 6863008529720864587792) (lf 8707908122574102265882) (lf 117108525703317)) (node (lf 846777897163456660) (lf 8855256902879259574312) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 119311441748119) (lf 115459526672406) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693423836756377656) (lf 135253486813192) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 85837127663781805736280076) (lf 9297942723055982067736) (lf 8560199068592405823526) (lf 85837127663781805736280076)) (node (lf 12685058221) (lf 9150512897748741242926) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 137450094862374) (lf 8389369941) (lf 8389369941)) (node (lf 3522821) (lf 945864782794768396) (lf 3522821) (lf 3522821))) (node (node (lf 100617059377319) (lf 7379454319987958022172) (lf 135253486813252) (lf 100617059377319)) (node (lf 127007486189767) (lf 9371873843126332932172) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040927463) (lf 141303083581548) (lf 16040927463) (lf 16040927463)) (node (lf 3506477) (lf 1071972169565454350) (lf 3506477) (lf 3506477)))) (node (node (node (lf 95118293082253) (lf 3375481) (lf 8707773012386257649686) (lf 95118293082253)) (node (lf 131403519221931) (lf 8855274911780210950174) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405532717199) (lf 137449759145996) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192090831) (lf 115459055894536) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1252047979033116695) (lf 8043483061248158040088) (lf 7453250307880231714852) (lf 1252047979033116695)) (node (lf 8120639543) (lf 9371846801737359360040) (lf 8120639543) (lf 8120639543)) (node (lf 5973385289) (lf 115459526705178) (lf 5973385289) (lf 5973385289)) (node (lf 1144052309766652090) (lf 16779231240) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 34636696870935) (lf 7527109335172172431384) (lf 909820588183814186) (lf 34636696870935)) (node (lf 8523341855) (lf 7822320306140008218676) (lf 8523341855) (lf 8523341855)) (node (lf 6376087639) (lf 11409825834) (lf 6376087639) (lf 6376087639)) (node (lf 3490065) (lf 16509927436) (lf 3490065) (lf 3490065))) (node (node (lf 97318121824421) (lf 8043591149838238384156) (lf 8560199086184591867974) (lf 97318121824421)) (node (lf 128107132035271) (lf 9372081014206750490710) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621357445551554600) (lf 1071986464491683948) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3506497) (lf 738671707312914452) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1216014783430770703) (lf 3383707) (lf 16510009366) (lf 1216014783430770703)) (node (lf 8781505959783715618958) (lf 9298086841542593069086) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448525) (lf 141301338193934) (lf 14027448525) (lf 14027448525)) (node (lf 9372026984762365821102) (lf 1071947978161569800) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 119309428007061) (lf 9371657641756916432920) (lf 111061680865316) (lf 119309428007061)) (node (lf 1531963) (lf 7527055302971760164908) (lf 1531963) (lf 1531963)) (node (lf 9150562459341049888920) (lf 1157518573728776228) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140204578889919) (lf 82472767504396) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 8191075032088930599054) (lf 7896134288639582126104) (lf 945866983831322666) (lf 8191075032088930599054)) (node (lf 499761) (lf 9371900852629469298742) (lf 499761) (lf 499761)) (node (lf 14966972575) (lf 1056836) (lf 14966972575) (lf 14966972575)) (node (lf 3391773) (lf 6272631653468280750094) (lf 3391773) (lf 3391773))) (node (node (lf 163831125229611) (lf 7600959364060951412764) (lf 130855172161606) (lf 163831125229611)) (node (lf 129207314784459) (lf 90170758299656) (lf 129207314784459) (lf 129207314784459)) (node (lf 9150634525732254580904) (lf 639588113840177160) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3195211) (lf 115458653585428) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 4630814725) (lf 3490139) (lf 1125984579304505366) (lf 4630814725)) (node (lf 103915460059301) (lf 7600815249972386922526) (lf 15570976872) (lf 103915460059301)) (node (lf 130306155323533) (lf 17248993288) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057873101) (lf 78069889089544) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 114908697059469) (lf 7600770206279531741200) (lf 1071941381092048922) (lf 114908697059469)) (node (lf 483383) (lf 7379508369780556333096) (lf 483383) (lf 483383)) (node (lf 1531274456545656852) (lf 115459526656020) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 136905775308983) (lf 909835981346619400) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 981886983952629915) (lf 7895981166252251250712) (lf 93469628776486) (lf 981886983952629915)) (node (lf 4094124061) (lf 7600959373956556062766) (lf 4094124061) (lf 4094124061)) (node (lf 138003407855771) (lf 909818394999078950) (lf 138003407855771) (lf 138003407855771)) (node (lf 3227907) (lf 8707628891700623392780) (lf 3227907) (lf 3227907))) (node (node (lf 125906229502117) (lf 7526983236581629083676) (lf 137455463645226) (lf 125906229502117)) (node (lf 46734412161093) (lf 9150503904843137646664) (lf 46734412161093) (lf 46734412161093)) (node (lf 1777825) (lf 115462278225994) (lf 1777825) (lf 1777825)) (node (lf 3457321) (lf 9530015758) (lf 3457321) (lf 3457321)))) (node (node (node (lf 40134926082057) (lf 3244399) (lf 909809593067536406) (lf 40134926082057)) (node (lf 1433647) (lf 7896017198347805163550) (lf 1108016366055440492) (lf 1433647)) (node (lf 61029271330831) (lf 1157533965281181708) (lf 61029271330831) (lf 61029271330831)) (node (lf 9298240007368016167084) (lf 137448885747720) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 116558702772373) (lf 7600959357463881646096) (lf 129752707727386) (lf 116558702772373)) (node (lf 4228309015) (lf 7600896320263237877800) (lf 4228309015) (lf 4228309015)) (node (lf 135804116164807) (lf 1157555956185153558) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456441) (lf 16510500872) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121506572230805) (lf 7600869289869380583448) (lf 1107996570148225062) (lf 121506572230805)) (node (lf 16980091053) (lf 9150666020136072118318) (lf 16980091053) (lf 16980091053)) (node (lf 8389369885) (lf 891806195512819754) (lf 8389369885) (lf 8389369885)) (node (lf 3211529) (lf 108861046964236) (lf 3211529) (lf 3211529))) (node (node (lf 15503532199) (lf 9150341751067296202780) (lf 1071984262045827140) (lf 15503532199)) (node (lf 127008023109831) (lf 9298239989218691383372) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577847527) (lf 2105554) (lf 16577847527) (lf 16577847527)) (node (lf 3506479) (lf 127552879132686) (lf 3506479) (lf 3506479)))) (node (node (node (lf 112160656195725) (lf 3506553) (lf 1126010967583965206) (lf 112160656195725)) (node (lf 96218744414351) (lf 7527172388865490616350) (lf 96218744414351) (lf 96218744414351)) (node (lf 8191291231262545068174) (lf 738678859104550926) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735727) (lf 747687700647411720) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12282224791) (lf 6641539518842936737816) (lf 909817289648930852) (lf 12282224791)) (node (lf 8120639529) (lf 7822347321140702724136) (lf 8120639529) (lf 8120639529)) (node (lf 5973286937) (lf 1157554856941944858) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025498287898684) (lf 7305550241306580729868) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 52231030431771) (lf 7527172385566955733016) (lf 1071950177185071146) (lf 52231030431771)) (node (lf 17114325179) (lf 7379535399074901999670) (lf 17114325179) (lf 17114325179)) (node (lf 8523604055) (lf 137450363297834) (lf 8523604055) (lf 8523604055)) (node (lf 3227927) (lf 945837295137882126) (lf 3227927) (lf 3227927))) (node (node (lf 128105521160359) (lf 8043600157037493141532) (lf 1107996572295708742) (lf 128105521160359)) (node (lf 127557309112518) (lf 88520082333708) (lf 127557309112518) (lf 127557309112518)) (node (lf 128108608430249) (lf 137454792482924) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195205) (lf 8781397857995132813332) (lf 3195205) (lf 3195205)))) (node (node (node (lf 96217938927759) (lf 3539327) (lf 90170288537626) (lf 96217938927759)) (node (lf 7583703085) (lf 9298140884738121613342) (lf 7583703085) (lf 7583703085)) (node (lf 14027432137) (lf 1157554856136638478) (lf 14027432137) (lf 14027432137)) (node (lf 62129856946281) (lf 909820588183601160) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 972878685320454292) (lf 6715371531134182948888) (lf 137453047676964) (lf 972878685320454292)) (node (lf 103916399583387) (lf 9371765739143089799212) (lf 103916399583387) (lf 103916399583387)) (node (lf 1558297154291458122) (lf 1157533966891794468) (lf 1558297154291458122) (lf 1558297154291458122)) (node (lf 9445881521099733975230) (lf 6125057699778824273932) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1318945) (lf 9298086838244058185752) (lf 111062083518506) (lf 1318945)) (node (lf 1564861) (lf 9372062982216054931510) (lf 1564861) (lf 1564861)) (node (lf 778321) (lf 17249026116) (lf 778321) (lf 778321)) (node (lf 3522845) (lf 90169483231246) (lf 3522845) (lf 3522845))) (node (node (lf 102266259734699) (lf 8043699236229295472668) (lf 16778838086) (lf 102266259734699)) (node (lf 128656686547147) (lf 93469293232136) (lf 128656686547147) (lf 128656686547147)) (node (lf 16846266603) (lf 738667307118723080) (lf 16846266603) (lf 16846266603)) (node (lf 3342667) (lf 135249862885396) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1630351) (lf 3440993) (lf 8781388851895389683734) (lf 1630351)) (node (lf 130303739125901) (lf 9150341752166807830558) (lf 15973630062) (lf 130303739125901)) (node (lf 1062963875027697804) (lf 725160913262510092) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 130307900154029) (lf 1044913185854963720) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 936845490254913678) (lf 7895963147455695224848) (lf 8560181047596826542106) (lf 936845490254913678)) (node (lf 3557072917) (lf 8043591156435308150824) (lf 3557072917) (lf 3557072917)) (node (lf 120960776315090) (lf 738678859641421846) (lf 120960776315090) (lf 120960776315090)) (node (lf 135805189939383) (lf 1071965570347876360) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15944730714125) (lf 7379481339386699038744) (lf 1071947978161815590) (lf 15944730714125)) (node (lf 8389107765) (lf 8855337970971087274030) (lf 8389107765) (lf 8389107765)) (node (lf 9224371956933029675162) (lf 1044926383820439590) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293443) (lf 891789696731480076) (lf 3293443) (lf 3293443))) (node (node (lf 125356406538405) (lf 8855148809891132719132) (lf 13288128580) (lf 125356406538405)) (node (lf 1459212463588810756) (lf 9371873840927309676616) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1892581) (lf 1071967772794011722) (lf 1892581) (lf 1892581)) (node (lf 3244331) (lf 108861181181966) (lf 3244331) (lf 3244331)))) (node (node (node (lf 15944059559941) (lf 3375473) (lf 135249997103126) (lf 15944059559941)) (node (lf 34637770743823) (lf 8043600158137004769310) (lf 16510730350) (lf 34637770743823)) (node (lf 131405666967755) (lf 1044923633632083980) (lf 131405666967755) (lf 131405666967755)) (node (lf 1957999) (lf 891795194289242120) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 9372080975723843518480) (lf 16778477594) (lf 1237015)) (node (lf 135801968320663) (lf 7527172394363048755240) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 141303754178582) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139105067032763) (lf 137454523580424) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 121506572181645) (lf 7527091320773662916632) (lf 127554489745446) (lf 121506572181645)) (node (lf 4228341807) (lf 9372080992216517935150) (lf 4228341807) (lf 4228341807)) (node (lf 14832853149) (lf 115460129767457) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 8707773006888699510796) (lf 3211535) (lf 3211535))) (node (node (lf 1384489) (lf 8043555121041219354652) (lf 15838576708) (lf 1384489)) (node (lf 1646665) (lf 9372081008709192351820) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 1157554862176436328) (lf 16577781927) (lf 16577781927)) (node (lf 3309875) (lf 1126030758256689166) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1171471) (lf 3375485) (lf 127553416003606) (lf 1171471)) (node (lf 131403384971407) (lf 8043681222930297585694) (lf 131403384971407) (lf 131403384971407)) (node (lf 8781650092016033906830) (lf 765700456868823054) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131407411798191) (lf 909817289648668680) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 1253401) (lf 7526983234382605828120) (lf 135250936627236) (lf 1253401)) (node (lf 12416639129) (lf 7896161319033439420456) (lf 12416639129) (lf 12416639129)) (node (lf 16711885015) (lf 17248239642) (lf 16711885015) (lf 16711885015)) (node (lf 2089087) (lf 1107963583054069772) (lf 2089087) (lf 2089087))) (node (node (lf 86441664369572614550765582) (lf 8043681219631762702360) (lf 7453376411968333201450) (lf 86441664369572614550765582)) (node (lf 12819226783) (lf 7896107283534492270646) (lf 12819226783) (lf 12819226783)) (node (lf 14967070935) (lf 111061479538756) (lf 14967070935) (lf 14967070935)) (node (lf 3473689) (lf 7305586271203111387150) (lf 3473689) (lf 3473689))) (node (node (lf 8560118009301034123428) (lf 7600896313666168111132) (lf 14094483526) (lf 8560118009301034123428)) (node (lf 1663051) (lf 16778535041) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 141303754899566) (lf 128108474212521) (lf 128108474212521)) (node (lf 3162439) (lf 7305676346494193844244) (lf 3162439) (lf 3162439)))) (node (node (node (lf 113811198828687) (lf 7600743184681767469072) (lf 91269800181786) (lf 113811198828687)) (node (lf 11879702697) (lf 6420241649148895789096) (lf 11879702697) (lf 11879702697)) (node (lf 14027399313) (lf 17248141326) (lf 14027399313) (lf 14027399313)) (node (lf 132507192107241) (lf 1071950177184858120) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 50031738724379) (lf 7600815246673852039192) (lf 8781713118765142343716) (lf 50031738724379)) (node (lf 138001528610987) (lf 7600977387255553949740) (lf 138001528610987) (lf 138001528610987)) (node (lf 121510733439131) (lf 1157552658589745188) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056895) (lf 90169349013516) (lf 1056895) (lf 1056895))) (node (node (lf 270353) (lf 9150548914451132366872) (lf 1071972171444502570) (lf 270353)) (node (lf 2105535) (lf 8043681238323460374586) (lf 2105535) (lf 2105535)) (node (lf 106390194915959185433296928) (lf 141301338652742) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3178789) (lf 7453232281387094294542) (lf 3178789) (lf 3178789))) (node (node (lf 128655344124075) (lf 8043744272225569259548) (lf 8781695125257353756746) (lf 128655344124075)) (node (lf 51132458688581) (lf 141300532297736) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943819) (lf 891789696731021320) (lf 16040943819) (lf 16040943819)) (node (lf 3490125) (lf 108861583835156) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 2483101701) (lf 3391829) (lf 14094073876) (lf 2483101701)) (node (lf 59926403964941) (lf 6346436652957855711262) (lf 130855440597066) (lf 59926403964941)) (node (lf 100344827939109294114947084) (lf 141302814277640) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 9395339272) (lf 1941613) (lf 1941613))) (node (node (lf 44531361898505) (lf 8043483056850111528976) (lf 8707628899397204787226) (lf 44531361898505)) (node (lf 16174686381) (lf 7379481348182792060968) (lf 16174686381) (lf 16174686381)) (node (lf 119861130461395) (lf 725164212334313492) (lf 119861130461395) (lf 119861130461395)) (node (lf 9445818464107209818288) (lf 111055641018376) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1270064576834289691) (lf 9150341748868272947224) (lf 1126030759733084196) (lf 1270064576834289691)) (node (lf 1126004373065261210) (lf 7379508373079091216430) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003676356819) (lf 141303754293284) (lf 138003676356819) (lf 138003676356819)) (node (lf 2105597) (lf 91268860657676) (lf 2105597) (lf 2105597))) (node (node (lf 1351717) (lf 6198817663272125448220) (lf 8781713122063677227050) (lf 1351717)) (node (lf 1515697) (lf 8855364999165921312826) (lf 1515697) (lf 1515697)) (node (lf 1826977) (lf 1071965573770756166) (lf 1826977) (lf 1826977)) (node (lf 3162407) (lf 7453250295785603809294) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13745036271621) (lf 3178857) (lf 7453232285785140805654) (lf 13745036271621)) (node (lf 130304812884133) (lf 6862972508620426952734) (lf 130857453863016) (lf 130304812884133)) (node (lf 61028331806795) (lf 747686058225090572) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104396091565) (lf 675621309442588680) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 46731190542357) (lf 7527055287578597376016) (lf 111061009776666) (lf 46731190542357)) (node (lf 846777897163456660) (lf 7822239234749645635624) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1540282755446259734) (lf 891801246972297238) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 9372063017957162926262) (lf 1062960569982205960) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 85835946946058649289785356) (lf 8043564126041450856472) (lf 8781541983078813581350) (lf 85835946946058649289785356)) (node (lf 12685107373) (lf 9371864819434403758126) (lf 12685107373) (lf 12685107373)) (node (lf 8389369947) (lf 17248337958) (lf 8389369947) (lf 8389369947)) (node (lf 3449251) (lf 135249326014476) (lf 3449251) (lf 3449251))) (node (node (lf 161631296618535) (lf 6420223628153316507676) (lf 1062960569982206020) (lf 161631296618535)) (node (lf 179226167279687) (lf 9372081006510169096264) (lf 179226167279687) (lf 179226167279687)) (node (lf 15638241445) (lf 141303754604618) (lf 15638241445) (lf 15638241445)) (node (lf 3391789) (lf 1107996568537612302) (lf 3391789) (lf 3391789)))) (node (node (node (lf 42334217805837) (lf 3506545) (lf 8781541974282720559126) (lf 42334217805837)) (node (lf 91277957943850287122137102) (lf 7822257243650597011486) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 113813078204559) (lf 10805673996) (lf 113813078204559) (lf 113813078204559)) (node (lf 1648386740367253582) (lf 747682203089190920) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 1252030385236410391) (lf 7379400274593406222360) (lf 945847192219074596) (lf 1252030385236410391)) (node (lf 1515577) (lf 8855337967672552390696) (lf 1515577) (lf 1515577)) (node (lf 5973401673) (lf 1157516374034399258) (lf 5973401673) (lf 5973401673)) (node (lf 1144052860663316666) (lf 137454926282760) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8117414157133615890572) (lf 9150404799263056248856) (lf 16778575910) (lf 8117414157133615890572)) (node (lf 8523341879) (lf 9297978767246163886132) (lf 8523341879) (lf 8523341879)) (node (lf 14832738461) (lf 1157554858015686698) (lf 14832738461) (lf 14832738461)) (node (lf 3408145) (lf 127552744914956) (lf 3408145) (lf 3408145))) (node (node (lf 57727112224777) (lf 7600842270470639566876) (lf 2015300) (lf 57727112224777)) (node (lf 57729259986953) (lf 9372081009808703979598) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 141303754850408) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408193) (lf 675621312529612820) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1215997190170869775) (lf 3506557) (lf 1126029659281915926) (lf 1215997190170869775)) (node (lf 8781505959783715651750) (lf 9371864810638310735902) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7583965257) (lf 909815644944941070) (lf 7583965257) (lf 7583965257)) (node (lf 9372026984762366017742) (lf 91264028819464) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 84628054252200188107194376) (lf 8855148807692109463576) (lf 1126008769500200996) (lf 84628054252200188107194376)) (node (lf 12416524441) (lf 9372026945722454507560) (lf 12416524441) (lf 12416524441)) (node (lf 16711885001) (lf 747687708901818404) (lf 16711885001) (lf 16711885001)) (node (lf 14093889002892771967038) (lf 81373255860236) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 122606218076303) (lf 7600977376260437671960) (lf 108863060230186) (lf 122606218076303)) (node (lf 516153) (lf 9371864823832450269238) (lf 516153) (lf 516153)) (node (lf 17114587351) (lf 141303216980036) (lf 17114587351) (lf 17114587351)) (node (lf 3277083) (lf 8707556835206096961550) (lf 3277083) (lf 3277083))) (node (node (lf 32438747504683) (lf 9150422815860589019164) (lf 8781713137456840015942) (lf 32438747504683)) (node (lf 181425459019851) (lf 88520752545800) (lf 181425459019851) (lf 181425459019851)) (node (lf 9150666052579048063176) (lf 2048161) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424585) (lf 93468420816916) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 4630618117) (lf 3539287) (lf 7305604289999667413014) (lf 4630618117)) (node (lf 90673421238059478307602444) (lf 6862945487022662680606) (lf 16778870858) (lf 90673421238059478307602444)) (node (lf 130306960629963) (lf 1318920) (lf 130306960629963) (lf 130306960629963)) (node (lf 68726792233005) (lf 738668406630367240) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 82209907429036952849072136) (lf 6862900443329807499280) (lf 115459056238618) (lf 82209907429036952849072136)) (node (lf 3959873589) (lf 9150368779262130241576) (lf 3959873589) (lf 3959873589)) (node (lf 1744981) (lf 88520618704916) (lf 1744981) (lf 1744981)) (node (lf 140204444672215) (lf 557064) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 120409073901723) (lf 7379472332187444281368) (lf 7305676356389798494246) (lf 120409073901723)) (node (lf 1548349) (lf 7896044228741662457902) (lf 1548349) (lf 1548349)) (node (lf 138003676356763) (lf 141298384797734) (lf 138003676356763) (lf 138003676356763)) (node (lf 3187075) (lf 7453250294686092181516) (lf 3187075) (lf 3187075))) (node (node (lf 1315079681447600132) (lf 6715326497336932417564) (lf 1126030760135737386) (lf 1315079681447600132)) (node (lf 2105521) (lf 9298140900131284402234) (lf 2105521) (lf 2105521)) (node (lf 1810593) (lf 135253219090502) (lf 1810593) (lf 1810593)) (node (lf 3309863) (lf 909805195021025294) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541666230281) (lf 3309933) (lf 93468555034646) (lf 22541666230281)) (node (lf 8707709976289488486564) (lf 8855220868584682405918) (lf 16779116648) (lf 8707709976289488486564)) (node (lf 52232104534031) (lf 88520081833996) (lf 52232104534031) (lf 52232104534031)) (node (lf 130307497500845) (lf 909808493555515400) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117110136316053) (lf 7379517363785671557136) (lf 8781695098869074690074) (lf 117110136316053)) (node (lf 1499191) (lf 9150404808059149271080) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 141301338259478) (lf 135804250415303) (lf 135804250415303)) (node (lf 13872528070709319761976) (lf 137452510068744) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 85837127663781805736230924) (lf 9371729699350954491928) (lf 8707773021182350671910) (lf 85837127663781805736230924)) (node (lf 12685058205) (lf 9298086850338686091310) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 141304022745126) (lf 6241820701) (lf 6241820701)) (node (lf 3547567) (lf 8560181039900245147660) (lf 3547567) (lf 3547567))) (node (node (lf 11745435815) (lf 7600815248872875294748) (lf 137452510068804) (lf 11745435815)) (node (lf 13893181639) (lf 8855392030659290234956) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 130855977885806) (lf 16577798375) (lf 16577798375)) (node (lf 3522861) (lf 14094024718) (lf 3522861) (lf 3522861)))) (node (node (node (lf 112711552868493) (lf 3408249) (lf 8781559988681230073878) (lf 112711552868493)) (node (lf 131403519221927) (lf 9150422816960100646942) (lf 131403519221927) (lf 131403519221927)) (node (lf 131406606491847) (lf 141304022532108) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507192090799) (lf 1071941381091704840) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671562903) (lf 6198817661073102192664) (lf 8560054952304818077732) (lf 10671562903)) (node (lf 3825639449) (lf 8855355982071061905448) (lf 3825639449) (lf 3825639449)) (node (lf 8120901717) (lf 141301338292250) (lf 8120901717) (lf 8120901717)) (node (lf 2072701) (lf 6051171644292049518604) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915351) (lf 7600896311467144855576) (lf 115460129980458) (lf 52228882915351)) (node (lf 12819325111) (lf 7896107282434980642868) (lf 12819325111) (lf 12819325111)) (node (lf 6376087631) (lf 17248370730) (lf 6376087631) (lf 6376087631)) (node (lf 3522833) (lf 16778362892) (lf 3522833) (lf 3522833))) (node (node (lf 101716168335525) (lf 6863008536317934354460) (lf 8707773038774536716358) (lf 101716168335525)) (node (lf 128107668906183) (lf 9372063014101892137072) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621361843598065704) (lf 1157555961956515948) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3522881) (lf 1107975678219026452) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10671497359) (lf 3441023) (lf 16778444822) (lf 10671497359)) (node (lf 8781505959233624260750) (lf 8043744273325080887326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448521) (lf 1044923633766301710) (lf 14027448521) (lf 14027448521)) (node (lf 9372026984762097385646) (lf 11140382728) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 828750302635278484) (lf 6346436649659320827928) (lf 1107996570014007332) (lf 828750302635278484)) (node (lf 4228341803) (lf 7600842279266732589100) (lf 4228341803) (lf 4228341803)) (node (lf 1794139) (lf 90170758561828) (lf 1794139) (lf 1794139)) (node (lf 140204578824383) (lf 693631312992616460) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8191210140627843104918) (lf 8043708241229526974488) (lf 8560199070791429079082) (lf 8191210140627843104918)) (node (lf 1056829) (lf 9371909859828724056118) (lf 1056829) (lf 1056829)) (node (lf 17114587295) (lf 2105412) (lf 17114587295) (lf 17114587295)) (node (lf 3440925) (lf 738668408778031118) (lf 3440925) (lf 3440925))) (node (node (lf 102816082665643) (lf 8043681221830785957916) (lf 1108016363505303622) (lf 102816082665643)) (node (lf 129207314800843) (lf 141298250317832) (lf 129207314800843) (lf 129207314800843)) (node (lf 9150666052579047833768) (lf 666609712007053320) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3244363) (lf 1044916484390289428) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 78582687194285503361908741) (lf 3318163) (lf 738672806824542230) (lf 78582687194285503361908741)) (node (lf 95119232770189) (lf 7822176178857304195102) (lf 1071986467780018284) (lf 95119232770189)) (node (lf 130306960629901) (lf 16778534920) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057873069) (lf 891790796242665480) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 792721505079378060) (lf 8043492064049366286352) (lf 10335322138) (lf 792721505079378060)) (node (lf 168229171806260) (lf 7600869298665473605672) (lf 168229171806260) (lf 168229171806260)) (node (lf 12544200349672429617172) (lf 1157552657516003348) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 140204310323415) (lf 115462009045000) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 119859250954395) (lf 6641611576436974796824) (lf 909818389160558630) (lf 119859250954395)) (node (lf 8389107771) (lf 7822320302841473335342) (lf 8389107771) (lf 8389107771)) (node (lf 138003407790235) (lf 1157536166049300518) (lf 138003407790235) (lf 138003407790235)) (node (lf 3252619) (lf 8781415867995595816972) (lf 3252619) (lf 3252619))) (node (node (lf 98967590600869) (lf 7600770212876601507868) (lf 909835981346619460) (lf 98967590600869)) (node (lf 42336097181701) (lf 9371864833728054919240) (lf 42336097181701) (lf 42336097181701)) (node (lf 2105553) (lf 1044946175029739594) (lf 2105553) (lf 2105553)) (node (lf 3522857) (lf 7453376396575170412558) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9740205152083120300036) (lf 3285391) (lf 115458787803158) (lf 9740205152083120300036)) (node (lf 61026184060967) (lf 8043591150937750011934) (lf 1126030764564922476) (lf 61026184060967)) (node (lf 100948774286038799349235726) (lf 909815644810723340) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8855504637150434525356) (lf 738672804676943880) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 116560313385109) (lf 7600977371862391160848) (lf 1126029659550351386) (lf 116560313385109)) (node (lf 3691307031) (lf 7822257249148155150376) (lf 3691307031) (lf 3691307031)) (node (lf 118211661586583) (lf 10805755926) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315055288) (lf 1071984262045827080) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 103914386186381) (lf 7896017195049270280216) (lf 1126010968657707046) (lf 103914386186381)) (node (lf 16980091037) (lf 9298239972726016966702) (lf 16980091037) (lf 16980091037)) (node (lf 14832853205) (lf 1157533967294447658) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 1107994369380106252) (lf 3178765) (lf 3178765))) (node (node (lf 12282355879) (lf 9371702679952213475356) (lf 15570108484) (lf 12282355879)) (node (lf 14430101703) (lf 9372026965513663807564) (lf 14430101703) (lf 14430101703)) (node (lf 16040911047) (lf 17248993490) (lf 16040911047) (lf 16040911047)) (node (lf 3162419) (lf 129751902421006) (lf 3162419) (lf 3162419)))) (node (node (node (lf 112161729937549) (lf 3539321) (lf 1062964970847567894) (lf 112161729937549)) (node (lf 131403384971431) (lf 7600959365160463040542) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781587041621250719886) (lf 1157515273717448718) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507191861423) (lf 765702099425329160) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14429708439) (lf 6715326495137909162008) (lf 1062939679261229092) (lf 14429708439)) (node (lf 8120639513) (lf 7896134297435675148328) (lf 8120639513) (lf 8120639513)) (node (lf 8120901657) (lf 1071945232335880218) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606779068) (lf 945833996468731916) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 34636696838159) (lf 7600959361861928157208) (lf 11409063978) (lf 34636696838159)) (node (lf 12819292335) (lf 8043618185729653817398) (lf 12819292335) (lf 12819292335)) (node (lf 8523604047) (lf 141304022777898) (lf 8523604047) (lf 8523604047)) (node (lf 3277079) (lf 8707529813608332689422) (lf 3277079) (lf 3277079))) (node (node (lf 128104984289445) (lf 9371765730346996776988) (lf 1126010970805190726) (lf 128104984289445)) (node (lf 127557845983430) (lf 88520216551438) (lf 127557845983430) (lf 127557845983430)) (node (lf 136905372803301) (lf 141304023318636) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227973) (lf 1107976777730670612) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11745353871) (lf 5829855753602429288464) (lf 1107975678621679642) (lf 11745353871)) (node (lf 3288670225) (lf 9371927861033094037534) (lf 3288670225) (lf 3288670225)) (node (lf 16174948557) (lf 1071945231530573838) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279995991998988336) (lf 115460129767432) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 1269787) (lf 6862945483724127797272) (lf 8781695104366632828964) (lf 1269787)) (node (lf 138001394393259) (lf 7379535393577343860780) (lf 138001394393259) (lf 138001394393259)) (node (lf 1558297154291458074) (lf 909817295487451172) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 9445881521099197104318) (lf 6272631652368769122316) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 270367) (lf 9371873814539030609944) (lf 1107996570416660522) (lf 270367)) (node (lf 1564857) (lf 9372080996614564446262) (lf 1564857) (lf 1564857)) (node (lf 761937) (lf 909835987185123398) (lf 761937) (lf 761937)) (node (lf 3359007) (lf 1107975677816373262) (lf 3359007) (lf 3359007))) (node (node (lf 1053944579064430763) (lf 9371864809538799108124) (lf 1044950575827714122) (lf 1053944579064430763)) (node (lf 128657491853515) (lf 10805084168) (lf 128657491853515) (lf 128657491853515)) (node (lf 15906726091) (lf 747674506507681800) (lf 15906726091) (lf 15906726091)) (node (lf 3375437) (lf 137448886140948) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1368215) (lf 3473761) (lf 90170020102166) (lf 1368215)) (node (lf 97318390243469) (lf 6862963501421172195358) (lf 2015442) (lf 97318390243469)) (node (lf 8707854109071898132620) (lf 1157506477490077708) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091621) (lf 1062927584632881160) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 936845490254913676) (lf 6420241635954756255760) (lf 8707755000186771390490) (lf 936845490254913676)) (node (lf 33538661720085) (lf 9150395800859894513704) (lf 33538661720085) (lf 33538661720085)) (node (lf 120960776315028) (lf 747686058896179222) (lf 120960776315028) (lf 120960776315028)) (node (lf 1144050661371723990) (lf 13288128520) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 33537051025429) (lf 7527055291976643887128) (lf 11140628518) (lf 33537051025429)) (node (lf 4094009373) (lf 9150485876150976970798) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029609626) (lf 1157552658723962918) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3318163) (lf 909804095509397516) (lf 3318163) (lf 3318163))) (node (node (lf 125356406571173) (lf 9150296715071022415900) (lf 135253218345028) (lf 125356406571173)) (node (lf 1459212463857246212) (lf 8855401035659521736776) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1925349) (lf 1157555959674814538) (lf 1925349) (lf 1925349)) (node (lf 3260715) (lf 1126008768023805966) (lf 3260715) (lf 3260715)))) (node (node (node (lf 24740957921293) (lf 3408241) (lf 137449020358678) (lf 24740957921293)) (node (lf 61026049810447) (lf 9371765731446508404766) (lf 16779165806) (lf 61026049810447)) (node (lf 114912858300559) (lf 1157552656979132428) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826572574799) (lf 909809593067159560) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 30238650343447) (lf 5829873772398985314328) (lf 6272640672762163413028) (lf 30238650343447)) (node (lf 855785096552431766) (lf 7600959370658021179432) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 9076798002144061571222) (lf 137449759227926) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204578660539) (lf 15838576648) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 121508719730837) (lf 7600878297068635340824) (lf 129753513033766) (lf 121508719730837)) (node (lf 4228341791) (lf 7379517383576880857140) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 115460130742314) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 8781559983183671934988) (lf 3244303) (lf 3244303))) (node (node (lf 31338833174565) (lf 9297933718055750565916) (lf 137454792048708) (lf 31338833174565)) (node (lf 44535120453701) (lf 9150666037728258162766) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 1157555961688080488) (lf 15503777959) (lf 15503777959)) (node (lf 3391797) (lf 16509943822) (lf 3391797) (lf 3391797)))) (node (node (node (lf 25840603766799) (lf 3391869) (lf 1108013061749145622) (lf 25840603766799)) (node (lf 131404458746023) (lf 9150485867354883948574) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436465225) (lf 1157518572252381198) (lf 5436465225) (lf 5436465225)) (node (lf 140203773452495) (lf 1071946878649925640) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13745439023113) (lf 7600770210677578252312) (lf 137449959882788) (lf 13745439023113)) (node (lf 16711622839) (lf 8043744278822639026216) (lf 16711622839) (lf 16711622839)) (node (lf 14564384921) (lf 135250736005146) (lf 14564384921) (lf 14564384921)) (node (lf 1720445434923434078) (lf 6051198665889813790732) (lf 1720445434923434078) (lf 1720445434923434078))) (node (node (lf 87421577519247) (lf 8855337958876459368472) (lf 945864784808034346) (lf 87421577519247)) (node (lf 17114325167) (lf 8043681236124437119030) (lf 17114325167) (lf 17114325167)) (node (lf 14967070927) (lf 111059332055108) (lf 14967070927) (lf 14967070927)) (node (lf 3490073) (lf 7453160223793056235534) (lf 3490073) (lf 3490073))) (node (node (lf 1044931881915957412) (lf 7822257242551085383708) (lf 135254024699974) (lf 1044931881915957412)) (node (lf 50033081294923) (lf 88520081375240) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803273) (lf 137454926700654) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211591) (lf 7453250299084138692628) (lf 3211591) (lf 3211591)))) (node (node (node (lf 927837191354318991) (lf 5829873768000938803216) (lf 1125991176642805786) (lf 927837191354318991)) (node (lf 11879702673) (lf 7379472340983537303592) (lf 11879702673) (lf 11879702673)) (node (lf 16174948497) (lf 135250735906830) (lf 16174948497) (lf 16174948497)) (node (lf 132507192107217) (lf 11408850952) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 50031738740763) (lf 7822176175558769311768) (lf 129753378816036) (lf 50031738740763)) (node (lf 138001528610971) (lf 9371864818334892130348) (lf 138001528610971) (lf 138001528610971)) (node (lf 138003542139083) (lf 1157554857613033508) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056893) (lf 1107975677682155532) (lf 1056893) (lf 1056893))) (node (node (lf 1319071) (lf 9371909843336049639448) (lf 14094254122) (lf 1319071)) (node (lf 1548473) (lf 9150485882748046737466) (lf 1548473) (lf 1548473)) (node (lf 1827037) (lf 1044943976006484038) (lf 1827037) (lf 1827037)) (node (lf 3195173) (lf 91268994875406) (lf 3195173) (lf 3195173))) (node (node (lf 1417261) (lf 8855419025868775440412) (lf 127556905664586) (lf 1417261)) (node (lf 59928551710789) (lf 111061479538696) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 909804095508938760) (lf 16040943787) (lf 16040943787)) (node (lf 3539277) (lf 8560199058696801173524) (lf 3539277) (lf 3539277)))))))
set_option maxRecDepth 524288 in
private def p34142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9c014805d0012128c185912325de073c1bb838902d6283a251c0810236015407e84ef0452089407b80bd0056009c01484a3082218046af92ef0d960e2c36d4d5f86060df41aa92ba894714a407e81ff0eae052c013808702fa00248a68d5f222e07ac3cd87130ea603242a684a30046465a977d2e3032223dc96d8ab2a5db0a8c0e7819ca5c702cc97180b8a5d728a496d88d2a5d31b2c38392e78a8a1b6a972c767106e1e7a971c4e525b133561f18cd503d54b862dc81baa5bf17ec96ec5b90b454b6e0c184e901e54b660c180f2a5af10b48cc52d582fe0d4c0b5473d8e7a216c3f652cf8b7a4b3a969c06d25a34afc3f052cf8b760092966c5fb25854b2e2db85a2a59317fc2d152c786464aaa962c5ff258716d42d152c180da1e2c95fc84b0e7d4af630283f8a5771b6c36152b98fbe1c4c3f683e2a56f1ba42da86a8a56b17ec2d152b38bf6199a958c8450ee14abe37e85570dcd4ab637e86e6a5571bfc29a8373025e1f1c954c8610ed94a9e38186790fe30dcc42188450f951d5e0a5802700520adc3ab471b820e1d9c38d87f107cd13d6430883e8947128c27a92a58afa204443688188f1b085c0294757818e1d5c38d878d035120064368800a54733541f252a1a4fa1e6c0f4529f8b6a1a9294ec8370ead026e2cb8391071e013c04d5265a4ca0e923f1c8170fc54a6e94083e68e2b1c540004d91847207b23f7c77d0f0d1e8e38587090fdd1c8e39187a29afb1e8438fc0010e3b1c7c38e4bc987ce33540f6402d870a0df401685fb0e0e1c1436283030d8613bc3858d7d04ba19a433685b50b6e16b4212844d1b22371c6d38bc907ce4a6693b83a49afb00b42fd87070e0a1b0c38585970b0a35f4334866d0b6a16dc6db851108a935f611a8d7d1bc94a5e39187909afb00b42fd87070e0a1b0c0d0870b0e1216342c285b50f12199c34f86a10a36109425082af088a06ac6be92958f220ea4949c7230fc94a3e0a5810700da1d8c946c85b0e794a262cb85850a22008422a52858e161c242f385e9077a06f41d281a724cb1f8c40b878e97930f1c60a4b718e161c242e485cb16e11fbe2e485cb17910ee642587ee805b1c1c382802d07721b0a92fc015031d1e1639187849933063c3ccc77d0f310ee61dc8db498c30474005804a983707fc600c00124ca063a5a3c6450c822da25a2c23b03d12d06250869e93a7090c0d543b983420ee43dcc7891bc91ede6ee842b1b211e26384870507160df434f86a109720afa1dcc7b707720a6401685110e0e1c14362925f0b1a0e141c881a11bb24a143038c01251205142ce85970b2616141c7838b06fa1e2416087b9016606740cf81e103de03cc2d8801925291ee6303858d0b2e107c1c28391028a33746d18c491932100c08e89d28f130ee414c802d0a221c1c38286c524be376494281a1180216bc2ce838f071607840ce43b9805a144438387050d8a497c6ec92850c0e16342cb81a118024a2420f8385072205141c5837d07721e2415587b70f720b0434e84888f731c2c3838b41168a18245a347b7855e0adc6f287090e0a1a8c25c8cb88f13164c1c8838b016a122406980f28e1f0adc14b87b90b83216c3c481a88773497c6ec92850c0e0684600928909061634949848f070a0e440a2859d05da4a5c946819b03de0ee494c85c0877316ec00e83b9251d17060d087090e0a0e2c1be85c10d460abc15f8297252200643db824318e21c3c6308be318360f243e9800f07394a662ce870b0e12165c2c985b107a617c294bc59d0342165c2c9858507220e3c1c5819d033e02cc0f780f303c2008400c85af252b114c94752938b26163424f5291852e06ac92987b8a51b0a640de8191251a07e2947c6070b1a165c20f8da71902312c218824308062c8a946c2ed03421c24382838f07160df411a826d0032069c15f87890d461c4c3dc829725170adc65e52898b2e163420c9288980337946d181a10e16165c2c2838f071616ec2d784531b1a07746008dc3085619d456c477d90b21df2944c38f06fa085c02b81f9250f01c413652858b3a1c2c38392850c663742942c59d0e161c1c2cb858d250a165c2c684188e6f216439b52858c6a4a0e10e841a8f7720dc3dd528180021fbc93fc84b0e2949f692981a6a4e700540c5526b8fe60f9a931d273073533563d087f3902e1fca600cd050386370a016c7070e0a17d4300860324d61b1c01684ef180233546a38dcf24fa0f9c3f9871f0f420bcc931527d886210ac63a801d1b0930066008d4ea4f70f9c93cc3a924ef49743f6527587ca0e7c939c7eb24e321643e94c01805a06841be838f04ce30046ec526f8e121c1425a869e980313bc2d08c010e0a1c243508de4980308ec60087130f1249b615781aa98031e6c3f681e907ca1c2c383860d0c1e2cda016c58d0b0a146c2d087090e0a34ec6cf823b1b4e1a7c35084b9096a12841578cab1af206ac3c4878d0f1e1c4c38d871f0e221d5c3f1800101960e9c0168c00a4d7180c92f5269831a499e00092658efa216438652639a8e492c6e7526187fe0e7a92fc38506fa0c0a92ac1ab24aa07b292ec85b0fbd1e76425879ca4b712dc24652598476492c92bc1ab24ab1e6c929c85b0f11494621583a8a49f32d411d8ca4a49b1c2c38282570cd1492e11d81eca49310ac1f352478b2e164c922c3ab07a1) (ReplayFast.packedGroup 6 0xe4c0a2833900a2288418c8ef585420dcc3df88610f8d3b863808497100e33c6392884f0d5908f6141827d14424bac18c82a10f7e1f0439287270f8e1ea41b9823d04151d96425876495cb33c467783928eaf064402944a38eae052c07b80bd004e00a402e80050012000c00384a315ca0ddc955811b1dea233c17080b31dbe073c7704ef5870e0dfc17182e705ba4b545078ef5032e3bf277acf03045a3bd40f781bb0b7a3bfa781c19d0b3a16a41188f0503de06ea77bc5bf0b452b960038003001200140be80850052009c0158757094602f49798ae506ea046c0a58ef7119e236c98782ab02364c3c05a82a909c23c140e8802307ad3bde1bd811b017a03bc96c84c309ca13a405c8a1114b214bc77b8a21063e4c3277bc1911df12b960a5805d15c9357e2f286ba95cb046c05e92fd119e2b94468831f261e357c60f8edf183a3b840e68393064a0cc446c88eb05e614d4105812f25621eaa6afc31f11b6046c05a84e11abe079410587ab0e521dc4097853311ba11d477c83db03a23c126afcd5f064a0a9477b88d89abf03dc6af93131e064c541c981cd1def0bcc77b531585e630aa781c2f31e054c4e1798c2ca62317d431b530f81663b92572c28315ca3b8c0598c1f1dbe307410a83929dc70a0c196819118473094611839295cb03dc98780b31dc60bcc572530f85060cb40c8822ca5fb046c05e92d925fa130c27284e91442296418f852f261b04bc3b7872710121242985c18325b2164c1c952c7825e0a843b788530f81128e08d814b01ee02f4015802700520214040805d000a002400180070946014c02a8217258e0ddc955930b119e0b840598fcca6170b9c96a8a0f142207bc27484751412018c50a92e5875e0f4a963c11b0102014c10b821b043a084c02a80f702fa017497992e506720dec1be930d119e236c0ed81e30bba17940d981b511d2235c16692c7261623aa986c11b00a603bc96c84e509d202e49838a10a5cb046c97281db03c616cc97e88db0bba17940d981af11d2235c97582cd06864b1c47587072617151436c93098c06168a97ec18325fa03ba979c0f700ba05fc0b580f71fd603f4979530783224bfa251c14b01ee02f4013802900ba128c1bb837f25560c0c4a692d5119e0b8416d88d526030a3c46b52d585c60b9c16e92d48947128c0028009000e4c047e653058b66168a980c4a30236052c05e802b005202049808052a60716942d1530181ee0174980837526060aa40595303a5b2139415480b8a6034aac97e80b325ff0cb415452fd83064b642c984e509d202e450892fb865a0a0c1c94ae5a556357c1938ae48947046c04084a300a54be62d4819ea5ef16a420c52f5830603ba979c37b00ba05b41ae85810ac615b496c892700c625ba955c17f02d5465e270847507b53fae1bd805d02da0d4c1ae85810ada4b647e8c94f00c6246a6afc3031abe05ac572c8d925b62902251c757029603dc05e802b004e00a402e8005044a2b94251837707120c0c0b5894d1fa2073c4678a1109d203c24a6ca0f05ce2362251cae5043e08940a580f7017a009c014805d0946064495d92e501de233c0b683530ac623dc07e890289472b9410f8225029603dc05e802700520174002800909464aec97280ef1fb6233c179835311ed128e00284a315ca1d5c08d814b017a00ac040894d01fa3f4402a83fb07ca008c3f687130fbe0bcc7ee8fd5885a0e927e8c2f31fa1253611280f7004e02140be805d000a000c7f5833906f603bc7ea894d11b2237446a834f06aa14cc18d88d711da04bc16486fd1fb31dcc1b9872b0f9925361bd816d06a6158c2b6894d12a60f7c4a74fd580ba009c07b82251fd6064c10f81ff000a00241fd8fd51fb63fdc66a842508623fc42fd85b904be1bbc3384fd580ba00147e88fd903c2335421880251faa16c495a4feb8606357c0b580ef11b1357e0bf818311b12b9625183dd043e08a4112811b029603dc05e802b004e00a4040805d00aa3fac9718ae50322357c9724feb86ee0e24151816b016602e4173853f142211d420c4ae58102046c02a805d0052009c01580bd01ee052c112919701fa0c5410f8229010a05f4002800325c60644972833906fa4b9c95d80bd15ca4bc495582b31fd62832978c90925b62b2a972d2bb02d60e4c467859325b14aee0bf8183119d3fae2b1816c9a1334246858392894707fc0a580050012128c7f58fdb05e6041c97281ea9fd73fac95d4d5f86b2357a7f5c0810236015402e8029004e00ac05e80f7029608948cb87570012104420692ef00463fac1bb838905464bb40e7816b0166169c50880ed07b13fae004875700ba00a4013802b017a03dc0a5811b044a465c9778feb043e08a49718191032a0bcc6988d3322b60e4c36d86010d8a168c1b085b307aa2842977c2f322194b56505828f14194aee02e8029004e00ac05e80f70296046c112919700120bcc8a64ae595ca2aac15992aaa32f3fac977837707120a8c0b580b305ce283a7f5c30325aa0ddc97181911abf284496d88ce89471d5c08d808100aa128c2778229044a052c07b80bd0056009c014800500123fdc6af8feb0822180464886db0d953fae00480051fd5357e112805d06064b541bb837b06a203bc97588cf00c6064c46f8feb1fa60fac0da85a28947046c07e82250eae052c07b80bd0056)) (q (ReplayFast.packedGroup 6 0x138424b88d300c6237c23783af0f5207541ec449783de06bc132436f87120dfc16380f7017a0014004800705c60b9c17589871422282c50e84e901e202b450b84cf02d60c645038495142609162958ee082d71c041508cf10f7d04f6251814b01ee00ac0138029010a021c0be80050012000c0038a2102d622fc46788db0302125c1ba837906fa04f412281430a86151c2a488e111ba23ac156819111a20c843d24245827a125c1be837906ea052c013800700060024002817d010e0214014802b01ee128c510816b117e060446d88cf0162238497c88d1048a23743d2832106de23ac2a481448f4b14ac99188e708f6178c345860726350dbe0408245000e000c0048027005600140be8085005203dc0a584a3144205ac467849706f204f497c8056848b052c013800700060024002817d010e0214014802b01ee128c510816b117e233c24b8379027a4be446880b111c20ce446d80bd00ba11d41b792e711be0ebc3d481a1036a06cc0d792eb25fa0bb40f38363041615ac3d2845b0e6218f43d88244a5fb001400488d902020d543b188ed0e261bf43a980c90aaa4bf4986c47508aa116c1f5930187aa178c33452e786f20ce446d817d00c64bac1ab835f035e235c47681e10b86178c2f288e711d218fc16692a686df001c0018009000a05f404380850052009c01580f70296128c510816b117e04f424b83750302151c0a288cf06f24be446880b111c20df446d80bd00ba0dbc189832111b20404475835506a21d8c47692eb0e26018c3a988df01920ebc2aa92e725fb157c472852309894b9e23a845508264b9a97cc14b11b602f402e819103b6078c2ea85dd004606bc975806311be11bc1e9858108aa116c290c5fd0b4512560c0854700a2051209ec49706ea052c013800700060024002817d010a00a401580f7094628840b588bf0302235409e81430a42150c2a38549092a238209ec00700060024002817d010e02140148027005603dc0a584a3144205ac46d80bd092e235498e92eb00c6237c237837d06f20dd445f8181119e04f4468831925f2239c98c930d028a150c2a388e12646237297cc5e303c64be4345413d892e0dd40a58027000e000c004800502fa0214014802b01ee128c510816b117e060497e88e1027a051429085470a92125646e88eb264a1bfc36888630e4e202424a413d8296009c0b5800700060024002817d010e0214014802b01ee128c51092fd11c2236c05e8497263a4bac03188df08de0df445f8181027a014446e852b264a4c9c176930111da0d8c37e82af018e1d4c38987630206154426288e309b615942cd44c5898a4ca62be84911036201e4308806a6030d6c980532786722364080834f06aa1d8c46b88ed0e260b2437e875306e603243e684c50aaa208639588210af94c761a8931d11b14c962958497067205ac0038003001200140be8087010a00a4013802b01ee052c2518a2106de0c4446c810106aa1d8c47687130ea603242628555263f15f440c873110d61b8a97ec49706fa052c013800700060024002817d010a00a401580f7094628840b588bf0302236c46780bd00ba150c27092fd05da4c74975806311be11bc3d4859b036615ac1b1531d86ae4c0297ec00700060024002817d010a00a4013802b01ee052c2518a2102d6236c2708497017a23641a892eb00c6237c972c46f25c9125e0a58027000e000c004800502fa021c0428029005603dc2518a2102d622fc0c088cf25fa0cbc24b81430a8e152498f88dd11d62344190931c892f052c013800700060024002817d010a00a401580f7094628840b588bf25fa0cbc0c088db119e02f402e80b111c24c7c4688497072609f4975806303a6237a991c52b0c1a4c6a0e9c46f075e1ea40e983d4a643160422a47a9875e009224bc7070e121c2c47588e911ce14b419084cf0c16125c107880910a61ea298fc32f0506064457252fd801200147f9814b004e001c0018009000a05f40438085005200ac07b84a3144205ac46a88db119e22fc97e830f06660cdc09d88d111d64c7446e8475263e3be41ed85dd033d4c7e26184e709c223a447082d10a5a3b8298ec5310c1e4c6e10784090f5a1ff641187fca5fb05f404280270296128c003800300120014014802b01ee28840b588d525fa22fc0c088db119e02f41c98283051609f446888e725d60c64381806311be4c6498681450a42151c2a488dd11d6183c10786d50f562114432530d830204f498653198e060c6400180070a9615ac476834b0c824c6406387530e261d8c08081e704161b9498987a4a6330b2498bc373255a4c563e2931390da21aa986c46f0b36138405b52fd800a001c37d87050e0e1c2447688eb11d20c7416882a10f7e1c943e3837306820d1c08080c725df1d8c42d87529fd70c741688ef482d7001c0018009000a05f40428029004e00ac07b814b0946288405e805d02fe05ac0b6835306b20d747f585810b0615b4958828f14aa4bcc97788f100c623f2979c91d00c6255a977c37925de076c01183d2a5df00240c883db03a207d415b92eea5ab24bc0318976a5632464031893e94c3078401183d894ab245c03189349197230c03188ca944302f402e818301de4b6426185810b12164c27284e909d605b45088a5914be264c38080ab14660b4411e8ee10a5614b452a8a61066e) (ReplayFast.packedGroup 6 0xddc0b985630a9605f409480bd00ba05fc1bb81730ade15b42b192ab01020b8416d82e9130605a4170838706ee045c24b824482d3232c52a831b137504de0f380bd0056009c014805d026e0d641ae816911f223c403188fd0ada11bc1d7845b25c200920b4c2b3026e0d841ae835906a60df41bc833903ce05fc05e802b004e0214043817d00ba0014004800302d215b40b6810b136e25944a5891d12761c4c4ae86fd0aa226d4372859b0fee258416686e310d61cc43e2837306264c1c48747f789c613744ac84a312b51b962a886fd08e211b44af89550c821494372886b0e621fdc41e84090cf218342e1890f142706440f149b788de0ebc22a845b0bfa1ea40da930082d304dc1b0835d06b20df40f3813d0056009c00492f3142616042c1856902d226dc35190989427009c0f3813706ba001c00283531fa20d649588361051e295401592f305660df40bf80bd00ba0024001816d0216284c26d84e70d462a6454dc1311fe92a6627084db090e3d12509c08100ba357c5098a9308ea2a0a549d2cf0d412a0e5418fcf1dd2064402b4a8382623c9a509c59b136b04e409a8ee4856704dc1b0835906a60ce40f3813d004e00a4042817d000a000c4da88c1121623dc15988f4936b04dc1b0835d06b20d4c1be833903ce05fc09e80bd0056009c042817d00ba001400189d1142615b44da816c94270d841ae835906a60df419c8a1293a3231c4b2894b12760ace37e83150566049a4dac9b509c202040028009000602d41d789d11dc926d6237859b010200140048003136a045c29b80b4942705f495892f325aa3f4446586fd062a049c3b687250f8e0dcc16689f113e7139c6af49f192e6018c49549d188de015498685d507a9269e1f489a69387115422d85fd0cd126d608b8539134f015477246e7a5623f441478a54826f079c0bf80bd0056009c014808702fa017400280090006001c95581730b02160c2c285630ad215b42b786e7021204dc1978393134e23e44858903120223f437e84a300c623fc47880b10502241431f8ff107a63fdc2db92b2934f0cbc1c980bd00ba09f497989a71abe0b0c4d8d2cf0d3d269e13e832f256226dc4d381310d463bfc15b81cd1e11269e15381cd03ae0f641d986a7056e3f5a09bc13711e623f447b8063051e23c447a81b7057d04de09b92f3102326943894137902204dc13e8a551fa20a3c4d84137872604dc0998ee4902317941ec86b90b761aa401182be8dcf02f402e817f02e6158c2a581e7027a009c014817d000a000c37381299182240c294881102511b9e05e805d02fe05cc2b785850b02079c01580270dce1bf44c18d5f12c91b9e0038003000a0214013802b017a04f40f386e7136a0174955817f134e05ca4ddc17d25aa232c9588127068e0ace1598fd8936f17941ec86b90b761aa24dac05d02fe05cc2b7856d0ad216142c0854b02fa0c941c9828304fa4bcc96a88cb1abe26d418f81270ed61db43b887310e4a1ca443587c70f56082c4db89b193624ac24dbc347255a0dcc11f82cd125526d6486806312251b9e0f3813d004e00a4002800900061b9a4c1c6fd0e02260a4d8c2c3057e16f434f49a98e5e20924d3c563022d1b9e05e805d02fe05cc2b1854b02fa1b9c47988c112060c6c093852910231dac398881109ed1b9e02e817f02e6158c2c292ab01021b9c08b49a5835a0afa389c93b12660a3c4a546e782fe0914141832707250916029930e83cf05fc09e80bd005600a4042808702fa017400280090006001c0f382c706ee0e1c17182e705ba0bac95581730a9616042c185630ad215b42b780f10dce091408480ad0e2626941478aab1552128c55349a595722aec2518ab68e272a7454c84a31535091601486e7027a00ac042817d000a000c08b8245152a26b418d8713024d1b9e37e870115d1091609e8029010a021c0be805d000a000c00382450dce1c4c09389b1135226d43d8c4c902d51c4e00280070eda1dbc39287270f8e1f041b982a115420d1c54946e786ca1c4c4db89b1135226d42648319134a07bc132826b004618f41ec86e70b8621bc35787538e4e2142389c31b153a2a7c54d852909921316094857d0eda218440d424582fa0914262831b024e1db439287c706e60ad4558834b150913164d78063134d09165418063152d079e0bf80bd01de4b64261858109ca13a427584df02da05cc1a9835906ba0d840f3810b0156131438982450dfa1c045d242458ea6148c1228b4f051e2d723a9cb51051e2d7a389cb4d051e2d6a262cb7f0e022de45bd8b7d0947148c12241e78672079c5598ac9154626b418a8701059a0dbe7ec812683cf02e41bc833906de270c4e889f313e2276437e82cd094606444dd831303ce0dcc10587c7092321843d3436f86f20dbc093876f0ee21c9c39488090f56128c0c884c50a5e1242262cafb16f22c5c0f3820a8947076c0f185b30d4e43721b7c375062a0c7c57b8191055109162a684c4827b00a4013802b0296128c09e805d017a03dc1bb92ab06de233c17488e9000e001417088d505b6235c14781010ec61c4c3a980c909920b1c0b58029004e00ac0a584a3027a017405e80f706ee4aac1b788cf05d223a417088d511b622fc1bf82c7000a002418c831111a2253408084950ec623743898753019213243d2824511c11e961c3837700ba))) (q (q (ReplayFast.packedGroup 6 0x2d540628b7a8cc72cfc0628b4e86df05f40b68b1716322c1c58f82d10e023b84251852b16362c4c1f483430262106a1a1c4890a3508f605e92d909be13ac0c080ef015a02ac96d811b14b629645108a3314be04cc1688701047a128c9858a5d06720434520812986223bd2093c109027a00ac0138029010a05f4002800302520b1c093834311f228444d682e305d6055c54a866315910d0e16382e105ce0ba449988db118e1b944b0412782520e1c1bb82c7021204f405e8027005202140be805d000a000c1a18127119e230402f815700c223c447e881106de0c5418d831f11ee23cc47782d905ca07bc47a826b018a199448084db0aca0eac54984c0902311bc1c583870dfa1c04381890b120e241433282b58bbe1a22093c2c702fa13a417182dd05d6049c0ab806125ca0ad2387c5a70339125e1bf837706050ad654b8adb0cc626ba093c98714162874506831b0e02049c3b687250f8e0ad41b9434382520b1c084813d004e021400280090006001c17082db05ce0ba424b83431dca020402e870f0f1a3f32387c38706ee09940e78fcc868705f409b870f00be0d0c45f88d50cc623a2387c8d31186245c49586e582ae198e18d870106dd1316031806111a5125e09482e705c202ca105c4e108ea41cc0ec83da8253042409e80bd0056009c014808702fa00140018129041623e450889ad25b2056426184e509d62b04564852f0e021312105c129021204f405e80270052020402e80050012000c96d88cf00be018447888fd0416125c772454b86a20e4a24bc009000a02f496d88cf11fa3f2c2378055092e23cc2a5837b06fa0d441ab811511ea157c29c80c50b36136c480454b80a60cb413d8005000e25543c6819504d6198c4f84497892e0d441ab88f7051e23d224bc05304f6152c088420b817a4b6c05a81e789c24b92094c109027a02f40158027010a05f4040805d000a000c00381290dca079c46d88c700be055c0ac8061123a255c24b8811183e3b7c60e870f04fa082c4af8393121e08541938265035a1c4a408c053102229543fb4811800a001c4da89191021125e46380b3092e1c3c4afc20b1dc6243a24bc27d00a604441f7c351092d079e04080050012000c0f3895f07de3b9452ac37500a6064415343ef92be1b940948109017a00ac01383ee93e7157c2cd43ef816a0174088811306a20fbc122c2450ed526d614189b492bf257c0f38081000a0024001800714aa0a0c4f94a55936a27ce0298ee4936b0644196895492bf079c3728129021200ac01380810012001c4af89b513e60442514c55d0b3527ce13e800300120c944dd49f18cba168a4e8c1af03b526d605e82450ed602d402e89b4937730bc6188392936f14fc20d49b582260fbe2af846f09c20ebc22a83d907de269e2ea89658bba168a4afc053050606441968ae492bb157c237837d06f614e41f4859b08b211541e7825f03c124661418005000e0c9c0f7895504ca09ac182819303624ad2345c70b0d15152e002800912310916031806125d5079e09486e5021204f40138085000a0024001824503ce02cc040805d022604441aa854b08de0ebc2af89a708a9152e2a586fd25a9091609486e5021200140048003000e091248cc3271922323c1c94245816602040898111048a0c9c14189551232307c60e839292ab322c64483929233020402a83270f1a08a448c494b88ea0ebc2af83e908a9246629c8475060a145c20c48cb8e1227ca3fbc35106ae1c4a3b5c8df00be24822a5c33902fa232c52a854b0636049c273876d13e21c9416887578f8e0dca387c35f06a20d5c4e846e58dca04f40048003000e3bc4040875720e51b9e33a86488dcb04f40028129016600247e5456d818a24fa2a5c37d06f20ce40be88cb14aa0c6c093876d0e4a1f1c1b982c905a24ac44f885e50d720aec0f0420b84fa0c7c093876b0ee21cc4394886b0f56082c0f2826b0c7a1994956896482d308940cf413791ae017c48c4129821204f405e802b010201740048003000e060c07792d90b02164427284e909d6137c09b812906f205a405c854b022604441a7856d0d463c9a2b6c05300aa06441f481db004611522a5c16d03cf0d440884169a0e602f4040854a825302f496c84e50b26060c0778109027a00a40408009000604a405c92fb00a605a408882ed0012000c0038ef90532002400181cd0e1e3c120b4c18301de4b6427280b903ce4c2a094d2d909ca164c0c180ef010204a209bc0bd010205a409b8355022241cc0c180ef0a974b8c3ab8eee826f4b6427285930b02060c077813701724bec08981110a961afc33286f68a97060c07792d909ca02e42c985810226044435f83250dee19640fc830482d302f496c84e909ca060c077808102da09f41af930b02d202e40f3c325022105b60b6806300c228a20b6ca5700be2c520b4c0bd026f4b642728593030603bc094c0b925f6014c7774109827a02f4015802700520214043817d00ba0014004800302fe079c09b82c706ee4aac0b9854b0ac615a42b6856f025204240b4890b120623dc37e834102da0b6447983b386220ace37181dfa62a0dca0b6c90b0dfa240425188ff11ea0a3c47982e501621a8c7fa41698b060e2c1c3837700ba0b8416d87130dce06bc012826d04ca0ecc2ff81fb0cce178c345821903bd04a605e805d02fe) (ReplayFast.packedGroup 6 0x4bc4483833903a623fa099c0bd026609140d884db056b240406288f5036e1ea2122c32f08de06042a184e10162166c2b28901018a23d41ab839304f60f6c7e685a7033503be05e88f301de1bec383870925e23fac48340ef91e623e4237813301de23fc0d884c30b02162426d84e71202241c25182d112063b84296852b121223ec1f4845508b210641d6865d03bf18ac2d141b191fe11bc145823d1206128c48040ef91f2138407741338e02241c23786fd0e06242c482866505020ad2077c8f908de06042a1859b0aca240406288f506ae03bc1c9827b032e150c839849f02623be2077c5430666065c24f813320e502ae0c080bd02fa017407792d925b602ac05684c30b0216442c984eb09be284454a8ac115922b0c02f80610e020b4406284a3150e2afc7708aa3158a14b4295835715962af419b83e907261164332824f13620b12094c1270302042405e802b004e00a4042808702fa017400280090006001c09481b111b6017c0ab815900c224744ab827d03be0cbc122839306ae24ec166c0c512b60edc164c1af0049091637d87070e12258c4b08c910162074c4ac41df84fa060449987f703be0e4c37d87070e12258c7f5896083bf0ca437287128363001c0018009000a021c0428029004e00ac08481270252060409e80bd02fa020402e81df065e06c40ab815900c20b34261859309b6139c270824504fa15b41c9835f06ae1a8c1a3830f12fe152c164897a861f0d7c1ab86a3130609f41a182c992ba2a0c84c424580be02f402e82c904890b36030815902ae02f40be805d061e0b3437d87070e120ce4286871712e625d44b581d3899e074a286c7b10e1224321a3c941018a25e219cc0b119210b3613e832f030202f41c9835f06ae357c4c183390e2e25dc49f8973059a14344b584cf0a9625bc29e855d0b3611d423d896712e214ac2be88191036207439887250e4e21ac3fc8851255a198c2044339865e060413e839306be0d441ab8d5f130615b4237828b06720d0c4be897f12f225ec267854a868703144a084a312890ce619781810a8602c408c8142861f017c05e805d048a08f4164c925018a0b2409b41d38a5a4ca20d8c32f030205f4040805d03a609f43d881b10b26136c273839306be1a8c84c8a9b1e4d06c63d881b111be1c5c460890d11c623a4380846f04fa0cbc0c0839305160d7c47286a309460c3c47041b18f62235c13e81b10df61c1438387090e1623b447588e911ce155c1a382cd0c7e4ab443587310f8a20f41b986790642170c50988d083631ec413e832f03020e4c19c835f11da155c0d88d5f11d2143447084cf0686152c472853d1451152e37e8523263d1436549830e83630cbc0c0827d07260d7c47686fd06721ec447181b111d21a8c264830f11c2128c472853d0686166c84c850d15062a6c20d43438aae1bf423a847b11ba239c295863f0afa4ab49898818861f02c47fa41b184fa179435c81e103621aa20e9c17d0102017412292e50b0216242c984db09ce138447188e911c21c0425188e503a60b24187834283a70cbc0c081d307250d0e3518363021a4262187c46f061e252c1d78a830de2116a187c46f065e06040a2834307d20ebc02b845b03221bc483b42c9875e06cc012428b830223ba0efc007000600240028087010a00a4013802b0212049c094813d017a05f402e81df02ae0564030828b0eaa130c2c984db09ce1384461856d0dca09f40c088c7128625f4164828f02d62544187854a918f09f40c080c5128e250438082d111a6128c1c98ee1128a14ac4ae893c8adb25b43d8856c8eab09f405e88c70eaa230438b87b1030223dc4a1828f12a20ca41a8890d072523de062894711a623dc486c7050d46326c6708131189523de0c0839306be0d444a483b3127123be29e89f291a70b44380830f1de9232e3df82a08eab09f40c087b1127e0b2446588c112e61c04147894f06520e4c383875512e9232e1a8828f129d231e05e89350e2e230e49b80c512621ec61ab88c28e2f11bc2b283ab09820f6422d85af0bba27c2145c05f017a05f402e8245122e0a2c26184db09ce1384492892b12461c0416884a31dc2249c295894b123d0a2e237805f02b2055c0be88c112561c04168823d124a031409b871705161c1c4968755863a3bd2145c1810516166a38bc53d0a86249c25189228517132416887010ad624bc1d9891b06de0a0c145890d12520c641b987c50f8e1f2439887250e4e21ac3d38851255a083c331c6750d5d0ece16887010765077e00380030012001404380850052009c0158109024e04a402e88d50cc608d413e931d1186235c0ef88cb11d1077e09381810212009c042817d000a001c168828f03be236403683290e7e0e4c38b87070eaa23ac064831d0f61230e13e81ad04ca09b40f085ad0bfe25920efc2d10e02060414788d906520e4c38287070e1623b447588e7068e0c7431f81df255d23063848d5e8cc7235405e817d00ba091497284c309b6139c27088e311d2238438082d109463b84472852b1296237224ac49511b90dbe0c08329069e0e4a11ec46f07560f4a094c181017a05f407792d925b602ac05684c30b0216242c884eb09be08f402f815706de09f446086e50cc604a416482d116c51b961ab89a48253198c37281290e022e840628b6291830ca41a8930a8dcb)) (q (ReplayFast.packedGroup 6 0x2fe41e08c0681e30e3c1c581e0815b1c143858b730e0e2ddc0568af50c161322057c72f0f2d02b638280ad12921c2c5b982370e0e2ddc2cb858d1ba218245b380af0cde108a057c705015a25240788b650062128c45840ad868e1c143858b730e122dd40788b650b8a134c11b870716ee1bec1c783850e2e0ad405080af015a2d244eb831d05a21ac41ca884f04661c940c388ca8e2f1c143858b73046e1c1c5bb8af50e27182c6e8466f80761c143858b730e122dd40788b650b8a134c23386fb05ae1ac44288727072a05ec3a489d7009a22c413c8090872b00ec382870b16e61c245ba80f116ca1714269870716ee1bec286866f0c1222c40278b66868f1c1c3828b770e122dd45b6870b16e603c45b285c5046e165c2c6838b072a2d9c211803b1ba2182c57a804f00a222c44eb871305aa0b441a38ab0872b18241ca8d6481e31c143858b7301e22d9c3838b770c12132611b8dd081e308dc6e882370e0a1c2c5b9870716ee165c2c9858d0c1603c457a84a31162108c1ed83d3007601442e189d70cde1c143848b7509920ec45b7466f8e0e1c145bb83230a6a1c2c5b9846b04f205f43848b750df60e4433747138e0e1c145bb83230a6a1c2c5b9846b04f205f43848b750df60e44267866f8d62213c42887250e4e1db43a4881d025a02342be80f702a601740158a3e8cdb165c2c9838f07162982331c02303c103c6382870b16e61c1c5bb860b15ea1c245ba859307160b5416b82d1156225245a480f1003e4b6232ec3a70c570e742b6d2710fb90d0e050849e846f0d0c11b85a51b85152e13c846b0cf514ae18e86d48a1b0c8c29a86b10daa136e42784c390c2217a251c59707220e3c027809e892f133c29686b10926201c4274237846e0d0c24b8dc288df0054237839e892f1c2438585e9092b16bc6f2446f8fb61e140c743ef8fde06a21d9c783061f205c3ec42378e0a0ecc3858707061e18d41c583470e0a1c245ba8b6509a61c2c5b984670686181c37d838f06fa0b446e186b10bce16cc2d688511a4e376439388410cf608dc13c8b0d250e22c21d9c30f076617542d143b38686370a1a3d30716910d0e382870b16e61c245ba85c516ca170c2cb859307b50ce6429886286331cbc3b0430f8bea37a2166c535025d0b266a38c41040633fa163c66f0b4219b215ac59307220e2c07a428b870a0df40168306848b351c6e7823b1a4108f66c9842b1bc1082e38587070be618ca0f3c5b50ccd074e38487050b6a1a7a0d8c03702d71e1c0acc8590e6504f638387050d86145401641378f224a4c1d34133871e0df4011801d04c904a61c7837d003e006413241278e161c1c2fc86328213178435d40f1850606440ed40ef81de0c5c18989be81df26e419089e8815711d41e940878b0a1c144e1402b86fa16140b840298056009c0148085010e05f402e80050012000c003813d0212049c05582c7071603bc07888cf11f2017c03088f111fa204409488ff0362130c26d84e71202241c25189031dc214ac4a588fa825311bc1c58181017a150c270859b0aca0ad2078c0ef017a05f4040805d05b603c4099815702b20184094893b059a255a094c2e905b60b8416380bd025204dc0e981e7068e24dc4be84cf02d60c6448a820b062207bc4a8420b85d20b6c1c3837704ca09ac0e786650d4643720f3c4db0e2d074e17482db05c20e1c1638935127e25cc4b584cf051e05ac4a7831907de244a09bc4a1018a0d1c49f8947099e3b84380852b0686252c49e412985d20b6c170838b030202f42a184e1026e074c23787170b36250c49b856b0d460a3c094895083a7074c4b6413789c2150c17482db05c20e2c0c080bd0942031449f8931128e11bc2cd856b0d4625241d98939025304dc09481311dfe0ebc0e780248267017417482db05c20e1c16388db11aa235c474828f129a04cc47084cf02d60c641f788d082670ba4474805d017a04cc26488e303a70ec4164413789c2150c24f413385d223a417088d5058e02f43d288d1063205aa094c54306fe06040a28497041607bc02b40f185b603bc26281370ed603c402f80c5123a249426d823c81e303bc262876b05b604dc17482e107160dfc163817d11b623544748701051e253407888e1099e05ac18c88d10252136c47184a31dc22394295810d092904a6237823d0516238c25188e481e313140f3876a81df0e2c1c3837f06ee0b1c0c080bd02fa017417182e705ba0bac077813302b201840e98a9515462b240628ac3051e137c55980f1015a2b04267816b063204a453f41d385d60b7417382e307160b1c0c080bd09d203c405681d308de0a2c122823d15c62b7456f8701099e148c9944245818a2aac5538aaf0a46133c77041d3870e0dfc1bb82c715b62a5c5528ad5099e0a3c0b58ab5063204a4540413385d60b7417382e3070e0dfc1bb82c7030202f45088a0b141a287427480f1051e02b44a68a17099e05ac18c8a07025307bc1328497034204c4781822c81df03bc508805f150d03be0778181017a05f427480f1015a04a402f8a85018a08f4545412988de0a2c50e8a17143608f438084a3143103be077805f00c22a22077ca0900c62852055c127021204f405e802b004e00a4042808702fa017400280090006001c09480ab119e23e402f815702b2018447888fd01de04cc37d87070e12) (q (ReplayFast.packedGroup 6 0xb3406889810e4e01bc53c801b00320e2c1be874a8e4f165c1c8838f0139021e38587050b2e021c16342cd859a1c1438588bb01a226043938761174600c43a3876d046e1dbe38587090e0a0e3c1c585ad0bce167c2d389d10cd11db65f18bfd0e161c142cb858508b630342198bc28e8f1c2c384838f0716006400d80f117d2076c3a385a70b5e179a3b0c7050e1603444c088bb059a1c9c3afc5930b2e0f4a399c70b0e0a0e3c1be81af04ca09b4397c5ff0ccd1c9e38587050e1216141c8838f07160df4010801d004605cc0f081db14f216c42d387330bce2f2c1d780c11786018462942cd8e0a1c2c45d80d1130205ec01d8ae7005e09dc166875f0e4e1d24048808b08c201745e183af0e5d1d7e01787050e121c2c5e782d709ae05ec37d85970b261d6c42880e5017a1d843af83d88ec31c2c382858507220df41d7801d17862f8c0b9806114f11d7e2e186ae8eab05ec07380910e9f1d6c42987488e9702fc15f80ac8e8f1c2c38285930b0a0e2c1be84c1058a2f2c06180ac8e671c2c382859707220e3c1db83b1178602745d188bb006201845f1472f8e0a1c2c2cb838f0722027445d859308d20f4c5d140d181a21cba398c23f1a491cbe1c7838b070a0df498540d18e0a1c2406880d30d463792394c8230ebd1c966898d370476362238bcda308563632389cd811b3210ac6df46d58036099a1cac323025d08de1ca82371ab60f1c6b1420b87160df465c8d27057e082a358c4d3103118ee2be85f18eb6214c40e44f58e521d2a269c86d0eed0ce619c880889934a641f144bb81ce132409744978e121c1425d869e872b08dc1e48394892b35c41ff8da688cf15f4358875310390ece1c7838b070a0df400f930a872b0f0c6c042cd8e161c2415a8705179e26045738ba30b9600d460342a7a51634aa093c30703f903d62cb8391071e0e2c1ca81da809b1c2c3828bb70e0e2ef4093860b01ea170c026870917761bec1c5838505522d4c1688d05053a0a9c0de84971ade0054269839e854f1c2407a870b056a0a9c382870901ea125434f8de4854f165c2c983b107a5049e0938dd085430e6c13ac3b30319082e15b80ac82171cbc3a740f58216013409380f50e0a0e141c782330e122eec3858bb704162b4c2e38cfd0b2e0e4413a813100aa0e5468f81c1180d09d6384870517761c2c5db820b15a6171c13a8d1f005a372a13ac7090e0a2eec3858bb704162b4c2e38cd30b0a0e441be801f003632c40b78c710296299a085c7090e0a2eec3858bb704162b4c2e3804d19fa0e2c1c28c97054e042a105c04d02af0e3c1c581e282170a745a940f5824e1c143848bbb0e0e2ef43858bb715fe182c6de85c50b8e2e5c3368ad2809b049c382870917761c1c5de870b176e013456985c701ea2bfc0cd860b0b4e36f207ac0f5032a082c10b87090e0a2eec3858bb7009a2b4c2e38dc30c7217a42d685f081eb1c243828bbb0e162edc0268ad30b8e06742d38dc2809b082c01d81870e0a1c245dd8707177a1c2c5db86fb009a2e5c23385c501ea2bfc0c98dc3092a179a07ac2750c160c84107867b09ea1e9a026c20b0076061c384870517761c1c5de859307220e2c07a88b9009a27dc02c8535064606445a982d102160284052863a821705e4963404d8416049c3828707177a1c2c5db804d0da903d609387050e0e2ef43858bb70e261c2c3828bb708d609e40be820b0076061c3848bbb0e0e2ef437d859307220e2c5a9831d05a2042c4b480f501420a843df87c10e4a1c9c3a387c70ede02341b98157059a27da0abc05d0e0a0e44098802b14ce054466e410b8e121c145dd82d10e0e2ef418e870b176e09e40be808104161bec2c68391070a135c0ab80a1014a27dc0a18057042e1cc4392885f02160dcc3e4872710a21c5a085c7050e0e2ef437d873314ce042c5d885270da11cce382838b06fa0d241a28b27015a06bc09482be8e631c243828bbb05a21bec42787178d62170c33641578e121c145dd84d705a21c1c5de831d0e162edc235827902fa082c01d81870df616141c8837d05421efc39287470eb21f1c04680e306e6017405e815702e6299a105c127071e0e14105871704621c243828bbb0e162edc2e38ad30b8a2e5c09385c30b2e164c1c7838b07b207842df8dd10cea3764395c5ff24991c5e382870b176e049c38386d517791c4e0c886d58e262bfa337c7070e0a37ac3628301005918ee07a89688c73169c38587090b6607442f4420b9b861c2438585a7092a17a40e887b91b6904b62f48dc2824f04b4383870b068e1c143848bbb176e165c1c8838f1892049c10c85a9041617c404f8c111172020c00d8c7c8be337646a78705071e0df41338d2704762c9a093cc490e0e1c2c1a381ff071e0e141168d05024e00342d28dc31ade17142e385ef8736134e1d9818a89931db44308758825b1c1c385834704521c243828bbb176e0e3c1c5812d03c62b4c2e38dc2825b1c1c3858347043a00ec3038705176e1bec2cb8585071e0df42e185a50c66082c2fa85f7025a27dc02688b902fa09e4235867b108e1cac3a6808d00ba09ac22c8b2700c62eb2096c7050e0e2ef437d858d0b0a0e141be81790a6a0c8c36a88670e561dcc09680f70612147c5c180fd1761128e3948842872b006c04e43478c76167c31c42b58be216742f7423797fa) (ReplayFast.packedGroup 6 0x1e8c3d348b1875220ce92e879a8f6f10c42198d788f471c243db87a311851f4e2168d9e815b02b42de8c81003602b23d3c7b71742171c56140ad815a168438387050f4e16ec47f87d30f4f02b42d087070e0a22c436286c3060213bc01689010b6a16bc45c87a70a22346a3d3cd1f1a4a344c2d0859d0e161c1c2cb858508a6345c21583e70fda216c41988f3046a07bc32486350f4d240638285a10e0e23fe3628301005a34aa47ec3ff1ac523ee1d4864911ef20d43f04815902a208c43948f3846e23c638587050fed23b693281aa8f231e443f04835909620d2470d2530fa922c66428deb1b7616bc384870501e222e447686a3097222c2469c70b0e12234a458cd2f1b9622c446f48d783561c76000871d0f1d22c615b8cc08f23212c41a864a847b2f145968641177d02b611e80ad18be006c00e87050b421c1c361838f06fa0e2c1c28d09005a145c69d85970b0a34dc6a985b504ce235c6a540ad871e0df405685bd0b6a099c2dd85af0e0a1684383823d0d8a0bb436187090b2616141c283030a2e145445880190f2212f435148b18b2e1614229870b18b631c463c8c6518d208ec21588b116551ede38588f0815b02b438285a10e0e08f436186c5070a0df41818515003631b2056c23d11e600742d087050e0e1b1436188e111ee0e3c1be82670e16165c2c2838b070a0b04181851708a6006415380ad168e2c243db8da691ef349409e8db091eb109411a82c691c316dc2d687050b421c1c36186c507160e141be82c10606145445c80f11b56238446f48f38b4208f462d813d18d908f611e8d5691e32b843d18b9e91d71c2c38488ea91df171c2e48b1e91a72cd454685cb163922f6289848c847b08f43e9c5bb1bd508f611e801b190908f61be88bd047a0e3c1338de1190a34bc4698d931bd616bc47788ed0b5e372c38587090e0a1a8c25087d316160adc00c8cc08fa716842ce870b0e0e18fc33a83a91bae1f74319841310b20fec6ba8c4f0fa60f04007839a91df372c38487050b2e164c0688b3b0b8a0f4459048ed80321e42475cb331516171c59848e990121c2c3828b870c822e22473c3a911c700043ef885b0e21237e385870911be2dc45b085c716c5238600c82a691bf1c2c3848aad155e1714551423d847a355a46bc45308560064652870b0f220adc0568b47161108f66d488bd1bd6235c1c7837d117a16f413385970b0a16ec22985af117208f246ecad915b6171455f48d78b7a234e6f0823b1a5d22c633a88b118e908f66e5823d0e161c245968b2b0b8a2c52468c85b1065232e21283e6918f4a540d548c38b8a2b8a45ec5b51bd522ee25083a89173165c2c983d8916316842ce870b0e0e18cc31a83fb03fe3352455cdcf08563612453c63f11560184517486d95e218fc577486b9852081c690485f8e0a2c142cb83dd0b1a107c3858afd16022bbc320883c90a30f041cd4843988a081c6e7483d988a100c6e74811a54607aa404c6450c860342403c8a7116e019444947f980c2018c516404d809a1c2c3838ba90c7e2bf43058baa8f9316842cb85850f9216dc22a47f7962a2e743208b988fe305b445a47d982961cfe036800124fe1cfa3e4c70b0e0a0e3c1be82c70cce16e413247c782f2029c16980e687af11fc146809c87ab0f542c883d68f8311d429c859a8cf31c0c33c41478302051a3b7c3230da51ac62be86b102b91d7e0be80410a6604ba2f8c179063e00fc097412985ae135c2be85f101c503ce09487070e0a1c2c38483910b2e164c2c2838f0716007400d801907a603cc5d38985046e0ad40ed85a70bce16bc26087c08e5f36fc11d8d1e826f04dc0d445d585aa072a297c5bb24dd0ece053852f097504a606887070e0a1c245e88129174e17141c885970b2616141c7838b06fa027445e85d5004600840798173130a29ec0188be3180e017c1d9826d167917562ea87050e0e165c1c78391013a22f4094870b0e1216141be82b50766116c39781af04d91cbe3838705178e034459e86430f8d17563828707025208dc5d343b38e161c243b782b4825304a41d7875e82531c143838727117a1c2c2cb8593071e0df45e383b30baa008400f83d90f8e09b409485ad0e5d1f1e3838705178e1c2c59e82c700c631e22eac7070e0a2f1c1d98727117a1c2c1c885930b0a0e2c1be80f302e6261453d806117c631e401782c715d619b42ea87328f63211c3a6c8230e990ece383870501a21c242c98585071e0df431e8643167a09b41d981b7003e008c4c28b7715261ec23e2c27908d602323e0c7070e0a0e2c1be87c08f6313043d847c185861ec45bb47bf8e161c242cb858508b211542d683af0bcd1ee61028cfc8f631c1c38287b117991dce43388230ee51ec60618cbc8f4f19d469047958f2a28144f580ff13451e563ca8a5301f62e423d2cce505e6355a3cbc7f10cf51e5607e80f914ed082e2db866681a3034462487050e16165c1c7839101a2027c45d8c11010631f400d801904151e461c5837d057e16f416144db864614d436884db0d591dde2d3876d8b5e168a1cac17b0a6a02941ca4761908a1e5225dc17b09751d6e38487050d411d2e429875a8e8f1f241b942cd8b4e168a068c7050e160b34393801d0032006c038807316722f0c16380d11952328465a924f085632ac30281f9009e0fd2068c7050e16))))) (q (q (q (ReplayFast.packedGroup 6 0x226617c889891a711e404e489985fe0e4a430c4eb016d216e152819e90b30bb40f5484f909e130c368485386b205ca425c3ff00120e6a422ce370012405a41bc1c7105b001c0c54827846a07a2412c2350ce619aa39cc08300061c5439c804890470b8c1c9481f904221ca40ec2070806184a40dc42d25720e9a40bc71124ba0e9a402c80508711fa609881168fa3100c1f1476b885a0ea2372c67709b7128c3e7417b8dfe136a094c17b0251143637f850c89a30b6c37243b389a20eca262c4c50ed51f1e0159284827b036409e476f89a21f1a399c6ff0edd14ae380852a8e4b036439246af80561cca084c709021105e638086ae825705e4095412f82f204ba371c6fd0dc51b7e37e86de8dc31bf4370408b82fa022a356c7010d5902460be8090811b05f4046467b8e0619ea073c17b01cd038e0bd80e281c305ec07040e582f60392368c6ff0da11b4e37f86d28cef1c0c33b40178fa2005a3d7c7d10f5d1dd63e887748f87208c3f4477b90461dea390c7c30e411cee3e1873a8ed3205c3b44803908a200a3fdc8450ff51eae42287aa901b214c40647e790a61f9a409c86110251d9e41b87668ea320dc3a84819909620b239cc84b0e711cd642d87348fbf2164413457d904a15f23e7c81f0af91f3640e857c8f97206c2be472d903215f21b9c7cd06e51c363e58372802f1cb400b40018e1a0002390c72100011c46388800082ef1c2c01587050ccd056e0bb815a811f05f4047415d82ee05723e2c6010d911e4e0be87c48a971c0c2a540878056021a24bc02b092d02ae27080aa8f1311d44db477f85c24c1a04fc185013d02660c28098812f061404b409d830a02720a1c181028505060c08140828b06040a2417382fe05ca0b7c17f02dd1a2638586888d0f1c2c34346858e161a1236dc7070db51aee38486ba8df31c1437c46b98e121ae235bc7090d6d05c60bf81708def1c1437b46f58e0a1bd236cc7070db11b5e38386d687af06141eb475b80561d6a3b1c0d91a6d1cae2dc872a88bb214c3c9445786e615f44d487ce857b0dcc3e887ce84df11742c1845684d309a41bc826e851749743bf40d99b1a03643018de881b303646f287090e0a00ac34f84b909420a2c3838de90cde1b0c3c482ed060213bc288801b057a22641d487df10b61fb41f38da2857b32d466c8c790f6e052c1d481070fbe216c3b140d99bca036401587090e0a164c2c286a10d3e12f415e8d1a917300ac38487050d3d229e2fc821d03f522663db842b18d11f262b683a68e331c6400040d981b2167c0d0802b11321f243c48dba913303642cf89091b6d1a9e18081fc8c5718ac1d24391802a0e7206cc1a1072200ac3c486a70e121c1435080d90d3d1f260168743860219be38387050d890e463a086031bd50a2e015872b0cde0a2c015878885170a2c1c846c98e0e1c14469439180561cac68d428b851600ac2cb87050e1617fc33385850cd2097422a86c91b2617fc382802b0e16199c33483910cdd1a9e01587090e0a164c2c2838b06fa0afc25e86a68cdf00ac3958d2b0bfe19ba364c7070e0a0c0447786c88e8300ac2d1428b80561cac14587891a3600b46c9802b0e0a1c2c2ff86690516199c1c8c235084a00ac38487050d421a7c15784a1118d0a2e015872b1a5600b46f541b58f861d0a056c8170e8100ae01581b5015a1f241c885c3113102b62d080ad00ba0df41c788a704da07f444c828b0602245a145c37d113216bc2d080ad00ba0e3c453826d03fa0a2c69548a78b5a2266078802a827b34dc6a283c11a6500ae056805d071e0df4015813d0b6616e413587c91132229c4618dca913304f42dc85b3005602b444c813d0b7e16142cb80ad00ba16e422d8db50b4222e448388a70f6e1f4a45cc38506fa00ac3e48305027a16fc2c28597015a01742dc845b0f4a23a46ec48999a8a08fc6df413d805604f41c887c99b6a16843838705070a0df436286c30a2a0c0a1c8c917122a347a09ecdb50b4204f42dd89091a5504f61c7837d005602b402e8265027a1cc446185c3117104f6056805d0b6a1f244828dea8137035c08c402b827a16cc01585bd1b8d00ae09e81b9027a229c1c880ad00ba16846da813d0b7e16142cb85b908b61f4c3db890700560fd438581f91186026c0318065113222442e48888914f16fc2d988b8827b02b402e837d071e04f413685b51a5602b402e837d071e04f4485826c8fa71c2c46e87d30b96171c5cc47d38e161c245df85c9173504f66da80ad00ba168438587090e0a0e440fc813d0b6e16c42dd8d2b1b8e377412188c3075a23fc2188da707ea241c04d802b114e23ca09ec0ad00ba165c2c2890d027a34ac2da85af08b61f4c47f8d1e827b24342d081fd1b6a02b402e85970b0a04f4145891308b6241c3db88ff122a245e2d78dea922b36d42d0813d1b95244e2d685b51b8e22e4461490d921a349a487c1c50351243648580ad048636d42d0813d1bc1242e2da8db50b42242609e8dea920f144c1fc49059b6a1684481c7070e0a14443614901802a0e7a47fc70b0e122a2459685c7165523ce0688b3b0b8e2a42477c5170059230e38488c291bb1c2c38488dc91a7145c36147d39a2610cc69247b78f6e1f4c6c448c391a623bc54785c5150d1e9e38587071656182c59747318e6208e41218d4a8e631cc468547a38e12) (ReplayFast.packedGroup 6 0x34633a80d10b2e125c2c692f70b4e00ac38587090e0a1bec2c98a9717662b3c16a85cb17260f445ec87d3175e133c2968de50d5a1a7c42a92471752155c21388208fa7164c2c687d309392a5e38587090e0e2ed456885c717712a56098805894430e3c1c58a208f7304f43dc8dbc9453374c1028d0681e703cc385870714522cba481c13101711b2640c8610892f1c14383859f092e1b0c4818dba892f125c4818db6892f240c6dd870900561c14350869f094213bc481859f0e0e1b1436482ed092e0df4157838f07160e1415f8caf003631b44b7814b020e4bbc06644978b3e125c06c87c48d93167c36449038b3e240c6f44a93945e0362056c0ad00d929ee28983f694bf052c493c1ed124e01b242fc5970b1a04f420c481b827a165c2c6838f070a08c420f885f0f4e206c622823f1859206e2018207009a352a3a0c42d09910a9e33a842b1731074e6d182a7047a170c09e870b0b2e164c2c6841907a21d042508d6f07fe2e4c33a8dd903a637923a0c23d054e165c2c6813d0832368c2c985970b860f4438587091b1a35bc1ff8b93172a206c2e38c7d01e22af2153c13d1ba108f66f4823d0bf61d0211eca5f0b0a03641c7837d054e165c2298a9314f608f2549ca5f1b120f1c6064a8f842e066a3e9c52f1bc9198e2e186630fa52a363988c78947f04f451f852f1ba528fe09e8dac854f2a3c54685c50b9600ac384870507160df41538a3f0d410a9e2e1870b07160df41608021054e198c5564a9180564c22547c02315190b261648a8f19da081c6124a8f840a08246164a8d9b1a0f1c6084663871e0e2c33148f58e161c140f488f507cd2a2e0c8822e94b31c1c3828a58950f070c0d34a598d861b1427782ed17911d0e03d84548bdf00542f7413d9bca04f452c80d88cdf0364297858d0b0a14643a1851a827b04f4543866f1bd12a1e3838705070a0df418283030d8614546da413d827a0e3c1be85f314f52a1694b882a95070c044534a818be6168a492c92507c529fe1c7837d14f71b541354a798bf2168a53bc5f91411202640486768f8b0e141be866f0f8a0c0a533c14b00d929861c7837d003a008c136413d827a297e6f28a598a5e36d252bc1c30351295612181a694a717e410e81f8947f125c15f4a2f945e37aa519c4c30f950d1e93587a0847b0d1c38587090e0a08f2517c52f1b7528a631f8b369443008c0ed4a158e3a06a2506c0030e4127ae218842b18c9275e11f823b18b504f650a813c90db1c2c382886c91e3000c38f4809894621c21a3c8090e161c243828b350c7e2cea09ec5930b2e0f444f58585027a114c1a38237846e23c21a3c9eb1bb104f606c89eb0e161c1c1c78385142a275c50685a9143a08b41a383fb027a36fc6818a21038e303209ec38501b20e3c11685930b2e0f44385870511e204f45178a33040621b6514886d15e528ce1c7838b070a0df467e8ae5078233d2517c38f07160e141be8c3f186a0f044dd4a2990121c2c3828b010c822c12510c0d91a96359c6c48dbf1a0631141018015078217ba50ec5f708260fd250bc8c310121f4a478c70b0e0a23c44048b1d0c7e2c8250ac02b0e161c242cb85930b4a284e1e985e693af275c50685a902ad28362fb874081e3006c0784a0b878227de1cd89f38ada0e924ebc5930b2e0f444eb858513d6116c2fb80d90056006c11b89f713e628262d485a2940b30346df81c51a4927de4f5870b0e0a0e3c1c2818713e22af45438acd158e104c320822d188a352c1018a7e93af16142cb89eb08b617dc06c870b0e0e164c1fd86330b520f444eb8157003627c44f9cce919fa340c676823b118527c64f88c0703862fca4f8c1c1038e347a4f5c02b0e161c142f9866893af164c2cb83d10e161c1c1fd8705089a17dc31985a902ae08dc5438acd158e19046ec49d18be6199a4e1c3230a6a219c36941418282051419780b6937f14dc28f49b782de00640b849b5866608c24d8c4e109b20eea4d7c5150915238e47183a4935b0ef42f549a988560f8a4d2c4c30ead257e41a83b90f3a10c411f895f03d1268e1ff839f07ca261624784ef0915260e6be81ea930312844bfc48f091125f62d685a292f7123c2424979894225de28a848c91df07fc4774975884a19c2081c7190ece040a4b9c32d04f60e4a4a5c6cd0d8a14ec4a54971987630e41c9496f999e33341c9496d9afa07a24b5c4770d1525a6000927124c1259e143868692cb0f24425485983fe21624b1c2e103c125861038048924b24943fa495f87c61834324495d801239524acc39f12af123c24549558f761c624a8c951001200147e649519cb2004c714494f846a1f62195c6cd0d860cac36d494d8a460e7a4a5c3310db5252616f86b6928f123c4a2c90b073d250e24d848a928313bc250848c927f13ec283859a927b1b2c36d83750df124d63be882c9047024c02942ff82621fa408980b501720be417f817f104524ce485839a925f001438c492d88ee1a1a495c113030204e42cd49298d6e0ad2493c0ad0f41249639181e8905b07044164923847e07a248fc0070e3d24763bd8372923313bc1f34917847206aa48ad25703d1244e3cc81e8921b00540038e66921749c4000490980161c7a482c205031d23fe11c81e891e70f1c1d348ef837a066a474c42d24f20f8a065c0cb253a1c6246ec0050e41)) (q (ReplayFast.packedGroup 6 0x3d6331838f0716078400e858506fa00840b98a610b96230c5028c7900ca2842079c01d01e2368c016802b01e60edc6e186630b46354c64085ff08623772079c38f071606840f0801d0b0a0df4010817301e200b401585970776116407992c91a8903ce1c5837d03420b14016823d0f46237c65e8c15018a071450840f18e161c140f280f501e604cc00e80f10cde0b1c1db88b91a5608e464040f181e6079409980f501e207fc6d1838f071607a43d0830f025a2fcc11b8d1f03c21a9c25088b91a5508de09e8d21005a00ac38587090bce0ef44258d0e825b03c40ff81e90f36494c07981e5026603d41c7838b025a07846e186a70942069c45c8157838a3052096c0f103fe07a43cd9253005a00ac3858709046d03ce07a80f103ca00b41c7837d03a603cc096823504ce01ec0bb85fb02ad08de2f481bd034d055e0ff81e90f36494c01587090e0a055c68f81ab055e0d1a0abc1ff03d21e6c929802d00561c2c38485e9037a069c697412d81e600b40e980f501e207fc015870b0e0a08dc0968669058e17ec03c81570fc2364c016802b0e161c2412285e7077a0e92122c02b0e121c141d48b411b8d055e0f280f103fe368c3ce83b903d623d417684ef02321e92096c2371b4600b40e9812d00561c2c38487070e0a165c2c2845302ae1cbc39285e90bce06f41de8245074a1f843ce83b903d60f9c17684ef0d8e34ba122c23b099d055e385870702ae2cba11bc02d03a6368c015870b0e121c1421282c70e2617a42f381bd077a08dc6898725254108de21585dc825b04f438587051b7a36140968425058e22aa096c02d0e1600ac09e8d2103ca1c143e382450cd217ec6eb40f381ea03c40ff8da303ca00b409e802b0e161c242cb8585071e0df41328455010e19bc0f4879b0f42497492987f3025a17a42f381bd077a125c07989eb02ae0e946c24157924a1824595412d805a074c6d1813d1b7a1c4c47e83e281eb07941c2838f027a03c411781ff1b4600b4011801b0c72074c6c08c711b7a10b407a823511fa249207ac02d03a6165c2c983d90b0a115404382371b7d03c6016813d0b2e161409680f101ea008c0e9845502ae066c31c81af18e236f404387b71b7e08fc3d34157805a03d401181d3003e04b4015870b0e121c142c985850f7217a40d981570d4213020abc7090e0a1a8c09e8a2881eb03d425080f1071e04b409e85970b1a22e404e841900ae055a336c8b91b8d03d607a80f1025a00b437d81d30cd91bee0f2838f06fa099438587050042288433686a70cde0b1c1db87a90f451a9e46183b111d519be0f289d7151903d60f280f1071e0df4132812d1b4600b409e802b0e161c2438285970b1a0e2c0cd866f013a07842f387bf07621064163805701ea210c435823b164919be2cb8593005a1c2c015870903360e3c1c58a1303c103c6096802d003600740e980f10cdb00b4015870b0e120e3c1c587b903b617a20abc13d1ba6081c62540f1803a165c2c9802d0e1600ac38480f0825b165c0ab801d0b2600b4385802b0e1204b4078c19b142603c22eecd25099f133c09b82af0eb63772267c4a11172377224bc1a71a49055e016812d033607946d1813d0e161c142cb858d071e0e2c0ab8023026602740f087bf08320b1c436805718f21cc441e8aec825b0794016802b0e161c24096849702ae315c0118133144233a45f785e9047233f40e28a7c892f00b4015870b0e120e3c1c5801b003a074c0ed85e919f904b6016802b0e161c241c7838b092e006c00e81d303b604b224bc1e5005a00ac38587090b2e16141c7837d02ae008c0108133144205cc04e85e913e2281c44d8a7d00be316c5f18427905a06de003926682af0794016802b0e161c24382838f06fa074c0ab808704ca06bc0db85e9068f1a846e3415782ae3762164c6030d4d01365c780f9140500b6016859f0e0a1c1c3628a93009900b602680d9145e0c04016404d8b3e1c2c382802b009a19a433384970b2e16140998742821b043402c402d8e0a1c1c2cf86c5070a0df4181858d0e0a1c1c2cf86c3092e161428d802d0d8a0bb4277870b0056013433482350cce1094395825d198e316c9479289194103d61c7838b070a0df4164840313760ffc164404d809a03d42ee866c859304f46b284011881055e2cb8585071e0df422c826b10d903d624b8da3009a125c09e85970b1a16141c7838506fa055c2d38419068e08bc6ec80f51442015c22982c910da06bc133434782ae169c0268a2101b1055e6e18dd90b2e125c2c6815725ee04f43858dd11ade304433a83ff07922e4a0abc1570099034698986e2809b125c6d1804d084e03442cf87070e0a34146f486c30d8a13bc17684cf1a9e08141a381ea899f1c14383859f0d86125c3378de4809b013400e8dd9099e10c463e460f802a0e6a2e5ca61142d133e24b8da2809b376402684970e2d01360688385071e04f406c822f092e165c2c28453084e1c2c383858d009a2c0c5e0860d08322eaa026c0d1070a0e3c09e80d9045e125c2cb858508a6109c6ec858d099e183c20c804c899f03441c2838f027a036411784970b2e16142298dd914fe21b2213c13d092e37642cf8d9b147e03644558d47084e29646eb4427827a351c11f8245003631d216ac015077a0e72068c13d1ba2125c6d185a71bb2370c06883ff1add) (q (ReplayFast.packedGroup 6 0x36c05f8cbf0d96180c1798ca2894b1f3440684a495d306140bf888f04f22932573c17f0302293c07d89e683a705fc0c081d295cb06140bf888f08d611845268653148923160bf81810306231407d88d895c71e4c08e80e295c3280407c8a7295bf03e429a8a7491cb05fc0c0818311ca03e44664add8e02119e16b84d708cd2b6e2cc838d0bc21a2a56cc08f09ea1c3248ec0bf059624740ae41d383a6294256bc35f0cc209b42de86f895ab09ec11943338a7a0cca569c20303152b462ae84bc959f08fc3244acd801a00542044acb8a7a0512564c60507e92b1e17286ba813f0a1404f4ac589ca1272561c5ff04ba07f2560c43107ce2adc3f68029251a01aa55fcc9903d52af62fa86cc95730fdc23683f8906700244194ab788624a6a12cc48f0171092e12c824b06152ad62fc85a911552ace300832a8e0b11b4297848d0e0a122a558c5fd07f12abe0e885ea955b16642c784190e55079e37481e695570f245ef46d5830a05fc1c6837b0daa01fa554c5990b1e168c2d28422954f1f8c1d247ef8fde062a552c3c3154707042f74aa199920f0c5f54a9f830a0604029472781e61c9a54ecd3507862fd254dc18502fe060403f83e900a92a661c4838d03c52a5e3a5874695270c8c3684a9182b20002260c5950b0e16f42df84c081770aa405d4a11814a0a5a0bbc02f17bd029e05380a502ed23e60bf8183142202fc47c48af830a060c551893b005e22ba546c3c907822fea53fc229033d29f62d2897c94c310b44734a5984f211ac33c474f85ae135c072874f011d28fe02f834902b928be16d827d035a0782514c2d70d59089e2b781728443089c110830a9447087c112830a944317dc5044a1f8b6617aa50cc5bd0b45285e2fe844d07e902660e885b307ae026423e85ea942707442d9819b07ae087c2f58a0788fa0272502c4730abe116a41cc4130452015a056c0ad107127c610b81fa82e30d842b78170937708444dd49eb83f607f410a821104a60c2a4ebc1d10b4e0b940ce49bb842a16cc0e885a703de06ec1a7819d05b20c2a210c5a7084124ae10b892a92e711c438581f904220864345493f85be0c2a49ac5a70b5e4c22495c1f903f6164c44e48fd842e086421148f58ac21afc37a48eb86be0d540fe48df8cce19c4140868a913b085c547886b113a067a467c23503f122ae0fd81f90336067c44c832511552276192889c918717fc0fc48c18602045a45cc6050eb607e4455c351113b09f418541478a8e051a44dc543028d22660cf82e1033521b61e4839a90d7085c54782e1033d217e04180368b970a942e5484383360cb40ce442183a2066a20ec4210b16107241ec6a10d52137435d456b8ad61bda419c3c30735206e06f80388e0f1c1c2e747d38aca12323e3c51109191f160fe832703f11f06124828703f11efe2ff85b90ce11ee621883e68f6f0b7c35d47a785ee07ea3d2c1fd0e8607e23d1c56902e51d8e21883e70e7a01b23adc60503f51d0e141832706151cc60e885b30bd91cbe08e8be48e5706140c080548e4f0c1408847258382069c49a87868e2f0c0408847138c6a18dc19885450dad1c2e238865705021a22384c3c10b9a0e94383c7e310511c1626c86fb8aca0c32360c5b50dd21a7a0b7c3ff07c5043e1a98563021e05ba357c2b714290cce19981428d4f18041fb469385be252435d8693072519be34a89488cdb12e424442e985d22302331c5350c9f130c36942d185a21ab22eec56706b61a6c37a45d18bba18e42d185d10ca21a2231cc6170c9e1a1a2eec6230bb21a2a2e5c13b0165166e27586ba8b2f14441fb459383f20d440fd458d8b5a19f433545858b1616242bf801b004612f429784cf0a7a150c245452f8a7214fc24544cf80b20154142809c892f126c24ac0b9016a0b8c96c43af8cfa18da1c9c5f5260500ae015897285ff00ac17f438f805624aa1c5c02b127d0e16015889886fb00ac3e0436f80560dba186c02b0b350c2e0158392805b0c2c1ba830c805700ac0168de8805700ac6f486010f890d1e36186c50a2e0c0a13ac833074909161fd823d884a0fd211bc04d14e9074e07d89e882ef09d41ce41578ab60d3498f413d869a4ab2099d29d018d04b6360811081eb27d453280f9170103ce28a811281e3081c66a402d805a2a4206cc989144603f450f40878c060c040fd402b9b4600b409e802b0e161c241c7838b070a0df407880f301ea03640e987631a8e34246a2801b0bd218e43df872718be06bc117842d010e206c42f805681eb03cc078802d00561c2c384838f07160e141be80231a1204cc45c83b70762179c68f823d025a03d2099c0f3004634aa079cda3005a04f4015870b0e121c142cb858d01e617a42f38133003a0ebc1d886af083222e41638c811ba6377424a824308622c8a099c02d0e1600ac38480f30bce0ef42f481bd01e203643b18d5311721d6c25082af026d03ce078802d01e603640e98d4481e706840788da30b2e16141c7838b06fa008400e8173013a078407983af076222e43368c81117204cc0ab8a1915ae018444e413387160df40d082c50b264b640998cbd018a030c60a81c5119d04ce385870902662da455285c716d504ce2188d531bba04b62ff817681e703cc2978dab034203cc45c83b7071e0074016802b0e161c141be823d0b4603d416385ff04c9) (ReplayFast.packedGroup 6 0x6040ab87950242061402680fb1106154c4628599071a1a1c345863d0b862bc495686c710de1d4c0bd8ae715b62bac4d5417b85ae135c0bc4157830a060402680fb110605fc2cc838d02ae279434386390ca6270403f805f19061ba463f41578242060402680fb118a16541c4817f0306055c0bd81a515ce155c34789cf01b602fc65f86e90d6d069631e8185030203ec44189c100be11ac13c87030aa623140ba84d7034a2084396857d0f6a211c269810b048e19e451f808f0b8e02fc0d480270e3905ee02680fb0302161c1c1858f06f605ea0abc121009a03ec2c381810706163c1bd815702f71bdc2bc8ae702f6013446284d705ae06140c080fb110611ac13c87030242154c0ba83830b1e0e3456e84570b8e26ac36d81d30d9603bc18e86031516272a2bcc18101f623140bf81830aae1a3c4e780db017e32da0abc185030203ec441846b0e06154c46281750c7a19944ee8061034a055c57385570d1e273c4f080bf09961ac20abc4d702ad06960c083830b1e05ee29386db13d1055e0c28181110611ac13c87030b2a05d42cc88210e5a211c40086790872170c2e283a107b22762090c1850302013407d8883118a05fc1b4834d02a205341a483450f2a27044e786390aae2794573846b0e9e00bc013871f13561e3c57881ad034a2bbc696865b0dd22bca026c17f030205ec5258121171601341a683490f2a18e4588404d830205ec4f1817f149616641c6812117161a1c578804d064614d431e818312a6055c5c684d705ae1d1c0c288b302ea15e43ca855b255a21cc43a8821057a11841388b850cae2c422bcc599071a1a1c0c288b302fe292c0ba86390ca62c445c282710ab2118422b413d8ab604f20aac84f02f104860c1817b12a6055c5c687470302278c0c288b302fe292c0ba83830b1e04a44a440e382aa11ac13c845706e60484092874d0e521e4c0a580e282ab09e40aa412984f2135c16b8323025205560aa8153029e0dcc3a6872915c504a6191853508d609e426b82d708ae15f40a8814d02161e4c08e812882af1d1c0bd818312a606044f18185116605fc525859502ea0e0c2c7857905a60b2c55d8b5715b6155c5c5879508d61b6c174804d16fa14d426a81568e8f05ec0bf8a4b03020e0c2c786ff129115e60bd8a01139a15e40c189530302278c0c288b302fe292c2ca838902ea0e0c2c7838d06e61d5c3a3874d0d9e130c22e8b7d0ec22aec01786db0d7601342e185df0a6a1ccc0e58b8b030e11ac305809115f200ec119476182f628044e685790ec128060bf8a4b03020d341a287950aae2d5a4e6c18102f6278c0bf8a4b0706163c19189498db601323b0c18312a606044f18185116616540ba83730d9e0ba45be46cf8e521d3426a8a288af30614459827704f22aec56d8b8a82f706140bf81750302239436780f9062a225c0bd85730af2132c26a84d714de2974539875d0d1e1e543b087f9057a09dc13c8a1b152e29c23fcc59502fe0b4c1748a1a8ec321d4371468f8b2a0e2434786b68ebb05fc0c0833b068228f42eac5570f2905ee0bf86cf01f2061444b831511ca0e240ba8181070605ec50d802f04ee0b4c4a487950ff229c4381846b0dc20cec51e855714e6171c3ae8755012202840528749146e11742ea818705591d761698277005e05fc0c08383071a00ec01f811d01b2039c119875d030e1d842ea46e185a609dc01783730dc21d3450047f9830a05fc44b81750b320e3434386530c7229a403f8a2d08c21fe419e8bd715b1252647282d3030a05fc07c889704ee00bc18a81750b320e3437e83410dc20af41b9811d10ea1d34048857508d64ab4538863d0d0d05ee0bf86cf01f2061444b88e502ea06041c1858f139a05ec1b382cb05ae28f45398adb14e211ac2ab87950d221a5453785550dc621cc41086db15bd1a462ca89488aaf1654348894882f71b3c07c817f0302155c19e833b068228b451e8795035a2bc453a8aef0cb605ec579c58706f61b2c37a417b82fe1a440bd8a7295df161c1c6837b15dd2bc61c1858f0db52bbe37b8267103f180c36546398b320e3432a86868aaf1b3c07c89cd030a05fc44b817503020e0c2cc858f071a2bbc139827104f203645168a710c721a1c54b863d0cae195452e8a690f2a1b3423485570db24ab456f881e95df1b3c07c8175139a0c5415e88690706163c36d86cf062a03e40bf8adf0da229d254bc599071a178c3454a29806211a4501c0e71403047404849cd82fe1c0c3808a7115b629ca406c6010b451b3e0c083830b1e1b3c36d8a028dc300bc13b8a9701cd1b3e0bf818113360cfc0c2888711ca16643678317101a280416b84d70dc21b1c51485c3139a09cc1388279137a27244ff865512cd273626b82d70dfe05d44e64a2985ae1bfc0c08185110e05d42cc838d0d1627fc13c82bd10ae135c51449cd857a215c0bc484d8ea605e2370c6ff03020614443817f02ea16644e685c302f2213442b9313057a09cc1388279137a27244ff89670caa18f43708794939b375437f8181030a221c0ba8599071a1a2c6e489ff04f2171c30582bd136626f442b82d10efe2732406c6cf11ca16541c4880d0d8e1aec0c08185110e305c018802f13de17944d94aeb805e305a406c6cf0b0e0dec40686f90dea17ec365480d8d9e05fc0c0899b11ca060c348868f13aa)))) (q (q (ReplayFast.packedGroup 6 0x269c0f1467984f211ac3cb465b8302061444389e3022a01341398279137a189c32c44db88d6136c2a5465982fe06044ff80f914e1190601782d30122048c15e463f8be64b0a305c1150c162e3211bc11502fe060411b460b82fe06045704609822a05fc0c08b57147203ec4e74579809a17d436586cd0b0e0dec0ef85bd0b721be20efc5f503bd04560bf8181022a336a269c5f30cfa16b433444c3896a1232233c5f314f911762268ab0883f0e341bd82650b7209aa1f5c599071a0dec32886890b66099a168c2790ced069613c846b0dc905ee2fb841307ed055e94083e2809b06040bf8115009a336a0aac42d024308e4492407b886208fc492404d8b2a0e240c2817f02ea06041c1858f0306013403d80ff01fa22fc43f8121133a1c0c13c846b02aa05ec31e81570f2a06941a086d9255a268443893130a4e128c396867909ae170c35d899e82af05ec31e81550302013403d80ff030a05fc07e887f02422674235870302ea0e0c2c7845d05a22964423815710410b46026807b01fe03f422e817b02aa06040c2817f10fe04844ce846b0e0616541c481750706163c2e183eb0dd21b646ea89a10a4e182c3e680d90ea61aec4cf85c705a2261c3bf898c87d7170c0c0817f0b2a0e2435c899f0b8a0fac4c941578a4e055a1f5c5950b320f6a0bdc3eb0b4205540c0804d00f603fc0c2817f01fa21fc090899d08d61c0c0c188bf0b2a0e241c1858f0db605ec4d086cb0f2a149c6ea8ddf068219d41678dc909ae16bc35b899e87d705540c0804d00f603fc0c2817f01fa21fc090899d08d61c0c0c188bf070616642c786db1342149c0bd87950d8e0d046ea8ddf0c1218fc33a8995132e372416784d509ae264c4cf85db08320fac2d142cf82ea4c7a0bdc181009a01ec07f817f01fa05ec4c6858f07061b6c4d083170a4e05540c2887f0242267423582790e06060c45f858702ea16641c6837b0dee117436587cb0f9e180430184c309ea1b4c304860b132a036420f822f00760644048802f130d05ee03d817f009a03fc07e81810b1e0e0c36d89a1062e149c0aa818510fe04844ce846b04f21c0c0c188bf02ea0b3c0bd845d0f9a115c3a9833b05a2263c2ab899e88bb06040bf8183117e132c26b89990d1e267a0bdc58f07061b6c3638de682ab013403d80ff030205fc07e85870706163c1bd854d0aa213cc2a789990f2a265c22e8181009a01ec07e80ff02fe0e0c2c78155062e055e36d89a082ab01ec02680ff01fa05fc0c085510f2a153c4cb866513160cf431e8183117e15344cc868f133e0b5c0c2887f0242267423582790b2a05d42cc92a70b86171492289928243013403d80fd01fe05fc0c08599071a1a1c09085510a9e1e5432989968243013403d80ff01fa0554090817f03022bc44d083170a4e1bfc0ba882110ce1b420aac17f0306060445f84d509ae264c233899e824301ec0bf804d01fe03f40c08599071a1a1c57889a1062e1bfc31e818510fe060c45f81750aea11842348997132605ec32b84670f2a262c4cf834104e20b5c98b407b809a06140bf817503020e0c2cc858f071a23140908991111e055c03d8ae705ae05542ba846b08c22934522868702f6195c36d863d0f2a289c0e9834b04e20c8c98b4155809a231403d8ae709ae0b5c0ab817f030204844c88529030a223c0ba8599071a05543ca8551104215f4439810b0632134c343863d255a0da45148193148200bc54b8a0e89a70134462807b15ce135c0ba817f030204844c8852902ae05543ca85511042215443982d702f2134c31e86de89a705fc090804d118a06044c8807b15ce135c0ab852902ea05543ca8551149a20841c1858f0db6074c36389c30cea377a0aac04d118a01ec57384d705ae055c0bf818102422644294817502aa208442a86ac83270c640858a0282ab013403d8ae702fe060409083830b1e0e342a684f30a9e2924522817b149a055426986590cca197c2bc86d91baa37240e9860b03fa171c06c85a3141e064c117463982fe0eac2228a410b8a365a2bcc3830b1e0722269c5870706163c1bd845d8df21bdc22e85870b32114c25a8d9488bb18040e4c6db0d9505562e1812102fe0134462807b15ce135c16b8181132214a457881d3064605520bdc599071a194c343407b82ae05fc090804d0302134c03d817b0a9a1544524868f0f29055e0bf81210706163c37f815680f705fc0908181009a23142ca8389099613545248a410d1e1e542bc86bb08ce2ba40bf8a4d09a60614447838d06f6170c2f28a0f005e0b4c04887490e9a117442381c90cf2068431e86410c7e289c522807b04d915e60bf8185111e06044c885990b1e00ec02084231485119e2cc838d08cd134e0bf8185111e16641c6846b08d2293452084678bbe1a2a0bdc04d02fe060409089910a5205d44108867009a05fc0c08121132214a40bf818113220e0c2c78a9302af1b6c52841218706163c36d8121030a060402680fb110605ec4f2846b02fe055c3ca86fd0aa623140ba81d30d8e149c6ea8ddf0cea3724269846715cd134e0c281811106305c018802f13b217944d54121830a060402680fb110605ec4f2846b04f205fc0ab87950dfa04842a988c50b2a0e240ba83830b1e18f4956887110e6128c33c85c3034a1b640e985271042135c35d8ae6834b17ec366417b82fe) (ReplayFast.packedGroup 6 0x5fc4cd8185110e01844fc805f1392045405387950146278c02686070c7a195c09e88090cb1029e0c0817f022a08dc052853101ea022c4cd8185110e161c1bd80a713f2048c02f89c90cca2bbc2bc86f68247022c0c080a713f208dc052852d13f605fc08a853101ea15c44f183170dfe028c4cd833f030623340c2888702ea24744ea85570c160b5c386837309ea1dec047815d006203044f789fd075602aa053c181011608dc052852d13f605fc08a853101ea15c44f183170dfe028c4cd833f030623340c2888702ea018448e89d50aae182c16b870d09ea200c047808d006200ec4f7878901560f741d08436814b08dc0c0808b13c60c5c37f817f13360cfc0c188cd022a013430381750da621744349313057a0b2c16b89d50c16155c3ca855b0dc5028e0c0808b13c605fc4cd833f030623340c28887022a0134303859502ea15ec2bb846508d603d432c86290c4a08dc07786d310d20af416982cb05ae26cc4ea860b0bc21eda045c115009a181c0c2817f014a239407c8897024604a40538367067a1d7430584d7041e08dc56f873310c62194434874b09ea0c54073819301ca047405184610fb2022a18ac115014a03e40bf8185112e23940918129014e0d9c0268607041e2b7c11b873310ce1b3c52e886509460cf4516833b147a00bc50d8a2f0b86178c2a58658841f045405288e501f2048c09480a70eba182c26b817f03020d043ca833d145a0cec51e82f1030a225c18a804d0c0e161c0ba8599041e1964235836b01b218c43168a65008214cc1d688470e9a1ff4410808d080e10bc02e83dd14d2199422c43ad830a05fc44b846b0b0e0e341bd867b05a2171c31e8a1b072b1bdc37c81ad0d324c24133436b88d600fc10687ad09221d3441f80910cf600bc2e18a2f1435083e0bf8185112e161c0c08599071a0dec312861f0caa189c532805b0d121bdc37c80410b5e4c246154129830a05fc08a80a501f2225c02681810e061bfc32c8a750c4a189c532805b00822f52091c18502fe045405280f9112e01342c3818106f609cc138827901b228b432c86170c4e048c092c6550d961bda091c18502fe045405280f9112e09e432c804d030209cc06c862914ca010431386230c2e09c451686c7189a229c1f585a2814f05fc08a80a501f20c5447281750302029c2b984cb09ae1354537860b14ba1a3c3fc82b30f29029e0bf8115014a03e4472804d0c0e060405382cb05ae28f430585570f2a047c11b8adf0e66217498986e30aaa29bc34a8690823f01341c1858f01c72af436b40a7830a05fc08a80a501f2225c18a88e5009a181c2ca81750302166438682bd0eae0dcc3d587fb094621a495486cf14ba047c37080e3014e115c56f853301ea189432c83db0b8619e2053c115014a03e40bf8a5d062a01343038571024a19dc32c8123030a05fc08a80a501f2225c18a88e5009a181c0c086270c4a0364532803f041e17c42048acd014d04962b8805d02fe045405280f9030a225c02686070b0e06042cc837b0c7a10d4534845908b60f742fb83ab075a29bc2aa87950dee1b2c0ef8a650082101a071c175014a0c543ab811f057a21a438684f5030a05fc08a80f9112e0134303818101c602342b8803f0082036407a863102471b4c11b411f830a05fc08a80a501f2225c18a804d0c0e0604232846b01ea19643128663046d038e386845709ea049404640a58306254c1b5860b09ae1c04091811f030a22cc0bf8a4b022a01340ba83830b1e02945c5812904f211ac0718b8f02a205341a483450dae1d3c58886090bea00bc0188abb16fa269c51740a582fe292c08a804d0b0e06042cc838d06f602941a683490f2a2c4432a86890dee05e637c812f8b5e0e4a052c18312a60dac30584d70e02048c08f8185116601343038175030216641c681790b861a2405282bd025e21a457c803f188e016c31282370a6a1b4a052c18312a60dac30584d70e02047c0c288b302fe292c08a804d0c0e05d40c0827304e22be458880a50c52195411b8b810f2a14d436984650ab628ca0bcc7010c0e14340bc8b8f10ae189c15e827315f10dae091811f030a22cc0c18953022a01343038595071205d45008bdb0d76170c33c8b8b02122aec18dc02f181d048e0c1895305ae182c165860905a62aec1b8804d0b2a0e241c1858f02121a4c5c586d7024608da097c0a5046e14d40c288b302fe292c02686070b0e16640918b8b0c522e042328041025e13d43fd808d080e017402f806107ba2c445c2865708b104be0c288b3009a029411b8123171618a45c08041023e060c4a9838907061dc43af839501420aac5a541238a6a1bfc08f81851166060c4a9817f1496045402686070b2a0e240ba8181025211ac30586bb1402170c2a588471092128c3a682bd0c820b2c55d860905d2155c5be879509aa156c3e740a5823e0614459818312a60134313863117162e04020853302461dc409780a1063602945a5431b87120e0c1554123830a22cc2358279009a181c2c3859909ea1fec2518793080e19dc02e843107ba18f422c8b84823f0454026836b06da0c7c091831b023e0c8c57c8b4b171e189c5c586ad030a22cc235818312a60134303859501221d543a684d7108e182c33d85c3158d1ab657c804d0c362d2c0c288b30306254c1c4838d005e00c455d8b7d0322)) (q (ReplayFast.packedGroup 6 0x9dc044c0890afa042c04740e3830a0604441860702ea15dc23289db0c52189407781d3057a21a436940a38116045404288c505ae135c0268595030a05fc0c0858f111e264429480a3141e00bc08f80e308ca11ac5218a4d0c52036418f803f076612ec1a18a46823f05fc0518a0f030a223c0458085022a01342c3837b023e11942358ae51486293437b86150c4a1b2a08fc8c502fe0614447802f04ee06044c8852905ae135c38086070b0e05d41c1858f06f6064c43488490afa153c3998a4503a61b5c0578a4d0212194c0bc40af8b8e152a051c17f030a223c08a804d030216641c680a315d209cc13880d9144e18a4521846501c602bc32a8688814702140bf8181132214a40c2888f0116045446282d709ae1c04026860702ea028c3ca8551023e290409480e308ca11ac2308a43149a291431486250e1603640e98a27063e1b4c1a589a481c70454042817f03021e542a889910a52022c46284d70e02013430381750706163c41088670e66038c0e9412982fe061444781750b86178c094411f806211a40c9857c814702140bf8181132214a40c2888f0116045446282d709ae1c04026860702ea028c08f85c3015e04a626d8a4c815f161c1bd80ae823f05fc0c08991030a223c2ca81750b320e340948a4d0d12042431e8ae50caa2914396857d144e2004085831900c610e451483a1023d04a63038587071205d41c6837b034a18f437c86f70bea07840f181238b7a2822051c17f022a0214462808b009a181c2c3837b0aea13cc2a7854d148a29240518109149a048c37c86f70d2e17d45048a98824705fc0c08991030a223c16b85950b3218f431c82d1108e1b3c08fc3d9148104262cc838d0ca61a22051c17f0aea181c2c3837b0b86028c33d8a4d015f19f42e983930ded028e2e188c505ae135c42688408117021408a804d0c0e16541c4818502fe05d40c08183011603ec29480fd111e236452780af05d21aec0848a410b86028c5268ae909aa1c0c2a588470d9e208416585510baa1822057c085022a022c07d817f01fa283c08a8085011603f40c1817f01f623640c2888f005e09dc527804d0c0e16541c481810d6e1aec2d780a3015e024401d803f00820364521861d155102be0bf8185111e0e242ca86bb0146170c0c188d9005e09dc169858f0e921d343a588470ede19ec5238a4d0bbe290426a80a58686039a051c46b08d229342ef8a408117021408a804d0c0e16541c481850302028c35d808b014a231444180af023e11ac23489e50bbe276208fc1850302220c4d5802f04ee047c04740af830a060444189ab005e09dc169817f13220e242ca86bb0b86181c0ba838300ba052c02f806102a227044ee812313ca1c0c2a58679108e212439480af01c2072c0508187053e0ab44e541238b0e16641c6837b0cfa09b4011845a823f06140c08883135600bc13b82d302fe26442a983890b2a1aec2e181750b1e1d243a6810b0e96211c33d89e50bbe27645e984d50afa039c29180a1093e277a052c085022a06140bf8181030603fc43f88bf0636261a045c115010a028c1c485950d76170c026860701160ba4052818502fe05d40c088c5110626444f289d90aa61c0c13c846b0a96135401888470e9a1f0c410809107961494291800f128902961c48595010a1aec2e18115009a181c0c2817f02ea06040c180ff10fe22fc4ce89930e0609e4235854b09aa00c442384a30e9a1f0c04883cb001e1c843ed80a50f9e14944a640a5810a04540bf81810aa215343ca868f1331028e0bf818115ce03fc4cf408b8b2a0e240c0808b0212279a045c085022a16541c4817f030203fc084899e810b04542ca8389030a060404589e3110e028c13b82791366196404281090c150216026808b014604540c089e3030a221c13c8659010a09cc4de86230c2e09dc4d9827113920dc40bf899b030623341c4837b09ae029407280bd017e03044ea89fd035a0b1434e85a2814b022c051865b046e06040c2888704e626f4026811513c609e432c862913ea14c41b686070c9e1d62044c14b02a618ec0724085830206144438277136609c44e48273137a060c46683890b320e340188089010a27bc2f181e303c21a2411482611831028e026818101160294051805d02fe266c0c2888700be272403089f9023e03d62c38599071a0dec3328ad70dee11640ef85f507ed028e0c18181011623340528185110e028c01789b3006227bc0268595071216641c680a70bea269c068c3d903c2078c2df8a08814f0e0c2c786d6814716541c480a7024606040c2808b110e028c0bf899b030623341c4837b0e9e02f405f82c313a9029e0c081850116221c051808f0e8a4c4c3a689e302fe266c19f8183119a0454053860b0e9e02fc060814f13aa27f4371869b0f29029e05281810116278c0bf899b067e01340ba80a701ea0dcc18989bd0c3618b4068811e81eb060404589e3022a01340bf87030dfa2f7432c87950bea187c068c68d0b45029e0c181810116233416589d50aae047a052c0a30302022c4f1811502fe266c19f8185110e08dc05285710a62029c3ca86c701ea04a404780d10e8904a60c18181119a06144438031004e24cc6b941238d6e182a07ac0a70d8e05fc0c081150116266c0c288870b0e166402e814b00c232fc4fc80f50042116a07ac08b0302) (q (ReplayFast.packedGroup 6 0x5760068ad282a3007c2c2414d88d60b4209ec535152504a62fd81e6824b086455a411f8be6163208ac20703d1042e2d38730821318042cb40ff84ae1efa07ec60507ed022e2d4808a810b0d5404240f589c62b1a077c5a914fd039e1b0822681cb0bac2cd40e389ba19ba06cc35511e9034630281fc815f00241e4839c814f180c3d340a58782183a051c379070e0afa046c46b011a1ec41684091906a1e2a047c27b04c9022e114819a811309f41ab81ad04c9021635f85610ded01362c3837b0b5e16b437c402f8b0e05fc0c0837b009a181c08a8085005e03f407f808f0f2a02242b885750a9e265c04589a1062e1b4c43284a301221bdc2fa86ca812306040c2817f10fe18f432982d11339022e0bf8181022a023c3ca8085005e03fc07e804d0112153c4cb854d1332024427985750ae2022c0c188bf05ae061443f87010c0e05d405385f503be168c4ca862d01b2016c0218c37080e1d6c3ff8c2b05e2028a048c58706f6197c34b86f8811305fc0c08115011e1e540458085005e03f40c180ff117e135c0c2887f0e020134303858702ea0dec048836506760cf44c7898b01c602244d086d310ce2084232846b132a267430a8124811301340458701022a021401780fd01fe05fc0c18181117e135c0488365011e1e5419d898f067a262c07180d10f5e0bc41b4818510fe181c2c38175071a0dec04487cf094602944ca80e501b2189c316899d034a02bc31e8395130d0396021820c814b0224303817f0302189430c8631014a2672071c17f03020e0c2c785270a4a26844ca80e30cc2077c36b40e38b0e0dec37b86f90d32077a052c181030a05fc43f838d06f602bc33b89870c7a06b40fd8266812305fc0c08115011e1e540458085005e03f40c180ff117e0b5c26b818510fe1c0402686070b2a161c0ba859906f6024442480a501b20c4c13980d10aee149c29289a1132a18944ce86790cee170c2e2863d13261bdc37c81df0b760f42068c8690c0e05fc0ba81810afa1b4c04489a0814b06040c2817f10fe05d4052857d08ca11ac4ca8629133902960bf8181014902460458115010a00bc07e817f0306060407f88bf05ae061443f8701009a05d405180d9012202962938525134218c44ca4091822a06040bf8085005e03fc0ba808b0e0203f40c2887f030622fc16b80a301b2023c3ca84d7009a181c2c38389071a0dec04889a101121f3c251861b0c4e18b44ce8279034a136c05784570c7a170c4c383110df226340c885a30b7a0772051c31304e60af2048c08b022a021401780fd02fe060c0c080ff117e0b5c26b818510fe1c04026860702ea0c5c36982bd10ce09e41398821133a036423286291329023e0458115010a00bc07e817f0306060407f88bf05ae135c0c2887f0e02013430381750aa20d0404789a10a4e0c5c369886710d2208415e846508d609cc4ca899d0c520362047c02f068202142a8808b022a03f40bf8183030203fc45f82d7030a21fc380804d02ea023c29289950c4a18c44ce80d904f20c4c159408f809a0454042802f01fa03fc04483410aa2022c0bf8183030222fc26b8701059d02260c0818502fe21fc232846b132a18944ce402f8116045404288c505ae135c380804d030a05d40c080a30aa603ec441809113ca09e4235808f137200bc04485270a4a074c31889da805f06040428115014603ec04789b9030a220c04889e50aa6022c46284d70e0201343038595071205d42cc838d005e00c44d589d9014a074c30d863113b6149426d85c301a102960428115014603ec0c088c5030a220c01789ab011e26e404889e508d609e42a9808b05ae135c380804d0c0e0e240ba838d0a4e136c2be80e50b860af40f1831d0322272a047c1850302021408a80a301f6220c462804d01c6149c29281d313b61864047802f014a26aa047c04d022a0214071852703a6028c07d81810a4a276c30c83830b1e1b5c29189df030a220c04889e501162314047805d00be01844e089dd01ea1b32052c181030a220c01880e7134e2762047c1850302220c235827905ae135c2ca858f011e1d243a580a481cf06140c088830b2a166401883db13b1038e0c28181010a045405180fb110602444f2846b0aa6022c46282d709ae1c0402686070b2a0e240ba83830b32163c1c6811f09b626ac2e185c513b2038c0e986d70bea0342072c08b022a021446284d7030a060405180fb110602444f2846b0e02154c0ba804d0c0e136c2e182d7023e26ac1a48345138228bc30440e38116135c0ba80850aa61c044108867009a181c19086d2812306040428115014603ec2a9808b118a135c380804d02ea04a407289ab01c615f4410810b0632219c07389b9012203bc4ed40e7825206140c08883118a0b5c26b860707120e0c1c6862703a614ac4e58191055a0284073803103c6178c4ec4091830a060444185950b3209cc0218091006227642f183da81df04a430381810c52189407786d303a5038e0428115014603ec0c080e513560614441808b118a0b5c380804d02fe1194230846913b627744ec86290bc626e408482730f2a0d3407140e5809a0454042808b118a0b5c26b870101f606040c2888302ea23142a98129023e11944ed862503a618a4077802f04ee181c07186d3029a218c3a580e482530604293852503a618944ed411f805e) (ReplayFast.packedGroup 6 0x1f04334428185021ff240cc60503f1202e314896690133dd480f814b20e9200e33882c70b5a1a2a400c1cd100111fe23f86888a9315240a24801842220042cf819a9003084412481f88fff01542398073099d083e2d0820f07ed1ff626c8314862717ec18947fb878e238a046c42b01191fe620083e48fdf0c141a981128faf4554121910c846f07044168237034d1f3e10184d68f9b169c8c1457382620d2a23dc00f0ae505f6381817c832711ec0c942278c02089a04cc5a701311c163008704857b17fc15e42738bfa09ca274c183030202d464641ad89d206b21e7c3cf06f91f2e09881108f8b25cc334424d849a0c2a3e1c2350e591efe47080ae8d230ef434847b58792071c42f47b1808600da3d7c47b12cd1eb6933882c8f574b642c4814485b70afc16d82b48ec33e043808f8c8c9319243b046e78dce23dc1d247a78c061c323b0d25d24a60e943b081a68cc7180433145318c0214c23cbc5bd26111e5689585b323c91e4e26c86a48f17003c39047898bfa4b0a230c7830f1e11823c0d29708c11dee93e87108eeb11cc3b8c289013914062fb85008edf19f42f54761837a26b234dc0130d351d7e11c8fac8c9319cc324475d8e3a274a3acc71d122d1d5e3a392ed061502ee2ca858f093a02ea3aac0090e3d041e0a581068ea70fdc017840f06191d3e06180388e9b0c7415545018876110c186840f0a020fda1f7c3ef03150cf619e818a8af307fc11a857888c3070c230474b8296033606687188cb7052c32d87188ad715ac34f40cda53a03323a4c60107f11d1e10a885a8e6708ec38f878f0f421cca2bbc00f0aed1d1611d873383d223bc0d34731842e067a396c60303f91b9617986e48e530d5437c45458a8a108a386c92b042e2a7a1a6c60106991c2e14084848e0b180c2fd91728e030bcc15b92588dff08ec37dc2b711ad1a76218869c8dcb35f492546e18b764c2236fc42507f62b2236cd0e50b4e478a369c1ff010d1b3e0e1867a8d930bcc6be8d9080db090c03646c7864a0aaa35cc0090d630f24499441582960bcc4934371882a0dc2356c20503d11a7611f87d88d370f2440d4697a31216948c146939f6e16947da469187f6183a347c23f03d91a363ba880a8cf71c7452a4679852a2afa33bc51702f519be1bc822e8ccb07fc41346638a2e0fda05dc183070606041c480ba8cc30cd43624367840a197a1a6c34d0a1613fc1b3465f847e25b2056c0ad0dcd196e3b381068cb30bcc925434d87f20d341fb435786ae099232bc2b713a5195610284348ad71a941ad856a8c97082439c4641838a069a31dc42d253518e635487b70d3d189e216927a8c4b16040b9461ba63e191a30cd0ed0b524812304c6090b52169487c4617a1da169c8ff4615a0ca169482e460da27e169489e460b80363e22304d0ff0b4e488a2f8d1710b4a45ba2f1d1ff0b4a48122f0c7f51351176600a800f1df5175600783c11265174660d80868b8f081c0f545c5a1e616fe2d392148b3700341018c008b2f30043d0858d852607aa2c2c425117515f690a85a5243115ee37486cc8af3070c3f78a86887310e43544577880a251226dc71f05e6136a143c5a90b3e145c043830107ee08549744233850e08ca2bac2870d1515ce20288508ae30a747f34557846a155a2add28d00d1155e96983a48aab0fec4a3455383c2065a2a7c2430fb1152e33a81c50b9a2a140d34533886608fc52f45318a2e0fe2295c011053a0632217c3c3085d149600489328a1b0fec49944f5853a300226dc7a103d508f61fd823d074902961e087e50fb60e9412280a489af1c7c3d088fe899710cc47344bb886623ea256c20511fd128e35585ce892346f42d291b688d3456c179909a88cb070c2cf87830f1e11860c58237150d115e008829d120910f615b8a5688731b7432544378546065a21ac2f303d510be4f98832867b0cf430843b387f60eca20bd1e30b4a47a2204c3c30749101e36487d687d70f044f980a4812319240488a8687a3001c0088e2a876707fc0408056875b242c05741df83be19c21d5c3c10efa49c43ef9273014a18342e643958afe162425e437380a6015c2a3814286e3105c186436d8abe26fa1b5c1c3038238721b4c13101690d9e0e9830d08760fd21b2c58b0a7e133a1a6c44303a50d2e02988d300b10cb6196822e86870b8c26f92d8863b0cbc196831d07020cbc196809d00a50d0626c849e867f0cb4192875a867b20643c0421b8276086c029433b878624ca190c591063f1064267431d80b211e4029431b869e0c2a0e9c40d03a50c5e1e183a6862b0fe455c86fa86271ba436143118b3e1674333861f0d850bc65a18a31018224c2174c2e9146a02fc49b42e9818a030c46a42cb89120b2c24642d786ba05ca169c183030202ca168c27f01390b3e14e8f58859714dc24f42bd84ae1f12159c59d0d4a1a8426f856709790ab6140849c853f09ec13642818a6e14fc1fb42798b3e16741e785d9061a1584333427787820e9a139c43d081a0fd2130c4ad091108de0ff88ce844f1444084820f8e0a0fe2106c9190919079e35586c083c74adc053893f0d81077e11a8a8683bb1acc34f40a78436029a0e9c4110619072e96c92db035b137c1dd41a5842609340fc417d82fa19e20c9c2810ba105e65558c3c8133284c04c417586a22272046c2790119)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52c17689330e2a07f495f823500ce00c401992ba85a700240c2817f030624cc000877d105a49cc62c8c9f006600d40a5887681a308740ff80d10036303c00482e905a503461db80d086130c245f543b783fe303c00482e985d20d1e00487ac85d30cec67942c198020a6414e82c081a313bc30282e917da2f845fd8bf1002a007c5f3834717d6034432d8c0b05da10cc4a781fc868f1814184c90718050ba600489330786362a068c25701a10b4e004833b1a21034630283830b320e341bd80d110061afc18342cd809a16642c79283083102ee02685990b1e23f40ff80bb181d0b061698be481770fec0bf818102260b0495e802f07060dec166830700460edc22284250f8e3464010802307120dec15f8009195a333405d838907060aa40bf818305d20c241678c548613153c6d742cd884a00246c583c313ed0b0695e8425003a006c00c8c0f058210bc68842c1858232745528ca685830b042178cf2858300240e082b707dd05e60e381c519cd0486017838306f60c0a026c38d0706048411682310c5e18742c78599083601340bc801b00460b0422885950b320f6c504801b0b7a06e40b68c7e8583161c0bf8181070616641bd83e908b600bc08985b9256a0c220bcc3fb024205e42928bdf001e24ca0b6c18502fe05b20bcc383071a0484118862f045a0e2402681e1033a0fec0bc800f071206041c181830556055e4a380b4809b04841c1838d046218743188629045a07fc166819114120b4c2c78599083616c402682c107060dec1a38156858316542c7849f0df20fec245851305810b362ca83890b3228242d885af07a624a2160c71f0f4224cc54e84351541055e2ca858702fe06041c185990b1e0dec182875302221472090c121059a08a40ff817f03020e0c1bd84c102ae0b04017839901e60c0a1ccc02f07060dec18242c1845207fc55685110a26355437c8d7d086a338a0abc3fb03fe04841148aad07da0b34260818103060b4c05a8155032a123c24183e90a2614442d18157003a1b542d68451182e0024485839882af0dec04781570b6e00842dd8d51058200244a242c197e2302c5f3870117d5055e1c4817f06f6060c01280db05824b0c2d7869902ad130626086450df234fc68c84d718d51306556818502fe1304226807f046a191437c871f0f4207a469f46458b2a06042c78183093a02d2260caad071a0dec1338a9b02a90b3600d84c1083e04841148aad07da0b34260812104522ab420f83fb00461144322819505a61be4499464587da168a260c023024208a455683ed0982169c0ca82d30fe1055e3cc8451071a1664345859507a6055c32287f718de10cc6bf47f187f61be422889328df300240098be487db0e0c1bd83ed0c020c1401744c18b32048411484c125ba202a260c5990b2a0f4c2c3837b25ba116c3cc85a30b6616f437c81570c8a31bc6028d7f08660f0c26046458b3216541e98a8d0cea1fdc58e864517451e662cc858708b616541e9818502fe361c6058c77078605b60b684c1114a019444844c1830a05fc3f841578b32161c22d859507a631cc6048d831b9a0f0c21987f6824304841fd8383071a08bc209861d0c5e18a4431412183fe0fec2c385990b1e0f7420c841b0452087430e862f0c52048477b815719d633cc00d887318aa11542168925046a16e4335438f87ca07ac0c7c4ef05da00ba0abcef7002a0f742c385990b4616e422986d5003e13040ab89470911055e6d78d3f00f631aa0aac5950b0e05fc1c1859906f600bc1c783028243163c2cc83dd08361064314862f0c3a087411481ff07f6161c1bd879902ae023c0aa842508aa16dc0c78ce719d6048462a418f83fe0e241c1838d06f6076c0c78d0917ea2a8c1e483bd0bd6350a0c7c01519aa0f8c3f5877d0526063a0aac11f0cd616dc0aa801510e2220c0f582ed005e13bc1f287eb24e221d2441c0150f420c3c43ac39b08a32a346e0415599ce33ac62a815519e5055e2c7859907ba106c20c821d045207fc1fd818502fe055c03f8235003a11446758bed03d200246be4451802a25b4438415787f616642c783dd0832106c114821d0f32114421283fb02ae2fb467983c30991055e21283fb002a055a3ccc3dd0b0e06140bf8599071a0dec133879900fe0074229479983fe0e241c6887303b61e62439cceb1a0201ec62a47998b0e16641ee8459071a0dec133838907061e646a48bf51a123174218824303822a223ccc87300f6302c691882d0f3223fa439cc7717c2316411d8913105921c61c48383071a0dec5fa8d09153a2a8a437c86718ee3164434c23b08562492433c42d00f6249411c8d2290c707fc67b88631dee2ffc2ca859907a635dc1e185ef037a071c50f8d9690c72ffc67b8389071a076c68a8aa3077a0f241e18d9710c635da432c0ed016d0a0e14181e090c3138c43047438b4e1d0a431c5b10bd51d0e3878743033d217e271848890bb008c1ea44df89be1394244485783a21c3a42ac1bb0b4207f2427c4d90a820c32426c6f7253e1bd2424c59d0b4218ca316c19d0c5a1b6a423c21703e9210614189b4869300541e088e282b70d240ad483580161c4218dc2d90635209e11d81a69043123c05b416b921e07140b5869a903702cc05b854302890bc62d885a285d30ba4178425b8a6e1584186424d84b609323fec5ff0b72) (ReplayFast.packedGroup 6 0x6140c08c6717c231bc63b8c63018208b41e38229099222d44f68041183103062cc838d0d1216541ec858708a6319c5f08c6f18ee31cc63183c7054d02fe00d801680f7008c00b405d82fe060c02e893b11b603144ad405d80ba2d740608a3a80bb030c05f8a5a8077005c00d803a804f009c2288d58807b16e41f4403b802e007c00b802306f600cc1c6803d04d6107c01d403d86f60e2416180bb002e01146c5803d18fd01160e885b3037500f66098dc50b2a161c2cc83a1078e11541ec816c80630fec408402788a235841e38bf6802f005c00c8027006200cc2fd82d30b6a34a2019c2c105d20d1a018c0171b42009c01e803100660ba469f403382fe060408882ed09de02ec0ff818507060e3440881eb07f61e8439587f304620f9c2d485f3084a01fc01986330ca20b4a019c3830b1e1af436b4031807a005c6d08027058217ec16985b51aa200c41798cde806313bc0ff818502fe07ac3cd87a124a61fcc1f3842500fe08d40d582b7196d005e0188c6700ba345411c81ff03d200c4633805d1a2a08e400b8d7706f6023c0c2817f03061e6c92e9253122e069c1578bff004a036c25083a7006a00cc43c403180ba005c2c3859908aa0dec047803118f500f60bf818102260482018c1ff030a05fc0c08031085a344447f82390f421fcc01e888d110201141f284ef01f6044c664404583fe0fec3958c33008a135a01ec8ff0f421fcc11c842d02fe0604030898b007a0f941fd80410e5630ca01ec4ef09ae00f40aa8c32806307fc03d814d124a0f8c11c87ed1a2249740bf8183098a0e940188bf0829b03e40c1817f098a07fc1fd872b0082309c47f82390f36494c0bb40f982fe06044e3805f132d01ee0ff818502fe06044548895110a08e403d83fb0e56309c2008d0c80f705fc0c08cd505da03e40888cc480bb005c2c3859908aa0dec0478027071206140bf818107060e340c18d391a1234d462e842d00ba225443e807b00aa0fec3a088e907c6128406087ed1946494c06d82af035200d45fa407b830a05fc1c1838d046230ac03d8807080234c203dc5f30c5219ac2da8d5080bb01ec216863d02fe06041c1838d0306131402f8997029a08c461586070082298c318862914da0174535414d830a06040a6407b885a06140c08183124222a403d814d80aa0fec0a7874080f706144548181138e18f41c1838d046230ac3038041164618c43148b2f165601761918535029a193c41f4027802e02ec2c38389030a06041c18599071a0dec22982670daa017411480271a7235246848c5d185608b412189c71152010416240278176017411485870b32005c22986d5071a0dec13381ff030a0604013807b059a361c6918c77188610b411c838e859b01ec1c6837b04ce06140c0822d059a316460c823b071f271c02088a8859b0e341bd8267030a06040c182cd03d2271c49088a90f3601049298c2702ef05dc0d340278b0e166422980271b3901762c38599002e114c36a838d06f6099c0ff818503020e0c118805507f60174162407b90de318c03d8d86858b0e341bd82670b0e16642298389030a0e0c0c18d391a92342469a8c5d045a090c3a089211152053e0188bf480bb01746c38d9d10ce31da02ec5870b32114c013807b10de318a013c185030635dc68a8c670866090c26b89211152009c5ff401780ba0b041cc8016807717ec169401787120dec02e8021057e0e0c181802f09de0e341c7823100760b141d080bb030e07fc0c2817f030216640c18d9d1a92348c66b8cb30d0e373421a82f3056e1e843cf88ad1272204451c89cf16b21fcc38f87bb08d6009c1ff814b029e28441f3801710090e3e02e82c1058a02ec18485bb0b6e376a02ec2c50b0e0e240c2817f0b320dec1c7805d011e0edc6a48d2308b208e401082bf19660adc58488a300c228921dbc2e9076d0fa62f98a08876f0d1c1ccc5fb0b6e0b4a1c7c2e9003a31aa162c1ff058a008400e8c5d18b2314411d82b712290d1e2c3858f0a320e62174c17f03020e0c1bd8726858b161c31e82c5004216ec1c483830b1e0dec15f82e90dee0c14354802f096a1462184c5f514110ba616285bb00420e241bd82bf05d212d409642d381760e0c1c682d2825b02ec1c1838d025a0b4e50482d2825b161c0bf81810706163c1c685f504620554096851a85d316ec2ca83890d4a1aec1c1838d07260b4e5568230858b00841bd85870c7a0b342cc805d08b20e34133838902fe060c16282d3124228ac58480bf19750b361c48383071a0dec16642d388623692166c23f04863422116c42b0862318a05dc0bb071a0e0c395822c8583161c2c7851f073102ee0268bf7009a33bc00380ba81a3161c0bf81810b1e044c08883010a3102ee02681ff07f6357469887210e3e1fd43d0838e809b013416685990b1e23f40ff80bb07d203441698bed002a0b02169c60507f6002416982e90eaa1e0c41b882d06120d1c2d98aa8868f30f439c8c6e8613316439c8c2685d3002400d8c01128a0d1c14e848f09d10b4e1c4818502fe0e0c1c6837b18461ce462a801b003201fc6738c9d03b708d437d40d1859a02ec1f4804d0c0a16642c788fd03fe0fec0688023003a00840ed83090046002416992670c0a20b466289071a310b4e3028cc3120e33e20edc38d0712076c2778c0f00120b4c62a8c9d0cb6)) (q (ReplayFast.packedGroup 6 0xf043e4847a806f018c01b44eb82621ffa274d2d71f211326288848a898309fc50344b38dd217ec33443838c020e0a06ac0d510a511662af845888d70c1c016835103f1114e1af86f484630c9c07e82fd04611146016830706a2294a175c2eb09d64b62220c35302e5107e29f84750241013e23c804e883712cc24643ed864a0d4407e43d98cfa27421e7c18d073a0a6441043b78cea1c220c0c2110302065a1ccc6050a2e0c04365438f8012003c6fa438d8b5a16943b7438b83821aba1c4c44102410e163b9812a870713fc1fb41058f421da4082437d85e63bca1bdc381070e0aaa1b8c14b25810476005811d02050db6089832906090d362b783610c0617fc37b4347853a38ca18dc5fb0af50c56244836d09190c3694a81a6849b09cc27f8120802f005c126430b802e213a140c01705010ba600b8314841f005c107425b802e096a169c01706350b3600b8742858b005c1e742c3802e1d5a160c01706e10a9e00b850084f3005c1a64227802e089a0e9c01703a5099e00b827883c7005c0f1424b802e288a116c01713d5088600b8220824b005c092418f802e092a0c2c0171375060e00b87a48303005c45c417f802e22aa0bac01702e900ae00b802a82af005c1c5414f802e0e12096c01706f9048600b830c81fb005c185409f84862b02027c04f013d03462fa8a18817f10b41f340618e421f941d1405f8b761a7a026c4b512ed011e21683e2808716c41c9403588620f8a019c7f31351005e021801702fe060408985170086005c0308db8802f010c00b8047009a104c2fb80330b622aa2019c121017e010c023801d006631bc00b804d082630f40a58595030a05fc2cc818307b63014041889110ee00d4444802300bd00ce05f8043002e01342098047003a35ac1fd86b917be2f8400780330e5e35ac00b83fb0d72010c02684130302060c5ef800f02ad02fe5f580471ad6005c1fd86b919a216c4021804d082617dc554404d9ad6163c2cc8017025a108a023c0171ad601342cc858f008e2a7c21140a981be24bc3a880a8808f011c6c78d6b002e0fec5fd86b901a235fa023cd6b0086005c20980bf008e0f0c60740d1808617dc2d7801708262aa205fcd6b001e311a023cd6b0a1a005a021c0171ad6163c2cc814f083500fe10187388067048438c8767031d005e00b8d6a805f011c0824017802e003c3958c46802f379c090838306f6005c331803f0066010c06880bf060600bc2778103023a191464a40bf817e379a068c0331bce005c05f8de7002e198c66640439bce005c300810907ea1094635801d1af61c843f283a50786300a019cde7002e198c07e8ac9006613bc288842518d60484013837b07060e241c6896e807f379c00b814f07120e0c1c6837b0d4e14444b840278cb61f6417687c2802f010c00b8027029e3082013c0171bce06140c082a702fe060401f40179bce05fc0c08017004e00fe07980d0804f010c66d401780860e0c1bd82c10e421fd400b8ccb045a0f9200bc2c11bce005c4a389ae802f191416080431bce04840138033002e099c01f80df19b605fc0c080f3180500fe0c08183007e2322133c17f0302321c0798c94804f31ec39087f504ce005c6a68da107c60f9421284ef004e00bc11a82ed02f1099e6f3804319b605fc0c08716807f06140c18911007e21ea021cde704ce1c543b282c300660b14166840100850b360908c9318ce04740c7c14b0202063c081404398f604840bf81810296010c4ca87390e5d0b161338da1080206040c18156808706140bf81810086265401f8892808706140bf8181008e010c43f42c384ce36843c587f501ee0e0c1bd822d0ff10b062008da0854f005c02d8c4684cf053c623422d89de0c0c01741e98786238a0d8c23f02f335f40f641778be64b2a081c14b020505b6247927482ab095c461414f825a1caa0a6c5a514f104b60268a9e80c3144c03040bb87921014292405f87120e340f0405d856e4a42019c01d006500ee38f8460806700cc65b8d8b181e00ec1e18d6a807704b46c58c0f003600cc1c4837b0076017c15f805c80bf04b4019838906f6128415f8389071a07840c28181017623e402f878d056e309c0018816807704b40a6805d1bc624d4301801b0942303c6c583a70fba1f943be929700760024390414d803600cc1c4837b057d04b62ca859907a504860198cb681f72a4401b40f9836206a2062c5ad2569017e02f81791a39017e0e081c519f5009e0c2817f0302009c403805f15da00fc4e2405f80be018c53140c380261c82060c015031902fe1c1837b0a2200bc1748302817716541c48599071a0f640f088ae80f7120c06d406182fe06040894041800e0704934403b97ee343411b8cee8067303c6f18db3006612e4246801909de379c63d87c71b4218ec0048d6a806700846c54027830a05fc01380330076011c4458065113d00ee0c2817f03022204032887e806705fc0c0804300c201044c44027804e010407c4027830a060445080471109005e013803b0066005c01d85bd0b3e0b4a019d2cd0065009e03d8017007616f405d818503020e0c2cc838d06f602fc13580270b4e07440228033025a0e4c118868700aa17a4557869501561222013c38d06f6161c2cc807b08a602fc135859507b20304013816c8183165405d859900f60f642c38453017e) (ReplayFast.packedGroup 6 0x15ec30681c10f8115ee2bd8023082d15ee43887db0fca182424880150b3e0f0c2bd423d90e21f6c3f286090922167c00e8417078608f430748739d72169475f48718c12124400a87208d6b0054318c7150e420ee41f6c7db13450f4e173801925c60f4a19ac2e107d9075619a863115a9064e2d081d50b3e1ad42f48421076e064c08543af8be616941d744138826285a437c45d142e1134561825d021e230c027807e90cf0adc3ac47c184721dea345c7c10d1500c6029805503fe00c2432c431047e2f22431c59f0655217e55c83f7081e0482429c44b0241209e0e288268193052c06f80c9125d105611f8414909f070c00892670a5520fe17981068e13436c2d491bc836f06dc38447818f0a1e02416c08100cd10e615784388faf0bb4277831a8f6f1f5c3db8f7a8faf1f5c11c823f2239208623581fa86870d0c05c481189f20482405c4051265138600e83d684b7138412d437d86fa3c6a13dc27b04fe0dca403c72d014e063a402c4010d711c260e3800703190c761bc831c86bb14541ae441f888a107a328c5b50ca10cee004833a8ab7000c2ad462d842a1c220c0c38703010c8e316819683c706940f1413d864604f2385c4450e151ff630092ca849b142c1264569854621922afc5b3155d0e3e00a838e849309243fe44bd8a72157a0d2c5ff03490eb600483ac84cf0f3413342c390020b0a14bc2f3052d0e5635486a1072a12f42b484dd0241200e104882c8fef09a413f859304d90416179810503d91e363c68203040a3b623f8c20304123e223e4c2f302f11f0e23886708f771ba441e47b79f2608ec7c1447f8f5a0482146c28d08fd14d621688e2870b3a7474d86751d3104f609e853507090a8600a82a08e53439414e8ffc8acf159c39447ad8d961584362402b86a200aa296c5390aba0482262c4c510fa21dc0328878867314b419c47a58b7612d41dd47a38a1204823cfc2bb057203f21a1c34309111e66004879387861c8440b87db0c511e3676782071ee51c2e2dd8605096a1f1c2b5877309f21c2a3b9c4430876048427186988edf11dc4054757878610ac47141758b52229c0ba8a528ea70bf407e416b856e05aa1e9c2e725e902a600280a8879f04c4029439f8a260fcc221843b0916123432284d90a86048206ec47509ce0f4a01cc00902b21df4938803901ba0f3a1aec3010592046403b835c84b31cdc938804b073e046c12c435d86ba1e8a3a8c1c1038639e23a1cf3d040a3bea33cc2910cf112f62c1859109791d0630083f081c71b0431f80e3256d0f662d683d881c71694071885f0f6d1cf609880b2866701541998056883f17f42db83bb083e0fd239cc3c10c5209da1d1c3c300120e8c1f384a109de25ec1ce44418ad21102064d29d0191128e39e8068889f128c3524389889e0e22397c54309391bc637882bb107903d600a80f50567002473040e581ca0aca35dc5bd06111a561a7835902210c761f6835d022103d607a80091d65095615280fc81eb002400d8e2301ea008c34a80091d3e095475c83c11d923b2c2de822706123aac2ca8ebe84ab169c21081d10b6617b42f482290f5e031476540f58e56006c00f80230d2a095400482eb0d76390c07a80b5023604c4728814b05e604043b3879f1d9207ac0f6848903fe08d4210831c81eb0a8c00d8023093203d405886b70b4e10840e885b301320154341821f0452092c0dd80ab04be24b455746bb85d6172c0f2885710c202cc1ea81311ca23a7c72186bb1d72052c1bb83c125560c0c1798a408d2b00240078e0684ab002400782551c0d0ede2de81cf057206ea12ac72b0012095434a8217100205544238a5303f210842d0859f0c064bb4547819f058606f4169802306aa006c41e8ea31c4a3b1475d8ec108660eda34ac0091cfd0c762de84ab0d2a1aec0e781ba84ab002412a82171cfd095600484210e56095473c82350046006c0d78e731c26022c0cb83c11cf60a8c18e84371cfa093c12f80fc886f10cc37342559002094c12a834b027603f40d784368287085c301814303f118de2f986368287021c053837300e209fc1a5809d0b16050a31bc5a9143a104c1148839089a0f5c31b472b8012004c71947278e4e004c00780091bdd1c9e3938e2b00063b92393c00b000a37ea38bc7171d1200147f647178026002471845258a4a4852368c5912641156e041855b0e210b2e25a82ca86731b4419c849285a70c94169455f8abe11b40904709842223ac07e46f989ce1ada0c1c27d070e0de430181828deb169c98246d589c61e4a35ec4e30d811a9e1ba838104c912ce2da84b28d33122c24484f909560482130c49904c11a262b488bc828f04640898329028d09d6491843304e91a1e2028832806f00dc0d3468385720aec12546518dd217ec09488df0d0625aa2bcc0870af20b22327c4b90f8d19160898441022d18ee3358453041518ce24789ae8c5f13bc93a4629894225fc1ce461d89de25620b6c48909de05b22ccd23b0b52442a28fc1fb03f20bec17a851e85530e041c382a885430f0c0e082a08b2b0ffc3a0458f838603022c3c7e3061e15ee1d28245073515be28b88c08a9f0f041e48e968a4b48647a1847b23b91436289850d0919147e12480fc8a3b147482984b723a9147625a84b9208105060a080b486870d0c05a450d8b3e144c140848a8a03))) (q (q (ReplayFast.packedGroup 6 0x42bc320909c8d6342b4356d0b3213e1a9e21583488d2305b483a90970042005485881c30d5e404a0b6d0a90b86429c83a816d0d22083485386b5212d1a7e157869989724ada348d309256a1a4434c83ff2116081485c886921451a461c99309256a1a420b6d0a7217641d434f86a7212e05b485346a78b86083234fc021072641d498492b50d3e425c0b6c01502d91a7e84990b32022421c00a86fe8d23424c84f90b3210e00543484699a1024254846823b08561ab4324879a8d2310ac11d87110c93234432440918cea10ac11d80908cff07fc1d7c38d0d220eba32ec3ff008d0e8e21683a28ca310042ea4641840a21a2186c43304860c3231dc37f25c518be1e183908c43123c32e428b862e0a2c3a5454b8f7e243a1e4c3c90a951656928842b0f2115ae1e0859482db0ffc0b644e38b6a1ba436084e30c711516215823b0989056e1fb8ab90a890196032815a8a930f0429a452d856e414a1b6c36d023113fe101800d1305139e101867e89c313bc94d428189160a0424644c5878e499432044c1a3160bcc85b4061885a018225fc5bb0d3e096c2464337866e1522257c6990a0a122a21fc43f10a5111e2238243047e4442223cf7d04763e1a1cfc51307e6496c1cf41dd8b060772222c5390a7e121a168c47905a1102e20590a4883f16ec3b9856a881f2264363440b85e645aa203c6751e5d0e7e223839e87db414475580df20010f6e301881f0ace1b0a195c32b0ace24f21cdc08f07350ec606f84c485d303242fb885f07620fd2153c2e90bee0a9c1fa42e98bee103c205852d05d10ec621d8128873712d42b343958cda12e4247862f09190b163fa83ec82db12d40b684c281cf039c1ca420f8a26083a156c00f001237c213dc78f0c8109e67a880051c29099600780091bd902d620284070735023e05a808f2441082e32088250f1907762c0855d07b60eea0bbc00911c221b208ec207086902d605a84450b6e26c455885050906107a05ac08f088a16dc2fe811d0b0605dc3d280b507e905de22285fd08ea0fd208ec11d091504a62828810823b141427c811c8193103c064411d824212a424440c98816048205ac4770c75023e22285fd003a14c405a8021044e1d241fa84ef0a1613fc13c8121011e04a481b80c9143a3c847f6908f023a3e42094c2270042416404784450e9213bc11380b50a6200740948e1b1c9a3ac4718811d143a3802094c0b50e56023c2db84450e9213fc2858021044e17f41fa827902420fec2778531003a032450e81770416077440686210251082e358900483bb3ec47a1811d215103260ee921a811f16dc222874909fe142c01082270bfa0fd413c812107f602d430381dd011e12841dd83bd0e2e24cc8d9408f888a17f41fa874909fe142c010822704f2048430381dd011e14c400e8eb521563ec4064905a83bb16dc32886e9095e0772047c607088a1d2427f850b0042089c2fe83f504f2048405a85b7011e082c1dd84af2011082e0c385b7058a16ac2d1408f888a1d2427f85fd07ea181c01082270a1609e42118121004602d429885b7003a082c1d882c509ce1b0404784c107ae19aa047c8df0dde09943358fcf0286023c35383728417111429880b50bfa0fd401082270e92142c13c860709fe108c2db83bb041613841328121095e3f3c2d387fc84cb25ac2ba838106e5082e222874909fe142c01082270bfa0fd413c8121095e008c05a85310b6e0074335820b0dde03647e789f10d4e09ec13242798b6e164423b8475025212fc1dd40b5888a02d438e41cb801e202a0d6c1ad001a000c72c41ad9df2001c6fd40b5888a1d3c50e87f10e9e09e425784450a6206b42db802103960ab405a811b003a1d2411391b3044e13bc4398fb12156040c82d487380123ad23f8c4450b6e1d3c3a482790b02089c1dd82c50ca2487a3c6c1c50b991d3e2db8445035a00840e58531055a1d2427f814083970b8c0e5474b83820302347c78d1da21fc47b641ad888a16dc347837f055a02dc0d6802125b11c762fe83f4855b16dc22289b10bfa0ab2347c4450b6e17f434789b1055b089c15646938a6e1272347c4450a6217f405b80b9035a09e40a28acb0a8e0fc20bbc5a502ed166e14e859a8cff08ec92b8b44839b07340e780fc8c2b0ffc30946098e96250432d45e38fc60c3c2f183a68afb02c444d418d831a3d242ce859f14123c9400a8efc831b3c94106857d0c120634783872100021f940ac801f00463bb479a8e0704ee0f040e3874e889f1284227418d8e3e070c3c18291031918262be820d0c123c1c38e8a568c1b0f2401c46098c12008c79a4609841a3d0c3048f41078214d400d8eda8c13089c7a745e3894225fc1c8457d9e9216742cf8a091df9124614881a8882f10cc458868e86e3090c1b886568623038c374812909560c4433f8156847b1c843fa83e71282239a106c6090922005411e85e30efa1a4c3068417085a1c843fa88e7094208342be460d80460084439860d10ea185243bca611302251202dc08100b51df6439877d003a105a43ac6090382124400a86ae8efb182424880150e4212441e18609002a1f943ed8317073a128424784890af915ee15b874a847b21cc11e857b0c1908f64398609047a1a5c24880150b3e0004388877d24a608da438c7830f1e08da11ec873047a1a4c3048491002a) (ReplayFast.packedGroup 6 0x1c8440b87db095b12844bf862e806f0dbc01b43ed8a9218c41f642cf8e3e1e0c167858f1f690fb61f685af07263eda230c2011f4900de01b8e2287db3eec2338fb887373d443188f5686df001c29543459c32010c70a86311c3d00de01b82df800e005474741fb84ce1e92063d1d10042413a01dc1fb1d2900de1a2803b0e22494c39a87210fca080406381c1006e06a435782af0cfe40d41f686992359031e100867f1d5500ee1a28201018e14ac388925305be1b241b784610c0600ec1cd44619cf210f40108e3886df1c449298e9903861b3c21e81a91d3a38f434f8ea085bf1c449298ea51d2a10f40fdc0211c7d031e0638345040206842e182df0c820dbc3648461008616c401084ad26120104213829903fe083431891c703f64702256d1890c62455a230c6410b8616b41c983990fe24c221ccc7150f3a1c84256916286df080416f86410342474c010836f0082109c14c81ff240e07ec906436f84021dca16fc58d1d561b2416f80430b6200841cc930906de118425a86c10d66176c1c487a488c33b043188e9086df1c843fa86bd098613bc3dc8ec285bf3a143188e9b08ce0e4c2d787fc83f7180c25a86c1256e0b7c051836f03f50e6673886311cf5031e1cc80c7068a19fc230852b838205b2230c71124a60e6c21e884f1c5a0084713439b9d323aec01084b50cf612242718eb68733031c100852b0e220e6c3c887f703821f0438285850e3e11841cc452b8e221c7c92987830fee07042958ff91ffe008421e8fc88fef3a944278e2e818f0d1410080c70cfe1c4492987350e421f948d580371d550c3652a830d0f1e12843f9848d09de1ee21f6ce870c8246a2063c5c3068a080406383ed0fee0314165820d0c62471a3fbc0210b62010c22c86bd8d7a18c481e837123851af6408837124690fb61f684670e52010474286311d350fb639087f50ffa1fdc25084b90af638f43209046818f1c6494e91d300421af4165905302960adc1f680c68d7b16c422c8ead0c824822165c4b505961af42444459896a130c16584890b2211644d848119c82190483147fd9d4219048f747f7891a13bc3dc91ec8f8717ec37485b50f8612ca33dc67b0fed0dc621883708cf71c4492987210fea195c3dc867b09de130a3fbc71124a61b3c32b905e8fe346743dfc63104191ec6827843d23f91e46900884f20051dce8ba886720a11b1621683488cff10b411e431186224b32256c2c5095a452a1a2c71d0689192637485fb063614ee362853b0db515be345805689af06f433f446188c247f21cdc6410d9e3a921ccd1730c9247f21a2cfaf068a08de3018236868b1b248bf425984b20002100c227073643ca0dfc0030ff50146331856f00a2021a0bec4d70866081411d84d707321c843e087110d9e1d741008345107606fc9468acf02fa01aa3a7d083011e42220a6c5af02991d2e00c886e8e7f0adc3ae439984721cfa0eac6630592021c0ea83988b0f16ec406444b8786161a1cdc2270736180438e91b11d660f0c21fc33b048a238a1c1c60107060fd41fc850b03a50e0e225843f03a60e0a3a4c1df1f551c7600a80071d111c5e7f0884f22f1029639080a48b9f1f8c43841e783ce173a363c01507a11ac600687110e6a07041e184270f620cea356c1c11d711a9e0ef91508d230f0c2c388708adb0c5c2b6862e806f00540e08409078600da2c2c5b50b090966600829904b11a2e3fb81f88b5b16bc2d691ee8cf7410c3678f5c8c93070c3e040c98f8e0cac25884a901910e6e1cd822723ba00747d786411d6508de38f87830f1e08dc759432b89921f1c2888601098612c41954641800e070433d439b844e4774047921c86570cac2a086cb07361b0a315c25d11850246853809120ea18ac85d85bb0b6a1a9c84b462ba16202442d790ba8bc30f0c31544718c061ba412b80ff096611c43454597840a165a048c09121510fae21583ea8123024485e4549885608f2048d0bb212e024483a8641214e17840118015003618c42a445e1804642c485183c1002a1782315c3a50c561f8424783b91232122a2f0c81712661c8447184a10fea0f7c07185e08c83429c0489075002a170c01186410f2e006c10683ff214621dc7b44641a14e0e4c00a90b521160eae1d582c48bdf10ac92885e392820f9a2f0d0a3249242e22c6c4fb12851526856909f0a923d9a1b7c36f25c50246048907c8b0b494c92e86e90bf606a40d382af046a4adc2c28670853f0a7c0fd44918ac218e2048c0912179119639085e0875708143c287230b1a497a0eec4b509860c5424481dd137d0cf611d842b0c91024604890a883bf070c0b640918122425a0b6c71f24d21e3c2484091a14e42ec0b690750d220244320833d0dd200542cf86b1038611941ff85e30756282c3c3842503bd178e3578395201d11960e1909f0782178c3c1878f0922163a19ec0150b3e17bc35886ad067a0f042f18464867b0ffc0e18015214219d419e81ff1c9607e411a83c88d631ad48564641a14e024435886e901c612ac188861f096608d48588641150d187e2cf861f08e2055c36146b1a14e42c4353d0b90d4e428a320c0150f1e1f8c18787392145024698492b50b4617d42f79093211a424484a8091210117be00a86b107fe19040e186c7040a17bc19e83c10cea4282363d083211210ac5054641a10a)) (q (ReplayFast.packedGroup 6 0xcbc2be427d84fa0cd201bc187006d0dae1bb86f086bb00243ab43458046451a19ed11d156e3dea19cc135092d0c7e09084fd090e0c5e2a1864485e3160c18f41398afe04e427e864485af498c1f1413da1e600de16f81df027a00dc16b813d03be1ab435742d78032417214bc955052d0a6e3c78829041508de390883b0fca10ac23292512536238c231854d09e2131c25287030dfa191a0d1c5af067904f609e80370402068c4bb89af0942123c11b801905360b5c0e080070ada1abc81d42d79d1e26bc24789770942005416b86af12d2205c2a481bd1d7e0ef41c68ec285af0064721429b8032007474f800703821abc8244237803a12848e98eab0ada46aa0d1c0371d66001c0e086af003241620b6c42b0476231a09ec2df027a05b4301871f10e23a3a0b6c13d03460a6c1008091040246ac2a4871f0f4208dc0b686550a5639c20b6c16d22a508de23391c0827b068c14d8201006e08dc16b8603027a170c2a486310efa03143b68ec485af180c755813d90e204f418784ac846f068c14d8201012208dc2a486310b5a05b473e84671cf508de0d1829b040202442d6871f1cea1e8432c86551d4e17d42d284670eda48220d1c237040202448bf816d8e3e1ef43d087c902da10d40d18189052d0b3e39087db1802135c934429b8536007401b429b8a563a7a145c6c30ace1b2a12cc2c523d1082639087f508021fe44c28944827b173c18b412b814e1d4c40340378082001c00a8201006e02440d683d102fa3a22043cea1259a3a72020c0871f2a01041048201006e02440438fa5025604f43a4817d059d04f61f68fae82573b6c2cd87210e3e00043fa87db0f061cdc0954041810e01041b5816c8083080401b8091010e3e9409e804104b205f47cc80211ec20e2c70d4041853a01047ce83451c3509667aa8f5300860e6a09ec209040200dc04880871f4a079412c8f9d0b620e4c347867907de070414580a1027a387a145ced7009a3b7212cc209040200dc048808703ca09642d883930d1e13d47aa804d1eb5096676a859b1ea508260438201006e02447c5809b1f5d030618086610591021e2498201006e0244060820904b20a2c18082c9010e026c0ff829b09ea3fb214dc7e90f9613bc28782d7004213a494d428b840200dc048820904b245648a78977096a128453082f084b3453404d91a28413080401b809101820964104828b010e2a0c2bc809b03fe484c1ff871f180224cc4a2882f053a0a6c26683390c290a2e14580a1053a213c38b804112ee0efc2508a6122c10a2e38f878f0f060d7414c828b0262240c247894507f601640ff875124e50a2e25b843d1fc508261048579013647da104c28b041109660608201006e024412c8391040200dc048808703fe026c0608a830e42300421387db05320a748038903091e498475843918e421f941c8829d00820efc1d78398877f39dc0268e808733457c8b485af07260e621c8c7210fca0d741c883af8ed612844bb917e87230a6439087db0e3e1e0c2e185710262240c39e848f24c224041c8869707f60ef402c81ff24e606f48b385b100420bac2f6435d8e421f94600804103fe0d747ea876b094225dc7f08a9507f60efc4a2435d86ba2a541fd8945091e26bc73b435d9fc23fa40268fdc84b3080401b809106ba0964145c29d22da25dc2508e7505164574026917686bb030410080370122082412cc09b23f108267ef916d02fb04c428a897701e61fa406b84408183124c12c80c1109e1c7c3c1829d040200dc048820906ba497c0be81ff010e0f821aec5d122a1082612c829d040200dc04882090ba20f82104c25901821c843f2871f0f060a741008037012205f410482f10ed612844bb91b084130a742d88c01072607fc104808722a50bc68a5809b233105f6200925f128a07fc2478087135e45fa060c259053a080401b809106ba1f3c390871f1e3e1f6c3c1858f24be030422b8f3b03fe1d0c0de818d0bea0ebc1788f3f02fa3caa1aec29d0a461c7c1ae87830be245342bc91a48be3163c92f86d322dd148e1f0809b1e710d7614e835d0ba245321aec71f0f06170c14e925f03fe082404391710be20d748bb425984b2124e11c8179052a1d6212cc201006e024412c83e1010e07fc164823501361c9470043e19e163c3c1f081df1e250f867888631031a3c5406280431e2e1524786409b8602145404d897684b3124c100803701221a3409e83e1010e19ec0ff8e8f080209621f0c201006e024434683e10d4e1c7c3c787210fb6080404884010c1e251424789af077e45e48af843d004240b21f0c3e10a46454a09ec0010e6e1c8441884030412184c09e804a8a4717d42d2876d22b10f86100803701221a3439087db0802183c4a2848f135e1a641dfcd3d099a1c843fa842d14c20efc1f0854d0a4613dc6a092a48d33080401b80910802251424789af04b208248af804322f51a368ba867b1d55124e7738201006e02443e784931c6512de34c84b689271c7c000878302b2200c33d8fdb0d621ed42498fe28cf7021c0ff8426892719ec7ee412b840610043fc925f009624043078523053604ac266868d09251a667ed86c51fc512de7ee8fe11f8a12dc4bb467b8b620e4c7f246618fd21f2c28782d689c310c427045db8bf61ba4330864886bb17d43b6409b81360d722d6c3c3000e) (q (ReplayFast.packedGroup 6 0xbb408d8715257e010c453872d073208d441680548087089c026809100be008413c8289098613bc081811b0cb612d4244806700860ab417990cc80cf1c5495f871f0f1e052c010805f04ca111c3ec8067084a02043d2919700a90d5e011810d044e017c877804122690ab61448041226244441b3912e85133df40208f7084f34064020902684cb44c43d890ea821b017c1138023021a00dc86a81db80123972086d0c5002a445a051c2890695027e0028e8a813b1cac1ab405f813e02741c48021009a017c011831704ca0ab408680a30006002477783711e45028e0ed83711d85027e04f805f0e5602741c48021009a09fc1e88279063e0b6c01180a306e20d5e7f880051d19027e1ee809d07120084026805f0046130c277850707360c5c04f903b0012390a04fc357013e0d6c1f483e100123e4c7c187011ec90fa630182170add027e1f483ed1ca2002404f909487db41ec0048e4687d30fa41b88ec3001247021f4c14b07d20024014911d0862128c3dc43e9829639b42188763082a1c6c11a8e6505da211a1abc3dd06ae0244057803706e20f8a18bc0230b76008412d831687c743640048e5e87c338847088e0d0e02384a1c4d1c700be0024764409d80be027418a431f8e5639240028fca862b1cac74980051fed09fe3958e3b000a3f1a0eec72b1ce200147ed40a38e56399c0028fd2813b0e241ee92430b76008425a84890046130c24d831f03ba0c544df85a70f4a160c2b084bf0d521794051819d013a02c413f80550116106213fc27f00bd0c7e921805f063e09fa1e8c6c712a10e261c491c8877f437c1d7c0071d250c7e25a84890932130c01083dd0262142418f839b09d6015423e87a4873712d424484990b760b041cc438980be00540048e62821b043473380031e0902be48680ae84cb099476980031c290d6e70880091ef50d5e1ab8e0f002a38521abc00700123dba156c2ad1dd6000c71d427f84fe3a4c0078e0a84ff000c0048f2883b739240078df2821b002400780f51bed02be4ae90c080bf076c08687210b76017c18480af1f6e0b147ca42678f1e1e843a241db815e3f02086cfbf015f09fc2dd84b5015e076c02f810d04fe0d5c16d85bb00420c24831863104cd0d5e13f84b50b7602bc0ed835b015e1c7c3c7805f021a0d5c13f435b86b6043413f85bb00be0b6c25a80af07ba180c261848908b2126437d8639046a1afc0fe435b821a09fc02f8935015e1c7c3c7835785b616ec18481a1056e1bec48b87b70c62461a16dc5fb0eee0c5a13fc27f004241b213fc27f015e1c7c3c7865724790a0e0ce8283033d09fe02f85b707d20e6a133c021207104361ad8267021a02bc02f85bb04fe0adc3ae91c484ff1c7c3c782b70eba18c413f8a77122e463213fc2b70eba48da133c10d017a0b6c057410d821a47220fdc19d1082067a086c5b700be490c1f480af056e18c40868759231504362db83e9096a0f7496285ff0b4e077426184890732123c4a28401031a27c410b810c80db0a8c387405f815e07ec01b8f75015e017c0fd803704ce16ec25a802100da40740edc7210862090c3ae883b087101b61ee804d012200dc0a58715257e01b40ed90d880db10c403641db87ba0134048871f0f1e00dc15b837103b6010c87b890f1cbd099e057805f03f600dc1339021220a138492d4267815e017c0fd80370e7e44120edc6310eba43f202fc1fb0b6e0084057803703b64ad40d08f7700be0c5a0edc0af04ce07ec01b83170042408401b83dd03b60adc37d871f04721e3c867890f1cad076e04d809104fe1234277865b05da076c3964317896a0b2a13fc4a10af5099e0fd80af006e436c0fd8043015e008401b8357015e07ec01083dd04ce128425484b10af602444d7851504fe0c5c24f427f808617ec2db858d02fa0e24090841d079a1a04240866b04fe025a1cdd1c70c6248e21abc63120350b6e838873f248107ee0fd85bb248507ee01081fb015e0d5c83741fba4860b6c2d2863f015e05347e0802120de0adc38f875d03f61e846c8918e85b70b6c1adc02120dd0b5e1ff82d685b70b6c05783578d5e442c0e1922e85b702bc15b924305b602bc7e0875d238218c491942db815e02f40d0825b80be168c25a84c3091214dc12d87a90712193435985e684b7130c25a848900be4b143d283cd04b612fc35485df01460d5c16341fb8e421f6c25a84c3091213bc2478537253610943d289b1077a0f341ce81210a1211a202fc4b50986122429b81fb0f520e2435986d500be0d6c32982da83f7130c25a84890a6e07ea1ccc445083211d423683ba8407080c41b434584aa067a057c023015d0b563e88403022a018c4b040afa28a451c16a80af223d0b2e2718488815f1c843ed85bb06120b2c318913b096a25fc0578e6a85ab43248a2911f096a130c24484ef091e4a6c39084250fb60b543d242cb80460b2a19ec6b5223d0b2e1a282cb00860e6426184ef0e420cf4162913e85970d142d885fb256a0e6c25a86e905961b04244849b0932175c1c4866687370d140218399a24218c48a042678b624ad424684ef09f64a6c21282670775032604780c88723023c20f43398b120ce205ac00f01690dae2de836a863b0ddc18e42798e5609e20c0c381030101962ac8064871f181c0c641ad871e06b21c6c00910d90e2e2d3855e866b) (ReplayFast.packedGroup 6 0x43cc86d8243056615220edc60503b508de215823711c61c8435786fb2536239c26383c51076172412084f309e2186a0edc513120e2ae43e9845a82db0ffc217413d827a431a086c5890b021462057c0af21e643641f187931cbd02be868816d015e0e840ed83dd04de43cc7ba810d05d209a411f842b05aa0ab42468b290942105c474859505de0ff42a886e3102a13da086c23f05aa123425084170ed6165417687e10dba1b344af810c85d3076c87990db01ea1522156c2d505e60ab216ac3dd09de145443282f3012105b616a81da815f076c879801907ba006c16a8549108a02bc15b870102da25e404842d5a1b60d7473142b1801e1522145c5f5091a122c14585410681076e87982b105aa076c3c98e5c85ab0ac4879831905a90ab6156848c85ab0b5415890f305d2089c18b42e98a26089c17442d5a1e60cac113801b05a90cae87982270562144c174ce6307861234174848a863300241138e62862f41e413c8f78861725dc4d782e98942188216dc5130262044c06b88bc85ab432c3729078856343cc86a822721bd0ab62508416854f2a5442c87e8853f12e424642838f3a07b2132c5b30725096e968806a848743b48798227221508260058208835708ec0d542099afa0452094c129093212ba0bbc4a102ed07ee21988e282f3000c0e283c70e42238c3bd882b0c861e320bbc3c7102d01a6984922e80b70fec38a8765257e052c32d810107be046c02d806882e30bd40fa4153805a008c031412d805a3aca08fc29502f104362fa90d6816702dc39780b281c31c8438f80010fea1e8439b82d4819300b489c40c7805a3d0a05ec02120ad018e910813d2271017e90f802d803a00b2026c177121d010e01b91088083047c22983d88077003c104402d804200b401d805f009a01047b5803b00be0134016808f1f7a00b401d805f009a008c7b1803b009a0d6c3b04041818e00ec30280410a260e7c286890715721c3422186450a8e0494211402d807600b41ad8021008600ec047924100c6008c021914920e20adc3ae80091d99018e02191ca805b010c031802d0042031c80a402d8046018c02180f7005a02f406485bb004203dc25a81710076023c13483a120620bcc814823924aa1f245878a27055e0ac4009800902a61a94253880f06320384175891a81930084021806320e102f603180430615018e021803b017a031c011806321360e84064907f021a1bea031c0bd018e017c2dd84b502e200ec0478043004609a40168041029607ec261848909f2141424783910f4a26c409682e902520fd41e6847d0b3e018c260857706fa0ccc02a80b10c720a0c1bb86f680c7289c5228063111d07ee134802d0f6e11a4513417182e24aac1ac86a8821b090c11c874e8193002472940c7807622f401d850d073e144c02084a909620a9c0e9864509160cd40fd405f8086490a026c4b50f8d010e01d8043101a14443e380c9076a1d02021c03b011e01042d4832a807700ec02f8fa700423d7c25a80411f1e010c01184891efa123c15b8e190a963e8449a8fa88087017c01d8f87008600ec02f8fa700423d7c02082db009a3e8c853870100463df201dc03b018d041e3e490a6807702f4086803b020e017c90880230b62096a086c10d018f00ec063410d80be008c01d91af1d5e002408640c780be0d9a01dc041020e169c2d8805f0742008498492b504ca0a7c063803b206a40ac12180090f9214744bb90a6853f099402081070b4e16c495a930900be0a7c02690a7055a0c5a1ccc0090e650ab615b83bb0f1e1d5475487011ce90a7e02f920c84cb041c2d880410b4e4c2495a802300be39a488b91112262002413c90a7009a44d2083c05f020e0d9c02f8399020e490c25a8489091e46bc15b8264820f010402f8107055a041c02f83e8820f017c02083e100be041c05e839903420fb430185bb096a130c2448459093218e437686bf053e1cb21f6d1ad241214b43ae80091d59041e020805f020e0fb4156c2db05590fb602f810707d30e6402082ad0b760c24010904d209e40d48258243079238fa083c04100be041c1f0c2db2419041e1cc82b7020d0c5e8d487012299041e02f839907761e3c3b4920d096a01342618489214e13bc247810705e60c5a1ddc9d3122e45ca1cdc2a301f90e6602f8023222e44b489a84b50912123c1d68e68871318cc8534371a1be003c78043678042415218bd14d1cea152c8b742659d5e152c90140418082023c02f826521e2017c020808f04ca0c5c87742658082099401b808f00850996020808f00be008c89b831704c90ab601090528083008c02082ad220e3de486f90cb06ce008481143678cae1e3c3aa8e62855b010491f8041055a3f021adc5bb096a130c38584890a0a2b241dd89b102590ab60118041055a0d6c01090290c8239121adc0150e22494c32b914686af071c30642ada2460ab4185c021207d0ab615b83bf0eb90a2637c85e884f30bcc0d8410da26e1cfc905404380be483a020c0410a22180426487c7098612c4145830b019210ec1f8404180be010c144802304f2017c08682890e3e1e3c156804122650ab6862865721d509e601082788513176478f800d21a9099601b9134821b11847be4067a03200dc8134043844e017c086802305120d5c2dd84b50986008402684ef04f2024432d81030296))))) (q (q (q (ReplayFast.packedGroup 6 0x78e2bf82f0806b4a0401a413d8f5a146c40f406783c6019c006813c83c7019c87a40e38812020c12d4067828e442c11390db2216090488492cd00ce038c14985aa81c74b34303861880cf442c1209109259a019c21680e3039213bc94d800f04824b340e484ef0c4e128477e81e3014e0bf432440e3885a442c1209109259a019c04d86e9005a0c4407186d10c3e128425c823d096623a41cb88090aad019e03390d083db1b7c49941d3a52e0752033c02d00ce09048724067805a003403381d32186434c87181ed0402438431880091cb507b601690e703a7003488480672216074c0f690d521920acc24941eda212019c86490db047243fc1ff865d11d21fb4250925324da4ada0e9d2cd0a220722033c02d21ca442431f85f30b6a442c07186e90622128425c84ab084a187c1d486690fc208d43ce81d303da080446382b700cd07b611390c483a7189c3eb81ec82e73cc40c68a8080b707fc02d40bfa0ce119c83040278ac605ca006c00d004e3dd2006c0272216003401381d3049a0a0412480f50482099496f80bf012214540e49108817f090413292df0e421c643fa8767053a007c0e484ef017e17ec80c865b107e0bb486685db04ae07da14ec2930c624402149c5c30c2d072637481c909150a0611381d2849b003401381d3044e092407a824125be1c8407d81d50c6243a2124c02721b5080e39081d58fb61f9439c41d3804e43ca078c40301e106b6300824d07ee0fe422481d281f71c843ed820d078202963148816807f10b43e84027807e005401380a5035a1b1c0be83be814b1c7401fc03f014a009c07d800c83930c4c2a0886281f7388c7e0830b1f2900fe006803f0cfe029201fc00d014a00fc75585ad235502967d7800d014a00fe013800d01f600fa0e3c227239103ee11387211d961f6c8e4851312ae18ba01fcfaf2442009c33183fb001a03ec0e3803f0cee46f419d8ebe807f3acc01f833b1e49071e006802701f6198c1fd85310a2e071c10287211802260c3ed829d05da1fa47f98833068d071e303860115720e840ad84230afe04a622d8313243d03ee33183fb038e03ec33b81d51cfe0cec8ab40fb81f604a48c441c78c0e03ec8bf81298cc6104428b8601014e0c040e440fb8cc60fec0ea8e7f1e32192c8c4408d82520a0201cc42d07860b5a013c2df00723da401c8027001a080c7c582f30e421c547d28e2310561e7432a84ff1f6e02347da82651f8102361e381c70ff603ec04685cc840700e40068faf1f2a388c19d83fb02123f0201cc00d0072080c124867f0b5a3aaa124c67f2355080e0068039014b0cb429a91f88073029401c800d212e394419d83fb021242f2052c039001a092405285ad0e3e1e8432a82790f0647042dc91c9237a14441c9880d02f646dc101838e814b3a3c38f87a10caa09e476185fd014a08349618ec88493003401c80271cfe16b48ab41b78b72148201cd0a9001a009c00f82491d6609e438f87a10caa46c490e9219007206da124ce77229e40b41e1833b029607ec1fd917d0bfa0fdc1fa84ef084a040c2ad811b0ffe3c4201cc3c3053a000480380390312136a0dbc1b7059e48520c5c5bd1019009e16f8027001a062c7ca87991c45062e7d78027804e0d6c0c54027804e00340c582490e421f6c3fa87e5003e0aa42ff8257068207f417682910c1219fc8284249803e089c124834105260a44304906e8493089c91f418b804e1c7c3c1921d02aa07fc15e82570b72062c910921f037a1ba40dd82490f3d009e006802721520d6e1b390bc804f10cc00f87210fca0d6c1cf84cb09421c843f28433091a0e442778549004e41421cfc227072347242048eca86b70cb40fd434198360552199c22721790cb675983c323610aa690391c107463b0a09ccebd078646e2006c00d027247d2134c1130d121912117c22f065a18ea0aec38705524b8a09cc02d001a4882034c20d00d100360a990e502a63e74006839104d2054c0ae8139077609948f4415d801a0e440a9815d066647740be839e8667024419985fb0b7247748ce92df002a47cc18886e9003e1094368861f0cd2253c82443338b564b7a0aec00d0722054c134815d027302448ee817d12ee26bc1a0801f027105761da8e9e801b0e440a9826902ba3cb4795800d071e03441ad400d9e3a00341d58f3082bb0e440a9815d04ca0cca0aec15302ba09a2199c33323a60f3620191e88723054c1c843c59206139439e400d802a003478e43bb8caa3a7c48f87a082bb478c74f8f35038e247c0ae43b5800e09e48f643339e6a3a7c32591e884d309a41999167005a45fa199c02306650e7e3948e9f036e478a199c3330723089c8ee4333a33a0ccc7fe91dd23a60a741e881a11d3e06dc318820d26121e5c3ca433386660df601191dc86cf026c113809086670ccc016822723a50d5e016904886670ccc2de8367005a452c73980150c6200048b1835704ca45821b3c02d2612467401680150d6a000410683571d3d0d6e0168f3686b300540068f28866b1c7c2cb4333805a47ca185c3c306150cae1ff83ea864b10ac3e8431988020cea18bc3ff06750ba650c921e85ab1f6c23d4133860a0c9431d40df81be04cc497415d8f060572144c2890bd50ab61e083c31d4909a68798147805a439203ec07d028d076e01681da848714f428c4241a206) (ReplayFast.packedGroup 6 0x1fbc3f44057854a05a2026c22901de17cc33e871280570134113804d0056167405a921f026e029c10b881900ae00641c1818f054615a40cb84d10da9015e05a804d026e085c40c82350056167c4f882ed0b26068402b808f004209b40c0829900ba416202bc02b009a02d409b8217103208d42cf89f105da164c2d4921f04220a1c2d3859d0342036c345826d00ae0e1c0c0840d0532116c95e86bf107a0abc9484137805646c42d385a91d663d0c90c80bb242902d601585a70b5202d2078c7ab25c502d68bf8eb32362002405a80f123b902d690f91b1242a07140a08137243902160fb9190809b013401585a70b52061c034802d0db2474c8ce91e907fe1ae474f4069a43246c48fc921507fe1ae4759404d8056169c2d4859f0342013405a81d90416085c0fc8235047201a41e08237010a094491c40858b3e085c0fc89f10b4e16a42ce808504c2097491983171d8509861d08024846f10ac37384c51d7d01a601585a70b3a08dc0344239816a00ac2d385a9009a0764105859f042e07e411a83a10342483411c8261240d08e62d391ff0b5248141e48eaa84170b3415341d9805616a42d3804d016a0e842cf81a12356471c8db81791e4a085c0fc81d904c247020ecc21703f208d421584c51d1d05e62d391b70b3e16740bc91c1037e3a3a0bcc1791d1d02d601585a90b4e02d40ec920d2472094491641d9816a00ac2d485a7009a07640fb820b05060a347618ebf039208e41654283a44608de1ff833b1d71082e215823b06ba3ae41e083a511da1f8414a828283ef16a43e6816d231a04dc0e28e7e83b347fc8ba81d9240e04dc0e28eaa81db003c01d81f723fd02d601585a90b4e01342cf859d22ae46ac8e391b7016a47040e482cb09de12841058e8e816b1514747404da43246c48fc921507fe15ac7d7801920b23acc15b804c805700ac11380b50f4e00ac01680ed23a606b68ce803b1e6903b605a87a7005608dc0c181ad0f4e4b3449a8f4b01da489a11bc0b50f4e00ac11b920d1e9a0ac48e34237816a1e9c0158935054e08dc166c03b1e8e0a3470342378f4e00ac04d8d691ada425c79291b7046e000e0018e8e854f46ac7a080ed23fd068e00485e0816b02d4015802d03460a4e8f692cd23e5068e01580b50306068c91e80c5245a3b24146c009040509461ff86b91d91068e01580b50306068c966920704a20fec1ff92330bea08a43b69311051a015a128c33b1d85068e0d181ada41a00ec7a641a3a59a481c01d8f4a8307471c96691c0816b00ac01680b5241a47cc0d69190816b00ac05a802d054e00ac14985f50eda02d40c1808b037a09448c181a3003240bc73f81d3856e074a0c1c183035a3d048ff800f059a0752149c02b016a00b414982a7a2ce0e6474f4293805602d40b68251835a076611d8eab020f0a4c0048106834745d41868f8a82db45d48c48e7f085605b20c1d17500763c6205ac02d233a455c0d691aa8057075c0d1802b034204943d38601243e46c47a192190b0e1db40c192150a9e067c33a81ff0169068e0d181d7a43e4b3490e41a38056068c90f858723b9068e1d0802b0c02487c8d8917f0eda48540a082f11e8605ee0bd8a1d00e620e20a0d1b1047648641e48eb280bf017c8ef402b8056487c8ee85bb261245fc8d88eb3001203c624982de805703c48d8802b0f4e45fc90f91f9242a0f040a0921d026e06f40ce819b01160a8c10f81d905a6079a0a0c26708562a9a078d21f00561e9c8bf91f901e2075c90e40f1834600cc215879b0fda0fec32c83e7215213bc153402b805601b68d88f4323f2194490a402b828245fc01584ef243e46c47a191f9001e10043fc849300661fb43fa8faf243a1c8c03682508057487c2d791b11e8647e4007840109263ebc019921d0bf61ba418d806d05da00ac90c897501e100ce019826683a700240e9890e84c3097416584b90049021613084b9053e18e416580848683003c200861d0ff106b613387e30fe617ba076c00f03ed036e10b88190c06164c05381ad002e16040768569054626dc26c8025032e28bc06d432d81fa053c188c1650f95038e21980e285fb4b3473e42778496066a131c60305fa1bb413140898112079a0bdc637143a20e4502817a83cf16d43dd4137878216d43748137055e4adc35084a10d561c1c13b4137835204dc3c384a10fbe079a185c4b30f8615d213ec6e90f8619c436884550aca18e2131c53b0d990956004844a84a3169c0ec858505da06f40cd81ff03d5075e2d392cc80db01b42d382510dde08840cd819f03ae0952128c25109a5076637485fb1296176c0cf402b80da169c1a881d904fa00ac0cd425180da169c131825104420d12178c00f0e65082e47983c70fba1f843f287df07724a5c465820a85bf00747d74145803a051216bc2a304a90b3e11d875e859b1c8c94b87448537087c125814f046305843e542118afe142c3758ab283070a8c108819b03060782108c603042218b4118894a828b3d0c7d78eb30006124a0a0c935243d02e61bf8141028a0b8c05c41bf878e06fc478842505350ace15785b5038a0f1c22788f28553084414ec2fb01f90a4e004830a85030d641b841d9859a01b60ec806c81330264006425b830e0032126c01b0019092629f8422847313bc25083ff07ca49dc13b406780ce3dd20fbc78b03a9)) (q (ReplayFast.packedGroup 6 0x50c806400b800a00ac8038005005603bc015800520023b9c7fe8e3306323fca002c0330056068400286050016085c2c98819009a023c00e826d06f60602026c033000a002c10b86050e1a27c40d085a700be013440c823500f9017e1bf833f04150136302850d044e11aa005c005001600b4019860500be002c016921523623acc0b5802120b1002e01980050c0a002c026805f8eee487a026c5a700660014302802b0eee013410c805f10321d6c113823506a201b4183833f033206f40d3878f12123d32005c033024a002a03ed1dd242a46c403e8eb280db181403681da80fb095413d400b80fa3d0c8ee92152432002c8d883c1101501f6002822700fa47d47a7878b245e0b5491d407d838e0012036c51314f601f4483405f8b4e0512026c033000a18143bb92430c0a1ddc2d38511018a042455c815b04920f6c24240138e6221ac3a6400580260014019802b02864882009c00523f200140268f430066061c8d880131d6610040df404d800a00cc910921f126a01b2009d221243e1b848ee400580660134002802d030e474c8d58013241e1e9c1018616809b00b400291d30066483c9068935054d0016019805f042e05d4042802d005602f430180a703f20dcc03882350102001438a804d257e01ac390842d04b24672002c00500263a3a02fc085005a06b402f802b0e4e061c06180c701b603ec38440db8a9200ec0c140c780021cdc39080330806119406382c502f1031e30180c718c207fc0bf40c380561c9c79280c3058a06342a481d51e9603147a340858066026c04280bd806605d405e91c8810b00cc04d805f81b64722019c05f00660214113917e810b464c02fc02b020e401c083805f010a004c0c384930b8a3ebc00c8eb302d64162083c05f010a00cc2d3802b044e4034009802d23ea03e6101922e810b00cc042802b200e00ac077c227201903b601691f4810b017c0198085044e004c096408580be00cc00992430f121ccc91f4069805a467202fd1b1038e00ce0199175006645fc019802b1fce017c016803322ae3e2c8b380130cfd017e016805f0066464c8ab808522cd017e02f8033005603b4077808b045206f417082ab065e014c0ee8081005a455c8b38e7f078603e415b806881db00cc016919322ae46448b392cd02da4632034c019205d00ce0348033005640048d58fa50026124a034c03323f200cc03480190056061c30b8eab200246ac0b5905080d300b4907920d23a63aac8d58107259a08ec903403381da00cc2d385a900d103b60198eb30056401c9108005025901367db8f95009a3d6205ed23b009b004c3184033805600cc2d485a7009a00b40768721017a1f6c8f491e312ca4672076c72b000a3fca05ec02d047203b431880bc81db471c8e081d3236d01362d4802b1d7e3a3c39586308067017c01581a1009a00cc077808b045217d4184837b05c2258c15585d3066218d2019c04d005a00ac0768ffd01da00ac019900b062e3fca076c02d01da3a7c002871f04ce00b414940ed8066001446e87330fb6060c1e1884b01da48e2019c1d71d7e3a3c1ff803283af3b0c9668ec8809b017c0eb808b01de0b840d0802b06f60784026802d23923b2c8fa835d247d075e01691f523923b2c18b923a83a707143908a150fca20ac15941bf8d7217120d5c6ed107905ee0bd88390116287400e87748283050420d41458bfa25f208fd22b244a18fc918405f823e017c747411f80be00ac08f85a70e4e46c48e48227005a167c2ce91ab1e4a46748db8549037e4702096c71f04ce075a08fc05f22ae00ac393805f239208e40c140eda59a48ca063d0b9259a42ea043d069259a41b202fc05f0b52169c04380c7025a3acc7038e9f1d7e3ae407687c709421402063c05f00561cac063802d028a45fa063c5a70b52061c0638f431e6a0a347a340c7941a1f6c29280bd0d0e10141c686d8817b03ec8f4408780be169c0c392212486074c33685991e9e123c2bb405f8356084402f802b0e5604b47398dfd1d2e3a8404386ff1c7a193c0ec8e9480bf047c016917f023e08440d580c700561cac016805f0b764b3438f87a1005a02f400e82cf0229047e10881ab22ce00ac395811f0e56089c30091df0f121db438f91db23b21e3c413411f83d23cdc966871f023e3cca0f4c02b23ba00ec7fc91d5106a4b3492991d1104e08ec8e6820903d108460d5802b0e5647d40169181092600747d940bd805a0c2490b86ff017907a68e987210fea1fe427781e905e247ba0f4c5af053e0e4c8f386ff208906ae015872b042206ac6fc8e091c164b3411c8e04835708440f4802b03563b2c11b872b0472090c7568ec5080203142ea8eba84874b3476142398e3e047e3c7811e846f1cac73a84011d02119417e41ab844e00ac3958e831c6a3b343c488351d8e494c08fc23b023e06aa108c1e900561cac3c941e983d23acc7a1833b080247e20f4d2211d6618040f4824506750106226804084170e041938552811b09cc04641d3805a47d4837922f03a63b2a06dc03b1e9d00ae06d802b005a47d48e487991d9507de342826f090107a600481e883b310041ca418f885a10c48cd4017802e04da078c0f1103505a61b1811902221bcc12141418b021574248413783fa0aa40fc40b38daa02ca06dc02b244102d61c0837f054a08942a9405d8262) (q (ReplayFast.packedGroup 6 0x17e028813100be01b414d8a9501be048429f853906d20324089406d81d20a8c39e405f801a04c424a86930c89014600681310afe1604287811302c600c624e8494804f009c0068131006201441b4802501820b2454183010fd21f2c2818075093a01542c8841880a300c4013800d0262014410e805f0182078c3228519021a0d9424a405f80a2084c0068025060204ac3f482e30a0602d2028c031004e04c41e78a9501be013420c8a5300e20b42026c5890a7e1252018c04d003e00c2026c027001a04c41b4804d043a00641b28321093901361b48027079e2a5406f853f0832294c00c82d0806300c4013813101d2013418082f501fa031c10981a501be208c04084190a72033c089404d819e1f2a018c2fb0461009e0288025a4420036098800d044e144c02f82db0fd2044c1a9813300f24af2006c13101a6126c24c800d00360064026805300aa00940b382c10062009c02ec005000d00c6006801b000e0034012813101a6126c24c804d00a600c43f4805502ce085c0f98301024211dc01680ab07f607fc00c848f2392442c2378901002a0a643ed830f0e7a0f4c3c0887105d60ad475c40318262034c24d8499001a013402a802502ce0b040b2807700a6006c00c806d0a2a120c087803103fa16841a68110806301b4098802704960a8c39e814505d6167407d402782ba08ba012c13101a6126c24c800d009a015402980190f9603cc08984bd00fe07bc1a88132801b00340be80d30932126c0168131004a009c0f1812101be07fc02e80052266087c10b82251efe01f4277807b01aa1f2c176830506a20d5401840d5819e05841cd873c80f744348898e650072443a018c0311efd01760698131001a009c0f180270932126c09080df02fa00b4012805d0e7a4bfc172813105b201ec06b8377109a1a8c921407b80f6044a02ec0e9019e1f2c193805d04260a7202ec3270cde0c12013c02d004a05f424c849b0262009c10e822b00ba1b5c2848483058201541eb884901aa058434a87cb06aa0446354924281ab088c115821d060a03f43e580e901aa1cf417280fb8d4a490a013c17d079e2a542b982d105820de4529850902c60db2006c00d004e03bc11483790ae5009e00f800d02fa034c24c849b0262078c09080df042e089401383770d2a4b8c3bf831d037616f492140df879e11e454a40d38262034c00c834281a704c4069801f0685034e1b4802d004a034c2444031806207ac1eb84730f420b1c3f9819907cd009e1828026816b02d448140c9819e04c41e7806f06964b641bc8624818f04c402a8285152902d6562873c80fb056c02e85a7016901b60988695057e0b7416c873c801f0bb408b811902360524054828f01bd001e89c8007018e450c0079146800f00b4894911f000e43242d3913d00da080a01cc0090071003e9669144800f031c8a180070be6181c0c39145223e005403e912900c603ec9614007a28a44e489f80c72286001c83e91470a2a0232003c00f222a0814737800709b5031e8a380c7034644ca063ce6f223e03241ae9128801f003c7bf8111226644e40169129085a08f488f806d801239ba007c00f04ba18ac0368219228e451449a830a80db003c561862b064e09740d39147228a12cc0638232801f069c78381112266447c200800f019244a48a189a90fd649c4428913d228e4514301877700da43220d3c1a72192032489481112266447c036862b043a44fc1ff833b1cdd069e0889133019244a410b862b2286447c1ae8e6e8347089c89c4111a272089c8a34027822e009c0884199833244942189126833310cc21691308307164435b810a824705ac0918fb281df16a4976822101de066a091cfb10bea048c006418183820ffc1e1860f05421f5414885c082ff19cc1c5417983fe10820bac20509b505b67d7816b82a63f020adc05700b9054e0a98157805a3e720a9cfbf02a6003435d8157044e3eec7d28fb708563e541ff842f1c45055e0a9800d0bf61bd47ca8fb507823efc16584a1074e1f9407a872082a73dfc0a8c005006e019a077c5a901dd051617182e7033902262dc800d0dea09f41278089003e0512044c00d039e02220a2c6f506d61ba42dc814506fe0ae432492b70d420c0c0a884dd0db60c4c28a8ad0828b1ba40f3824b032e0b4c4a540ff849a055412b81fd030a16e43e280fe825b00141004107845a0bdc3a940418b4a1e2422e8505008103be0e6822110b5038e11f80e28187030c021803701b700148684043806e001412085fb00ce18ac12e80db01de010c25987c325860c2c0e485d702ae12ac3604043800a010a077c0050342018a06dc037000a0904033862b04ba4424063c63f0c4612ca061c00502a600dc00290e4817f00dc05ec015075d029e0f688e2811f001487c8037245d02360e492cc810b006c12d40818bf2229c10e868b04360f3c228407d805a01f2036c0c900da44cc8a38187044e018a036d14300da451c04091290856053489e8349223d0206894818700c610ac3018081010a446c1a4913a810b0214195911e810b446400a83ff08c902062e1876d067a083203ec18700c501b60c3824d2289017e09882db0a2609a2026c06f012a1e8c08940338bfa0232015c0bf20d5007621681a2801710b43f287f50bc61daa002c02b001600b400290068017002c01980050056) (ReplayFast.packedGroup 6 0x74009800521c200dc8eb401d8026005e09680ec8027001c028801d00b201cc00981cf033a0b6442a81b903e2168a009c05100b201cc10a800700e2200400e80170026025c092801f0046018c03b92f500fe03f4040825301461684155819d0366020c837900d04de3f041d88eca81070d8404a4059803a01440388007002e004c0318083030a07bc04983b700b1024e003808303e6014400e80b48107007400b8051081e067a03fc051000e17fc0aa862d00fd01ce00e8051000e066c0d781f480e3006c0034059a41a48b476491c7100a3d3200ec071003a018c906921f00b2490a038d1c7003b001c01180510b52006c031801d1f5e47748fc91b11d6600e490c401d80a2001c0318017003616a4011801d00ee0edc11a85a708e201c40398143012501c6003801700c6014400d85a90046007c00e809b02a601dc1db82350b4e11c402c818f00e2027413f831f029646f405691b680e31c5411e92bf2146299c0384059800e005c028814301ea00ec318818c803b488490791c91d963f0400e91f4802f001c02880590152006c05c88570106018c0118017046a095c0398093a356024c8e791cd01763caa049c79923f101ce7548e951c323a947538e87055a10da00bc051000e005c0418063076e483200bc007003e001c02880770106018c9088051000e02ac16182530e8e02a402c80f100e616849718135002e008c00d80b910ae2004031809310ba029c06040ab80b202a402880071002167c00f808125c60ca407e82530155016602882a3000e200415280fd016602dc06385bd00b102de02880070b6602dc21040c78106018c90640b9824a014205bc00704a601440c881bb069e0202059c08300c6180c90740a981060144003880100c6085c00d834b027602a41518077241d020e02880071002020c10b800d0842006c1a5813b01520a8c03b88210b42016492140a980a2085c0038731032e167c2c981cc8107001c00d80b90152020c90f80938166001c2de80510046049440080630e8e0b0c3cf8253003e0bec04980e702d102ce00385bd00a2008c42b88010b3e007c06382150f3e039405980b6818f01440038197039e147a05cc007003e001c02880a910ae020c05c837f25da206c16e802301ca487a05cc0510152020c03192e301e20cdc1948747027e167c09e92208153014404182a3000e01dc91040a38842011415d802680b3001c028880101fa094c15d883d03760d5402c4083800e0144400808305ae0144003801f01060b0c06485a70b3e1674092801b005a200403180a9014601dc1bf81cf01720c8c40d819709320b740dd825703de029c23f40a381520144003801f01060b0c06485a70b3e049400d880100c6031c05140c98936250c29e8342818f0af412b81268153014400380830586169c2cf859d024a007c00d880100c6026c19c80a3057a01fc12b80fd039a07f41db81bb01b2177424640a3805a0f542ce80a70182490a041c00700a2006c4008097024a007c031837506ee094c03b80ab0146215c0cf80f125c607fc00b811b0d0a02a404140c18282048424c84df095621842764083805a468407a808300763cc2041c02d04de0ffc162816b0e76020c02584311e65028e0288007003e0dd41bb8253015601dc06081f90842066c0fa85a10366028a060c051000e0ddc03b8253032203042d081bb0576490a060c051000e007c1ba837704a602ac05ac077004102ae2cf807303f2065407840a99f824724765842d01ea1782053c41d012e0f540fb4083883a029c0548385079a020c45b40a99e62101c79940a7883a2ea41e68f3107fe3c72051c355012b20f49214027804e169c0e885b305121ebc0c18966804f169c01389d70f5e042a031c063228e068c031c0630499009e0e785b3004d01ce039813680630ddc01840178bfe005a049c37504c50206116824c80ff17fc07f407d800a44ca03dc6050d2101e614b81890d5d01de4008603020d01d601b906e80e708540b84071a06600b481b4059832207d2029c005001a066c0cb859f05320dec054811b0696014c02c801b012a01cc89c89070a5e4bda037c23f0862197c01a83b300d5018e031822700dd018e3028063004101be30282e900c7018c0e391b100c7017407a8063044e01bc76583c3014d01be031806d844e03b2031c5bf00ba03d403183c1014d018e1be805c80bf0d0c2aa805880a30934003400380063c92027c5b303a20e2c06e85e8809b006c0ce826b06ee0aaa018c5bd057606aa013c9d70bd1008650c9242801b00840068025849a018a010c027001a04c401080250fd2044c0b2815f026600c410f824b05fe0a8c1e2849d00de14fc02a4031804a1fa4098802102260594013815f02660be40068a951046013407e82a301690096018850f004900c600680310a064882018c04f152a008402f809300620144006851902420f14151814f0622092a027c02100be024c0188051001a14e497b804f0a32015c44c832c80bf00c4028813100a601541148539083100c6010800d0262162c2c880190061014602880210036009c098811300fa01e42984051801a145c9104021804a04c4028805f0b12164426780210c8a145c20c82290116028c1e740218262017c2c884cf0b120144006802101d601b42e5829b079e1dc40cd808b25ee1b6c28b81290a61)))) (q (q (ReplayFast.packedGroup 6 0x24007824d0002006c091817b002219fc15640038012093400080150006074404584212486031401340038012006c00181531f85000e00a8009001e000c00e81b7044e49048e59231078207ea00ec7210016480410191ac802b0024007824d0006169c9168203238d000e00480f5238d0006000800901ea000a000c021000200460088009001e093401e80150d76010c8d64015803a46ba008c009049a00548e34001807e0044010802f000200ec01a800f0e3e1e84004804b0092089c02391b88097004c8ad818b22b1012600985c7023a11a40c59098808f144c113848d02ee3a4a01fc021000246aa01dc0350e3e1e840099157023a425c28691aa806b469c11391be80030084008800f0e2a0ee400481a1002600ec01a83250002455201dc00f00120684009863d22ae46f4000c7150772000439b871f105e1e84103840301c2171c08a811d0fa2207402483e505de10a42938271007500be010800f0e2a0ee40088009002600bc8a98047007e006c7c14047804200bc023801322b5011e0098227229900be01780210083472411391aa805f003c00487150772000439b871f0f4200440d0802f064a081c20180e10b8e045408e87d112c2012c1f282ef085209c4294803b848e13dc40987b2805f003c004824d004200bc01ac549237500be2d380c5237d008638a83b9000249c438f882f002200241268021005e00ec0238041068200d47534047801e000493880090026011c73a868722e1011e38a83b90026100402386310c1500ee010800f040600440098051007645ba028c02f0042003c101871f0f42004401d91fb023a15dc1c49202805f0084008802f0012003c12685a904061c541dc8037240210044d4922925be48c201bc009001e09342d48607040616f41848ebd24060d7408f402f8012099401080110076483a010c71f105e0044004824d006e00bc2d38227008248ec2fb80208083081c20281cb0c220ef40bf402f802200dc0078203008200bc1138ebc805f003c00092710d0e0f0c10187150eca004c1ce833b091e0fec245810909de144c26090ad005e260a020c009001e093400a8011006e080c01e8ebb2452038c00d8122806f004c113919280233c94007800124e200441e180a4806b1e640074017808a19942104011801e080c004824d1c06169c70580c5044e38142a48dfe801f01b4016919d002600b401b800f22ba4594009802d0012004400b8f0d00363e1407a8e73156e00d427783ff22c6022c0e8916112ae0eb2007c00f002e00b479a400f8012004400d8037005600b407a871507720104007815700b20144050805b2142014c0bc84da80b70044004802b002600b455b84310d3a06c4277816f0816427c2d480d10515016674e869d1c95014e85091e105e6136c02d86b880a3003c0158009005a03d438a87650e224a340378ffb21420bcc0a584db020207fc08d805e801f002400d802d01ea1c44946800d00a2003c7fd806f1ea5014674e806f1c2d003e388928d000205640048011003600ac016800f130607fc2108053037a1a6c8f0806f1f35003e016800f09de145494d91f108623e7a020c02d23a23e5c74a81b104f2429c8eb800d0a2a003c7fc4037805a474c00480f50022005c016801b006e47d42dc8013005a17ec1848631011247aa01bc5b9005a18c40b940118022051a00bc069005a005c01d91d2802f03b40048017005a180450c91f2802f00b48ce8011005a1b64008802d21ca03b42d48017005a3a7a00bc02d075a1ae4402848f080a13248e740158b7a2882008c085001300240038017005600240038037002204b4002910b0026464c8e490bd247600540ba401180260014289804101ee04b415b836f0916123424784a100221c8437d86af11ce032c40b80cd0fb6070c212845f09aa01941f9877907f61f9c48083ca8023005400880728083019c22e80ae806f0024003802b006e0adc0098005008217dc0968ecb038206a43c78255239101060338413015d00de002812d0502004c01b8067015e3c0486f8a1700820fec2ea90fa806f04b438f878f0d5e17dc30382b714ae070410685a3041e00dc02c8e52806f004c8c2876d232900260038009000a00b4076803721c9002600380090026030c8c94009801200ac003805100c600147304063806e018c91f8467247602f419a4063806e0adc00286ff0e02139c00880911e9e00348064051800a398401b808f017a077a004c02b00a20174003836f002602bc031800921b5018e15b8a152216071404790db0f7e0312028c07d226601c4876402b80564144113906e80570144015835720de1524043405180a203d481d402b80a240ec07a802b0b5240ec318906480a30174015c02b002609348128063006e40c2015c07500a2407c1ab8037002a077c19a8549005501d6126800700ea405a03bc09f1fdd01ce140800d1fed018e00980db217d016626d82b700f1010e016919f0a92470a00ec5492389004e0098043006e007401691c9248647d4031808f029a48ec0c08eca8087004c02c80050086442a02cc013000a079401680c321cd00760098005003a016403980670e960902039c07300b2004c09691c880e7016400e8013002a01ec0968eca80b3004c02c8071806e483a031c015002607543c292970b1e0a4452b405980260014876401d805a) (ReplayFast.packedGroup 4 0x12ec8448e4f0eaa1e8400b402182d6132c0819094803b169c3b7804e8023003c0008009049a006c00581d10006108434180450b4e1db40c9827704be03d40b585bd06be1aa425088430026087c026823503fe067408d80b1091613bc00883bd071619cc25d9155020a0082008d157020a09d4010400b8012004407a800b003a002400780010036000c0088027001a05ac015801322a24244179814b0a6646d401991a5085a1c6c277808d2371009e07a8076803b00440018001003a009c11380330629009e00e8003001200041b5824d004e00a402b92ed039a09da014c0010006007400580090022006c009802d0b3e022407a91c8804f0004001801d0022002c004801b002600b4013859f01120c52013c01d0012004496f8314803b00440058009001e006c00980f50039008604e800d212900760b691c1237a3a3c21983c70dce08fc8ab4011802a0044007867f008100460078011002a19fc10191fe802b002400d816a8023089c07c800e8017003c0008009049a05ec00d8123000616f4184800b002214d401b91ae8017000c004824d0b7a0c2400980f522b600ac004800f049a000400d8123000616f418485a90c7e03d4749802902f646bc8e2842d001608fc0da806a80230024007824d000616f4184801101ea3a4c1e381388023)) (q (ReplayFast.packedGroup 3 0x4600780ef00020042007c00f0046000a008c0110002487a008c0312441003e00d80011f5e00360068001244203d475983c3007247e4300843e801b000490c400b800246c2004c05d000f0004879400580020092001d1dd00030014000800302a2001a002c003000a0004004816c800b00040028066800300640004009817e124a003c013232500160028003800e007c000c013005a00ac004800f049a000400d80030b7a002c2d381d1084202643b68193033a210c10f868304ee011412f835f009a1aa400684a1003a015408d80b10022122c2778021002a040c00b867307160ef40308333214d005e02282350206) (q (ReplayFast.packedGroup 1 0x2400580110026000c0008faf0002003c3958eb3243e0f0c2de853523f22884006401380460022008c01b0011003e000800f0022487c000812f2441) (ReplayFast.packedGroup 0 0x28187000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34142 : (runProg 6 (evenMask 217) (s34142,get4 s34142 0) p34142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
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
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h25 h50 h57 h67 h68 h89 h98 h122
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u57 (R u49 (R u25 Z2902 25) 49) 57)
  have u59 := (R u57 (R u49 (R u25 Z2908 25) 49) 57)
  have u61 := (R u57 (R u49 (R u25 Z2911 25) 49) 57)
  have u41 := (R u57 (R u49 (R u25 Z2913 25) 49) 57)
  have good : Claims4 f s34142 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3680,(R (R Z7269 u58 58) u122 122),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1100,Z5184,(R Z7806 u59 59),Z1100⟩,⟨Z1931,(R Z6000 u68 68),Z1931,Z1931⟩,⟨(R u113 Z2724 113),(R (R Z6724 u41 41) u68 68),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z353,Z4754,(R Z7424 u98 98),Z353⟩,⟨(R u96 Z1236 96),Z5319,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2079,(R Z6164 u59 59),Z2079,Z2079⟩,⟨Z2872,(R (R Z6827 u59 59) u68 68),Z2872,Z2872⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4946,(R Z7559 u59 59),(R (R Z639 u5 5) u9 9)⟩,⟨Z1512,Z5484,Z1512,Z1512⟩,⟨Z2330,Z6386,Z2330,Z2330⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6958 u61 61),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5053,(R (R Z7672 u41 41) u61 61),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1649 96),Z5720,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),Z6580,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3491,(R Z7106 u61 61),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3762,(R Z7318 u59 59),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1134,Z5212,(R (R (R (R Z7831 u41 41) u58 58) u61 61) u122 122),Z1134⟩,⟨(R Z1975 u98 98),Z6042,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2772,(R Z6744 u68 68),Z2772,Z2772⟩⟩,⟨⟨Z459,Z4805,Z7457,Z459⟩,⟨(R Z1333 u58 58),Z5351,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2189,Z6244,Z2189,Z2189⟩,⟨(R Z3047 u121 121),(R (R Z6854 u59 59) u68 68),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z678,Z4971,(R (R Z7595 u59 59) u98 98),Z678⟩,⟨(R u32 Z1534 32),Z5550,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2348,Z6432,Z2348,Z2348⟩,⟨Z3327,(R (R Z6994 u41 41) u98 98),Z3327,Z3327⟩⟩,⟨⟨Z936,Z5071,(R (R Z7740 u61 61) u98 98),Z936⟩,⟨Z1765,Z5776,Z1765,Z1765⟩,⟨(R u113 Z2511 113),(R (R Z6618 u58 58) u122 122),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3524,Z7146,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z262,Z3828,Z7362,Z262⟩,⟨Z1166,Z5258,(R (R Z7851 u59 59) u61 61),Z1166⟩,⟨Z2009,Z6084,Z2009,Z2009⟩,⟨Z2796,(R Z6774 u68 68),Z2796,Z2796⟩⟩,⟨⟨Z519,Z4905,(R Z7491 u98 98),Z519⟩,⟨(R Z1408 u89 89),Z5375,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2240,(R Z6292 u61 61),Z2240,Z2240⟩,⟨Z3151,(R (R Z6876 u59 59) u68 68),Z3151,Z3151⟩⟩,⟨⟨Z719,Z4995,(R Z7625 u59 59),Z719⟩,⟨(R u32 Z1576 32),Z5589,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2386 112),(R Z6467 u41 41),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3388,(R (R Z7013 u58 58) u122 122),Z3388,Z3388⟩⟩,⟨⟨Z992,Z5104,(R (R (R Z7763 u58 58) u98 98) u122 122),Z992⟩,⟨Z1821,Z5833,Z1821,Z1821⟩,⟨Z2626,(R (R Z6662 u58 58) u122 122),Z2626,Z2626⟩,⟨Z3566,(R (R (R Z7171 u58 58) u61 61) u122 122),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z309,Z3875,(R Z7387 u61 61),Z309⟩,⟨Z1193,Z5275,Z1193,Z1193⟩,⟨(R u48 Z2039 48),(R Z6132 u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2831,(R (R (R Z6803 u58 58) u68 68) u122 122),Z2831,Z2831⟩⟩,⟨⟨Z586,Z4930,Z7531,Z586⟩,⟨(R u96 Z1450 96),Z5404,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2279 112),(R Z6344 u59 59),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R (R Z3233 u59 59) u61 61),Z6904,(R (R Z3233 u59 59) u61 61),(R (R Z3233 u59 59) u61 61)⟩⟩,⟨⟨Z762,Z5018,Z7654,Z762⟩,⟨(R u96 Z1608 96),Z5668,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2430 112),(R Z6546 u98 98),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3439,(R Z7061 u41 41),Z3439,Z3439⟩⟩,⟨⟨(R Z1040 u68 68),Z5142,Z7783,(R Z1040 u68 68)⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z5958 u68 68),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2672,(R Z6700 u61 61),Z2672,Z2672⟩,⟨Z3645,(R Z7231 u41 41),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3710,(R (R Z7276 u41 41) u59 59),(R u1 Z39 1)⟩,⟨Z1114,Z5194,(R Z7813 u59 59),Z1114⟩,⟨Z1950,(R Z6010 u68 68),Z1950,Z1950⟩,⟨Z2748,(R (R Z6729 u59 59) u68 68),Z2748,Z2748⟩⟩,⟨⟨Z365,Z4768,Z7430,Z365⟩,⟨(R u96 Z1244 96),Z5332,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6178,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2891,(R (R (R Z6841 u41 41) u68 68) u98 98),Z2891,Z2891⟩⟩,⟨⟨Z647,Z4950,(R (R (R Z7564 u58 58) u59 59) u122 122),Z647⟩,⟨Z1516,Z5524,Z1516,Z1516⟩,⟨Z2334,Z6402,Z2334,Z2334⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6969 u59 59),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z894,Z5058,(R (R Z7679 u58 58) u122 122),Z894⟩,⟨(R u96 Z1653 96),Z5731,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2477 112),Z6588,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3500,Z7113,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z153,Z3799,(R Z7331 u61 61),Z153⟩,⟨Z1140,Z5225,(R Z7838 u59 59),Z1140⟩,⟨Z1988,Z6052,Z1988,Z1988⟩,⟨Z2776,(R Z6750 u68 68),Z2776,Z2776⟩⟩,⟨⟨(R Z480 u9 9),Z4818,(R (R (R Z7471 u41 41) u58 58) u122 122),(R Z480 u9 9)⟩,⟨(R (R Z1355 u89 89) u122 122),Z5357,(R (R Z1355 u89 89) u122 122),(R (R Z1355 u89 89) u122 122)⟩,⟨Z2217,Z6260,Z2217,Z2217⟩,⟨(R Z3051 u121 121),(R Z6859 u68 68),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z693,Z4975,(R (R Z7602 u58 58) u122 122),Z693⟩,⟨(R u96 Z1548 96),Z5561,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2352 48),(R Z6442 u59 59),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3335,(R (R Z7000 u61 61) u98 98),Z3335,Z3335⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5075,(R Z7744 u98 98),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5792,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2555 113),(R Z6628 u61 61),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3530,(R Z7151 u61 61),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3832,(R (R Z7367 u58 58) u122 122),(R Z270 u5 5)⟩,⟨Z1175,Z5262,Z1175,Z1175⟩,⟨Z2017,(R (R Z6092 u58 58) u122 122),Z2017,Z2017⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6783 u68 68) u98 98),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4912,(R (R Z7498 u58 58) u122 122),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1414 32),Z5379,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2248 48),Z6314,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3155,(R (R (R (R Z6881 u58 58) u59 59) u68 68) u122 122),Z3155,Z3155⟩⟩,⟨⟨Z724,Z5001,(R (R Z7632 u59 59) u61 61),Z724⟩,⟨(R u32 Z1580 32),Z5597,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2390 112),Z6478,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3394,(R (R Z7028 u58 58) u122 122),Z3394,Z3394⟩⟩,⟨⟨Z1014,Z5110,(R (R (R (R Z7767 u58 58) u61 61) u98 98) u122 122),Z1014⟩,⟨Z1834,Z5857,Z1834,Z1834⟩,⟨Z2647,(R Z6670 u61 61),Z2647,Z2647⟩,⟨Z3616,Z7180,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3879,(R (R Z7392 u58 58) u122 122),(R (R Z322 u3 3) u5 5)⟩,⟨Z1197,Z5287,Z1197,Z1197⟩,⟨(R u48 Z2048 48),Z6140,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2835,(R Z6810 u68 68),Z2835,Z2835⟩⟩,⟨⟨Z594,Z4934,Z7540,Z594⟩,⟨(R u96 Z1457 96),Z5416,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2286 112),Z6352,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3248,(R Z6915 u59 59),Z3248,Z3248⟩⟩,⟨⟨Z766,Z5028,(R Z7658 u59 59),Z766⟩,⟨(R u32 Z1629 32),Z5683,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2434 112),(R (R (R Z6557 u58 58) u98 98) u122 122),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3447,(R (R Z7079 u58 58) u122 122),Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5146,(R (R Z7788 u58 58) u122 122),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1899,(R Z5968 u68 68),Z1899,Z1899⟩,⟨Z2676,(R (R (R Z6708 u58 58) u61 61) u122 122),Z2676,Z2676⟩,⟨Z3658,(R Z7236 u59 59),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3733,Z7302,(R u1 Z43 1)⟩,⟨Z1122,Z5198,(R (R Z7817 u59 59) u61 61),Z1122⟩,⟨Z1959,(R (R (R Z6020 u58 58) u68 68) u122 122),Z1959,Z1959⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6735 u68 68),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z379,Z4774,(R Z7447 u98 98),Z379⟩,⟨(R u57 (R u25 Z1258 25) 57),Z5339,(R u57 (R u25 Z1258 25) 57),(R u57 (R u25 Z1258 25) 57)⟩,⟨(R Z2158 u41 41),(R Z6196 u98 98),(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨Z3032,(R (R (R Z6846 u59 59) u68 68) u98 98),Z3032,Z3032⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4957,Z7570,(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1520 32),Z5537,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2338,Z6414,Z2338,Z2338⟩,⟨Z3319,(R Z6975 u41 41),Z3319,Z3319⟩⟩,⟨⟨Z920,Z5062,(R (R (R Z7685 u58 58) u59 59) u122 122),Z920⟩,⟨(R u96 Z1657 96),Z5746,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2481 112),(R Z6596 u59 59),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3506,(R (R Z7130 u41 41) u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z159,Z3817,(R Z7342 u61 61),Z159⟩,⟨Z1145,Z5235,(R (R Z7842 u59 59) u61 61),Z1145⟩,⟨Z1993,(R Z6064 u98 98),Z1993,Z1993⟩,⟨Z2780,(R (R Z6757 u41 41) u68 68),Z2780,Z2780⟩⟩,⟨⟨Z504,Z4848,(R (R Z7476 u58 58) u122 122),Z504⟩,⟨(R u25 Z1362 25),Z5362,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2226,Z6272,Z2226,Z2226⟩,⟨(R Z3078 u58 58),(R (R Z6864 u41 41) u68 68),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z702,Z4979,Z7608,Z702⟩,⟨(R u96 Z1558 96),Z5573,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2362 48),(R Z6454 u98 98),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3341,Z7004,Z3341,Z3341⟩⟩,⟨⟨Z969,Z5082,(R (R (R (R Z7751 u41 41) u58 58) u98 98) u122 122),Z969⟩,⟨(R u67 Z1800 67),Z5810,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u113 Z2604 113),(R Z6640 u41 41),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3536,(R (R Z7156 u41 41) u59 59),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z293,Z3860,(R (R Z7374 u58 58) u122 122),Z293⟩,⟨Z1184,Z5266,Z1184,Z1184⟩,⟨Z2022,Z6106,Z2022,Z2022⟩,⟨Z2820,(R (R (R Z6790 u58 58) u68 68) u122 122),Z2820,Z2820⟩⟩,⟨⟨(R u67 Z546 67),Z4922,(R (R Z7509 u58 58) u122 122),(R u67 Z546 67)⟩,⟨(R u32 Z1426 32),Z5388,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2255 48),Z6326,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3181 u58 58) u61 61),Z6889,(R (R Z3181 u58 58) u61 61),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨Z738,Z5006,(R Z7646 u98 98),Z738⟩,⟨(R u96 Z1600 96),Z5612,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),(R Z6486 u59 59),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3417,(R Z7043 u98 98),Z3417,Z3417⟩⟩,⟨⟨Z1019,Z5128,Z7772,Z1019⟩,⟨(R Z1865 u98 98),Z5872,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2660,(R (R Z6680 u58 58) u122 122),Z2660,Z2660⟩,⟨Z3620,Z7215,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3884,(R (R Z7397 u59 59) u61 61),(R u67 Z332 67)⟩,⟨(R u32 Z1209 32),Z5303,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2064 112),Z6148,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2839,(R (R Z6819 u68 68) u98 98),Z2839,Z2839⟩⟩,⟨⟨(R Z613 u68 68),Z4938,(R Z7545 u61 61),(R Z613 u68 68)⟩,⟨Z1480,Z5427,Z1480,Z1480⟩,⟨Z2304,(R Z6364 u98 98),Z2304,Z2304⟩,⟨Z3255,(R (R Z6943 u58 58) u122 122),Z3255,Z3255⟩⟩,⟨⟨Z774,Z5032,Z7662,Z774⟩,⟨(R u32 Z1636 32),Z5702,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2456 48),(R (R Z6564 u59 59) u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3455,Z7087,Z3455,Z3455⟩⟩,⟨⟨Z1072,Z5154,(R Z7793 u61 61),Z1072⟩,⟨(R Z1918 u97 97),(R Z5978 u68 68),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2680,(R Z6715 u68 68),Z2680,Z2680⟩,⟨Z3666,(R Z7253 u98 98),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3758,Z7312,(R u67 (R u65 Z125 65) 67)⟩,⟨Z1128,Z5202,(R (R (R Z7824 u41 41) u58 58) u122 122),Z1128⟩,⟨(R Z1971 u98 98),Z6030,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2768,(R Z6740 u68 68),Z2768,Z2768⟩⟩,⟨⟨(R Z401 u68 68),Z4780,(R (R Z7451 u59 59) u98 98),(R Z401 u68 68)⟩,⟨Z1307,Z5345,Z1307,Z1307⟩,⟨Z2166,(R (R Z6224 u58 58) u122 122),Z2166,Z2166⟩,⟨Z3043,(R Z6850 u68 68),Z3043,Z3043⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4967,(R Z7591 u98 98),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1530 32),Z5545,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2342,(R Z6422 u41 41),Z2342,Z2342⟩,⟨Z3323,(R (R Z6979 u58 58) u122 122),Z3323,Z3323⟩⟩,⟨⟨(R Z931 u81 81),Z5067,(R (R Z7734 u41 41) u98 98),(R Z931 u81 81)⟩,⟨(R Z1734 u33 33),Z5764,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2485 112),Z6608,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3517,(R Z7138 u41 41),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3824,(R Z7358 u98 98),(R Z165 u3 3)⟩,⟨Z1160,Z5247,(R (R (R Z7846 u58 58) u59 59) u122 122),Z1160⟩,⟨Z2002,(R Z6074 u41 41),Z2002,Z2002⟩,⟨Z2784,(R Z6767 u68 68),Z2784,Z2784⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4875,(R (R Z7483 u58 58) u122 122),(R (R Z510 u66 66) u73 73)⟩,⟨Z1395,Z5367,Z1395,Z1395⟩,⟨Z2231,(R (R Z6284 u58 58) u122 122),Z2231,Z2231⟩,⟨Z3103,(R (R (R Z6871 u58 58) u68 68) u122 122),Z3103,Z3103⟩⟩,⟨⟨Z706,Z4991,(R (R (R Z7615 u41 41) u58 58) u122 122),Z706⟩,⟨Z1572,Z5583,Z1572,Z1572⟩,⟨(R u112 Z2376 112),Z6462,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3375,(R Z7009 u41 41),Z3375,Z3375⟩⟩,⟨⟨(R u67 Z981 67),Z5091,(R (R Z7758 u61 61) u98 98),(R u67 Z981 67)⟩,⟨(R u67 Z1810 67),Z5814,(R u67 Z1810 67),(R u67 Z1810 67)⟩,⟨(R u113 Z2614 113),(R (R Z6650 u41 41) u61 61),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3555,(R Z7165 u59 59),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3866,(R (R (R Z7380 u41 41) u58 58) u122 122),(R (R Z298 u66 66) u69 69)⟩,⟨Z1188,Z5270,Z1188,Z1188⟩,⟨Z2027,Z6118,Z2027,Z2027⟩,⟨Z2827,(R (R Z6796 u68 68) u98 98),Z2827,Z2827⟩⟩,⟨⟨(R u67 Z558 67),Z4926,(R Z7527 u98 98),(R u67 Z558 67)⟩,⟨(R u96 Z1440 96),Z5393,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2269 112),Z6336,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3208,Z6896,Z3208,Z3208⟩⟩,⟨⟨Z742,Z5014,(R (R Z7650 u59 59) u98 98),Z742⟩,⟨(R u96 Z1604 96),Z5659,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2410 48),(R Z6534 u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3433,(R (R Z7050 u58 58) u122 122),Z3433,Z3433⟩⟩,⟨⟨Z1030,Z5138,(R Z7776 u41 41),Z1030⟩,⟨(R Z1869 u68 68),(R (R Z5942 u58 58) u122 122),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2666,(R (R Z6692 u58 58) u122 122),Z2666,Z2666⟩,⟨Z3639,(R Z7226 u61 61),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z4737,(R Z7410 u61 61),(R u67 Z344 67)⟩,⟨(R u32 Z1221 32),Z5309,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2071 112),Z6156,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2865,(R Z6823 u68 68),Z2865,Z2865⟩⟩,⟨⟨Z621,Z4942,(R (R Z7554 u58 58) u122 122),Z621⟩,⟨Z1502,Z5459,Z1502,Z1502⟩,⟨Z2326,(R Z6374 u41 41),Z2326,Z2326⟩,⟨Z3262,(R Z6949 u98 98),Z3262,Z3262⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5036,(R Z7667 u41 41),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1645 96),Z5710,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2466 48),Z6572,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3463,(R Z7094 u61 61),Z3463,Z3463⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5167,(R (R (R Z7800 u41 41) u58 58) u122 122),(R (R Z1091 u69 69) u81 81)⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z5992 u68 68) u98 98),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u113 Z2714 113),(R Z6719 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3672,Z7257,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3684,(R Z7270 u59 59),(R u1 Z36 1)⟩,⟨Z1101,Z5185,(R Z7807 u61 61),Z1101⟩,⟨Z1934,(R (R Z6002 u41 41) u68 68),Z1934,Z1934⟩,⟨(R u113 Z2725 113),(R Z6725 u68 68),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z354,Z4757,Z7425,Z354⟩,⟨(R u96 Z1238 96),Z5327,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2110,(R Z6166 u61 61),Z2110,Z2110⟩,⟨Z2876,(R (R Z6828 u61 61) u68 68),Z2876,Z2876⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4947,(R (R Z7561 u58 58) u122 122),(R (R Z640 u5 5) u9 9)⟩,⟨(R Z1513 u89 89),Z5486,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨Z2331,Z6388,Z2331,Z2331⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6959,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5055,(R (R Z7675 u58 58) u122 122),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1650 96),Z5724,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),Z6582,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3495,(R Z7108 u98 98),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3763,(R Z7319 u61 61),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1137,Z5217,(R (R Z7834 u58 58) u122 122),Z1137⟩,⟨(R Z1976 u98 98),Z6046,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2773,(R (R (R Z6745 u58 58) u68 68) u122 122),Z2773,Z2773⟩⟩,⟨⟨Z470,Z4814,(R (R Z7458 u58 58) u122 122),Z470⟩,⟨Z1347,Z5353,Z1347,Z1347⟩,⟨Z2198,Z6246,Z2198,Z2198⟩,⟨(R Z3048 u121 121),(R (R Z6855 u61 61) u68 68),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z679,Z4972,(R (R Z7596 u61 61) u98 98),Z679⟩,⟨(R u32 Z1535 32),Z5551,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2349 48),Z6434,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3328,(R Z6997 u98 98),Z3328,Z3328⟩⟩,⟨⟨Z941,Z5072,(R (R Z7741 u41 41) u98 98),Z941⟩,⟨(R (R Z1787 u3 3) u33 33),Z5785,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R Z6620 u58 58) u122 122),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3525,Z7148,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z263,Z3829,Z7364,Z263⟩,⟨Z1167,Z5259,(R (R (R (R Z7852 u58 58) u59 59) u61 61) u122 122),Z1167⟩,⟨Z2014,Z6086,Z2014,Z2014⟩,⟨Z2797,(R (R (R Z6776 u58 58) u68 68) u122 122),Z2797,Z2797⟩⟩,⟨⟨Z522,Z4907,Z7492,Z522⟩,⟨(R Z1409 u89 89),Z5376,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2242,Z6294,Z2242,Z2242⟩,⟨(R Z3152 u121 121),(R (R (R Z6878 u58 58) u68 68) u122 122),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z720,Z4996,(R (R Z7627 u58 58) u122 122),Z720⟩,⟨(R u32 Z1577 32),Z5592,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2387 112),Z6470,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3390,(R (R (R Z7019 u41 41) u58 58) u122 122),Z3390,Z3390⟩⟩,⟨⟨Z993,Z5105,(R (R Z7764 u59 59) u98 98),Z993⟩,⟨Z1822,Z5834,Z1822,Z1822⟩,⟨Z2628,(R (R Z6664 u58 58) u122 122),Z2628,Z2628⟩,⟨Z3613,(R (R Z7172 u59 59) u61 61),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z310,Z3876,Z7388,Z310⟩,⟨Z1194,Z5277,Z1194,Z1194⟩,⟨(R u48 Z2041 48),Z6134,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2832,(R (R Z6805 u61 61) u68 68),Z2832,Z2832⟩⟩,⟨⟨Z588,Z4931,Z7534,Z588⟩,⟨(R u96 Z1451 96),Z5405,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2280 112),(R Z6346 u61 61),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R (R Z3234 u59 59) u61 61),Z6905,(R (R Z3234 u59 59) u61 61),(R (R Z3234 u59 59) u61 61)⟩⟩,⟨⟨Z763,Z5019,Z7655,Z763⟩,⟨Z1624,Z5669,Z1624,Z1624⟩,⟨(R u112 Z2431 112),(R Z6548 u98 98),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3443,(R Z7067 u61 61),Z3443,Z3443⟩⟩,⟨⟨(R Z1041 u68 68),Z5143,(R (R Z7784 u58 58) u122 122),(R Z1041 u68 68)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z5960 u68 68),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2673,(R (R (R Z6702 u58 58) u59 59) u122 122),Z2673,Z2673⟩,⟨Z3649,Z7232,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3715,(R (R Z7284 u58 58) u122 122),(R u1 Z40 1)⟩,⟨Z1116,Z5195,(R Z7814 u61 61),Z1116⟩,⟨Z1953,(R Z6014 u68 68),Z1953,Z1953⟩,⟨Z2749,(R (R Z6730 u61 61) u68 68),Z2749,Z2749⟩⟩,⟨⟨Z374,Z4769,(R (R Z7431 u58 58) u122 122),Z374⟩,⟨(R u96 Z1245 96),Z5334,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6180,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2892,(R (R Z6842 u68 68) u98 98),Z2892,Z2892⟩⟩,⟨⟨Z648,Z4951,(R (R (R Z7565 u58 58) u61 61) u122 122),Z648⟩,⟨(R Z1517 u89 89),Z5528,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨Z2335,Z6404,Z2335,Z2335⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6972 u98 98),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5059,(R Z7681 u61 61),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1654 96),Z5743,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2478 112),(R (R Z6590 u58 58) u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3501,(R (R Z7115 u58 58) u122 122),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z154,Z3800,Z7335,Z154⟩,⟨Z1141,Z5227,(R Z7839 u61 61),Z1141⟩,⟨Z1989,Z6054,Z1989,Z1989⟩,⟨Z2777,(R (R Z6754 u68 68) u98 98),Z2777,Z2777⟩⟩,⟨⟨Z497,Z4822,(R (R Z7472 u41 41) u59 59),Z497⟩,⟨(R (R Z1356 u89 89) u122 122),Z5358,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨Z2218,Z6264,Z2218,Z2218⟩,⟨Z3052,(R (R (R Z6860 u58 58) u68 68) u122 122),Z3052,Z3052⟩⟩,⟨⟨Z694,Z4976,(R Z7603 u59 59),Z694⟩,⟨(R u96 Z1549 96),Z5562,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2359 48),(R Z6444 u59 59),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3337,Z7001,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5077,(R (R (R Z7745 u58 58) u98 98) u122 122),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1796,Z5794,Z1796,Z1796⟩,⟨(R (R Z2574 u98 98) u122 122),(R Z6632 u41 41),(R (R Z2574 u98 98) u122 122),(R (R Z2574 u98 98) u122 122)⟩,⟨Z3531,(R Z7152 u41 41),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3854,Z7371,(R Z272 u5 5)⟩,⟨Z1177,Z5263,Z1177,Z1177⟩,⟨Z2018,(R Z6096 u59 59),Z2018,Z2018⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6784 u68 68),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4913,(R Z7500 u61 61),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1419 32),Z5380,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),Z6318,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3156 u121 121),(R (R (R (R Z6882 u58 58) u61 61) u68 68) u122 122),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z735,Z5002,(R Z7643 u98 98),Z735⟩,⟨(R u32 Z1581 32),Z5603,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2401,Z6480,Z2401,Z2401⟩,⟨Z3395,(R (R Z7031 u58 58) u122 122),Z3395,Z3395⟩⟩,⟨⟨Z1015,Z5116,(R (R (R Z7768 u59 59) u61 61) u98 98),Z1015⟩,⟨Z1844,Z5859,Z1844,Z1844⟩,⟨Z2648,(R Z6672 u61 61),Z2648,Z2648⟩,⟨Z3617,(R Z7192 u98 98),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3880,(R Z7394 u61 61),(R (R Z323 u3 3) u5 5)⟩,⟨Z1198,Z5288,Z1198,Z1198⟩,⟨(R u48 Z2050 48),(R Z6142 u41 41),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2836,(R Z6813 u68 68),Z2836,Z2836⟩⟩,⟨⟨Z595,Z4935,Z7542,Z595⟩,⟨(R u96 Z1458 96),Z5417,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2287 112),Z6354,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3249,(R Z6922 u98 98),Z3249,Z3249⟩⟩,⟨⟨Z771,Z5029,(R Z7659 u61 61),Z771⟩,⟨(R u32 Z1632 32),Z5684,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2435 112),(R (R (R Z6558 u58 58) u98 98) u122 122),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3451,(R Z7081 u61 61),Z3451,Z3451⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5147,(R Z7789 u59 59),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1900,(R Z5970 u68 68),Z1900,Z1900⟩,⟨Z2677,(R (R Z6712 u59 59) u61 61),Z2677,Z2677⟩,⟨Z3661,(R Z7249 u98 98),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3735,(R (R Z7304 u58 58) u122 122),(R u1 Z44 1)⟩,⟨Z1124,Z5199,(R Z7818 u41 41),Z1124⟩,⟨Z1960,(R (R Z6022 u59 59) u68 68),Z1960,Z1960⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6736 u68 68),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z382,Z4775,(R Z7448 u98 98),Z382⟩,⟨(R u57 (R u25 Z1261 25) 57),Z5340,(R u57 (R u25 Z1261 25) 57),(R u57 (R u25 Z1261 25) 57)⟩,⟨(R (R Z2159 u41 41) u58 58),Z6202,(R (R Z2159 u41 41) u58 58),(R (R Z2159 u41 41) u58 58)⟩,⟨Z3034,(R (R (R Z6847 u61 61) u68 68) u98 98),Z3034,Z3034⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4958,Z7573,(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1521 32),Z5542,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2339,Z6416,Z2339,Z2339⟩,⟨Z3320,Z6976,Z3320,Z3320⟩⟩,⟨⟨Z922,Z5063,(R (R (R Z7686 u58 58) u61 61) u122 122),Z922⟩,⟨(R u96 Z1658 96),Z5757,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2482 112),(R Z6600 u61 61),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3510,(R Z7133 u98 98),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z160,Z3820,(R Z7353 u98 98),Z160⟩,⟨Z1147,Z5237,(R (R Z7843 u58 58) u122 122),Z1147⟩,⟨Z1996,Z6066,Z1996,Z1996⟩,⟨Z2781,(R (R (R Z6761 u58 58) u68 68) u122 122),Z2781,Z2781⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4854,Z7479,(R (R Z506 u66 66) u73 73)⟩,⟨(R u25 Z1363 25),Z5363,(R u25 Z1363 25),(R u25 Z1363 25)⟩,⟨Z2227,Z6278,Z2227,Z2227⟩,⟨Z3086,(R (R (R (R Z6866 u41 41) u58 58) u68 68) u122 122),Z3086,Z3086⟩⟩,⟨⟨Z703,Z4981,(R (R Z7609 u58 58) u122 122),Z703⟩,⟨(R u96 Z1559 96),Z5574,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2363 48),(R Z6456 u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3351,Z7005,Z3351,Z3351⟩⟩,⟨⟨(R u67 Z970 67),Z5083,(R (R (R Z7752 u41 41) u59 59) u98 98),(R u67 Z970 67)⟩,⟨(R u67 Z1801 67),Z5811,(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨(R u113 Z2605 113),(R (R (R Z6642 u41 41) u58 58) u122 122),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3538,(R (R Z7157 u41 41) u61 61),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3861,(R Z7375 u59 59),(R (R Z294 u66 66) u69 69)⟩,⟨Z1185,Z5267,Z1185,Z1185⟩,⟨Z2024,Z6108,Z2024,Z2024⟩,⟨Z2821,(R (R Z6792 u61 61) u68 68),Z2821,Z2821⟩⟩,⟨⟨(R u67 Z547 67),Z4923,(R Z7522 u98 98),(R u67 Z547 67)⟩,⟨(R u32 Z1430 32),Z5389,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2259 48),Z6328,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3182 u61 61),(R Z6891 u98 98),(R Z3182 u61 61),(R Z3182 u61 61)⟩⟩,⟨⟨Z739,Z5007,(R Z7647 u98 98),Z739⟩,⟨(R u96 Z1601 96),Z5624,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),(R Z6488 u59 59),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3424,Z7044,Z3424,Z3424⟩⟩,⟨⟨Z1022,Z5129,(R (R Z7773 u58 58) u122 122),Z1022⟩,⟨(R (R Z1866 u68 68) u98 98),(R Z5875 u68 68),(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨Z2661,(R Z6684 u59 59),Z2661,Z2661⟩,⟨Z3632,(R Z7217 u98 98),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3885,(R Z7401 u98 98),(R u67 Z333 67)⟩,⟨(R u32 Z1215 32),Z5304,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2065 112),Z6150,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2840,(R Z6820 u68 68),Z2840,Z2840⟩⟩,⟨⟨(R Z616 u68 68),Z4939,(R (R (R Z7549 u41 41) u58 58) u122 122),(R Z616 u68 68)⟩,⟨(R u25 Z1483 25),Z5430,(R u25 Z1483 25),(R u25 Z1483 25)⟩,⟨Z2310,Z6366,Z2310,Z2310⟩,⟨Z3256,(R Z6945 u61 61),Z3256,Z3256⟩⟩,⟨⟨Z775,Z5033,Z7663,Z775⟩,⟨(R u32 Z1642 32),Z5704,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2457 48),(R (R Z6566 u61 61) u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3456,Z7090,Z3456,Z3456⟩⟩,⟨⟨Z1077,Z5156,(R (R (R Z7794 u58 58) u59 59) u122 122),Z1077⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z5980 u68 68),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u113 Z2708 113),(R Z6716 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3668,(R (R (R Z7254 u58 58) u98 98) u122 122),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3759,Z7315,(R u67 (R u65 Z126 65) 67)⟩,⟨Z1129,Z5203,(R (R Z7825 u41 41) u59 59),Z1129⟩,⟨(R Z1972 u98 98),Z6032,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2769,(R (R Z6741 u41 41) u68 68),Z2769,Z2769⟩⟩,⟨⟨Z403,Z4784,(R (R Z7452 u61 61) u98 98),Z403⟩,⟨(R u25 Z1312 25),Z5346,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2169,(R Z6228 u59 59),Z2169,Z2169⟩,⟨Z3044,(R Z6851 u68 68),Z3044,Z3044⟩⟩,⟨⟨Z671,Z4968,(R Z7592 u98 98),Z671⟩,⟨(R u32 Z1531 32),Z5546,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2343,(R Z6424 u41 41),Z2343,Z2343⟩,⟨Z3324,(R Z6981 u61 61),Z3324,Z3324⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5068,(R Z7737 u98 98),(R (R Z932 u66 66) u81 81)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5765,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2487 112),Z6612,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3519,Z7139,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z247,Z3825,(R (R (R Z7359 u58 58) u98 98) u122 122),Z247⟩,⟨Z1161,Z5248,(R (R (R Z7847 u58 58) u61 61) u122 122),Z1161⟩,⟨Z2004,(R Z6076 u41 41),Z2004,Z2004⟩,⟨Z2786,(R (R Z6769 u68 68) u98 98),Z2786,Z2786⟩⟩,⟨⟨(R Z511 u66 66),Z4900,(R (R (R Z7486 u58 58) u59 59) u122 122),(R Z511 u66 66)⟩,⟨Z1404,Z5368,Z1404,Z1404⟩,⟨Z2235,(R Z6286 u59 59),Z2235,Z2235⟩,⟨(R Z3104 u122 122),(R (R Z6872 u59 59) u68 68),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z714,Z4992,Z7618,Z714⟩,⟨(R u32 Z1573 32),Z5585,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2377 112),Z6464,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3380,Z7010,Z3380,Z3380⟩⟩,⟨⟨(R Z984 u81 81),Z5092,(R Z7759 u98 98),(R Z984 u81 81)⟩,⟨(R Z1812 u97 97),Z5815,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2615 113),(R (R Z6652 u41 41) u61 61),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3559,(R (R Z7167 u58 58) u122 122),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3868,(R (R Z7381 u41 41) u59 59),(R Z299 u66 66)⟩,⟨Z1189,Z5271,Z1189,Z1189⟩,⟨Z2028,Z6120,Z2028,Z2028⟩,⟨Z2828,(R Z6797 u68 68),Z2828,Z2828⟩⟩,⟨⟨(R Z561 u73 73),Z4927,(R (R (R Z7528 u58 58) u98 98) u122 122),(R Z561 u73 73)⟩,⟨(R u96 Z1444 96),Z5394,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2273 112),(R (R Z6338 u58 58) u122 122),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3210 u122 122),(R (R Z6898 u58 58) u122 122),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z748,Z5015,(R (R Z7651 u61 61) u98 98),Z748⟩,⟨(R u96 Z1605 96),Z5665,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2411 48),(R Z6536 u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3434,(R Z7051 u59 59),Z3434,Z3434⟩⟩,⟨⟨(R Z1036 u68 68),Z5139,(R Z7778 u41 41),(R Z1036 u68 68)⟩,⟨(R (R Z1870 u68 68) u98 98),(R (R Z5943 u58 58) u122 122),(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨Z2668,(R Z6694 u59 59),Z2668,Z2668⟩,⟨Z3641,(R Z7228 u98 98),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z4742,(R Z7413 u98 98),(R u67 Z345 67)⟩,⟨(R u96 Z1229 96),Z5312,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2073 112),(R (R Z6158 u58 58) u122 122),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2866,(R Z6824 u68 68),Z2866,Z2866⟩⟩,⟨⟨Z622,Z4943,(R Z7556 u61 61),Z622⟩,⟨Z1506,Z5466,Z1506,Z1506⟩,⟨Z2327,Z6378,Z2327,Z2327⟩,⟨Z3264,Z6951,Z3264,Z3264⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5042,(R Z7668 u41 41),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1646 96),Z5711,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2468 48),(R Z6574 u41 41),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3465,(R Z7097 u98 98),Z3465,Z3465⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5173,Z7803,(R (R Z1093 u69 69) u81 81)⟩,⟨Z1924,(R Z5994 u68 68),Z1924,Z1924⟩,⟨(R u113 Z2718 113),(R (R Z6721 u68 68) u98 98),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3675,Z7261,Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),Z3688,(R Z7272 u41 41),(R u1 Z37 1)⟩,⟨Z1102,Z5186,(R (R Z7809 u58 58) u122 122),Z1102⟩,⟨Z1943,(R Z6006 u68 68),Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R Z6727 u68 68),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z359,Z4760,Z7428,Z359⟩,⟨(R u96 Z1241 96),Z5328,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6168 u61 61),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2888,(R (R Z6839 u68 68) u98 98),Z2888,Z2888⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4948,(R Z7562 u59 59),(R (R Z643 u5 5) u9 9)⟩,⟨(R Z1514 u89 89),Z5487,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2332,(R (R Z6392 u58 58) u122 122),Z2332,Z2332⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6961 u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5056,(R Z7677 u61 61),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1651 96),Z5727,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2475 112),Z6584,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3496,Z7109,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R u67 Z139 67) u68 68),Z3764,Z7320,(R (R u67 Z139 67) u68 68)⟩,⟨Z1138,Z5223,(R Z7836 u61 61),Z1138⟩,⟨Z1977,Z6048,Z1977,Z1977⟩,⟨Z2774,(R (R Z6746 u59 59) u68 68),Z2774,Z2774⟩⟩,⟨⟨Z471,Z4816,(R Z7460 u61 61),Z471⟩,⟨Z1350,Z5355,Z1350,Z1350⟩,⟨(R (R Z2212 u41 41) u59 59),Z6248,(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨(R Z3049 u121 121),(R Z6857 u68 68),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z680,Z4973,Z7597,Z680⟩,⟨(R u96 Z1546 96),Z5553,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2350 48),Z6436,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3331,(R (R (R Z6998 u58 58) u98 98) u122 122),Z3331,Z3331⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5073,(R Z7742 u98 98),(R (R Z957 u3 3) u17 17)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5787,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2549 113),(R Z6622 u59 59),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3527,(R (R Z7149 u58 58) u122 122),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z265,Z3830,Z7365,Z265⟩,⟨Z1170,Z5260,Z1170,Z1170⟩,⟨Z2015,Z6088,Z2015,Z2015⟩,⟨Z2807,(R (R Z6778 u61 61) u68 68),Z2807,Z2807⟩⟩,⟨⟨Z531,Z4910,Z7493,Z531⟩,⟨Z1411,Z5377,Z1411,Z1411⟩,⟨(R u48 Z2243 48),Z6298,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3153 u121 121),(R (R Z6879 u59 59) u68 68),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z721,Z4997,(R (R (R Z7630 u58 58) u59 59) u122 122),Z721⟩,⟨(R u32 Z1578 32),Z5594,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2388 112),Z6472,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3392,(R (R Z7020 u41 41) u59 59),Z3392,Z3392⟩⟩,⟨⟨Z999,Z5106,(R (R Z7765 u61 61) u98 98),Z999⟩,⟨Z1824,Z5836,Z1824,Z1824⟩,⟨Z2645,(R Z6666 u59 59),Z2645,Z2645⟩,⟨Z3614,Z7176,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z320,Z3877,(R (R Z7389 u58 58) u122 122),Z320⟩,⟨Z1195,Z5280,Z1195,Z1195⟩,⟨(R u48 Z2045 48),Z6136,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2833,(R Z6806 u68 68),Z2833,Z2833⟩⟩,⟨⟨Z590,Z4932,(R (R Z7536 u58 58) u122 122),Z590⟩,⟨(R u96 Z1452 96),Z5410,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2281 112),(R Z6348 u61 61),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3235 u61 61),(R Z6907 u98 98),(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z764,Z5020,Z7656,Z764⟩,⟨(R u32 Z1627 32),Z5671,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2432 112),(R Z6552 u98 98),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3445,(R Z7072 u98 98),Z3445,Z3445⟩⟩,⟨⟨Z1042,Z5144,(R Z7785 u59 59),Z1042⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z5962 u68 68),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2674,(R (R (R Z6704 u58 58) u59 59) u122 122),Z2674,Z2674⟩,⟨Z3651,Z7233,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3719,(R (R (R Z7291 u58 58) u61 61) u122 122),(R u1 Z41 1)⟩,⟨Z1119,Z5196,(R (R (R Z7815 u58 58) u59 59) u122 122),Z1119⟩,⟨Z1954,(R Z6016 u68 68),Z1954,Z1954⟩,⟨Z2750,(R Z6733 u68 68),Z2750,Z2750⟩⟩,⟨⟨Z377,Z4770,(R Z7444 u98 98),Z377⟩,⟨(R u96 Z1247 96),Z5336,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6182,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z3030,(R (R Z6844 u68 68) u98 98),Z3030,Z3030⟩⟩,⟨⟨Z654,Z4952,(R Z7568 u98 98),Z654⟩,⟨(R Z1518 u89 89),Z5531,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨Z2336,(R Z6410 u98 98),Z2336,Z2336⟩,⟨Z3317,Z6973,Z3317,Z3317⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5060,(R (R Z7682 u58 58) u122 122),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1655 96),Z5744,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2479 112),(R (R Z6592 u58 58) u122 122),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3503,(R Z7117 u61 61),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z156,Z3813,(R Z7336 u41 41),Z156⟩,⟨Z1142,Z5230,(R (R (R Z7840 u58 58) u59 59) u122 122),Z1142⟩,⟨Z1990,Z6056,Z1990,Z1990⟩,⟨Z2778,(R Z6755 u68 68),Z2778,Z2778⟩⟩,⟨⟨Z498,Z4838,Z7474,Z498⟩,⟨(R Z1359 u122 122),Z5359,(R Z1359 u122 122),(R Z1359 u122 122)⟩,⟨Z2219,(R Z6266 u41 41),Z2219,Z2219⟩,⟨(R (R Z3075 u58 58) u59 59),(R (R Z6861 u59 59) u68 68),(R (R Z3075 u58 58) u59 59),(R (R Z3075 u58 58) u59 59)⟩⟩,⟨⟨Z695,Z4977,Z7606,Z695⟩,⟨(R u96 Z1556 96),Z5563,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),(R Z6446 u61 61),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3338,(R Z7002 u41 41),Z3338,Z3338⟩⟩,⟨⟨Z967,Z5078,(R (R Z7746 u59 59) u98 98),Z967⟩,⟨Z1797,Z5795,Z1797,Z1797⟩,⟨(R u113 Z2602 113),(R Z6636 u41 41),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3533,(R Z7154 u41 41),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z287,Z3858,Z7372,Z287⟩,⟨Z1178,Z5264,Z1178,Z1178⟩,⟨Z2019,(R Z6098 u61 61),Z2019,Z2019⟩,⟨Z2816,(R (R Z6786 u41 41) u68 68),Z2816,Z2816⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4916,Z7504,(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5381,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2253 48),(R Z6322 u41 41),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3157 u121 121),(R (R (R Z6883 u59 59) u61 61) u68 68),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z736,Z5003,(R Z7644 u98 98),Z736⟩,⟨(R u32 Z1582 32),Z5610,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2402 48),(R (R Z6482 u58 58) u122 122),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3397,(R (R (R Z7034 u58 58) u59 59) u122 122),Z3397,Z3397⟩⟩,⟨⟨Z1016,Z5122,Z7770,Z1016⟩,⟨Z1850,Z5862,Z1850,Z1850⟩,⟨(R (R Z2651 u50 50) u51 51),Z6674,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3618,(R Z7205 u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3881,(R (R (R Z7395 u58 58) u59 59) u122 122),(R (R Z326 u3 3) u5 5)⟩,⟨Z1199,Z5290,Z1199,Z1199⟩,⟨(R u112 Z2058 112),(R Z6144 u41 41),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2837,(R Z6814 u68 68),Z2837,Z2837⟩⟩,⟨⟨Z607,Z4936,(R (R Z7543 u58 58) u122 122),Z607⟩,⟨Z1466,Z5422,Z1466,Z1466⟩,⟨Z2292,Z6356,Z2292,Z2292⟩,⟨Z3250,(R (R Z6929 u58 58) u122 122),Z3250,Z3250⟩⟩,⟨⟨Z772,Z5030,(R Z7660 u41 41),Z772⟩,⟨(R u32 Z1633 32),Z5692,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2436 112),(R (R (R Z6559 u58 58) u98 98) u122 122),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3452,Z7083,Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5149,(R (R Z7791 u58 58) u122 122),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1905,(R Z5974 u68 68),Z1905,Z1905⟩,⟨Z2678,(R Z6713 u68 68),Z2678,Z2678⟩,⟨Z3663,(R (R Z7250 u41 41) u98 98),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3739,(R Z7306 u61 61),(R u1 Z45 1)⟩,⟨Z1126,Z5200,(R (R (R Z7820 u41 41) u58 58) u122 122),Z1126⟩,⟨Z1966,(R (R Z6024 u59 59) u68 68),Z1966,Z1966⟩,⟨Z2763,(R (R Z6738 u68 68) u98 98),Z2763,Z2763⟩⟩,⟨⟨Z383,Z4776,(R Z7449 u98 98),Z383⟩,⟨(R u57 (R u25 Z1267 25) 57),Z5342,(R u57 (R u25 Z1267 25) 57),(R u57 (R u25 Z1267 25) 57)⟩,⟨(R (R Z2161 u41 41) u58 58),(R Z6206 u41 41),(R (R Z2161 u41 41) u58 58),(R (R Z2161 u41 41) u58 58)⟩,⟨Z3035,(R Z6848 u68 68),Z3035,Z3035⟩⟩,⟨⟨(R Z668 u69 69),Z4960,(R (R Z7575 u58 58) u122 122),(R Z668 u69 69)⟩,⟨(R u32 Z1522 32),Z5543,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2340,Z6418,Z2340,Z2340⟩,⟨Z3321,Z6977,Z3321,Z3321⟩⟩,⟨⟨Z927,Z5064,(R (R Z7687 u59 59) u61 61),Z927⟩,⟨Z1723,Z5758,Z1723,Z1723⟩,⟨(R u112 Z2483 112),(R Z6602 u41 41),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3512,(R (R (R Z7134 u58 58) u98 98) u122 122),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z161,Z3821,(R Z7354 u98 98),Z161⟩,⟨Z1148,Z5241,(R Z7844 u59 59),Z1148⟩,⟨Z1997,Z6068,Z1997,Z1997⟩,⟨Z2782,(R (R Z6763 u61 61) u68 68),Z2782,Z2782⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4860,(R (R Z7480 u58 58) u122 122),(R (R Z507 u66 66) u73 73)⟩,⟨(R u25 Z1372 25),Z5365,(R u25 Z1372 25),(R u25 Z1372 25)⟩,⟨Z2229,Z6280,Z2229,Z2229⟩,⟨Z3087,(R (R (R Z6867 u41 41) u59 59) u68 68),Z3087,Z3087⟩⟩,⟨⟨Z704,Z4983,(R Z7610 u59 59),Z704⟩,⟨(R u96 Z1560 96),Z5581,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2364 48),Z6458,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3352,(R (R Z7006 u58 58) u122 122),Z3352,Z3352⟩⟩,⟨⟨(R u67 Z972 67),Z5085,(R Z7755 u98 98),(R u67 Z972 67)⟩,⟨Z1808,Z5812,Z1808,Z1808⟩,⟨(R u113 Z2612 113),(R (R (R Z6644 u41 41) u58 58) u122 122),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3542,(R (R Z7160 u58 58) u122 122),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3863,(R Z7376 u61 61),(R (R Z295 u66 66) u69 69)⟩,⟨Z1186,Z5268,Z1186,Z1186⟩,⟨Z2025,Z6114,Z2025,Z2025⟩,⟨Z2822,(R Z6793 u68 68),Z2822,Z2822⟩⟩,⟨⟨(R u67 Z555 67),Z4924,(R Z7523 u98 98),(R u67 Z555 67)⟩,⟨(R u32 Z1431 32),Z5390,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2260 48),Z6332,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3184 u58 58),Z6892,(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z740,Z5012,(R Z7648 u98 98),Z740⟩,⟨(R u96 Z1602 96),Z5653,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2407 48),(R Z6490 u61 61),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3425,(R Z7046 u41 41),Z3425,Z3425⟩⟩,⟨⟨Z1024,Z5133,(R Z7774 u59 59),Z1024⟩,⟨(R (R Z1867 u68 68) u98 98),Z5879,(R (R Z1867 u68 68) u98 98),(R (R Z1867 u68 68) u98 98)⟩,⟨Z2664,(R Z6686 u61 61),Z2664,Z2664⟩,⟨Z3633,Z7223,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z334,Z3886,(R (R Z7408 u58 58) u122 122),Z334⟩,⟨(R u32 Z1216 32),Z5305,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2067 112),Z6152,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2841,(R Z6821 u68 68),Z2841,Z2841⟩⟩,⟨⟨(R Z617 u68 68),Z4940,(R (R Z7551 u41 41) u61 61),(R Z617 u68 68)⟩,⟨Z1500,Z5453,Z1500,Z1500⟩,⟨(R (R Z2316 u41 41) u61 61),Z6368,(R (R Z2316 u41 41) u61 61),(R (R Z2316 u41 41) u61 61)⟩,⟨Z3260,Z6946,Z3260,Z3260⟩⟩,⟨⟨Z777,Z5034,(R (R Z7664 u58 58) u122 122),Z777⟩,⟨(R u96 Z1643 96),Z5706,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2458 48),(R (R Z6568 u61 61) u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3458,(R (R Z7092 u58 58) u122 122),Z3458,Z3458⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5160,(R (R (R Z7795 u58 58) u61 61) u122 122),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z5982 u68 68),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u113 Z2712 113),(R Z6717 u68 68),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3670,(R (R Z7255 u59 59) u98 98),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3760,Z7316,(R u67 (R u65 Z127 65) 67)⟩,⟨Z1131,Z5205,(R (R (R Z7827 u41 41) u58 58) u122 122),Z1131⟩,⟨(R Z1973 u98 98),Z6034,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨Z2770,(R Z6742 u68 68),Z2770,Z2770⟩⟩,⟨⟨(R Z404 u68 68),Z4793,Z7455,(R Z404 u68 68)⟩,⟨(R u25 Z1315 25),Z5347,(R u25 Z1315 25),(R u25 Z1315 25)⟩,⟨(R (R Z2183 u98 98) u122 122),Z6238,(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨Z3045,(R Z6852 u68 68),Z3045,Z3045⟩⟩,⟨⟨Z676,Z4969,(R Z7593 u98 98),Z676⟩,⟨(R u32 Z1532 32),Z5547,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2344,Z6426,Z2344,Z2344⟩,⟨Z3325,(R Z6992 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5069,(R (R (R Z7738 u58 58) u98 98) u122 122),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5767,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u113 Z2506 113),Z6614,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3521,(R (R Z7142 u58 58) u122 122),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z258,Z3826,(R (R Z7360 u59 59) u98 98),Z258⟩,⟨Z1162,Z5253,(R (R (R Z7849 u58 58) u59 59) u122 122),Z1162⟩,⟨Z2006,Z6078,Z2006,Z2006⟩,⟨Z2787,(R Z6770 u68 68),Z2787,Z2787⟩⟩,⟨⟨Z512,Z4903,(R (R (R Z7487 u58 58) u61 61) u122 122),Z512⟩,⟨Z1406,Z5373,Z1406,Z1406⟩,⟨Z2237,(R Z6288 u59 59),Z2237,Z2237⟩,⟨Z3141,(R (R Z6873 u61 61) u68 68),Z3141,Z3141⟩⟩,⟨⟨Z715,Z4993,(R (R Z7620 u58 58) u122 122),Z715⟩,⟨(R u32 Z1574 32),Z5586,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2378 112),(R Z6465 u41 41),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3384,Z7011,Z3384,Z3384⟩⟩,⟨⟨Z989,Z5097,(R (R (R Z7760 u58 58) u98 98) u122 122),Z989⟩,⟨Z1818,Z5816,Z1818,Z1818⟩,⟨(R u113 Z2616 113),Z6656,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3560,(R Z7169 u61 61),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z300,Z3873,(R (R Z7385 u58 58) u122 122),Z300⟩,⟨Z1190,Z5272,Z1190,Z1190⟩,⟨Z2029,Z6122,Z2029,Z2029⟩,⟨Z2829,(R Z6798 u68 68),Z2829,Z2829⟩⟩,⟨⟨Z565,Z4928,(R (R Z7529 u59 59) u98 98),Z565⟩,⟨(R u96 Z1445 96),Z5397,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2274 112),(R (R Z6340 u58 58) u122 122),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3211,(R Z6899 u59 59),Z3211,Z3211⟩⟩,⟨⟨Z749,Z5016,Z7652,Z749⟩,⟨(R u96 Z1606 96),Z5666,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2428 112),(R Z6538 u98 98),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3436,Z7059,Z3436,Z3436⟩⟩,⟨⟨Z1037,Z5140,(R (R (R Z7779 u41 41) u58 58) u122 122),Z1037⟩,⟨Z1871,(R Z5951 u61 61),Z1871,Z1871⟩,⟨Z2670,(R Z6696 u59 59),Z2670,Z2670⟩,⟨Z3642,Z7229,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z346,Z4743,(R (R Z7420 u58 58) u122 122),Z346⟩,⟨(R u96 Z1232 96),Z5313,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2074 112),(R (R Z6160 u58 58) u122 122),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2867,(R Z6825 u68 68),Z2867,Z2867⟩⟩,⟨⟨Z628,Z4944,Z7557,Z628⟩,⟨Z1507,Z5473,Z1507,Z1507⟩,⟨Z2328,Z6380,Z2328,Z2328⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z6956 u58 58) u122 122),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5044,(R Z7669 u41 41),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1647 96),Z5712,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2471 48),(R Z6576 u41 41),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3488,Z7099,Z3488,Z3488⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5178,Z7804,(R (R Z1094 u69 69) u81 81)⟩,⟨Z1929,(R Z5996 u68 68),Z1929,Z1929⟩,⟨(R u113 Z2719 113),(R Z6722 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3677,(R (R Z7262 u58 58) u122 122),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3708,(R (R (R Z7275 u41 41) u58 58) u122 122),(R u1 Z38 1)⟩,⟨Z1105,Z5193,(R (R Z7812 u58 58) u122 122),Z1105⟩,⟨Z1948,(R Z6008 u68 68),Z1948,Z1948⟩,⟨Z2734,(R (R (R Z6728 u58 58) u68 68) u122 122),Z2734,Z2734⟩⟩,⟨⟨Z360,Z4763,Z7429,Z360⟩,⟨(R u96 Z1242 96),Z5330,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2131 u73 73) u97 97),Z6174,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2890,(R (R Z6840 u68 68) u98 98),Z2890,Z2890⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4949,(R Z7563 u61 61),(R (R Z644 u5 5) u9 9)⟩,⟨(R Z1515 u89 89),Z5511,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2333,(R Z6396 u59 59),Z2333,Z2333⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6968 u58 58) u122 122),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z883,Z5057,Z7678,Z883⟩,⟨(R u96 Z1652 96),Z5728,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2476 112),Z6586,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3498,Z7110,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z152,Z3793,Z7324,Z152⟩,⟨Z1139,Z5224,(R (R Z7837 u58 58) u122 122),Z1139⟩,⟨Z1980,Z6050,Z1980,Z1980⟩,⟨Z2775,(R Z6748 u68 68),Z2775,Z2775⟩⟩,⟨⟨Z472,Z4817,(R (R Z7465 u58 58) u122 122),Z472⟩,⟨(R Z1354 u89 89),Z5356,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R (R Z2215 u41 41) u59 59),Z6258,(R (R Z2215 u41 41) u59 59),(R (R Z2215 u41 41) u59 59)⟩,⟨Z3050,(R Z6858 u68 68),Z3050,Z3050⟩⟩,⟨⟨Z692,Z4974,Z7601,Z692⟩,⟨(R u96 Z1547 96),Z5558,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2351 48),(R (R Z6440 u58 58) u122 122),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3333,(R (R Z6999 u59 59) u98 98),Z3333,Z3333⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5074,(R Z7743 u98 98),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5788,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2552 113),(R Z6624 u59 59),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3528,(R Z7150 u59 59),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z267,Z3831,Z7366,Z267⟩,⟨Z1173,Z5261,Z1173,Z1173⟩,⟨Z2016,(R (R Z6090 u58 58) u122 122),Z2016,Z2016⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z6780 u68 68),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4911,(R Z7494 u41 41),(R (R Z533 u3 3) u9 9)⟩,⟨Z1413,Z5378,Z1413,Z1413⟩,⟨(R u48 Z2247 48),Z6300,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3154 u121 121),(R (R Z6880 u61 61) u68 68),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z723,Z4999,(R (R (R Z7631 u58 58) u61 61) u122 122),Z723⟩,⟨(R u32 Z1579 32),Z5596,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2389 112),Z6476,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3393,(R (R Z7024 u58 58) u122 122),Z3393,Z3393⟩⟩,⟨⟨Z1005,Z5107,(R (R (R (R Z7766 u58 58) u59 59) u98 98) u122 122),Z1005⟩,⟨Z1828,Z5837,Z1828,Z1828⟩,⟨Z2646,(R Z6668 u59 59),Z2646,Z2646⟩,⟨Z3615,(R Z7178 u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3878,(R Z7391 u61 61),(R (R Z321 u3 3) u5 5)⟩,⟨Z1196,Z5284,Z1196,Z1196⟩,⟨(R u48 Z2047 48),Z6138,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2834,(R (R Z6808 u68 68) u98 98),Z2834,Z2834⟩⟩,⟨⟨Z591,Z4933,(R Z7538 u61 61),Z591⟩,⟨(R u96 Z1456 96),Z5414,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2285 112),Z6350,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3236 u59 59),(R (R Z6914 u58 58) u122 122),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z765,Z5021,(R (R Z7657 u58 58) u122 122),Z765⟩,⟨(R u32 Z1628 32),Z5679,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2433 112),(R Z6556 u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3446,Z7077,Z3446,Z3446⟩⟩,⟨⟨Z1044,Z5145,Z7787,Z1044⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z5966 u68 68),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2675,(R (R (R Z6706 u58 58) u61 61) u122 122),Z2675,Z2675⟩,⟨Z3654,(R (R Z7235 u58 58) u122 122),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3724,Z7298,(R u1 Z42 1)⟩,⟨Z1121,Z5197,(R (R (R Z7816 u58 58) u61 61) u122 122),Z1121⟩,⟨Z1958,(R (R (R Z6018 u58 58) u68 68) u122 122),Z1958,Z1958⟩,⟨Z2754,(R Z6734 u68 68),Z2754,Z2754⟩⟩,⟨⟨Z378,Z4773,(R (R Z7446 u41 41) u98 98),Z378⟩,⟨(R u25 Z1255 25),Z5337,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨Z2136,(R Z6194 u98 98),Z2136,Z2136⟩,⟨Z3031,(R (R (R (R Z6845 u58 58) u68 68) u98 98) u122 122),Z3031,Z3031⟩⟩,⟨⟨Z660,Z4956,Z7569,Z660⟩,⟨Z1519,Z5536,Z1519,Z1519⟩,⟨Z2337,(R Z6412 u98 98),Z2337,Z2337⟩,⟨Z3318,Z6974,Z3318,Z3318⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5061,(R Z7684 u61 61),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1656 96),Z5745,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2480 112),(R Z6594 u59 59),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3505,(R Z7129 u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z158,Z3816,(R (R Z7340 u58 58) u122 122),Z158⟩,⟨Z1143,Z5231,(R (R (R Z7841 u58 58) u61 61) u122 122),Z1143⟩,⟨Z1992,(R Z6062 u98 98),Z1992,Z1992⟩,⟨Z2779,(R Z6756 u68 68),Z2779,Z2779⟩⟩,⟨⟨Z501,Z4839,Z7475,Z501⟩,⟨Z1360,Z5360,Z1360,Z1360⟩,⟨Z2223,(R Z6268 u41 41),Z2223,Z2223⟩,⟨(R Z3077 u59 59),(R (R Z6862 u61 61) u68 68),(R Z3077 u59 59),(R Z3077 u59 59)⟩⟩,⟨⟨Z697,Z4978,Z7607,Z697⟩,⟨(R u96 Z1557 96),Z5564,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),(R Z6448 u61 61),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3339,Z7003,Z3339,Z3339⟩⟩,⟨⟨(R u67 Z968 67),Z5080,(R (R Z7747 u61 61) u98 98),(R u67 Z968 67)⟩,⟨(R u67 Z1798 67),Z5798,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u113 Z2603 113),(R Z6638 u41 41),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3534,(R (R (R Z7155 u41 41) u58 58) u122 122),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z289,Z3859,Z7373,Z289⟩,⟨Z1181,Z5265,Z1181,Z1181⟩,⟨Z2020,(R Z6100 u61 61),Z2020,Z2020⟩,⟨Z2817,(R Z6789 u68 68),Z2817,Z2817⟩⟩,⟨⟨(R u67 Z543 67),Z4921,Z7506,(R u67 Z543 67)⟩,⟨(R u32 Z1425 32),Z5386,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2254 48),(R Z6324 u41 41),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3158,Z6887,Z3158,Z3158⟩⟩,⟨⟨Z737,Z5004,(R (R Z7645 u41 41) u98 98),Z737⟩,⟨(R u96 Z1599 96),Z5611,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2403 48),(R (R Z6484 u58 58) u122 122),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3399,(R (R (R Z7035 u58 58) u61 61) u122 122),Z3399,Z3399⟩⟩,⟨⟨Z1017,Z5127,Z7771,Z1017⟩,⟨Z1852,Z5870,Z1852,Z1852⟩,⟨(R (R Z2652 u50 50) u51 51),Z6676,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3619,(R Z7213 u59 59),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3883,(R (R (R Z7396 u58 58) u61 61) u122 122),(R u67 Z331 67)⟩,⟨Z1200,Z5298,Z1200,Z1200⟩,⟨(R u112 Z2061 112),Z6146,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2838,(R (R (R Z6815 u58 58) u68 68) u122 122),Z2838,Z2838⟩⟩,⟨⟨(R Z612 u68 68),Z4937,(R Z7544 u59 59),(R Z612 u68 68)⟩,⟨(R u25 Z1477 25),Z5423,(R u25 Z1477 25),(R u25 Z1477 25)⟩,⟨Z2295,(R Z6362 u98 98),Z2295,Z2295⟩,⟨Z3252,(R Z6936 u98 98),Z3252,Z3252⟩⟩,⟨⟨Z773,Z5031,Z7661,Z773⟩,⟨(R u32 Z1635 32),Z5697,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2437 112),(R (R (R Z6560 u58 58) u98 98) u122 122),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3454,(R Z7085 u98 98),Z3454,Z3454⟩⟩,⟨⟨Z1070,Z5152,(R Z7792 u59 59),Z1070⟩,⟨Z1911,(R Z5976 u68 68),Z1911,Z1911⟩,⟨Z2679,(R Z6714 u68 68),Z2679,Z2679⟩,⟨Z3665,(R Z7251 u98 98),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨Z61,Z3756,(R Z7310 u98 98),Z61⟩,⟨Z1127,Z5201,(R Z7823 u41 41),Z1127⟩,⟨Z1970,(R (R Z6026 u61 61) u68 68),Z1970,Z1970⟩,⟨Z2764,(R Z6739 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R Z400 u68 68),Z4779,(R (R (R Z7450 u58 58) u98 98) u122 122),(R Z400 u68 68)⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z5344,(R u25 (R (R Z1275 u9 9) u17 17) 25),(R u25 (R (R Z1275 u9 9) u17 17) 25)⟩,⟨(R Z2162 u58 58),Z6212,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3042,(R (R Z6849 u41 41) u68 68),Z3042,Z3042⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4966,(R Z7589 u98 98),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1523 32),Z5544,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2341,Z6420,Z2341,Z2341⟩,⟨Z3322,Z6978,Z3322,Z3322⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5065,(R Z7733 u98 98),(R (R Z930 u66 66) u81 81)⟩,⟨Z1725,Z5760,Z1725,Z1725⟩,⟨(R u112 Z2484 112),Z6606,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3515,Z7137,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3823,(R (R Z7355 u41 41) u98 98),(R Z164 u3 3)⟩,⟨Z1155,Z5242,(R Z7845 u61 61),Z1155⟩,⟨Z1999,Z6070,Z1999,Z1999⟩,⟨Z2783,(R Z6765 u68 68),Z2783,Z2783⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4868,(R Z7482 u61 61),(R (R Z509 u66 66) u73 73)⟩,⟨(R u25 Z1374 25),Z5366,(R u25 Z1374 25),(R u25 Z1374 25)⟩,⟨Z2230,(R (R Z6282 u58 58) u122 122),Z2230,Z2230⟩,⟨(R Z3101 u122 122),(R Z6870 u68 68),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z705,Z4985,(R Z7611 u61 61),Z705⟩,⟨(R u96 Z1561 96),Z5582,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2375 112),Z6460,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3372,(R Z7007 u59 59),Z3372,Z3372⟩⟩,⟨⟨(R u67 Z979 67),Z5087,(R (R (R Z7756 u58 58) u98 98) u122 122),(R u67 Z979 67)⟩,⟨(R u67 Z1809 67),Z5813,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u113 Z2613 113),(R (R Z6648 u41 41) u59 59),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3553,(R (R Z7164 u58 58) u122 122),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3864,(R Z7378 u41 41),(R (R Z296 u66 66) u69 69)⟩,⟨Z1187,Z5269,Z1187,Z1187⟩,⟨Z2026,Z6116,Z2026,Z2026⟩,⟨Z2823,(R Z6794 u68 68),Z2823,Z2823⟩⟩,⟨⟨(R u67 Z556 67),Z4925,(R Z7526 u98 98),(R u67 Z556 67)⟩,⟨(R u32 Z1432 32),Z5391,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2261 48),Z6334,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3207 u122 122),(R Z6894 u41 41),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z741,Z5013,(R (R (R Z7649 u58 58) u98 98) u122 122),Z741⟩,⟨(R u96 Z1603 96),Z5658,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2409 48),(R Z6492 u61 61),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3427,Z7048,Z3427,Z3427⟩⟩,⟨⟨Z1028,Z5137,(R Z7775 u61 61),Z1028⟩,⟨(R (R Z1868 u68 68) u98 98),Z5883,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨Z2665,(R Z6688 u61 61),Z2665,Z2665⟩,⟨Z3635,(R Z7225 u59 59),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z4734,(R Z7409 u59 59),(R u67 Z343 67)⟩,⟨(R u32 Z1218 32),Z5306,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2070 112),Z6154,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2864,(R (R Z6822 u41 41) u68 68),Z2864,Z2864⟩⟩,⟨⟨Z618,Z4941,Z7553,Z618⟩,⟨Z1501,Z5454,Z1501,Z1501⟩,⟨(R (R Z2318 u41 41) u61 61),Z6370,(R (R Z2318 u41 41) u61 61),(R (R Z2318 u41 41) u61 61)⟩,⟨Z3261,Z6947,Z3261,Z3261⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5035,(R Z7665 u59 59),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1644 96),Z5707,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2462 48),Z6570,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3460,(R Z7093 u59 59),Z3460,Z3460⟩⟩,⟨⟨(R Z1090 u81 81),Z5164,(R Z7797 u41 41),(R Z1090 u81 81)⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z5990 u68 68) u98 98),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u113 Z2713 113),(R Z6718 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3671,(R (R Z7256 u61 61) u98 98),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3761,(R (R Z7317 u58 58) u122 122),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1133,Z5211,(R (R (R (R Z7830 u41 41) u58 58) u59 59) u122 122),Z1133⟩,⟨Z1974,Z6036,Z1974,Z1974⟩,⟨Z2771,(R Z6743 u68 68),Z2771,Z2771⟩⟩,⟨⟨(R Z405 u68 68),Z4799,Z7456,(R Z405 u68 68)⟩,⟨Z1324,Z5349,Z1324,Z1324⟩,⟨(R (R Z2188 u98 98) u122 122),Z6242,(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨(R Z3046 u121 121),(R (R (R Z6853 u58 58) u68 68) u122 122),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z677,Z4970,(R (R (R Z7594 u58 58) u98 98) u122 122),Z677⟩,⟨(R u32 Z1533 32),Z5548,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2345,Z6428,Z2345,Z2345⟩,⟨Z3326,(R Z6993 u98 98),Z3326,Z3326⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5070,(R (R Z7739 u59 59) u98 98),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5775,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u113 Z2507 113),Z6616,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3522,(R Z7144 u61 61),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z261,Z3827,(R (R Z7361 u61 61) u98 98),Z261⟩,⟨Z1164,Z5257,(R (R (R Z7850 u58 58) u61 61) u122 122),Z1164⟩,⟨Z2007,Z6080,Z2007,Z2007⟩,⟨Z2795,(R Z6771 u68 68),Z2795,Z2795⟩⟩,⟨⟨Z518,Z4904,Z7489,Z518⟩,⟨(R Z1407 u89 89),Z5374,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2238,(R Z6290 u61 61),Z2238,Z2238⟩,⟨Z3147,(R (R (R Z6875 u58 58) u68 68) u122 122),Z3147,Z3147⟩⟩,⟨⟨Z716,Z4994,(R (R Z7624 u58 58) u122 122),Z716⟩,⟨(R u32 Z1575 32),Z5588,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2385 112),(R Z6466 u41 41),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3385,Z7012,Z3385,Z3385⟩⟩,⟨⟨Z991,Z5100,(R (R Z7762 u61 61) u98 98),Z991⟩,⟨Z1819,Z5832,Z1819,Z1819⟩,⟨(R u113 Z2617 113),Z6660,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3564,(R (R (R Z7170 u58 58) u59 59) u122 122),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z308,Z3874,(R Z7386 u59 59),Z308⟩,⟨Z1192,Z5274,Z1192,Z1192⟩,⟨(R u48 Z2035 48),Z6124,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2830,(R Z6802 u68 68),Z2830,Z2830⟩⟩,⟨⟨Z567,Z4929,(R (R Z7530 u61 61) u98 98),Z567⟩,⟨(R u96 Z1446 96),Z5403,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2275 112),(R Z6342 u59 59),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3232 u59 59) u61 61),Z6903,(R (R Z3232 u59 59) u61 61),(R (R Z3232 u59 59) u61 61)⟩⟩,⟨⟨Z761,Z5017,(R Z7653 u41 41),Z761⟩,⟨(R u96 Z1607 96),Z5667,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2429 112),(R Z6539 u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3437,Z7060,Z3437,Z3437⟩⟩,⟨⟨(R Z1038 u68 68),Z5141,(R (R Z7780 u41 41) u59 59),(R Z1038 u68 68)⟩,⟨Z1873,(R Z5954 u68 68),Z1873,Z1873⟩,⟨Z2671,(R Z6698 u61 61),Z2671,Z2671⟩,⟨Z3644,Z7230,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4751,(R Z7422 u61 61),(R Z350 u69 69)⟩,⟨(R u96 Z1235 96),Z5317,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2076 112),(R Z6162 u59 59),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2869,(R (R (R Z6826 u58 58) u68 68) u122 122),Z2869,Z2869⟩⟩,⟨⟨Z634,Z4945,(R (R Z7558 u58 58) u122 122),Z634⟩,⟨Z1508,Z5480,Z1508,Z1508⟩,⟨Z2329,Z6384,Z2329,Z2329⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6957 u59 59),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5046,(R (R (R Z7670 u41 41) u58 58) u122 122),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1648 96),Z5714,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2472 112),Z6578,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3489,(R (R Z7104 u58 58) u122 122),Z3489,Z3489⟩⟩,⟨⟨Z1095,Z5183,(R (R Z7805 u58 58) u122 122),Z1095⟩,⟨Z1930,(R Z5998 u68 68),Z1930,Z1930⟩,⟨(R u113 Z2720 113),(R Z6723 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3679,Z7266,Z3679,Z3679⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34142 ok34142)
