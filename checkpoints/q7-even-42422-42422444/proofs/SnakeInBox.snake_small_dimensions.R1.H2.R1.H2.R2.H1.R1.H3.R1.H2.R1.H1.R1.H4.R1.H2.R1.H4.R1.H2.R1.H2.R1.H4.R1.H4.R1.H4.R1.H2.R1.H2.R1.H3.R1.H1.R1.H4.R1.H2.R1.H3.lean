import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s36392 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3162411) (lf 9076563786369625047076) (lf 1106053)) (node (lf 1035927981128999046) (lf 7600815248872875294748) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 179226167328839) (lf 9372062998708729348180) (lf 179226167328839) (lf 179226167328839)) (node (lf 1827037) (lf 7231889363602151653384) (lf 1827037) (lf 1827037))) (node (node (lf 42334217805837) (lf 3342691) (lf 8560199085085080240196) (lf 42334217805837)) (node (lf 3288719399) (lf 8043564129339985739806) (lf 3288719399) (lf 3288719399)) (node (lf 14027432139) (lf 725164211931660302) (lf 14027432139) (lf 14027432139)) (node (lf 876587) (lf 7453232280287582666764) (lf 876587) (lf 876587))) (node (node (lf 6493974569610265067656) (lf 6198790635077291409424) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16577454263) (lf 7896134297435675148328) (lf 16577454263) (lf 16577454263)) (node (lf 6107619411) (lf 765702107411333156) (lf 6107619411) (lf 6107619411)) (node (lf 69827109511255) (lf 7305676343195658960910) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 85837127537679366701088780) (lf 7896125277042280857616) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4228309023) (lf 9298239972726016966702) (lf 4228309023) (lf 4228309023)) (node (lf 16711884953) (lf 1157560357452955718) (lf 16711884953) (lf 16711884953)) (node (lf 1056895) (lf 1044946171204288532) (lf 1056895) (lf 1056895)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 7231889380094826070054) (lf 11208302727)) (node (lf 101716168335497) (lf 9297942725255005323292) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333745223) (lf 725157614459142152) (lf 57730333745223) (lf 57730333745223)) (node (lf 23757471850) (lf 7748542312855034740744) (lf 23757471850) (lf 23757471850))) (node (node (lf 6346382602072256233604) (lf 3506545) (lf 9002956974950468698186) (lf 6346382602072256233604)) (node (lf 792729753094504590) (lf 7600977379558972555294) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1695823) (lf 1157540562485264398) (lf 1695823) (lf 1695823)) (node (lf 7584178255) (lf 7453376395475658784780) (lf 7584178255) (lf 7584178255))) (node (node (lf 12282224793) (lf 7895909104260166680592) (lf 12282224793) (lf 12282224793)) (node (lf 12416639129) (lf 9298239969427482083368) (lf 12416639129) (lf 12416639129)) (node (lf 134704738771155) (lf 1157518573862993958) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204310323415) (lf 9002956941965119864846) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14966579355) (lf 7600770210677578252312) (lf 14966579355) (lf 14966579355)) (node (lf 516153) (lf 8855364996966898057270) (lf 516153) (lf 516153)) (node (lf 120410684874907) (lf 1157560359734657128) (lf 120410684874907) (lf 120410684874907)) (node (lf 3514795) (lf 9076536759274302636058) (lf 3514795) (lf 3514795)))) (node (node (node (lf 92918464454791) (lf 3490121) (lf 9002920926362240368678) (lf 92918464454791)) (node (lf 1342104577880981547) (lf 8043699236229295472668) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 128107668906181) (lf 1157536164036034568) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257863) (lf 738667307118788620) (lf 15638257863) (lf 15638257863))) (node (node (lf 96216999387275) (lf 3473785) (lf 96216999387275) (lf 96216999387275)) (node (lf 16174686383) (lf 7527046293573482151976) (lf 16174686383) (lf 16174686383)) (node (lf 8191291231262545068174) (lf 111061479538708) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16174948529) (lf 747675606019375118) (lf 16174948529) (lf 16174948529))) (node (node (lf 10330573028833030774804) (lf 7822176171160722800656) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12819325099) (lf 7600869301964008489006) (lf 12819325099) (lf 12819325099)) (node (lf 119311441748167) (lf 882798996258062378) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554793) (lf 909817289648668692) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1315079681447624741) (lf 7822230218754297856024) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1515697) (lf 9371864833728054919240) (lf 1515697) (lf 1515697)) (node (lf 16980353243) (lf 738665108095533064) (lf 16980353243) (lf 16980353243)) (node (lf 3490065) (lf 7305793443383040573466) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7379454317793767399556) (lf 3359063) (lf 9002902914162754109482) (lf 7379454317793767399556)) (node (lf 11068316686594672459788) (lf 6346436652957855711262) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1486246157188956235) (lf 765700456734605324) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 132506789404873) (lf 7748326142271943819276) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (node (lf 16443187381) (lf 7822239234749645635624) (lf 16443187381) (lf 16443187381)) (node (lf 14027448525) (lf 882794047985975322) (lf 14027448525) (lf 14027448525)) (node (lf 13724936103172250681396) (lf 8559982882616152113166) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 6107389979) (lf 8043564121643404345360) (lf 6107389979) (lf 6107389979)) (node (lf 8389107741) (lf 7822347324439237607470) (lf 8389107741) (lf 8389107741)) (node (lf 5973401625) (lf 1157533969039278148) (lf 5973401625) (lf 5973401625)) (node (lf 2072701) (lf 945849385739436052) (lf 2072701) (lf 2072701))) (node (node (lf 1368103) (lf 9372026936926361485336) (lf 1368103) (lf 1368103)) (node (lf 178126521434181) (lf 9372026965513663807564) (lf 178126521434181) (lf 178126521434181)) (node (lf 8523603999) (lf 7748326140072920563720) (lf 8523603999) (lf 8523603999)) (node (lf 3522847) (lf 9002956948562189631514) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3326251) (lf 9002893903664964468772) (lf 1597575)) (node (lf 57727112241189) (lf 9297915703657241051164) (lf 57727112241189) (lf 57727112241189)) (node (lf 127008023060679) (lf 9372026971011221946454) (lf 127008023060679) (lf 127008023060679)) (node (lf 1826977) (lf 8560054936911655288840) (lf 1826977) (lf 1826977))) (node (node (lf 1207006484530167821) (lf 3309929) (lf 9076743947946906239044) (lf 1207006484530167821)) (node (lf 3154468879) (lf 7379517371482252951582) (lf 3154468879) (lf 3154468879)) (node (lf 112713566560397) (lf 747686058359308302) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980517037) (lf 9076545758776975998988) (lf 16980517037) (lf 16980517037))) (node (node (lf 221205) (lf 7379382255796850196496) (lf 221205) (lf 221205)) (node (lf 12819292327) (lf 9371873823335123632168) (lf 12819292327) (lf 12819292327)) (node (lf 120410953392339) (lf 891802896977936420) (lf 120410953392339) (lf 120410953392339)) (node (lf 69826975260727) (lf 9076563774274997141518) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 103914386186381) (lf 8855391997673941401616) (lf 103914386186381) (lf 103914386186381)) (node (lf 8523341855) (lf 9372080992216517935150) (lf 8523341855) (lf 8523341855)) (node (lf 12765570287955625000986) (lf 1157552661139882058) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2105599) (lf 1098993765584617492) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 9002776811174164250662) (lf 13355835527)) (node (lf 101716168319113) (lf 7822239228152575868956) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 738678858701897736) (lf 57729259970569) (lf 57729259970569)) (node (lf 15436906690) (lf 8560235080896750436360) (lf 15436906690) (lf 15436906690))) (node (node (lf 7527046286980775231620) (lf 3277173) (lf 9003056058540317540434) (lf 7527046286980775231620)) (node (lf 1450033) (lf 8043735266125826129950) (lf 1450033) (lf 1450033)) (node (lf 5302214671) (lf 1157559254183215118) (lf 5302214671) (lf 5302214671)) (node (lf 7583948847) (lf 9076689873965052117004) (lf 7583948847) (lf 7583948847))) (node (node (lf 12282224775) (lf 6420178585559972954128) (lf 12282224775) (lf 12282224775)) (node (lf 16711622837) (lf 9372080988917983051816) (lf 16711622837) (lf 16711622837)) (node (lf 134704738771141) (lf 1157533967026012198) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144050661371723990) (lf 747682203089190932) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 122608365592719) (lf 6420223625954293252120) (lf 122608365592719) (lf 122608365592719)) (node (lf 466993) (lf 9298113876334496874550) (lf 466993) (lf 466993)) (node (lf 1810525) (lf 6051162634893771505672) (lf 1810525) (lf 1810525)) (node (lf 3211529) (lf 7453232287984164061210) (lf 3211529) (lf 3211529)))) (node (node (node (lf 92919001325701) (lf 3244363) (lf 9076743931454231822374) (lf 92919001325701)) (node (lf 1342130966965370923) (lf 9298086840443081441308) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 8560262142083443769540) (lf 1098966828892192776) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15503777959) (lf 891789696731086860) (lf 15503777959) (lf 15503777959))) (node (node (lf 96217938927759) (lf 3375485) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879653521) (lf 7527055300772736909352) (lf 11879653521) (lf 11879653521)) (node (lf 999912930287337614) (lf 127554154201108) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7852679251) (lf 909805195020632078) (lf 7852679251) (lf 7852679251))) (node (node (lf 14563877001) (lf 7379472327789397770256) (lf 14563877001) (lf 14563877001)) (node (lf 12819325083) (lf 7822239238048180518958) (lf 12819325083) (lf 12819325083)) (node (lf 122609976631495) (lf 1157533967294447658) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302812360920) (lf 1107975676205760532) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 160532187676709) (lf 7379535382582227583000) (lf 160532187676709) (lf 160532187676709)) (node (lf 2105521) (lf 9371873840927309676616) (lf 2105521) (lf 2105521)) (node (lf 14832803997) (lf 891787497707831304) (lf 14832803997) (lf 14832803997)) (node (lf 3424537) (lf 9002893898167406329882) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13624254603) (lf 3375457) (lf 9002920928561263624234) (lf 13624254603)) (node (lf 95119232770189) (lf 7895963155152276619294) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410282221707) (lf 891801246301208588) (lf 120410282221707) (lf 120410282221707)) (node (lf 128108608430249) (lf 6125057699778824273932) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 26939175854089) (lf 954870334661230632) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702591025317) (lf 9371765736944066543656) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027432137) (lf 909815645750247450) (lf 14027432137) (lf 14027432137)) (node (lf 136905641205973) (lf 7231862345302922264590) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 120409073901723) (lf 7379517363785671557136) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058221) (lf 9150512897748741242926) (lf 12685058221) (lf 12685058221)) (node (lf 8120901705) (lf 1157540566109143108) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025498824769596) (lf 891820483057057812) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 161631296618535) (lf 6862900449926877265948) (lf 161631296618535) (lf 161631296618535)) (node (lf 117111478853765) (lf 8855401038958056620110) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967070879) (lf 6125057697579801018376) (lf 14967070879) (lf 14967070879)) (node (lf 3260709) (lf 9076897047244492931098) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 11074084997) (lf 3359031) (lf 7748542328248197529636) (lf 11074084997)) (node (lf 89464347826477860678582280) (lf 7527046286976412385308) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7896134315035445444742) (lf 9372063014101892137072) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1810593) (lf 7453367386077380771848) (lf 1810593) (lf 1810593))) (node (node (lf 95117487743109) (lf 3285391) (lf 9002920943954426413126) (lf 95117487743109)) (node (lf 97318524510351) (lf 8043618172535514284062) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432133) (lf 1157518572252381198) (lf 14027432133) (lf 14027432133)) (node (lf 15369609389) (lf 9002776796880513089548) (lf 15369609389) (lf 15369609389))) (node (node (lf 1946361877) (lf 7895891089861657165840) (lf 1946361877) (lf 1946361877)) (node (lf 8120639543) (lf 9298113868637915480104) (lf 8120639543) (lf 8120639543)) (node (lf 1744981) (lf 945846087204503585) (lf 1744981) (lf 1744981)) (node (lf 13798705064518622036022) (lf 9076680867865308987406) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 990895282853224588) (lf 6198808653873847435288) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 17114325179) (lf 9150539922645040398388) (lf 17114325179) (lf 17114325179)) (node (lf 121510733373595) (lf 1044950573076250706) (lf 121510733373595) (lf 121510733373595)) (node (lf 3187075) (lf 6125057707475405668378) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3293509) (lf 8560172046994641551398) (lf 1122313)) (node (lf 6789194545579406164104) (lf 7896044218846057807900) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595147973) (lf 765686706262515720) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241445) (lf 5682236762817187397644) (lf 15638241445) (lf 15638241445))) (node (node (lf 43432789811215) (lf 3211639) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583703087) (lf 8855419026968287068190) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300615) (lf 141298250317844) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648386740367212590) (lf 8560235083095773691916) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 100066162573446) (lf 7895918111459421437968) (lf 100066162573446) (lf 100066162573446)) (node (lf 1531963) (lf 7895990184446622285868) (lf 1531963) (lf 1531963)) (node (lf 1098999269854716114) (lf 1157540564095877158) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144050110474928310) (lf 909811792090447892) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 270365) (lf 7822176175558769311768) (lf 270365) (lf 270365)) (node (lf 1564861) (lf 9372026953419035902006) (lf 1564861) (lf 1564861)) (node (lf 6241820749) (lf 9002641686692668473352) (lf 6241820749) (lf 6241820749)) (node (lf 3293453) (lf 9076545766473557393434) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110511187435657) (lf 3457357) (lf 7453367404769078444074) (lf 110511187435657)) (node (lf 102816082649227) (lf 8855401011470265925660) (lf 102816082649227) (lf 102816082649227)) (node (lf 8560262142083443769480) (lf 725157614727577612) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642281) (lf 1098955282677137420) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 113810124955783) (lf 3473789) (lf 113810124955783) (lf 113810124955783)) (node (lf 12483739828) (lf 8855220874082240544808) (lf 12483739828) (lf 12483739828)) (node (lf 7583965263) (lf 135250735710228) (lf 7583965263) (lf 7583965263)) (node (lf 66528306159701) (lf 1107963581577723918) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 32437673631771) (lf 8043555114444149587984) (lf 32437673631771) (lf 32437673631771)) (node (lf 12550758555) (lf 9371765740242601426990) (lf 12550758555) (lf 12550758555)) (node (lf 14430134471) (lf 945849385739436065) (lf 14430134471) (lf 14430134471)) (node (lf 9445854496202495295672) (lf 909818389160312852) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 99517145063557) (lf 8855337958876459368472) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 9371900862525073948744) (lf 1630403) (lf 1630403)) (node (lf 6376087639) (lf 1098953083653881864) (lf 6376087639) (lf 6376087639)) (node (lf 3391773) (lf 8560181047596826542106) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11476885643) (lf 3490145) (lf 9076743933653255077930) (lf 11476885643)) (node (lf 11879686309) (lf 6420241643651337650206) (lf 11879686309) (lf 11879686309)) (node (lf 981896882577490058) (lf 1157540562351046668) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136904835670185) (lf 7453223273088327909388) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 82209907429036952849072136) (lf 1080971124630487086) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1396180759832100919) (lf 7896107275837910876200) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 14027399313) (lf 1044923634571608090) (lf 14027399313) (lf 14027399313)) (node (lf 139104664330421) (lf 8560027918612425900046) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 981886983952629915) (lf 7600959357463881646096) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16980091053) (lf 9150539919346505515054) (lf 16980091053) (lf 16980091053)) (node (lf 14564384969) (lf 1157559257807093828) (lf 14564384969) (lf 14564384969)) (node (lf 2072765) (lf 1098986069003108372) (lf 2072765) (lf 2072765))) (node (node (lf 96218610196615) (lf 8043492070646436053020) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412634141899923931268) (lf 9150666037728258162766) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587343) (lf 7748371176069194350600) (lf 17114587343) (lf 17114587343)) (node (lf 3211559) (lf 9002758795676143108132) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 13221798021) (lf 3506491) (lf 8560235096289913225252) (lf 13221798021)) (node (lf 92919941079177) (lf 7600842270470639566876) (lf 92919941079177) (lf 92919941079177)) (node (lf 1646665) (lf 93469293944874) (lf 1646665) (lf 1646665)) (node (lf 2105553) (lf 7453376393276635529224) (lf 2105553) (lf 2105553))) (node (node (lf 95118293049477) (lf 3408241) (lf 9076743949046417866822) (lf 95118293049477)) (node (lf 105015105904783) (lf 8043681222930297585694) (lf 105015105904783) (lf 105015105904783)) (node (lf 121509793800333) (lf 1157533965415399438) (lf 121509793800333) (lf 121509793800333)) (node (lf 131956697825452) (lf 7748515293456293724172) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 29139004497941) (lf 6420169578360718196752) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639529) (lf 9298122875837170237480) (lf 8120639529) (lf 8120639529)) (node (lf 64327403610181) (lf 1157552658589745188) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204444672183) (lf 9076689875064563744782) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10551960966121102983182) (lf 8855139800492854706200) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 12819226783) (lf 9298059833138968330294) (lf 12819226783) (lf 12819226783)) (node (lf 122610245066907) (lf 1157560358258262098) (lf 122610245066907) (lf 122610245066907)) (node (lf 3350935) (lf 7453223280784909303834) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40134926082057) (lf 3227975) (lf 7748524314949199642662) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 7822320292945868685340) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 119310502125705) (lf 1157532865501102088) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443547845) (lf 7453124193896525578252) (lf 16443547845) (lf 16443547845))) (node (node (lf 1216014782356914191) (lf 3375481) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 7583703057) (lf 9298239963929923944478) (lf 7583703057) (lf 7583703057)) (node (lf 113813078204559) (lf 93469293232148) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584161873) (lf 9076842996352382992396) (lf 7584161873) (lf 7584161873))) (node (node (lf 117659959279750) (lf 6641584550441164013584) (lf 117659959279750) (lf 117659959279750)) (node (lf 12685107355) (lf 8855364991469339918380) (lf 12685107355) (lf 12685107355)) (node (lf 1761367) (lf 1157559255793827878) (lf 1761367) (lf 1761367)) (node (lf 66528440295481) (lf 747687700647411732) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1319069) (lf 7895981166252251250712) (lf 1319069) (lf 1319069)) (node (lf 2105535) (lf 9150566947541339553850) (lf 2105535) (lf 2105535)) (node (lf 6241755165) (lf 6272532570977943535624) (lf 6241755165) (lf 6241755165)) (node (lf 3293455) (lf 7748398207562563272730) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7379382255801213173892) (lf 3424597) (lf 9076680883258471776298) (lf 7379382255801213173892)) (node (lf 102266259726474) (lf 9371927859933582409756) (lf 102266259726474) (lf 102266259726474)) (node (lf 58829174317131) (lf 738678858970333196) (lf 58829174317131) (lf 58829174317131)) (node (lf 1621361844068098088) (lf 6272586616372495335436) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 7600842263877932630150) (lf 3383707) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482805) (lf 7379508369780556333096) (lf 1482805) (lf 1482805)) (node (lf 5436448785) (lf 1157516374034399258) (lf 5436448785) (lf 5436448785)) (node (lf 68727597867061) (lf 7231817309306648477710) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 50031738724379) (lf 7527055287578597376016) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074925) (lf 9150485876150976970798) (lf 4094074925) (lf 4094074925)) (node (lf 9076798002144061571270) (lf 1157552658992398378) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17047716026) (lf 1107976775717404692) (lf 17047716026) (lf 17047716026))) (node (node (lf 1026919682631073957) (lf 7896134288639582126104) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 46734412161093) (lf 9372026963314640552008) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604055) (lf 6272586614173472079880) (lf 8523604055) (lf 8523604055)) (node (lf 3359007) (lf 8560199061995336056858) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1155085) (lf 3195235) (lf 7748524331441874059332) (lf 1155085)) (node (lf 11611185293) (lf 6715398556030482104350) (lf 11611185293) (lf 11611185293)) (node (lf 42336231399437) (lf 1098966829160628236) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150634525732254580904) (lf 9076536751577721241612) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 97316511015049) (lf 1117009268907638868) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416639143) (lf 9298059825442386935848) (lf 12416639143) (lf 12416639143)) (node (lf 5839167571) (lf 1107974029354909722) (lf 5839167571) (lf 5839167571)) (node (lf 1117027413064843444) (lf 7748380186566983991310) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 51129237069845) (lf 9150485859658302554128) (lf 51129237069845) (lf 51129237069845)) (node (lf 4228341807) (lf 9150548926545760272430) (lf 4228341807) (lf 4228341807)) (node (lf 16711885013) (lf 945864784204152902) (lf 16711885013) (lf 16711885013)) (node (lf 17114783935) (lf 1044943972181000212) (lf 17114783935) (lf 17114783935))) (node (node (lf 127005875364007) (lf 6420223628153316507676) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834058006599) (lf 9372081009808703979598) (lf 47834058006599) (lf 47834058006599)) (node (lf 761945) (lf 7231871349203642138632) (lf 761945) (lf 761945)) (node (lf 3326247) (lf 7453250307880231714852) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 1138821) (lf 3195179) (lf 7305793448880598712356) (lf 1138821)) (node (lf 1035927981531652230) (lf 7822176177757792567324) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 118211393167559) (lf 9372081013107238862932) (lf 118211393167559) (lf 118211393167559)) (node (lf 1827033) (lf 7305676339897124077576) (lf 1827033) (lf 1827033))) (node (node (lf 1206988891270283277) (lf 3178857) (lf 9002920942854914785348) (lf 1206988891270283277)) (node (lf 34637770743847) (lf 9371729702649489375262) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912724082829) (lf 1157509776159227918) (lf 114912724082829) (lf 114912724082829)) (node (lf 7181262891) (lf 7748380185467472363532) (lf 7181262891) (lf 7181262891))) (node (node (lf 7674638256168252850316) (lf 6346364587667236257808) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1499303) (lf 8855364989270316662824) (lf 1499303) (lf 1499303)) (node (lf 7718232147) (lf 1157518573728776228) (lf 7718232147) (lf 7718232147)) (node (lf 69827109511223) (lf 7453250295785603809294) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85837127663781805736280084) (lf 7896134284241535614992) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8523341879) (lf 9372026949020989390894) (lf 8523341879) (lf 8523341879)) (node (lf 1794139) (lf 945866983227408458) (lf 1794139) (lf 1794139)) (node (lf 1056893) (lf 1098989367538040852) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 7305676356389798494246) (lf 13355786375)) (node (lf 128104447402121) (lf 7379508363183486566428) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259986953) (lf 1157503178686709768) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892581) (lf 8560199052099731406856) (lf 1892581) (lf 1892581))) (node (node (lf 7526974222789667537028) (lf 3539313) (lf 9076743951245441122378) (lf 7526974222789667537028)) (node (lf 855780697969082510) (lf 8043699237328807100446) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 44535523106831) (lf 1044923633766301710) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584178223) (lf 7748524300655548481548) (lf 7584178223) (lf 7584178223))) (node (node (lf 14429708441) (lf 8855139796094808195088) (lf 14429708441) (lf 14429708441)) (node (lf 16711622839) (lf 9372026945722454507560) (lf 16711622839) (lf 16711622839)) (node (lf 121510330785989) (lf 882796797234806822) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204310323383) (lf 9076743918260092289038) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 122608365592731) (lf 7895918115857467949080) (lf 122608365592731) (lf 122608365592731)) (node (lf 516145) (lf 9298086854736732602422) (lf 516145) (lf 516145)) (node (lf 14698569883) (lf 1157560360539963508) (lf 14698569883) (lf 14698569883)) (node (lf 3547567) (lf 6272640667264605274138) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261111943) (lf 3539273) (lf 9076707902657212792870) (lf 110512261111943)) (node (lf 10994736881380318609451) (lf 7822347314543632957468) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 119310502109321) (lf 945844441561317384) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 747674506507747340) (lf 15638257831) (lf 15638257831))) (node (node (lf 113809185431691) (lf 3539321) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879686313) (lf 8043555127638289121320) (lf 11879686313) (lf 11879686313)) (node (lf 936862535504150670) (lf 141300800765972) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132506789224625) (lf 765690004797292558) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10330573028833030774792) (lf 8043537100045640073232) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325083) (lf 7822230230848925761582) (lf 12819325083) (lf 12819325083)) (node (lf 135804250415315) (lf 1157532867782803498) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554777) (lf 945846087204503572) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1315079681447624741) (lf 7379517368183718068248) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1515681) (lf 8855365006862502707272) (lf 1515681) (lf 1515681)) (node (lf 14832853149) (lf 747672307484491784) (lf 14832853149) (lf 14832853149)) (node (lf 3522833) (lf 7453367395972985421850) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9597722763) (lf 3424599) (lf 9076689890457726533674) (lf 9597722763)) (node (lf 97318390292645) (lf 6420223629252828135454) (lf 97318390292645) (lf 97318390292645)) (node (lf 1486246157188972619) (lf 1157518572118163468) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 132506789404841) (lf 8559982881516640485388) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 9346855575561) (lf 954870333587488792) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058213) (lf 8855256902879259574312) (lf 12685058213) (lf 12685058213)) (node (lf 14027448521) (lf 1157532866709061658) (lf 14027448521) (lf 14027448521)) (node (lf 13724918087124272185396) (lf 9002704740385986658318) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 120409073885339) (lf 9297942718657935556624) (lf 120409073885339) (lf 120409073885339)) (node (lf 12685107381) (lf 7896134300734210031662) (lf 12685107381) (lf 12685107381)) (node (lf 5973385289) (lf 909834887673495620) (lf 5973385289) (lf 5973385289)) (node (lf 1711438235534524508) (lf 1044928579017981972) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 30239724216359) (lf 9372080980121890029592) (lf 30239724216359) (lf 30239724216359)) (node (lf 178126521466949) (lf 9372062994310682837068) (lf 178126521466949) (lf 178126521466949)) (node (lf 14967070935) (lf 8559982879317617229832) (lf 14967070935) (lf 14967070935)) (node (lf 3178789) (lf 9076743924857162055706) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597579) (lf 3391789) (lf 9076680879959936892964) (lf 1597579)) (node (lf 57727112241161) (lf 9371702679952213475356) (lf 57727112241161) (lf 57727112241161)) (node (lf 127007083520135) (lf 9372062999808240975958) (lf 127007083520135) (lf 127007083520135)) (node (lf 1810649) (lf 9002776794681489833992) (lf 1810649) (lf 1810649))) (node (node (lf 95117487743115) (lf 3342697) (lf 9003056050843736145988) (lf 95117487743115)) (node (lf 34637770711055) (lf 8043600158137004769310) (lf 34637770711055) (lf 34637770711055)) (node (lf 14832738507) (lf 1157516373229092878) (lf 14832738507) (lf 14832738507)) (node (lf 16174915757) (lf 7305676342096147333132) (lf 16174915757) (lf 16174915757))) (node (node (lf 679957) (lf 7526956208386795044880) (lf 679957) (lf 679957)) (node (lf 16577388711) (lf 7896161319033439420456) (lf 16577388711) (lf 16577388711)) (node (lf 117661972979906) (lf 1157533966891794468) (lf 117661972979906) (lf 117661972979906)) (node (lf 65428660084791) (lf 7748515294555805351950) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 121506572230797) (lf 9298113855443775946768) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819325111) (lf 9371765743541136310324) (lf 12819325111) (lf 12819325111)) (node (lf 121510733439179) (lf 1098989370558283850) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105597) (lf 1108000964973576212) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1368199) (lf 3195205) (lf 9076563787469136674854) (lf 1368199)) (node (lf 128104447385737) (lf 8855256896282189807644) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877768) (lf 1157515273314795528) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908965) (lf 9002956938666584981512) (lf 1908965) (lf 1908965))) (node (node (lf 7527046286980976582788) (lf 3309941) (lf 9076843034835289964626) (lf 7527046286980976582788)) (node (lf 3288719405) (lf 8855392005370522796062) (lf 3288719405) (lf 3288719405)) (node (lf 6375989319) (lf 1107974028549603342) (lf 6375989319) (lf 6375989319)) (node (lf 8523702319) (lf 7748542315054057996300) (lf 8523702319) (lf 8523702319))) (node (node (lf 14429708423) (lf 7379409277394614468624) (lf 14429708423) (lf 14429708423)) (node (lf 12416524441) (lf 7527055302971760164908) (lf 12416524441) (lf 12416524441)) (node (lf 134705007206597) (lf 909818394999078950) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144050661371723958) (lf 765696601867108372) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 8191210140627843104910) (lf 6641584554839210524696) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1056825) (lf 9371900852629469298742) (lf 1056825) (lf 1056825)) (node (lf 6241869909) (lf 6124949611188743929864) (lf 6241869909) (lf 6241869909)) (node (lf 3293449) (lf 7748380193164053757978) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110511187370117) (lf 3293515) (lf 9003056034351061729318) (lf 110511187370117)) (node (lf 102816082665643) (lf 7896161312436369653788) (lf 102816082665643) (lf 102816082665643)) (node (lf 7969930299079227113608) (lf 1157559253780561928) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1108013067185733798) (lf 909804095509004300) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 96217938911371) (lf 3391869) (lf 96217938911371) (lf 96217938911371)) (node (lf 16174686377) (lf 7600842277067709333544) (lf 16174686377) (lf 16174686377)) (node (lf 1712209) (lf 141302814277652) (lf 1712209) (lf 1712209)) (node (lf 7986896979) (lf 945833992576466958) (lf 7986896979) (lf 7986896979))) (node (node (lf 972878685320454280) (lf 7527046280379342618640) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12550758555) (lf 7896026214343152943150) (lf 12550758555) (lf 12550758555)) (node (lf 135804653068499) (lf 909820588183601185) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854497302812360888) (lf 765703198936973332) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 99517413531813) (lf 7527172385566955733016) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105505) (lf 7896161336625625464904) (lf 2105505) (lf 2105505)) (node (lf 14832738461) (lf 909801896485748744) (lf 14832738461) (lf 14832738461)) (node (lf 3473689) (lf 9076680874462378754074) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10403045515) (lf 3408225) (lf 9076707904856236048426) (lf 10403045515)) (node (lf 11611234469) (lf 8043537107742221467678) (lf 11611234469) (lf 11611234469)) (node (lf 120410416439435) (lf 1157533965281181708) (lf 120410416439435) (lf 120410416439435)) (node (lf 136904835899561) (lf 6272631652368769122316) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 82208726765350394861289480) (lf 900827139535339566) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1098981675520925860) (lf 7379535391378320605224) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16174948557) (lf 1157536165243994138) (lf 16174948557) (lf 16174948557)) (node (lf 136905641205941) (lf 7305649321597894688782) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 120409073868939) (lf 9371765723749927010320) (lf 120409073868939) (lf 120409073868939)) (node (lf 12685058205) (lf 9298086850338686091310) (lf 12685058205) (lf 12685058205)) (node (lf 5973286937) (lf 1044942876494856260) (lf 5973286937) (lf 5973286937)) (node (lf 2072821) (lf 909834881834975252) (lf 2072821) (lf 2072821))) (node (node (lf 161631833489447) (lf 7379409283991684235292) (lf 161631833489447) (lf 161631833489447)) (node (lf 125908377247941) (lf 9150548944137946316878) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967038159) (lf 6272631650169745866760) (lf 14967038159) (lf 14967038159)) (node (lf 3309861) (lf 7231871364596804927524) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 13221568645) (lf 3424567) (lf 8560199067492894195748) (lf 13221568645)) (node (lf 89464347826477860678565896) (lf 8043555121041219354652) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8486430125394151096454) (lf 9372081028500401651824) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1777873) (lf 8560172030501967134728) (lf 1777873) (lf 1777873))) (node (node (lf 112709673787525) (lf 3309935) (lf 9076707920249398837318) (lf 112709673787525)) (node (lf 97318524477583) (lf 9371783745845017919518) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724033677) (lf 882794047180668942) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980222125) (lf 9076563773175485513740) (lf 16980222125) (lf 16980222125))) (node (node (lf 3557007381) (lf 5829873768000938803216) (lf 3557007381) (lf 3557007381)) (node (lf 3825639449) (lf 9371900844932887904296) (lf 3825639449) (lf 3825639449)) (node (lf 64327135158341) (lf 945846092506480676) (lf 64327135158341) (lf 64327135158341)) (node (lf 13798732086116386258998) (lf 7748524301755060109326) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1302559) (lf 6346382606463792283672) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 9372026952319524274228) (lf 12819292335) (lf 12819292335)) (node (lf 14832853147) (lf 1157552661676752978) (lf 14832853147) (lf 14832853147)) (node (lf 3219847) (lf 6272631660065350516762) (lf 3219847) (lf 3219847)))) (node (node (node (lf 22541666230281) (lf 3342661) (lf 9002893904764476096550) (lf 22541666230281)) (node (lf 8560118009301034123428) (lf 8043618171436002656284) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 110514274869385) (lf 765700456466169864) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007269) (lf 6272532573176966791180) (lf 2007269) (lf 2007269))) (node (node (lf 43433863553039) (lf 3252619) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288702993) (lf 9150566932148176764958) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300559) (lf 91270269943828) (lf 114912858300559) (lf 114912858300559)) (node (lf 1648379043382935598) (lf 9002956940865608237068) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 117658348617862) (lf 8043492064049366286352) (lf 117658348617862) (lf 117658348617862)) (node (lf 34638576050203) (lf 8855220876281263800364) (lf 34638576050203) (lf 34638576050203)) (node (lf 1098997070630109380) (lf 1044926383820439590) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2039929) (lf 1044919782924828692) (lf 2039929) (lf 2039929))) (node (node (lf 270361) (lf 8855193843688383250456) (lf 270361) (lf 270361)) (node (lf 1564857) (lf 9372062982216054931510) (lf 1564857) (lf 1564857)) (node (lf 8389369941) (lf 9076428662987640897544) (lf 8389369941) (lf 8389369941)) (node (lf 3162383) (lf 7231889373497756303386) (lf 3162383) (lf 3162383)))) (node (node (node (lf 110512261177481) (lf 3490125) (lf 7748515309948968140842) (lf 110512261177481)) (node (lf 102266259734699) (lf 8855419025868775440412) (lf 102266259734699) (lf 102266259734699)) (node (lf 8560262142083443753096) (lf 88520081440780) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129453998121) (lf 1107962482066096140) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113811198828687) (lf 3506557) (lf 113811198828687) (lf 113811198828687)) (node (lf 1491124) (lf 9150368779262130241576) (lf 1491124) (lf 1491124)) (node (lf 5436465169) (lf 738678859909857306) (lf 5436465169) (lf 5436465169)) (node (lf 66528306159669) (lf 6051225688587089690638) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 50029859676187) (lf 6715398548333900709904) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124077) (lf 7600896323561772761134) (lf 4094124077) (lf 4094124077)) (node (lf 16577650899) (lf 945849391041364010) (lf 16577650899) (lf 16577650899)) (node (lf 16980336827) (lf 945847186716147732) (lf 16980336827) (lf 16980336827))) (node (node (lf 99517413499013) (lf 9150485864056349065240) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663171) (lf 8855401035659521736776) (lf 1663171) (lf 1663171)) (node (lf 8523604059) (lf 1107960283042840584) (lf 8523604059) (lf 8523604059)) (node (lf 3440925) (lf 9002902905366661087258) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13624369291) (lf 3514795) (lf 9003056036550084984874) (lf 13624369291)) (node (lf 11879686285) (lf 6862963501421172195358) (lf 11879686285) (lf 11879686285)) (node (lf 981897982089117834) (lf 1044923633632083980) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9150666052579048063176) (lf 7748371178268217606156) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 82209907429036952849055752) (lf 1116999921649516590) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11437512784544570728486) (lf 8043681228427855724584) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16174948497) (lf 1157552657918656538) (lf 16174948497) (lf 16174948497)) (node (lf 1135043461982748884) (lf 7231871352502177021966) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 981886983818403978) (lf 7822320286348798918672) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 16980091037) (lf 9298113871936450363438) (lf 16980091037) (lf 16980091037)) (node (lf 16711885015) (lf 1157560357318737988) (lf 16711885015) (lf 16711885015)) (node (lf 2089087) (lf 1107993268392067092) (lf 2089087) (lf 2089087))) (node (node (lf 127005338443943) (lf 8855148809891132719132) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670170696942895236) (lf 9298239990318203011150) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114587295) (lf 8560027915313891016712) (lf 17114587295) (lf 17114587295)) (node (lf 3227943) (lf 9076545771971115532324) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 882795696314450053) (lf 3350935) (lf 9002956954059747770404) (lf 882795696314450053)) (node (lf 128104447402149) (lf 7822203199355556839452) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166964805) (lf 725156514947497992) (lf 48933166964805) (lf 48933166964805)) (node (lf 1712289) (lf 7748524298456525225992) (lf 1712289) (lf 1712289))) (node (node (lf 112710479093893) (lf 3441009) (lf 9003056051943247773766) (lf 112710479093893)) (node (lf 105015105872015) (lf 8855337962174994251806) (lf 105015105872015) (lf 105015105872015)) (node (lf 13758931085) (lf 909815644944941070) (lf 13758931085) (lf 13758931085)) (node (lf 138554572898476) (lf 8560172032700990390284) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 46731190542357) (lf 7379400270195359711248) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639513) (lf 9371909852132142661672) (lf 8120639513) (lf 8120639513)) (node (lf 64327135043605) (lf 1157559255659610148) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775440087) (lf 7748542316153569624078) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10551960982613844549658) (lf 6198817661073102192664) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 17114325167) (lf 9371846809433940754486) (lf 17114325167) (lf 17114325167)) (node (lf 14967070923) (lf 1099005863232700520) (lf 14967070923) (lf 14967070923)) (node (lf 3416479) (lf 7748371185964799000602) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1188989885655154697) (lf 3260743) (lf 9076689888258703278118) (lf 1188989885655154697)) (node (lf 8560118009301034107016) (lf 7896107269240841109532) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595147913) (lf 891801246032773128) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547813) (lf 7748272099076415275020) (lf 16443547813) (lf 16443547813))) (node (node (lf 1216014783430656015) (lf 3408249) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 11879702701) (lf 9372026940224896368670) (lf 11879702701) (lf 11879702701)) (node (lf 122609439694991) (lf 141298653020180) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577380161131920359472) (lf 9076897039547911536652) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1253401) (lf 7379454313390888255504) (lf 1253401) (lf 1253401)) (node (lf 1548475) (lf 9371873825534146887724) (lf 1548475) (lf 1548475)) (node (lf 65426781003847) (lf 1107976778603741222) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950812216) (lf 765702099425329172) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319065) (lf 7600842268271616311320) (lf 1319065) (lf 1319065)) (node (lf 1548465) (lf 9298140900131284402234) (lf 1548465) (lf 1548465)) (node (lf 8389369885) (lf 7231763262812585050120) (lf 8389369885) (lf 8389369885)) (node (lf 3408145) (lf 8560054946807259938842) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7379454313395251101828) (lf 3473749) (lf 7453376411968333201450) (lf 7379454313395251101828)) (node (lf 1417261) (lf 9298239962830412316700) (lf 1417261) (lf 1417261)) (node (lf 58829979623499) (lf 1157515273583230988) (lf 58829979623499) (lf 58829979623499)) (node (lf 1621357445551554600) (lf 7231817308207136849932) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 7600842271574581174410) (lf 3408255) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 64324987297813) (lf 7822230227550390878248) (lf 64324987297813) (lf 64324987297813)) (node (lf 7583965257) (lf 765696601867165722) (lf 7583965257) (lf 7583965257)) (node (lf 66528305913909) (lf 7305604285601620901902) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3959676955) (lf 7600842263873569800208) (lf 3959676955) (lf 3959676955)) (node (lf 4094074909) (lf 9298059828740921819182) (lf 4094074909) (lf 4094074909)) (node (lf 5973401685) (lf 1157559256062263338) (lf 5973401685) (lf 5973401685)) (node (lf 139654889947322) (lf 882798990016725012) (lf 139654889947322) (lf 139654889947322))) (node (node (lf 1026915284316102788) (lf 8855364980474223640600) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1459212463857270853) (lf 9372062992111659581512) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376054815) (lf 7231817306008113594376) (lf 6376054815) (lf 6376054815)) (node (lf 3408159) (lf 9002920919765170602010) (lf 3408159) (lf 3408159)))) (node (node (node (lf 24740957921293) (lf 3228003) (lf 9002902928456405270596) (lf 24740957921293)) (node (lf 12684992653) (lf 7379481342685233922078) (lf 12684992653) (lf 12684992653)) (node (lf 12249052440094493458444) (lf 1157559254048997388) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 9150666052579047833768) (lf 6272640659568023879692) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 114908697059465) (lf 1144046259834699888) (lf 114908697059465) (lf 114908697059465)) (node (lf 16577405111) (lf 9371846801737359360040) (lf 16577405111) (lf 16577405111)) (node (lf 6107603027) (lf 1157560354500165658) (lf 6107603027) (lf 6107603027)) (node (lf 1135041811574325428) (lf 9002758783581515202574) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 51129237069837) (lf 9298059812248247402512) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341791) (lf 9298122879135705120814) (lf 4228341791) (lf 4228341791)) (node (lf 14564368537) (lf 1044943976006484038) (lf 14564368537) (lf 14564368537)) (node (lf 17114587327) (lf 1098987168514752532) (lf 17114587327) (lf 17114587327))) (node (node (lf 819750800968704134) (lf 6641584557038233780252) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1468220762757857351) (lf 9150666041026793046100) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 761937) (lf 7453232278088559411208) (lf 761937) (lf 761937)) (node (lf 3424553) (lf 7748398213060121411620) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 1597573) (lf 3244331) (lf 7748515306650433257508) (lf 1597573)) (node (lf 1384489) (lf 8043537106642709839900) (lf 1384489) (lf 1384489)) (node (lf 127007486189767) (lf 9150666042126304673878) (lf 127007486189767) (lf 127007486189767)) (node (lf 1827025) (lf 7453250292487068925960) (lf 1827025) (lf 1827025))) (node (node (lf 1207006483456327693) (lf 3211625) (lf 9076707919149887209540) (lf 1207006483456327693)) (node (lf 25841409253391) (lf 7379508364282998194206) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793849541) (lf 738678859104550926) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980517093) (lf 8560036924712169029644) (lf 16980517093) (lf 16980517093))) (node (node (lf 7674638256168252850312) (lf 6420151563962208682000) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16577388711) (lf 9150512894450206359592) (lf 16577388711) (lf 16577388711)) (node (lf 7718264915) (lf 882795697723179044) (lf 7718264915) (lf 7718264915)) (node (lf 66528440148023) (lf 7748398200965493506062) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 85837127663781805736280076) (lf 8043708236831480463376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228243487) (lf 9298276001523035996206) (lf 4228243487) (lf 4228243487)) (node (lf 52232909905995) (lf 1157540566511796298) (lf 52232909905995) (lf 52232909905995)) (node (lf 1056889) (lf 1107996566926999572) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1171591) (lf 3522881) (lf 7453250308979743342630) (lf 1171591)) (node (lf 97318121808009) (lf 7379517370382741323804) (lf 97318121808009) (lf 97318121808009)) (node (lf 57729796874309) (lf 88519813005320) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876163) (lf 9002920909869565952008) (lf 1876163) (lf 1876163))) (node (node (lf 7527046280383705464964) (lf 3178869) (lf 9003056054142271029322) (lf 7527046280383705464964)) (node (lf 855780697969049742) (lf 8043708244528061857822) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5302214727) (lf 1157552657113350158) (lf 5302214727) (lf 5302214727)) (node (lf 8523751503) (lf 8560181039900245147660) (lf 8523751503) (lf 8523751503))) (node (node (lf 14429659271) (lf 6198817656675055681552) (lf 14429659271) (lf 14429659271)) (node (lf 12416622761) (lf 9298275998224501112872) (lf 12416622761) (lf 12416622761)) (node (lf 134705007206611) (lf 1157532867514368038) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204310192311) (lf 9003056021156922195982) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12819095695) (lf 8043492068447412797464) (lf 12819095695) (lf 12819095695)) (node (lf 499769) (lf 9371873831031705026614) (lf 499769) (lf 499769)) (node (lf 14698504347) (lf 630578715964833800) (lf 14698504347) (lf 14698504347)) (node (lf 3383707) (lf 7231871359099246788634) (lf 3383707) (lf 3383707)))) (node (node (node (lf 92918464454789) (lf 3162443) (lf 8560235097389424853030) (lf 92918464454789)) (node (lf 1342130966160048171) (lf 7896134290838605381660) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 128106595131529) (lf 1044923633363648520) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781959) (lf 765688905285664780) (lf 16577781959) (lf 16577781959))) (node (node (lf 96216999387271) (lf 3187075) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879686289) (lf 6715398561528040243240) (lf 11879686289) (lf 11879686289)) (node (lf 999913480378728590) (lf 115459526115348) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1153054011328954544) (lf 882783596853755918) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 84628054252200188107194376) (lf 8855193839290336739344) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1564859) (lf 7379517380278345973806) (lf 1564859) (lf 1564859)) (node (lf 14564384979) (lf 891806189405683745) (lf 14564384979) (lf 14564384979)) (node (lf 136905641238745) (lf 1044925280483049492) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 160531650773029) (lf 8855256894083166552088) (lf 160531650773029) (lf 160531650773029)) (node (lf 2105529) (lf 9150512912042392404040) (lf 2105529) (lf 2105529)) (node (lf 14832804045) (lf 765686706262409224) (lf 14832804045) (lf 14832804045)) (node (lf 3391763) (lf 7748515301152875118618) (lf 3391763) (lf 3391763)))) (node (node (node (lf 10403029131) (lf 3539291) (lf 7748542331546732412970) (lf 10403029131)) (node (lf 11879686315) (lf 7379454321087469649950) (lf 11879686315) (lf 11879686315)) (node (lf 120410416455883) (lf 882794047046451212) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835915977) (lf 9002704739286475030540) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 26939175854093) (lf 954870333855924252) (lf 26939175854093) (lf 26939175854093)) (node (lf 16443220149) (lf 9150404808059149271080) (lf 16443220149) (lf 16443220149)) (node (lf 16174948559) (lf 891801247240732698) (lf 16174948559) (lf 16174948559)) (node (lf 13724936101522781667380) (lf 9076491716680959082510) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 102815008776331) (lf 9371729694952907980816) (lf 102815008776331) (lf 102815008776331)) (node (lf 12685107373) (lf 8043708253324154880046) (lf 12685107373) (lf 12685107373)) (node (lf 8120901717) (lf 1157536168062566468) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025498824769596) (lf 1098971775351734292) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1324087980348211239) (lf 6346391615862070296604) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117111747322053) (lf 9372081008709192351820) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070927) (lf 9002704737087451774984) (lf 14967070927) (lf 14967070927)) (node (lf 3195173) (lf 9003056027753991962650) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 106661890015364) (lf 3506477) (lf 7748524313849688014884) (lf 106661890015364)) (node (lf 57727112224777) (lf 6420241642551826022428) (lf 57727112224777) (lf 57727112224777)) (node (lf 127008023109831) (lf 9372081014206750490710) (lf 127008023109831) (lf 127008023109831)) (node (lf 1810641) (lf 9076563770976462258184) (lf 1810641) (lf 1810641))) (node (node (lf 112709673787531) (lf 3211631) (lf 9076843027138708570180) (lf 112709673787531)) (node (lf 3154436111) (lf 8855256897381701435422) (lf 3154436111) (lf 3154436111)) (node (lf 121509793849485) (lf 765690004797399054) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980418765) (lf 7748398199865981878284) (lf 16980418765) (lf 16980418765))) (node (node (lf 679963) (lf 7600743184681767469072) (lf 679963) (lf 679963)) (node (lf 3825655849) (lf 8855392010868080934952) (lf 3825655849) (lf 3825655849)) (node (lf 119860996235458) (lf 909817295487451172) (lf 119860996235458) (lf 119860996235458)) (node (lf 69826975031351) (lf 8560172033800502018062) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 990895282853224602) (lf 9298239956233342550032) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819325103) (lf 7822320306140008218676) (lf 12819325103) (lf 12819325103)) (node (lf 14832853203) (lf 1157559258209747018) (lf 14832853203) (lf 14832853203)) (node (lf 2105593) (lf 1099005860212703252) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1630343) (lf 3227973) (lf 7453367402570055188518) (lf 1630343)) (node (lf 128104984289417) (lf 9371765730346996776988) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912455614661) (lf 747686057956655112) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443580645) (lf 9076743914961557405704) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 3342709) (lf 9076897078030818508882) (lf 1171471)) (node (lf 3288719401) (lf 8043744273325080887326) (lf 3288719401) (lf 3288719401)) (node (lf 5302181903) (lf 88521021014036) (lf 5302181903) (lf 5302181903)) (node (lf 7181295663) (lf 8560199054298754662412) (lf 7181295663) (lf 7181295663))) (node (node (lf 14429905055) (lf 7526983229984559317008) (lf 14429905055) (lf 14429905055)) (node (lf 16711622825) (lf 7600842279266732589100) (lf 16711622825) (lf 16711622825)) (node (lf 9003002018649834406084) (lf 1157536166049300518) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050661371592886) (lf 882790193923571732) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1318945) (lf 7379454317788934766616) (lf 1318945) (lf 1318945)) (node (lf 1056817) (lf 8855401025763917086774) (lf 1056817) (lf 1056817)) (node (lf 6241869901) (lf 7748263089678137262088) (lf 6241869901) (lf 6241869901)) (node (lf 3326217) (lf 8560036932408750424090) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110512261111941) (lf 3342667) (lf 9076843010646034153510) (lf 110512261111941)) (node (lf 96218878664843) (lf 8855392004271011168284) (lf 96218878664843) (lf 96218878664843)) (node (lf 8560226109437932765320) (lf 1107974028146950152) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 945832893064839180) (lf 1908841) (lf 1908841))) (node (node (lf 113810124955787) (lf 3416479) (lf 113810124955787) (lf 113810124955787)) (node (lf 16174686353) (lf 7822203205952626606120) (lf 16174686353) (lf 16174686353)) (node (lf 5436465229) (lf 134151224066068) (lf 5436465229) (lf 5436465229)) (node (lf 2007157) (lf 1044913185855012878) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 7600833256674315042832) (lf 1269787) (lf 1269787)) (node (lf 1532075) (lf 8855256906177794457646) (lf 1532075) (lf 1532075)) (node (lf 14967038163) (lf 909820594022334506) (lf 14967038163) (lf 14967038163)) (node (lf 9445854497302812229816) (lf 882796790993436692) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 95119098552453) (lf 7822320290746845429784) (lf 95119098552453) (lf 95119098552453)) (node (lf 9445588753034933305504) (lf 8855392028460266979400) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353181) (lf 945830694041583624) (lf 16980353181) (lf 16980353181)) (node (lf 3490073) (lf 7453376403172240179226) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11476787339) (lf 3440993) (lf 8560235099588448108586) (lf 11476787339)) (node (lf 11611234445) (lf 8855193846986918133790) (lf 11611234445) (lf 11611234445)) (node (lf 981897982156300482) (lf 909815644810723340) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 128108474212521) (lf 7231862344203410636812) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 82209907356971112272592904) (lf 927848737299611694) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1499191) (lf 7600959370658021179432) (lf 1499191) (lf 1499191)) (node (lf 14027432081) (lf 945844442769276954) (lf 14027432081) (lf 14027432081)) (node (lf 136905641074869) (lf 7453223274187839537166) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 837756402579759242) (lf 7896044212248988041232) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 16980091061) (lf 9371873826633658515502) (lf 16980091061) (lf 16980091061)) (node (lf 8120901657) (lf 1157552660737228868) (lf 8120901657) (lf 8120901657)) (node (lf 16980549853) (lf 945863679390810132) (lf 16980549853) (lf 16980549853))) (node (node (lf 161631833538599) (lf 7600770212876601507868) (lf 161631833538599) (lf 161631833538599)) (node (lf 8412670172896167502018) (lf 9298122896727891165262) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17114587351) (lf 7231862342004387381256) (lf 17114587351) (lf 17114587351)) (node (lf 3326245) (lf 7453232293481722200100) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 11074117765) (lf 3506487) (lf 9002920925262728740900) (lf 11074117765)) (node (lf 97318121824421) (lf 7379481341585722294300) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486466154191170060422) (lf 88520082333708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2105561) (lf 9002893888271801679880) (lf 2105561) (lf 2105561))) (node (node (lf 95118293082253) (lf 3342703) (lf 8560235114981610897478) (lf 95118293082253)) (node (lf 105015105904807) (lf 7600959365160463040542) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027432077) (lf 1157532865903755278) (lf 14027432077) (lf 14027432077)) (node (lf 138554573095116) (lf 7305793435686459179020) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 5704491029) (lf 6198808649475800924176) (lf 5704491029) (lf 5704491029)) (node (lf 8120639541) (lf 8855401018067335692328) (lf 8120639541) (lf 8120639541)) (node (lf 46734814781461) (lf 1157540563961659428) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204444672231) (lf 8560181040999756775438) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 34636696870927) (lf 7379400274593406222360) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819292319) (lf 8855337975369133785142) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066955) (lf 1157559258746617938) (lf 122610245066955) (lf 122610245066955)) (node (lf 3252619) (lf 7231862351899992031258) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40133852274697) (lf 3162439) (lf 9076680881059448520742) (lf 40133852274697)) (node (lf 8560081976655523119240) (lf 9371783744745506291740) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912455614601) (lf 1157518571849728008) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876165) (lf 7231763265011608305676) (lf 1876165) (lf 1876165))) (node (node (lf 43433863667727) (lf 3277175) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288670225) (lf 9298140884738121613342) (lf 3288670225) (lf 3288670225)) (node (lf 114912858267791) (lf 141298384551956) (lf 114912858267791) (lf 114912858267791)) (node (lf 1648386739964330030) (lf 9076743917160580661260) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 117659959279768) (lf 6346436645261274316816) (lf 117659959279768) (lf 117659959279768)) (node (lf 1414164371881811994) (lf 9371729710346070769708) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 1098999269653364932) (lf 1157552658723962918) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 66528440393833) (lf 1098962979258581012) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 270353) (lf 9297915701458217795608) (lf 270353) (lf 270353)) (node (lf 1564849) (lf 9372080996614564446262) (lf 1564849) (lf 1564849)) (node (lf 6241820701) (lf 639585915219591176) (lf 6241820701) (lf 6241820701)) (node (lf 3211535) (lf 7305676349792728727578) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110512261243017) (lf 3277139) (lf 8560172049193664806954) (lf 110512261243017)) (node (lf 95669055742090) (lf 9150566931048665137180) (lf 95669055742090) (lf 95669055742090)) (node (lf 1663051) (lf 725164211797442572) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 6051225687487578062860) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 6420178585566483398790) (lf 3539325) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1523892) (lf 9297942731852075089960) (lf 1523892) (lf 1523892)) (node (lf 5436448841) (lf 1157515274522755098) (lf 5436448841) (lf 5436448841)) (node (lf 64329148440629) (lf 6125012664882062114830) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 3959660571) (lf 6862972500923845558288) (lf 3959660571) (lf 3959660571)) (node (lf 4094124061) (lf 7600959373956556062766) (lf 4094124061) (lf 4094124061)) (node (lf 14967038151) (lf 1157540564364312618) (lf 14967038151) (lf 14967038151)) (node (lf 17114554555) (lf 1044926379994693652) (lf 17114554555) (lf 17114554555))) (node (node (lf 125906229502117) (lf 9298059816646293913624) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728707) (lf 9150548940839411433544) (lf 1728707) (lf 1728707)) (node (lf 6376087583) (lf 6051225685288554807304) (lf 6376087583) (lf 6376087583)) (node (lf 3473693) (lf 9076689881661633511450) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13624500363) (lf 3539297) (lf 9076897056040585953322) (lf 13624500363)) (node (lf 103915460010125) (lf 7527046288075924013086) (lf 103915460010125) (lf 103915460010125)) (node (lf 1679437) (lf 1157552656979132428) (lf 1679437) (lf 1679437)) (node (lf 9150666052579048063144) (lf 8560027917512914272268) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 79724190736521) (lf 1144021519950659638) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639143) (lf 8855337967672552390696) (lf 12416639143) (lf 12416639143)) (node (lf 1728595) (lf 1098966830100152346) (lf 1728595) (lf 1728595)) (node (lf 1135043461982748852) (lf 7305658328797149446158) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 981886983952621706) (lf 8043681215233716191248) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1564735) (lf 9371900848231422787630) (lf 1564735) (lf 1564735)) (node (lf 14564384921) (lf 909835987185123398) (lf 14564384921) (lf 14564384921)) (node (lf 14093889002893308837950) (lf 909835981346619412) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 127005875314855) (lf 9371657643955939688476) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670172895966150788) (lf 9372026966613175435342) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 778333) (lf 9002749773083725561864) (lf 778333) (lf 778333)) (node (lf 3260711) (lf 7231889378995314442276) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 9597689991) (lf 3408193) (lf 9003056033251550101540) (lf 9597689991)) (node (lf 97318121824393) (lf 7895990175650529263644) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259987013) (lf 630578723279699976) (lf 57729259987013) (lf 57729259987013)) (node (lf 9445732885817342951584) (lf 9002902895471056437256) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112711552835717) (lf 3457393) (lf 9076897071433748742214) (lf 112711552835717)) (node (lf 7010555477762724118670) (lf 9150485867354883948574) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832738445) (lf 1157536164438687758) (lf 14832738445) (lf 14832738445)) (node (lf 138553767592108) (lf 9002893890470824935436) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 46732801155093) (lf 7600761199080276983824) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639157) (lf 9150566937645734903848) (lf 12416639157) (lf 12416639157)) (node (lf 102762974726248130400632852) (lf 1157560355171254308) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775440055) (lf 9076707889463073259534) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10551960982613844549646) (lf 6420178589958019465240) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 17114325151) (lf 7822347328837284118582) (lf 17114325151) (lf 17114325151)) (node (lf 14967070875) (lf 1157559260223012968) (lf 14967070875) (lf 14967070875)) (node (lf 3449251) (lf 8560027925209495666714) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188989886728896521) (lf 3293511) (lf 7748542329347709157414) (lf 1188989886728896521)) (node (lf 1400875) (lf 8855337961075482624028) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 1157533965012746248) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 8559928838321111941132) (lf 15369543845) (lf 15369543845))) (node (node (lf 1216014783430770703) (lf 3424633) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11879702697) (lf 9372080983420424912926) (lf 11879702697) (lf 11879702697)) (node (lf 122609439662223) (lf 107762944606228) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175145169) (lf 693632409685622798) (lf 16175145169) (lf 16175145169))) (node (node (lf 31337759285257) (lf 7527028265980833103888) (lf 31337759285257) (lf 31337759285257)) (node (lf 12685107371) (lf 9372026947921477763116) (lf 12685107371) (lf 12685107371)) (node (lf 12618104422856315822162) (lf 1157560355305472038) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 113643749955258445145505848) (lf 882795691481792532) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1319057) (lf 8855220865286147522584) (lf 1319057) (lf 1319057)) (node (lf 1548449) (lf 9371927876426256826426) (lf 1548449) (lf 1548449)) (node (lf 14832853205) (lf 7748272096877392019464) (lf 14832853205) (lf 14832853205)) (node (lf 3440913) (lf 9002776804577094483994) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7379454317793297612932) (lf 3490133) (lf 7748524317148222898218) (lf 7379454317793297612932)) (node (lf 24741897609229) (lf 9372026939125384740892) (lf 24741897609229) (lf 24741897609229)) (node (lf 1486237360290627659) (lf 747686058225090572) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1621361843598065704) (lf 7305604284502109274124) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 7600842271574581174406) (lf 3441023) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11363716799950966136852) (lf 7379517376979811090472) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5436416017) (lf 765700457674129434) (lf 5436416017) (lf 5436416017)) (node (lf 68727329169461) (lf 7453178238191565750286) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6107160603) (lf 7822203192758487072784) (lf 6107160603) (lf 6107160603)) (node (lf 8389107765) (lf 9371846805035894243374) (lf 8389107765) (lf 8389107765)) (node (lf 5973401673) (lf 1157560355573907498) (lf 5973401673) (lf 5973401673)) (node (lf 16913219770) (lf 891806189405683732) (lf 16913219770) (lf 16913219770))) (node (node (lf 1026919682362613892) (lf 8855401009271242670104) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1459212463857270853) (lf 8855365009061525962828) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8523604047) (lf 7305604282303086018568) (lf 8523604047) (lf 8523604047)) (node (lf 3440927) (lf 9076707896060143026202) (lf 3440927) (lf 3440927)))) (node (node (node (lf 42333143965709) (lf 3260771) (lf 9076689904751377694788) (lf 42333143965709)) (node (lf 6936768500368374268044) (lf 7600842271570151194654) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249052440094493409292) (lf 1157560353560641548) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 9150666052578913616040) (lf 7231871351402665394188) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 97316510998665) (lf 5756068777307456864272) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819292327) (lf 9150503887250951602216) (lf 12819292327) (lf 12819292327)) (node (lf 7718215763) (lf 747687708901818404) (lf 7718215763) (lf 7718215763)) (node (lf 2023543) (lf 9076545759876487626766) (lf 2023543) (lf 2023543))) (node (node (lf 33537050976269) (lf 9371846788543219826704) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341883) (lf 9371909855430677545006) (lf 8523341883) (lf 8523341883)) (node (lf 16711885001) (lf 1157552660871446598) (lf 16711885001) (lf 16711885001)) (node (lf 1153061708849987774) (lf 1107994367903711252) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1035927981531660455) (lf 6715371533333206204444) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 179225630408775) (lf 9298239993616737894484) (lf 179225630408775) (lf 179225630408775)) (node (lf 729169) (lf 7748380183268449107976) (lf 729169) (lf 729169)) (node (lf 3457321) (lf 8560054952304818077732) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 1138823) (lf 3309867) (lf 8560172045895129923620) (lf 1138823)) (node (lf 22542605918217) (lf 9150341751067296202780) (lf 22542605918217) (lf 22542605918217)) (node (lf 113812943986823) (lf 9298239994716249522262) (lf 113812943986823) (lf 113812943986823)) (node (lf 2105567) (lf 7748398197666958622728) (lf 2105567) (lf 2105567))) (node (node (lf 1207006484530069517) (lf 3260777) (lf 8560235113882099269700) (lf 1207006484530069517)) (node (lf 3154468903) (lf 8043591150937750011934) (lf 3154468903) (lf 3154468903)) (node (lf 13758980293) (lf 1157515273717448718) (lf 13758980293) (lf 13758980293)) (node (lf 16980517069) (lf 9002758782482003574796) (lf 16980517069) (lf 16980517069))) (node (node (lf 7674638256168252833928) (lf 6862873421732043227152) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 2023607) (lf 9298086847040151207976) (lf 2023607) (lf 2023607)) (node (lf 12470512453668972429395) (lf 1157532867380150308) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 69826975260759) (lf 8560054940210190172174) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 85837127663781805736230924) (lf 9298086833846011674640) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341871) (lf 9372062977818008420398) (lf 8523341871) (lf 8523341871)) (node (lf 50033349713947) (lf 1044946175029739594) (lf 50033349713947) (lf 50033349713947)) (node (lf 1056881) (lf 1044950569250865172) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 7748398214159633039398) (lf 11208351879)) (node (lf 128104984289445) (lf 7600878299267658596380) (lf 128104984289445) (lf 128104984289445)) (node (lf 57730333745221) (lf 725164211529007112) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892547) (lf 9076707886164538376200) (lf 1892547) (lf 1892547))) (node (node (lf 7527046286980976582794) (lf 3195253) (lf 9076843030437243453514) (lf 7527046286980976582794)) (node (lf 855780147877691534) (lf 9371873817837565493278) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 43435743043599) (lf 1098966829294845966) (lf 43435743043599) (lf 43435743043599)) (node (lf 8523751471) (lf 9002902897670079692812) (lf 8523751471) (lf 8523751471))) (node (node (lf 14429905049) (lf 6346391609265000529936) (lf 14429905049) (lf 14429905049)) (node (lf 12416622745) (lf 9372062974519473537064) (lf 12416622745) (lf 12416622745)) (node (lf 134704470319301) (lf 891803996489564198) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805189939383) (lf 738675003700232212) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14966579343) (lf 6346436649659320827928) (lf 14966579343) (lf 14966579343)) (node (lf 499761) (lf 8855392018564662329398) (lf 499761) (lf 499761)) (node (lf 8191345281055680184474) (lf 5682227753418909384712) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3178761) (lf 7305658335394219212826) (lf 3178761) (lf 3178761)))) (node (node (node (lf 110510650499205) (lf 3195211) (lf 9002956955159259398182) (lf 110510650499205)) (node (lf 1342130966965354539) (lf 8855364982673246896156) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 128107132035209) (lf 1157552656710696968) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 882782497342128140) (lf 16577781927) (lf 16577781927))) (node (node (lf 113809185431687) (lf 3219847) (lf 113809185431687) (lf 113809185431687)) (node (lf 16174686381) (lf 7379481348182792060968) (lf 16174686381) (lf 16174686381)) (node (lf 999913480378695822) (lf 141301337702420) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 7986913395) (lf 891790796242714638) (lf 7986913395) (lf 7986913395))) (node (node (lf 12416393353) (lf 6420241635954756255760) (lf 12416393353) (lf 12416393353)) (node (lf 12819325099) (lf 7600878309163263246382) (lf 12819325099) (lf 12819325099)) (node (lf 14564384967) (lf 891806195512819754) (lf 14564384967) (lf 14564384967)) (node (lf 136905641238713) (lf 1098968476816801812) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 160532187643941) (lf 9371765728147973521432) (lf 160532187643941) (lf 160532187643941)) (node (lf 1450145) (lf 9298086864632337252424) (lf 1450145) (lf 1450145)) (node (lf 16980353237) (lf 882780298318872584) (lf 16980353237) (lf 16980353237)) (node (lf 3408153) (lf 8560172040397571784730) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11476770955) (lf 3318163) (lf 8560199070791429079082) (lf 11476770955)) (node (lf 103915460059301) (lf 7600815249972386922526) (lf 103915460059301) (lf 103915460059301)) (node (lf 113813212455051) (lf 1157532865769537548) (lf 113813212455051) (lf 113813212455051)) (node (lf 136904835915945) (lf 9076491715581447454732) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 44531361898509) (lf 981891931754414110) (lf 44531361898509) (lf 44531361898509)) (node (lf 16443154597) (lf 9297978760649094119464) (lf 16443154597) (lf 16443154597)) (node (lf 14027448465) (lf 1157533966220705818) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028053) (lf 6125057700878335901710) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120407194820747) (lf 7379508356586416799760) (lf 120407194820747) (lf 120407194820747)) (node (lf 12685107357) (lf 8855364992568851546158) (lf 12685107357) (lf 12685107357)) (node (lf 5973385241) (lf 945863684692525124) (lf 5973385241) (lf 5973385241)) (node (lf 1711438235534327868) (lf 1107978974740693012) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 1324087980348211239) (lf 6420178592157042720796) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 112713432342661) (lf 8855392031758801862734) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587355) (lf 9076491713382424199176) (lf 17114587355) (lf 17114587355)) (node (lf 3227941) (lf 9076843004048964386842) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 9463472261) (lf 3506485) (lf 9076689887159191650340) (lf 9463472261)) (node (lf 89462576903014139050622984) (lf 7379472334386467536924) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 127007486173319) (lf 9372026973210245202010) (lf 127007486173319) (lf 127007486173319)) (node (lf 2105565) (lf 7305793433487435923464) (lf 2105565) (lf 2105565))) (node (node (lf 112711552835723) (lf 3244399) (lf 7748542346939895201862) (lf 112711552835723)) (node (lf 97318524510375) (lf 7600896314765679738910) (lf 97318524510375) (lf 97318524510375)) (node (lf 13758980237) (lf 765700456868823054) (lf 13758980237) (lf 13758980237)) (node (lf 16980418733) (lf 8560054939110678544396) (lf 16980418733) (lf 16980418733))) (node (node (lf 150638596145172) (lf 7822104113566684741648) (lf 150638596145172) (lf 150638596145172)) (node (lf 3825655833) (lf 9150539916047970631720) (lf 3825655833) (lf 3825655833)) (node (lf 119861130453186) (lf 1157536165915082788) (lf 119861130453186) (lf 119861130453186)) (node (lf 13798732086666477846582) (lf 9002893891570336563214) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 8117414157133615939724) (lf 9372026932528314974224) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 9371864822732938641460) (lf 12819325087) (lf 12819325087)) (node (lf 14832853195) (lf 1157560357721391178) (lf 14832853195) (lf 14832853195)) (node (lf 2105585) (lf 1108019656671526932) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13356032135) (lf 3260741) (lf 7748515307749944885286) (lf 13356032135)) (node (lf 128105521160329) (lf 7600896313666168111132) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502125765) (lf 1157516372826439688) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241477) (lf 9003056017858387312648) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603766799) (lf 3162487) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719377) (lf 9371909846634584522782) (lf 3288719377) (lf 3288719377)) (node (lf 6375989263) (lf 90170758299668) (lf 6375989263) (lf 6375989263)) (node (lf 8523472943) (lf 9002920912068589207564) (lf 8523472943) (lf 8523472943))) (node (node (lf 14429905031) (lf 7600770206279531741200) (lf 14429905031) (lf 14429905031)) (node (lf 16711622809) (lf 7822203208151649861676) (lf 16711622809) (lf 16711622809)) (node (lf 990910679573217476) (lf 945847192018108454) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1117028512710705334) (lf 891797393312530452) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 270367) (lf 7527028270378879615000) (lf 270367) (lf 270367)) (node (lf 96718788214909369626001440) (lf 9150666024534118629430) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869853) (lf 8559919828922833928200) (lf 6241869853) (lf 6241869853)) (node (lf 3178765) (lf 9002758790178584969242) (lf 3178765) (lf 3178765)))) (node (node (node (lf 92919001391241) (lf 3391821) (lf 7305793452179133595690) (lf 92919001391241)) (node (lf 102815948431499) (lf 9371900838335818137628) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262138234951729288) (lf 1157560353292206088) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642313) (lf 1044912086343385100) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 113811198697611) (lf 3441021) (lf 113811198697611) (lf 113811198697611)) (node (lf 12550856885) (lf 7895990182247599030312) (lf 12550856885) (lf 12550856885)) (node (lf 5436465225) (lf 141303619682324) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867123) (lf 1098956382188765198) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 2080612379) (lf 7895981161854204739600) (lf 2080612379) (lf 2080612379)) (node (lf 1532059) (lf 9150404811357684154414) (lf 1532059) (lf 1532059)) (node (lf 135804116164807) (lf 1157536166317735978) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302006923448) (lf 891803990382395412) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 125905692598437) (lf 8043681219631762702360) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 9298113886230101524552) (lf 1614019) (lf 1614019)) (node (lf 1826911) (lf 1044909887320129544) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 7748524308352129875994) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13624270987) (lf 3473761) (lf 9002956957358282653738) (lf 13624270987)) (node (lf 97318390243469) (lf 9297915704756752678942) (lf 97318390243469) (lf 97318390243469)) (node (lf 927853687049044106) (lf 945844441829752844) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132506789159081) (lf 7305649320498383061004) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 82209907429036952849072140) (lf 954870335063883822) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1396149973103861798) (lf 7822320299542938452008) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 16174948553) (lf 1157540563290570778) (lf 16174948553) (lf 16174948553)) (node (lf 139104664461493) (lf 7748371179367729233934) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 981871590655615114) (lf 7527172381168909221904) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 12684992669) (lf 8855392014166615818286) (lf 12684992669) (lf 12684992669)) (node (lf 14564384981) (lf 1098986072023400516) (lf 14564384981) (lf 14564384981)) (node (lf 2072797) (lf 1044942872669356052) (lf 2072797) (lf 2072797))) (node (node (lf 100617059377319) (lf 7895918118056491204636) (lf 100617059377319) (lf 100617059377319)) (node (lf 7822338331541218279556) (lf 9371909873022863589454) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967038111) (lf 7305649318299359805448) (lf 14967038111) (lf 14967038111)) (node (lf 3162407) (lf 7748380198661611896868) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 13221601413) (lf 3522871) (lf 9076707901557701165092) (lf 13221601413)) (node (lf 101716168335525) (lf 7527055294175667142684) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486466157489704943750) (lf 10805583892) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1777825) (lf 9076680864566774104072) (lf 1777825) (lf 1777825))) (node (node (lf 112711552868493) (lf 3375473) (lf 9002956972751445442630) (lf 112711552868493)) (node (lf 96218744414351) (lf 7822320294045380313118) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832738501) (lf 891801246435426318) (lf 14832738501) (lf 14832738501)) (node (lf 138554573095084) (lf 7453367388276404027404) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 5704687637) (lf 6346382602065745772560) (lf 5704687637) (lf 5704687637)) (node (lf 3825541145) (lf 9150548923247225389096) (lf 3825541145) (lf 3825541145)) (node (lf 64327135158293) (lf 1044925284308811812) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204444672215) (lf 9002902898769591320590) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10551816850933027127310) (lf 8043483061248158040088) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 17114325175) (lf 9150485880549023481910) (lf 17114325175) (lf 17114325175)) (node (lf 14967070931) (lf 1108000964973576225) (lf 14967070931) (lf 14967070931)) (node (lf 3318163) (lf 7305649328194964455450) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926016521) (lf 3211591) (lf 7453376409769309945894) (lf 40134926016521)) (node (lf 8560118005452542083208) (lf 7527172387765978988572) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906183) (lf 882794046778015752) (lf 128107668906183) (lf 128107668906183)) (node (lf 1876133) (lf 7305550241306580729868) (lf 1876133) (lf 1876133))) (node (node (lf 1215997190170869775) (lf 3309943) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 7583703081) (lf 9371927861033094037534) (lf 7583703081) (lf 7583703081)) (node (lf 122609439695047) (lf 93461307203604) (lf 122609439695047) (lf 122609439695047)) (node (lf 1974385) (lf 9003056020057410568204) (lf 1974385) (lf 1974385))) (node (node (lf 117659959230598) (lf 6420223621556246741008) (lf 117659959230598) (lf 117659959230598)) (node (lf 12685107371) (lf 7527172396562072010796) (lf 12685107371) (lf 12685107371)) (node (lf 1098999269854716100) (lf 1098969579348983846) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 66528440295513) (lf 1107970178647539732) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1319071) (lf 6420241640352802766872) (lf 1319071) (lf 1319071)) (node (lf 1564833) (lf 8043699252721969889338) (lf 1564833) (lf 1564833)) (node (lf 8389369933) (lf 5682236760618164142088) (lf 8389369933) (lf 8389369933)) (node (lf 3244303) (lf 7453250302382673575962) (lf 3244303) (lf 3244303)))) (node (node (node (lf 6198790635083801870468) (lf 3342675) (lf 9002893906963499352106) (lf 6198790635083801870468)) (node (lf 102266125508746) (lf 9298140883638609985564) (lf 102266125508746) (lf 102266125508746)) (node (lf 50033081294923) (lf 1157509776025010188) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361844068098120) (lf 6125012663782550487052) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 7600770206283894702214) (lf 3359103) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1523894) (lf 9371729708147047514152) (lf 1523894) (lf 1523894)) (node (lf 7583965261) (lf 747686059164614682) (lf 7583965261) (lf 7583965261)) (node (lf 68727597867093) (lf 6272586617472006963214) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6107144219) (lf 7379481334988652527632) (lf 6107144219) (lf 6107144219)) (node (lf 8389107771) (lf 8855337970971087274030) (lf 8389107771) (lf 8389107771)) (node (lf 16577650887) (lf 1044928582843695146) (lf 16577650887) (lf 16577650887)) (node (lf 17047716058) (lf 1098969576328445972) (lf 17047716058) (lf 17047716058))) (node (node (lf 810742502202318980) (lf 9371846792941266337816) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1613893) (lf 9298239987019668127816) (lf 1613893) (lf 1613893)) (node (lf 6376054863) (lf 6125012661583527231496) (lf 6376054863) (lf 6376054863)) (node (lf 3490077) (lf 7748542322750639390746) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7453250302387237781643) (lf 3162467) (lf 7453376426261984362564) (lf 7453250302387237781643)) (node (lf 12684992677) (lf 8043555122140730982430) (lf 12684992677) (lf 12684992677)) (node (lf 44535388921925) (lf 1098955282677243916) (lf 44535388921925) (lf 44535388921925)) (node (lf 8855486620552901755048) (lf 9002749775282748817420) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 97316511015053) (lf 954875284275494988) (lf 97316511015053) (lf 97316511015053)) (node (lf 1515703) (lf 9150485872852442087464) (lf 1515703) (lf 1515703)) (node (lf 63227757764691) (lf 1157559254988521498) (lf 63227757764691) (lf 63227757764691)) (node (lf 1135043461982617780) (lf 7453232281387094294542) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 15944730714125) (lf 8855337954478412857360) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341815) (lf 8855401021365870575662) (lf 4228341815) (lf 4228341815)) (node (lf 14564368585) (lf 1157536168196784198) (lf 14564368585) (lf 14564368585)) (node (lf 17114783967) (lf 945864778902454292) (lf 17114783967) (lf 17114783967))) (node (node (lf 127004935774343) (lf 6346436651858344083484) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630279) (lf 9372062995410194464846) (lf 1630279) (lf 1630279)) (node (lf 778329) (lf 9076536749378697986056) (lf 778329) (lf 778329)) (node (lf 3309863) (lf 7305676355290286866468) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1122439) (lf 3440961) (lf 9076843009546522525732) (lf 1122439)) (node (lf 128104984289447) (lf 8855220867485170778140) (lf 128104984289447) (lf 128104984289447)) (node (lf 40136939708425) (lf 1157502079175065608) (lf 40136939708425) (lf 40136939708425)) (node (lf 942187) (lf 9076689871766028861448) (lf 942187) (lf 942187))) (node (node (lf 112711552966797) (lf 3482023) (lf 8560235117180634153034) (lf 112711552966797)) (node (lf 855780697969082534) (lf 9298059819944828796958) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 8117504253868195217548) (lf 945844441963970574) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523751531) (lf 9076680866765797359628) (lf 8523751531) (lf 8523751531))) (node (node (lf 46732801187861) (lf 7822122127965194256400) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639145) (lf 9150666016837537234984) (lf 12416639145) (lf 12416639145)) (node (lf 119311307530437) (lf 765703206922960934) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775308983) (lf 8560235084195285319694) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10671579279) (lf 7379409281792660979736) (lf 10671579279) (lf 10671579279)) (node (lf 516157) (lf 7896134305132256542774) (lf 516157) (lf 516157)) (node (lf 14698569931) (lf 1108013062487457896) (lf 14698569931) (lf 14698569931)) (node (lf 3482023) (lf 9002749782979330211866) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1188989886728962057) (lf 3342663) (lf 8560199068592405823526) (lf 1188989886728962057)) (node (lf 32438747504683) (lf 9371846795140289593372) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912455598217) (lf 909815644542287880) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577798375) (lf 693631310173995020) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365067) (lf 3449251) (lf 87420906365067) (lf 87420906365067)) (node (lf 11879702673) (lf 6420241649148895789096) (lf 11879702673) (lf 11879702673)) (node (lf 999913480378728646) (lf 108862456250388) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 16175145137) (lf 738668406630416398) (lf 16175145137) (lf 16175145137))) (node (node (lf 48932092846089) (lf 7600815242275805528080) (lf 48932092846089) (lf 48932092846089)) (node (lf 12685107355) (lf 7379508373079091216430) (lf 12685107355) (lf 12685107355)) (node (lf 12618104422856315822150) (lf 882798990016725025) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 113643749955257345633878072) (lf 891802890870751252) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1351717) (lf 7379508360984463310872) (lf 1351717) (lf 1351717)) (node (lf 2105533) (lf 9372026955618059157562) (lf 2105533) (lf 2105533)) (node (lf 14832853197) (lf 693629111150739464) (lf 14832853197) (lf 14832853197)) (node (lf 3457297) (lf 9076563780872066908186) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7379454317793767399558) (lf 3539285) (lf 8560181056392919564330) (lf 7379454317793767399558)) (node (lf 11068316686594672508940) (lf 9372080982320913285148) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1486246156383649867) (lf 765688905285771276) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 136905372803303) (lf 7453178237092054122508) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7600842271574514024582) (lf 3506559) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12416622757) (lf 7600878305864728363048) (lf 12416622757) (lf 12416622757)) (node (lf 7583965201) (lf 1157518573057687578) (lf 7583965201) (lf 7583965201)) (node (lf 13724936103172250681428) (lf 7748326143371455447054) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 50031738740763) (lf 7895990169053459496976) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094009373) (lf 7600977388355065577518) (lf 4094009373) (lf 4094009373)) (node (lf 8120901719) (lf 891820489163980868) (lf 8120901719) (lf 8120901719)) (node (lf 17047437498) (lf 909820588183601172) (lf 17047437498) (lf 17047437498))) (node (node (lf 1026919682631049348) (lf 9298239960631389061144) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 178125984563269) (lf 9371900864724097204300) (lf 178125984563269) (lf 178125984563269)) (node (lf 6375989279) (lf 7453178234893030866952) (lf 6375989279) (lf 6375989279)) (node (lf 3490079) (lf 8560235090792355086362) (lf 3490079) (lf 3490079)))) (node (node (node (lf 42334217707533) (lf 3309923) (lf 7748542345840383574084) (lf 42334217707533)) (node (lf 1433647) (lf 7895990176750040891422) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 88520215658510) (lf 114912724082885) (lf 114912724082885)) (node (lf 876619) (lf 7305658327697637818380) (lf 876619) (lf 876619))) (node (node (lf 114908697043081) (lf 5829855753602429288464) (lf 114908697043081) (lf 114908697043081)) (node (lf 1564855) (lf 7822347321140702724136) (lf 1564855) (lf 1564855)) (node (lf 63228026216531) (lf 1157516374705487908) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528440377431) (lf 7231889366900686536718) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 85835946946058649289785356) (lf 7600977371862391160848) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4228309039) (lf 9150666020136072118318) (lf 4228309039) (lf 4228309039)) (node (lf 14564270233) (lf 1157559257941311558) (lf 14564270233) (lf 14564270233)) (node (lf 2105473) (lf 945866977925742612) (lf 2105473) (lf 2105473))) (node (node (lf 1035923583082487942) (lf 7379454319987958022172) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 179226167279687) (lf 9372026969911710318676) (lf 179226167279687) (lf 179226167279687)) (node (lf 106390194915959185433296928) (lf 9076545756577952743432) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522857) (lf 9002776810074652622884) (lf 3522857) (lf 3522857)))))))
set_option maxRecDepth 524288 in
private def p36392 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x190c10151c1879e0fca8dfc42f098146f61e88407001921d63d18874a3771e7445e4ac58bfe1f44466886a870f2ba41c38ac4a35746ac0bf480b919a202a438c1b90b96027c0c748538f4221c42ff42618b6e098423e880d10e6214a46bc8d911ad46e66838d05079946de31783f2a36b0d1417e82d698b719c43a84c5998b631641e651b385860da40e5827ca363190c31451af8c5618a28d6c36905860f328d5c7d7075e1e844114cb5996632d41e651a99a3e34841e651a7805e003265dccb919760f328d2c45f223f447c12347b58f6a231c42351478c42451c0f451a3817a46863db8838a33f4304423519d817a466e3f987b791661eda8ccc3d308e5465e1a68258a32b23343e85193875e227444f882084d3019c13480a0a32339041738e5090c32364430518fa23e11828c6c78f0f161e245fc86a717e54596143828d1921437e8b283fc907b219c41e47958f2a437a8c5c2850491462600e80d6a30f07a48c2c1c7230744bc3f7513b80c644ea8c0c78f0f161174894c4750d2920263c7878d22511e663cc8808a2ff20241ef917d8f3220ca8bdc68308c6447c1245179a20a0ff28bbc1ed22eb1e643fc51738ff210048b8c799107d45be46387b4a2db15440168138a2d700440ed51698f1e1e3433986750832459e10283fd03d2459641e88670fed4556009800ca29b0f5420e84231ae642c46274baf8f1e1e343298655175d44a63298655180942c600990ec99ab44a43104c579166212243dc78b0f121d5c3c58789109645343ac834d10f52c7e3cc87ec90f707841dc83c9053e0cc41e28c571aaa42c43408249100220143c887950fc621ec31086330c6e18ac6ca8d151b2608cc10481c70da62c7a62bc3310c1e181c2d386330c6e18ac8aa8c57021a335262bc681050e1e3c3c5916504b6097434d848f021a315a8b2c243100220143c887950fc621ec31086c9222207128a6d14d0c1e181c42585a722bb0f4c314514d909645348ae51638f1e1e2c8a2516187a6005c24483f4a2bb33bc0848cc6a29b1e2c3c48759069a188c30786071096169c3c7878d0c2a0f241df914d0de644ac297915d22bf09f434b515d8f1e1e2c2448694a2b707248acd12f100145368a686c9021a33da8a6c331229a356c8abc681219d4536311878f0f160f241df86950d2e123c13e81bf229a1a048aac10d19bd4536311878b0f1e1a5423a862110ee21ec3c88795105220148a6851307c5453e3c7878b229d2e8635786a71741454e00f800ca2a3007c11c4855912221528a7c26b0d2d45363c7878b0d2a1a5c243825b1a0e09ac6a1914b850e09128a4c621228f1fc44638878a28b121c34a51438412071a8a0c28d03d944fe2528d80a27b10741fe513b802e0032425c78b0f121d642cf834d109544e608e8ccea26f185430780190a6d44d629386f2a25f23143f147af918a1eba896d11908c1446e8648848a22b03d400e90e980c6036285cc25b0d2d212e85c86230f1e1e2c34a8697109642d633f86811a9d212e12d84750b060cc41dc81e107920a7c89687950fce1fcc41c887b216a160c23a90bf100e1e5c425846104b6188c3c6878b225e363c88a864121d2363437a912b05b2343c88d81c2a22b363c143862303c21e3c3c687891aee192c88a81e9040a19f420c83ff0e0a44ce3868b86a25f0a1c31183d50f1a1e2430c860f0c8a18fc6bb911503d20bb488d872d05a609e429c850903a6127c1ff841907e542d6198912d0f2a21ec41c87f30fce1e343c486190c0e353c85a84bf1a92129420083fd0a7210648979131860e1cb2897c62303c21e3c3c687891aba192c33e820503d61c343828bf6a16b188c32086451aba43a46ad912b1a0642d40e2512d900a212485f84611a9d44ae3c6878b05ce1bd2894c87f224f4474231512590f643a285cc33107aa42e4314512388c2448687f83dea23f201c88ec8671095446e68782091b11446642586210f2e21fa88bc28721ea42fa85cc1e107720f2414f878d0f12186430a8607078a18cc31a86370c5608cc85c872b21f60bb425f8449222a353c6a190b51ab23524252841d15d944561439113a18a42fa85cd0b9216a1a0485f88050f2a21ec88890e91a3a08246d051119a3608246ce50b9878a0f240f08233163e42e46b991111ae142e61e283c903c208cc58f878f0f16444c6ae8da31b421a0414390b915a22b54400864f0dae1e4441483e0a2272c7c3c491111ab61a0414390b915ae200c38187938f261fc40f351118d8e1cd46c48d59221f19fc8674b1f8f1e1e343c48b27163e1a9c569510da1ee0b5a885c06300520032884c4a5220f118c2009105a1c2211a881c46122030f8c87fc84521fb231441450fb8f1a1e242a78728a1f308140f450f785da07b287ac8030f261fc40f450f380c643c6012800c811305dc04450ef80c643b600e800ca1d7018c00650e98d8e1882873d0c304914396310840121c721e4870c8c7106d437e4028246a1bb18848658248a1b722cc40250d98d8e435e3ca90d590f618825a0c78d0f162d045b486d916d5434e3c987f103d943462a8850ea19f42e4866c62121972014864c8b310f5431e85c90c583da430e40190c1918e1fc285fc287217b1a0412450bb821a355285cc287049142de14381eca16b35641048d02a1670a1c6ac50b1850e34c2857c4030891) (ReplayFast.packedGroup 6 0x2ecc2149222a45b01a4006428185020f82915c655164548a631d81dca44f194457d5225805a112a911c41f1af948863c7878d0cf61e2460889e116462f6432a8039188d487e3c7878d0c3218541e483c50462112c3218672a2731b6489c521d8056003290dc6ff0c41486690983dea42f11141f8521587c6484e14081c6a4231e3c3c68643044619d2876c06d21d9483e3d187c2a4170f1411d82330042480e007800ca237438c3104be5853e0a8c01390ea97c71e343c586f497c301940c640538c320f2c1e48053020d2f7e318878f0f1a190c10d867497831e2c3c491da971f188488d845e85a30b4431991d885a32e3c16c878b0f1e1a6c12d87890f1a2f8c5f28be10c32185430792030dae2f7c90591d90c4618ac31a852d241e1cd43278bc1089243ec6b982d11a39483e68c81c31ad9482e3c58b8f0f1e482c34d5203971e1e2c3c7869b0f121e345f18be12406482e0ea8694971f1e2c3c787890f1a2f8c5f28be1171e433436c9203241318dc34a5205804e0032901c78b0f1e1a6c12d8d1b23b218ac31a8d9d1ae2193c32891f987be45f614081c4a19b1e343c586330de91f463e888cd0f8d30e63c5878f0c561a5244ec79f113919f6063800c8cf719f4311867a976730f461c841d188d2e6e13c8696808301040064b8b87920f141198239002243b23ffc7a30ffd2d4611581da95d344dc00649c78aa204da4b5c073001923d63e481429183023c006489b87fe1e461f0804da1fa20d2021c7890f1a2ecc3c58bb50c2a183c02680430c6a18ac3198d9d0dae14dc5d540438f121e345d9878f0f161854307869500861e442b2856917562e6c1f2852e90630ae426f86ba8f23010c3c7878b0d2a1a5c3c4860f07960efc3c88831145a027c0c84831809a1e243c68bb30f1e2ec43c58bb50efe18541e583c50b760d843b485fb11960ea418c831b0f362ba44e3889902961aec02a84db17351e463c4878d17661e2c5da86150c1e1b3436b8531175517ee1b085bb0e7e1da445d8213919a232a021c78f0f161a5434b804d0f121e345d98bb1176a1dfc30783cb077e010c5748319056e20c4109873f117622f43cd879d1196226c35d85fb09be1da44b58361012e4822109c213037e1e3c3c586950d2e1e243c68bb311ea18541e583c50ad215b45cd89c7029644dc025800d011e0b5c12791f8842720c43c4878f1762010c57482b70f1a2ecc18c804d0efe18541e583c50f221cfc2fe856d0d76271c44d814b0f3a00c43fd82129063010c3c7878b0d2e096c34a804d0f121e345d98bb50c2a183c1e283bf0d9a1b5c36786d917562e2c29b82eb090e0f9416b914f0cfa0cc46ac8d890d061fb686682468f231e243c78bb1056e1e345d983190f161a5434b804d0efe18641e583c9117a23043ce879f11361ff435d821309be00c44b58097020d070e0e183e286bb1e443f181c885a30f6c0e1c833163e0722021c78f0f161a5423a869704b601343c488f50f1a081402186f30dea18a4288852705b2072c0e1864305a20d723cbd18303d50d764258cfe85a307043f187eb0f221e5c3f7883107c607ac69242818fd60316433883080871e24021878f0f161a5c1e283bf018a482c5c541c39a3235b40e187ed22fa0f8a062c7890f1a2ecc5cd85690f1e2ec426d878b0d2a1a5c0268bb50efe0f241dc86d906ba0c546ce873f0ce6190c45d88bd1a721e6c3ce88cb11361da435d85bb05020ae45168b5112d6027c14f82a5018a0b42021c78911ea010c334c6690c51010e3c488f50f1e1e2c34b8695240601343c68bb3176a367436c8b8b00860b5a901c78d0f16186430a86f30c520f943349204809b1e243c68bb30f1e2ec447a878b0c32185432686510c9e2ba45cd804d0c661a5c34a86f324060f94224520d8c9218a2026c7890f1e2ec43c68bb30c9e2e6c3288ae90c9a23d41e283bf05ae0b4c021863705d5010e3c7878b07920f1434b8695039608ec021804d001a093c04791b2a417072c1755209832228b2903c515199d481622492038f1a1e2c1e483c50c521bd43249201839608ca8ffc04d001947f603590f09053188441491fb918a21da8fcc78b0f1e0f241df915ea3ef18dc34b51f586960b5a89bc61507960f1400f814a85a31e2447a860f07960f141df91f500e200346678191145a44dc17582d0a3eb33dc63d87890c1e0efc1e5818f145a05dc66742d186960b4289bc7890c2a0f2c1e2913700222eac0a5811b138d47ce1a782d6a3e318ec89551ef80d605d28f6c34f02d947ae0cf816ea3d30194006512388f2448a8f3c6190c2a005c0078452a3cb1fbc3d3c8c50f4d212e3c5878910961d5a8b8c7f922e20ffa8f1c3c9077200bc014829ca3c3154420b51df80d600328eec2db0391476e1a68758a3b31e3c3c58694a3af1e242f8861c82cb0e3c0b281aaa3ab1e142af85d10bfd105e1e88416a39713a48e54ac5958a061a8e9c607098d47461dc86070355473e03280a48b571e042d585ff0eea235c43451cd8a16169a4cec0b3016226728e5c3e5089547262bb8530952b0f3c27185e5238a2a5430e84650aee0fd2633cc6518ce0f328e3c3e50b8a127a8e2c5bd0b7e0fd2658ccb1195e0f324d0c9a1015e26ea8dfc81d075d432e31090cb04892a5627191bf0c3929ee54a80b3016229ea54aca95015e2d528e1c2310476)) (q (ReplayFast.packedGroup 6 0xf1415a82b3055e2c8c59e8b83236609340a5804915d103a63c4878f103a1e2c609836103621e34608877f0246049c0928abb00860c441c083af0f121e3c0728b930fb606c4045878d1822186430a83cb07920f140a580e901d6263c027810306ae19ec0568ccb18ea05dc0cb40eb81161e3c3c488fb056a0acc1578b23167a2e0c02491b3049a0032074c78f0f12014402a898f056a2c8a072c81d0fb61f1c3c587890f1e304c1b081b101161e34608877f0c320f2c1e4831501d6278407685f70abe302409181271576010c1c083af033a02b4081898f01d21e3c3c483a301ca06740918aba81d31e243c7878d182203b42b48bd90abe30242fb87c701d6278418a881d0fb61e2c60983610362022c3bf8123024e2aec0218381075e067415a80e91646015460f40ed8f121e3c3c68c110f8e03ac4f083150f16304c36c82d911761eec0d8808b11f61dfc30a83cb078a1cfc0f8811f029644dc5ff8031009600340cc8357131e1cec63d80ed01e51cee045878f0f12136426e82d117b20f9492040ed8062022c3c7878907920efc1dc82b505660abc5918b3d170601541268bd904fa137491a80ed015a0a721abc04f00a2489a0ccc3cb0f121e3c3c68c110f8e03ac4f081f1062a1e2c60986d90efe22ec39d881d0fb60d840d8808b0c320f240bb80e71812048c0938abb00860e040cb83af015a03941ab40e790d61f6c3c587890f1e304c2dd81b101161e34608877f0c320f2c1e487050086048455d85db0bfe066405680e706af040c4c741f18f121e343c78c110f16304c36c82d9219a333a025c04b0092489a075c315036215b408c814081171e243c783bf0c1e0f2c1ab80eb11f6022c3e4800d00ca063452e86cd03e22aec922830300851f261ab87890f1e03ac47d87c9001a1e243c7860f07960efc0318065031a33ac52e47c986ae1e243c780eb0f16304c47d878d1822185430783cb077e1b5c5ff8537001a44ec0328069031a339c52e47bf8f1a1e24323922a841f083c3e5889f0ff91e960d992368f3b1e343c59134895722fc3e443578f121e343c78c111186278400a801709561b3418d856d0efe0f2400783c511ea08ec326873f117a1e7440f88b90f4a20443168be303e22aec04581e106ae010c1c082ee89571e2c3c4878f18261e3460886150c1e0f141df84aa83e307c407587890f1e23ec0068017002a230c4f0878b18261e3460886150c1e0f141df84ab0f7e47c436680eb0f121e343c78c111186278418d856d0f161dfc30a860f07920f14007801711ea08ec326862d0e7e1bcc90f88bd0a5e1e7440f89c706af022c3c4878d0f1e304446189e1063606cc3c58c130efe0b3c0f78bbf17060d5c1bc83af055e0aac4c78091167923d600b800f11861e3c3c686190c2a48848f3844b0c8218b433a47bfa3e207c407588c30f1e1e2447d878d0f160f241e286f50c5a003400791e70476488237bc52f0ded1e7e40f83ae83e30f2c0319230811703ac3c7878911f61e7c006878f0f161e241e583c90772019c031806503e20a748e88b83157602bc4c7808d01161a6a3cfc7890f1e230c4f0878b18261e3460886190c2a183c1e483c5077e00540078017046248848f3844b0c8219d431684ab8a6e0bac5ff9139172507c6031806510f6322a075c0eb004a18641e583c9003e0412075c01f0f121e3c4c788c313c200b40758bd9006a00946118c3d0f1e1e2430c8607098e12b45fa40eb804a00b430a861908962f848e980eb0f121e3c4c7878d1822230c4f0856d036601e43c58c130efe2fd40f88b8301660abc64c80ef095612943df8c9d0f3e122443782d10b6e17fa0f8c3c9077207c415240eb8f121e3c4c780070002230c4f081b300f22c8c01982b5003e488447a879d0f7a03cc07584d3015a2fd48de8be091eb00cc3c4878d0f1e304418d856d036623d242ec7c9117e1ef23d0c7a110b92f863c4878f0c320f241e58105131e185430384d309ba13645fa8bd905a21304244844a918744dc5f0481791860bcc3d1c7a3102d2f86921878f0f1223ec1e583c9078a0efc1dc800d00ce018c032806917c2474452e8abb19ce4914021887b06060a7464591a905122e0a3b2c7d70f42234c3b2524587021e243c6878f18220c443c58c1306c216ec3bf887b0eca0bbc46488d991b22042675c78b0f121e3c60983610b760f2c8e88abb0f1a30443bf8cf71952065443d87651a72232418187a50086204418882ee99cf1e243c783cb23a22aec3c58c130f1a304430a860f0d9a1b5c36c8bff172614c4673813906060b3c5df887b02a23362673c7890f1e0f2c8e88abb0c32181c2848551181e13040a98bf5190633ac2538ce6a48718541e583c5001e052a5f0c60f07960efc5f052418f1e1e2430c860f07960f241df849f08d201bc0398467181e040c0c791d117ea263c52e8abb0162054c64147cd90e61f32859c2b10d753496692923f083a42cc69a523f9a520a1c6a44d259a860a1c692520580de481291ecd7d094a3622915c30b0e55488e1b081869767488c5d98d61084635b2913c78f0f12489c327922aa44f1e3c3c4922717b121a63ec8868a4771f2445f886ca4731e7c3df48658f4621923ecc8d90fb148de0a287d1030d22c646388b0a46b0864914522f8f1a1e2491752338c761bd2918c06523a148be2ab8728a447) (q (ReplayFast.packedGroup 6 0x20245ea50cd8e063012675d1c3002614bc37982ea959f1e3c3c68ace96b319443298b58906f188c3c7878b1afa100441b88c7100642e41214ce796fe2b4432a8b569817067c09c4b798f1a1e240258c0b0ca22c6a567cb79159e19445bb4baf860e0b5a5cac30305ad21f643e862095cb1e3c3c68ae5175e2e543288b9695cb1e3c3c68ae315ca193c56e4ccf82d6189c30c861508921144661c01322a5318e8a481ea984700448a94c1f86620b5a5f4c6a716062fc432a8bc2960b2c0c582864f15d92c9e3c68789244e2c9a021c78d0f12010a5aac78f0f1a2da45b3864f16a92d2e3c68789244e2fda227cbef0d4e2fa2021c44f00861c0c3808b4a80871e243c6844f00861c145be4c11804a067c06f4c0f908e1ad4446c8c7111930268b981ec97eb42e41224be38c9e2c5a5f0d14903d92f76440862090f321e43104bd982d6189c30c8615089242c42284bbd8c461e3c3c586950d2e11d412d82d0969f200c1224b33801e454a402c6270c46005c1f842d18d0646920b5c6230f1e1e2c3c4875717b205ac43d87890f161d6419883c9100a02b41dc8bc105462d3c168878f0f1a2ef469682890d02190c32482491b1235dc40184ad118e2d9c5b488370c9e0ff2596cb330d4a2cb25ecc4690d292f261448244977f18643038649097d2ef630c860709892016311878f0f162d3c5de869700de01ac0318bc105a2188c3c5878907920efc12d827d0d0221ec3ac8d2d0662191c123912b1b1e201486c8d8c977b2d3c64e86230f1e1e2c3c4869508d21d5a5c9c41d07bd2d3e311878f0f162d3c34b4b5f8432076a5a7c25b17820b4434186230f1e1e2c3c4869508ea1d643ab83310b06463c123497f8d5e1aa4025492d92b225fc05a892c956f093434b4961956e24cc05a8960956f02c40598a8085a3188c3c7878b05a22adc34a8487169e01dc0b5c78b0f121d640b58756969f0f241df83c5077201ac66f8b3d821232ea574c62121c60ff255bc2d1146b188c3c7878b13c3126c34a42d1946a018c64880691a9e0b446ac8d430f1e1e2430c86150c0e0f241dc84c5054612a44f08d4908921074549cb5514b32f243538bc293c30f241dc83c5077e19244f091a8946b188c3c7878b0c32183c51a849f0d2928d616883cb0c320f241e283bf077201bc03981031922296451a84ad1a92192443d91a894b3188c3c7878b08ce1a5251acc91079647446ac8d430c3218541e483b9054621ec69086491a92112420e897194f625c2168cd4307920f141df83b90c82190c14f8d492352278463182d11a9e01cc43d42d18f1e1864307860708aa129423c84bf093e2f7416886a716bd2786032887a80c3183c30a8537078a0efc175878d198636246c78d651a1e363416d851b0e6a2e4202fc0610002017a4e3c36f0321263e3c382b70ca61aea449c67f0d66117c88e889291f7179c3be48f58bda1562227cb4f22662de2226c44d0c26113a465c4e90b7e1872461c4f1020506460dc8190917b0f3416f827c917704e409a801f064e052a45cc3610ecd21a631585f3073a0d5c3be4865802618bc90b48438c6a0fc240fc63507e920762b885eb09c618721ecc3d909aa11f2408c02501a91f862ff8869033916260cd858910ca1f823fec1b106be01ec0c347d78bfe48ec0a047cb850e34d23e4d17103d50fce31a83f28f8f0a5c12c47c3a2fa0f823e0c27d093e1a6a3cec637229d1e6e32290fa8eff122403480a28ecb1f0c41388428e7721cc3e047298572137c07741438366050a2b4c78d0f1218fc394455fa3ce0032269c2d90de90e8e31683578c7e18a218cc5bb0eca488a18ac55102650abe1e8801308660fc2130c6390f3907c628886f2833316ec1b087690306234c0b2c8730fad057e3c7878d0c8219d2092c6330c51039e0738a59146a057c4fa40e781ce2a4c0a98bbc82430f4486840ed8f1e1e2c075c6330d2d03a68c986ba81cf05640a88ab6811718e4314404b8f1e1e2430783cb077e022c025819114b90396219805880ab1424297404b80961e6c465878b0f121e3c60983610b761dfc3b340518c7a0fca027c06f0019012e3c587890f1e304c1b081b101161e34608877f0c32185430783cb07921f1c45d80e51726012c4f0856d0636050c0a080310236041c5ff898f006600d45918bd900a206fc0e58b3d00f60154229804f0a6d015615983d707ca0b4426c826080a31dfc1e483c5077e0bac11d804f8d9a193439f404b9176022c3c4878d0f1e30443bf861907960f240748c090abe012c4c7810706ae013c0288b230cf60c6463a8ccb0e7a05dc073404b8f121e343c78c1101d230240728b9301d6012c18c80551645012e3c4878f01ca2e4c0748c09103a06c43c587890f1e304c1b0877f11761e34608855f01d60ebc435861507960f141df814b00aa03b4008804b05d61b3439f40eda26e0f2c1e28615029603843c4878f11f6016c00687890f1a1e3c608855f0f16304c2dd81b101161dfc30c860701da2aec2ed83850bfe2e0c26c84d305a22fd492080cf08ce10cc26040ed8f1e1e2430383cb0242010c1bb837f177e2e0c065816480ab0f2c1e28615029600c489b87890f1a1e3c608855f10d61eec3c58c130b7606c447d877f00aa01245ec84dd0bfe475407885db181e02b455d91d102ce0032075c08b0f1e1e2447d86150796) (ReplayFast.packedGroup 6 0x114c008853704fa03b2023c64d008d2c16324864302d6189c30c8615089211440109154946b1cd438846518f1e2c1451a86550ca22f0a51ac78f0f1a2fc43298bc4808f011c183864a916b082c0f5404780961e343c480470c95010e02585510085220602587f18f161e24380c59f0ead11ce44888b483e7082c3e4404b809607cc324864117a9012e02281f30c922f0466c8a35015a0ee41e482a50c8a19040b586270fe21c040258da10ff212a42398d8e809707cc32086490c8a011405683b907920a9451a8bc119b21fc402587018f1a1e2469a8d3d0ff21c045ac47f98f1e1e345658b690ca22d9a025c7f1008a07cc3248bc119b228d429c80ad07720f24152878d0f12010c17691410ff2206c4408bf50e02012c5c386a124351c063c7878d0e021a945bf4bf58f1a1e245b6870116d12d660258b870ca22b5a3f8c04503e619245e08cd9146a14e405683b907920a9432286410f161e242028ad31a6a36846ac80430d020bb40f687f1118e200c8c58acf86621d6251ac1f30c920f24320816b0c4e0f1441b804503e619245e08cd9015a0ee41e482a5146a10245698ace88e711cc572c5a510f52b3e32086491a6a1e2c3c48ae4946b0114056864907720f2415286410f161e245678ae51a6920de119823900222026011800c83e7011405686150c0e0f241dc88370c86191c2ac8bc1054607cc5ac8bd3051220242568d81008607d46678ad29013011441b864703e62f045e982890c862d641e483b9015a0a8c3038619098e188c3c7878d0f1618541df8b6716d22d54328844908a22b2c10c8697146a09f20f9c045106e181c05686150c8e15641e483b917820a8c0f981f703ea33aa0f9c16b0c4e181c30c8045015a131c0f98beb08de190c6058615101211445fa8c2380420032605c4ad1af92fd630c861507ce1122498c0b3016a24c2569c78d15a52c163c7878d16092f4e6058d5c977b16943ab4b63840a451a5accd7d1b4214ec6c94837808a2d6431f8bc119b22d8c29c872705ae2f541988837177a12b46944bbd8c4e05ac5de8d491afa1a0487381e90416082461e8c231a152ef62568044906f011466c80ad07720f2415286070c32131c3c7878d16ce2da456586511ab21a0441b4b63977a2d663c5878916c634f4572d0d90eb12b4e5728b5915a6193c5634af3963a193c5794b638c2a181c2ac8045015a188c3c7878b07920ee45e9829d19b2010c1768b6318163244340914116ef1fc4463880317e92d8e3038619008a02b4263878f0f122d8c5bb86a516f9336614682891a413246694853b1a61302e6aa853b1a912f560b5862707920f141198c23047120263c6880917a930162008bf7a1c2200a5f5c4a9095a35da5e9c045015a0f241dc82a517a52f8e0f687f1118e1f940e44bd382d6465a404c78d17a620245f14be9800204e2022c78b0f12476c0224bd597a62f543288af097b307243f1c62123f61f8a5dfc4010d6622cc41c4bbd8f1a1e248984bad8f1e1e245494b9fa1be07b25bcc849107122ce459888e969743044154b1790520f8a572c78f0f1a339a52cc02518152126459888f0d69113e5fb8b690d4e2fc20f9c78f0f12113c5b140478aa61cb2022c04719222c5c66f90bb0f121e2c52c86491a92191c6ae86431ab21d5c2c186230b3e2efc6a78bd9008a19fc25281f903e62d2c8c08ae510921c2486b4b1794b2191c6ae86491a92190c6ac80270f121e2c3ab875902d6185430385a502d2168c5df8d550ab2037c29d81f9162d29663c4878b0eb20f241e283bf077243648d440478f121e2c3ac80470c8e0d3c43d8c8b0c7e191c3228a590f121e2c3ac834f10f6336432390fa94b31e243c58759069e21ec6948d350eae160c198816b0c4e1e3c3c686190c0e167c25f8d2d17162f642528b2717d245ea023c0470c9229645de4b17804e05ac3c680df03e62de458b86a5173e1c0c5f54b178f1e1e3460287031759296632486150c0e29642ac80270c861e345ec8cfb21c644ac0fc81f3164e2b943868b16a2570c0c6754bd38f1e2f4a675c62702d60034311878d0f16185430783c9078a0efc16981fb03a233aa871c7890f161d641a786431b2604346794cfb8f121e2c3ac834f19f629640868d98a19b0c0c09c4a598f121e2c3ac86490c861d5c2c183310c32181c2cf84bf17b22964340804504fe07e40f98c83164e2b9438490dc99431a0486e4c839b1248f48bd40458c4e009c0b5800d07920f1406c830305a607ec0e880452385296630c86070f121e2c3ab859f097e160c3ac833102d61e3c6c78da1227e36048a68a5922f52ef63c4878b0eb20d3c3ab8c9919062ef464e859f021a32825dec7890f161d641988bbc808f1e243c5875907920ee4871829f22560d3c43d8cd91a7a43ec3c4878b0eb20d3c43d86411a6a1a043ab858302d6189c311878d0b3e34b45c580470942433423182cf10921bd445991251a71011e313802902d6003432086190c2a03642a8850b0822011c1f48452a19b1e243c587570b061d64198878f0f1a1284202840d22f62b9459386a70e1a4332895c7890f161d643ab8331069e21ec66c8d29177a44ac6964bbd894a2ef2895c59f21f7043469850e38f121e2c3ac8c8b21b30d3c43d50d1907a10025e9cb1510122f4a593c78d0f12012c9138b270ca62f6a58bc703162e)))) (q (q (ReplayFast.packedGroup 6 0x105293bc6390a4e0fd28c6c419231949d629c850e99b314e466c5273872e0b5a938c5ed0a1d49be2c685970c3949b62b8850aa4d7005c1f852698a461432933c5c70eb94996293850a89f713ec1f1526382163cf28f0d0d518ae478210fc21f03fd062e0b781b903161872930c74d0cf5497e0b58806a48f00bc923525d8f32091292dc0130866470292cc31b1049495e10381c4a4ab446c9285253802644da923c641248d49462528400a49f12941fd524d866244325f0d0d521b62f84124524b8fbe0eba883c58308c520662509106866b0cd40cd87df1031492614281eca48f10c420a48c78662231a922d11b07fd49062b9874ca47f4564122523b879e18bc31450ffa1fe117a91bc20b228d48d686a828521b60912918c207228d48be20e83fea457042c7934be181da2f82913c2850489488e21183fea4430bb41028200a43f1cd4371521b837606dc0995217833e2042908c33b05a90cfe19f9210a2fb18f48be521186920f328fdc10b1e6547c62e68373032147be24c83f4a3c3140423151db81c6021a8eac2d90df1474e20f83fea31b4634209479f841a0712158c2b10f3d4746101820104fe0814122915903891db63b6875ca3970cc45ca51c7a242117a8e2c30323e5470e1e7800c81170f3c04551bd8e6a21e44588710a36f04348d6c10b1e5146ae0868fa6a34b0cc4124519d85ce46028c9c2ed23e542ce01683d12165463e0858f38a31b128422f5181869e0b528bec01903bd45a622f841908ea0fc25e9c3d117a544ee219802300b142ce00a91e8938f091c19889c69a4b091c5ec8c5b86622b125e9c02d23d12b1616c82d4938f0b5416c81c89343161c893499d894e1002466c89d0bfd231e2c1875e8b1306bc2c448bd86d222f2462c1b1158922fe0d891aa8b570df42d543f3879e0fca45cc04302490c660d8831891532f0469245fb8f0617ea434c78910d106660d88198914b26744d0489f808645a2024cbc1009122465e08bd287b316c41ec48858f0622e2441cbc1247d21ce3c390b290cf06c49114841864a46b23c2c78d18b51cfe3c2873e8e7b1e1439e4185836206120c1c1b1030505fe0d8817e830306c40c041878362061a3bac7810ee903ce0da80f281df06d407746bb8f0e1aea0a2c1b3028905060d981408ed31e0c3b447638f061d8a3b3c7830ecd206e43988408fbf21cc3ef47ad90361eb23d8c8670f611eae43387aa90a3227c4284863917e218a42cc8bf10b1204e45f8812821f2334087484f919a213a43fc891115121be46388848f53231c3d4486d918a2292435c8c51105188643f86208bff21bc2ff482390da17fa410c86b0bfd0ebe41183ae8f8b20841d7410f8f8a043a4c7c3cf2275066e0d7819a832f06bc0cb40f1836a03c20cec1af0339136e26d898e813302644e348fb8f1223ea461c1bd11851dfe00b877e80a300640284843879e210a40fc3cf103d1ca60da872890631e1c4185171805a47828aac043245d453e1e791c4a29b15dc8e5513989d2471a134c01504d144de1e791b6a26b25fc8c64107837a041a080c1bd020104160de8104831b06e40c643f1879e0fc2081c1bd0205063e0dc818e88df0f4c23746c58f1e1b121f7c3cf07dd0fd61e783f48a170f5428551338d0611821f6c3cf07d910561e8841488230f44208441387a2104a286c3d50a1911b61e9846c829706ec0a5447187a611c23a8c78d0ea11df63c4877c8e9f1e343a7474d8f1a1d323a5c78d0e951d263c68748835706dc0d54ceb80ce33aa432c3cf10c921c61b788709a9301d48cc4875978235223fdc8bf0ff520961d785ff10ea2092413c3af104e2092898c19f01ad43262c18bc29823018c07a80a4911f08240f544c980d63042261c6212192223a153c4c90c0a130a150c2a1076a0a9a895c51107c144665ef80430f1e1e3433a9211243d43ee33f845ea1cb0ff4871d0e10fc943663c587890ead435e3158672a19b363c29d8d84a1771f8c0e2487790ee18823e3c06d0f8d3606038834b04b1339e88c84630b06339c2874d218cfe335267dc02b219933ae136825697d72fac2528c9c99cf14e48724cdf88c633662c1850f87aa143a667c04d07fd32460218c3d860630f2641d10508c530f614b80270405307e20e87918f220ff2605c04d07bd2fd617682d297e30f4c5ea404b80861e343c4804a97ab010c3144bc3833e47ba5dec00f23d12d663c5878917792c1620e88378a260f821edc41d07b51ee617582d4879746740f6416b90ce1ee2025c3070e55011631886288087010c0b586270c461e3c3c583c9078a0efc025864303ee07d400682d303a208ec007804522bd01266a48d59083a350a022c3c50086189c0b5804b03ee00340fa82d303a20f24321823b00920b5c02280ad07960d2c8e881308097010c0b5862707920f140258641106d22061a787588087010c32486070c32011405684c70c862f043c58789160a1d643ab88810662160c5f586511ab20a24641404792fe1942021c04717820f241dc8045015a0a74311878f0f16012c320864519b234d46ac8da10d02010c1768b7703d9012e440804517823364025878b0f122fac3ac875710960cc42c18d2122f634b2076c2ed183d011e32683c907722f0402280ad053a012c0b586270c32185430783bf008e3364569840b0812003428591e707d2) (ReplayFast.packedGroup 6 0x126c13c869a8f5b1e3c33e862b0f16278488c45698f1a1e3c021867d0c5619d410286730832186430384d7097e2f041e483bf1aee353c2b48c2b04fa2fac4bf8289050e32746969115004e43a462080e1007a0ff43d6883e97d70efc5e084d70cfa15a41e48c2b04fa096c6a786811aee1e343c780430c5619cc20c86190c0e12fc44f8d2d223230bc5f583fd17ee0912617c027131d227e3c6878f008619d41e483c503c2227c118911517d530ae33e878f0c561e2c34b4b2d8f1e1e2459645699782353c3408d770f1a1e3c021862b0cea081433984190f16186430a8bdf045634b4225828703d21fdc3f9883d21b60ffc29c8c2b0d360f942b4850b219930ae12d82448cfb010c33e8bad879e2e2e31a8628970f0a1c8654b7f859e077a5b4c4750d352d0610c884e8117186430384d7097e18d45e080430f1e1e2c59d86950d2e022c6ad849b23662d025aac635079e2f5259dc78f0f161a5434b847504b630bc12248a992fe1e3c3c6878916fe1a945c3467d8c32181c26b84bf0c2a112433e88a9166b36246bb841d1ac922a630a86190892181c26b84bf0cfa01243408bb30f1e1e343c58b3508ea1a6c12d8bad094a22a46b684791676445434a8c2b0c6609145b58b691b3a436c36790d49153185430c84490c0e135c25f867d17662f040238b5511522e2c6154bad8c2a1864224860709ae12fc33e8bb31afa35845d68b5508f212a459d911519312cd630a86190892181c26b84bf0cfa01243408bb30f161e2459a9115185630bc567cacf049130be3c58789100e447489985830ead30ae30a86190892181c26b84bf0cfa01243078289175a325420e8ca4966b186430384d7097e1e3c3c5860f093e482459a4bad8c2a1864224860709ae12fc6be80470cfa01245d98bc1051222a464c8b8b843244543e041f183e20f823e0c78f0f16186430783c9077e1f0259cc27d0d35135e2db855f09ae2fc431b8b5d166b0efc5e083c904fa185430c84490f1e1e2433e804916762e2c12e8b2d96722cb459a4b8b87920f141df83b91a3246e420e8d0a96770f241e283bf077231d4635841d18cd2ce64bf878f0f122ce43538b3a96bb01a4247846e909f00840ff4047808e2b4a33ec78f0f122eb44bf8b570d4a2d722afc5b71782010c3c7878d0f16186430a83c9077e18ac33986970d2a19d4225848f045609f226bc6070c32131c2db8bc10f1e1e2c3c483c9077e135c33e86370abe09f4427869a9593097485d455f80de0f4c2af467d8b6e135c3038619098e01bc1e98bc10f1e1e2c1e483bf0d2e1a54247827d039a00340138b8a8b6f18d48b144d789ae2f04021867d03fe16dc6178d590f9630ac5644c2f8c2a1864224878f15a62c9c45486a715e9302e20e8c0a8e5301341fe45b79782181c30c84c70c2a112433e8c2b0f1e1e2c1e483bf0d361a5431b827d0e5216da615c78b0f12213a605cc0b07f9213e23287568f7718dc314467d8c32181c01284c689af181c30c84c700de0f4c5e0878f0f1618541e483bf08ea1a6c34a86370c6a09f422484d70abe1ca42db8027003a19f43dd45b7808607fc3dd85b70cf91eee67f8d191a060a1c5694729808603d406381ff0cfa30ac67f820b1a3119f633e8c47041230ba33ec207041a34d226bcbc10f1e1e2c23a869b07920efc1e9845500de1a5431b827d0abe135c048867c89af01e430a8619089202b426b8bb3003a16de007805a8abf0f2490544d78f1e1e2c57a8af91276135c2db872908f6213c3dd424d9b3a0f440df878f0f1611d434d804307920efc1029111041a34e4625802f03fe09342af80cf052e480c13e455f808600bc0ff81bf0f1e1e2c23a869b07920f141df83b90546092c3dc424d840a010c0df91111a7200bc0ff83d10f1e1e2c23a869b07920ee4209855f049a363496c8c7b04da0a8a126c78f0f161a6c1e483b908de0934151455f88ea157c6c6806f08dd157e96c8c7b00c6157a0afc62b02bd4b6623a84791ae218d48ec52d786461d3a1d4c1b50bfe208c91c84ab01e20ea40a252d58c16180c2bd857523994b4e00c83f0a5a300bc10152cf85420a8c01782bd04010e661cc81aa992b324c64a861c8cb31cd432c52cd883219da889c2d505a60cc41769112a5971ccc38852c9860607ea963c53b24a14b16252845ea58715d40a5528d8a224a325b1c28516c54b0605980f0a57f14e495ec5110a154aee2d1850ea573128420052b79cc64ad60848e4ea5670da415d83cc98e331c463783cc99df33bc67683cca5631cd432e52af8b0644ca956c5130dc91b8639a86e0a1f3091412d90f903b52d8e5b181db04b6432a955c5131ead4aa61719210a54f001431452a18c864a82952c34f17854a8e29d83fea543086c0ff529f864a08e294ec2e705a54a6e0858f4e85d30ba491450eb802a43aa94cc4190a72105292ed25d10994a5e3118412a52b118c929c5830a1e14e49284437888a494a055c55122e2105427184150a1e10dc93740a78156000c05352938eba1d641cb88faa52304247b4528f86461d32946c5830a194a2e20c820523f145a625391688f2b1e543f35169a2d20ff2944c1091e794a1e23a9132a50b15342875283850a49348c5528184fe07b293ed0d50c42315c06284610b0649f293fc3310ebd49f6286851107c516262ea8588a4f7168c28652798aa2)) (q (ReplayFast.packedGroup 6 0xa8c03784b916ba104c20b846f2332106429c84750b060f7c416882f21b621540af917107920f141df83b91a2a31c46aa825d0dbb1a0412246ab89722d72353c83d07f9113e102824f84b60712045c3c9077200a401782a480a7014c3198bf080a7010c3c6878900a6368c3958b5910f60c1469c405380a6022c6ad4053a1b2092c23280528497011c3c7878b0f121a6c125875880a7014c6a4408b849e16dc6b8804707920ee411e8681054601bc045855f1afe367420e844f0942141e3408ae8889f16dc6b8919908de167c23a8d9507be1b2c414408b80de12e48cc80538b4a167c67b810d1b29011e3c587890116011c283897f00a618cc6ad868122aa368c12790d521b6113c25c8beb159d113e029850712fe18cc6ad804301160f4402387bb1a360f241df8b5d04fa2b4c63d424f8f161e2436587011b29014e0298507008e1e2c3c483c9078a0efc1dc844f049e1a046ae875715ca1efc8d4444f8116014c4bf862b22aa3682127c08b008e014c2278507049e45546ae444f8f161e2436487570b3e2b943558d98849f28d404580470b6e014c227804310ee44bc87e86a717b21e7c0e282d9040a08241278c4f109e34f2127c6cd0c2a183c3cd852d0d56144c12783e108322c9a355c7bf1a611a9e51a808b008e16dc029844f0f1e1e2c1e483c5077e0ee412d825d0d3611d424783e318fa144c3cd8c70889f45546b9405392fe18ac28380470b6e022c3c587890c32185430786070d8e014c6a18d6d0d021cd422784b9192a0a2432ccbdd0f322b3a029c6cd12fe18ac28380470b6e1e343c587890c2a183c02986811ab21d5c2cf87350a5a35542898c010d562dc2029c6c70a0e011c045804310ee21f443584730dba014c39a844f0972278401792d103fe0bb4102870f0d4e1962029c97f0c56141c023808b0086356414487cb194a00bc0ff84b916ba014a36ec97f0d8e2f743cc862b0a0e1b745688d5895a709745964ad18f161e2456746dd8d8e1cd4227878b0f1a2e1451a86cd008e16dc3c787890c2a183c3ab859f08ca14b434d8b7104b61b745ec4a3592fe18ac021808b07a2011c3dd85070f161e246818681189634743638bdd0f32346439a844f0972321c1448ace92ff022c1e88bd48db31b1c51a467d851a07a2283c04700ea465a127c78d0f162d0a0afc6c90a26141a023c78f0f16022c1e88047008618a431a86190c1e19f424f869b0c561e743c4815f0db2093c3ac46d9878a0f24021802f03fe08ec021802f03fe186430386d91922131236cc3d1008647fc209467d84da019c12a415f82be011c3ce808b07a2010c31486330c6a1e3c3c586190c1e181c24f869b04b619f4262844f226a360443d8d2d19fe34e433f86d90d9e2f623fccd930216332a0afc08b07a2011c02186290c6618d4315879d02be19f6036919682bf0f241e282330086186430384c502be008c20984190cfa343c6438d1909521fe233ec67d089e1e3c3c5878912fe1fe45b68b6b16ce35b46ce869f0dae1b3c64c497f92fe082469684a9191525fe6c484a9194919f63c7878915ae2b443528aca82bf0f241e282330c3218542298ad31b1234d46238ca51a32081c2548aca808f022c1e880430c321854307860707920f146208d4f0cfa25fc5de823102be114c31486330a5a327426289e1008e2d846158d6c993b353c0458c410f121e2c3ac87570c1e181c4bf85a702d21f0403283d10052035464e91e8977b1e243c587570c1e181c4bf85a71882353c3e0808b07a2008c5de497f8cfa1e243c587570b0642d404583d100860f241e283bf07721e6c4258d3d1a5a46a44bf862921aa18cc3638d389a9f022c1e880430f7534a614381e892ff1e3c3c590db18ae118c899897f1a1519f604580430cf9342e1228b6984b62da264ec619079232743e08011020d32763c7878b1939331e0cf80d496ef1e3c3c586190c2a183c24f87c116ee1a6a654c2131041327604880930d35326641483e098d7449c4034c4ba2aa022a620c08b07a218d45ea48a9a5321972227c8a90f1e1e343c4844e97f71c3c239887c964f1e3c3c68b270d4e2fec5868655179930ae6c985131b392fde5fb92071b292fde289851b198d2d863c7878916ea2dbc3528b6080a7010c03784b901b2014c2094b4396e22dcc36c8b4293c30f241e283bf077245944f091a897d7356c1448ca896ef0734008815f08a5230604e88c08f5b1a7c310467d86064b42339c683171d15a63cb81c489af21e4437865c811719f4315878f00861e34339841909ae186430384bf17821e2c1e483bf0ad21eb40458bdf04fa1a6c596847516ee227e252889e96ef21d4685825d18d5227e33f8883a2f2117a045c67d0c561e3c021878d0ce615a433a820508322ddc045867f0f1e1e2c1fe883918ae44a422f408b8cfa18ac3c780430f1a19d410285690f5a135c44f8b770cfe220c0454b778cfe1e3c3c5897f094a21d46948b7703d1278614482871915227e3c6878f008618ac33a86731782186430a844b04561f023d6c5690cfe1e343c780430cfa18ac33a867309ae186430384bf17821eb44f0822b222a2fac8b2889f167621d25f5c67d0c561e3c021878d0ce619d43d689e10c32181c26b84bf222a15a433f8bc107920f141df83b92352322c1448b3a93c31e3c3c586190c2a0f241e2844b0462) (q (ReplayFast.packedGroup 6 0x5445db469f8d3e28420acc9e514ee056453947f18a12169a3e0c0b1015e157a3cec0f500b11e6e1a882568e2321bc458865d24421c423c7c20b03d11e3600c81da8f171294441478988320ff2380c06b22611b3e5dd815114ad1a7e0a98a748d370634053465183de04c230cc00f1821185688e87ea8c1f11e45c74607818a0f822dbc2070f91141e124925f01790fee03a8256879301d412c43bf80d2122423742618c7a18e4175424f894e220a0f8c53907f5022e017841480a7042c65a404b80222d7a024c7cf0fb2066a023c86d10ed010e5e0878b0f121d64024805303e2012c20c804700861e2c3c4860f0c0e0d3c3ab85a707aa18a431a8b3523c649e2024c04907a2010c5c58bc10115033e10481e881170124023808b049e18640298607098a033c1e8800d0092011c045887b049e18640298607098a034c13087c124860ee6181813084c31a7c2db424f8096106402380430116104a024c1f10096011c1e483b9178201243128635176616dc0078be48093011c13f804910ea1a0c59d4049894a011c13f878f0f16012434b869504b611d42af404984c2141c5e081f1009610643c7878b07920efc0248d59049e126c2118c350ca208648af450780a6186430384be84c32f0443d41f180961064021878f0f1a435a025c0470f1e1e2c1e483bf077207c431a804b17821a5c34a849b04fa2f7c14f424b85b6071a025c1f10096092c13087f8849707c431a804b008e1e3c3c58d9d04962adc0258d9d0a0e012c125804700860f241dc82a300d6033c679810d22e2364a283c04b1ab2014c6c48d7d11721e6c41c83fc8497014c0258d8904962f0445c8d590f3620e41fe8d7c849707c41e780470086092c045841310aa0032125c04b04961e7468c81f10c6a47643c7878b0d2e096c23a84a10a0e211489791dd1995141e0298d8908ba160c86c424b8096014c6c481f1079e011c6ac91e3049612843cd87e7001a006400b8d1918ea332c1f3c25d23b9092e02391e303e2010c3c7878b07920efc209824b0032479c1f38b388497470c0f8c0470086186430a8bc10d36141c1e891e310f607c4250841708262244229800d008e0f241dc82a300a6018c06087c104321c04093805683e307c4029804b0d3636245e08d590a0e092c6ce41f180a6012c34d8d89178235643cd882d1ada1e343c5863303e1092e367824a8f371a0c023827f0f1e1e2c86d8c57048a2da422f46cf8d8e1b246d0879b1b25141e02986190c0e12fc025869b11721fc43198d9d1afa185430c8449178235643c6878b178a2f1c36785069173014c91e47f180962f0434d8d5900a63624341804704fe1e3c3c5869713c21a5234dcbc1008e0f241dc862b0d36446414f469b987211d45e0887b17be18ac3c780430f1a19d410280530f161fc434b825b11721a6c8fc86831a1d22e66b286831a851fc661c84750f1a1e3c021862b0cea011c5e0887b03de2f7c8f1878b0fe2350c68390b923a11fc63c6878f008618ac33a887b17be08143c590b90fe1212e36386208fe3011c13f869b22fe091234dd1f91a050186136849e8097012c030465989423022030c0530f161e243078607159e018232bc5131931157e341897e878b08240e2918303d109368ba888a8497011c13f878f0f161a0c5ee8b8f0f32342a030c0610c9a093412583c5178235521e2c04704fe1e2c3c486830cb1092e030804704fe1e2c3c483d511721d643ab83310b061a6c1e2855f1ab6092c23a867f22590f163c4878b0eb20cc4023827f0e6a2f042af83d500861e243c583bf07721d5c31486350b6e160c42583c9078a46a43268053008e1e343c483c9077242d415190d510f2009c0318c5710de0034231865723ce1a945ed469b80860184023827f0c5218d46b9855f1aba19fc34d455f8d064372126c04704fe010c3c5878907920ee43ac87570662160c1268d9907aa18a431a8bc10b6e35748bd84a10abe478c20982a323ce018c3f8424d8f121e2c3ab875900a6183c3038a350d8e1e243c587570b061d64198861f008e09fc02183d50f7622e468d8bc10c52356c31a824922f635c44038801018a44bc12684a51afd22e61ea88b880c3014c5aa864d00862b446c283d50f7618a4319806095cb0bb4569c2d905a52b46029878b0f12183c3038acf89ea1d643ab8a35869e169a4f0c47504b625fe92e845e90f721ec02348918c2a1864224805323ce2dda42ac63507ce47623f8c3d101160032395c02324051c0602183c907720a8c14f802704011a6e3c7878b0c4203141ef847508f21a6c1368c7c8d3f1e3c3c58637173516de029878f0f161864307849f24121f02127c6350f1e1e2c1e483bf0d364b4c421801704f909363c7878b07be11d4126824f0d35157e029913f1b1d014e3f8889110aa1c0430a86190b6e157c22480530d9a1e3c3c4860f0a5a1cac5e8869f17991cae02986cd17ee1caa448c5b70e02157c42a8681009121ee1e483b9053d215602987f110aa1b1c364804b1b31215630785b70c2a014c36687f10a5a1c042af872b0c3211245e0804704fe1e2c3c486070eb20cc4025855921ba01246aa88910a262f2a3e5c41d15d11efe247827c8e5716dc39547018b6e1c04395d0d90b4a167c671810d1ad11c065e087008e1f14dc285470197e218dc0298047011609fc02183c90772) (ReplayFast.packedGroup 6 0x27fa542c3c3037a06dc0dc83c7037630a40198131150a27ac4ff823103de03545c68a14950b06ec0db8c29026200cc1e181bd078e04645758ad9150a08c40f780d5167e2e360578c8495d706ec0db8131078606e41e383b9059e08c40b68aeb14ca054466941d196ee0f0c0de81b703720ef41e383b718ca36745c6892b13d636845328c530232366454281d118b131e60848c54971b314c6ce81bd03722e34088891a971b314c6ce8b7718ca0f0c1de83c7076e31e46d08d8d18ba2e346c78d9305da306c0f280110fde368c62c4d8d9b3a36846298b7718ca0f0c0de83bd078e0edc0dd90b51836276402f8c591b3236340f78d8ea16b314c85a8d9c8fa31f440c350b58222364a6d1d0fd225e0f8408e81c69b4306f40dd82050066017c60d4d9d837606e44ca8b8d00020ee26ccc11b023221d25c6cb8d18a531e60008003037a06dc6cc4b8d9b3a36845c681bd0376017c5bb801b18ca00040db813300aa273428d811f18f20b9c4df40558c2e184402a4da1837606dc4cf8003037205bc4e7815318a936765c681bd0376017c60d8c5d16ee006c6ce80010c2e06dc308811b023204cc29c8da100662bbc3e4852f0aa231a26d0c617037a18444b9896705ce14da6cec001036e06ec6ca4b8d98ba00040db81bb18a62e346cac2ed02612e361028001000606f40db81bb171a24244cf8d951b3309fc05780d518a136565bb8c6507860ef41e383b71b2a306c0088c5903ca1fdc3f780c5225e0f8408f81c69b2b00fc8f281e4971b08145bb8c650002185c1e181b7077a18441e383b70376046c08c887518b207445c6852f026614e42a887c918d1364e0188b7718ca0f0c0de81b9078e06ec48d8995006627fc6c6827f1b1e0bb40f7823118ba07440f28c5314461fdc08e86069b1f06ec0db8001026136360dc81b713d606f448d8001000603546c64b778002000c1e181bd036e06e41e381bb0032004c00b8c1b16ee246c4f58995006627fc098823103de20446c6cd8f14292dde009801718360edc1e383c3077a006462c8d8d040e2ddc62e4d8d802e314c0888d8c9b1f02bc6284d8d8026006400083c3078e06ec4d68d89877208c25bbc01703c200045bb4d858852107461d4d39864a0c741004c0188521cd41f08d390cb91fc600a827903bd099e3118229079a099c600825681bb16f42f187f081b7036c00380dc9aff01ac0cf8bc31afb05b42e181909aef0b4c1b182d69ae70c746b8c63703b935b6256913c9ad319fc9624d658012002c16482bd01b1217642e80f09ac315c42ac4d5d815e0e140ce4d5b863e0af40f782389ab3007c09c4d4f9a9e0b5c6aac38f035635262a68d489a9f0e5409681ab1a9317a42874d438912201213bc5770ade105213ac27704e20f32137c26f04ea0f3269ec3970bda1c943be4d39818a222269ac06f097211ba698cc750d8a13cc02d4d2d8c8619da68ec6470c51346e2b987489a33139c2f284c69a2b005424782790149343e1008393063a010a685c63d03b9341e22984149a070e742f981aa99ff0954001800703fe188c0ed4cf784ae09641338263052a0f32679c26b04a9338e13586370d31332e1c9838b079101462f1861d0ae215bc0284ca59822352420984171197178c46545ef8bde0e6264ac0070002095c12a81db03be321c1b18c94993b11e487f83e2992b0e3415e83cc9923172c0c84c8b8b920642643c1df064a076a63ec0110452076a3d9c7af0f6531ee008822903b92d660178b5898eb13bc3624c4f86da2d52625c01104323102623c5c50c3931060ed836903b930e62ab8136986b086c32181db00020802615c02f082d2d0e31b826707760ec41298257000601b40ef81db054a0db410d8b42982301d42374c0186c6077a5fbc04b0432188c1004bf1883e0f7a5f5c7730ebd2f96010822103f52f7e32492d097b72d7c32e4bd58bca17ac2874bcb8b3e143a465c57111952f162548462978316fc24f4bbd80ea192401783c903fe09545ddc38b176f0c7c5c54bb384b22e2c12a4b9b89521ed623187b501792e2e161836507992e1628d83e093b306f40dd802113b12dde1dc8c5c96e3335c0bb8cb293b300444ec43b9836e06ec1dc4b69836e06e41a5816c93b3086402b49a388ea0f8a488c1bd036e06ec4ec89110162268a5b3c4e505821b125b0c41d0cb60ff45afc83d11112d66324841296ab188c5a1c69d0d2e2cee27586c49673007c8f44b358ade2cb62f5861c827704ec1768136964f167c2384705a18243841ff870503d52ba61b7818c8e3f1c7c9474adb8ae61d3a568c5530a151e161968784959f16ec1098766956f121c2374a0f8b020cbc0a54949941e01f40408948941f283c03f891a849b082c32e824d03d519b62b8857f026d19a63368668952b003c0c8417f87420e7c0bf87d18fa2050253bc5810ea126ae4d58adb023627ea33ac6270c4a19d253ac59f0a1929ce24d926a94af16fc2e2850c815302a405182c50209010e02192b28157010c055418b8086062a520c04324dd0cfe021833e9197010c465481d8086207245ec043117928460218a949083010c420461d808618721e6c04307992786132825492ff11d4250846e902b1f7c40a46cf8d9e2ad2261c4c30d6922e63ca81c891230f8c43dc0c511550d7616c835c90eb484c1f04855897246623fcca411546))))) (q (q (q (ReplayFast.packedGroup 6 0x33a454b861b078e1cfc23a847919c218d449c89fb140b1b1434c49fb836e06e40b88cd7152e43bc49c8cf1078606f41e3825b04d6334c1198209038a44bc43b845b140a01f44a1493999ea11d423c8ce119ae0f0c0de81b9077a0f1c4328c27222209ac6698231195a0bac10382db127201f44fd5111878e0edc12b825300da0a9239fc1b7037205c467490ef0cfe2e3c0de81b709421cfa87fc609076e1df43af50ef836e06e40b88a9719ea0f0c1de83c7076e1b1c364875f21de33e239fc4a9094a3204672806d0e7d2d962a9850e930b06f40db8aa5130a02bc5b250ef904633ba86cc3c7076e0a7a86bc3c7076e0a8a866c56d24b1432e034848f08e10d6e1ad8048a177149c28650b98a1a33ba85acd990de93d1e034806f18aa038c6404d9389520a242af4a8784fe06f40db84a1150d2ace06d8c80950f036c0598c8082831f340a047858f9a1cec2b58ab28627185c0db8317062629ac54386ed0f091b9e30b83c3036e238446a87750dfa1d3436686e71b253cf630483b70e2e1df26cec1b703720ddc1be8a8b01ce366630483b70e321df26c9c76915692ace01a84dd028a05dc07949f182b627c2411c2d70e4a143a29ec82310c614f252aca5502a22aca4d2c1510b762ad24cbc1b7037206ec4d28151132d363e18282d69b1b122400b83bf08e234d450883f09b1304240868f428edb16fc3b645c38b860632683cd071e8e14548044ae98b862ba2683c5130a2e3cf2658c33905a9325612e81c498cb3d8c0848fba982f2a7c6834bd1883a49125dbc32716ef15ec0a54b5985121a043594b35813e3242295c3290dda1d42083c2c5020d14a6294852b0c392bae24384708f6b12a414687b4953f105427184169173187c45c437186e20aec13e4a9d88e213848cc4a978ed61d72542c01307dd28e643787e4944713943624a1587aa1eea4f5c00323d52726289921e937f1a04310429985ce1bea148c29905220f324d8c01723dd267e16a897d863a0b5a4bac6371929259e1c581df176e48a245fc4e114ae143c59a850c88b30f7c22c83fc8ffb147c89b4301868a0c0416b47dd801e43ba3e9cab70bca11c23e8c63f24751f3e3b5875d0eb20e6c47d473f8052035a328c941006a26c22fec2e724510e961768134873f0f0c0de83c70376106420e842918d2306c5ac8023062b017c02c8011046507960de81b7078e0edc06d80d7004e0a7a0e8c5390265065e0988135005a15620cac02501ad061e20c82050cf106160de81b72311060e0de81b7030300a425c80d682ff106402c4165a306071209fc20723f1047e20f8054823b06dc0dd83148233351c20f8c32822b44cc341911e809301240c14113836e06ec003813280ab185c0de81b7037218440dd800300022ddc0e88015001e044c48d89091256045408d811912e6259c29b86ed0de21b344bc897b063615b41b085bb243601540b7897502a606146708c2719a61f4c6cc91bb041a1cfa08ac1bd036e044c49581bb121206e448d8b770002000c90d811500aa25cc2da8567023a047c09f819b195a17840b6875512f904fe0de81b7125606e40a7891a823f1f6c3ee91950956061c1d28140823b0e7c1d087d0822b06f40db892b0372246c0b7897502a632b2089c1d1001e00545bb800100060f0c1de83c7076e044c6128c17197a32c408a8033023e04fc2fc85af0b6a21d43e1831306b60acc08e814f02fe22fa08ec1b703762a6408e8a96827f000c00081d1002a003c0898115023e309401983bd07860f1c1db8cb116ee04fc0cb81b7197a185c30885670ada21d43e18a97153a0d6c3fe85370dce05943668a9f11a61da209fc0030002074400a800f0226045408f8c2500662ddc65e83bd07860f1c1db8cb1182e06dc0d681b9037606042fe8567027e21d43e1835b05661ff409987d502ca48e41d780ef07120654656816f02da01543aa8bd08303000c00081d1002a003c0898115023e30940198180823f309401983c3036e06e41e381bb13fe08c432881b9036e27ac0de80d5023e28520cbc1d1001e044c612811500660f0c00a83c7000206dc0c08d8914c906061de83c3078e0edc65883c3036e0ef41e383b70376053c0c0817f0f9e1f4c09887d909560bb40cb8141015e0c4c0e387e5218207941dc8cb4822b06dc0dc81bb132a267c0a78114823f02bc63f411d80aa04ca08ac1b70372000c0898cad02de168c00181b9036e044c656816d02de06ec4ca8b77197a185c3088cc50a5e27342da851303020594469875313aa0d843b4411383a22ddc08e81bb036e267c0dc8995001e00540008003023e26fc0b689c902a2309c66980010226045443a83b9040e335a4dfc001037606dc0dc8995022626fc4e7c2cf0261047e4e78a23037606e44ca81b7026604c402a89cd023e0b3c4df4a23837606dc4cf81b9132a05b44e4815119c1273e0dd81b7133e06e44ca816f139e054c670411d83a2003c00a8b77000206dc0dd811d186e00cc099813105da0ee429c8617078606e430883c71a4608c43e489ff1abe046c2a8852f15dd047608880030002074400a800f150a00cc5bb8aeb0c2e06dc0dc8611037604cc29c8c65059e288c08e8a3907c214bc415855121c20ffc61d4c65836e06e462cc16d171b04246134b3f84b60722575c1b7037604c2542ca85078606e41e38d991b12) (ReplayFast.packedGroup 6 0x1ff2535ca6b1df12ac60868ee4955b18ac7924aa99d921a0c7614aa5883a01361f0804d25452a8e20f889a953318945994a91869a0b52545c59f15032c9c45f919894ef15e42854a738b7a1872535c10b1d8129561a582d48a6b00b420a45338a6a182c2994a53838e1b6c32e4a3396960f823f4c87f0fd1284e1a68cea93e3107464c49e78412107443a49a58a222b424cbc41f040e21d2246c48d0c3925d6465919892cf146c76549338b3e432a473c97f07c5234e0868eda919b1a0c5b14885850e444a346c6c70d19219e0d990cc84cf00441334377863e0dda3dac787119903a60da80e88ba719fc3da40ab8c8202aa0c5c065031516ae2e985aa904b01a46c6439f873e31ca406c63b12cd01461e7805090171b2495646e18d8e1b823fec6c7243d0c661b0831886fb13841be47f9863e35ca3e9c4870fa51fc60078b388f3b2ef45ef4299801e1e720ccc783033108de31d8298846b08dc1e08234888311043fe47cd84d625d20c0c06f03011f160348d148f7300845fb479b8c6230d23c2c68308bd1d9e2dd88848e4316ec433417b8c6e05ea1b7c36f166914ae2bc852a823b00b408e418380de060a38fc64918551c1631b87f08117192404546e780e22da2367c32f14ed1a3e2b9871e8d0f18d4539468580e21e6a331c63d25a502662e480988bf31c1432e456188520f82273c1db0006095a26cc4e7020512be1e8920c88af34e416943af85a60e8616b836305d50df6306861309c60fc41f786390a610de6256828d18110a4619b829086ef0e4c15e829f054a0f34036833705aa210412b43558b6211ea199c8b30fe50c4e18382d285670aec14e425f8596198c511417b802a09e40ed41798c4611fc1f884e308dd044e30483b70c7e1df2073c609076e1c843be40e581ca039c0b080e701ca055c072811301cd05660f081b703720f1c1db80ad051a0a944f34113836e06e40ae89e881cf06e40738a3301ca06dc4f840e781ca06dc509899702a205ec159817907423674089856d01ce1b3c4d28885119e12ac0a180e5142605440db81bd1266265c0bd82b302f20e8407389a50d9e221446987851532234444e837915020ddc5458031006629ac6ad864d0cde20c43dc40e781ca284c4cb815102f60acc0bc81b703720df4073837915020ddc5458333037a24cc1aa83130f72097c0ac868f036e239c30483b70efa1c8c314425f89be01ec12f880d10161cec44c80f30d7600c4019864d1ab629aa189c1b711ce182430d83c7076e1a1436283570ef90ace0de81b701ca284c0a8893303721e1c3c187b9156a1a1c3448aa3014e01f460a417b837a06dc0728a1302a224cc0dc82b3057205643dc86890eb905e60db80e5142605441aa8997035a06e40bc85f70bf215842b3856d0ad62ab4554811315323cf418980e7104e1b9a0bcc1b701ca284c0a8899702f20c3c18d8a8b022636643af4179837a06dc0728a1302a224cc1aa89970c2e06b40dc861b0f8a46fc1d788510f9a1e1454c84d902f6115c41289a50b7205e42da87f9028a2aa4343803107ca1ee4229864d01d1115e0728a1302a206dc54c85f5015a06dc0728a1302a2239c0de89330c12186c2578aa5098a131c22a84050eba115c551807d08f505ee0d68a1306aa46fc26c882711aa1f1491c81bd036e03940a88933037205ec07785f500f601f40ac87f90d261d9c36744d9837a06dc0728a1302a224cc1aa81b909b2137c3fc87b90d0e2b3c367417b8f8a209491c817b01dd1da62dd8768942703940db814f152103a615c84df01d1233626f88cd10611ee60db81b914a60544558411381ca044c5dc46cf81ca06dc0dc86ce8e4b09ac1294113836e06e452a40e5836e06e40b880e518aa43fc3af8a970e4a1ee40de81b904f2005408980a08f730f0c1de87b88e4b1c9416b4a0590ee21b43724951836e06ec00081328e2301a4238468d8e6a1c42072c0e50ebe363c346473f84ba2f62346c609076e1df222bc68d0c5103960db81b902e2115c0728cdd00ea0fec23886930eb9039622b81b7037205c466b90ef152e33d40de83c7076e06ec11e873f19e22544670863515d6121c001800700de11b41f88c81053a128420c8285140a039402b916719c928166788cd7078606f41e38c270472082c7a3893692a328144a8847514260f8a4a8c47112a20f84509c0c5137d25460038003037a06ec20c842900b2309a39fc23d08ae06dc0dc817119ae43bc54b8cf5037a0f1c1db873f19c2254414f8287137e031450283e300fe020448c4a0587860ef41e383b70a22144c85c4951836e06e40b88cd721de24e63408b868e7f18ac304861b15d6121c001806f08da0fc421884c688af06dc0dc817119d21cfc66e868308ae24e48778b8e927306dc0dc817119d21cfc0de83c7076e128414f84a91565115e0db81b902e233a439f8cdd0d06335c03c83bd078e11d423c8ce10c6a25445098a0508ae24e413e92d3086212946724a138c6a096c12e869919a600640ed866f25a5281623a8865184e337466b8079078606f40dc83bd078e2814669827d0462081c4fb807d1269281631a92d3083210c467283fd1072436c8a54951836e06e40b88cdd0d0643bc5ee879912a227ee12d914a92a306dc0dc817108f2338431a84750c360f1c5024939837a06e44a8807d14251cfe0db81b902e2)) (q (ReplayFast.packedGroup 6 0x4d7616f82d2a6b707d416953378c7a0064112933700bd4d6620e889aa6af11e488148e1871e23829aac6410ced4d4e00c8d0b1716077a06fc06f01bd4d4610082bd04054d3e10e8293109d49c63be88fb24e115d62ba857b0a154d3622484510026207a857c571215d4d2e77b84a51de9073e0e581cf0df52d463188b50a69315bc2e3861ca68f0e4c1c682d6872b0e5409b534583564d0e012813692d7007c098442b87a625aa1fcc3f908554d0631b81daa67f188c34a533d89d6127a99dc2c504f94ce631e81da99ff13cc67f480d85ce203299bc2c503b54cd60858cb6a66719244ec412d825a05c2998c36b03214cbe1b58c8a8a4b14942864b618e6a10a41264117841210746058b6107fa1e4441a883f21c216c4897886b22ea071c32e81eb03d20d6418885650db6045c16e880f0f421474351932d89fa21e2246c31d09193d1e18e912d1e8e465a995c76b152e1d642f385bd0b4d4ca6320862897770b4c16a81dd1776077a8c3c207230d4c9e03a8341052a0962992c02b02614c8e87f850c9a1700646854b2d959e2cb2990c2e70c76076298fcad10aa60c1c189931d9ab24c6e5db8134a6330bd4015931505a54c5e31a86290c862d52955d2ab205e40cc28b8f4ca5574c5c9558f52a62f146c28a9046a62b0bdc193813091c30e5416b4263842a098a2e6c02703f5063e2e6818e8f471e8c47053138b920632964c02b259133fe166810284c7098c1478cfe901b203416a4da38f4e081c6d1803ea623142c000863911951d262be8748a61f00b42a3814b02612cb62b78b2ca61b16f42b785e30c394c2e8d986769197232c8e0446188f21182984c4ef0d294c1e54e91d723310c8e18e83230de9232e1fa88cb0a194c162f2861c988f47041f8856f188d4c0e1469020a427144c9095177850e45dc79252c58c664b12068c0d102e9026e04d8c90a60301cc03a8f928b6f107c2db4267844a099a2c8c0730b210dde0fc83768f6b06d43da40e98f0e03a24e4c6c7139102ae01680aa93b300844ec43198f060c62959c63125654b7e31692dea5ff0f543144299803a0a6289dc0132275480e0399202a2f301cc8bc43b980560ee297ec00f01ea007402d52fb80e601d47d152f987a600a402752f7817a160c198819302e9113e2278618a2170f4488552f58c6612ba979c76b0ead4bc65a58560a5df08242b44d0f8c62343a639c643044631ca976c22b00220772975c06d04ad4ace00280091a1d25d603784b9005225d2902c3d324094a2e94592b2a5d31dac34e473f8d021cfa973c26b0ed61a5a959d0e121820ff495981e8a5cb1d8412d869ca5c719fc81b50ef85b243ba87bc28721ed4b8620e82090f91343e3218d0ea5bf1d0437952dd845605ea96dc76b0d2904161648104a5b31d8439a86dea5a71dac54b875916aa4b461da88faa59b0b9c38252c58ed64752959c20525994ab628d87fca543123c34e5299873a1df28eac6fb0dea2b3c8ea528b8d6e1aca93cc25b0d3149763b5925d152d49be3b586faa4d70a241244591896212dc30e848b0b2211c208ac47904ba045292fc8950d6947562bc852ea1f31df43ab4975882625d420b4b418e6647524ecc9d9168125d60c184b912ea34d2625c28721f12d066258b410432012c10081dd05760e4c69c83cc9a1f4a8410d81dd1a1e076a92ec75724b30e443be52458df6490e3798adb86522b6a91ec419082148a616d87fca443188c2ab872ea23f125488f521f8c663aca90dc67f17b9484e28d8f60a41b18cc3159072955b18cc556509b8c6618ac84d44bd897a12d430e518d818a44748c683dea417169486552098cfe12a466a52078cfe1882901c5a508e10596104828702c947be31a91ee9907129c641899ca3ff21442ff51ef8c663f228b3c63522cd47ae31b86330c564072825c6330c56412a8f4c6330c5642a28f3c62b1e653e36319862b1f1947963158633214939b631b86351cd9478e31b86351f294766319862b1d6d474631586331fc946fe1048c9482cb0594067517fa2fe21da8ddc057118601728c4c515231146e628a85131f1946563158e848fff08443ff88a2a313144c7b2517fa1fa2e4a8bcc5a523311ca620f8728a2e3107441f883307fa25fc5c951678c6618ac84540a181ea02828b2d1a101712fc616c81c68e531ca45f84df3883a37ca8b1c2090495294e1068a52a2bf107c1fe515580b24a2c02b513f8a261f0a542c443150944f620f8b84a26b2c7c125512d869a095a894c41f0f210cce3598333019d449e2b7852e8b97028405285cb0319447e24e861c8e57189439551138852444a88cc8290ac1444e1068874a22306e40de80a0a1ff15bc29b50ef840a071a4bec2eb069a25f2866c5390e5d42e618391f29e8f0e4c0214f3d8ec21b82792c68117b912361c583cc8907120c2464d9d871636726ccc6231b3136761c68bde9b33150413b850a9b1f19fc3408f02965b466454e8b2c9b1b0e341014d738c02180c29b4d158c1a184c29b4c738042080261acedd094a3b6a615c50b0a1e16f429b4c1590660f8a5fbc5530e5d2f565ea84c084f709ec13983cc977b44bc87e886d038e0f8432a86e297730c0c1694b87860a0b4a5b4c287019d2d8e19882d49673107c1f04b35850e3c12593c10b1d7d2b3e2de85c508e12ad634184629567043476b47e98fd2) (q (ReplayFast.packedGroup 6 0x9f40c286330c56000c0038065032a188c30b83c3037a186c0dd843b0a220bac3e1841908a6112402b8205046607143f287e721b624ac28d8513198a142c29c854f0d1a3342495cd8b0d06220e5b182468f870f0c1de82eb0c2e1d440de83c70376016411d869119ea042466646918a363094106842915b21b6c57b4615850a0f1221dc25b078e0ef413e81850c6618ac001800700ca018c0ca86230c2e18240de81b70c3606ec0998539087604742a98449098201644b887c307c20834495882b18921a34626443b836e06ec09882ed07724bbc66b810d1a5d06566698109195d06161e383bd04fa06140328ce1021232f20c2ccbd021233840db81b923d9027665e8c371a0a185c1e181b9077a18441e381bb0c6618ac6b7853705d608ec6b582db041a26aa047c3c7077a09f412d847500c21a4404e808f093634146b18d41030a30dc1dc8d23040e0654885843a832b35046b181950662039416a858305b244cc30a81c0832b357c6a08d6305a2128425381951925061630b81bd0c3606ec0c28021095e016402b8223089106166b18d410d06061400e843b9b26324a0c2c3c3037a0f1c0dd805900ae1064119843b1abe093c4418c93094206123dfc3bd078e1efa4a0c64308a11bde2568400881f1b9c656810b19d9039e01989d680c3039c03086910d26103a0cac1bd036e0652207c3d30c120edc1a686290eb2073416b439f821232fa030c0e707ae186c308806083ef182430d840f098d03a6304861b0c82131a073c3d70c120ef430d8611078e0edc09f827d093e1a4434983d301ce03a42328467001a074c169915d0eae0736391877c81d3039c1de83c7027e1a4c34886110c360f5c24f827d01d20734001919903a60f5c2cf91d4839b0f4c00684690eae0b9c85a82d281d3039c0de81b703ee000c06b83c7077a04fc13e81cd1af61a2c308861b07ae127c23a86170a6e03a40c190d705661924323845312e2219c6478ca71946325c65586810d8e45fa074c3c7077a04fc13e86110c360f5c24f83d301d21eea159c6170786186c6c240e9878e0ef409f827d03ee07346bd86110c360f5c24f83d30d161a4430b83c301d20d5c32086f681d30ef4308861b07ae04fc24f83c703ee000c8cc83b70d26039c0de81b701ae167c159868b04fa074c0e68d7b0c2e0f0c0dd84530ea203a41cf91f9243a10a407189411b2246e4487c039121d48766198885185925060de842901c636448dc8940a3f331fc8d3c10b193d2bce8fc8c8e83ef039c6bd86110c360f5c09f849f07a61a2c34986910c2e18241e183b7001a11a4037915d0eae435c08984530ea207dc07489710c8a1df2074c3c3078e08e449580e883ef18241db8d1d0ef9039e01580e683070f4c3dd40e7a34e04fc308861b07ae127c1de83c70d221a4c6bd800104fa0f0c0db81bb047207740c181f715e61194072915d059e1d5c073813495e70f5c30b861b08a60094495c3b70566219c6448ca304163082433c1bd036e24aa0fbd1a71af6219a0c1c3c7027e1a441e191a71af608e4308861b07ae127c349868b03ee185c3a88453076e2bcc1e183c704720f5c30b861b08a60edc0c18971053e03a2579c2b301d2219e016897089bf191431440e9837a06dc0dc81bb15ea26b453289ff15f22bdc49d8ac70f0e0ae418d85bb06c2137c1c2886701d217542ef8af308ca2bb28d3c13f0c22186c1eb849f077a0f1c34886930d1635ec0fb83d304fa096c30b91a7039648941eb86110c36127c1e991a7043608143dd80070c3611d430481bd036e0f1c1db8641053e0b54169833105da2044263826d03d61fdc3f980c521b60f7c08c91f98d02091a136cd27185a09b464451a78c2e0f0c30d87bb1b0b190431f86f7889649820fbc3c7077a09f41eb81f70dee185c30881cb1b0a14bc11b4d85942a199c37a46f7800217f20fbc00107a60f1c1de827d07ae17f430b83c30c220f1c11c81cb03ee347450a874f0ded35ee09f86110c360f5c24f83c7077a09f4348801f0022185c0de81b70c3606ec02c8057045611248ae8d2d881204ca027c3d3009d04fe13c813e94f7042466e49719b0a311420f8d7a84db12b420f826c925729ec1368957016a24aa136c1bd036e25c209fc08f013a09b423a848f0d221a2c09f426d87ae096c23a861b0c22115424f827904da02740479367234e34b49b58609037a06dc30d8027097e035a696d1a7243a189c0048d2d08aa182430d83c7076e12fc0f282a303fe08140e291f90fd61f9c08c911d21b61a0c8999369848e160c19880e4a6cf184430d83d708aa127c047809d04da09e423a84550c1206f40db861b078e0edc14f936701aa036c01484bea6cf096c1e183c726d64d9c1189368a6d734046c98c84a6d3182430d8455098a0f1c1db829f07860ef49b48c332352323c254828d040e2b2a9b4c6831b2648fe6108c89050e48fc92b536784b6205a9aacd931912455614384a50abd04fe12d8d0d102e04fa696c1bd0376455209fcd0d027e34b48d3c3d1234d34b661f83d70c2e186c2258d75083e47e4102820d1a5a361a40bc1bd0376007c8aa413f987e34341e183c7046234ac09f84190852107c6c393551ae91cf640b873c987300b461c487b8ac221ec3fe52ed8c624bb29b2c2c304714d8e1158678809f007402753618b8a14c29afd2c32649) (ReplayFast.packedGroup 6 0xc524ffc61b078e1b141e18239076e0a944338c891842328c549820b15ea1a9457d41599a4e18240de81b90c360f1c1db8c97098e0a941468159123202c450c49e5993e35e46978609037a186c1e383b703760a9426384ad12b626ec01a8b9e93af31342a98c42930b06dc0dd8984922730940858c42881b06f40db840d13ae244c0408927016a251a489c1bd036e06e448c80b51225275e0db81b900fe02c403e89e4881b253403e840c929b06f40dc894d010224724e0c3c3077a0f1c1db8c1b18d2107c633499580d605ba047c3b9011d25c63418c8283cb07944b88d5e83fb086c32181fc848b1a0c122405380a634ba4c2c3070261258665a891b8212335a3e1c73504991e2665f810919c910ee48d8995006627fa0f2c9711ad6108c61b417f878606f41e381bb040a08e40bf87c882270d3c2d180e4811f0794089808f04b618240de81b70c360f1c1db84bf053e036c3e182790f1210ec00381b7037604c409982ed0a720de24a9d2271283430c92447c3837a06dc304861b097e0f1c1db829f01b6325c6478c9b1912363c4eb8287074a2d3a21dc6090c3612fc695843b1a3d1e26304861b097e351c21d8d748df3323c4428c888cb309fc32c43a5836e06ec87090c1080207b429c83a48d1b3204330c10918fd10360db81b9143202bc4f6424f803e01620f2c113011e18241e181bd03720ef430d83c7076e06ec25f829f03ca09e43308d4d2352351c6478c610cfe275c1468a1912b6038c03e8c33081a093c008817e8cc3023c13c86090c36044c25f81e5078e0edc14f825b0cc210ee21d8683078e0edc14f81bd0372275c3468c8918a20a1c50c807d12b51a361e383b7053e06f40dc81bb030a091450c89bb12b6200c03e90e12182317463481e90f123682330c6090c3612fc0dc81bb1aea34ac64d84ad051a28644dd8111198110ee9aa8d93192d10361e383b7053e182430d84bf078606f41de81bb1a9a46a46a38c8f0cfe275c146824f003e26ec4ad80351865102e660810919d110265a38953016229e2159ca7b1971044e047802d022606f40db83c7076e0a7c06d83d1036e06ec099840d0f75044e0898c7f023a469a089c6090c3602b426283c7076e0a7c12d81b7037600b408e813105da044c16a8331056609b41a78185081207b43f990db048235346a9858719b910266958d2f0b0e335a159c6090c2228d2089c2ed030a023c12d81bd0376074c0e5805702261a041228803100e430488e82cf228203946958583178906161e183bd078e0edc346411f836e06ec204840b0265044e304861b015a13141e383b7053e0f0c1de8d4d186646a4254828d0d11023e12d81bd036e06e41de83c7037609f40478113079e18d400b86870146001c0318629056634b431a83cf0c5210ec86b86170c361144330933f0ed6047c304861b098206141e383c304620ef41db82eb243a1a24346c289051a46a2344c1bd037626ec4ad8033159510ee30b861b095e2502159c1bd0372005c05183cf0c6a18a40038687078606dc1e381bb088a015c11981f512d5061625689d71ae904663408bc88227061404783c7077a09f412d8617078606f40dc861b037610ec08c80a3000e002c031862902260acc02c80570892192411942b3a1ae185c30483c30c360f1c11d8453056625c42608867190a308464d8ca3192e08342528aec8567435c304861b078e192432286c5098a4cfc3b5811f10ce1a341598429138230b2159cd331b3e1f0c6cd426d837a06dc4b08984823f323c6428d8f247d044e1e383bd04fa023c0de81b90232028c031800b087618a486b818504b60f0c37c86890c86044c2c1823105661d6434a83310d6e190430b86090c361304225811f0cfe09b44eb8463108e213444687990d660a3457949d7894a12a464b49c19866313462487c38d8e24e2159c76b05651be60de81b90146002c00381bb00b219a402b411f9aea326c304861b0982185c1e383b7089630fc20f82a310cd046621d8185078e0ef413e807904b6185c30d80030002001400786f90f8604644d5844b023e35d208cc43b000a0f1c1de827d001e000c37c86890b06096c0c280010f8601e408c89ab8c8246ba08cc0010006185c30481bd036e186c22584bf00aa035c20f8119192e1a0c14484a9125731ac1224689878e18241e191af06ae190c089925d04621d5c159c68905651f0e6148c3f184a30cc34187c3125607243f587e7223a436c9b48462925730cc341860905b20b6c62482d50662091c403911d08c6160c1ab925c8f8706f40db84a10952035c61046f9878e0ef413e800f000a10ec0c2807904b6185c30d861108a601544b8868d0f8610a46148c3f184a24ac16c82db18921be408e852e92571a0c0078c25000606dc0dc81c90fce436c123833118b11f0e4b88cc9021604746c846f98c2e0f0c37c84df0e9d1a466648d170c2e0f0c0dc83bd0c2206ec29b82eb0d22366a21dc185011e0f1c1de827d00f2185c1e181bd0372186c30881bb0c6618ac3a8843b0146003c11d84530a6e0bac02a86551a2e366c6228cc90d230b6c28d89c1007226aa32ac3c3077a0bac0dc81bb085230a46248c250d220b6c5c8865513551a366ab8429186510ee1e383bd04fa0f0c1db806508762cf466e443b878e0ef413e862b00ca10ec6788109199110ee12d83c7077a)))) (q (q (ReplayFast.packedGroup 6 0x1564029913b0022003c297827d12e204fc6a98c9f18e23314689828504ba2cbc4db811b1419014e030861702260ee41e181bd03720ef430883c7076e043c3bf80150a5e014c1e383c304620edc14e8913032e04fc6628d13040e07dc1428c9e83ef06e40dd8acd1352046c4fc410f8772044c4b88197021e310c08685a5184d065e6a9810d0b4a3372087c1b700c2000c1e383b707720a7408981b9021e0cc40b6840d032d0756071825d128d065e1e181bd036e06e41de83c7076e327c6388cef050a038c48c81511251043e0db81bb078606f40dc83bd078e0edc09f8c9f18e20a140718905123224a44aa875512ca04440a7810f0bc20e243ed819a827f16942064061877201844b8408184ba22e2030c1bb0c2e18240db806105da065c4b581350262001c37e808113ae06dc0dc810d23da309a040c3b9022606ec30b8609036e0184176819712d604d42ab813106260f1c1db829d000e02048fc81bd0c3607546a38c69050a038c0fb813f12ad07de0de83c7076e0a740dd8905078600e40548239126d075603091f90dee0bb40dd86170c1206dc0cb8113078e0edc1dc829d062604d42ab896b0262001c04086fd037a20fc8ba81f701c6075421180a91aae0a140f48039120907de637810b18a5075641c87b7106a1e9c0de81b901c600ec01e831703c602dc05d89190bbe0e040a7819b102a0bc2097c207038101861dc8113036e06ec03083070626261461c896b23f2185c30d812f027f112c3e88450825f0f1c1db829d03aa04bc09f83f108ca06140de81b7081104fe1e183bd04c104be1e9812f03ca07dc09f862883ab06f40db8969168a02bc544413f87860ef41d1863105d504be43381e5015318fc1e991ae81030f4c30b81bd0372186c3bf80a9222204fc22587bf08ca075464988670c5218fc0f24061878e0edc1dc829d02260f4c30b8609037a06dc0dc861b0376065c03080690efe028c0069153027e1194016812f1a82348c6498c37089624441428867006a257a030c3c7076e0ee414e808123f2044c1de83c704fa185c30483c3037a06dc0dc83b7037608fc0308133085615640c1811f049e10346a98c71188633b41448cc501c605dc48c440d821604346564061800e11bc55b80611ace042c65e423f8376185c30481b7032e044c1e983b9094211ac0069153005a04bc4b8840d18120a1411f8d52881b06f45798d46847f3024142810b197102060dd86170c1206dc0cb83c7076e0ee414e811307a606f40dc823f19123174206846508d600348a9812f185a038c490894f01022602206c3d3077206f40db807b08d200348a9812f185a29fc0718931130508fe0dd86170c1206dc0cb83c7076e0ee414e811307a608fc215800d08d211ac2068819993e0434640440d80f631bc0868c5480f706f40db81b9081a24b440c8b2b00f6285a40cc0af01662a8211fc3c7076e0ee414e8113037a06dc0dc802d003e04bc11f8c8f18c230cc53f80e3126224844a78983010211944c0423f837a206464b8c51184229fc4dc894f047e09744b68b31190926e60dd8a31137200d401987c8946306e411f825d00f632145188b318c6e2dfa53fc1bd037228744af807b166120660de81b703720a1450e8a7f12be2cc4058807b181231a222ec10d19f1044e1dc8609036e06e4308808f0226169c8f691f300d60194176845d103225c6697810b196520661e383b7053a20648d389710216354a4b8c5830d0649243fb911d2266118c250840d12bb042c63748198b060f0c1de83c7076e31fc65d8c5324921a0c3fb911d2266118c250840c88bb360c0858cc082270ee40db81bb023a044c6ba8d2b08ba009409981310a720bb432c806b081511760db83b9023a044c6ba8d2b1a9a023c30d83c7076e06ec5ea829d19360a1422e8539103204c417684ad18112066047811d0226186c5ea83c7076e0ee414e8d2b1a9a326c142845d0a1214e46ba8583037a06e40dd80070002007c8888c3f18da25c407189051232046c4ae445d993635d40de81b7037625440998007003e444461f8c6d01c612b44ad4113823a023c1dc8583078606f40db83bd0c360f1c1db81bb0226351c8d4881917aa0a7464784a7167a117454988470a724384860813502660ff4176801f03d630cc01b803912192cf60de81b908ea10340538c6090330edc1e183bd07720f1c8d4811d1a8e06dc0dd8025026604c429c82ed0cb201ac159411382260ee40de81b7078e0edc40c892f853e204240cc11d1032044c0358788903306dc0dd8113004a04cc29c86830772160c0de90d91032036a32cc025037a06dc408865901ad246e48d8cb282271a0c08e81b7011e0ee42c181bd0372186c1e383b703762f5414e8113167a2d1c6938cd7094e320c29c89510266001c00f9111185a3174071891d029e24ba5a3c683023a160c0de81b9050a2d1c5b1913308ea10340538c6896c7211c42690c1169f1e649414b478b06129c23183a5108d2cf6089868c966f349c4a0c94123152bce6348c3b050a038c4af4ad98c6a1a724b7c475220504fe0de81b9222204fc051424f837a06ec127405580aa25260de81b9129228dc4b7807b166d2b2e128929292e30f0c1de83c7076e32ec4b88cc09527129c4ce910508b929ee243884294f3190c91d4a358176466c0f44315878606f41e381bb003e) (ReplayFast.packedGroup 6 0x12841e383c30462065412e807b032e06f40dc81bb040e2dc448b8033132501ee0728331037a06dc0dc8ac314c227dc49a807d02a60b446744049813a0154047805301ca0cc41e181b703720f1c1db81bb015e043c0248c21190a323c1dc825d0d060a741188c89048e081c4008ac314c227dc4d38abf225e17540ae85af050604441ad81c08093043c02a809d011e014c1e181bd036e06b40dc83bd078e0edc0dd83b9053a08c403d8c19235230cc680820701c6250c48a8901124a24dc49a85af06be054c2ea82ab051601240cd813d249501ee1e380550786043c1dc8231076e0a74057807b013a023c02980e5066206f40dd811519fa30a4074828501c6342449b8905007204fc2188956822b1a0c0de81b703720974123880710021ec48978115185a0a144a38a71141a01f43e0411584ba18240de81b70c3606ec07181d523b61e7c4938903126a02d41428475129a34cc01c84c108622522087c07b00aa0f0c0de83c70376007c009824f00ae11141dc8232815f01ec02a809d011e06f41e383b71a9a326c68683b904ba0a74695828503aa0f1461f8d8700261114127407b80f2015404e808f00a6039419881bd0c3618441e383b7093e0ee414e80af021e01ec2508185022a35346958c3f02fe343208ac479022906160de8d411a4630dc682817f850a075208ac3c7078608c40de811519fa30a4680828501c6256208ac3c3037a0ef41e383b7022a46a4619820701c624f208ac25d05a1043e1e383c30462184430d8079093e023c6108c851912323c64d8c9304ba081c23c8ac0815f0f1c1db83b9053a184430d809d00f2127c02a808f00a6039419881bd036e06e40578c85191e326c649825d022a11e440b894b16561a7c168800302de2a1a057c09d078e0edc1dc829d0c22186c03c849f011e1824262807a80ab0ee404e808f00a603940db81bb00aa25ac0088b3080ab0274057808f00a6185c30481b70372186c30883c7076e05fc0b7810f07ee112c02a8001004a444414e84c1093e06144e0807b0d1906164a4886718a10156057861b0c2e06dc0dc809d00a605fc0b7810f07ee112c07283b7011e18240de8611078e06ec0998131130a0b3c2ac83d5001a005424f805513820a7c25f80d500f61be20bfc09d011e014c07283c3036e0f1c0dd8003000e04c416781df03ae18c411c410f813a023c1e183c7021e05fc11c863703b105fe02980e5076e027416982ed011e0cc40de81b7078e18c40ef80030002001414f80d5135605666a38d75192e1a0c59b410f80a603941db809d015e185c30483c3036e186c30883c703760b3c173813502624c3c29b8025098235d464b8ce50a1a0a7413685871af102be04e808f00a603941e181b7037206ec00c863d03b6077c057821b16a20b3c09a8131261e001c012816f2222043c0ac8ce5022732fc0bb8c68821f006431e809d011e076c057821b16a206dc0dd81df00a603941678131004a06e4003816f0d1a0cc40878c3f185a03a4619410f813a023c00c863d036e06ec0ef805301ca0b3c0988007037205bc159809d011e006431e81db015e086c0db81bb03be014c0728b51059e04c40128007222206e40b786090c3604d41e1930f09820cc420581bd0372129c0748c5d16e2038c48e40e98d06129c142918b074a200a057c09d011e006431e81df03b6014c07281b70376273c1e183c70056454204ec0530c12186c087809d000e00b42639198813b0ee408783d300a603940db81bb130a04cc09882cf0226000c03480af08da05fc0fb809d01d246ba04ec3c7077a09f4236809d14461a6204ec61707861d3c1e38231076e0a7430d86110c6618d429b90af013a14348fc8971030a487430b86110a6e04fc56386550d2107de1e183c703ee08e46b841f781d201120bfc053022601cc057846d094206dc0dd813100060bb40998539130a0ee41e986170c1206f430d824f00ae106420186690ab2112428685270f1205fc1fe8d3b1a6634dc08fc83b08e61b62057c053022606dc0dd8003026626141dc83d30c2e18241e181bd0c360f1c0fb80af062a015c119811f0ab211241f2850c823f047c3dd41e595aa2c1c05a8a6e832f2e3461240af87860ee41e38053130a06ec0db813301ca04c408982cf00060edc0fb8239032e1064233810f053a0f4c0f2811d0826188c0ee897123f248740de81b7027e02bc0c289370162298a057c1bd036e1a2449f80af14cd079630b86090ab2192c0f2850d07d618a20fbc3d30c2e182430891af0c82156428681f7090e14da0cbc11308ce014c07283b7036e06ec09882cf026626141e3810f07720a741e986170c12065c8d786410ab21be4286914d10cd07de304925c832f185c304861b076e1df44ff848708a504fe103820b1a2d044e02980e5036e06e40b79199037604c416783b9021e182430d84c7023a25c420688851aa5043e0de81b7078e0edc037881107720a7a029c1bd036e0f1c1db83b90226014c037892e80c32adc67040538226167c1dc81b70376014c29c813502660c1c01680611a5e34ec29d8d2680c306ec0db80530a7204cc00f802d026a0bb41dc811300c216940dd81b70a7204cc0168135060e117429d810d19c901866a98c9f18860a144f24053878e0edc1dc829d0226185c30483c3037a06e41de8611037601840008951130a)) (q (ReplayFast.packedGroup 6 0xf498343b9807a4c421dbc03d15010e9601e8f46873f00f49864377807a12321afc03d26a50d6e01e92b2867f00f488f4321807a343a18ac03d0b210c2e01e84bc85f700f454542f1807a120a13dc03d04f50b4601e8376856700f429442ab807a2092148c03d052109be01e826e84cf00f4133428b807a33da13ac03d04e90a0e01e87cc84db00f445f4269807a2eca130c03d1715014601e8050849f00f4652423f807a1e72021c03d008502ae01e80aa843700f45204201807a0cfa0fbc03d1039075e01e88ba83ab00f445e41d1807a28420e0c03d23ad06f601e8840837700f430e41b9807a0f320dbc02d035b00f431184170bca2a7c2858d9914e5066e37485790d9e1d4417d8136832f188c015830b04021cbc335832d0dd215e43a8419588fe0654001846e832b10b423f846f07e2001c94b4185807a12dc30e85c70309062e01e84870c6a207c1f68003086210bc21687d315d618742e081858d2a1a740bfc2c718e9041e04b810682b3006499c8d0b0c62198c8e0868b0cee19ec31f85790dda0ca43a6415384e20b2c99c41518d6e49e209fc06f0fa504f630f8c9c825f0c840a5411d807a004c219855108221054311811d2382048452b84e10a3e4c1208ec623080a0fc208ac63d0f19044e2a792ba821f18d42438ab700060fc2027c013009d03a6320923a81cb00445a840d584b602ba03dc58300f502be31992e881072c7c5f8407b88f244ca030c25d22b6489a02ac3311171014e0a7808280930f9c12e8794807300e449e404584d64d0201cc039121500f602280490dce06dc0dd803d060e4c7c4b58052807b0124373834d01ca018402a80af00f6160c022803d083201243738609036e18440dd800700ea019c0368133187e169c06e8c1b184214e408e83f3187630dc23c8a92815f182430883d307aa169a03dc3b90092465c1e383b7001a0094152405580aa01140308049069a0b5c17682d505b2000c896919704b6074c13f8be318510186024834d05aa00f420c83c3077a093c0018011232e1f3c175405587720124373891a808b0ee402486e71236011402a803d077201243738609037a186c1e383b70376047467280611902131c15284ad051a26ec01a895a80ab01142078048808b00c401e807b015e01541e883b907860f1c11882390c820112057c03d009206f40db81b9037602ba03dc03d009206f40db81b9037601ec057c037007223f447f8151069a241a03dc0af078e0ee41e1803100f608c402481bd037209a41cf80610212314c0718c7e815f0e7c06a83c707720f0c018807b046200f420f8049037a06e4134803d083202bc3fb81090f62314c65e808508ea198a06ac3c707720f0c018807b046201240de81b904d2044c03080af0fee05ac084814f18fe0a3405b40af809207ac176809d869a0b5a03dc03d00ab06dc0dc81bb00aa00d44c8814f133501560de81b703720152030c1b7037602ba02ac915029e249201ec055007a0124373878880ab047403d4053984e0434621403d807a06dc0dd805505da25ac030403d80a602741dc81b7037601541768131026a14e41ff883f22ea20e43db88350f5e1e9c000804907860ef41e383b7021232d407480d5195e038c01e82050416078c66480b70c62053c0ed825b010503a6103867c81ab06f40dc8c5304d232ba04ec053036e06ec02a82ed0262009433040558772027402a8cb2813b014c0db81bb013a14e409980250cc2035441f84ad07f903568ba9140813b027402983790cc102be01281d10139018661280558212014e1dc80490dce06dc0dd8cd700a6309c00f896b02660bb429c80ae80a7015402486e719da06dc0dd80530a7204d4099850b05da001c0128511190203543fb883d018a0ff425084a719d2304423a83dd00c103561dc80490dce450466b4053836e06ec06a82ed00a6001c09840d580921b9c1dc8cd7015f02741bc8c8080a7012437383b919ae027464083ff10721edc41a912f0f4e06dc0dd82ed05a604c416c800100a63154071803d03c612b405d409d809206dc0dd802500da365432c407b80921b9c03d408f840e071a02ac0490dce1032029c0490dce06f40dc82692222334c12d812e8093027402986170c1206dc30d80490316102c024861b0c12014c30b81b703160ee41e183bd078e0edc4b0809d00920154031861b0c12014c30b81b7031603940dd800702620bb41dc8331011e04740ac82b301d21a32047c2b30d06250440c40498772012462e8c53011e31a408e895c811f012404e8c6d18c2014c072833101d231440578c7880ab0ee4024809d011e014c072833103760154183898518720004012911118a231a462e8c6d01d2318202ac3b900920274047805301ca0cc430b8609036e06ec06a8055222231a462e8c6d18c203a46288025026600341ea855880ab035404e81b700a60ee402480e50662185c30481bb0002254409885390ab20bb428680550c2e1824308801724ba14da06ac1b70372014c0b7811d00f70f0c1de83c7076e10346778109198901566348c5d18da3184074865918a101260de81b7078e0edc02483b9125e01241dc807b0376009402a83c3037a0f1c001800b049e015c3348232815f06dc0dc899480fb1a0c863407b878e0edc14f81b7013a01240128055011e014c0de80d500d60acc0de81b701b6) (q (ReplayFast.packedGroup 6 0x4ca2ecc5d70bb22c22197c581065e1d3a1c3c38707060dfc56b43d98b62158c2ff885107b1243e4b4890f12e525a601b8033139925961a78961a68a04d2294cee9040e36ea260c529098241ba04dc36b0135257e00c832092bb00ac18182b292b717b497948ad85b61ff410491351159256642390e124a112d625a8029085a10424abc1bb04364a1223fc47f0375255620e8b8492a31dac950494f8c6649ba4a6c2090f2d252e2bc852b25ae0b4a396c2d70eaa1cb24a4ca0f026d105e236839f082d0ace10182d2832b12c40ca413f827e01bc15984b3156d251e289889a9287167c090493d894a307a49bc06f05f524d6097850a9263143c286892f8a9224b629181ba901f1b1c023c0470ff9028e0518ae90149203619f80ae8c131d4c30447b388ea02ba3d4c01707b913c60848dc481af138c27880d68dd7188c39786eb05a51a2e3638e0a83671074406922e817312cc237403b807602e208ec0230239021609b8bb705a500ee01d8d45266a15446a8403ba66a35440d9803b191a24d44978cdb0a724aea01dc03b1862021462f93351aa20f543ee41b3807630c43458d4b010a317c99a8d5107aa129c3ee8c8c80774cd46a889311a7e06cc0da803a8f4f4afc1ff468b926234fc99a8d51036606d43458c310077107c01d87a90f4e20ac41a880e8d174cd46a8808518be01a41ea8b328b4315140a48136810b24dc99a8d51017216842848085191a01e41ea868b0b920d9a2d0d33524f6354205cd3351aa224d495d8cda810b24dc4988d3f010a352c99a8d51036a06bc2d0850f0a7212b44964085836206d40d78479094e02143d980b8926f336c49ac109196d24c699a8d5107aa24dc62f8017126a32dc6a58109127a336c28791fd0a7224c4646493780f24cd46a883d5036a06bc49a8d4b126e148c65b810919b624f4287853906ce3234253916513390d9e3458bc306ce064249eccb70212336c99a85a31aa124de99a8d51196e042493d8cda926b4cd46a88cb70212336c03985a115d524c6253892f836a06bc496c0b923421002494c36b26621fc40c64927804a263a48dc2d305aa0cc417689409233191c3dd49178d062f4248ac4ed0d31244e11381da84730ed417e8238922304247b0490b82123d6a483c2f526b91da633f8c0f1205088e1118768920719fc5e249018cfe2e6a42ac06f10a91796322854f0a1e142c20b8a9f0bca16f413b81ba87e715fc2bd86130c160fcc24f48fd8372188c13a8c4f03bd0dde1b183769197179427081ba86b718c41ad91b0909f0f4499442618716077c0ee831f04c11da6321884f00420f3c222801310ca016c2768c23018202343b448bf852607ea45ec49b10c9207e1a683fb85aa0fec16b416f82ea05bc1b38c9086fb432c5ae85e5091e005c53d863506fa207c2bb914f0375135e363873509ad091612e82448dbb0a1c36e48bb895219fc23c845e87f70c741e483fb1996010a433c2cf25250956312825484af01c4135804504ab095c12a81df190e0af4334479f884643943cf485d88f2471a420c553179520ee7e680691cb9209603a82fa903b20443104819894e339a40bc429041a071c51c865c902b188c5fb47978f2e071a408c83d018a203e1ff880d8a724af41f0412b825605d23ffc4a718150266038927b0b461a141a8809902e51f8620f820724311a9e25286a7240d1f6e2a384390a691f5e41e80c507fa25fc1ef47d3883a1f4a303c8b5049a1fdc36d86068fa710a470d47cf85124372350c20d0846071c3f290e110de0ff4350865a878716841e1850e8f9b4afc36c41978aa6065c56841b78aa206da3e0c0470dc506b60d6850e8787168403983c2836f06dc28743c387861432241c4831a9e4c7a3dfc30317bd1ef616a899f00851ebe03891f3074a29523cec2cb063e06e23cac46f08da01cc348478d8b1a49a2179c30d03c60bca3c4c1b30b6a046c3eb465389b600dc32987fe8eff0d14939875e8ad70e042ef819c828700d4187856b02851da615f81028ea3179426243718d2a0dc434c45718ae206ea1f2c38b04c10eb6004800b22610eae1f2929c87530ea41d583ad10ba051238fc7bd247212ac2ff83ab02851be619681b88dd30d843b446e78bba133c42946d7836216ec65487668cdf0b2c3378c748d3f1d140dd46918bd206aa346c5df0fc11a2e4f591fc8d131604197874c85631e1c15841418282203a335cef90512409a101c20326a234e416b866986c60e340dc4661956e18d457581d114f5196628f81ba880f101c27184508cab1294143917a8c3b1b2c88d92a28c3707b486182448773149c1dc4617895a0a3451a461189c606ea304c5090df517ee79c820b1e8911f6428847c8bc308246e145c19bde37cc6f645af8aee49b2140c28103910e561ca81aa8b1f341c802901b0a363d0a238c58f08e116460868f2a8a53484c82985171eb513068c490568637159c18d86d70bf512f6324871f153e17940dd412f826604e42bd812e891b0b3c98e4483a63e154c5d781690a1d088610e8221037111ae2708469887a0fc2232c52707b911761ea91ae88633ed4086905c87bb0f74285440fa2e607a2206c2d705a63674205c363037110261058c0083e307c428543eb82163cea01ec03d17750f9601e880c87bb00f446543cd807a311a1e3c03d26910f0e01e8b2c877b) (ReplayFast.packedGroup 6 0x1e0c4fa8abb0e2e2a9a329c783174a28b438b8bb089bb0da419481b906ea1b3426e839d1192235c3ec877517de2abc5be80b5033913765bd8c0d0d5e2fb215cc2b90ca503be1ce831911a2291450e892113de28ec91c80b5055a137407742b186d20ca40dc83750e2a0c343b68775149e2dd46018bff06c20bcc40981b105611db646d88dd0426204c1798a1b0ece2dca38acbab16921abc5ce41e58e2a1c6c3ba88db11be084c3ef839d15ce29bc0f2856b160d1c6e58d8b2916122c8c505855b0f061c5e26886d68e2b2c4c56686af15fd17ee240848b0376166c3bb92f2839f18cc3b586f30e861a544a781cf092e12440dd87770eb24bcc38e85e9059e075a0bbcc35269605dc71c8e370caa38ca2f0c5e1130217ea0e7c6330ed61bcc04f81cf0eb21c5409245818ab609620e7c09f024a18cc3b586f30d2a1c6c0e745738ac61b5a0e7c34f039d0e762d9876284b31e0c2d9839c839f0b34139809f0c661dac379850b0c52160438a92f2813f0b34319876b0de60f4c1e883cf07aa027c0e7857304b21c5a38cc60b0c26127a38bc75d0eb2179c2d3860d0b7e1a7e34a857d858e1b122b9c57d09d24c2212cc76b129e18cc3798329059a002c12c809f07aa00241e8800507a60da434f838f04ea06f413d81b926760b1c167805b0d2a283c4b585f3268a15cc38b469f839e1dac4a786330de60ca4166800b04b2027c0048005089646cc34f8695058e0ddc38c8d31141d1c6600481308d3f1dac194800b04b2112c8d983d500120f3c00283d306d21604979839104ea0b3c99d805b141e04c22c0c5bf0b4e181424f444b868a09ea1cec82104261d8a0e7c94f0c661dac379874525be0f541e881cf0eba1d6494985e711ea4a640eb4347836a15744bf41cf859a073c3b5809f129e0da431986f306520b1c0dc874525be0f541e98391071e0ddc97983470b4e178c0eb434787aa0f44300855903ad073e3b5894f0c661bcc19482cd001609641e783d30c4e1a541ce81cf04ea05ec33b84e9093e16fc3b6839125e509661b4826503720d1c3ac839b04b10e763b586330d2a1bcc3a292df079e0f4c31382cd129e0ca41ce844b0cee111c2c0827b093e19c630085bf24b91606319876b0de61a541ea83d1129e0ca41668745073a189c2258677088e23fc004800506d20ed413e849d012e0cfc02b840b0ef61d641bb8a4a88970b343b586330d2a1bcc3a283d500120f44002894f065219c416191b3093a125404b833f11fe01642058a0d14950e7634a8627073a19dc0de82c3236608c419f89710ef61d621cec3cf07a213a422541cb861a078c1bf82ee813f253c16683690c661dac37983290b021a5434f8719073636041ce8369037a072c04f439b8736010a1cec6330ed61bcc4a78329059a0da42c086950d3e1c641ce83cf07a6360404f827b093e0d3c3b6439d801609d40bd8c9107220e740b6409f80160ed41c8839d04fa027c0b64719879e0f4c3b5875925e60d242df827b093d1a7e3b586330de6253c19482cd06d21604440869509d21254309862706521a7c0de86770e9e1c648f94653861a078c329469f86521de41cd874f1b024c2a2c0c76b058e08040dc875d0eb21dec3bc85930b02184c35e874e8b031a7c36242cd8c661dac37980af0d2e13ac2c083d307aa24344b585f3073a0b343ae876d03761d0c47d42cd921a02bc2c083d307aa25ac1ce85f30c661dac34b86f309d60f4447f8009079e00144a7832906c606e435f82cb059a15f494c805b0e3225224b5c76b0eb24bcc2df85e902d2169a486c6330ed61bcc057869709d616041e883d511fe00244a7876b027228441cb8719141a1df247fc5730e3a4bcc38bc71711e91c762df85e3037515f62be844888174bcc54b877b08151606319876b0d2e1bcc2c0865f235d1606057896b25e616fc4a7876b0c661a5c27586f3065204942c0874f03761c7438d85e903ad2296452890d11fe02d448249619492297c3578a208b0318cc3b586f30ae61604301896b0eb2253c167834f068a25824b5c0af0c661dac34b84eb0de6253c4b585bf0bce06ec3a28743145218a24b5c0af0c661dac34b84eb06522a5c1b1839103721afc4b58a3124b925ae301896a94ab001c09c49d793ae04d2525ca0f0b0235642f481ba948306e41bb838f026928c638a862894531d549694a178d7e06e2506c76b141a179c508c2cf0eb128361678a9693ff17fc70982091bf11cc61838baf0aa61d5439849f9970e0c1432382028e630b4c287850b0e5a1cc431f852a93ef02741d2c3a5152127ae1e884de85cb0b8417281b893cb003c88548238b4649ec8c0834f23e61bc43ad8397104649c24ebc5e92689273e2cf846c939b121c31a8a7b0aee0fd2020c069002a05ec02087c493830d1c0dc49bb86960fea4dcc833163e20ac86089b783d626a657281c6934f01143378ce293370a1487a9226932b0af41c981ef053d0c86015832082b308ac2228158932719f48618118932334a486186dc82ff1dac31c83f1015e05fc34a40eb8ed603aa4c2c3fd0f22438499649838006119631c84649303081c1068f5492ff137441049739452292c3868a4e92e30024313838b1b1925b6931900492d71ddc3a783c10d890f6626787810bba0f624b4c2ad00664b022ffcded200e082c7f545e19b9e17846e04395872a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26345c0896913bd08de2b3856313a908065e78bfd1752262c15c8b72839f06c436685b501620adc0f288a10f4214742b186a916b502c655c8bd7131a2e0460983850162158c3c0868c839716ec3b388c9119e23443ec88d910b222740e5819901de14742fb856312ee2d5c6ae8a9a81df2f9c5558ba701de26220e5c123071e06e415486bb039e2dbc0e58ba6839f14742b3856313a106a636681a902460e3c6aa81b9015a0aa40788a4714b6297451e8923149a26642ee8563006e16cc1d440f18d76228444c873b042603c41ce81cf061d03c648f890f01e1073e3528a5e83531b34083c10703520c3c52d86a9144106a61ce8a4d14861aa450d4107919223443ec889d020e066615b86ba820f291c51589f3124603be058856a816718cc3b586f3129e0ca416683690d2a02d43a2809f25be19c40d7819d003a219c32686cd016603bc2658605090249743aa8163020e06644b9839d11a222748e6820105521aec52e8a2b0e1a29420ccc76b0c661a5437980b50e8a027c96f8671035e253c19482cd06d2067400e80ef0902181492e80b30d9a0662083c76b0c661a5437980b50e8a027c96f8671035e253c19482cd06d2007411b80db24ba18a43218867109e07040a1847504b61b340d48107033306640a691cc8353410c77e8d930a1640ac6c085a6820f036c0838f1921260a342548a18820f036c0838f1d0cfe12943c5891d148e289c15c8a18820f0a342568a1881df18cc3b586f3129e0ca416683690d2a02d43a2809f25be19c40d7819d003a02cc31488670cca07040a186cd0376173c06f81070bce166c0b181a9086e127c03c827b04e60dd40e782b10ca603ba0e7c3190f0625cc1ce85b301de234410981cf113a136c1a3892283531dac3198695013e02d496f86710de61d140dd894f01be219c19741078ed618cc34a86f3016a1d1404f92df0ce2253c19482cd0376037c31488670cca102c1398107093e2fa489b4107a5e61dac31986950de602d43a292df0ce2253c4338a550779040e0d887830dae16042ae8bcc81bf21a42f492f2803b13b41628107012e040c0dd81b9086e127c0d4801d01bd02ce4a786330ed61bcc19482cd033a02d496f809f0c52219c33286950e8a19c40d781c1028602cc187cbc717462dac4c382b917e502ce05a86330ed61bcc04f86290cca1a543a292df0ce206bc0e081430c9a0c3c5eb898d180e2ff45c08563099e00dc15a80b307f21d94078430f8ed618cc37980b525be027c31486650d2a1d1433881af0382050c326830f0d52258a187c2b703ca228440d84d10d522dcc5bd8b5b0ab600dc1fc42598eba179c3ac41e589a21aea0e0c667024906be27088cb03824bca0a1c6330ed61bcc05a874525be193434a809f129e0b341b483290d9a0794314884f0cca219c33882590eb24bcc0ce81630e3a132c27681af02460e3c0dc82a902860ddc5888b2915f22b9c50489b50f02158c1878b070bba1e221bbc39d0dd2280a0a1c8cf11a212ac44e86bb15ea26cc4a2814315c509663268869073617b447a81bb24f6132c2768871035f06bc2fa82591132084c3b18b070bbe29ba12cc2590bbe24fc4188b0284b329b44398a62835f06bc5008aed127e2c0c57f8b070b76158c3da41af84b206bc1c84259870e2b320d7c1af073a096446485630fb229945638d5d1275079605a809f0c661dac37981e50cca18a20f2c6330ed61bcc05a874525be1a5404f894f10ce19c40f284810376166c979919910d229520f2c76b129e18cc37983290d2a0b34366823706ee132c27681e5073606bc1c68b0114d22bc45858b190bbe0f221c6c38d0bae176c533438d871a1604583839196421aa456a438d959a2bfc1c3c6a9161906be0d781b5124907961bb84cb071a02d431982370ed6253c379832925be219c34a82cd0d9a1d640ce8163070e128c2ec81e507221e0c26e870d13fa2b742b98ae089bb1c6c58944a396022c6c3528b148793158c12c4377816a18cc11b8377071a1dac34a92df0ce2253c37983290e8a0b340dd85e70eb2112c24f439196521c3457343778ed6253c31986f3016a4b7c4338376871b02d431982370ed61a5496f8671129e1bcc1948867059a4bcc54b925d0722181413d849f06ef10dc197ca0f026908de05a876b0c661a5404f88690a1625aa0cec38d008502d64a786330ed61bcc194819d016a1d3c3018adb065e08dc1c882cf12c908de3b586330d2a0b344a782370de602d456d8329033a0e6c3a786030c160da43ae8377091e0f24968827c876b275408d8bce86ef142c2d3886723e50d26491811b13110bce3b3811b17f9073e512870d147d06764a786330ed61bcc19482cd016a2b6c3ac92f3033a0cbc1b48a41076a0b3c4eb419d8ed622020b1c16310e102d63b586330d2a253c16683690de60ca43a185fb039e06e43bc875925e60d242df80b515a2169a05ac94f0c661dac3798329059a027c68e86950e8617ec0e7920106d206e43bc8759069221c497985bf11960e3c334837706ea1bf436685cf0bc6079415884dd0ca6156c4b081b10b6a0bcc0ce8abd1712304c05a878709a21a320cec7810eea237446f88630fbe214c29f84a309a2067455c42f397462fe45b587750f460bca329c55b073a232446b87d911b221843ba86530e2a06bc0ce82590a7e0bcc2518b6c8e2b) (ReplayFast.packedGroup 6 0x133c3638ea502263ae20afc83310ae057c36484fb08b62f7226ec5390a762f2c75843c99d6229d41e489ce89b7042c72744d18a9e06b2267c0b70d8e1b2475c8457094a127a265c0b70d8e12ac74787af256d12f6132825289571a0c673449f8c6a3a6c3118ad10aa614443c8841f1b5e007c0cd83070e5d11ae31286230c561eec73a44578c563ac2158c2b118550c46188873c8837146420d83e0816f112c8ec80b7241a019c268909b23d610dc54c904b0996115a05bc0b7099e2ab414284d1213612ac0f682ed093e115c23591e50d06129c22591d90c4a0b5c198850722f605743f891d0895711ac8f28683099e2ab4268909b094e1fdc860883d223a21e42008ab50a0614e42c1850f23d1127e268909b23d612f4103917503d1112e2678aad08d647948b391eb08f2127c255920d04ba112c84d802308ae476c3d8853e8957127c23591e522ce11e42678aad0956426c253801f0e52115a24fc44b2136136c21b904b099e2ab414284dc8897133c556846b23ca459c23c84a7093e1e14225449f88d647942678aad094e459c423884521c243f420083e30a72144424f44dd88d647948b38479099e2ab48f586230d060974122855f100e129c8c6909a899f02dc31284cf08ae1f748ec84dd0a7e112e225920c8a7f201c3f5846b23ca47ac28ec68309c309744e344dd88d6479431287dd23b2459c23c80c5223a0f8c288844b241a44cc2c184fb0a1a47a2225c7af0895136e90684ab895604343d791d0899f133c84d84d19f1a042c25544cfa3d6132e1038499097b459c20f846b23ca20fc419845923a60f845ee85390a2213dc28591e8895706dc8f444a3801e0ed205bc4372095014e12e80e324ae0a143f287eb22de1ec402980b6893f142c27c91e888d711ac225c44b23a112668ba8b1f136d11ae1e191e902163e3222bc6330c5638ba225c1091f1910de015830307f110360e482d91771102e16c8f3d10cd0fe631182b287df0c9c0a543e5863e0c9416943db85b22fd430343c98a22268a1ded14924910ed61e9922c875312a4144917a873b1cd43638bfa873700bc9a8845708190e4690882d305ea06e21c6c2d70eba0b541b6831d03710e265678577070f12ec0dd4385841634a21bfc49907dd0dde2c3920886eb0cc45f5410786ea041c779437585124c0a1b7c58b03750d7e37a86fb0af24b5a1a4c73511521b62101c30504050d1e211820b10de17e2197c2070f2d0c6671d825d1ddd0ade2de8277056d0c3e20e87a707b50c3610681c685e74cac00e41b183620b4a177c6c723790b3633f9108858b10744c242b989521da211cc3b3047109560058254856f00bc25e42b58c7a0d7a0e5c63d039501061e980408563007c2d042ad804e22fa154c68124d5095e31b82568507004499942378c5e11aa109c6352289054e00c8152842300444ec4201863e0f920f2c5bf1195075e2f99298839f1a0462541cb8d0e126c13c817b0cde1a620e0cf250f3204620dac283001906c600f80250a16353c98d41af80560c0c09b41998032269c331417d8efe43e20bbce4302d3042472b414389e6245209ac36b0319041e1438efe82071074104868309ad03c6341892a81df042c72940df840e036e12e8990816b0af414f40b39f6a14ec7dc40b18436143a04fc59d037500763b5894f0c661bcc19482cd06d2027c00e82c703720d14319876b0eb21de4058865f0c5102c636286130e9d00764a7876b016a4b7c43382d70ed6253c31986f3016a4b7c04f88670e8a03c400e886903ad0076078894f0c661dac3798329059a02cc34a8369016a1d1404f92df0ce206bc0ce801d0c52190c4338665109e07040a1864d0d9a4bcc08180b1099606ec06f8134816347cc1a28329033a0dbc07782b701b602b4079858308960cc41b481b904ca041c2cd80b0820f06ec24091cc81df03bc15a82ad06922412081ca0f003e016c00180d903ae03ce2f4838f02d206aa077c0f301de041c50f40ef861a078c0778a470d5e2972077c0ef119e1fec108890f023627744ef89db0bae040a079c9c5174e046c51540f1929e18cc3b586f306520b34059844b0d2a0dbc1b480b50e8a027c96f8671035e067400e83310c52190c4338665109e07040a1864d0d9a058c97985830e3a178c26584810ab249ec1a281b90552099405881231aaa02b406d80f101de232446c810701e6271408d8ba681e70c3407981e305dd041e5b7811b137903ce1bf8383170503c65238a5b14ba28f44918a4d143e26642d985dd0ac606d401b871f12d103be17986e913bd036e3c380f1033206c4450889904261ba41878201076a08dc08d85b50dce278a058c0db020e06c4077811b0b6a073c1878177016222943c381e5141e225c45088a30062236439d82b103960c340d882ef03c6209c4b1817d01e50ac65cc8bb50ac61b9a0e7c1b10f060d843b388d111aa22740cc81cf104e0c345d88ba11699073e0e58bb107122a320e5c37f07020e0c54140ef84021d9c46488d10fb222740cc80ee82c717b492c40b3816a1dac96f80b302c606a697985ed24b9058e05986330ed61bcc4a78329059a0da434a80b50e8a027c96f8671035e067400e862910ce199442781c102861934366871d0bc61d540b184cb0ab213d493d81a903960c3c10085b5039e048c11b851d10be216c907889d0332)) (q (ReplayFast.packedGroup 6 0x8cc152806d04cd0cde0db92fe862b14ec4ce42dd8cfe130a15fc33706d2094a15bc02309a1066e3f191dc82830a3c19b81b88107020c31986250c461eec0cd8e73057e0adc0a08e6f0a7639e41838baf06261cbc1b1832905d5050604186250c461eec0a082dd0d0239aa0a0c0830c4a188c3dd846b1cda0afc18a8141033639cc3648656862b10642148415004636a216ec0830c4a188c3dd819b1ce61ebc0868e54856f020c31286230f760b7415b8e6e85bb020c73681410c4a188c3dd819b1ce6144c9ac846a857f020c73681410c4a188c3dd819b1ce6144c2358539057e4d6473742bf8a720ade04181410c4a188c3dd819b1ce618cc235862b099e39e415b88a711621b6408682ed23e6395215bc08308d6050473686250c461eec0cd8e7313920b6416a810d069e39520f4c02f056d066e04186250c461eec31582bf1cf2120c568855303d200940cd42bf810639b431286230f76050415f82ed05ba146c72042dd81060b4c16c81b71cde0504736846b0ffa22ac06289551c810afe31286230f76020c736846b036e39bc20e81410d8e047c29c8bcb0d4e39c208fc11f245d050604186330c4a188c3dd8e768107020c31984570c9a133c22c40ef9352223a041c457010608241aa810b086e390a041c35508ae1164041814101de008c31187db05ba0afc0628837021a042c20c8535082614e471f87af062a3914725868323260bba16ec4370c6a39f4723851711590afe31187eb111222dc0e38ae5069105061aa863302163942041c3550c66115c1b082bf1d7636c43658429086e3a1c04187390e6e050417682d305b2071c3f2912f218221bc43b80cf0d46196a0a0c429116a15a43cb87f70fde0d643d58da305ba050401f436188ae18d41b08e9f06aa1324319864d08b206fc3118437046a39f421283da8107093432e82ed1116020c16944258c6a145c72343db805a1cd43268573115a346c2a38b0f0a5a16a430685c50b92171c2298afd140e2c9457b872109aa11f43ea436186aa132431a863308ae193422c81bf0c46144c21b802d046a0f6c39a8c0109ee307445685731a36151c587852d0b5218342e285bd0b92171c2298afd163a281c5928af70e420d8421284270faa2314428858508f515ce20a8c170e9209dc58743db87b63a221aac4c908ae0d5490f8eb5086e3a0c726851b1159158e435912f085208345298c0089331cd424c865c8ab721dc5ee912f22ea26da27bce7d1b56083460043db9d3e3aec6d9842907b6444a267c3070ac5132e1048285228d115e3158457099306dc22c44ab861a127e8719222809b144c0264459886e02da089c20d08462f6c91140b7816e044c73f86330c6a3a1c73e841d03c63a0c22c86c71d12127c29c89a51135127e31a8e7d0a162f2c288893d1d01116608980b70c6a18cc0f18e8308b239fa24cc889110e031423987cd07c1116673e8e871c86146c4aa82db105e21fc95686e31d121ccc0f4c3071029078e0858e42822702dc0f18209022618cc75381e903d50f2619b806d13c206e20f4c2090fde44bc1258e48822702dc0f1888f0fee20f40628113036602dc0f1888f0fde44bc10482bf049618d47234113816e078c08981e906ab18d474c41e9816e078c4a682d906aa14ec0f44355911e253416c82bf0fea11cc36c81e98c6a0c4c74f4113911e1fbc435912f0fee03148ba82090c66107497081c707c2196c32e87870db631dc759835509ee2f7205bc1e3232a18ac22b862b03d23ab475280b71c7a129c1e440b78c56133c05b92b51cc61ebc0898e8f22ea12ac0f684a109910f2624f84cb1d7107a6315845707864ada0f1c1e9232a0bb416982d9016e1b3431586351d4a3a6c22c81e30a1614444cb82b11b5d078e3158ea505da0b5c19885531d721b1c04e83c91d1e38f449b8ead0d062f7486e81e309311166315845789b6115a0f4c2ed03d239fc31986351d0e39f422c8e7b083a0b4c16c864d0c4647cc72b810d1d06156c3638e8915a2144429590cd1135156e2ad85110a1629d429c89171d01156e20e8bbd13e220d434183ff1d0214e45e544598f5e05da0f4c2ed041211642ad857303d21f9456981c68ae71ebc72e81091c91156e17682d304120b640e387e5218207a45b48e8a83d343040f4886f21c210741fe86a90cb513365b490c3217d116617686351c8e04248f98e5a86ab20cc41f841d07fa0ffc5c9845907c2175c26683550b62156c8ff456b85da15a2264c27f0991159e24c883e8ac730e436792208abf144444d455d841210744dc83e08ab3082424c89b9107e06ca2a7c2e507210afe31986351d390306003800300ba015c06082bf118514fe16b8d3d0eb505ce1d8833b24e21d6a04dc003069e460490185a5013605ca28cc21d055913761a785a30eba47c40b9445b895a301415443c99d1e0a1426e8ead094e14fc22d82d70fee0f24176911d0a320f2c3c28ab50a76056c1bd85ad0b1114fe3418331069e45ec283815d1cc5137674784dd0a320f2422d834f256d0f2674782850fee1fcc3fa90db08e6092474786831d5a187c062883d09ba14fc20083ff069e128420c8e63021e04341e48e9a8a7f137416b840105da128438991790ee6398c3af810d0b3e3ac228cc33108b61fdc41e899d08023ab42509179256d116e142910c82271ebc747868317ba) (q (ReplayFast.packedGroup 6 0x4d8a0c3d0e1030d0ffe363884b10f220f40c3d0c107fe061c0f5469b835a3f6c176858b0c7e1a8a2c5c1ad1fb63f5c1698f310a36022c7e685530c6214e42c5889b0832107c33c822b1bbd16de7d48f990d3618fc29c808b1f9a3f5c1ea86af0b6e0de46ef8edd0fba397c2ff862c8d5f06b47ed86a39fba1b1c17682d7066202748ab8fb68d3711747eb4671a3a6438c04741ad835a18fc00e80dd1fae1dfc32bd27125e518b67db84c580da27da141c5531fb906b67eb862d25fd022e7eb808b0d5e1612045c08b1f8619c47ec8fd71f52154434d86230c8a3f7479881ad1fb60a0c7cc81998032142c01e85110a3e0b64407868101623edc248819885074af445641ad9fae022c32b8fc2811719c47eb83d70d461314324802f0d5e022c0d68283182e15dc28544c58d4619c47ec8fd71f521abc19b86451fba1aec7ed83d707aa142c28884091bbe008c008800d185634546b985770bc6104406184c48d770cdc32286230d751b0e97888b48d77142c28782e712960b543a986f48d5f15447eb46a38ce23f647eb86a30c3e1a6c32486451f523f743638fdb08861544090850b0b2e144432c852103763edc14386a91bbe10d42e4830b1dba353c48d8d590de2219a354c56116961e3a32ec6d30cb91a8e7eb8f990ce23f6434d86490c8a3ea47ee82090aa2142c28886a31fb61a964568f308d47142c2ad86810cb23eda34dc3371fad1a36361867a8ce302ac7eb4231846200c45db8fd707aa00ac9648303264a00340658d4e846300c41f282eb077635dc18182308cdf086c498466787a22022332d251094a2de22d4c41d1136251c288801d1f3d14963198f9f23c6188420e852510223e6a292c621018a2c12221c58d0a4910fe221843e8a873e540098f9523c60f72295c52b1baa0adc7cb8f9f09be14e42a1854b0cca1434288866f0b523e642aa86668b5314ac6ea85390a2219bc928883521fa0d4c23a85a91f2a255479345a98b5212c2337c0130ccf4d647ca46658b06167c1668f9889bf1cc428742b787aa0adc26f4661804227e2295c52b0cbf48ac7cd452b8ca6154c329864d0a1e142c18983070a561cb22fcc4a5050e17e2329cfa10c2e1b2c3298f9b1f2e195c7ca801d0a22158441590c10cb23e4c97a83851f211966548834d013a1bc494946578aa24992329c6cb1f361bf430b8653106a43f432b81f71f29195e2b085110039194e21183f700621b2c7cd86fd0c2e193491185390e161bfc2859265049a252c2268f9106062e5a30bcfa10d8e3e7a060c027131e14641108013184606e42e683270181184e3ee8dda8c231b1c650460b88b6141c29c819319f518261a68bae8c0f07ac20e8a328bc715ec2bb805882d305a474245718bc615c2300c603029517fe12e84148bf70a1c83545f98846437c3c745f7860a191c01582b28be34bcc2f8925c8beb09ac97545ed84ba266a26cc10b1e550dce7b081211eb9040608088c309b217220c7c373031d13966fe8e29041237c2051c017014512ce27284ef021d0e1e25983868bd7288c08745e98cd60a3459a45e78a9a00940d3812e8bbf005c03486608a631804301853086df148c1b781bb09ba143a2eec51f1509176e3a881208bb3006412b45d7804a1c022eac50f0a16166432c45cf805210422e4c023082116fe01490e88b77004c8e1444989d211222a0c01f00b912c62b7892c88ff15042a4847f0b761504258892f06de14322ddc19506de11b21dac017076916d600a83b486ff06ec2d8837f0c5e11421bfc0170a460dfa2d9c3bb05861a6a2d8c5231361162e1949240887f10fc0dd455588fe148c4e7861107e1121628492430c1111fe242847e88070f1c3ae439f8316121c0ca839f15d611b4001840314f513762f185eb08d902e603780b8885f124421f80131085098669a85bf10a9078e216842f005a06ec2aa81a7026505a60b481e31d0505a632681690b4605da0fbc527003905a6742878d0c6a390c85d850d0a1e3a1c288851f03ee098473d8169090e124474081bb0d06152c4078e8884c3143c85d83cf0c6a18a45488825013a162c3938e8882d318d472190bb1d0e07dc0b48e8483ef0b6416d82d305aa39a400c826082d3143428890bb1d0e143c3c6863502d2000c1f881f708da3a04341880f0aa63a220b4ce4309ba05a22d4c43f07e111a631a844112ae124423445a18a3628122cac97d013a16461b688668b173a0474382d90b163a1c36382d91cd219fc5ee8877163e21b418687fd1b56144400983dc8b1719fc00c837b8d8e21dc43687fd0a220f721a9c9591ad10cd634182850c3649244a083cb06a61fdc1bd911d156a175419a45858c92142c0f4850e8b0345d45a74573821a3eca213c9ff0bfe109c10690308ad324447dc436f8b2a0dba29ac48b090206ea296cf6d02123f1227bcde109ab04246e644d18d961b1c7c444c98d923e3a261c10d08fb042c796447b82163d6a235c10b0b21115e0858f3688a71b1c7904427840e17fa212c9130371105614390c50db9104e10a821703710f6e20e87d6848b038c30b408784ba11e40438244838b0f8c0e1882d05b2436c4414087900e20043d880c5225e021c1ef803703890d860e481c30fd6144488e92af0a19080e003820286b3124c00b91ce869347049b083f0863f0b0c37c4267863e356c15e8393132a) (ReplayFast.packedGroup 6 0x8b41c743af88324bf202ac2d305ae0b6402a422d88ba46bc7e7809d05a60b5c7dc8331068a1a0c1168fe10d8e433a116c2d9003a0b9428886ed0d7e265c33a822d1bc10e3e22e8f9a86f302141e882b106f20e3c7d08fb11fce02741698fbf05b21a0c8a1912f10ee04943648fe8871f0f44042838f1f5a3e94365809d05a63e8c16c868310fa21fc09289c91f5d0e3e3658085071e3f1c7ca820907a202747d98683024a2f747e48b1f0497092c796438f810a0e3c365809d05a60b5c16c8331221e1b2c7dd9143163e486a1c7c3d11f3a1b2c04e82d31f260b64341887d10fe04944e48f9e86f30de419b8fe286f30f441bc83411f550de61e88125010a0de4363809d05ae0cc488783371f710de61e88fe1068306dc314432f813a3e4a158c3d1235d0a461038c6285070b641974251826217bc09b4231a36a153a0ccc53b23a502160cc8084845f133c4f5422b8a76108c9118b5f2561089e00c83aa83fb0a441a083c883e712b4146840e836300441d5419982163cc20cbc41f0099044e103887910ee430489780bf83d62b94047408d8c8e0f540cb8628811718c41ab4085817e3f5c26f8fdd010a02340458fa901f7241c1818bb9033a0b5a045c08d1fae021400883ab1fb603ec7ec80bf011618f40cc408b9fae02fc046808501f63f6400883ab0a16143c2de851101163f347e181b10a6e16bc303820503e503ee0468fd7010a02fc11580110756056428781fd03e502167eb80bf09be02fc7eb850f0a1602347ee80fb1fb2044c7ed80851f52241c5bb81ae810b022c7e68ddf084602143e141138c760b9c94e82d50ea60d7a07dc1ad1fba3ea47eb80bf0a1602340458fcd0a22377c798808501f63f6c36381131f86006428785bd08d1044e20f913d01fe1e4441586ad21a503fe414913c81f70214046929d05ce0b541c582f725522a440dc8fb7044e105412d9320811b3f5c05f84df011a3f747cc80bf01f603fc6ef81af06062ee40a383a081ff03ec7ed8fd7017e142c2888f3105b606b47ec87e9061903ee7eb80bf0a16148407d830300423f5c05f92651f86142c288808b1f9a31cc16982d71fb20b64170841d10ea0f84102882b03f643843348d6d055a3b7207dc0bf035e0fbc5dc408d9f323f747d480bf1fae142c28880fb1fb602343528fd8811b3e647d480fb1fb6044c07f8fc3002621942228f3105b60234102822f0f2e0bb41d7408d81f63f6c79882db02263f5c1ea8fdd1fb61b1c00f91530a82016c344808d0cf6397c67f90ed0e7e3eda07fcfa901f63f6c08983d7036203fc102879705b63cc207fc11301f60f5c0d883d7017e3f5c28781fd01fe07ca0fec5af185507ce00f83d500ba4b5461541b1817e3f5c17682b081f73f5c05f850b0a22022c7e692651f8603ec2ae8fd881f7044c0d880fb040a08bc116879705b20b4c16a838b242206e207dc113036207cc07d80ff8006003c72f85ff13ee3eda07dc01f1fae0f548a98fd7017e142c290805b016203fc27980fb0cf601dc3768a9083e73f5c05f850b0a42111c05841b19fae02fc28585210a1e16f417682d305ae1bb4246838f1a920b940dd822d088e1a32089cddf040e02140f587f70fde031489780bf01163f347eb850b0a222ce47e185271fb6092c7984085817e3f5c17681b1010a142a06ec113168212aa05fc0bf0606037208fd2b11472071a06ec0bf0a72022c7e68fd705a60b5c16c80dd120e4a747ed8f31023e3f640f98fc30c7a00641ee8511033a377c911883510da1ff4141419d843200843dc819d03f507ce0458fcd0a7210746678954823f07f40ce879a81bb3f5c16982d905ae35dc05f853901163f341ea8f9901ba3f0c08f81f31fb212ac6ef801318460bac1d983c117ca030412882a283e73f5c16982230c8618bc6ef82b3000208c41ee411f85ae0ee431c852713f229e408f40dd9f320b4c16c80bf0a72022c7e680dd1fb607cc7ec84ab1bbe00844fc8fdd0d8e02747db868117a107ce05f81ad8c86257206ec2d305b20b5c05f853901163f340d68fd90956377c01083f913f23f5c0b1811f01ba1bc43ab411f8a1a1d4c92240bf817e0de47ec8fa90a723f5c1418fd701163f342398f9903e60eac7ed811f0db23f0c457863d10da0f7401e851105b21ff20f9c0110032377c7e1842903e511ce7eb808b1f9a0824970888f0f923f0c3fa842308e6377c36c801308ca3f6a05fcfd705060de47ec8fd71f520bb405f929d1fb6022c7e6853905a6162c7e1863d00320f7428882d90ffa229c2a68347096210bc6ef40bf9fae0a0c29c83791fb20bb47eb8fa901163f34169858b1f863e64104849f1fb635dc1ea87350226377c0099153003e0bac1f28327262a015c05f8d4e893f3f5c16982d901163f3431c852707ba004c0e3849f1bbd162e16c922f106a44bc87e91431f324a747ed89551e610de67d483791f86162c31781ad1fae48ec31f862d00320f747eb854d0b6d18b67ed8fdd0d8e3ea48bb8fb70b2a2a422c5c2ed1fae35dc31781ad0a9a162c00c83dd0b6f12c421e84910cc5162e1698f9905d60f94193858b1bbe111400985408b170b4c16c9187050e02747db43799f5216dc0d68fdb0a72022c7e6869b0b1618fc7ee83790d8e3b748bb862c8b171a6c31881ad1fb614e40458fcd0b161a3c7988187105644f45c28ddf0832)))) (q (q (ReplayFast.packedGroup 6 0x137e2a984de89fb0824279cb690fde445c8978331158a450a1e2c41d094a159c1fe4117894a0a1c08b83c4899f0a1c35444b196d2430c8a5417380da019c76981731ca911ce3418287094a0ff403dcb9f10720bb403d42b1810a11741588fcf0c560e3424c8fb8871b1a0c3158287094a11cc40188470492452c3c284630662096c23a85830d321dfc35f838c893f4c4c2864499862a0272239c88d2515111e22b8fe2888b1b2c08944159bc637948b18dbe87ff3cbc7da8ddd1fa60b6c45e873f1cb9092e85d824b24c906ce17681b287934bbc1d2c2ed00a9049e0938de6873b14444074291852202721aac56b00a90d068ac914a865f149c7da82ef8a1a142c125c5830a720b32026cbad009908060858f2e83873eec731928313ca3b82093c7dd1ccd047e1048e628207003c33340b78662445a03dc2d721b6469202eccd90cc9013602682ed00ba01ec7e58fc71f2a3e9405b8fc50d96070c7ca8fc704120bb404281271f6502de03d8fa51f2a01747e38209009a0bb405b8fc9111e1fbc897824a816f4bfc36691ee80f7017402680b700f63e847d88fe705223f9c10482ed010a3efc34182011fd21b24631407b816e0174026808500f6047c19782ef1f5e3eb4289834d05aa33ac16c81031cad0bbe03d832f02bf057c148c2ed03870d3416a81b385b225320afcfe50a260bb41a6831505aa33ac16c808308f20f8c0e1882b04b643049408252823f021410091ad05da047c10486cb09b2049e3418c62823f1b2c1768fbb1fca1a0c1de85131dc22c5c23a84791cc60bfc17b827b0c320a446f1407b85da3e740af83d100f63e4c0928f9f0a260d341d282d500ce0b6472a8103939211e4448407b87a23e443658683077a21e443e86211da6430443f911d024a22d47cf8dd50a261cd41ce89e50dbe1dcc72a876100f61d5a05bc05d009a0bb405b8fa11f623f8c7f3820903d61fdc41e80c503660cdc7ea40b780ba0134042811f0402040c0938fab1f5a4bfc1a683a5066e33ac0368fa7016e3b540b9c4790ffd049e026805d010a047c1008103062a0bb41a682d519d60b641aa8479024e25347ef4127869a0b5416c804d00ba0bb419b894d069a0b5416c82ed1fa21f843cb8de3040a0e94036800700060d3467582d512fa0eec3b88173237616342ba81270e1d0b3e23c927c8207047c17681031f563ebc7d18fad0d8e1a0c43b862105de158c88e85391bae143c28585830a222ad44f88c9909423e9c20c85c882070bb41a0810307921a0c16786c71fca3f4c20e888f10221fda1e4cfbb1f7a3ed4104841d09310b3e43c90c122ee0b3a1c5cedb1bba1f7472e434187160d047ef8fb91fc2082434186c718c50e3e104855a87170f441ea81039fbe3ee47e781031fc10cbe18a834d05aa1bbc43342cf911e3eea100c76b024a18cc1af83d5059e0bca08fcf9b1f3a0bb47c8811f1f260d344fb8ceb00da39547698479066e1ffc7cb411f823e3e7c30b83d50d060ef4177912510f23b4c29c8c57218222d46ea81878fba143c03d8e54823f0f54092405d809a01740c38fa51f960bb4042862b023e3f241008683065e3eca100c6cb10f222c44278fc10a764b2c1ff418788ae021408f832f056246b431586cb05da136434188791162061c31586cb1fa6144c58b847508f20bfc17b8e5d04f61a7434c8771142d061e29d92cb030d017602e820108ba3eaa100c20100990c5618a862886f307b460487f30e0e2122100c45d023e08047dc832fa35e0c5600583a484033f8436382ed22ed047e315845d003a1dac179838b06460cec0dc86bf01d61a54100827b227219da026c08506f201347ea8fa11f623f2c08f8fe7062a3f8c04e82d31f7e0b64341914313ce44bc27e8876862b107416982d90889047e02e809d05a60b5c7df8331068a1a0c7df91af045a3fa436490ce80bb11747f1404d86f2021402e8fa51f4e013408f8199a35a3eaa08fc3d51f4a3eb404e82d31f460b6434181251f5e203c28d8f28809b11747d586cb1f22027416982d71f460b641a2868310f22f748708b1f235e066418a81c7039208b46eb8ed5040a09747d78e57075e013202ec085023e01740af86cb065e3f1c7e082090a76027416982d71f660b64198868321ba132c56484ab10f209fc76c8e5b1bb6438495c9114865f1b2c04e82d305b20cbc29d838f07921a0c5e891fa871f0b4c16c801d0a22279c8fd432f9fa23ed48a186830fc5057e7ca8f9d1f2e14ec2d4405d823e48ac042805d0d96027416b8fb30662443a02ec62b0d96021404e82d305ae46bc95382d906620d14004822d065e14ec338910f0a763ef46ec804d02be106458f81c7040a19e4344805c865f443c7da422d803a0b8417286ed0d7e03ac33a827b2365047e042822d023e3f1c7ca8fc507aa04943148fc90d8e0cbc04e8fb2865f0f541048fc10d062b24265887908b23b641a38612823f0214116832f071e10541ea82d31f9e3f7c7f082d9023d10561c7809d0c520b4c16b82d906620f2434184151f9e3f7c08f8fe0882b10543638fd31fca1074222d14310221faa20acbdd21ba2c7c14291430392023c770825d1bc61f7422c43c99f763ed47de811f8412107408f438f824a00741ea85111f9e3f7c56989e6865f3e6c7ce8f9707aa04943148617065e1a0c292422d845a11747e2422d810a) (ReplayFast.packedGroup 6 0x3e4c1438683194221dc49c833110da096c16b82d525a6102c7cf413d894a04f215cc2f705a50176146805d057101ee026863f00f602ce54880b30ed616521bcc67f0b510d864fb8a91130616521a9c62706c10cbe4fb809d00da0bb48a08ed2824f20f488e929481670d34949809c80f7049c042804d0cfe190431f864300f63ec43078fa680f7013431f8127088e02140268641024e19fc03d80b3010a1294143837905b902ce33f8fb901661b2c92a407b810a013431186430c7e1904093832f00f619fc7da86411f9e1b2c22289391bba097445e8e5c865f19fc7c88f931f423e6c7cb853b094a0a1c1a99251177e11d441c86b70d32436c4fd412780f6013404286410c7e190c09383e9065e3ec479b8fbf050e0bbc29385230a3e3fa416d8957230e10bc6f3432f8c8618fc320812707d219fc19785a90d8e092c7d742dd850e12948bb862105ba20f43869250865f190c31f8641024e0fa41ff832e88d31e3423443ff8cfe129414382ef0a4e16a41c085ff173e198c20c8686865f19fc320863f065e18ec2d443e983ee021c7d3867f022607dc1ff41278cfe3e447c98f97094a0a1c17785270a3e181c09381ed18121fdc29c911d19bd049e28f85230a4e0bb41698d7705d611a44ab83e507d21af433d407b810a0134320863f0c8601ec33881270cfe3e947e58fc11f663f1425282870d9614ec9288bbf0cca20f43d64127810a19fc31f8643024e17bc33b867f0bde18fc2f38fbf1dca3f8c2c0883f109a2f7492884ff1205179e33f85ef0c86129433c86cb1f723b7c2f485e68cf318845ee883d258e3ee42c08ede8bdf190431f86431f4e3f547da8fcf1db61b2c3024127810a02b42f7867f0c7e190c09386779f62183e7d586cb22364b1a093c085015a17bc252867f0c7e19dc7df8fe3024e1b247f482f30662141432a41278c7e189c089860f024d19de05685ef094a19fc33b86cb1f720a1c1bcc38106f119de252862702261884307883d258e378433ac7dd1cc117be33f86410c7e190c3138fa71faa3ed47e786cb022617bc49c467180f6197a2f3c33507031c2c384866486c30b3c1c5407b810a013403d83610c820a9c1c043618cfe19043218fa51f823ecc1b08ed8870319fc2f3817d0c860a8433f863f07023ec47d785898d8e16a21c0c4a51a9e13d417785110b5218ec1438a7d0cce16042a78335182a16b41c085888ccf3b943638ee28bcf19fc32086431f4e3ed476d85e70c0b16045ee45e78cfe190431f817d010d0d862c0854f107e494a09ec13d0a220bba03dc085009a189c03d87dd0c7e190c2f3860506c23e947d9828f1cb6197612e893886c3189c3ee8031015a19fc31f86430cba12942d4863b0cc611e412e813d06c2455436a8fae8cc739943638e668cbb190431f86270716021c1674605809a190c03d86270fba179c3028fa51f66396c31cc5ff04ba0bb402a89388c0b0214026867f02fb110c31f801d0ed6144429089570c0a1af40be933f0b0625ba30ccfc11f6a0e2c23c825d003a14440e245e7809a189c03d87dd0c82190c31180851f2a3e447c98f971caa0a1c252847922aa0d4c449825b0a721adc34c80eb0e3230aa043cfd50d8e3f4a03dc085009a190c320807b0c3219fc31f80870bce18b414784a50c7118ee7df86c71f790a3e1478fca8c73107c292462d9bce1b1c6f245e7810a0134321864100f6186404384430cfe18fc321801d0ed6144429085e712ae05f435e858301d64cfc12d847522063e948aa8fb2810f190431f86431f4e3f047ea8fb51bba0a1c36380871fa63974221801d0ed614842f38957067e1af499f46198cfe21dc31090fd107a447430c84a524a214e4285850f0a22160c55a8fb31672376230cc6410c863e9c0898ddc80f719fc7ca8f911f263e5c6ea8287094a107c03d915e8c270a540a082d68c0f1d34947832905a50da61b482d4843f009c149821e8bdf09741c54305860a02722e4ce670fba3b922ddc20d0fd6222432e830c8b6f231c154428f8d8e3f220ffc9f7069a2a4404e91b5000e34e414781ff037a094a147c28f15961dc40dc404d92ba01322d4c4a519cd155e20e86830a4b0ff43c888390a22315c883850c809b0134292819887730ee44c185ba8a9f129c5b1846285070bb4141404d975a013224cc49307e1113e76c87dd1cb5045e08b8de2878b44bc8a142b184120f1208bc7dd1dc1013602682b1022e113c3048fb2889f0214341922b089e3f1c10484991f921b241439146893316a4227c0850c56113c24c8fb2889f18ac427838d1f81057e1178557060e1bac4f54117889e0134158922b010a153c08b815f0c66126208bc0850b5216dc3648fe51fa6045c7de45b78cfe0c4c5d782d9066221dc8979143219e3eea2d4c4f50ed600743198313060e1bb439791270c1a171434f80ae82bf057c04e444f809a0ac4915844f0c561262227c085089e162e34184d8889f18ac42791af09ea02142c584d9089e1b241c68fd2889f18ac427811321aa21e486d90c125060e345ee8b1f0c4203147e98ddd1db6144c41b8b17083211d423c8e5d089e4bf22c5c62b0e821dac17986f5068a08b22b5c5110a2600747de42b1809a021415885251f8a3e6c7ef854f1f9e15ac1488fb88ad7045c7ef4567803a26e4895454f87a2049411745419f720a447ef4525809a)) (q (ReplayFast.packedGroup 6 0xafc13281b8830f192433f834d13ee027403392931cae0b3c3b582e081bb045c042804d00f6023c54882d9013a0bb44a680dc822f01ec04781171f5a05ce1a68b94822f01ec042804d011e045c26f830e822f191408b83611f8d045e08b84d30cb2007208bc67f13ee019c1678e6281bb3e744fb809d152201b406e8f9702e63e544c1897d07620eec15f81f9054903764fb80671caa01b476980031522027432286491f423e4433f832f09521fdc3f7911d10da117c45d840b08ea3e5493b8f9e81ab00b409085510b06142c66a8511094248f464c408f89be023c0c3807b009a188c042811703e2035406e818d043a0a3c140862d00260b9624283dc850312941fb86230062108c3cf82ef113e096c12e851f08ea198c402845109de1a6210ec0dd0d0609ec43b862121aa21b441e911d21b60874140825d1a490a0631186270502004c1ee91690a22172417287dd1c7e48a473242e59d7a48a477142818c4637946f38dbf1b4e0b6c00b837a843b1a0c13d86271f4a2e545dc833105b21f3c39f8374831b08241a9818d051e199c1e4825d124e198a0c6c2090d06156a06ec6231f7e3ecc7de863b1e560b6c33f8877101e44bc288830d07ba004c6ec40d58c4607c406e8281067e035417281f70462110c6ed8021043a06341e2c25d060601520c6cddb07760fdc72d800f01fa0bbc02d85e3031a09cc22480a681ab108c252889f0f3e11d406a4375889e376a1a9c683094e153c142858324ea103a19fc3f7061f078432542818c4607c406e868305010b967d283b91bad0a061fb84a50c9633548da85830cad09ee21186a681bb188c7d9852708ca4994009853901ba37620f8cfe71f8e3eec3418f3303ee3f94269884b10ee20f488e912f07ce398c00b892722d23b8208bc08f00f6021408b827b050207c2170cfb10d8e3eba0f8c41d1f7e3ef431d867f109627c4252883d0a2207c213dcfbb09a61a0c2d44117830e023c03d804d0c46021408b841d04f50a06252855684f7110c3b5801d0a22252c29086f505b20a0412d80af01d613ac0e1c21b0376256c05841178c463f9c7dd8683061e1dac00e85111296148437a82d905c2071473181171f5a46d4938827b25e602bc2cb833e822f189c4cb81c3022d0716341825d08f207120e1c683094e160441f83350e161002047c18700f6013404786470c8a3e9c7da84fd1fa1023e0c3807b009a189c3118085011e3f547da8fd10d06070c7d391b524e20b947e08f2f03ee021c7e982db101e1cfc28887a91cb90b967e88fb50d063f5417280871fa626fc7928877059e44743cc8563071616dc48142e59f6a1a0c1eb8fd10ed60f8497987590c32160c19883a883873f447da86830c4e08240e18fc103ee021c265811315920e2a0e1cfd11f6a1a0c31386230386021c265811306a5070e7da868307ae3f443b5801d07c2252c30c86f5050a0b640b4c3c5019d023e0c3807b009a188c04286490cfe023c7d18fb11f5a070c7d28f2903ee3ebc36382db101e1cfc28887a902d1070e7d68fb103863ebc363912510ee0b3c86d8c571166158c72b8dd713ca3b54254828912060aa435a858306e9070e7d6830f0ed600741f0894b1bae1bd422288670512015476a825d13ca395a047c085009a19fc0c3807b0c46070c1728473051e18ec26986230962023c12e862d0cc6496c157851f092619ba269cfe70d8e3f92239c47309a614ac1f48fb28a57149c92d44d389a6023c0fb8dda89a707dc7d944739f8e3eec293846524b6005c6f180df1cc50b96042807b030e070c33f82e50d9a1b1c31d8fe7050e12c4104825d1cce0d1c31689e5082a3b921a3c6a90da21b5440b42e5810a013403d8187038619fc311834705ca18ec7f284b10412097433189e50cce105648d867d05b20f161e287ee85cb188c20a8209058f188c3b5801d0a22252c37a82d910ce485416b8475068a02bc99f82c705c910567dd83e9850e11121a3c3470c7618b47f2808f850e081c3c787ef222e44bc1988ac5011d0d1e33f83471bb2378c258825b04ba00740578da70a420cfc2a485970a1d0d1e1a383e18ed60074288894b09a6444a1a3c2071f7634a43f7876b003a44bc4a584d3011d070e33f81c3068e044c43b912f03ee047420a41c38cfe070a1a3cfb31f8e082408984cb1592376c76c89e51cb5070e167811321aa21e486d90c1071e070c6f1430f90ee44bc3b5801d0a22252c58b86f508ea0b6459f80ae830f01ec7ce804d010a061c7c886490c8e46d47cb8fa124e2129418786170ca637541a383b91f290d1e252801d0a22307a187cf930d0621dc66a886d0b06143497987570a224b647cf4187810a3e4c03d8f9d009a188c1f48f97030e11cc2fc84a505de106420e8dd51f2a004c29383f108ea14ac3394187810a013403d83e91f2e3e747d0830f0c2e194c6ea83b900f63e74042804d07d23e5c7d0830f0ca6375430b8f930c4e3e5420e801d0a22155c1f0889b094e20b429c8ed318ae061a187cf930d06189c43b862110f22f7487e883d068e16046ea8ed30fba39541878f950a8612163c6842f088f147c4ab430f88f20c3a1f4cf9d1f26188c322828707d2185c3298dd5088b008c341876b003a252c29086f510ce0b5c1988345049249c440392f3223a160c242821b156a10d41ffc4a108210fa67ce86451f42) (q (ReplayFast.packedGroup 6 0x81c20f87d7017f1fac3fb80be83e724dc084827280a7207c11a8053021a09140848635067e3b2a029c06107ee07cc029810d08b20902029c1f30c6a07cc029838904ca0434084915d068e3e1a0f9c38900a608d403083df1d3608240868e99179614e40f943df84ca04247b743b7821239121c4c3890c6a0e24086810922ba0d1c7b04389846a242a029c235021a014c1978389076e18bc19f8e3b01be36f21dbce350a52036a122c1091d89014e0868061071209141db862f0fa2014c120c109067e3932029c053067e09021dbc23502120edc72343c985b2461a1dbc0531b8d0e2e2568c050db909161c4810d046a01840848f5b0c5e0cfc703820704890e261c58389046a042431c8e46871708d40848f5b0713121c432435d979629d429c8511154509161228e8c84e70e247b042418716381a11ac81f021a09cc1db835d1082090411a8f1e84830a1427e8eb104ba09021aec061021a09cc1db83c90b3e143c28681090a7214449ac835d050a3b321aec59f0a1e15342cf850f0a72143428893590ade393c12e835d094214d44e7435d98121004176883506ba0b4a1e4c1091d960a147c3820904ca10740678eb50fde159c43592b11d650ede139810d00c205344888bcb14ea14e4288935918c909ce0548272874b254c1d2923484830c4c5d782d9066207248ac824084e709cc1c7c59f179629d43bf83d724e21d5c2e392f321fd09ce0848273021a0e221c5c285095a1a04442858105b220fc44a8bdd061e100435a87071d690e2631c8e4c865f04247614273821a04241eb827312220aae2cf8bcb14ea1dfc93887570ede43fa139cf610b3e2f2c2a6925c80c30434030409392ea190404941498046151c0a483948127020c25c8d3503c2024c08585e0812711d4014910b012616fc13f85470822106433683df05da1e4c41542618d9241d20e8c681250506061438681228d04fe09f801c80bf358402f41798ed60baa06cc6cb127102d605a86231a86005c24483bf03a21c4205ac0690c46350c8b083bf02f20e22030c061065e0e3c32080b500de01a403a82ab024502d606c881f0302082405a8d3504e502d615580b504c10dee1c5918684c34be4243801a816b21542cd8261097200a40f080b5037610e42a3841085570824139c2350cfa04243f7912f1c9a32547b042359e0a0c640b241818c82048e0848f8681b3188c320881f01b2123c237840503c2207c69a82a104120aac2f48083046a2b1c0848dcd08523db206cc6410c8a42ac836848f16ba09cc85486c706f6020c71440b5804612e421a84ed0b9e060406c8123034a02d402f438f865e0d4a1c5c2d911090dee3408287246109ce3b580af267e09cc511432f865e01821a3c623067d0cbe2cf850f0a1a15bc3bf862312860cbc31f92710eae171c9798537067f167c287850d0ade0edc001848709ba1552197c1e1126e120c325406180c24572041c0230945018631580610106425419f83d3050e1a0419784b11e26097475187dd024a2eb470d9097068e41e2041d15d0106207c488408392ea0f4c143868101063c7c258831900d21cac09285df1b7a3c847858347868e48c2041c681010605a616c891a81070a1c187808300d21cac8c381691c51020e0418eb0861f1a04187408384ca020a1a0c6811d620c3e12e83410391018619b915d104a24cc49b80611e02417c1878e8a86eb120c83140618d02018478a8e3704ba12c2030c681110a0b64030845886c3007c251435382123dda19fc81f20b90cbe10482850bda033c75187f70fe62d740b590db094202f40ad918a861f0994147c1091eb9099612e8614843b04247bc41998412108c2558ae50f9106362528d2080f70634047807b009a02140cc8265043a042c14786471e510a3e3658f36843b0634042804d00f6023c0cc8265043a0fdc0f0864b061e042c147430f869a0274391875f0b06140c166428f894a3ccc1048f2b050e2da420787f709fe0a0688e8ab484cb188c7cd82651f56191c7f1828102e63ee2140c6c71fc208c4181805504b603ac16082cb259109967ef854105623f1410484a50c3e0a1c25880db0666096c73086b709361a620ccc18d009a066436584570c8a08020ccc08f009a3f3c0cc8645011e01ec7cd818d1fc61b1c7f08fdf04120bcc198834d222e3ee20cccfab0c923f3a0c6c265011e06341a68b9503310636042867f043a0214026807b011e0994140818d0c4e0a3c3238fa71f4609ec6eb8baf06260cc416c87cf0e7e3b543ee8e56851f0874042804d00f6023c140818d0c4e192c187832f08ae02140268627011e0a0410e807b031a192c187832f10f243849638877225e435486d8627051e2e52197cfcf04f62e545dc833105b21f3c39f8252861f21e48708fb51f724b1c7df428f97720cc416c82a90e7e0c341c5417f893605fa140c265009a1924047819884cb023c03d8085043a0634148818d071e1a0c2c58fb884a7378433a8ede843b023c32f418da3f63f7a0c3c27f2591045e13f80dd977243bc964408f810a013403d808f022e03740c3834d13ee0274548831d031a191c3918fa50eb2260c0f8c36d05d5063604e8a91063a0d34949836d031a46d40fc84bd037106361b08fa4830f061c32386451f4e107433f84a510ba284c72b4187830e192c1a6809d152246d40fc82f504a6) (ReplayFast.packedGroup 6 0x33c0848f5f050a05346a783f703c20a9c150840b095a221429c8a7d0a16056c2468b52819f033c09a8093029f2a4426f85510a1619642ca4135819e04d4548809d05b20bb44a6821c819f04d40a7801f0126033c0a68d4f024245b42c182ed2282055e8cf8902819f04247c08f5f0d02033a0a7c109003e04d40a78f791eba1a0c0674135821204d4049845d0c7e02ca09ac01f012602ac09a8f5d095203620a7c1091ee904d608480ab1ee903a625289a103e502b688e81f281470a040564093821a028c0748093003e043407084a7021203643048f6081df08243f587f701dd03a6049801f021a0384074834d05aa027418e801f029a0bcc0f89292823f056c0a78a2e81d3129c48880d9850a1a0c178816b223a02f40ae846281a318d41f64093821a024c05140cf850a033a049c01f0126043406880d9029a284c07089110d060a1408480e9023e033e10480ce823f0a14854822f21561b1c1c383bc81d30bcc19884cd1f0d03860848f7e81b3423c84a8209142641743418414819f246c06782d923090346041804e815b1a0c17840a382123b2a04dc1e1040e1392049c04f021204347268109021a3b2c084810d01063e1c13282911ec1020e1e889aa80d314542898f8280c305342c1816102ba055c3af875d1a06063c4f4404f821a0d4a00fc01f126e018400f804f05f601cc769801f05f601cc02780831f2e013c00f82fb2602167c287853908150186027806102123afa030c01f0b3e01a4287853908160182034c0690107250c00f4069809e042479f4061803e013c412805382123cea00fc04f003e0d1c0948f9a809f018404d8061126e0184029801f00d23f1440f8fb9009e028c730404f81b6081c0278de080d3014c00f806100de02b41e9881f1f7218e473086ab1f9e08d4129406180c224cc0308053003e01a40948ede80d301a409485df1f8901a6094809301063f3c034868101a20e9406c8fde81071a04142808312360f246f0409382520382030c12900c2014c00f809301d2167c08f8ed91c6242ec75e8ee305b60c3a08fc59f08aa0a1409a8e5b0a1e143417d84870a7211fc2b780031076273c1b784a1046e047c20741358b3e097413281350a1e14e41c541358b3e0484287850d05f63f047e885450a9a000c317855481d3398476f8fc504ba0a141328fdf01d21f447e78fe30bfe0e2c25686810e1a160492f409380c2014c00f80e10b3e143c28682fb089e15142a680030c6a1552030c12900a6007c0b2806107ee0f5c09a809282cb01841fb83d700a6007c07081358b3e143c286854d0aa6167c05384c70be23452070c81f1f7101860948053003e018422a80930b3e0bec090883b08ae3b6a049c0931dbd029e5e589cf0a8a153429a409388ae3982030c169103e250c7dc401f82520f9c915801f00c213d41be4061803e0f9c053806108fa01a41e987dd021608d46df4061803e029c03083e702163cb40498f2e81b3096c1c440d1a2e245d45b440a787ce007c202810b1d7a01a42478b5d08e21284340828703a20e9448d816b04b602ec0708135014d007e094801f07ce48aa00fc20107ce059400f80d9009e11141f3810b01be36fa04dc5a522f201bc1e9809b069e03448ef4241a3020a0c8f940d981b20806901801f0b4a01bc0cf816e81b30f9c06c8165821638fa06cc01f07ce0594222847d00de036408582411e65036612e83d30c9a042c06c8f3723ce0d5a0b2c01f07ce111412e820102160594799420187be0802205c4ad21a2074200fc129003e042c1f38e3e803f04a408583e7003e08f4228401f82160f9c00f840b08e63af200fc10b07ce3af41f3801f08921f4426c825d0216116479b4449903e04a4224825d0216007c1f3845f08e63b64770841d041244fc2b38ee288e70994799445f889209741f383d308be18ac1ab80d91dc9117e22b844888b314ec1c544498252102e1f384d8803f007c094c0730251007e00f83e708161114224810b1c7e099408580e91e651126718825d02ca03a4770444587ce1012205ce5d1db605a412e82651fa21f4406c8fd482d3207c7da401f87ce007c0b4840b00e63b6472d8445089d102e20581291db2396c222c4491bb5102e094844e82d30f9c222807302d2102a222c3e7088a04a40b4c1691c62037c6db4169850a115c6d3868102d2461a22bc25d0d020e92224c25d040e264a222c3e7088a04a62d283d3013647cc1a7800d025205d2222c457103e39646ec820701c619f414687f7146a03142b588e6803f0f9c00f840b00e6111430f8458888b01cc224440b80e6101200fc01f07ce0f4c205800d0c3e111404d845982163af471f825d0749113e40f8fb288170f9c1e9800d089e102a22bc81f1dad114640f8f2a889f026c224c10b0cba38fa222c3e70817026c202c81f09b10f9e27a8346877f1b241df43e18a2200742c743df8c8225d21edc20b0301074640387f703a10efe143917701da32821c3c0ed21b90d1e0298d8885e31fdc403928280c301a4030846f2332166c178406180d212ec1c382f108e1014e029893300c204341a3810906fa3db21a3c34700d208d21c4c62b2196123c5ae86990b361af4263434786c224cc26a40a380d212241df8711131e031c0514053903e014a0f9c8070fee0a1c92690be80a7014c08681f2848346fc1ed87ea846b))))) (q (q (q (ReplayFast.packedGroup 6 0xe1c853422d8746022400f906700ba1b2c3408181045a1872172c01f05ca0ef41f39050877b007c1de43e781de20f491784f90ab90b96044801f05c9037e06f83df898a01721e5c6cb0793435443b90db225e13821dec25d021a4bbc1d7d19300f5037e08580de874b144428b801d21050e8e044801f040e388a1c4c5830b0e4a9403d40df81be007c1c3d0b9070105f623c817d0712031427d435382be3d7206fc35301be022402e83a3017e1a0c1c3918105b20ebc04c89e51b9e0e946e943af9ef23df41d2d1430d961f8a05fc0bf1b890e8e02e801f00f2043404c807a81bf037c1a9c01f040f09041c040df80ba007c086807b00d60d4c06f41518d6611d40a84149894a081a044c0890f5e05221cbc287094a103a1cac6830502129428191e0871b249c04c42b788ea0ada1b7c53905da29620a4c05d011201ac8c091f3069e0c740cf91ed06d60524175435380f20262140c4a5050e3022132c3312191081e43c8cd521c2140420041618b8a14ba081c10b1ed5037e0818e4a817f3d744f28e4481330d3c8c0806b033e35fc1b591ec8113017426280bf0112026400f807b00ba037c09380df0212137c33f82ef1ece149c2c48f6481bf04247af89270719033e0b28dca817f022404c801f01560e1c03d805d02120dbc49381651c92037c6e440ad8d8e3df204cc089070e007c03d805d0132042405f867f015a3d8408484a503e644742318161222e081c6e640ad90ca3d8423a80ad1ad102fe83289270c723aaa04cc387003e01ec08480831eed022602e84c5017e0264044801f00f6042406781271eb505f640387eb0a3902fe02e84c5003e01ec05f80990112017414081270cfe05f420f835304c90a060848281024f1a0c252812703e50a061ea82810cfe04f42d442818fba391205fc0990112007c03d8109072a02fc1bd8dca817f38141408207017d0e5600f807b00ba026408483d50fba3d7c1c6c6391c95026602e84c5013109ce41e915e813302641c3801f00f62444084827285bb13447c5427386f63732116c205075d026600f807b00ba0e1c04480e102123d8404c822d0c7e0e32116c6831f123e2c36382dc81330bcc1a28273110a08b43ee40898106022404c805d072a13141cb8e0f06f6413a1cbc3a30cfe0e941bd8e1d09be18ac6e483971c3d0e967019061046e137c83143a38cfe0d4a1cac01f009e01ea044c0830111058e3ab81630eb902261ca801f00f60e1c02e907901121314827408980ba0f543ee8e9504ba193436e880710023da43d8912f23ba022483d844b08ea110c00e876b0a421a5435e8956872b01742628083003e01ec04c8387072a01721cbc51b05b61b1c58b89390b4211d497243958212013c1ea87dd1c920dbc0e2c1c5251a0e2204cc05d098a007c1c38099072a020c70c837b850e0dea04cc05d098a0e1c00f8395003e0e1c02e839713ca18e404c4397803e01741c3908f07aa1f7431c8ea0872b4194055905a87170f3c85843898d061184422884d225e1e642704387803e0e06086807a86fb13147af435187ee12b415082a711d9040e6e581031ee902660558eaa80e30d4403883d50b46026495d436f9eba02ac7b0412b815e03ac23a86b71125026604c812a868f071c8c181e686831ebc836918105b20d040328103048238a202ec05d068d0d5e0858f62868f007c03d834f175e007c03d91f323020cbe18e886703e31dac0f842e582163e0215bd1010f090a4635b8b58850b35f40ba4283894e0cd20a4c76b02920e8c9494149845a1dac1cb8758825704ac0064113a576168c411918123e60d3c29f831d03e102ce36583bc812712a487d405d803e024c02e81490166044c14182450212081c7668ec50846066414884df0a722aa4768926509ae3b3a122c41f02fb129433f85248227024c26f8285016601740be81091d9e3b44363867f022505f60be828502920174049810904963b120bec28502920174049801f09be04240be4165802618d417240b3829a007c04983d500ba052405981091b6a3b340778291107a04d47628cc302ca01da09ac55d257e48ba059c14900ba024c00f8285029a137c0848db502fa3b14059813482fb3b440be8ecf0d8e02cc55485a882fb11740598d8f02f9052602e809302920d5c0a68031029f00b409085510b2e142c1ca812f16ee0ecc348414980ba05240848db48293024c02e8149023a0d5a0a4c05d048a0a1402e8093068e0524197814f06ad05260a682b706ae04842a88597029230aa15bc357056e18cc1f4435782123b1a1a3c28500ba024c0f08357068e2a4404e831d06de0bac1d883bb054a0afa1b7c3d5074602ca1abc36f0d060f540558ec71e2e18ac16d83571e320a1c36390dd0b420cc43b0929305ad0dbe341835382fa11721a3c0ab1e010a1602e801f050704247644281883e2042132c67f1c16137c2c48e0c84a727dc548834d013a219c0338155831e055211bc6c7022508d616982d705b20cc40e39159049108be34182488403373c1488dc482d33d6c08e8f5c823f047c1e5405d80ba05a40494155823e27b40aa8a8e83a304247c0416989be02ca0b2c78d093610bc2ee8956826b219452b801308820f546618957092601da067c1091ed5017604984df019e04d425380d90212129c7b3828d0cfe16a402e83810e0e302209ac01f0126) (ReplayFast.packedGroup 6 0x13bc27492da84830f0414f423784361dfa11ac1091e7108ce0848f4a845b0b6c2d0421da1fe1dbc0b14209844a45aa103c109010904765c28f5081e7047407942039c620d846db420182123d62079c94301e507fe08981ef811e06ce0848f4081e706dc24180f3036507a670286c320cd079e016842a80bb3bdc02e8eec825b04b416b40f381561dac079886706bd077e0ee936503bd06ce2a8802d0a1630ac68a85770bb610420ccd1750709061617a82fd026a16440dc417f9f4a05f60848f4c82db0f7416c839c82d7168c95d834f23e634f43af4169851232820a7c2891201048633f80d4823b154408e92bb029d03ce2a8812122da4aec68180f30eb1059600b817e82bf0c140ff4157859216ca0a3c1ef04cd050614a8140827731d42f54135a36a0e4207cc63325cd02d600b80b481ef121c56c40e98c8e080a06fc64903d1036e0028254807f06fc01f40d789c60612059c3cf262d024e324895c80d7024c014868307a20184326803f003e035c03d806b230247cc1a791df133e0bb41c4815f033e0bfc5e191ed0b260dac0c88a95037203dc2eb84a1156a335442386cb218222d46fb409380c2024c0598061007e007c1c087af07d5035e0868060819f1ebc1c040b3807e007c059810d00f647cc1768283164d02ce341803f003e3bac086807b217247cc80782ed0165024e030803f003e033c049867f094a1314086807b058a0e347fa40cf80c2035c341803f003e0e2406784a501d20b3403d853b058a42e41c6900a819f007c1c48683007e39bc06f80ce81af249c341803f003e0e2406b84a501d20b3403d853b058a42e480540d7807e042c79f40cfa0064d5c28a8f3e814713147354093898a3fda03fd1210f09018601f801f019e3bbc03f8ffb13ee02743d7834d00ce0bb403d914100c2055a03fc4a9051a19fc01f801f05e20364051816b223a01ec2c180bb017a024c8f9834f03260bb40ba861b00ca01fa067c0cf007e13147fd828701b6007c07c8df113ca3d0c04c80d681f30f5c01f83e10d51033e01f80cf200903c62f180c3082101fe03f8e7281df0bb419a40db807e403406d9005083a12941fe88391166315c86d883521fa1a9c33f8d1118161e4423b84790a2239cc509801d1ff6406c1438ab50d8e106c12485ab0d69036e01f801f01b63fec3d780be81b700fc806801f019e3bbc25380d900f6464c14140cf807e007c1c680bf9b1201ea04dc67f26ad022600e906e807f007c04d811300f6017405f80db0ab200fc0848089019e017407789270d06007c089807b01b6042426f8e5302ca36940cc82370a72499472840ef803e044c03d80db0212156426f83d500ba391c7b987dd1b8e066413d84230e161bfc12640cf81f23daa044c5590412097407892ef0d060bb416982d90d42033c7b5403f817e026c06d801f0226137c02e802500f61314044810901de20f409a87ab1eb63d9c0fb8f65007e0594100403f8412066421187c30a7204ec01f40db81b6049c044801f028d036e089805d098a0224632409b817e026c06d40f184ba0d541e440d7821201ea04dc0d70cfe129404d820901e20a1c5b4839703020ccc3fb87f30f0e1ae441e911d21b622cc1fe8d69156a092435a84210b5a17441988707175e365c29e40f181360ac402e84c501ae007c829838d122201ea04dc67f00ba131406b808920da06cc06b808900ba131483680f11d620a1c252801f040a026c97e84191f0e2e7c08483ae81e3035c044805d098a41b433f825d0bfe0bb402a83c881b7035c044801f213e082402e84c520ca1a040d940bf803e02fc03d8113003e02fc03d80d70112036c143918123e60b6417680f104120d1a078c3412129036e02e801f017e01ec06b80f107a2017403580d7098a46041a7819f178609040b685931252381a05fc17d0cfe036c10481b3017d048e090858d0aa212d422340bf8246036c0be814d01ae022402e801f03ce042426283d5041219fc1b98353066e15442c1858d0b2e47347b3851102d202fc7228237124e3d941638f5a82d319fc9ab81691eb637140fb82371ec9079e262828e8247036c104817d0cfe048c0d9c287046a0bb410381e68247017406b84c5122103c6262905c81b705f4044805d098a06cc091821d0112017406d81090459036e090858d0b06154402e8029050e02240f081c504ba03c425084110b5e255c2168435084e036a116c3d51c9e1f741bd8dce8247022406b8122836704247b1417d82fa035c00f805d036601ec8c08113045a0b6418784c520c908b606b805d003e0904089908f1d56279471041b3841213cc0d942078fde44bc88b8c5b038d06ce084837c82fb035c00f8089213e051e08981d1011d03e64938e4a81af0f7c06b805d01bf007c086838d00f5035e06f814702fa035c00f81b281af007c02e8089021a01ec8f9824101ae0bb41ca8e0881af00941fb806b230247cc1a7899f033e0b6417682ff178647b43cb85930b3a0dac1028a950372136c8fe80f925fa0eb406b84be82fb007c0be81b3821a01ec8c081b323e505f60a38089003e05f482a83870d060f2c846417d811205f41ab414781be0b94116801f028e0f9c1038e10828f03bc41e808900ba007c1f38e970fba051c1c39084828f078429d92a308021064250829925fa051c6b28232845b022400f8ead045a)) (q (ReplayFast.packedGroup 6 0x7fc22a807f054e129405f80530226023c6a78127027a0a84773828914fa08760ae815b075104f60898d4f09be12944ae828319f6190c77485391de21074927883918ae04f455a41578c86117203fc1ff094a115405f805300fe055c089808f024e08d20abc4df06060b5c6bb8331236a0884964827f22f604f62c181a880ff02fc14081ff00a6049c03f82451bd101fe26f84a50d020fdc4ae8643027a09146fb83031aee257432181130b820bbc03f8443046211d40ab82ac827b129409e85571ce904f62528479027a19ca0d4c50f0a1a06a410e428183fe02fc029845502264a24047424b804e27e20ffc0bf03fe02fc14083c31a9e137c2cf8a751796092c0b1830317724c6437883a085070c0c67d82d70a720cda140c937017d093629c855e8497007c2cf8bcb0efe3b9c29c927124fe116a0f7c02b06060f0c6a78cfb263204c40a6c545029502fe0a6824d029a3fec3408053200a02fc0f78455238a3fbc143824b1dde0d443f88e7316c622ea125c4a5050620e43f9925106de42da0f7c14d025240420c6c583031905361f5814d08aa0e040a6828108aa0c3a0a6c255029a0faa0d9c4750d31053602980bf24c604340d98681060631cc0948f9d083a07ba05fc2a9029a115405f824b029a471417282811be10b9617291c5094a107c8af889f107211e43db90db18ae0a0473983351ddd0b96252819f050620e43f9925122be14e46f490f714b10a0e62b8ab50b064a92125c05312d905360a682c683df17dc30e8fa0829b04a4141405385ca05340f78ffb0496014c047424b829a07bc0898ffa83df0fac0a6c14d05ca0ccc04781ef024e08d40a6824b068f0ee41e78bb9060635dc17583b307822f9406082a283df0534172833303dd0cde198845a849705341728333011e07bc093824b04690bbe18182d706622ee46fa82eb0d8e0f940c3c18721b9092e177824b177200ac1818bb705ae35dc09b833105d614e41f29251259220e413f90db045d03b62528ab5108e430432a80ed216d0cce089814c85e3152c0dd4123a1b6315c091414d85ca0ccc19b8d8900f60bc47f784a5029a0e348f980ef1ddd0d0632191ae866f471405f433385e20b9419983810503042c140433580ca048a140cf39050242e47a442818a76464c140433385ca0c3e086830ba38a01ea0cfc303033e296498c935e85e30b94178901085fb468405d42f184aa0b9609482c5058f0934086922a858b18d419f422b841608aa158c51f01610aa61f58ffa853f3cfc085900c853304247cb428384aa4042133c06f21e109260298f92836706cc124825582163d020dbc10b1e8906ce0db81b30226007c80841b3849206cc042424d9b123e6a124c01f036d07460008007156e27342038a7a836f3fb40a883c3231e3fba0a8c2351f21048e48184a905124bdc154412182163d42079c3d10c8a1eea078c6731166054206ac25d038102ae340902480c3018401f9018814703cc26280f30aa2142c09185110b0a250c05580290bca06dc05181210492093401f825501e2074434080d483a3429c71385fb0d51035607985510156250c2858511036e028c01485e525761614091812104920934042803f04aa03c413380d503a1099e85284cf1c49095680b901304aa4052126c5511286092405180ab036e03cc01485e50b0a142c2888123024240fc82190410d8e1a044df80c50ac237ec4f280f11d020f247f6424981e6154401485e50156250c2c2850b0a22048c0db80a3024241a4833902520d6102401f8e0501e23fe2090d085205a420c840825520a10356143824c814706dc079802907a2092405190eb01e2048434182670aa2142c288850f0b0602ac07980290bca4d5c14180d50d8e3ae42678db285073adc2678db084cf03cc2a8850b0a22143c2c18585005217949ab80d504ce3a1a090c67f036e028c07985510a16092401483d121d6144428785830bca4d5c06a8e930d8e3a42051c249036e028c0908283015600fc341855101e6142c09185110a1e160c01485e5185615d42bb80d5026e104417684a1156a211c86082990d8e407c3618df6853340741c28df4850702ac01f85510a161444287858301e600a42f289e50d064d5c73a8e77050e39e4126c80f0d8e0932090c6830aa203cc28585110b0a02ac01485e50242035414186c7209a3fcc6ff911305b63d62141c9430aa24aec047858502123d5a090c0f30aa2142c2c286830a22143c2c180290bca279409080d526ae099e3638e8882433fc40e28e86814709240db85510a16144405580f300521794090803f1ffa40047ff867f0d8e10241678deb13ca028a090c249036e15442c280f30052179481590290d8e0482124c1b701e6154428581230a22143c2c18585015600a42f282490506099c34180f1185616bc2ba8411026e12841768ab5108e315c8608299224a423445a8e16853338541c2908a84cf154407980290bca142c09181b70a1e160c82c90570cfe099a141c55101e600a42f285850a16048c0db850f0b0640d481990210d02099e3638c2b19aa16bc1ff4249849200fc80390091fea402c12ac7350d020a1c36387c1049b316c65042499fd640d4819902120621a0440782db1e9903c607985510a16048c01483d100220034615843901e106de0db85510a1e1634285852112ae03cc014830b0822) (q (ReplayFast.packedGroup 6 0x17dc03880d5027504de16b833102d1045e86e8b1f022d01d614f8303005601d499380ef04d207ea08fc23d051901c6038811f012610dc5ca8bb906620b640b488b904e6020412d876b25423aa208fc6cb239605a2038c81f025204340498fb4802701c4009811f1e160c0c0c3809d20a5047e009811f021a471476c411f80e2004c0b991c5021a061c7d940d9a1461b1c85040b59d6a1b1c759401380e2036405a86610282088c0b98f05023e088c0b98013079e0c0c8a991c5177246d46bb807704420594964813705d5047e79185df1c761a0408f8453079105060b98187238a15a205ac0d900e205cc05a83cf0c6a0d0468e81411b7a3c6c7828f1f1e46129413d879f0d8e0c640b28f2082830f3c1a086351a3a05040c3c681051212b45ca83310c150506703907120ca41b4256827b08461e7c363889f04b61ecc83740b582e602d2077c30300560504193825081b30364038830f04460fdc0c540d9861e03bc05ac0b50c8618bc8ae40b592ba188c05a91b503a2121c0db8b9506062ee406c875303f611b412f91b30d3103be40f80ee80e301c404985f71e263c64365817304c23c0209dc12911a5043e324839a81b300ac1da8437090e03642598b6708de11b408787950006453c2b88cfa81e317dc84c40ef853e0e0206ac28d019f00bc324829f047e093c25b839906064c64309407180e203bc049907720f2033c827811920f61b2406a40ef812603bc078813b0232423a09dc95d0c8e04648e581690d96424a078c09301de1a0409d9097211e0a242548bad0c6a191c84c86c7038203c4892413b8d0225743238273030d03be187817320b903561bb830a80e306b40de83d3038e01c497a876b024a191c0db907920fa0a2436591cb21b901c60e381bd025201c40498fc1021a41e2038cbad00e2177c32380ef212e426475186c701a903be5d68647090e18d4038827301de2f7412d8b1f0d320374160813a81df09cc07741c78252207c0498430837b1a040de41b7842612cc0db41bd8252207c0de857320a506f60388430832b167c0d441238f6e048a064c6810191062e217801314f6273424381b7023e4d343b791c882b7096c10f41498cfe052209fc603098d037e14484ad08b610040ad91a281af29d41268bca811314440444071805e19240ca80710c6a037c243818b0006210c13b80d6823318cc25482890256096c08c8d93100611d4446829125b504de1e082a2823f10bc3b581b681d7121c90140d781ae105a069c50f049a143205cc41f2576093493d405f812604f40e380d320ba009c4fc825501d641c4837906d0d8e02e4832827b00be381a069c1c7023e009c4fc825501a61a0409f40d3837a02e40e3811f00be03ac12a802713f2034c84490a3215642b4716841d094a08ec13d40d384aa03ac01391b501a62e541818bb906620cec16c82eb00d60c9c964813704fe14e425586111c5506f60e3811f017206f402fd1b5172a2ee419d805e837b03ac0de8c2f004e27e475a868104ba091a0dec25501d6009c61780d3236a2e541818bb906620cec16c82eb00d606f419392c90fca1f9c09b827f21c2436c29c9223045e3882069d09f21521a0c069413fa132425c069c6c7030d02e69028255236a02e45ca8bb90676017c5ca833b17720f4c1a0801b05d601ac5ae931901a64b2205cc3d3068201bc09f848715d602e40db87710ea60b5c16a82f505d5091e61783cf236a2e541818bb906620cec16c80c1048e200489781bc84e71b2c364909c84c31a040c341a78d960982064c67f20a1017e181802713f2146411081b903f60c9c98c8137034e032402f41c7861e071c133c12908d5071e02981c7061d0956075802713f246d41188633003a1dac1dd894b0dea219c28c806b0559071e13982670d0204a45ca8bb906620b6401389f904aa071a133c68104cd09ce037802713f200743b5813f159e14bc96291270af6219c09b42678d96061e5ee8b1f172a2ee419882d9030d0956364810d1fd103ae01389f90c8603ac0c282b2838f2f7458f8187838e08140c3423b84e616ea10fc01d015e144415b41498292140c28282cc80d3144400e8069074a3daa0dec1c904ba3ac41868dac836f03dc2be821282a304247f0411f823e4032077c877225e1032075c643043d036631a837080c318dc13a869880a7014c03080a31e7e044c14c406b864a08ec0de82eb059603aa030c0610f5e0b1a030c26707a20544035901105023fbc4d5806080d70544154806b04aa0fac59384a901b201ec07791f280d70fac1338151055209540358083036d0aa6140918e8187030c1c541518252007c1408150853f0d2c5ca428d8c920c0c3df9347259d0a06049826780a60a7a124c5152231049e88e846081bf0e7c57580df031501c61cf924680cf13141d883bb057e0db4152830510cd014e08f8053098a207c09389f700ce0fdc153809d00e2023c6a78a91069a055626f815510cd08d65dc830305ae47d46bb8d5519f64c64992854505d60ee40a541ff883e07f623c889e831f0f54133411f80a60fdc0fe84c513ee02743d7881f054e049c777806700f60bb402987af069a0c0c1838fef25260a340c7811e83fb014c40f80ce827b1f1c14b8c3d03fa4b24192935a824f12942568eec817f001c4fc4053817e014c089824880ff107c40e405387ee) (ReplayFast.packedGroup 6 0x27400180d70f7601140a3872481af18c4069c9f7069a027418a80030e4a0b44022407d80fa02b6954801102ca18dc01e82df037209d4104408782ca030203ec00701464aa40b9807d010e39647da8f2b1f66376420f80ad1f7a0eac08f81fd010902b620f86cd227a20ac87091d30a722f2c61580850b5e1c642ba84791396044451b408780fa028c147807d000e021c48584f1083e0edc0848f65075607f408f8f5e810f01f4003890b09e2107c1db810901a619fc06b8f5e80fb028c05680ed010e3f4c1d5929d05ce047c17682d5010a0cc4143807c810f028c0038e5d01463f04797851b0d9a1a0426f808703522c5c2cf8479010903b605684df0352160c2cf80ed010902b6051815d036e05740d680a30d9a06d408480ad1ef2049c26f8f7c824f082c21480a30812135c288868314ea3dd2056c0070146392495486310d02221416f816509be030405681a9023e26fc2c181271ee905760de81c102ba042420f8007037e1a040f98885031620f48c891d303fa14e45e58f8282bb04240ae8dd0838306f4084815d1ee106f600381c1037a0424340824501a60d7472540d3883e01fc1ae86c701a6160c89184df1f0906f6084868109be06f46e941c182121a0426f8f73037b1b1c0c341b7821222141738f7a836b028c0848dc8835b028c948418b850e4a7417382ed05aa42dc19890e6830f0a1c5f0415d85ce221206ac1091ef5024e31b80d4800f00540038065030e18f41ee85b1007a147c17182df01260584470834302ea166421f84990375024e00a863d007a0b7c17183dd0a3e16c40ae81b904de04541648092830f00541d58007069e05a693d85a3257634546b98402800f072c0c392a9002a0eac1ea863702f609e41f290f302ca353c0dc82cb05921a642e5849d092a001c0b4821b0a8a24d20c3c17b0e0a089411482e302ca06e20c0cf0d1e1e1b8478840ad815a3dea0b9c5c3093d05a6991850e82cb0d140af409386b2024c2a685d482c306e4137820882bf0bfc16b415d85fe056e1a182d6829f0464057414d9b7e47f46da4141850e48da09dc75f03ae05c209bc76b003a046405792db03a648cc2bc852f0c1a15f2095c01908c9047e00182fa82331c640b04117840a0602078c68b1c1903a617880b0818f03a42da8b5d018e1f1206dc26b008a036c0da4071895a01c2077c27503b503a65ae87c51a32432a06ec287094a08bc1328ab481ab435443c90db2182073a067c68120cd030613a8424817f124421e8842817b082c88b40298052477a049c0a306fd0176017805c811f017c7f74013837e004a02fc05f005d02261e780c080e3457c07182fc805f014c009c0130906004c0898013005e353c1818bb919f64c640388d770a12007417540758a7212aa017c02f047a004c0898092805f00bc00980a300ea0a9c04480bf1e023c240d6830317720d1c2528f071aee0b646dc84ab041a09ec38591b500d62b7a044c02f002608d4781402f8026044c0098483005d01c60678cfa80ab1b1c40c402f80aa004c0178d4f05050156009802f1a9e015405182a700f612b41298cfb0a721bdc41a8839021244bc3db80dd04fe02f40ae82cd1ebd0156009859f14ea2f2c16280d4805f023c00980550226353c017817300e2120c22a868102260222017c6fd07ae0c0c5ca8cfb26324c941988545005e0ea42c180cf81aa1432017d1b5060635dc0dc84a90dfa00bc05180cf0d8e41840a58221259209fc15d812a819f2ee416c84370cfe12a45ec921b171e096c58f847501ba0b0434c408181023282049cd4f012502fe11a8012811f004c0898d4f011e120c0b980a3012641f2047c055002611540898d4f0dfa05cc05f8681011346d4938808f043a022205fc0a30126413a044c4a90512053c463850680e3028c1ba40558112004c0898d4f00aa01c417d80bf01d1015605186fd01d20c0c5dc8b9519f6153404e82d90662151482d80cf0d8e0154040909104b6203475040e987ae167c53a8bcb01ab058c2e38bb90de243fa03ac01300ea0d1c0f740898026044c6a780890dfa2e1c03880e905f50226051802f011241dc049c347060633ec98c814d264902268da92710146167c49982c50ebe413c74a8331078a05a2017c09d02be0d340c281f90979004e009802f01de022478d8093094a17dc7918303172a02741988f05019e1b1c02a815b1e41024e04480ef060600ac789864905650226044809301de17dc0c38303013a41c2044c09301de00bc00980d502e619fc0c384a712ba190c836841d0f961e44363808881ab0c0c0c3809d20c9024e077809301aa2572049c0ef005e045c0498303172a0274198905d01e205a208bc093211d03c63638119212d01c6049807081df00bc18740718bee424a017c02f00e203bc2fb8f2281df01c40178437060601d47828b950662033c36380551e42096c4a88318819f1a0408b8f24805f00bc0c38071019d01d64dd8074819f04a440f8568805f01c407780f100e2047c01789f9019e41c2077c07101de024c1818b95177204dc19882d90d8e0154040909704b63a8c24780ae81df01c440f809320b903563248647213101d6015830307f62ee40778075064a07ea038c5f700e2004c06a813b02522ac434081290a761b2c4df883d23a604341e482028277207c0948ab281ab061c40f826680e3)))) (q (q (ReplayFast.packedGroup 6 0x89c96280030755008e173876b24660074966919d0c6e0bcc1a2833b004604640578275063e1d1c09b85fc8047342c19682b4800b02b40028129004611ac011800502520142011c023000a04a400385690252001c27b802901521a0405b402980520cc416b8baf05da054402381091f163e245b08f86808f1a040cc4029805204240de4029817a3f7a011c023000a04a426180050252008c0a14005815a18dc00280150e0a0b8c16f8087008e00a4002846b002a42e45e981d2808f011c0288028808f001438282df05c6005431b8087000a05ec8f9899505da019401482050e0a0b7c16c8279002a001c011853303c24a7c16582c923ee1d8485c874b17a6192c22687bb0012331c0f587ef10da011c14388ef11d623c4479864f2371011e1538107030223bc47684a900d100a60028023000e00a42608569000e1c1416f82e3002a18dc8f982ed010e07ca014c00500521c1416f801500c100a6002870505be0b8c0bd8015004647cc0328995217242cc00391f305da1a04102863703c207ac3fb87f3223a011c14380870052192c22687d311d61eea023d0db20fe41e409180dd1e15001602c8047000a001c011808300e211ec0858f671eca3d740cb8dc480e341948298e8d1c0e07fc82e4059808e0014041802300b2087402c80470106001401191f323020d3c06682ed10ce0b643b091f10276160c03886810216071c14381ed0fee1fbc88e886d08c2202c7c1407183c2040c08381ed0fee447455a810b09523b1202cc047000a001c3408059016d001631b808b000a087c954830101810166003804701061a0401191f323020d3c17690b9019a219c14391f103da04ec3fb8583223a016404984611c42423c0388f1a8127393475180b5036d016683f89031e15011e02c804708d601640118047000e13048f9918105da0b6485c81a710ce1d8404980c90cfe07a2049c87d10fe042c3728f6480b3008c0038047098207f4105404780b2011c028c10b0425011e02c802323020b6485c80cd00a2011c341810b0c0a062c6da405980b2001c34084f701c2024c07980b782a2061a049c093009e04242fc8f8681273f7c2fc8fce80b342e402c92a900060d3c142819323e60bb400386810046033406c81d7039e1d7c2c185d31e163c7c7908f2312ce102202cc1e10c6e087c0ef82d90126008c02c8047030e1a0c02840598126016407981f88127016410f806180c218dc003815102ca09d408b81da80c318dc1808275016e076a02cc02323020b6402c90b900a2011c341809280b347cc176834f230203b431b80070d0242e443380d9050e07448f881ed04b604ec3fb81db0b06447411c879d036644ca028c06902163dac6e58f811f0621ec7c24047821607ba014c1ad1c51008e31b80070032008c24381c1043e453c3b7877f04ea03da011cbad003218dc00381e10406008c014804708d607840e58203003218dc0769181069e087c03e80c70276021c00c821f00a1011e0e58029000e41947b08e0702ba001c74681e123e603341768f050bd212a48a080e3233602ea014c203175a006431b800703c200a4011c159085e072c32582af24b610cc011853126c215ec02c83cd266e040406184108053006410f92a90052080c085810d03de04540238061010a3ccc3418140822b18dc0434061803218dc0f081cb2302031c1a792a900fa04ec028cbad0c9600b600c8637229e4aa41e78165005a06e4006815302ce0184099849100a103361a792a91afd011e0a68dca8053080c5d68019079e18dc00381e103961a040668159036a10bc32582af24b610cc01184970a2214c49b0857b00b20f3499b88fd02020d1401485a70eba1a4c8be82d9008d033600381cb04062eb400c83cf0c6e0784954821f022a059406081b904ea192c0ef8153005a031c8fb800d0ede01dc0f183492382151c09780cd0821045600c86372552087c1018087069e00640e5863700fa04ec2c191f305da001c34080d903a20a1c12d81ed022a1fdc11c879d223a4a1c030421f85be1fe41694203800e087c10181fc843f006431b8301007a0b7c13a8115016f081405b8bae83332f740cc8fde843b042c08684c31b7e3cbc79b81971e69084e08683bf1e69082e838906d20de381c2049052808f082c0848f891f0e3e2c16e804684173f8c7ef880f1fc1080e85c846a83fb42e42b441f98216043404281491e5d07ce8368e070d86414a0e9c10b03a6371206cd09f01b20504710416182ca05820a8c2dd03e61b1c0a841f382123f8a0f7c6cb0991074e7b28f5d1ece08ac7b141d1850e186a0e7ce071b7a048c3f99140835b42a48558f870d8e06b2070c0e10109050e003852c820b130c29640c7976e052c1f983f48083005431b8041018e1f140bd82792216050c08241c79ca2391c7248da5032e394a0e0c3f123920fd20ded11704163e1a0dbceb301fe36b20dac2df18f506b684a80ff210d062e1ed8ecc829b006431e83cf119a04340a6415d82123ee203ecc8b19220fd2003c00700fa03b4096c34f24f6168c95d8c8b0259051e16f82b8824f181c9208a7681db0b8c65840e99d4a203c754407d80fa028c0f08bad01ae192c00c863d007a0b7c17183dd0a3e148c18081b904ea054c34c849101d1035e00c863d007a0b7c17183dd0a3e02fc11b80c080fb0f5403e89f7069a) (ReplayFast.packedGroup 6 0xeac189801120863d446fd8009207a1b2c1244009814640dc0848008808f000c816903f024240f405184df206e410c425841d018a0472018d03f019a000c00c83ab208218f426f8030801f1b24363800e806300f40b69042801f410c26f903c801301c404240078fba003c03c80310c4a0f3c00483d5013a001c0df8005009a08a402c8c7d008e31ec02b8095012e14cc955832911ca238c47b88e911f216e42b6811101250136003862525520582005c3b30481001e03083d30c4e001c02683d5013a008a003c061000e0f5404e83d30199001e1ea809d00c20f44043814907aa02743d780070016018403784a707aa0f441e982a70cd623b2005c007001601a2003c7af07aa0274050824101421ebc1ea809d001e016c14e81b9067206243de800680b71ebc1ea809d0012002c00782bd01fa0aec02b805b014a15fc15085d703ca4a92050c39302b5027631286270422017a049c3170f4a05141d3820e811f000c3104077834605c203ac63701ba01cc0ed406f804229aa036c34501b5019e420838e80870f5400c800d039605ac03b4021804200bc0b58d4f003f46d49548413120e00ac21b8bb9172a0c0c9648043033a007a010c02100c23b0495d81091da900862a9806100423bec760810910463b52010c0611dfa028c77a86c700ce0b14010406780c23bf436380a31dea1b341bc82ab1ded00861bc8ef6803718dc483834101c203ba009c0a12045000e009801b00060184027806d086e00ac01080310606241c03992a901ba059400f81b903f60ab4014c2510c0206aa009c00300c2013c036867f0042017c02980a302ae00a40098bb9019e142c16c8074809f013c1a6809d15222ebc17b886700ce05e2027c63701a501064ab85450191004e0018021006206fc00980b7019e0c0c5dc82d9176e4d0c29c84ab00531a0482d4023821a023a00fc1310272007c9614003903e000a00fc3270051000e011801f0056000c31a8487058a1a6402f84b302a6257c362400380060104240801f009e13d402f802b003600840188303172a241c06e8bb92592043c3348293098e094430183ee809f006c037804f01b2167c13680a6809f01bc23a801f0036008400184a108ce0bec181810f020a1ca40274003803e029c02f863700462e5448380dd17724b240ed866900060b048cc87530d2d01be00f80230082029c237805f000618dc06e81da8083007c0118041023e017c31b835b03061a645b3825f25910106020805f031e00ba020c63703b60c8434c82151445007e00f801b0126010425080ab021a02f40518a750a2201ba055c01f058a030a020c01f0036024c05380c28047007c02080a3058a29d405385110942008c037c021015644a434090228047008c03780ea8083008c037804101d701cc01740d98d023ee2061c10d017b1a0481340938d023e8a020c01f0036010404940ab8d024082020c0230d02007c05e4023803e006c17d802304e2017c05540238046007c17d804100be006c055c6810185008e011807382ca051c13a404b85f2012a011c27d06ca0da200dc021006202ac901848b00e6169454e920b004645e407583d306ce006c0b781e70342131a055c02300a600fc0108031004602ac34087af01b1038e8c091f321720cba06cc67f204902ae0cf802e804747140948023000a01b633f80aa80bb11a43254059864e0cac0ee4045921e1944577402384d61a12010c021103e0164010805d008a008c00280e304d618dc3928209054a0e4c04e405d869a0082022c0590042098c022806d00ba0a2a036c90700b101160108059000601b410b804480db008402c826300ba1c940108263052a2d0c0dc405d867a2702011c059004201b4011829719e5008e010806d00b20014010802301c501660108059098a19fc017805d069a1ebc509807b01e60a9c97184ad01b2353c16a815505ad036606c807a81e71ebc03d802f01460362076c1091b85038e33f8dfa81b3043481e40bb84361432010c061004202ec06c805f126e00ba06cc63700420f4c05d89070682457406c91b501c3085413a84130ee22d5206ec165172a036e5dc83630825036605d802101f618dc2578129120e05940158303172a2ee496482750cd20b040ed82ad23ee1a6400182510ea612040a5813f2331008633f802080970c2413a40218176036406e8021043205ec31b804b04e200440ee91b503a9008602f802f07aa055c8da87dd004218a4181851905a60b5c6bb81d501122d543a981a8804300bc010862307f24d3c0c240d98c8e036c06c80dd8d02381206dc24b005d036631b8210819b048481e40c98562142a063c08502123d4205dc6810175030e7d1810d204d02ee33f90250176409c1e182331f4502f608692fa8177042c7a540b7827a00ba05acf4f015f04247d340a982163d5a050c005007e3fda049cfab011f04247a9408ba556022c0499039209241147a99047083a2554415882f10de21fc95887fd040a0b6c0bd808e81274a6c0858f55154a3d62045cf4d021640ba043d29b2071020e8d5903880e302e4816406981ea485a00fc005003d01860028059807e014a028c26b003a053c13580f908864cf4057404784520ba2014c32b03b1008e00880da800f018c050400583c2001c31b8023000a0d3413585f50e4a0b5c2738393057a0a92011c2e70046)) (q (ReplayFast.packedGroup 6 0x1940fd40038022000c003800900a62eb40b2800f001a0c7416c899f078200b402782a3001630bc044815704fa2cec63a80b301a21d4c288850f0a72319402c84ab1c19004600180070c6a0024029803f0d6e2eb40fb8165001e003418e832705b2267c19883e5067e0f5c027806902ae00bc03281fb185e022413f81af0a72004402e84ab20e5004685e8803111a020475784a50061000e0038635014600240298bad03ee0594007800d063a0b644cf833107ca0f0419f802d00f600440ab802f00ca07ec59d8c75185e09fc068851101aa013c051800301020a3a008c03f000e07dc02780a300d2004c7a78017009239fa007c33b0ee235dc12c81cd0eb1003600381f7001205945d682eb03720b54169800f0e4e2ee4006400f800e2eb428780c90ea61244360933e801b001c31a81f702ca06e43c681270082124436086990586003421e867a801b003400340098012035c003400989be001c004800d975a028c325400986b6001c1ea80190c6a0cfc027802b008600340458024800f0f5400392a90012246448391b5035209d40dc859f001e1d4c5ca400989be0022007c63700e247dc165817a8013001c004800f000a00b400a8079003601a4008801d08f200d200ec0690a3601dc026401b800e18dc3b582e7032a4a7416a81a906460d1413a8070802b001c002802d002a01a49668176802b003c0038009000a00b40518011015e001c0028009001e0044366802d00ee00240038005001e004401680470212375a008c0a31e9e370c0258f58801f02b40034009800e00241ea89190c6e003c08f801503522e54039875300e1003e004800707aa1eec8da801a8013001c0028010800f014c010803f000e003c00e8ad116ca210428885830136002200ec021007e003c00e800f000e008401f803300b600d60ca8008806700fc034804f0d8e40ac0e2806700110086007803f002300b40bf4007804200fc0078007005a05f40084021800e003c041400780a6003c016803f0022137c00e806900422f2c0048033040200fc3638055008e01bc0848177000e370a019c03f014601fa010c539001e00b401f8011009e028c0198009010a24cc0108e7f01be39ea019c02d001e00fc00885450066137c00e8069014600d473f8e890d8e06340d440358a7200fc0078069014600d400382010d8e023c41e807f23a603b201ac539007e003c03480a300423454286858300ae40ec36392088067137c10d80b1017615341e38162803b0074221852103860654004801d0a221dac1ea81250146192c0d486bd0b064cfc23a8050802301ec4998e56801f02348da9271236a055c4ae800f077600449ad822100d50046017800f05264b22007c95d236a00bc032815703c200b402780a307aa08c409a818505b235dc16b81b906620f9419383290b9a014c0d4817304fe1d4c5aa825b04fa01e4003806311821134006933f0392024435b86c50fca1f9c8978d1510de223486d803d001e03c40228033002200e401b8035135d00ce21d8093007600cc4d689d313860834381856507060c42019c0330236196c7b1403b81ce2bea008c03b0021024e49d897b121225e4106831a807700ec1ec803080971b1c0234025804a076c62081dd009607ec04380cb2629022e10c8215042e00640128a1507ba2ddc0fa88fd034a04c2043c293053606e2042c9370011020e0308fea80bb382c0fb8e00802f00b40418017175a137c02e407f837e044c05a407d805a46da032c027005d00b603283cf175a00b48da816b00be006400d406580ca18dc07140718d3a1a5c2758bc080cb47cc8c0831d00ca07c485c886680cb01f41a78baf00e246740028129238a0264032800900d201bc2c184a91a421b24363904880fb4aa48ce800500e246048f9831d002a42e48e290b302ca03040454065869e1d7c3ae877f0ede1dc403e819100ca05d45d781d680fb0d3c0b885f3175e1df2038c34f104605a2016c02d02264aa40e5812c805b46048f9831d069e2eb431a80850ed61dc485c812905d600640e5807f00fa124409d807107e600b400c86350c960bfc060408590ce1c8c3ac407f83820fd42de926680ef04241704071a29e027a034c0a9208e3d5c084816b1f5d000e00180e880ab000c02a405b80060b3a02cc003101d0126001804880af000c64140518006440a026c003162d00f600188768063000c359401180061ac2007c003048500260088fed001e0022008c011205a0484026903c8023048481e80110226031a008cf51040e048481e85d9039600c2007c0cd00a2003c8128011205a006412b80c6802301447408011007a4102028c1cb205a004496690408023048481e80a3206e004407292dd04d600c201ec079007a409400780cc807b00f403c8050807b04ac0664031a04a003e00480a3206e00f4007902d208206c4018400f807a003c816403d8c623d4400c844107ba00f410f8523265e02fc17180c1021206ec0428599068601da007c003014640dc11e803101ca4bb412d827103aa003c3f6833102bd01360519037009a3d44084882301090136820800f000641047a8819b20823d4428d804d07c6000c12d84750a3627c481f822d0ec218ac34e404d800620a2023c00300fd00c6090903d1bf602e40634011800637ec7a8800f01fd00260188003207e40b4023904105ce) (q (ReplayFast.packedGroup 3 0xa400f400780a600144838303004e35dc16b808700da07ea002c053000e001403e400780060014003400980fa000c003c007005a3eaa003c0230007137c0038165175a003c00682b90012000c0038bad02ca003c006832907ca1e34051864b0cf610f402040098006001c31a8bad00120594007800d063a0f943c6804f005e002c617837109220102001c007175a00240b2800f001a0c7416c899f06620f9402980110006004c0ab802f001630bc044827f217a328404088010d8e44bc6d9830d1d71004e0038bad0f1a028c0094003800e028c0048bad02ca003c006831d07ca1e34001800b0027192c35e80408017) (ReplayFast.packedGroup 1 0xc20024000800300bd00060df80050606001c029800501f6241c16b8345069e01b403a800103f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36392 : (runProg 6 (evenMask 217) (s36392,get4 s36392 0) p36392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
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
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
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
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h74 h75 h89 h118 h119 h121 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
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
  have u117 := (R u125 (R u118 (R u113 Z2712 113) 118) 125)
  have u54 := (R u118 Z2734 118)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s36392 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3517,Z7510,(R u65 Z19 65)⟩,⟨(R Z986 u81 81),Z5080,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5851,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2472 112),Z6819,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z267,Z3774,Z7742,Z267⟩,⟨(R u55 Z1155 55),Z5230,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u118 Z1953 118),Z6110,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u55 (R u49 Z2694 49) 55),Z6963,(R u55 (R u49 Z2694 49) 55),(R u55 (R u49 Z2694 49) 55)⟩⟩,⟨⟨Z400,Z4735,Z400,Z400⟩,⟨(R u89 Z1399 89),Z5391,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u9 Z2096 9),Z6354,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z3005,Z7109,Z3005,Z3005⟩⟩,⟨⟨Z693,Z4870,Z693,Z693⟩,⟨(R u32 Z1578 32),Z5582,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2287 112),Z6596,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7266 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,Z7568,(R u65 Z117 65)⟩,⟨Z1023,Z5113,Z1023,Z1023⟩,⟨Z1826,Z5958,Z1826,Z1826⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z6856,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩⟩,⟨⟨Z294,Z3831,Z7800,Z294⟩,⟨(R Z1197 u119 119),Z5277,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1977,Z6144,Z1977,Z1977⟩,⟨(R u55 Z2790 55),Z7001,(R u55 Z2790 55),(R u55 Z2790 55)⟩⟩,⟨⟨(R u75 Z544 75),Z4762,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1445 96),Z5413,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2165,Z6404,Z2165,Z2165⟩,⟨Z3042,Z7155,Z3042,Z3042⟩⟩,⟨⟨(R u75 Z763 75),Z4929,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u32 Z1628 32),Z5683,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2339,Z6668,Z2339,Z2339⟩,⟨Z3337,Z7409,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z173,Z3658,Z7609,Z173⟩,⟨(R (R Z1063 u5 5) u17 17),Z5160,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1858,Z6000,Z1858,Z1858⟩,⟨(R u113 Z2604 113),(R Z6903 u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z329,Z3862,Z329,Z329⟩,⟨(R u96 Z1236 96),Z5318,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2025,(R Z6202 u74 74),Z2025,Z2025⟩,⟨(R u118 Z2882 118),(R Z7040 u74 74),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨(R Z588 u11 11),Z4792,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u89 Z1503 89),Z5513,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2217,Z6454,Z2217,Z2217⟩,⟨Z3080,(R Z7207 u74 74),Z3080,Z3080⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4984,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1652 96),Z5760,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2377 112),(R Z6750 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3397,Z7444,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z193,Z3716,Z7657,Z193⟩,⟨(R Z1121 u54 54),Z5193,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R Z1896 u5 5) u33 33),Z6054,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2660,Z6939,Z2660,Z2660⟩⟩,⟨⟨Z353,Z3886,Z353,Z353⟩,⟨(R u89 Z1337 89),Z5356,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2058 112),Z6310,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2968 u50 50),Z7076,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u9 Z637 9),Z4821,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u32 Z1535 32),Z5559,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2249 48),Z6536,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3158,(R Z7231 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z936,Z5053,Z936,Z936⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5813,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2411 48),Z6786,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3467,Z7471,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3525,Z7528,(R u65 Z27 65)⟩,⟨Z993,Z5086,Z993,Z993⟩,⟨Z1799,Z5859,Z1799,Z1799⟩,⟨(R u112 Z2476 112),Z6823,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3799,Z7752,(R (R Z272 u2 2) u5 5)⟩,⟨(R u55 Z1164 55),Z5248,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨Z1957,Z6118,Z1957,Z1957⟩,⟨(R u118 Z2775 118),Z6969,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4741,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u75 Z1403 75),Z5396,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2110,Z6366,Z2110,Z2110⟩,⟨Z3012,Z7116,Z3012,Z3012⟩⟩,⟨⟨Z705,Z4885,Z705,Z705⟩,⟨(R u32 Z1582 32),Z5586,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2318 u61 61),Z6608,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7275 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,Z7575,(R u65 Z127 65)⟩,⟨Z1029,Z5131,Z1029,Z1029⟩,⟨Z1834,Z5974,Z1834,Z1834⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),Z6863,(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩⟩,⟨⟨Z298,Z3847,Z7820,Z298⟩,⟨Z1201,Z5293,Z1201,Z1201⟩,⟨(R u55 Z1993 55),Z6160,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u55 Z2797 55),Z7007,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R u75 Z555 75),Z4770,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u96 Z1452 96),Z5417,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2176,Z6416,Z2176,Z2176⟩,⟨(R Z3046 u121 121),(R Z7189 u74 74),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z770,Z4938,Z770,Z770⟩,⟨(R u32 Z1636 32),Z5691,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2348,Z6717,Z2348,Z2348⟩,⟨Z3352,Z7415,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z181,Z3665,Z7616,Z181⟩,⟨(R (R Z1068 u5 5) u17 17),Z5170,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1865,Z6018,Z1865,Z1865⟩,⟨(R u113 Z2617 113),(R Z6908 u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z334,Z3873,Z334,Z334⟩,⟨(R u96 Z1244 96),Z5331,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2029 u119 119),(R Z6210 u74 74),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u49 Z2901 49),(R Z7045 u74 74),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u75 Z600 75),Z4803,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u125 Z1508 125),Z5525,(R u125 Z1508 125),(R u125 Z1508 125)⟩,⟨Z2226,Z6460,Z2226,Z2226⟩,⟨Z3099,(R Z7213 u74 74),Z3099,Z3099⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5002,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1656 96),Z5767,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2387 112),(R Z6755 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3434,Z7450,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3758,Z7664,(R u65 Z227 65)⟩,⟨Z1127,Z5202,Z1127,Z1127⟩,⟨Z1906,Z6066,Z1906,Z1906⟩,⟨Z2664,Z6946,Z2664,Z2664⟩⟩,⟨⟨Z359,Z4288,Z359,Z359⟩,⟨Z1348,Z5362,Z1348,Z1348⟩,⟨(R u112 Z2067 112),Z6318,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2986,Z7085,Z2986,Z2986⟩⟩,⟨⟨Z660,Z4839,Z660,Z660⟩,⟨(R u96 Z1556 96),Z5563,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2259 48),Z6544,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3184 u54 54),(R Z7248 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5062,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1753,Z5824,Z1753,Z1753⟩,⟨(R u112 Z2431 112),Z6793,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3493,Z7486,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3572,Z7539,(R u65 Z64 65)⟩,⟨Z1014,Z5093,Z1014,Z1014⟩,⟨Z1813,Z5870,Z1813,Z1813⟩,⟨(R u112 Z2480 112),Z6840,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z285,Z3823,Z7773,Z285⟩,⟨Z1177,Z5263,Z1177,Z1177⟩,⟨(R u118 Z1962 118),Z6124,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2779 118),Z6979,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u9 Z460 9),Z4745,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u32 Z1420 32),Z5401,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2136,Z6373,Z2136,Z2136⟩,⟨(R Z3023 u51 51),Z7135,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R Z723 u74 74),Z4905,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1602 96),Z5635,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2330,Z6630,Z2330,Z2330⟩,⟨Z3318,Z7398,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3639,Z7591,Z141⟩,⟨Z1036,Z5142,Z1036,Z1036⟩,⟨Z1847,Z5981,Z1847,Z1847⟩,⟨(R u113 Z2552 113),Z6886,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z309,Z3852,Z309,Z309⟩,⟨(R u32 Z1210 32),Z5303,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2004,(R Z6180 u74 74),Z2004,Z2004⟩,⟨(R u55 (R Z2809 u51 51) 55),Z7016,(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4778,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨Z1466,Z5425,Z1466,Z1466⟩,⟨(R Z2185 u74 74),Z6424,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3051 u121 121),(R Z7194 u74 74),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4945,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1643 96),Z5704,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2359 48),Z6728,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3378,Z7421,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z185,Z3675,Z7644,Z185⟩,⟨Z1082,Z5179,Z1082,Z1082⟩,⟨Z1869,Z6030,Z1869,Z1869⟩,⟨Z2646,(R Z6914 u74 74),Z2646,Z2646⟩⟩,⟨⟨Z344,Z3877,Z344,Z344⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5336,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2038 48),(R Z6226 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2949,(R Z7051 u74 74),Z2949,Z2949⟩⟩,⟨⟨Z621,Z4808,Z621,Z621⟩,⟨(R u125 Z1512 125),Z5531,(R u125 Z1512 125),(R u125 Z1512 125)⟩,⟨(R u75 Z2230 75),Z6465,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3104,(R Z7219 u74 74),Z3104,Z3104⟩⟩,⟨⟨Z923,Z5017,Z923,Z923⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5773,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2402 48),(R Z6761 u74 74),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3452,Z7455,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3762,Z7671,(R u65 Z237 65)⟩,⟨(R u118 Z1134 118),Z5208,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R Z1922 u117 117),Z6076,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2674,Z6951,Z2674,Z2674⟩⟩,⟨⟨Z378,Z4408,Z378,Z378⟩,⟨(R (R Z1383 u11 11) u25 25),Z5376,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨(R u112 Z2074 112),Z6326,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2991,Z7089,Z2991,Z2991⟩⟩,⟨⟨(R Z667 u73 73),Z4860,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1560 96),Z5569,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2273 112),Z6560,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u125 (R u118 Z3193 118) 125),(R Z7254 u74 74),(R u125 (R u118 Z3193 118) 125),(R u125 (R u118 Z3193 118) 125)⟩⟩,⟨⟨Z968,Z5068,Z968,Z968⟩,⟨Z1761,Z5832,Z1761,Z1761⟩,⟨(R u112 Z2435 112),Z6799,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3500,Z7498,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3595,Z7546,(R u65 Z71 65)⟩,⟨Z1018,Z5107,Z1018,Z1018⟩,⟨Z1818,Z5907,Z1818,Z1818⟩,⟨(R u112 Z2484 112),Z6848,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z290,Z3827,Z7780,Z290⟩,⟨Z1188,Z5272,Z1188,Z1188⟩,⟨Z1968,Z6136,Z1968,Z1968⟩,⟨(R u118 (R Z2783 u117 117) 118),Z6994,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z471,Z4754,Z471,Z471⟩,⟨(R u32 Z1431 32),Z5406,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2150,Z6380,Z2150,Z2150⟩,⟨Z3032,Z7143,Z3032,Z3032⟩⟩,⟨⟨(R Z746 u11 11),Z4917,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u96 Z1606 96),Z5670,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2334,Z6648,Z2334,Z2334⟩,⟨Z3328,Z7403,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z161,Z3645,Z7598,Z161⟩,⟨Z1040,Z5150,Z1040,Z1040⟩,⟨Z1853,Z5992,Z1853,Z1853⟩,⟨(R u113 Z2556 113),Z6893,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3858,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1221 32),Z5308,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2016,(R Z6186 u74 74),Z2016,Z2016⟩,⟨(R u55 Z2846 55),Z7025,(R u55 Z2846 55),(R u55 Z2846 55)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4786,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u89 Z1498 89),Z5484,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2189,Z6440,Z2189,Z2189⟩,⟨Z3061,(R Z7202 u74 74),Z3061,Z3061⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4960,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1647 96),Z5744,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2363 48),Z6736,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3388,Z7427,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z189,Z3710,Z7650,Z189⟩,⟨(R (R Z1094 u81 81) u117 117),Z5186,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1874,Z6046,Z1874,Z1874⟩,⟨(R (R Z2650 u50 50) u51 51),Z6934,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z349,Z3881,Z349,Z349⟩,⟨Z1307,Z5342,Z1307,Z1307⟩,⟨(R u48 Z2045 48),Z6300,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2959,Z7072,Z2959,Z2959⟩⟩,⟨⟨Z628,Z4817,Z628,Z628⟩,⟨(R u32 Z1530 32),Z5548,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2236,Z6472,Z2236,Z2236⟩,⟨(R u125 (R (R Z3153 u117 117) u121 121) 125),(R Z7225 u74 74),(R u125 (R (R Z3153 u117 117) u121 121) 125),(R u125 (R (R Z3153 u117 117) u121 121) 125)⟩⟩,⟨⟨(R Z931 u81 81),Z5030,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1723,Z5785,Z1723,Z1723⟩,⟨(R u48 Z2407 48),Z6781,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3460,Z7462,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z247,Z3767,Z7734,Z247⟩,⟨(R u118 Z1140 118),Z5223,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1931,Z6090,Z1931,Z1931⟩,⟨Z2678,Z6957,Z2678,Z2678⟩⟩,⟨⟨Z385,Z4664,Z385,Z385⟩,⟨(R u75 Z1394 75),Z5380,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u9 Z2087 9),Z6342,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R Z2996 u121 121),Z7100,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z678,Z4865,Z678,Z678⟩,⟨(R u32 Z1574 32),Z5574,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2280 112),Z6574,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u125 Z3250 125),(R Z7259 u74 74),(R u125 Z3250 125),(R u125 Z3250 125)⟩⟩,⟨⟨Z980,Z5074,Z980,Z980⟩,⟨Z1770,Z5837,Z1770,Z1770⟩,⟨(R u48 Z2461 48),Z6808,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3506,Z7504,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3519,Z7522,(R u65 Z20 65)⟩,⟨(R Z988 u81 81),Z5081,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1796,Z5852,Z1796,Z1796⟩,⟨(R u112 Z2473 112),Z6820,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R (R Z268 u2 2) u5 5),Z3793,Z7745,(R (R Z268 u2 2) u5 5)⟩,⟨Z1159,Z5234,Z1159,Z1159⟩,⟨Z1954,Z6112,Z1954,Z1954⟩,⟨(R u49 Z2700 49),Z6964,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z403,Z4736,Z403,Z403⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5393,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨(R u9 Z2099 9),Z6356,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z3006,Z7110,Z3006,Z3006⟩⟩,⟨⟨Z694,Z4877,Z694,Z694⟩,⟨(R u32 Z1579 32),Z5583,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2295,Z6602,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7269 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,Z7569,(R u65 Z118 65)⟩,⟨Z1025,Z5117,Z1025,Z1025⟩,⟨Z1828,Z5960,Z1828,Z1828⟩,⟨(R u113 Z2506 113),Z6857,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z295,Z3832,Z7801,Z295⟩,⟨(R Z1198 u119 119),Z5280,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z1984,Z6146,Z1984,Z1984⟩,⟨(R u55 Z2791 55),Z7002,(R u55 Z2791 55),(R u55 Z2791 55)⟩⟩,⟨⟨(R u75 Z545 75),Z4764,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1446 96),Z5414,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2167,Z6410,Z2167,Z2167⟩,⟨Z3043,Z7156,Z3043,Z3043⟩⟩,⟨⟨Z766,Z4931,Z766,Z766⟩,⟨(R u32 Z1629 32),Z5685,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u125 Z2340 125),Z6704,(R u125 Z2340 125),(R u125 Z2340 125)⟩,⟨Z3339,Z7411,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z177,Z3660,Z7610,Z177⟩,⟨(R Z1064 u17 17),Z5165,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1859,Z6002,Z1859,Z1859⟩,⟨(R u113 Z2605 113),(R Z6904 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z330,Z3864,Z330,Z330⟩,⟨(R u96 Z1238 96),Z5322,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2026 u119 119),(R Z6204 u74 74),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2885,(R Z7041 u74 74),Z2885,Z2885⟩⟩,⟨⟨(R Z590 u11 11),Z4794,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u89 Z1504 89),Z5514,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2218,Z6456,Z2218,Z2218⟩,⟨Z3081,(R Z7208 u74 74),Z3081,Z3081⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4992,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1653 96),Z5764,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2378 112),(R Z6751 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3399,Z7445,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3719,Z7658,(R u65 Z221 65)⟩,⟨Z1122,Z5194,Z1122,Z1122⟩,⟨(R (R Z1897 u5 5) u33 33),Z6056,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2661,Z6940,Z2661,Z2661⟩⟩,⟨⟨Z354,Z4096,Z354,Z354⟩,⟨(R u89 Z1338 89),Z5359,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2061 112),Z6312,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2970 u50 50),Z7079,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z654,Z4824,Z654,Z654⟩,⟨(R u96 Z1546 96),Z5560,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2253 48),Z6538,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3179 u54 54) u61 61),(R Z7232 u74 74),(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩⟩,⟨⟨Z941,Z5056,Z941,Z941⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5815,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2428 112),Z6787,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3488,Z7472,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3528,Z7529,(R u65 Z30 65)⟩,⟨Z999,Z5087,Z999,Z999⟩,⟨Z1801,Z5861,Z1801,Z1801⟩,⟨(R u112 Z2477 112),Z6826,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z276,Z3800,Z7756,Z276⟩,⟨Z1165,Z5253,Z1165,Z1165⟩,⟨(R u118 Z1958 118),Z6120,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2776 118),Z6973,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4742,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u75 Z1406 75),Z5397,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6368,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3015,Z7130,Z3015,Z3015⟩⟩,⟨⟨Z706,Z4887,Z706,Z706⟩,⟨(R u96 Z1599 96),Z5597,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2326,Z6618,Z2326,Z2326⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7276 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3633,Z7576,(R u75 (R u65 Z128 65) 75)⟩,⟨Z1031,Z5134,Z1031,Z1031⟩,⟨Z1843,Z5976,Z1843,Z1843⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6866,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z299,Z3848,Z7821,Z299⟩,⟨(R u32 Z1203 32),Z5294,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u55 Z1994 55),Z6162,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u55 Z2802 55),Z7009,(R u55 Z2802 55),(R u55 Z2802 55)⟩⟩,⟨⟨(R u75 Z556 75),Z4774,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u96 Z1456 96),Z5422,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2179,Z6418,Z2179,Z2179⟩,⟨(R Z3047 u121 121),(R Z7190 u74 74),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z774,Z4939,Z774,Z774⟩,⟨(R u32 Z1638 32),Z5692,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2349 48),Z6718,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3357,Z7416,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z182,Z3668,Z7620,Z182⟩,⟨Z1070,Z5172,Z1070,Z1070⟩,⟨Z1866,Z6020,Z1866,Z1866⟩,⟨(R Z2626 u119 119),(R Z6909 u74 74),(R Z2626 u119 119),(R Z2626 u119 119)⟩⟩,⟨⟨Z340,Z3874,Z340,Z340⟩,⟨(R u96 Z1245 96),Z5332,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2030,(R Z6212 u74 74),Z2030,Z2030⟩,⟨(R u49 Z2907 49),(R Z7046 u74 74),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z617 u74 74),Z4804,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u89 Z1509 89),Z5526,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2227,Z6461,Z2227,Z2227⟩,⟨Z3100,(R Z7215 u74 74),Z3100,Z3100⟩⟩,⟨⟨Z920,Z5012,Z920,Z920⟩,⟨(R u96 Z1657 96),Z5768,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2389 112),(R Z6756 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3436,Z7451,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3759,Z7665,(R u65 Z231 65)⟩,⟨(R u118 Z1128 118),Z5203,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1912,Z6068,Z1912,Z1912⟩,⟨Z2669,Z6947,Z2669,Z2669⟩⟩,⟨⟨Z374,Z4384,Z374,Z374⟩,⟨(R Z1359 u74 74),Z5363,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2070 112),Z6320,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2987,Z7086,Z2987,Z2987⟩⟩,⟨⟨Z664,Z4848,Z664,Z664⟩,⟨(R u96 Z1557 96),Z5564,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2260 48),Z6546,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u125 (R u118 Z3189 118) 125),(R Z7249 u74 74),(R u125 (R u118 Z3189 118) 125),(R u125 (R u118 Z3189 118) 125)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5063,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1755,Z5825,Z1755,Z1755⟩,⟨(R u112 Z2432 112),Z6794,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3495,Z7491,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3575,Z7540,(R u65 Z65 65)⟩,⟨Z1015,Z5097,Z1015,Z1015⟩,⟨Z1814,Z5871,Z1814,Z1814⟩,⟨(R u112 Z2481 112),Z6842,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z286,Z3824,Z7774,Z286⟩,⟨Z1180,Z5267,Z1180,Z1180⟩,⟨Z1963,Z6130,Z1963,Z1963⟩,⟨(R u118 Z2780 118),Z6980,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u9 Z465 9),Z4751,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u32 Z1425 32),Z5402,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2144,Z6374,Z2144,Z2144⟩,⟨(R Z3025 u51 51),Z7138,(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z724,Z4906,Z724,Z724⟩,⟨(R u96 Z1603 96),Z5649,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u125 Z2331 125),Z6632,(R u125 Z2331 125),(R u125 Z2331 125)⟩,⟨Z3320,Z7399,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z158,Z3641,Z7594,Z158⟩,⟨Z1037,Z5143,Z1037,Z1037⟩,⟨Z1848,Z5982,Z1848,Z1848⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6889,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z310,Z3854,Z310,Z310⟩,⟨(R u32 Z1215 32),Z5304,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2007,(R Z6182 u74 74),Z2007,Z2007⟩,⟨(R u55 (R Z2810 u51 51) 55),Z7019,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4779,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨Z1480,Z5427,Z1480,Z1480⟩,⟨(R Z2186 u74 74),Z6426,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3052,(R Z7196 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4948,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1644 96),Z5706,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2360 48),Z6729,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3382,Z7424,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z186,Z3677,Z7645,Z186⟩,⟨(R (R Z1090 u81 81) u117 117),Z5183,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1870,(R Z6034 u74 74),Z1870,Z1870⟩,⟨Z2647,(R Z6915 u74 74),Z2647,Z2647⟩⟩,⟨⟨Z346,Z3878,Z346,Z346⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5337,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2039 48),Z6294,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2950,Z7068,Z2950,Z2950⟩⟩,⟨⟨Z622,Z4814,Z622,Z622⟩,⟨(R u32 Z1521 32),Z5534,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u75 Z2231 75),Z6466,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R u125 Z3141 125),(R Z7220 u74 74),(R u125 Z3141 125),(R u125 Z3141 125)⟩⟩,⟨⟨Z926,Z5018,Z926,Z926⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5775,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2404 48),(R Z6762 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3454,Z7458,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3763,Z7675,(R u65 Z238 65)⟩,⟨(R u118 Z1137 118),Z5211,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z1923 u117 117),Z6078,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2675,Z6952,Z2675,Z2675⟩⟩,⟨⟨Z379,Z4412,Z379,Z379⟩,⟨(R Z1385 u11 11),Z5377,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u112 Z2076 112),Z6328,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2993 u121 121),Z7097,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R Z669 u73 73),Z4861,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1561 96),Z5570,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2274 112),Z6564,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3211,(R Z7255 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z969,Z5069,Z969,Z969⟩,⟨Z1762,Z5833,Z1762,Z1762⟩,⟨(R u112 Z2437 112),Z6800,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3501,Z7499,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3613,Z7549,(R Z87 u74 74)⟩,⟨Z1019,Z5108,Z1019,Z1019⟩,⟨Z1820,Z5954,Z1820,Z1820⟩,⟨(R u112 Z2485 112),Z6849,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z291,Z3828,Z7784,Z291⟩,⟨Z1191,Z5273,Z1191,Z1191⟩,⟨(R u118 Z1969 118),Z6138,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6995,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z472,Z4758,Z472,Z472⟩,⟨(R u32 Z1432 32),Z5407,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2156,Z6392,Z2156,Z2156⟩,⟨Z3033,Z7145,Z3033,Z3033⟩⟩,⟨⟨(R Z747 u11 11),Z4921,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u96 Z1607 96),Z5671,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u125 Z2335 125),Z6662,(R u125 Z2335 125),(R u125 Z2335 125)⟩,⟨Z3331,Z7404,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3647,Z7603,(R (R Z163 u2 2) u3 3)⟩,⟨Z1041,Z5151,Z1041,Z1041⟩,⟨Z1854,Z5994,Z1854,Z1854⟩,⟨(R u113 Z2557 113),Z6894,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3859,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1229 96),Z5309,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2018,(R Z6188 u74 74),Z2018,Z2018⟩,⟨(R Z2866 u54 54),Z7034,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z565,Z4789,Z565,Z565⟩,⟨(R u125 (R u89 Z1499 89) 125),Z5487,(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,⟨Z2203,Z6442,Z2203,Z2203⟩,⟨Z3075,(R Z7203 u74 74),Z3075,Z3075⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4971,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1649 96),Z5745,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2364 48),Z6738,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3393,Z7428,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z190,Z3712,Z7652,Z190⟩,⟨Z1095,Z5188,Z1095,Z1095⟩,⟨Z1879,Z6048,Z1879,Z1879⟩,⟨(R (R Z2651 u50 50) u51 51),Z6936,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z350,Z3882,Z350,Z350⟩,⟨Z1327,Z5345,Z1327,Z1327⟩,⟨(R u48 Z2047 48),Z6301,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2962,Z7073,Z2962,Z2962⟩⟩,⟨⟨(R u9 Z630 9),Z4818,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1531 32),Z5549,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2243 48),Z6484,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u125 (R Z3154 u121 121) 125),(R Z7228 u74 74),(R u125 (R Z3154 u121 121) 125),(R u125 (R Z3154 u121 121) 125)⟩⟩,⟨⟨(R Z932 u81 81),Z5032,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5787,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),Z6783,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3462,Z7465,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z261,Z3769,Z7738,Z261⟩,⟨(R u118 Z1141 118),Z5225,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R Z1948 u54 54),Z6092,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2679,Z6959,Z2679,Z2679⟩⟩,⟨⟨Z386,Z4720,Z386,Z386⟩,⟨(R u75 Z1396 75),Z5381,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u9 Z2090 9),Z6344,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R Z2997 u121 121),Z7104,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z680,Z4866,Z680,Z680⟩,⟨(R u32 Z1575 32),Z5575,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2281 112),Z6578,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u125 Z3253 125),(R Z7262 u74 74),(R u125 Z3253 125),(R u125 Z3253 125)⟩⟩,⟨⟨(R Z983 u81 81),Z5075,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5847,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2462 48),Z6810,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3510,Z7505,Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3521,Z7524,(R u65 Z23 65)⟩,⟨Z989,Z5083,Z989,Z989⟩,⟨Z1797,Z5857,Z1797,Z1797⟩,⟨(R u112 Z2474 112),Z6821,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z3794,Z7746,(R (R Z269 u2 2) u5 5)⟩,⟨Z1160,Z5237,Z1160,Z1160⟩,⟨Z1955,Z6114,Z1955,Z1955⟩,⟨(R u118 Z2771 118),Z6965,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z404,Z4737,Z404,Z404⟩,⟨(R u89 Z1401 89),Z5394,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u9 Z2102 9),Z6362,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨Z3009,Z7111,Z3009,Z3009⟩⟩,⟨⟨Z695,Z4878,Z695,Z695⟩,⟨(R u32 Z1580 32),Z5584,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2306,Z6604,Z2306,Z2306⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7270 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3619,Z7570,(R u75 (R u65 Z125 65) 75)⟩,⟨Z1027,Z5128,Z1027,Z1027⟩,⟨Z1830,(R Z5962 u74 74),Z1830,Z1830⟩,⟨(R u113 Z2509 113),Z6860,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z296,Z3842,Z7805,Z296⟩,⟨(R Z1199 u119 119),Z5287,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u55 Z1989 55),Z6148,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u55 Z2795 55),Z7003,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R u75 Z547 75),Z4768,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1450 96),Z5415,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2168,Z6412,Z2168,Z2168⟩,⟨Z3044,Z7160,Z3044,Z3044⟩⟩,⟨⟨(R u75 Z767 75),Z4932,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u32 Z1632 32),Z5686,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u125 Z2341 125),(R Z6714 u74 74),(R u125 Z2341 125),(R u125 Z2341 125)⟩,⟨Z3341,Z7413,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z179,Z3661,Z7612,Z179⟩,⟨(R (R Z1065 u5 5) u17 17),Z5166,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1860,Z6006,Z1860,Z1860⟩,⟨(R u113 Z2615 113),(R Z6905 u74 74),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z332,Z3866,Z332,Z332⟩,⟨(R u96 Z1241 96),Z5328,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2027 u119 119),(R Z6206 u74 74),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z2891 u119 119),(R Z7043 u74 74),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z591,Z4795,Z591,Z591⟩,⟨(R u125 (R u89 Z1505 89) 125),Z5522,(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,⟨(R u75 Z2219 75),Z6457,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3092,(R Z7209 u74 74),Z3092,Z3092⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4998,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1654 96),Z5765,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2385 112),(R Z6752 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3403,Z7446,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3741,Z7660,(R u65 Z225 65)⟩,⟨(R u118 Z1125 118),Z5198,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1899,Z6062,Z1899,Z1899⟩,⟨Z2662,Z6943,Z2662,Z2662⟩⟩,⟨⟨Z356,Z4164,Z356,Z356⟩,⟨(R u89 Z1340 89),Z5360,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2064 112),Z6314,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2971 u50 50),Z7080,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z658,Z4825,Z658,Z658⟩,⟨(R u96 Z1547 96),Z5561,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2254 48),Z6540,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3181 u61 61),(R Z7235 u74 74),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5058,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1749,Z5816,Z1749,Z1749⟩,⟨(R u112 Z2429 112),Z6790,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3489,Z7476,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3533,Z7532,(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨Z1005,Z5088,Z1005,Z1005⟩,⟨Z1808,Z5862,Z1808,Z1808⟩,⟨(R u112 Z2478 112),Z6827,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z277,Z3820,Z7757,Z277⟩,⟨(R u55 Z1167 55),Z5254,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z1959,Z6121,Z1959,Z1959⟩,⟨(R u118 Z2777 118),Z6975,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4743,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1418 32),Z5399,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R (R Z2134 u73 73) u121 121),Z6370,(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3018,Z7131,Z3018,Z3018⟩⟩,⟨⟨(R Z720 u74 74),Z4899,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1600 96),Z5610,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u125 Z2327 125),Z6620,(R u125 Z2327 125),(R u125 Z2327 125)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7280 u74 74),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3635,Z7589,(R u75 (R u65 Z129 65) 75)⟩,⟨Z1034,Z5137,Z1034,Z1034⟩,⟨Z1845,Z5978,Z1845,Z1845⟩,⟨(R u113 Z2550 113),Z6867,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,Z3849,Z7830,Z300⟩,⟨(R u32 Z1206 32),Z5298,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u55 Z1996 55),(R Z6174 u74 74),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u55 Z2803 55),Z7010,(R u55 Z2803 55),(R u55 Z2803 55)⟩⟩,⟨⟨(R u75 Z557 75),Z4775,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1457 96),Z5423,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2183,Z6420,Z2183,Z2183⟩,⟨(R Z3048 u121 121),(R Z7192 u74 74),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z777,Z4942,Z777,Z777⟩,⟨(R u32 Z1640 32),Z5694,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2350 48),Z6724,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3359,Z7417,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z183,Z3670,Z7621,Z183⟩,⟨Z1071,Z5174,Z1071,Z1071⟩,⟨Z1867,Z6022,Z1867,Z1867⟩,⟨Z2628,(R Z6910 u74 74),Z2628,Z2628⟩⟩,⟨⟨Z341,Z3875,Z341,Z341⟩,⟨(R u96 Z1247 96),Z5333,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2032 48),(R Z6222 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2946,(R Z7047 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z618,Z4805,Z618,Z618⟩,⟨(R u125 (R u89 Z1510 89) 125),Z5528,(R u125 (R u89 Z1510 89) 125),(R u125 (R u89 Z1510 89) 125)⟩,⟨(R u75 Z2228 75),Z6462,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3101,(R Z7217 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z921,Z5014,Z921,Z921⟩,⟨(R u96 Z1658 96),Z5770,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2390 112),(R Z6757 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3437,Z7453,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3760,Z7667,(R u65 Z232 65)⟩,⟨(R u118 Z1131 118),Z5204,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z1918 u117 117),Z6070,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z2670,Z6949,Z2670,Z2670⟩⟩,⟨⟨Z375,Z4392,Z375,Z375⟩,⟨Z1360,Z5374,Z1360,Z1360⟩,⟨(R u112 Z2071 112),Z6322,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2988,Z7087,Z2988,Z2988⟩⟩,⟨⟨(R Z665 u73 73),Z4853,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1558 96),Z5565,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2261 48),Z6548,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u125 Z3190 125),(R Z7250 u74 74),(R u125 Z3190 125),(R u125 Z3190 125)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5065,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1759,Z5826,Z1759,Z1759⟩,⟨(R u112 Z2433 112),Z6796,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3496,Z7493,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3578,Z7543,(R u65 Z67 65)⟩,⟨Z1016,Z5105,Z1016,Z1016⟩,⟨Z1815,Z5879,Z1815,Z1815⟩,⟨(R u112 Z2482 112),Z6845,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z287,Z3825,Z7776,Z287⟩,⟨Z1185,Z5269,Z1185,Z1185⟩,⟨(R u118 Z1966 118),Z6132,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6992,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R u9 Z466 9),Z4752,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u32 Z1426 32),Z5404,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2145,Z6376,Z2145,Z2145⟩,⟨Z3030,Z7139,Z3030,Z3030⟩⟩,⟨⟨Z738,Z4911,Z738,Z738⟩,⟨(R u96 Z1604 96),Z5668,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2332,Z6644,Z2332,Z2332⟩,⟨Z3322,Z7401,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z159,Z3642,Z7595,Z159⟩,⟨Z1038,Z5147,Z1038,Z1038⟩,⟨Z1851,Z5984,Z1851,Z1851⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6891,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z320,Z3855,Z320,Z320⟩,⟨(R u32 Z1218 32),Z5305,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2010,(R Z6184 u74 74),Z2010,Z2010⟩,⟨(R u55 (R Z2813 u51 51) 55),Z7020,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4784,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R (R Z1489 u25 25) u61 61),Z5430,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R Z2187 u74 74),Z6428,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3054,(R Z7199 u74 74),Z3054,Z3054⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4950,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1645 96),Z5707,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2361 48),(R Z6731 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3384,Z7425,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z187,Z3703,Z7646,Z187⟩,⟨(R (R Z1091 u81 81) u117 117),Z5184,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1871,Z6042,Z1871,Z1871⟩,⟨Z2648,Z6932,Z2648,Z2648⟩⟩,⟨⟨Z347,Z3879,Z347,Z347⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5338,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2041 48),Z6296,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2956,Z7069,Z2956,Z2956⟩⟩,⟨⟨(R u9 Z624 9),Z4815,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1522 32),Z5543,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u75 Z2233 75),Z6468,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u125 Z3147 125),(R Z7221 u74 74),(R u125 Z3147 125),(R u125 Z3147 125)⟩⟩,⟨⟨Z927,Z5019,Z927,Z927⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5776,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2405 48),Z6779,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3455,Z7459,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3764,Z7685,(R u65 Z239 65)⟩,⟨Z1138,Z5213,Z1138,Z1138⟩,⟨Z1924,Z6080,Z1924,Z1924⟩,⟨Z2676,Z6953,Z2676,Z2676⟩⟩,⟨⟨Z380,Z4512,Z380,Z380⟩,⟨(R u89 Z1388 89),Z5378,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2083,Z6338,Z2083,Z2083⟩,⟨(R Z2994 u121 121),Z7098,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R Z670 u73 73),Z4863,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1572,Z5571,Z1572,Z1572⟩,⟨(R u112 Z2275 112),Z6570,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3234 u61 61),(R Z7257 u74 74),(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z971,Z5072,Z971,Z971⟩,⟨Z1763,Z5834,Z1763,Z1763⟩,⟨(R u48 Z2456 48),Z6803,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3503,Z7502,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3615,Z7554,(R u65 Z115 65)⟩,⟨Z1021,Z5109,Z1021,Z1021⟩,⟨Z1821,Z5955,Z1821,Z1821⟩,⟨(R u112 Z2487 112),Z6853,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z292,Z3829,Z7794,Z292⟩,⟨Z1195,Z5274,Z1195,Z1195⟩,⟨(R u118 Z1970 118),Z6140,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6998,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z475,Z4760,Z475,Z475⟩,⟨(R u96 Z1440 96),Z5409,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2159,Z6396,Z2159,Z2159⟩,⟨Z3034,Z7150,Z3034,Z3034⟩⟩,⟨⟨(R Z749 u11 11),Z4923,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u96 Z1608 96),Z5680,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u125 Z2337 125),Z6664,(R u125 Z2337 125),(R u125 Z2337 125)⟩,⟨Z3333,Z7405,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3649,Z7605,(R (R Z164 u2 2) u3 3)⟩,⟨Z1042,Z5153,Z1042,Z1042⟩,⟨Z1856,Z5996,Z1856,Z1856⟩,⟨(R u113 Z2558 113),Z6895,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3860,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1232 96),Z5312,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2021,(R Z6194 u74 74),Z2021,Z2021⟩,⟨(R u118 Z2878 118),(R Z7038 u74 74),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z579,Z4790,Z579,Z579⟩,⟨(R u125 Z1501 125),Z5505,(R u125 Z1501 125),(R u125 Z1501 125)⟩,⟨(R Z2212 u11 11),Z6444,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3077,(R Z7205 u74 74),Z3077,Z3077⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4975,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1650 96),Z5746,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2375 112),Z6741,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3394,Z7431,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z191,Z3713,Z7653,Z191⟩,⟨Z1101,Z5189,Z1101,Z1101⟩,⟨(R (R Z1893 u5 5) u33 33),Z6050,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6937,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨Z351,Z3883,Z351,Z351⟩,⟨(R Z1330 u25 25),Z5353,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u48 Z2048 48),Z6302,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2965,Z7074,Z2965,Z2965⟩⟩,⟨⟨(R u9 Z631 9),Z4819,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u32 Z1532 32),Z5550,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2247 48),Z6488,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u125 (R (R Z3156 u117 117) u121 121) 125),(R Z7229 u74 74),(R u125 (R (R Z3156 u117 117) u121 121) 125),(R u125 (R (R Z3156 u117 117) u121 121) 125)⟩⟩,⟨⟨(R Z933 u81 81),Z5043,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5792,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2409 48),Z6784,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3463,Z7466,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z262,Z3771,Z7739,Z262⟩,⟨Z1142,Z5227,Z1142,Z1142⟩,⟨(R Z1950 u54 54),Z6096,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2680,Z6961,Z2680,Z2680⟩⟩,⟨⟨Z391,Z4733,Z391,Z391⟩,⟨(R u89 Z1397 89),Z5387,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u9 Z2093 9),Z6350,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z2999,Z7105,Z2999,Z2999⟩⟩,⟨⟨Z688,Z4867,Z688,Z688⟩,⟨(R u32 Z1576 32),Z5576,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2285 112),Z6580,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3262 u119 119),(R Z7263 u74 74),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z984 u81 81),Z5076,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5848,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2465 48),Z6811,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3512,Z7506,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3524,Z7525,(R u65 Z24 65)⟩,⟨Z992,Z5085,Z992,Z992⟩,⟨Z1798,Z5858,Z1798,Z1798⟩,⟨(R u112 Z2475 112),Z6822,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3797,Z7748,(R (R Z270 u2 2) u5 5)⟩,⟨(R u55 Z1161 55),Z5242,(R u55 Z1161 55),(R u55 Z1161 55)⟩,⟨(R u118 Z1956 118),Z6116,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2774 118),Z6968,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z405,Z4740,Z405,Z405⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5395,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨(R Z2104 u33 33),Z6364,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3011,Z7112,Z3011,Z3011⟩⟩,⟨⟨Z697,Z4881,Z697,Z697⟩,⟨(R u32 Z1581 32),Z5585,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2313,Z6606,Z2313,Z2313⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7272 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,Z7571,(R u65 Z126 65)⟩,⟨Z1028,Z5130,Z1028,Z1028⟩,⟨Z1832,Z5970,Z1832,Z1832⟩,⟨(R u113 Z2513 113),Z6861,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z297,Z3843,Z7806,Z297⟩,⟨(R Z1200 u119 119),Z5291,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z1990,Z6158,Z1990,Z1990⟩,⟨(R u55 Z2796 55),Z7006,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R u75 Z548 75),Z4769,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1451 96),Z5416,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2170,Z6414,Z2170,Z2170⟩,⟨Z3045,(R Z7188 u74 74),Z3045,Z3045⟩⟩,⟨⟨(R u75 Z768 75),Z4937,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u32 Z1633 32),Z5689,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2343,Z6716,Z2343,Z2343⟩,⟨Z3351,Z7414,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z180,Z3663,Z7615,Z180⟩,⟨(R (R Z1067 u5 5) u17 17),Z5168,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1863,Z6008,Z1863,Z1863⟩,⟨(R u113 Z2616 113),(R Z6907 u74 74),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z333,Z3868,Z333,Z333⟩,⟨(R u96 Z1242 96),Z5330,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2028 u119 119),(R Z6208 u74 74),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u49 Z2895 49),(R Z7044 u74 74),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u75 Z599 75),Z4799,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u125 Z1507 125),Z5524,(R u125 Z1507 125),(R u125 Z1507 125)⟩,⟨(R u75 Z2224 75),Z6458,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3093,(R Z7212 u74 74),Z3093,Z3093⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5001,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1655 96),Z5766,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2386 112),(R Z6754 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3433,Z7447,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3756,Z7661,(R u65 Z226 65)⟩,⟨Z1126,Z5200,Z1126,Z1126⟩,⟨Z1901,Z6064,Z1901,Z1901⟩,⟨Z2663,Z6944,Z2663,Z2663⟩⟩,⟨⟨Z357,Z4236,Z357,Z357⟩,⟨(R u89 Z1342 89),Z5361,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2065 112),Z6316,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2984,Z7082,Z2984,Z2984⟩⟩,⟨⟨Z659,Z4828,Z659,Z659⟩,⟨(R u96 Z1548 96),Z5562,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2255 48),Z6542,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3182 u54 54) u61 61),(R Z7236 u74 74),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5059,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1751,Z5819,Z1751,Z1751⟩,⟨(R u112 Z2430 112),Z6791,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3491,Z7477,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3569,Z7537,(R u65 Z62 65)⟩,⟨Z1010,Z5092,Z1010,Z1010⟩,⟨Z1810,Z5865,Z1810,Z1810⟩,⟨(R u112 Z2479 112),Z6839,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z283,Z3821,Z7769,Z283⟩,⟨Z1175,Z5260,Z1175,Z1175⟩,⟨(R u118 Z1960 118),Z6122,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2778 118),Z6976,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R (R (R u9 Z429 9) u11 11) u25 25),Z4744,(R (R (R u9 Z429 9) u11 11) u25 25),(R (R (R u9 Z429 9) u11 11) u25 25)⟩,⟨(R u32 Z1419 32),Z5400,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R (R Z2135 u73 73) u121 121),Z6372,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z3021 u51 51),Z7134,(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z721,Z4900,Z721,Z721⟩,⟨(R u96 Z1601 96),Z5624,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u125 Z2329 125),Z6624,(R u125 Z2329 125),(R u125 Z2329 125)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7290 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,Z7590,(R u65 Z130 65)⟩,⟨Z1035,Z5140,Z1035,Z1035⟩,⟨Z1846,Z5980,Z1846,Z1846⟩,⟨(R u113 Z2551 113),Z6871,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z308,Z3850,Z308,Z308⟩,⟨(R u32 Z1209 32),Z5302,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u55 Z1997 55),(R Z6178 u74 74),(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u55 Z2807 55),Z7013,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R u75 Z558 75),Z4776,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1458 96),Z5424,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2184 u74 74),Z6422,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3049 u121 121),(R Z7193 u74 74),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4943,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1642 32),Z5702,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2352 48),Z6725,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3372,Z7420,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z184,Z3672,Z7643,Z184⟩,⟨Z1076,Z5177,Z1076,Z1076⟩,⟨Z1868,Z6024,Z1868,Z1868⟩,⟨Z2645,(R Z6911 u74 74),Z2645,Z2645⟩⟩,⟨⟨Z342,Z3876,Z342,Z342⟩,⟨(R u89 Z1281 89),Z5334,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2035 48),(R Z6224 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2947,(R Z7050 u74 74),Z2947,Z2947⟩⟩,⟨⟨(R u9 Z619 9),Z4807,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u125 (R u89 Z1511 89) 125),Z5529,(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,⟨Z2229,Z6464,Z2229,Z2229⟩,⟨Z3103,(R Z7218 u74 74),Z3103,Z3103⟩⟩,⟨⟨Z922,Z5016,Z922,Z922⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5772,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2401,(R Z6758 u74 74),Z2401,Z2401⟩,⟨Z3451,Z7454,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3761,Z7670,(R u65 Z233 65)⟩,⟨Z1133,Z5206,Z1133,Z1133⟩,⟨(R Z1920 u117 117),Z6074,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2673,Z6950,Z2673,Z2673⟩⟩,⟨⟨Z377,Z4396,Z377,Z377⟩,⟨(R (R Z1381 u11 11) u25 25),Z5375,(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R u112 Z2073 112),Z6324,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2990,Z7088,Z2990,Z2990⟩⟩,⟨⟨(R Z666 u73 73),Z4859,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1559 96),Z5568,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2269 112),Z6558,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u125 (R u118 Z3192 118) 125),(R Z7251 u74 74),(R u125 (R u118 Z3192 118) 125),(R u125 (R u118 Z3192 118) 125)⟩⟩,⟨⟨Z967,Z5067,Z967,Z967⟩,⟨Z1760,Z5827,Z1760,Z1760⟩,⟨(R u112 Z2434 112),Z6797,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3498,Z7494,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3579,Z7544,(R u65 Z68 65)⟩,⟨Z1017,Z5106,Z1017,Z1017⟩,⟨Z1817,(R Z5887 u74 74),Z1817,Z1817⟩,⟨(R u112 Z2483 112),Z6846,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z289,Z3826,Z7779,Z289⟩,⟨Z1186,Z5270,Z1186,Z1186⟩,⟨(R u118 Z1967 118),Z6134,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6993,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R u9 Z469 9),Z4753,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1430 32),Z5405,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2146,Z6378,Z2146,Z2146⟩,⟨Z3031,Z7142,Z3031,Z3031⟩⟩,⟨⟨(R Z745 u11 11),Z4916,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u96 Z1605 96),Z5669,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u125 Z2333 125),Z6645,(R u125 Z2333 125),(R u125 Z2333 125)⟩,⟨Z3326,Z7402,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z160,Z3644,Z7597,Z160⟩,⟨Z1039,Z5148,Z1039,Z1039⟩,⟨Z1852,Z5990,Z1852,Z1852⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6892,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3856,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1219 32),Z5306,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2014,(R Z6185 u74 74),Z2014,Z2014⟩,⟨Z2840,Z7024,Z2840,Z2840⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4785,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u89 Z1497 89),Z5464,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R Z2188 u74 74),Z6438,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3060,(R Z7200 u74 74),Z3060,Z3060⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4952,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1646 96),Z5720,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2362 48),Z6733,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3385,Z7426,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z188,Z3706,Z7649,Z188⟩,⟨(R (R Z1093 u81 81) u117 117),Z5185,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z1873,Z6044,Z1873,Z1873⟩,⟨(R (R Z2649 u50 50) u51 51),Z6933,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z348,Z3880,Z348,Z348⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5339,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2044 48),Z6298,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2958,Z7070,Z2958,Z2958⟩⟩,⟨⟨(R u9 Z625 9),Z4816,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1523 32),Z5547,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u75 Z2235 75),Z6470,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u125 (R (R Z3152 u117 117) u121 121) 125),(R Z7224 u74 74),(R u125 (R (R Z3152 u117 117) u121 121) 125),(R u125 (R (R Z3152 u117 117) u121 121) 125)⟩⟩,⟨⟨(R Z930 u81 81),Z5020,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1712,Z5784,Z1712,Z1712⟩,⟨(R u48 Z2406 48),Z6780,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3456,Z7461,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z244,Z3765,Z7733,Z244⟩,⟨(R u118 Z1139 118),Z5217,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1925,Z6089,Z1925,Z1925⟩,⟨Z2677,Z6956,Z2677,Z2677⟩⟩,⟨⟨Z382,Z4596,Z382,Z382⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5379,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨Z2086,Z6340,Z2086,Z2086⟩,⟨(R Z2995 u121 121),Z7099,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z676,Z4864,Z676,Z676⟩,⟨(R u32 Z1573 32),Z5573,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2279 112),Z6572,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u125 Z3249 125),(R Z7258 u74 74),(R u125 Z3249 125),(R u125 Z3249 125)⟩⟩,⟨⟨Z972,Z5073,Z972,Z972⟩,⟨Z1765,Z5836,Z1765,Z1765⟩,⟨(R u48 Z2457 48),Z6804,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3505,Z7503,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3616,Z7555,(R u75 (R u65 Z116 65) 75)⟩,⟨Z1022,Z5111,Z1022,Z1022⟩,⟨Z1822,Z5956,Z1822,Z1822⟩,⟨(R u49 Z2499 49),Z6854,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z293,Z3830,Z7797,Z293⟩,⟨(R Z1196 u119 119),Z5275,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z1972,Z6142,Z1972,Z1972⟩,⟨(R u55 Z2789 55),Z6999,(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨Z478,Z4761,Z478,Z478⟩,⟨(R u96 Z1444 96),Z5412,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2164,Z6402,Z2164,Z2164⟩,⟨Z3035,Z7152,Z3035,Z3035⟩⟩,⟨⟨(R u75 Z761 75),Z4927,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1627 32),Z5681,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u125 Z2338 125),Z6666,(R u125 Z2338 125),(R u125 Z2338 125)⟩,⟨Z3335,Z7408,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3651,Z7606,(R (R Z165 u2 2) u3 3)⟩,⟨Z1044,Z5156,Z1044,Z1044⟩,⟨Z1857,Z5998,Z1857,Z1857⟩,⟨(R u113 Z2603 113),(R Z6902 u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z328,Z3861,Z328,Z328⟩,⟨(R u96 Z1235 96),Z5313,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2024 u119 119),(R Z6198 u74 74),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u118 Z2879 118),(R Z7039 u74 74),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z585,Z4791,Z585,Z585⟩,⟨(R u125 Z1502 125),Z5511,(R u125 Z1502 125),(R u125 Z1502 125)⟩,⟨(R Z2214 u11 11),Z6453,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3078,(R Z7206 u74 74),Z3078,Z3078⟩⟩,⟨⟨Z883,Z4981,Z883,Z883⟩,⟨(R u96 Z1651 96),Z5749,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2376 112),(R Z6749 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3395,Z7432,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z192,Z3715,Z7654,Z192⟩,⟨(R Z1119 u54 54),Z5192,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R (R Z1894 u5 5) u33 33),Z6053,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2659,Z6938,Z2659,Z2659⟩⟩,⟨⟨Z352,Z3885,Z352,Z352⟩,⟨(R u89 Z1335 89),Z5355,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2050 48),Z6304,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2967 u50 50),Z7075,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z634,Z4820,Z634,Z634⟩,⟨(R u32 Z1533 32),Z5551,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2248 48),Z6534,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u125 (R (R Z3157 u117 117) u121 121) 125),(R Z7230 u74 74),(R u125 (R (R Z3157 u117 117) u121 121) 125),(R u125 (R (R Z3157 u117 117) u121 121) 125)⟩⟩,⟨⟨(R Z934 u81 81),Z5052,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5801,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2410 48),Z6785,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3465,Z7468,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z263,Z3773,Z7741,Z263⟩,⟨Z1148,Z5229,Z1148,Z1148⟩,⟨Z1951,(R Z6102 u74 74),Z1951,Z1951⟩,⟨(R u55 (R u49 Z2693 49) 55),Z6962,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩⟩,⟨⟨Z392,Z4734,Z392,Z392⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5390,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨Z2095,Z6352,Z2095,Z2095⟩,⟨Z3002,Z7108,Z3002,Z3002⟩⟩,⟨⟨Z692,Z4868,Z692,Z692⟩,⟨(R u32 Z1577 32),Z5581,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2286 112),Z6592,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3264,(R Z7265 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R Z985 u81 81),Z5078,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5849,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2471 48),Z6816,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3515,Z7509,Z3515,Z3515⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36392 ok36392)
