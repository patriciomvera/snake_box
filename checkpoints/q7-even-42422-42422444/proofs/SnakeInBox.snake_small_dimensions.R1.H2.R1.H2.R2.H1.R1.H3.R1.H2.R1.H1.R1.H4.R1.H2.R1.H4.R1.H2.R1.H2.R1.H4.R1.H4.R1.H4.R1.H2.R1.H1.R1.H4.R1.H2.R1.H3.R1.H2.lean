import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s19618 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 7453367404769078444074) (lf 1106053) (lf 1106053)) (lf 131404458745999) (lf 9150666052578913616040) (lf 693631316348059660)) (node (node (lf 1171471) (lf 1071972167954841682) (lf 1171471) (lf 1171471)) (lf 105015911211163) (lf 16980484285) (lf 738668412401909774)) (node (lf 101165338640532) (lf 13490512009) (lf 3309929) (lf 8560172038198548529174)) (node (lf 92919941079177) (lf 12544200349672429731860) (lf 7748371176069194350600) (lf 765702104525652004))) (node (node (node (lf 11208302727) (lf 8707908131370195288106) (lf 11208302727) (lf 11208302727)) (lf 16174686353) (lf 9298240007368015970476) (lf 8707610877302113878028)) (node (lf 10035244966473436872716) (lf 12819325103) (lf 3522833) (lf 7748542316153569624078)) (node (lf 86321998758028) (lf 1053962173398212802) (lf 7379472327789397770256) (lf 82471560331286)) (node (lf 1400875) (lf 5973401625) (lf 7748398197666958622728) (lf 8707773020082839044132))) (node (node (node (lf 110511187370117) (lf 1044942873609175108) (lf 110511187370117) (lf 110511187370117)) (lf 1482901) (lf 62129856946281) (lf 891789700221157388)) (node (lf 117108525670533) (lf 1614019) (lf 3227943) (lf 8781388850795878055956)) (node (lf 29140078370853) (lf 61028197556295) (lf 7600977394952135344186) (lf 765696606967513114)) (node (lf 97318390292621) (lf 1876163) (lf 8560235080896750436360) (lf 7231889380094826070054))) (node (node (node (lf 1155085) (lf 1071965570885075014) (lf 1155085) (lf 1155085)) (lf 8120639513) (lf 138555109834932) (lf 6124994650483552600078)) (node (lf 118209782161559) (lf 179226167279687) (lf 3227975) (lf 945837293527777300)) (node (lf 161631833489447) (lf 1695889) (lf 639585921796259848) (lf 1071941381897699354)) (node (lf 61026049810471) (lf 15638257831) (lf 6051198665889813790732) (lf 8560199068592405823526)))) (node (node (node (node (lf 10000343173) (lf 882798993640816682) (lf 10000343173) (lf 10000343173)) (lf 8781505959783715618958) (lf 16040943819) (lf 7231862344203410636812)) (node (node (lf 3154370575) (lf 1062977063596425320) (lf 3154370575) (lf 3154370575)) (lf 12685107381) (lf 2089150) (lf 747675611656667150)) (node (lf 102815008792731) (lf 15638012041) (lf 3244399) (lf 7453376400973216923670)) (node (lf 101716168335497) (lf 14295802005) (lf 738665113598590984) (lf 8560172045895129923620))) (node (node (node (lf 13355835527) (lf 1062942978467528746) (lf 13355835527) (lf 13355835527)) (lf 1523892) (lf 69826572574799) (lf 7231889365801174908940)) (node (lf 97316511015049) (lf 12819292319) (lf 3211543) (lf 945833995261329422)) (node (lf 1302559) (lf 59928551710733) (lf 7379472334386467536924) (lf 8560027925209495666714)) (node (lf 129205167038635) (lf 50033349713947) (lf 765686711631298568) (lf 8560235096289913225252))) (node (node (node (lf 7379454317793767399558) (lf 1071964471373447236) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1499191) (lf 16175194289) (lf 945832895481266188)) (node (lf 954862087519273109) (lf 1613893) (lf 3309867) (lf 765693308701065236)) (node (lf 160532187676709) (lf 13893197967) (lf 9371873843126332932172) (lf 7748524308352129875994)) (node (lf 130303739125901) (lf 128658297356482) (lf 1044909888528777224) (lf 8707628905994274553894))) (node (node (node (lf 42334217707533) (lf 945866980610162762) (lf 42334217707533) (lf 42334217707533)) (lf 16711622839) (lf 8121147479) (lf 6125012664882062114830)) (node (lf 819742003801809030) (lf 7896134315035445444742) (lf 3244363) (lf 1062930884108058644)) (node (lf 819750800968704134) (lf 1974473) (lf 7231799291609604079624) (lf 7305658340891777351716)) (node (lf 131403519221931) (lf 1071984270166769830) (lf 666609718852222988) (lf 8560235097389424853030)))) (node (node (node (node (lf 11074117765) (lf 891806192895574058) (lf 11074117765) (lf 11074117765)) (lf 11879702701) (lf 1941613) (lf 8781388846397831544844)) (node (lf 113809185431687) (lf 12685058221) (lf 3482023) (lf 765690009897746446)) (node (lf 119857371906203) (lf 1486237360290627659) (lf 3506553) (lf 8560235088593331830806)) (node (lf 128104984289445) (lf 47834326425623) (lf 7453232278088559411208) (lf 882795695105933348))) (node (node (node (lf 7305658333200028598407) (lf 93466676609066) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12416622757) (lf 1648379043718479918) (lf 8707628891700623392780)) (node (lf 11879456905) (lf 17114325151) (lf 3490073) (lf 1062927585573175310)) (node (lf 105014031999119) (lf 13758980237) (lf 9371729708147047514152) (lf 738675009471676442)) (node (lf 128655344107691) (lf 14698561690) (lf 882780301674709000) (lf 945846089889234980))) (node (node (node (lf 352269) (lf 909835984299442246) (lf 352269) (lf 352269)) (lf 12416639127) (lf 1007735) (lf 1044912087552032780)) (node (lf 30238650343447) (lf 178126521466949) (lf 3350935) (lf 7453376399873705295892)) (node (lf 99517413499013) (lf 131405532717255) (lf 6051162634893771505672) (lf 909811795312066586)) (node (lf 103915460010125) (lf 15638241445) (lf 5682236762817187397644) (lf 8560172046994641551398))) (node (node (node (lf 95118293082253) (lf 1062960570922008650) (lf 95118293082253) (lf 95118293082253)) (lf 12416524441) (lf 7986667575) (lf 6272631653468280750094)) (node (lf 1253401) (lf 1646665) (lf 3424599) (lf 693636814174634006)) (node (lf 1035927981531652230) (lf 5839167571) (lf 6272586614173472079880) (lf 747687706284572708)) (node (lf 105015105904807) (lf 1621361843598065704) (lf 6051225687487578062860) (lf 1044926380934758438)))) (node (node (node (node (lf 13221798021) (lf 909820591136653354) (lf 13221798021) (lf 13221798021)) (lf 11879686289) (lf 139104127639725) (lf 7231871351402665394188)) (node (lf 927837190414786694) (lf 16980091053) (lf 3211529) (lf 7453376396575170412558)) (node (lf 86322065875085) (lf 129207314800843) (lf 981891932693938220) (lf 1044917584841736214)) (node (lf 8560081976655523119240) (lf 14430126278) (lf 747672312853348360) (lf 891802894092255268))) (node (node (node (lf 1188989886728962057) (lf 909834884787814468) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 12685058197) (lf 8855513644349823500462) (lf 7453367388276404027404)) (node (lf 1243039680132513813) (lf 1548473) (lf 3309861) (lf 675621315885056020)) (node (lf 104464276177038) (lf 15906480325) (lf 9371765740242601426990) (lf 747682208726433818)) (node (lf 59926403964965) (lf 6376054863) (lf 891787501197901832) (lf 1062939680201080868))) (node (node (node (lf 614415) (lf 1044943973120802886) (lf 614415) (lf 614415)) (lf 12282290327) (lf 16711852213) (lf 6272559595874242691086)) (node (lf 1252047979033067543) (lf 8412670170696942895236) (lf 3293509) (lf 909808496508747796)) (node (lf 1026919682362613892) (lf 1071970524325265550) (lf 630578722541502472) (lf 1044919784133427226)) (node (lf 8707709976289488486564) (lf 1876165) (lf 7305550241306580729868) (lf 882796794617561126))) (node (node (node (lf 918820095555379332) (lf 1044950570190569554) (lf 918820095555379332) (lf 918820095555379332)) (lf 12685107355) (lf 16712007864) (lf 8560027918612425900046)) (node (lf 101715094462601) (lf 57729259970569) (lf 3440993) (lf 8781415873493153955862)) (node (lf 57727112241161) (lf 119860996235458) (lf 6272631650169745866760) (lf 7748398213060121411620)) (node (lf 131404458746027) (lf 9150666052579048063176) (lf 7305604284502109274124) (lf 1062940779712708646))))) (node (node (node (node (node (lf 1597575) (lf 8707746001783609655338) (lf 1597575) (lf 1597575)) (lf 7010555477762724118670) (lf 16040960235) (lf 693631316616495116)) (node (node (lf 5301739535) (lf 1071972168223277138) (lf 5301739535) (lf 5301739535)) (lf 12550758555) (lf 16980476092) (lf 6272640660667535507470)) (node (lf 101165338640520) (lf 128106595147913) (lf 3342697) (lf 8781532967083465801750)) (node (lf 128104447402149) (lf 14295916741) (lf 8560027915313891016712) (lf 765702104794087460))) (node (node (node (lf 13355786375) (lf 1044928579958013994) (lf 13355786375) (lf 13355786375)) (lf 12550856885) (lf 9298226494919463764140) (lf 8781397853597086302220)) (node (lf 79724190736521) (lf 12819325087) (lf 3195157) (lf 909805197973864462)) (node (lf 103364630364308) (lf 1679437) (lf 7379454317788934766616) (lf 6272631660065350516762)) (node (lf 3154485291) (lf 5973385241) (lf 8560054936911655288840) (lf 8781559996377811468324))) (node (node (node (lf 6198790635083801870468) (lf 1044942873877610564) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12416622757) (lf 132507192107185) (lf 7748542315054057996300)) (node (lf 117110136348821) (lf 1630403) (lf 3260711) (lf 738671710936793108)) (node (lf 1315079681447624741) (lf 61028197523471) (lf 8855365006862502707272) (lf 765696607235948570)) (node (lf 130304007577771) (lf 1925351) (lf 945830696458010632) (lf 7305676356389798494246))) (node (node (node (lf 3020038157) (lf 1071965571153510470) (lf 3020038157) (lf 3020038157)) (lf 12416639157) (lf 136354744402100) (lf 675618017350172686)) (node (lf 100615985488007) (lf 179226167328839) (lf 3260743) (lf 945837293796212756)) (node (lf 161631833538599) (lf 1679561) (lf 639585922064695304) (lf 84670583586842)) (node (lf 61026049777679) (lf 16040911047) (lf 6272559594774731063308) (lf 8781559997477323096102)))) (node (node (node (node (lf 11074084997) (lf 7453376411968333201450) (lf 11074084997) (lf 11074084997)) (lf 8781505959233624260750) (lf 16040943787) (lf 7453223273088327909388)) (node (node (lf 5301854223) (lf 127551537070184) (lf 5301854223) (lf 5301854223)) (lf 12685107373) (lf 17114710206) (lf 7231889366900686536718)) (node (lf 120409073885339) (lf 1044945627757707400) (lf 3285391) (lf 7748542320551616135190)) (node (lf 128105521160359) (lf 117112082825364) (lf 738665113867026440) (lf 8707745998485074772004))) (node (node (node (lf 11208417415) (lf 1062942978735964202) (lf 11208417415) (lf 11208417415)) (lf 1523894) (lf 69826572574767) (lf 7305676342096147333132)) (node (lf 9731956873) (lf 17114325175) (lf 3277079) (lf 1044913186795225102)) (node (lf 17044242358287) (lf 59928551661581) (lf 7379454321087469649950) (lf 8707601877799440515098)) (node (lf 129205167055019) (lf 67626072694811) (lf 7453367386077380771848) (lf 8707809048879858073636))) (node (node (node (lf 7379454317793767399556) (lf 1071964471641882692) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 65424633159703) (lf 16175177961) (lf 945832895749701644)) (node (lf 954862087250813060) (lf 1459212463857270853) (lf 3506485) (lf 8781532965983954173972)) (node (lf 99517413531813) (lf 16040714439) (lf 945833995731091470) (lf 891797396534116378)) (node (lf 97318390243469) (lf 15906709733) (lf 1062924286769856520) (lf 8781415882289246978086))) (node (node (node (lf 42334217805837) (lf 1044946172144058442) (lf 42334217805837) (lf 42334217805837)) (lf 12416622761) (lf 8121147447) (lf 6272586617472006963214)) (node (lf 963857191877664902) (lf 8486430125394151096454) (lf 3293515) (lf 1071938083362816020)) (node (lf 1035927981531660455) (lf 1646737) (lf 7748308125674411048968) (lf 7748380198661611896868)) (node (lf 97318524477583) (lf 1908841) (lf 6051207673089068548108) (lf 945847189132427302)))) (node (node (node (node (lf 13221601413) (lf 8560199070791429079082) (lf 13221601413) (lf 13221601413)) (lf 11879702697) (lf 62129722466349) (lf 738667312621846540)) (node (lf 113811198828687) (lf 12685058205) (lf 3514795) (lf 765690010166181902)) (node (lf 119859250954395) (lf 120410416455883) (lf 3187075) (lf 8707809041183276679190)) (node (lf 128105521160357) (lf 65426780905495) (lf 7748380183268449107976) (lf 7453376408669798318116))) (node (node (node (lf 1122313) (lf 7453376426261984362564) (lf 1122313) (lf 1122313)) (lf 12416622741) (lf 1648386740299874350) (lf 8781415867995595816972)) (node (lf 1220629) (lf 1564861) (lf 3178789) (lf 1071934784559497230)) (node (lf 87421510402190) (lf 130305886871749) (lf 7600959370658021179432) (lf 6272640667264605274138)) (node (lf 128655344124075) (lf 14698496154) (lf 882780301943144456) (lf 1044925281423130660))) (node (node (node (lf 614413) (lf 909835984567877702) (lf 614413) (lf 614413)) (lf 101717107859607) (lf 974931) (lf 1062926485793112076)) (node (lf 47832447000599) (lf 117111747289221) (lf 3178821) (lf 8781541973183208931348)) (node (lf 810742502202318980) (lf 113813078204559) (lf 6272523563778688778248) (lf 945840592062660634)) (node (lf 130304812884133) (lf 1941733) (lf 6051171644292049518604) (lf 8707745999584586399782))) (node (node (node (lf 112710479093893) (lf 1071967769908330570) (lf 112710479093893) (lf 112710479093893)) (lf 16711622809) (lf 2039929) (lf 7231862345302922264590)) (node (lf 13745439023113) (lf 57729259987013) (lf 3490135) (lf 8781388851895389683734)) (node (lf 1384489) (lf 6107619411) (lf 7748326140072920563720) (lf 7231889378995314442276)) (node (lf 96218744414351) (lf 136904835915945) (lf 6125012663782550487052) (lf 1044926381203193894)))) (node (node (node (node (lf 7231862348606289805445) (lf 909820591405088810) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16174686381) (lf 139104396091565) (lf 7453232280287582666764)) (node (lf 927837191354318991) (lf 16980091037) (lf 3293449) (lf 7748524301755060109326)) (node (lf 103914386186389) (lf 981897982156300482) (lf 981891933230809140) (lf 1044917585110171670)) (node (lf 8560118005452542083208) (lf 14430126230) (lf 747672313121783816) (lf 891802894360690724))) (node (node (node (lf 84122371432583) (lf 909834885056249924) (lf 84122371432583) (lf 84122371432583)) (lf 1548469) (lf 9372026984762365821102) (lf 882782500697964556)) (node (lf 99516339658901) (lf 1548465) (lf 3326245) (lf 675621316153491476)) (node (lf 270361) (lf 15906480269) (lf 7600959373956556062766) (lf 7231889373497756303386)) (node (lf 59926403964941) (lf 12987084340327049003040) (lf 8560199052099731406856) (lf 1071946879187402788))) (node (node (node (lf 352283) (lf 1044943973389238342) (lf 352283) (lf 352283)) (lf 105015642742935) (lf 16980287669) (lf 7748299121773691174926)) (node (lf 1252047979033116695) (lf 8412670172895966150788) (lf 3342661) (lf 909808496777183252)) (node (lf 1026919682631049348) (lf 1695949) (lf 630578722809937928) (lf 1062934182374506522)) (node (lf 8707709976289488486540) (lf 1876133) (lf 7453124193896525578252) (lf 891803993603883046))) (node (node (node (lf 918828891648401540) (lf 1044950570459005010) (lf 918828891648401540) (lf 918828891648401540)) (lf 103916399583387) (lf 8389615707) (lf 8707601871202370748430)) (node (lf 101715094446217) (lf 13490512069) (lf 3514795) (lf 765694407944257558)) (node (lf 57727112224777) (lf 119861130453186) (lf 7231862342004387381256) (lf 8560054952304818077732)) (node (lf 131403384971407) (lf 9150666052579048063144) (lf 7748326142271943819276) (lf 1071947978699030566))))) (node (node (node (node (node (lf 13020217476) (lf 8781532978078582079530) (lf 13020217476) (lf 13020217476)) (lf 8781505959783715651750) (lf 15906726091) (lf 6125057699778824273932)) (node (node (lf 43432789811215) (lf 115456909164626) (lf 43432789811215) (lf 43432789811215)) (lf 855787295844155546) (lf 69827243729007) (lf 7453232281387094294542)) (node (lf 101165338624136) (lf 15638012101) (lf 3244397) (lf 882787998256103446)) (node (lf 97318121824393) (lf 117112149942421) (lf 8707601867903835865096) (lf 7453367401470543560740))) (node (node (node (lf 10134610055) (lf 1044928580226449450) (lf 10134610055) (lf 10134610055)) (lf 12483739828) (lf 9298240007367613317292) (lf 747674511876603916)) (node (lf 97316511015053) (lf 17114325179) (lf 3293461) (lf 909805198242299918)) (node (lf 103364630364300) (lf 59928551710789) (lf 9371702677753190219800) (lf 7231862351899992031258)) (node (lf 1342104577880981547) (lf 8120901657) (lf 8781415865796572561416) (lf 909817292601770020))) (node (node (node (lf 7379454313395251101828) (lf 1062957272118689860) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12685058213) (lf 16175194345) (lf 909804098462236684)) (node (lf 810733705035423876) (lf 1663171) (lf 3309863) (lf 7453250299084138692628)) (node (lf 160531650773029) (lf 13893198023) (lf 9371873840927309676616) (lf 882790197279359002)) (node (lf 95119232770189) (lf 1892547) (lf 945830696726446088) (lf 7453250308979743342630))) (node (node (node (lf 5167521805) (lf 108859839397958) (lf 5167521805) (lf 5167521805)) (lf 12416639145) (lf 138553767657652) (lf 675618017618608142)) (node (lf 118208171532423) (lf 118211393167559) (lf 3293511) (lf 1044916485330108436)) (node (lf 100617059377319) (lf 1974477) (lf 666607519560531976) (lf 6272640672762163413028)) (node (lf 97318524510375) (lf 16040911015) (lf 8707529812508821061644) (lf 909818392113397798)))) (node (node (node (node (lf 13221568645) (lf 7748524317148222898218) (lf 13221568645) (lf 13221568645)) (lf 3288719377) (lf 15772246187) (lf 7748371178268217606156)) (node (node (lf 5301985295) (lf 129750560325740) (lf 5301985295) (lf 5301985295)) (lf 12685107357) (lf 1056889) (lf 7453250295785603809294)) (node (lf 120409073901723) (lf 1663051) (lf 3252619) (lf 909809596020375574)) (node (lf 128104447402121) (lf 1761367) (lf 6272640657369000624136) (lf 8781532974780047196196))) (node (node (node (lf 13355901063) (lf 1071950177722286122) (lf 13355901063) (lf 13355901063)) (lf 1482805) (lf 62129856700463) (lf 7453250294686092181516)) (node (lf 11879456911) (lf 12819226783) (lf 3293463) (lf 1044913187063660558)) (node (lf 87421577519247) (lf 13758980293) (lf 9371873817837565493278) (lf 8781388854094412939290)) (node (lf 102266259734699) (lf 120410684874907) (lf 7748515291257270468616) (lf 8781596025174830497828))) (node (node (node (lf 122893) (lf 107760327770180) (lf 122893) (lf 122893)) (lf 11437512784544570728470) (lf 132507057856689) (lf 8707908114877520871436)) (node (lf 954862087519248516) (lf 178125984563269) (lf 3473719) (lf 882786898744475668)) (node (lf 95119098552453) (lf 13893165199) (lf 945838393777602582) (lf 891797396802551834)) (node (lf 130304007577765) (lf 1908965) (lf 1062924287038291976) (lf 765703204037279782))) (node (node (node (lf 86321394720901) (lf 1044946172412493898) (lf 86321394720901) (lf 86321394720901)) (lf 12416622745) (lf 8523800663) (lf 693632415859687438)) (node (lf 963870386017198214) (lf 8486466154191170060422) (lf 3490133) (lf 81372048703508)) (node (lf 1035923583082487942) (lf 1974417) (lf 675614718815289352) (lf 8707610890496253411364)) (node (lf 131403519221927) (lf 1621361844068098088) (lf 8707538819708075819020) (lf 945847189400862758)))) (node (node (node (node (lf 11074183301) (lf 8707773023381373927466) (lf 11074183301) (lf 11074183301)) (lf 11879702673) (lf 1639371844329504812) (lf 738667312890281996)) (node (lf 783713206245908614) (lf 16980091061) (lf 3547567) (lf 882783600209592334)) (node (lf 119859250970779) (lf 129206509478091) (lf 3219847) (lf 945838393039405078)) (node (lf 128104984289417) (lf 103367511432038939215151126) (lf 8560036922513145774088) (lf 7748524313849688014884))) (node (node (node (lf 1188972293469110281) (lf 891820486278299716) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 1515701) (lf 9372026984762366017742) (lf 765688910386118668)) (node (lf 46732801155093) (lf 1564857) (lf 3195173) (lf 1071934784827932686)) (node (lf 104464276209814) (lf 112713566560397) (lf 8855337967672552390696) (lf 8560036932408750424090)) (node (lf 1417261) (lf 120410617757850) (lf 7453376393276635529224) (lf 1044925281691566116))) (node (node (node (lf 221199) (lf 945864781318471750) (lf 221199) (lf 221199)) (lf 12819292327) (lf 1007699) (lf 1062926486061547532)) (node (lf 47832447049751) (lf 8412670172896167502018) (lf 3195205) (lf 891794097999233044)) (node (lf 1026919682631073957) (lf 131405532717199) (lf 7748263089678137262088) (lf 945840592331096090)) (node (lf 130304812884109) (lf 15906676933) (lf 6124958620587021942796) (lf 8781532975879558823974))) (node (node (node (lf 112711552966797) (lf 1071967770176766026) (lf 112711552966797) (lf 112711552966797)) (lf 1531963) (lf 13872528070710259286072) (lf 7453223274187839537166)) (node (lf 84628054252200188107210772) (lf 40136939708425) (lf 3539287) (lf 738672810448420886)) (node (lf 22542605918217) (lf 120410953392339) (lf 693629117324804104) (lf 7305676355290286866468)) (node (lf 131403384971431) (lf 136905372803241) (lf 6272586616372495335436) (lf 8781713119864653971494)))) (node (node (node (node (lf 9597689991) (lf 945849388155682858) (lf 9597689991) (lf 9597689991)) (lf 11879653521) (lf 9298240007368016167116) (lf 7748380185467472363532)) (node (lf 927837191354310790) (lf 4228309039) (lf 3326217) (lf 891790799464349710)) (node (lf 103914386186381) (lf 1053955576194228418) (lf 7379400270195359711248) (lf 1071939182606008342)) (node (lf 8560118009301034123400) (lf 14430027926) (lf 7231889363602151653384) (lf 7748542328248197529636))) (node (node (node (lf 110511187370119) (lf 945863681806843972) (lf 110511187370119) (lf 110511187370119)) (lf 12148056213) (lf 9372026984762097385646) (lf 882782500966400012)) (node (lf 117108257235077) (lf 1515697) (lf 3162407) (lf 693635714394570772)) (node (lf 270353) (lf 130305886822541) (lf 8855337970971087274030) (lf 7305676349792728727578)) (node (lf 59926403915789) (lf 1892581) (lf 909801899438981128) (lf 1071946879455838244))) (node (node (node (lf 614427) (lf 1062958371630317638) (lf 614427) (lf 614427)) (lf 855785096552431766) (lf 138555109966036) (lf 666610818095415310)) (node (lf 100615985504407) (lf 1630279) (lf 3162439) (lf 8707809040083765051412)) (node (lf 1368103) (lf 1695945) (lf 6051171642093026263048) (lf 1062934182642941978)) (node (lf 8707709976289488437388) (lf 16040927463) (lf 639588120819515404) (lf 891803993872318502))) (node (node (node (lf 918828892453732493) (lf 1062964968700084306) (lf 918828892453732493) (lf 918828892453732493)) (lf 12819325099) (lf 8523833403) (lf 8781388847497343172622)) (node (lf 828746454143238280) (lf 128106595147973) (lf 3178857) (lf 765694408212693014)) (node (lf 97318121824421) (lf 1744981) (lf 7305649318299359805448) (lf 8707628904894762926116)) (node (lf 105015105872015) (lf 8855486620552901755048) (lf 8707556834106585333772) (lf 1071947978967466022))))) (node (node (node (node (node (lf 9463472261) (lf 882798993372381226) (lf 9463472261) (lf 9463472261)) (lf 8781442908838841073806) (lf 15906726059) (lf 6272631652368769122316)) (node (node (lf 43433863553039) (lf 1062977063327989864) (lf 43433863553039) (lf 43433863553039)) (lf 4094074925) (lf 2089198) (lf 747675611388231694)) (node (lf 1269787) (lf 128106595131529) (lf 3211631) (lf 882787998524538902)) (node (lf 128104984289447) (lf 14295916693) (lf 8781388844198808289288) (lf 7748515306650433257508))) (node (node (node (lf 11208351879) (lf 8781713122063677227050) (lf 11208351879) (lf 11208351879)) (lf 1491124) (lf 1957999) (lf 747674512145039372)) (node (lf 9731956877) (lf 12819292335) (lf 3162391) (lf 945833994992893966)) (node (lf 103364630315148) (lf 42336231399437) (lf 9371729699350954491928) (lf 7748371185964799000602)) (node (lf 102816082665643) (lf 1794139) (lf 765686711362863112) (lf 909817292870205476))) (node (node (node (lf 7379454317793297612932) (lf 1062957272387125316) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12148056213) (lf 132507192074417) (lf 909804098730672140)) (node (lf 954848893111279748) (lf 1728707) (lf 3326247) (lf 765693308432629780)) (node (lf 160532187643941) (lf 16040714443) (lf 9372026963314640552008) (lf 882790197547794458)) (node (lf 130303739125925) (lf 1925315) (lf 1044909888260341768) (lf 7748398214159633039398))) (node (node (node (lf 42333143965709) (lf 945866980341727306) (lf 42333143965709) (lf 42333143965709)) (lf 12416639129) (lf 8523817079) (lf 6051225688587089690638)) (node (lf 118209782210711) (lf 127008023060679) (lf 3342663) (lf 1044916485598543892)) (node (lf 127005875314855) (lf 1679505) (lf 666607519828967432) (lf 7231871364596804927524)) (node (lf 97318524510351) (lf 15503777959) (lf 666609718583787532) (lf 909818392381833254)))) (node (node (node (node (lf 10000375941) (lf 891806192627138602) (lf 10000375941) (lf 10000375941)) (lf 3288702993) (lf 1071986469458493610) (lf 8560027917512914272268)) (node (node (lf 87420906365063) (lf 130850071953518) (lf 87420906365063) (lf 87420906365063)) (lf 16980091067) (lf 3350935) (lf 8560054940210190172174)) (node (lf 102265185861787) (lf 5302231115) (lf 3449251) (lf 909809596288811030)) (node (lf 97318121808009) (lf 65426781003847) (lf 7231871349203642138632) (lf 882795694837497892))) (node (node (node (lf 13356032135) (lf 1071950177990721578) (lf 13356032135) (lf 13356032135)) (lf 1387141674337476628) (lf 69826438094895) (lf 8560054939110678544396)) (node (lf 97316510998665) (lf 17114325167) (lf 3326231) (lf 1062927585304739854)) (node (lf 105014032031887) (lf 15906480331) (lf 9150368779262130241576) (lf 738675009203240986)) (node (lf 128654538801323) (lf 14698561738) (lf 8560172030501967134728) (lf 945846089620799524))) (node (node (node (lf 221197) (lf 8560199086184591867974) (lf 221197) (lf 221197)) (lf 12416639143) (lf 16175145137) (lf 1044912087283597324)) (node (lf 1237015) (lf 178126521434181) (lf 3522871) (lf 882786899012911124)) (node (lf 99517145063557) (lf 16040714383) (lf 5682227753418909384712) (lf 909811795043631130)) (node (lf 130304007577741) (lf 15638241477) (lf 74774978936840) (lf 765703204305715238))) (node (node (node (lf 95117487743109) (lf 1062960570653573194) (lf 95117487743109) (lf 95117487743109)) (lf 16711622837) (lf 8523800631) (lf 693632416128122894)) (node (lf 963870386419851398) (lf 8486466157489704943750) (lf 3539285) (lf 693636813906198550)) (node (lf 1035927981128999046) (lf 1728595) (lf 675614719083724808) (lf 747687706016137252)) (node (lf 131403519221903) (lf 1621357445551554600) (lf 675616918106980364) (lf 8707908129171172032550)))) (node (node (node (node (lf 13221666949) (lf 8781559999676346351658) (lf 13221666949) (lf 13221666949)) (lf 11879686313) (lf 1639378441399271468) (lf 6272640659568023879692)) (node (lf 927828394321764486) (lf 12684992669) (lf 3178761) (lf 882783600478027790)) (node (lf 1286173) (lf 129207314784459) (lf 981891932425502760) (lf 945838393307840534)) (node (lf 6789194545579406164104) (lf 118211661586583) (lf 8707610875103090622472) (lf 8781541981979301953572))) (node (node (node (lf 1188989886728896521) (lf 891820486546735172) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 12685058213) (lf 9372026984762366017710) (lf 765688910654554124)) (node (lf 1243039680132481045) (lf 1564849) (lf 3227941) (lf 78073513820174)) (node (lf 104464276209806) (lf 130305886871693) (lf 9371846801737359360040) (lf 747682208457998362)) (node (lf 24741897609229) (lf 6241820749) (lf 891787500929466376) (lf 1062939679932645412))) (node (node (node (lf 352271) (lf 945864781586907206) (lf 352271) (lf 352271)) (lf 12819292311) (lf 16980582581) (lf 76974002192396)) (node (lf 1252030385236410391) (lf 8412634141899923931268) (lf 3227973) (lf 891794098267668500)) (node (lf 1026915284316102788) (lf 131405532684431) (lf 8707493781512778776584) (lf 1044919783864991770)) (node (lf 6936768500368374268044) (lf 15906676901) (lf 6272532573176966791180) (lf 882796794349125670))) (node (node (node (lf 774704907479523460) (lf 111058862653514) (lf 774704907479523460) (lf 774704907479523460)) (lf 12685107371) (lf 16712016057) (lf 7748371179367729233934)) (node (lf 84122774184073) (lf 57729259986953) (lf 3318163) (lf 7748398205363540017174)) (node (lf 57727112241189) (lf 117661972979906) (lf 693629117593239560) (lf 7453250307880231714852)) (node (lf 105015105904783) (lf 136904835670185) (lf 7231817308207136849932) (lf 1062940779444273190)))) (node (node (node (node (lf 10134560903) (lf 945849388424118314) (lf 10134560903) (lf 10134560903)) (lf 16174686377) (lf 8855504637150434525356) (lf 8560036924712169029644)) (node (lf 1187857) (lf 12819325111) (lf 3457297) (lf 891790799732785166)) (node (lf 103914386137229) (lf 1053962173263995074) (lf 7379454313390888255504) (lf 1071939182874443798)) (node (lf 8560118009301034107016) (lf 5973401685) (lf 7453250292487068925960) (lf 8560199067492894195748))) (node (node (node (lf 92918464454789) (lf 945863682075279428) (lf 92918464454789) (lf 92918464454789)) (lf 1482917) (lf 1974385) (lf 891789699952721932)) (node (lf 99516339626117) (lf 104466222612656) (lf 3211559) (lf 693635714663006228)) (node (lf 1351717) (lf 1695823) (lf 9371846805035894243374) (lf 8707628899397204787226)) (node (lf 97318390292645) (lf 1925349) (lf 909801899707416584) (lf 90168141725732))) (node (node (node (lf 614443) (lf 1062958371898753094) (lf 614443) (lf 614443)) (lf 3825655833) (lf 138555109966004) (lf 666610818363850766)) (node (lf 100615582834823) (lf 179225630408775) (lf 3211591) (lf 8781596016378737475604)) (node (lf 161631296618535) (lf 1974479) (lf 6272532570977943535624) (lf 1071941381629263898)) (node (lf 1433647) (lf 15638257863) (lf 639588121087950860) (lf 7748542329347709157414))) (node (node (node (lf 918828892453707908) (lf 1062964968968519762) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819325083) (lf 2072701) (lf 738668412133474318)) (node (lf 84122707067016) (lf 15638012103) (lf 3211625) (lf 7453367393773962166294)) (node (lf 101716168335525) (lf 46734814781461) (lf 7453223270889304653832) (lf 8781415881189735350308)) (node (lf 131403384938639) (lf 9150666052579047833768) (lf 8781343810401557757964) (lf 91267653353510))))))
set_option maxRecDepth 524288 in
private def p19618 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3cc01c49e993d20fc24ffc1f3004e102c1f289ff121928260d9828b035d281e0f2821b035d28160c6899c940707244a1807d00f60a34085800f0245280620683e7005e06cc4ffc16d035e0a7c4fec26513e927ee0d989f5035d27e615480e7027127de20681b093eb085c14582be93e705b40b483c313e30a7c0d949ef804e07cc04a49ed85e201224b2c17502be259425e49eb85e60fbc16f89e989ca14024c9c3e705d524be06d82e3095f12bc27345298546043409a4521843224ba28ec29702450aae1ee893a80d70aac24440698666264a033c06900ce01ac29040698a5201a428e49e7801e03124f2c3d102a9278e14a848293c3070c0d749df86460cfc18e48fb91f60b3a4eec3530641276e16080190009243e1c9824b121d276621e82ce93af0ecc1bc49d584ba08aa4e9c00f023203324e8c4ff0829273e015816c939b05d448749cb866a0c724e4c283041524760e2891c8a77002c29d49c782ee057a4e2c48f0a05270e12489c1845a089a4dfc02311ed26f620383c89377101c4cb48ed91da0b324dcc353133d26de0bb8160936b078c0af49b3804626c60048004935f101c4d549ad880e07240d749ab87a60f224d4c10f00da02524d3c2830365269616f89a3893a139a4d0c1811339267e202833706392676010816c93370bcc166899991de0b7a4cbc3d70791265620184349327101418e499184d211e24c7c28d0249263614b81da931700bc0b84989855a04da4c3c2f107f9261611e822893070e344c0c37d06ed25fe1ee83c892fb0b1c002497b8522084415f497987c60baa194c329064a18624b8c3e112e125de17b82de92eb0e3c170497386be0baa4b8c18302d925be17c851292db0e3417648d587be0baa183c30711a925ae1a582ff05d525a617882e0913b0f6444e496787b20b5a4b2c4b312ad258e1c1837692c3029403b425387c2062c129816e92bf11041f7495d830e05b24adc24b02c5256617d82ea92af05d40a248d5801a23524aac2c1079e0f224a9c2f705c124164828181048a05b40b782a7057d25460968910929f0a6c093494d87ca07b4466c17d02d9145615481388a270c94166450f83721412286c22d08c514160bd814489f707fc0b644f784b208aa279c02d0586133a246c119022511d613588cc827b123423a40a1827a028207ac13b01e9134627d84f2895f1344257449d89a21272256c4f70959129627b84a4893713dc24d44f18a1e13c227fc50d0a0913f628a84fe8933145424c44f98a2613f21ddc4f90775228e16088a2922f0a2c48b49058016241246ac2c111a90b5e16082d6863b0b1418e42db85820b6a1bbc2c706ed0b5616082d485db0b0c17642e985860ba2175c2c305d50de6163837886f70b1c1bd4321858a0c8218dc2c506350c7e162831e929704b404b494980520bba105c12d0229081e10382b70415251e26f84b4928b07cc013809c924b00ac4924943880e07240d8494191de0b8249fc1f3004e05c2478c8f105bd24f6124822692170b14485493b879a0f2249cc009114d24de1c982e2926b05e40b04933800a02f4075493180420012497c06f03b924b628484e0925722b40b14927924e0b8a284c50d0a1124a625f84d492470094491492789c2121428685090865249612c80ee924704b40774921801a229a48fc4850865141e28a8506916322c40b148ab803a22aa48ec01102ad15161e283bd00260b5a2a1c2f3059914ee0c08156809714ec2a2842b0a85012602580010091246e12b822b054603a248cc29b0905245e0d388e0922b08640ed491384ce0402488c025012922e616388b8921f131c0b0490d83e606ca210c421059d0fee1ee83fa921710341e448938586224a484c3e308691446011800489db0dd41cd44cf80220012249c49309d9125624a84ce8963144427d84b0920f009c002449f81c2040a248c491093d24160c0842492070be429b490187b6117a47fc25d044d23f616688fb89b2051a250c495094123e601088f7800e0012212c3db02b1108626c8144880310941df842087ff10041de83fe91eb003c00248f385c223c616788ef89a61372476c4db09760522475c8b302c1136625c843d89ee136221dc43d078610ea474c2830455239e096811091cb00dc457c4bd092f144c24b44c7898e22bc170489d858e2272177c2c305dd238e146829f057d238610881da91bf0a8446ec2a70455236e220843091b3065c0cf83e102e10b6616082d88297052c0cf48d788120f22254c515095123561e782d891a707c40d948d187ce0f22467c2550455075e10b82910296075a466c291042e0afa465c26701892326163838306f1231e1208228918b08fc11348c385420a12460c3e3079122de12488b7044d22fe20583c8917b098c12e48bb858a103419048b9870e0de245bc23f04821782285c3db079109d613a822a8987130c255c50b095522b645682de89cb13dc27248b5828e22ce25984bc891f123c26348b1898e0b8c457c48f09cd22b627284f7098922ae00680049153005400244e98a1a13a225dc48f0975229e00f8004914b078c0b148a380260012259c51309652286051801d013113ae27b84ea913f00a400244d38a26134a44ec38305b5226e1258160913300940024897803a001244ac32505a1137e28a84de91270e5c1bd44bf8a2a12fa448c34105c5) (ReplayFast.packedGroup 6 0x2a7a54cc3df15310ab61568208969b04640874b4b858a001244fc2c3113d07a60f482be964300bc1f3897316412d2601f819e968f24a45434aab82ee2cda511c1551446055a4d9c3e1031a2aaa4c3c2c3136525260058158920f0b14483492d86a62522218c431130d236e46d892d05bd261e26f84bf05be261c0af4aed95da0eaa559c05f0e811e861168ab28efb2d1c3be840d0f412d1e20384050eed280e0ac815b02fe0742315c80b00a618aa4ecc2f313b20eaa278ca0309e12ba602e880a875712e42628ae887530eac1d48852968b123c5744b439666017443b4b4189662b924c3c173130d10c621f8430967f01442ef4b3d81e6036259dc3270c41176e02885da96730c9c2f64b3791d6051259ac99108c52c3e587845508a620c2599c76308a62c52390c71508a61c82574c17715d1143612589b688e711cc2864b3180aa1ab2597c0530be52cb602f80590d052cae22987a494230be40bc8a871422282a594c45508a61bb2268c4d109952c9e22a87bc950b2a1422f4281857e297c14081ac964b21a42288866942b015433b49a1942a26840c0853b02de056410882a7149a0afa591ca4d12f52c861ab81ff145a285a58fc46508ba09bc23c4b1d836a06b258dc4510fd51c5638a84510e2d2c6602d8726962f11c42368a7c9107220c2288880962b1d4c589c4510ea92c463d784510f612c3e40e8451103d2c3637184510dc1241629d89a1042224123a4c0550e912c2e17c8a0a94cf299c4af4ae3809e176a518ca3115c52c2639e8b07809e18aa582c0510c7d2c0e051807896030d8c4c94aff82f2057a57ec2a302692b261798ac881fb099c07e4af382562bca57dc0550bf52be61ed83d90f0d2bde026866694ab05dc52a89c6852f0a5c0d84af58656150a576c4e5087a2bb2579c39301b5266617a899895e301543934aef85e6139c26d8aed85be277c2a14aeb82ee104c25e4ae9828a28844e34ae7814601da572c22d028d2b8e0bb895e933326645074ae185e6160a0cfc16d02e209940cf4adf85ea0dfc27c4add85ea0b7a4d2c2f7134a2b3a56dc85708a221524e8c9d109ad2b660f082f512552b5e41f845110792b5643d845110f129a622081b914d12b4e0bd80f305f22a1c508803895a3016c3a24acf85ee05ec5054acd88a61e62565c2ad026913e616788ef1591104e17984b309a613e40a2854308260fba564c39105c12b1e1bf8391158b0bcc4794ac3849e05c2560c12300ed2afe1988abd868a0c7255dc3c1137d2ae64fc810e956f0efc13e822b054e06ca501c3371406267a55ac26d020523ee17c817b11f52ace0b981469563042c5564aaf85ea0b824c5c29f0542262a556c28d02452aae010816e95530d044784aa7855a04e20eac1f51411073e0ea81cf057d280e1b08a02954b09641134311864a0c42551c2f305c12a8600780ca953f0d1c198831c953b13741704a21836a288254dc2d111de0b8a54cc02306060bb254bc28304512a5608180c4952707040f481ae94930a7c52449a9800226a2482c02112092a261eb8a8895230f6c212491d854224724b3c35b12cd29061328a40914f001c45349f383e227ca500ca01131529d60138a7494a70f6c529419b87b2005c1c482d88333066c15e8198827b0e9409e49ff93fe285a509c3d114252a3e141811492d70f8c4b54a71855229c203ac29700e92a361588488951710340d942538056094a544c407038e05540ad800b035e28fc1134a8785f20b3a542c2990905234616188d095070f6c122815492cf0d744b348b18686078c4584a8184ee297a53fc39305c129f60f188a5086614242604a7b86ba0c724d5c403135525561ee89549487100c5214a5b86aa296a278c405066e0c7a1ddc3bb09e20e5253cc279045129de13b81b094eb07cc0b64a73881610e2538c0e7026929be206831c80eb01d40934a6d881607ec0d942ef85da0d741774321863e0d6c1904a6b85760adc086828494d30be40bd850507de299e27e84b494cb0a0c4c24a63850627da530c3ad06f5297e0fb81e7057d29761df845d04de11924fec22904c608aa212c29f02b627f42124a5b88120c8252cc007112d295e0de814494ab22cc0a244e989d20c42529c23f08c9294619b8a0286270c4c03e4a4f89a612cc16780b5028d2936135826302dd292e17a890e949309e415f4a47824e043a522c04306d6011a521c3cb12fd290615e82b904c605640a983d703b528fe132821302ca067209ec261027928f600f80ee947328e41158a3b854604da51cc2a9026d151619a8544946f0f0c51ac17102de089c11582a1042609ac519c23b057d074e0e981cd057d07460e581d1057d28c621e8500945f0d4c18e4a2d80d610ea4b9c36912e513ee01383e509f528ae1f083fc945310241aa831c84b700ac12d8170944f05cc01b4a258302002c01083d107c225c40ac853b02de0a9c131897a944700040a7816c9437120c23249f1881a0a9c4f842a5854a122250cc40d063a0d8c175491d8022071448e8a191436056a510c1df035d286e1448a1a943f102c0d74a1d881a27dc0d782a11437084c15f4a19838a004448e826b02b5264e0178992942b002c0c08a14942f009c1f281ff02e128560ab829102b1284e0c183e102ae00040b74a11893a136a507c2f505992836010818902d1262e1f3898a9417)) (q (ReplayFast.packedGroup 6 0x24460128910973f095c5cf4bcd84ca2f3a1c4c2b5179900f61c4803c977300bc5dc4b6d84fe2db25fdcba108f12dfe1508b7e83db0f940f6414b84d6052a548c00f17f5037615480dc93e3009c4f84247848e2a42466c02711992d4e0098b52983709dc5b449a1801626824bcc35712f128161f08a049527102c5494c1983ca27824d1c2f702f2268c4a94bc587be2f1260bc1f70365305620689ca874b11dc15f426188aa197a09ec34f012d03d61d2826101ea04f2609c2bb04090a8e151810d026d3046150897a8297085c0a54c0f8b8e114c2e045af80be175a258cbf30b5e05dc2c740f5896203d2550c283134e0ac40d8411b84b200ac0968b75023608ac13f82bf13e207ac10e80948237046c13c810e931f08d4519410b800e227a064c24104522eb41c388b901922a84085898e981b002c5ae418f857e07440c78152923b0f5c4a1891d1359302e141819a981307ec603c367013125e60148978980b0a0c1124c0389b612ec26a84bf180305844e1814697ff0bcc4af4bfd84260a9c0b2820497f7046403b4bf9875a0d1418d4bf78726092c4584bc585fa2f12565c097159602625e1c3d917852fd622a879097e715ec3c481790ecd168e0ba81770b452fc60158259146901ee03d898497df05dc4754bed88b226441134beb868a2eea5f4c34900d105c60b78171149a2d6a4f3c11913cd042e1ba810b019114761cb802d094501ee11e8425044d01e603c851d00f52f9e2d484510b4d2f9622885a897c70efc2314be1877a118a5efc35d06d6025a4c0c2f313022a8a5eec34906392f161e78bc505d50bb61cd82ec8127024c55342d387b20e0c16a82d305b1032e47380cb04152f6e01288a297b305cc4754bd7801614461618510894f125c253428d8482089a0e5cba1047a2f541148227152a0a7c212828d11c60ef41eb8bcf1446054c0b681cb11c12f5611e8aa488470cdc2114bd3853e0aa408748db8686236a5e8c367083d2f3e12e817d057d2f3615b825503392e861278ba096fb08c44bd4125851a042c09249e1880e278259cc2c316f927c60f5816884e704044898132833708a44f8822a81970a34093403d87b2118c16080170336032c1138273000a2e2401e49f7933e004c4b349f184c62a2c4fb89f112f5021e043815e9347268c01c491192220d8404e4a0f955e23bc50748eb91d6051a484c325167112360888bcd022510e60078119091a227c5e68110855f10e4157890893030e344c082ce91fb0bd40ba88fc977b0be40bd88fc956b05dc0a349df89ca10f416f89df059917f61cb85fc818f2ad40634af5877e2a761d6832092830bcc4a08af488270be40bd84131539021e04380368bfb00b45de42b1845227f44bd4139856204d206ec0dd0271087e10f8265057d038e0718514855f0abc24441bb8bfa17c439181bb0e552f361518138807b00f40814bcb83c607843494b5b85120a8415f4a6787c200ac12c83cd146e2e1c1e449bf878e26fa287c17b14ce143a57bc38316b52b860278af68e7f0aec15981b1035a102c104457d8afa2b842bd40ed81da04da2fec5fd037a06dc39f45fd8bfa06e42fa4803902a0c9c40142db802e0e1416d4bb987ce0bba251c0eb177203ba06bc025025a03aa05bc0b701e6035c2514bc987be186e016839705dd0a5e02f80510c35036e0b184c301b509ee13d8296978f07040f281ac831306140c482be85370a6c0914bc586b60c1416b4bc387060b6a548c01515212cce599845516292f063c084530ef12efe17a84f8931708ac113898b05120afa5dec3bd05dd2eee196831c9773099c0824bb7801a2e925dac38704821192285c2c70a15108e2028422976707d450f48c18586102c4604bb1879626f25d7c2c316a123964728160975b0e1c1bb495588162552263c4c702c50b4e1698378975705d40af4ba983060f840b54b9188b62e424cbc403132d2e9e1a182e2974b0b1444b4ba3820a2de25d0c231044d059e0b38226973f08ac01582b70542246c5b380f711b12e7611f83db08c52e6e1518b6a97330e741bd416f82de084c0b841ed805e07b40b6821f14592e5e1478482886f122421b413384da089a076c2a901da04ca5cac02501d92e4e109804297230ef41e1841c971f0a7c12e498d838a06b2254c2171319035e25480d6971b088c1bc80c302252e2e14981269713037c002449f84ce127a5c3c3c5000628d25c2c1e102bd23360f588cc97070e1c5c0c39d06ed22be49a8179115e2c2a062c12501892dfe0e9891696fb0f7c1e441f981620654184804883d307e40f44b7b84aa096409a48d3881a09f44694b79805603a25bbc40d035d2dce11f8b7296eb093c0158b6f044d2dce1ed81549447079451148bd845622f41144297852e043a5b8c33f00d12dbe128826d01d12db60878b6b855208aa5b4c2370451288e0be8a2296c304d404a41dd83ba101c0d94a23837e2d841e183bf14452d9e015825902d12d9614181ac96c709f42444b61837e07940d74b5f80022d7611f8227152208a2527c49702ea293c01c4b5b80020f6416d40b781e602da5acc10501d12d5e1e1832085b70b6c16c4b5584c609a422f42db86c60b6a5a9c33505ad2d461ef893a944305d44ab8a2102bd2d3e12089d2939b0bd44e64a038022280a482c3db1209268601089a083ab102c0ea4a9f8812) (q (ReplayFast.packedGroup 6 0x307602c866e87ab0b041ea89bc977b00340118c1c95d7092c55541ab83562aee3a28a5d88a21d1a0d5c1ab14af0dbc599430380b219b20d5c74f06061cbc39b875303561d2c52b8a5b0ead295e3a982c700be1d04377875b064a24ec205875f068226644dbc05900a63272377c2c7176106ae3a7873714ae1d04377875711fa1d6c0d58249136e2fbc262822d087a08a444a827706fa120c23041ab864a186c1638227045606ac634822d046a09f41e48bbd0aea02a40298abb18c11bbe52b87410e6e0b1c3a78bc90dde2ebc0d5824900b2014c3368601005226fc47a85750d7a05d406c41ab844e08ac634823504fa2bf40d582bf00b2014c33686010052029404a4a5780be1d3a181cca719460c0c59982490e9e321452e88fd14ae11443ac875d19562bac3a64a578c3611443ac875d0a1a05dc26284bd087a12cc4b78a57193529763a78c85058e11444d7875d12760c94205876114ba1d341a08999196129763a7875d058e24ec5e486f114ba15dc4df8ca980a6180a52ec24902ea308444d822d098a08a421e829f04ee225412e848306fa297264dc5770a22180a181cca306062ccc3a78c8511fa32a4228874d0eb2326c3ae48fd858e26ba181cca3166632143a78303058e11443a68227079a08b44de875d064a23f4658c05900a632be2bb8cad8cde2964301430388a2186c3788227079a0a3411a824b045a04044758c2102e615dc18183fd06da0122288c0070a2132ae4db87589953114430d86f10eb2089c11689f08a1b1bc42868758994f114439c4ca5836a0522651c74f08a2017c3a14ca1845a2fba64fcab30e9d3276300866d14b215d2647c029191d326e19281771806150a64cc22d184126264c480e8992f2e840e98b7292db00ac4b64c95931e08a25adcb5b0365311e540827d188d2ea61ed823f118a08a4611829f172e1204544828494ff060c5d0823f16ba2d7c5b9822900222dfc4b8407b802a01ea257c39314fe12bc59e49e985ea0b3a239c9e908e6312a509cba91822284a649c37d11e532460068bc2928f251c0a44c6398c62e0a16cc3d907060b625a3cb4712692a1e543892915fd323e1a682ea8ea30d34174474f8e9e11443a84c8d87662322212c227084a08a21c4c23f07b62314611838904b22f34147822899170be41f748db83c6236a644c4510e5d321e3978c8588a21cc206cc161098a126c25680d8830f0afc0c3825c87170dd41c5408984960222641c4510b8d32062b784510ad931fe1a6839c98fb1ce4076c4510e6d03ae07680ea915b0bdc4568afe97d70f944d54be1854208125bec8dd16f90bee1af8a6e85af0bec1a28beb17c20b5a63dc01300f1304e1508c13050931e6153843a98ef0f641c1835d05a901fe009807e85af0efc16b4c73860a0b525f0c001063a0f0c1754a2f88120d1c18e4a1b98e628ba137cbe108f20ae41378a1a97c32f844f1845c929700944a54c758132026c0128b9b026904e609c809a87df11041f74c73878624b2638c1f502d531be0098b4a98db00445a549f593ea066a50ec02915960dac17549f5931609dc13e89f51439282e46982be894f2cf42538a0a87df2bfc4e283ee85b30bec16c82d500020d6c4ac4abd865e101455e4a7b94f60b52631c0f701912fce1d68b56896312c45f98c6302f61f42390c36f08aa1c82635c32b13a131a61158289044d27464e882cc86a30cbc18e42af86a2102418e835107c610241b282ae98cf092c4574c6580aa1bba333c05700b6199a631c17517e50fbe0bc83ee83bb05d40a3417f854e0a7c15b82b303ba06b20bec17d02fe0afa501c17d02fe0f6c5018245057d25b612c8a3681b3282c07982f112da036220bc325082d30be13e82be8f6730bc3d94b5b83ce07dc4bd8b5b0361318602e80590ba1317e2288648886f0efc1de843681530afc52f80a898bb114431f40a9803a02a45b041959316065262dc4550c853166228860098af18ec228863c98ab177422885de98a7079413b82be98a318d4627c4510c6d072e00a81ca989b11443234c4b979e251c4a949e982f60bdc4f489529893030c0934c4784ee278415f49318782002c4984af394fe092c2578af2988b0f4c1e68229172e118252dc17714b6300c4c0c4e71301310e1e986558ca6114432a49f182ee092c475403d848200f20c2c18513e131064fd827d121908e611c8a78971b08ac1148113171a2e2a61fc38d12d1288625c84c514412ade0038b4a94b7123c25d8c00949b270c0b0410380560964081499d877e2adc5504171804e05c2230c22713221182081c3bd146900ee01d82670205262e132826b044d1a1623a822682970adc342413394b628a41aa8a6d03f614a41b3809a81b706244ce408d84ce04ca045c14b044d022604480db011a24ba044c08909ce022c1714089891e02240b1416f805e05bc4c58a4d044d30f61a189369877093c15f4c39868224da61bc4530cfd30d6229876e9867013c3094195832a0afa618c04f0c1930be22887b4985b11443c74c2b88aa1ed2614c179170917e602d80510bf1309e19a8a288d0b08745b046698cd201743424c2580be20e25a2c45508a621324a2c4bb16890fe61b283f89177103445d89450a522432063c0c70199308e4c8845e984305d44754c1f8422085456044c381b2130c0b14c1d92ce25625e7c17b028d) (ReplayFast.packedGroup 6 0x25345248b6996d20afa681c82b08a220a2680c33905a910461c38410966b102c550441188220a341208b3499ff08fc5444cfd82f62c2a67dc283152e263445e8237024e2db267cc59b166311442cc4a658506299445e8b9b16992996532898d850623a40bf88bc92d700444be466999d21fe2279cb3114fe13ca2eacb5f12d513ce59884f300be2cc4067830d00a6016434186690baa0a0c47488bd054e2632678ccf10f9d19860088b5c89e7014c02c85d509e61982598c3eb1661307e1a584348713060c1c4418784ca061a0a5c21302952f5615d8c1e973f2f545cf4b5b880e2d6a5becb7d045129ee1968a7a98a707c4629416f87ce05ba38ac7210e29281e02e8a0699ef0f6c6434beb858e2faa630c05318c1037e20683208077037c01d4bb588222ed216bc32d05ad31261498c4899d311443fb4ce599da1a0266acc2d0f21311666a86969663017c6748b3119c92a864748aa1054e269a598c3e7005e28d45dc89f9061a33d41ba8c4516620154547c4510d550dd61638283133a2a3c08789bd06ea246458f4cf5904a114441140c385062a5c47480c30a2a043a674cce919e701646684cf188a21f32677ccdb00aa33b6228867e99d71e0c228878099d30c3417f805d1889264e34984510d210bfe1ef802f146a2f2417f899299cf11444034a2b8cca114433149939456264a672c7f308a21fc2671c77108a21dba670c7d919bf11443eb4cdd80aa19e266dc0550d01336602c867a94570d7c12a824f1455335e02c867299ab114434a4a2b879a28ac0c38cd3847629e2668c68908a21a1a667c3e306ae25e40fd836914e533364c78226938b077c4d687aa92b30d344ac495f970a27144af4ccb96561e7201ac0f30069032e3148a590b39030606080ca99930dac5654cc786020ba2662c0510c71239e42885bd02161912060c8990182239a655c3df1955330e0098bc2998301443214cbd80b632f265fc98f057e2d541134cbd809e18b2455c2c111552f160098bc492430b044904cbb83c2058a65cc1c1057d32de1e782d4996b02bc56044318686078c2184c0987962ce2571c249045a23aa4abc05d00aa2b8a039c89900e6239a459c17512ae22cc5c24133826600946044cb380a21742604c355181228a2658c04f00aa174a656c1e112b5328e17a89de9943015c3bc4c7b88a61e024e5c0510ef1024619a89cb1146024463d4c9f866e01e264ec4b9098a293652681dc98fb09246504a2185ea277c51048ef955e23bc4f4408782ea2b7417a80868baf013c02d80550bad293e0078b4a943f114c2db45458a8a0d744e549d7854a10ea4d8c01d136126de0118ab692df007c55b476183f6287a0d5c50d03551d562868b328d7f1d7c1f287368a1b1d3c037850d188a31f41f383e50eaa1d2c3af8341191a1afc3a2475580de143463e83e507ce1d3c62284510e9a1d8464683410e8e1afe17986bf11e114366468abb0a1a3114643817712de1d543a5496f8a1a3114643817708a21d343aacc0305e60b3c35fc37d13ad14366468abb0e9e01bc1f18c45190e0f14286875f183a1af44db817705f2017c4b78a4f0e821d6c25e8935136a0924336822b044e08d4623450d80de0f143a78451183a1afc3aa8c87188a0c142bb82f9149e12f42868c858766224a622c30516931d6422887569463003c44c496f85f228c44b74305860a2cca4bdc97b03652ace1c788b0860b01bc1f08c7d190e01bc18283dd0e9e2acc5a4875f0e8a311460e86bc988b0d041e28bb1136d2d261ee8b490e9e2acc60e8a5d06820f1402c805308a21afc5d88cae923f078c48f4b5b988e2d6c1144c1d876622e25d8c2f515ba293c26e4305860a0b4a5a4c4510ec12ace1ef8aa98e96295e228874c940f014c02f85f4886f281c21b41ab83561cc24ffc3d905b506ae22a872680df295c4ff806f03562acc5548752956727fc03781ab16262aa61c18b4893ff01bc16c8b3280df295c037495d804e07ac4ae46ef8682266a037cb3300de06ac3a786ef0e8a1d5c559874b15521d6c192805f00b2150c3a0866d09aa27fc53a84fd0ebe05cc5ff4aa98e960bcc3a582c70e9e2fac5a4875f06fa2aa25a4cbf117012ace3a782c7035600bc55980590cda27bc49f8a7117711bbe52e806f03562d245f88b8106fa1bba5a4c06f035600bc1638a35177229c465189ef08a230743a749ef93de07cc53a821d16920012377c6ef08a21bc43a6839315892ebe24082848ddf11443ac441184820e1c62240ad805e0d340f580ad01310c0e0538aca80df2ccc55d806f03561d3c208874b0dde1d6c02f874106060c944ff81f30ebe28141a089990ae91bbe1638bb1193d10463a78ca30dde11443ae874d064a2fc43788393141e3272037cb1503561d3c2088ab30e9e05bc12a824f177229c45f8802f0586016402980050cda01bc3004411835610445d78bc90e9e11445dc816f14e20954127802f0586016402980050cde180c037c1f314ea27bc0c3806f04ee06b25d7cbaf081e00bc4b544118e9e1044161845100be3212655c2ff191d32a61248c98994f004c44f4c9d858e32c23aac05900a632b2283c2f5149d10c6283843083571d540d58b330e9e2f0c0098c9b80a618023aac4530ea932163ae89af0e85236615b88d88eab1d540d542d387660b4a3aac4510eaa1d3c5e180131951)))) (q (q (ReplayFast.packedGroup 6 0xa8c3318bd707a201ec2438057019e206c40b859f10321b140f1824b090a03cc29c80fd0a4d198e15180bd03da29fc173c7e708a21f920f6c66305ce0a8c0f680bd0e1a186c1e18aa1175107b606781ed017a198c67f80bd02ba2612331c2e70546307a173c0bd05ce14c611f8a9717510b9e15189be83db0a8c0f687e50a620f8c05e82a3005e28d44a682e68a6307b415185310fc907b6151866303da117a331c2a308be14c605e83e7005e0bfe51a8255174216bc2858905081e0e2464b42e780aa1d3a05ec0bd05ae0bfa16cc3d905b20e0c4b182e71a0209ba22fc4510fcd02f622f85310cfe14c417f845f05861a1c47f840d017a1a543318b51081a2a8433686ab02ee0eac24d804f0bba10444db865d1616158247fc53108be0bfc47f8bf90d220cc44adc0510bb924a602785dc8d0f14c422f82ff125223fc498868692530c5434348ff88be14c4348868980b619b2298c45f1a2a114434482ff08be0abc35a86970a6219bc1d68bf906f2037c449832306fa2f2c33282d11252256a298c45f05fe0abc34482c300b61a4c206819b017a09f4332853116a21ab2298c24b02ba14c44f8468985fe117c2288689062a24c4337805b0d25117e17f845f168e23fc1d680df00ae1e0247fc45f168e23fa5f6c0550e592e36397805b0f012d1e22882ff08be2d1c1d680df00ae1e0a5a3c45f00aa1cc255ac4510ee1295622888ff80aa1cba276ccdb0e61117e17f82c308be0f7c276840d127513b617f845f09da2d1c02b88fe9233101460448ff88a2122a276c3df0c360eb45fc8af5062a0de4246836306620fe46248b8d08ee089c13f825c88cf015c3e7445f85fe0abc276846708be10340cd8aa1017a09f448c8055081a2a843af875703c6271c52a84bd036a12cc5bb8ab5041208b415e88fe9233015439b445f88ce0bfc22f8919075a224c689491980ae119c54c445f819e2d1c1d68bf915ea0de45f6832f091a0cc448c8c4908bd2d1e02b8a9980aa1d024c5c04f0c49119e27682ff08ce02f4228819b04fa103455082af14fa1034550852f00aa092c3ac8bef0a632aac11681b5044e2ddc12e82bd041114be02a873888cf015c17f84ed08ce114437e861b17e6122e02a874288cf015c1578451019e081c412882f0f9e05dc4f88bcb045a089c114829f091609744c582690a62119c29740bd85fe1034550802d017a2d2a276c2ff126213b402a831500ae1d02276c93109d929f602a86f0926300bc1f38a35049e066c6298a0089db0154228831500ae1d0a17fc2ff05462afa17fc2a305fe24c42768b35183d26fe2288a7c92630bfc2768451166a0a8c53e42ff85462afc17f861b07860a8c2768aa114fa114460f42ff85460bfc21c451188a21e9a21cc7a708a21e9217fc2a308721a8c49882ff08720a8c2888057103223a454b8aa1131a092411689bf184216f2288c2a305fe1f9421cc2ff054624c446882a316020a8c5a382a308a21f9c0f1824b02c613142568c7910da10e402b8a99103616fc64c8a9688730e3402686470a2210e42df8b3d0db531e64f8822d152e29f217fc2a305fe2afe46886a285ff00bc1f38a350a2a24c455f82ff05460f9c5dc8375183f015c40c4abf957e24c25a3c4510e1d2c062288874957f00bc1f38a350a2a0a8c22882ff07ce2ee41ba8a7d80ae206a520c0550ce924c628682a3126213b4351499788a220ea498c2a300aa234622886a481d716fc5a3886c817b186c1e18001072e03ac1bb80bd157e006c1a28cc6862b2bd45fc88d1062a2c0248ec05b00aa1a32035c22b117a01ac63c41cb80f6031401789310395171e3dd84510f7913ce2428a7c8547171c279815d018a24745ae823f00160a8c114491d8b8e13cc0ae80c516ba2614008834b123a33ec630401980322f0a4c2c8c5047e0f6c114829f04ba0ae42fec48316a9175616183e3132e1752151c893054614720a9c407183d031603d823d130a00541df85fd044e0a7c12e82b9131602340a98a41002a08f455080c48bab1754462823f07b6308c5cb822894830a144f38a40818b07140624c1f838e06ba254c1590952056a2e3c05919ca016468585c70cc6186c1e18d1b183d171e02c8ca91a1613cc18680cf0822017c34885c71a31342e02c8d0b1a2e186c1e184511a1e346e1868aa11a31342e654805909e60c3402e850d08a21ab44f8822d152e343a654c05919ca0f7c161893b00b2342c02985dd183e13cc18683df137e158402e806f152e32a44744d0b9792016468b84f304960c341ef80591a161144029805d0bbe01bc2888a971932158a68cc05d0a19345e22886649a2b11443404d1380ae1bea2e3c15d152e23a467d822d049214446108bef0b8d344622886f489db01542864439801e25f421c8119004613b40634d0580a6174a4c8c38713a513ce2798cf307ce00bc51a8255049e2644682823f120a08a44808389192e2e5a687c05f0d251c7e228871e9a1b114437e4d0b80be264a684c4511011341e22886c29a0b33cc01784f307ce2ee451a89f9061a0174286837500b2307c67983e7177200bc51a84f313f20c3402e850d06ea016402f84510d25307e02f869092e7085c0b645af9446306c15f434b80a601642d741ed87ce00bc51a824f04aa01ac0f6823b12e608a41478c23077e307a0f6c2bf069607b24a6c24f04aa) (ReplayFast.packedGroup 6 0x2f4085831d018a0c0440c40c580d602f4085805f018905be40c805111cd03ae3e6805f0fc901ae05e8cab00d603ac0b7815d0a49068e228860281d702f465581a300d60c740b7815d039608fc462822904920a7c12e8269173a0df418a845101d50c5603580bd00520b0c26781a3118a05bc12488a9039604fc18a805f0cc50c5602f80530af218bc45785e282df02f4035831502de32ac292416f817a00a40f9816f086a0d345bd809c862b02f4655835700d602f418a8435063a117a1abc0bd00520b0c03584cf062a10d43f1431580d60d5c18a806b05ff02f401483e716420bfa0e5c345039601ac05e80290586133c1b4831d0c720144400436986d2265a1abc23f130a23141ed822918460a7c5d741cb894e01ac05e80290586133c0e5815d06ae33ec02f8d0886af01ac253815d06ae149611f8a891309129e2538ce1062a265a253c06b094e33840b784c3974209542d744a7817a01ac1ab8ce1086b00a41f38ba1146a2334524825516d10d5e05e8029058601ac2678a0683473034035c0bd00d60da41728cab03450b9605e802906ad068e035836903460e34172815d06ea143421a85250a2202f41c680290586130c47a84510f6a1bd4361858b02f20be4253452586d202f401482c300ba114443685bf0e1e0efc0bb82f911ea129c36d443580d60da4172815d06ea10d428644c388a212b60298614886b02f4085836900ba11441dfc04f0c8d0b9603583bf036e2ad405e806b06d2068c1df81b706ea0b940cc8ccf090e10d43f086590b2205ec48142e585ca256221ac06b06d20efc0db83751a310efe1b480bd02160a8c4c6850d06d2017422f4369817a00a41a9840d14de2a8430d41a3834602f4014806b06ae05741b4837585062a8445e83c317360dd21b4c50d00ba265a0d1c31d017a01ac01481a306af0dec17783b3042f0f0c55041a3834601ac46881b7817a00a416183e703e605bc53a89ef033e29c410b8b6483470a8c670406b817a32ac1df815d036e02f4014841103460d5c4bc83e3055e0da42d5806b086a0da41b1836b0959129e12584a6895b25f413f827917be026400d8489021207bc03e899503b1068e0db8411077e0c7425685ab0346130c688824b1a0e114445787b48987017c2bf41a3836e0efc0ae8411063a16ac24380ff03321bfc0ba84510fce205c07981a308da14920d1c175049603cc59b81a309851f9e02f86da8dff06dc18e85ab00be26fa2d5c1b7077e104418e84ad17ca1144364882518ce1bf2256c3bf036e104468485ab02ba12c405e802912fa006c37f84ad071a23ea256c24b113613142568b3d08a21b3a2d5c05f0b551bfe02f86fe886b016c28643bf868a0efc671894d062a28721dfc31d082225343f38a1d036e02f401482c303da25f400d834d0fe6029c4bc83e3135604f404c836917362a340f7806b086a263c13c83bf044e120c61147f38fe62af247dc0bd00520dec1a680a7012e2e6c29488bc8fe702f4014834d014e026404b8b9b117a081408682bd06f209741be8227045a114447d87f2957b11442cd4a1d83da02b605e802907ce28d412a824f015a27c65248c94937f11442df47e78fce25324ddc0bd00520d341814959817a00a4664494d929a24c218ac0bd06a60f9c18a8a1c929b198c68481b7017a00a45f2845119e220941f38bb905f205ec2088a35071a1b2412484a6836f0d140db481780be1c3a3f3c45100be20ea362c451103506de3f380bd0216205c36281b7129a11444ac896b80a61e9a4acc0bd0216017c305494d8c0e014c3bb41b78d8a02f4085895908a225ac0db805f129925ae362805f0c8d256636280bd0216114448cc63700a6206a40bc7e7102e014448c494d90da2bac3874919923224c62288782923324140de8451104a2bac37e490588a220aa47fc04f0a19205e05e810b189e017c228831d0c8d1b1620286c48fcf1f9c151831d102d234622887d8902f02f40858297852e1f123f3c0bd02160a8c3f1c0530fc50a8e1f382a28fc7017c30b45d580ba326a18ec5d506391b1605e835306a11a3e04e836101290bae05e83df05d519663f184850fcd07b602f81ec8bab02f45f98bf906c6323a18ec31d0ba915e62a9896b0af10c761e180bd00520d4c18e861b86ce2b2a2eac0bd06a628721a2ccab01790c0602f80510c890bae0148958854702f41808c8e81fb2064062c0530c6902f605e80fd018a0d1432c40c5818a0bac2ea82a285d7031417582a381fa02f44c289191751031606280fd017a00bc49882a318da149c30d468788a215d2341c74308a21d02062c0bd020e031432ccbc91751031607e80bd018a103446881071751157e02785de818b015451580bd0d0e031402a80fd05ae1b1440b805b0d061a44345868f0abe319c32c48d187a22ce2449c04f0bdd205e48c89848d8b303405e468781fa02f4017893118da175a331cd0d0df5186e33684510cdd175607e84a9881a2a72174c36305d10d161d6889285d703f457a8bf317f20eb405e8abd066212341a2836305d60de40008c490951149e02680570be90a8e18a80fd854603f435182a301fa23420f6c05b0e9d03f605e85d503da0f7c151852701fa02f40f68a7f07be0b0c06789bb130914e641d8451107103f60f683df054603f4293c61b040f1c3c228870c81fb02f40f68a7f040e)) (q (ReplayFast.packedGroup 6 0x2bdc45180530c0d0e5e028860a86d30da458c4375964e1eb218ac30b062a0d5c498805b01aa0d4602885f086670d0c48f431586ae2e320ddc45103750c2e185845108a61ec2185c7bf08aa1eba034c33300d102461418942810b0b94048843902be021217fc4550c290666619872e82bf114c056c4550f7d02163d9808519c501a663b8068810b02b4042815f190e0b140cc83150d0106666438451058a19fc52c82fe82bf0154643408582be02b40cc808505b233ac0998ce485b3016c6434179887e275a042c30b010228e402b832d05b20bdc0bc852b010a0d1c299408582f20bdc19f808514de0d9c28f432d80aa1c8a0afc0ad02be33ac1a88057065a1a021a8cceb08a2015c33f832d865a28a20afc15f0e6204cc66d415f86a2321c57b8c6f05fd02b62048a9d162102460568b2b015a30ac0568b27015a2b340af80ad01220da622a813980b61cc2048cce302be02b4048813908aa0b1439884ed062b296418a413998f6103422a87910e62162c1798179009e277c30a84c50a022bfc5ff81df135a1ee2048c091176e11542764091827231ec20684550e6200f402780910c2904e622a813882bf338c0568c2b164e2b34605815f06d20b141ba8a5918f61154028861486eb31ec0f084550f22162c5438c2906e213142728aa286d3057c1b4837503c20bdc61483ef115a131419f84e500d225d43db4375976e03420afc15f06d3302c63d415f80ae30da068c4550b1502b621c80d119c6057c17283ad06f60e341bc837d0642037c056835706d219e402b877a86d30dd41b480570efd0da602b836886eb2b1433943698ce21dcc3be82f311b50d5e1d688c8815b0eb41bd838d06f20df417c80ad0f120d5c477858286af0eb406f877b058e2964028860e815b0be41d68321080a0dec1c6837906fa037c1ab8ac50af60bdc056435785f20eb41bd838d06f20df406f82c714b22b143b9835380a2182217cc3ad065a042a0afc7950f3a1eb40af8677181632820afc7a905f21e1c17983530b0205e460587791852257c262815f0f550d4e162801d11ee183460589ca86a311443d742f9976e160417c8c0b0ef10be60bc82f703c2257c4568b710f55034667180d10f3a1d3c52087930e9e1e8c3cf83510f0a0bcc1a98199061615fc0bc87a70f4a121c17c4353858e2964027860a86a31d3c027834d9986182a068c0d105c90d16228879a85cb1e6c228879881a3338c06887ad0e4e0b943c38a150f520bcc39383450b0205e4027860d00b61de420689df098a140457f8bff13890d1639382c5009e0ca652c860c85cb1c9c50a87270f5a1ea416282e50b022964618872685cb0b2417b8179009e18345f487ab12be1de457c840d0a8a242a068c0d119c5035619a80131139034606880d511460b940ddc3150e61035606881bb01aa2fb433e40d581aa1eca18ec3e90791035627680d5156e0b9617f8c88836f32c457085f081ab066418580d502731a0409c858a81ab121c06a81b68377171c3d980d103761cc418e81bb090e1e44179819906160bac2c587b902f20fbc22082e4863b2adc18ac04f0c2906ee0dd82eb880a0d241a841bb81a20bac55b82ff0e4a33dc39585f105e6110463583e9121606ea17fc45118650bae0cc830b090e0bac17b857c85d70bac2c287b702f20be6242853685d7114422085890f1e05e41f782e58a6e10bc4f540d195ee03441728cdd0e510b9617282eb0b0e1e3433e872d003e0bcc3798af30f750bae17282d9003e0ba434087bf17ee1bd2174ca5519d90b9601981990616121c3d980d585ee05e429b85c701aa04e61a181e31159035634084850cfd034600e81990f66007418580250272161c3c686f30e5a0bdc0bc805b0efe10340cd89df15fa1314295893501a203544d14139803a0c2c09c82d98b1606de228858882df2a0415f81c116ed04e6012813882bf10144ef413982f20bdc643805b090e14dc66a817905ee05bc09c842f0efa057c4ef84c482df05e4456842b13d504e619f8179191611040ef842f0a6a14dc1b6813882170d2418d40ff8dda003c32b40fd8fd611443f640f398be192a05ec12d122101ae58a8041817a00a4035839701fe01ac1cb8377017a00a4161804101e63214035404180d60e5c07e80bd05ba00cc085804105ca1d3c1df845102dd03fe1a982e9143503f60358397061a0dec1d980fd00d60e5c1bb80bd00520b0c07940fd80ba01ac1868bc900822ea4286404180d60e5c05e80290586226406b80410ea103ce09689330a3903161948b3a815b12c43c4878b0f1a257c3b9406b80d60bac16c806b868a02f40148411063a031403582e512fa02b40db801b06ea26ea056c06b063a0bfc292406b863a01ac05e8029058602b426780eb860203f2056c31d00d602b437d805f0e1902b60358411063a031405680eb062a066407f80bd00520d3440c86d90b7a1e94435817505f22b4c07988af0a460df41248bdf06f208ac08681ec869b02f40358411063a031405680eb062a066407f802900be01743c088230d8e169c2d1834d0e8222bc17c80f306fa09242918379045604345ef434d90461b1c50885a6862b309440340ad818a104405e8029015a0a8e00d897c815b02b44dd40c5863a01ac05e82dd0066042c60680c505ca0a8c1ba850d0baa013c47341cb8c76014c41c40c580d6) (q (ReplayFast.packedGroup 6 0xda45c344f780a2191a279c0a3000e010a068c0d109db2c3c271c05b16650346068843587ce2b6a216c3e112760da451b43e788a60bde22a886481a30344013890705b601d41f382f717d210b438a8b0f15aa10d455b84ad88fa12ae228847488fb014432544358036267c19f84350dc226942e14435926e114426e86e30b8a125c567442d81a20f9c17b8be908a610b4390442f8b8a11442e1442988a61154028865685ef0f9c16d80d105ee10bc441802708522adc38a8b0f086a11d60288648886b0e4c228883f0c9621ec4a0887e88530b6c03a8429161e10d443c887d0b8620f4179850e886b0e4c228883f10f61714209887e885f0f9c17b80d10e2a114c216c4551116213456386ec88531c4c38886f705d215aa17bc42907860bda214c027146a095412789f103d605b410e83490131034612c812d01a2046a1f3c02707c20e6c51a836984aa0da21cdc3e112b90e5e22885c486d3093c4f8434d88a6115444742db86aa07fc16d8a28830b061415f42f9861202ac489804885ef0d245dd42e985ee143a172c2f305ea16ea025c2e50a7a14fc214804a85cb077c025842f085a151a122c24508c90b6e0138c0685b30f5c0e9841e802f109c00b830b00820b9215bc0550ea90ace02f879c8127017c1cb402f850200bc1f38a01081a234c5318a1903ca2c8c0498c0504f630ea140c28309ed07de01783e7125a28d412c839a8377008455b41b7881a0ec44ee41978026259c60a40e3858e23d414188e901c62d32094c283118d01d62e38017861604a41868d190616005c0948197037601b40db88e91542101c66b828305ba0c341ac8341090e07dc53288bd054e2db45b2807519b20c942a4847d0a8107de550840719ae0d041638059086a23e428e41bb82520c340cb8017061601b468c8341058e2a844748407049209640db81bb00b210d4453851c837719cc3c784f30ecd06de02c8680832f04a41868017061601b40db81bb1a320d0400b82d900da0c2c0818aa107860a0c4fe899d058e0b7445e898d05660adc5cd81f716da29640cb828100e2026c1af835d18fe0ff41bb837d11e20bd42be42d9802e30b20ddc341061a1e4468c82c71542101c2808a59095906de0368129061a0c2c0cccd19017f0b1c44c8283152e04b44fe810f017e2e2c1498a5f135104a621c830b00da037c1d6812905d20c2c03680df075a13b4094c129087105be15a836882530c2c03680df075a04a400b816f190e013c0cc84a70c2506660cd827708a20b1c3c886f50ee218541c9824b14b2162c17a8aaf098e138c0ef84ab135a2cf42418bb50d8505be0cd827704fa037c1d68c87009e06640b78612833311440cd827704fa18540b7c36902dd04a60948439061601b406f83ad19de321a094c06d05b210e2081c1f3154223a454b8b650786095423a8a74802f0c2c00b8103198610d2081c30b020619d4026834c82070c2c06a8357036d02de08182db04b208ac4748a3b16ea2de46488104802f0c2c03688ab03320c341a0805300ba005c3aa899d050623a454b82db0492330c2f0822d0bd615445c5810f025202dc4c1892e833306ec3d2830b05f203540cc41bb8a220c2c17c80d50375005e185806d08be005c3aa451d8cf60d4c2ae45018f720d4c2c544b186622f72253c331081a2f7222fc40d073110d602c8d0488230e744b1439987b20e0c53d4369857a094466642d985b20d2445d425b84a60f84206825b13f6273a1a9c32513310d461ae804885b3234c0f9825916ee1a145b3401785060b0444c8bdb025a005c0878b8b045104e620682b305760824504410b80a61842036c06d0b8d03861468bad01c20322036c06d19d501ce039810a80db017c21c806d02720b6416e831486530b441718323067e0c6a18ac3ad17310bfe17a821586f60c541bc413982720ca409c821500da0b1c52c839681830b1c0604139842a25bc17f821512de01b40858b8d08a204e2194c0570ce9085610a8438817f08a405f810e862b0e34649421580da0b7410a8315010a0ca43338af517e60eb41bd838d08220cc418d833f06ba0d7c17183fd09ce05cc2478451170a1dba194c06d042a0bfa18acbf1005609645f98a3916ea03a418a8104842b085403982d8862b0964552822b18d208cc5cf828481cb0eb416388f5023204440728a60842b042c10a4073858e0eb4039410b858e0eb4060c0c106f101ce039810a80db01b40af877900be1e74162805700a20ca433b42ff80ae01442e9421580b60d42068c399147901b61ba8bc100be01b204ec09f144d01b61b48ccb062a01b45888bf501a208545df837d00a20bfc5a7809c842b115437a409d88aa1bd456f86c280db01b402b8c370ced01b618a82dd02360274036833f042a0d4c12484350b022b643b54435886a0b8c56e845e886b139c2478cbb18690d4e1cc8922842b1d9c3c881e108690276162889902360c5400d80b306a6027419f80510c0a07842a882f5116e24aa04ec025025a02744a58215040a121613f88dc80db00941628899025a02744a5806d014a2f840874435886a249c3c7445f871e162221ac787071e1e3a1dfc36706b6252a18ac435062a117c1df877888bf31ec21ac05f062a10e21f7c3e11469046e08d83ee885701743aa441180ae1a021f7c259025a2dd45d1408f9522023c5a643bf8eee) (ReplayFast.packedGroup 6 0x2dc2088993033610345cb853f176a104c34a866d0cba1aac02785850c1614b624e8cfc88270e4c22886970d6219bc356855f082606ec2b140b7816e04ac296854580be2afa2a0c02f02561042296c02f025602dc28ac0d5167e11444ad416b84b607d414940b782d604ac4c9812b005e02dc515416b819e05ac01744ed8bae19aa208c041056f1a74228869e82d70104208412b80ae0164095816b04b600bc2c0846e85270f945f883b304f701045cc416b856e04ac0fa80550d0504ae02b802f02d604ac13d82930502122e02c846f8d8a2062149c12b005e05ac13d829281870ddc14188e9152e030c12a8515131e043c5e38b8a85270164103427b953a2fcc2068bf10cc5094e1508c53050905ae02b82b7147204ac13d838d124a05ac14986f882d704ac0b5802f147209ec1c6892506ee0df41a1848b11e20bcc17a86630336094c228871908de15b2129c71b08de094a245c12b005e28e413d838d124a198c245845108be1c12245c6f10e0e0354449427b82d604ac13d829307ab20b4228882e852700ac38f871c84f72e9c26e84b304f6198c12c84ed045631a4461427b805629f42288c648257015c09541e590d607e42de412b819e05ac017812b04f60f542be828311d22a5c4fe825505262a5c11688e904aa01641418873068607941714293871a0ddc0618515021e0a4c5c58bc7057d0f5615b827b819e00bc0208315005e05ac095827b1532033c020840d00aa1d7c1a1853f0eae0bcc478837d170109ee0958a99005e015422f87448257016413d83d5090e05ac362812b11d22a5c12a822d16020a0c61e81e589ba12cc64a814903ca16ba1eac16b005e0f542458a9d081a1014482448b88a2122c02a875d09e2013430143d5819e010418a845107a911be502858713650f562458393081a015429f8759082625042bb81bb0c050d6610b83d484f700bc13d8997009a11446618646825700bc020835902d628e43aa812b16020e4c1a1852d08de24ba13dc0cf005e10dc02a827b14b910de020831484f7114422f874283eb0f944fa843718e10756228886282d701640b54197832e21420b5c02f008207540b5802e83ab214401781d500ae010440741d580aa037c1d680410e9505ae020816b032f1144429416b82d6015c020858882d7103455080550082295a017c16b0af2065c0b5802f0b21065e0b5802f0b4505ae0b585c683171154352416b80b2114c017850e81b711542ed402f8a8215e402b81970a8200bc13d8b0f08120f9446981f51766075406d81b5086e05ac0b989fb028a062c25c84bb19462bbc2e0443783ea07544698409049e0afc21b854484f70abc406825b0e9100be01785410d4e15042e9802f80ae00bc38a8b0f00571034605802a805f1504017805704f61844605881c84f7015c3068883019e30f426e84b308a2207c469840d134e298c0f28aa7036a09ec3038148805f1504307805710aa2074017861180aa1d4a307c0570c1d181e30382be8c1f183c2068b0e8c1f18343078aa11019183e0178b0e8c1b0154589460b8ac206ec2ee45418a8215be02b85c68a83182c2e3402b805609640cd8aa50a8215bc13581688c1701545878609881a2a845994607849e08b4602456f8502096401588d30a8227ec0b442538ade094c2e4458988a2204212dc1f50816269a0cbc19704b62b5a0cbc25b0af2065c2c445f190fa114443f419784b6065c2f5c5ab0af1150612c802b0bd5065e12d8c0b0af2065c2a045eb98a609b44c4457d80b2206212dc57d08a6162412d45e188aa222a2edc9af111915f62be858b88a6162c12d457d88a611542be804d0d6d173e22984550b9d17562e385788ba7114435445c788a6096e22a86b684a70964129825a8b8b014c32545bb968a2b5a2d7c1b516c916ae2c885a380b2219a2c8c45100b221a22c5c45500b221da2c4c057161d094e1298c530455161e1278c528b0b136c4c0439187220e3c3864583880a2a722c0caf50a8915fe026862c8afb21340cb86568af70f2c225841e8af31aa422886a68a8b0b141f288d687630f0c2a241a38346180219ac2c711e90c7e19a83b1063d15ae228885c8abb017c2ed4551808210ba2a4c64708a219122a3c0170d8115060268afa8a7f0f841e4453d85ea14de1d6821487930b1c49d426f84de0f2229ac0170f2d09be1c183bd04dd14ce67388088a5701cc18a429587b20e0c58f8483052a0ae423c8be28a4b0c5c6394523814a2b0228fc0170f4513b655287a116cd0db619286ee85370a6c1b6807c8957005c3d641f3802e1ef2068c0d1011613b2081c451101d03fe02e8cbc81a3034407f810302ce07cc2558451103912ae0b38103095607ce23e881e81ff03fc0688167020607ca28ec05103ef114c32b41f388a60c0458740ff81a21154483810301662c3c028845301fd059e01388f5001e04641e28b6d146a08e412782bf03d625cc4b040d181a2022e0f980270206059c0fb83c307c224340d78a0904fa2d8410c82bf049e2834045816883ef059c08181f3004e24fc53a8ac304aa052c15f827704520a440d6416783e609645b3893f02ce0f0c1358c4081a32c3c068851d03ee144228ecb0f01a2017c0fb842c8a1f115443b40d181a22c3a27bc45509ed034628780d10a23017c592450f81a2140602f842d88aa114c43b4369885a))))) (q (q (q (ReplayFast.packedGroup 6 0xc0602f8c4d06010d2e186806702ba021405b83cf0af90cb64df85bc863b0f342be431597e6142a0a8c1511509090e1ed824303260552172c34106a50b6645386648577015c2a04207857e110c16c41578e82013c31a41538022055a033c23f00ce081c0a982bb038e101c5b98a770452064c61742bb840e019c0a9823f07b62314114827d04ee0afc5cb8b54840f14c403341db80a6076a04dcb6b0135044e141811283b701742fd406780ce2c3c33081da83ef014431e41db83b6147422a81db83b62d7c636806708fa1144033847483b7076c330805f09ee019c1a541db80ce2c3a060c05d1665027622a81f680cf019c04e80bd847e2a5a04ec06703221984020838903b6006404e86610082030405e862a830f053c5b940bd80ce08fc114827f032219840208057030e05bc0e982bf16e6084c05e80510bb1061e11f805700ce08a413f8389032230344628b5f07ae01040ae825d179a2d541348b73173a106c1be839d06f6043402f8699040e2f7c1ff40c1981a019c0c8848314a6027402086610c560274020801900ce19841c481870182091602b82b681830094060812d0716128a0c3c067032219841c4812702ba0914462823f16da061a122c067032208de24188c507b608fc611420790661b442da87091422213a04ec01900ce06443308041071202740edc3ad024e044418a83ad06f6039c462409d813a198423781cd80a6314204ec0670322198402082c702ba231460683db047e08a413f81cd013a0fa4611831d0a1610645b98bcd147e02f4196409d80ce08fc114827f032219845ae8b5f02ba076c103816f025a0afc0a7809d16e60d840e988e10129081e11f822904fe0f6c4628b5f032201045e6825d030e2dcc15e8b5508ee106c102839d07fe0dec1b5810d0129076e330832c839b0734033866103b6019c0c8823f118a0f6c6118483045209fc11b816f04d22e741be8c0d0cc2017c172820711e60e4c180423788060afc0e9844316e60b64109835b13ad076e11f822904fe0f6c4628b5d03220b1c52183dd09062d5415f814f088e2dcc1fe88e106ba122421d41cd8cc213820c3c18704ba279415e81da832308dc53c414f829e064453c82be80cf00640338041048a1d3402081bf88a21d2a0a9c1bf03222dca033cc0d0576091403383d102a607343a74153858e019c1e881210a4e19841228153098a13942a78add0682014c2ff454f80a6153a293c245157513a602083a58dae114436a42cb98ba1902122c245057714c4033424587a2019c12281cd833627d460d827d047e2dcc0df81c70399091602e804f0cc215220a9c3d1118a08fc1248229183605840b1827d02e6077c5b98153037e07361d28a84833b11443664121881625fa033cc0d00cd02765af819116e6073448a88e10131019e3308041013a13a42fa873d0e7615c417a866107120574462823f02420924114829f050a0aec15c828b051e2a0c122890102e606741be83f702c22394262809f087a019c16544e9813a19840208b07013a2d740008661058e0574274852705ea03fc12d88c507b608fc1248229053e0a1415d82b905162a0c0b9819d11ca15f41a4809f18260262293c661009e154a274c661009e18a204ec661008217e4293866116ba000402d857f05ea0574274842703c2015c02885d1118a08fc1248229197624ac14f82851826131419f828b1506026424d809c89d3198402880ff0bfe13a45d4457f8cc201442a7452780b61984293457d881225fa18ec40f063915762dc84510b6d1516314804f0e75150602d8cb28a6b016c293c0510bed13ce31b84ed809e1d0a274c40907ba142a270c05f1989104653783650875063e4ab8c610e9d023611e822704520a7c1e08015023208e44f38b89011a063c54a438987b601ea065c0cb0d150dd640083411009055e0e88156865b0a04196434b80be33021a2c227171e08a207fc0ff140e1d3a196c34b0afe1a32176c1e9087506de02081b6818b0b2406242e383020e22155c04105d9096e12d84ec848b0f6c12242978fc60a5a149c04118c50a0602b855c84df0074279425b80aa149a129c05d123907d6068876a805704fc01540d181a200ba0c4c40b058e0f644aa826e822b0454672416b87b2230208ac115061504ae1558084822b010408a879900820d1208ac02f00ea015c0208059010a0f74675840b0791030e2048a9c816f01d429a402f8056339409580c3005600bc08a8795055e02da095c1150056010402b877502d614d208ac02b00ea045402b812b052607d4196412b80ea096c6754115805601d406180570ef2096c57840c38056057a05bc0590f3900be015801706e900ae017812b005602dc12d80c3132502de05b802f025600ac061c1890a8902de095802b016e0a044c940b7825628ac017812b016e00ac0c482c7188a033c2a082530d461a44359828311d2267410b80c3068226f41c689f905c61abc08a84e1064a0e9c274425388a21a94349828311d2014c12a8c95178e177a0c4c041075a2fcc1bd8bf1073900ae2be802f0256104451c802b145609645ba8b79045631a41298b671326307413e8189020900ae515802b1325104601784110a1a04ac02e8abe882310442bec12b0afa1144344457d80b619ba208c12b0822264c0cd88d304ee306415f8413849e3332208c02f0256) (ReplayFast.packedGroup 6 0x11dc0d382ba831f106447e821708720b1c17b83cd024210d4149818f000e26b44a18bd5054110d621c8cd1008210640338115056e10d40ba82cf188a0b4e4b1845f071a110c11688eb028e092425a88e909be25a41694443952e323221ac56308a2158217bc2f7086a106217bc2f719a210e601784190986231217bc041056e311403382f702290cd619a8008886f23a45718a96886b117c212ccc307b2258c1c189ff163e32344a788e905062ae220cc41b0832334220dc02f14fe08dc462823f17f609541148901050a12045cb4419823e264a17bca5b151e1ab211bc8c5047e29e453f8255046e0b8c64b418184b22312010c4251742008429d818116ce30445be4021974206040108419047a0bda20cc18112910a86150820887c70f945f843cf8bf22c2215dca8b13c230ba12dc2bb04b50ec6028873286cb046c017415380ae2cb43e241379446306c5d08a0a81f3280c0a9401f856a007c12880f9026e03a2176c2c7148503ee32080410c9501260cd827713ea0d1c517836306ce0d9402483b104e603ec17643b184ee03e4176cb6305d90e4e3548a9d0cdd02261c9808887572a741c8c0550e9906de60581b683e707cc2c942fd85d600ba17bc1011489019603280a08117022c01742d785ae00b407982f700b2015402b886d10ea206c3a78177136a12f42598ae5152d0bde16b802d01e6019c35286ad00ba017c3aa80c10d250b660bb81750b9100b617e82f705b20f7c0208453005a0aac01480590d5100b616c845305ee01040168bc50b890bde020811f161e0b641e783df0082114c4858b2485b30bf41e783df05b221dc5a9865700a2242c41842d98082221402c80530b8e329c32b40c1952e31f447440ad815a0b6406082f707c6018459a830f88aa114c5a140ad85b20bdc1f18061015a0ec406083c30266114c550830f009e0134336430f8bba015430042f785ee0302122c0510f9907ce229859881830304122413180a21872060c0c1015a0ec41e181310c9607cc16fcaa1009e2cca0f9c11f103d04c61e180ad01820ec42288649023e2074550804f0ea503061f180ad059203040988b0e81830f0c55080c11649076e0ed8b24815b16ec1ee80ad15aa0b6416f80ad07c601cc5878adb03e602b459282d907860f8c0398b0f1542030216fc0ad05b203d60338b10815b114c16c80f500ce02b207ac2f705b20f8c07a806180c22c3a07ac2d905ee114c1ee83c5078610642f0817705e627644a283ab06fe139c26d850309362a8c56482df0a860fc407a830f00721b641c889390b79106616c82f708a60f740f985e085ef114c1f182f68717016c39b434d88a61f3216cc24507ca0ace22a81a484eb114c3f2424587ca03f20f9c2f307862bb20f0c2c71361069622987fe823f047c2b7811f00e601040d2411f823e01cc0f081f308aa114c28082af13720d34161841883e701cc0f0811f03e60b0c52c89b9055e01042a88175048a2e1425e84b3028a06e42f842458082220a0f9c073008214420f0c07300820aca08fc11f00e5049622a80f2823f019c020830a81e7019c0f940cd801e274c066811f050901ce030843500c20914079812500e6016c554412581e6016c21b8aa881e7017c0cb40e5823203941d6848c81af0464007823916da035c11988cb044d035e0078a95057e08b465289608127279c1338b8904b90026146812501922eb4004849e80c3024c1c580f30872018406b80570ba9069602b857881af024c079838b087201842718061058a296406b84b9098a06940afc1751499035e1628a5900c2139424d843d03c205d417a8ca3155e00e44f4840508120e34078837101ae1c542f88a4b02bd07861628a5900c206962e7842e80c3018416282cf0836069402b805b195e114433641a5859e0b1454e85830652102426284c900ae069422885630d6a32b416c41a58d661abc0f08cbb0372092413a81a488370b3c03082c50102296420d805b0d0e32ba21cc093071603cc21c80510885111e22886e48887015c62a4329887a13941d6837b06f20e341be83288873020416282b3059e14ac028805b18b232ba1c5c06701e60c34162815d071601d2092c8c704820e1c45c8125019903ce02f842d00be03cc049843900ae2c9416382cf065a296455f443980a21522214c2411322307219ccb2916190b3e0ba82f518060b3c1be8377071a2734557824909ba2d0411342618b9a11442e540f380ce017c21c4093812603cc130431d88a2211214ac2c5063903ce14a809300ae0ce204ec09d01e50d2e37484550db90ce628a85d4852b024c09882608503016441d426180ae31120c5c2610cb504c6049813100be015c0c586a08263330c14040ef867231ca049c295012616ea012c02518d208ac077892302620a12049c29501260acc1a5850113ee309c214845308aa0d361a6888d03c206e44b244298582106652c85ce86970b0452c8bdb0a22309c56d89f70e2a10bc1ec817516a60bc4487887d02bf06e40af42b3885212b20afc5c311662202049c29500ce02dc0498c2702be019c159409385820d2c049415f80ce057a049c06701250a5614a841908362b4402d8a5c88370eb4039827a8833017c29c438b881204aa09ec025025a029c09e4389825a0dae00e80ab02790a56464838307b20dac1cc80690a4a0a521b5ccc300a2)) (q (ReplayFast.packedGroup 6 0x16c25387ce82bf011c0af8cd081ab069406a87ec8123011c048859a8043002c010406186de01820a7c193029d06ce2018206833f03940cf41ab8a6a15120c4c0670355061e03382e68127231c146824701a20b1c07288f500110246048805f0f9d024617a80930ffa0d04029805d15ba189c39c84dd09a6144c04887f881272cd4049415b82b61f720b8c10902bf057c0a9416787ba0f220afc52f075a037c233415b8082054a0acc01102a706943f6414180a2013c3e78c0b0e7104760f6881900ba1d0208cc40d1441044e00887c0821f1d540f68ae8821b0454667851e820b103456d8a21085d03ee027809c80ff0cf44a181c9155a01fa056c0ad117d03ce05683e881df1f74075c4510fb503a61d885f281cb009c0174069848609fc0c38b5c80330a44144873e8023004400c80e5046a08ec1c183d9163e120c0348b5b084900460088cc30706039400c83d9163e08ec241806908a203aa063cb590739028e173811f10150066072823507060de41bb80191986324457b89ff00820e7408280c71236263c077822b01d20434535850d014601742a440ef81ca0e0c1bb837900820e744ff80c7198608ec093822301ce043c1d940e587060f6423284630452089c5cb826901de11e2008c38300822e04008892100320d944b683991919038e02982e6818f0f641c185250731004600880c705ce0d5c06a8739009e189a063c0111786004c02986268127017439c408f80ba0b9a008c06700820dbc008879b011e047c4088c910886330c2dc822d01f605d405182490125028e47488fe8127019c475879a811f01040088399081a01ce08f8810802301cc0478011192216fa008c01100e60e0c18380531986156a047c3d9070603541cc808f09ce0de418b8963187e0b52039caf700e6024c009897c80e705d4051838306ee0de4661838d011e139c17082f1196e01cc18b839880e7330c020807305a62462051c17507b20e0c08f8963071a11cc169882481270e0c1ec808f09ce019c16080f30c2a0ddc1c689530f6a15f44b5408f8022324408f8093011e156c2d4845f00a616fa049c11f00ce03cc3c182ed0311023e24784bb02bd0046648806707b20e0c020807306ee0e3458f839d02de11e4231822d0476120c0348c8d06b216a44128c4b0f05003e008800f085100460478011001e044c173400f8022046400782c5051a09045b68092811f09044e980e30022028c047805f018d028e18680e501c6004402f80a281c70c340718113886a039608c83af0225038e1868428811f04645b682c711ea023c07140118022059c01740c7870a1f040638cd101ca042602c82e681ef05c401740d780ba2cba047c239152e0a0c1198cb9011d031e00782c71462078408c80c706fa004402087c30b1a1d944f484d901ad010e02188a68177015c66840af8a5a1612046c3cd024101de21480088023004408c823d011a05644f3815b04e2074413f8bd30449011e0218a58800b001c0028043981a010a022c0750ed1010e16382f7008a03dc0238043023e0b1c1e3825d053e0a9c0d98b0e8087011c0228043087208ac634822700060f1c003827d057e02bc0e08ac100ee06bc05d8b92808f08d415c82bd056a011416283c5008601bc163800305860f1c003822704520924133826504d20474023811505e20ed41428109035e077c0a9814107520dcc26341418a36145c0a0851882a70b1c16285ea825f01642ea41098782072454240f7808603dc00f82510212089a07bc3c701ee08ac1148257025e25ec0d8412f8872011207bc045008610e400183c7000e09f413b82bf015e070456081af01ee2e4a08ec11d04ce0994137411d853e001c47182bf05162b9a084c26d04d609ba022c2c5078a010c0378045058e0bdc162805d0fbd011616283c5008601bc02e82c5058e0bdc13a4043858a0b1c17b83c71542010c022815319a1028e1a687c6808b0f1c55084388087010c00180070146228404a804502120af40018043014602540978951058e0bdc4ea41098006010c0518095025e001c084822913fa0afc08e829115cd04260018043014602544508007008b04241ad8b0280870f1c55082c705ee001c2428043057a0ae4101821103b2011419d8b02808b121416382f7078e2a8415e8203040a01144fe4211890a0b1c17b83c715420af41018205014627f40038077008b04241b54043890a0f1c55082c705ee001c0218203057e09e408e82b115cd010e1e38aa1058e0bdc00182c5000e084c057821100860114548810108320e4c21c8cd100b21f7a21cc2c708690e4e16382c5072610d608f8b0e88330d744a54393869a017c13a42f787820f144d080d0856f063c2ea42a1918a0b8c12a8c96831f0a8455f82a1031e0adc22880530bb90ade35280530bbd063e15084351922303408a818f0872010416382f7079a10640908293114e0e4c11488bd045a237c0d681b5029212d425c84b709be13ac27f82b7188a2afc22586b70d6a30e4332444b88a21abc3598417068211ec1884393800e09dc13e828309060e4a150c435031e10e416382f7079a10640908293033612a409c827d172e0a840038393997e070465a42a1883212a420682a108a20dbc2af8392854324a4336418f858e0bdc1e68419024210e421a8407031e066c4fa81390612112c19783ff083e) (q (ReplayFast.packedGroup 6 0xa0c47488bd090a05fc5b2826f036a063c0a48431096900ee0208197081a0c840cd8277009a03241468bb500120cd401d8a51090501362068aa100822aa400f813301f5003e0238043009a003c32f80730d75003e0008067001e1d5402380fa809b011c0008067022a0dbc018804d0d2d01ce0008041009a1b5c04486ec809b011c0008067022a0dbc1408031809a01f40188869136e25bc06f403180fa0134020803110a601cc20683aa806303ac026803100861c3a018c96f0166047c37e840d003e00c414a871a81d701f4026808910ee01f408f80891062103455080550ec5013602380590099037e38b88570112221203ec047009b063c3544031800225142c2401f809a0bac091801f009a01f427880de803f066c02682c5135e0f4c0a3800102ba04e4278840d00ce00441f4801f00362d2c018816f0576069c197841e803f01f4000815d02720134206832f029a15ec00f80eb057505361978a6f13ea09cc1b08350828f0cbc17d4137803600c45a5412380fa010408cc5d50213015459940eb809a070c000815d11be082203ec00102ba04e402684f1081a298c14189a703860ab4523404d809a01f4020860880fb01340db804100f301542ea404d809a01f403c80eb08a2013c31f40eb809e190203cc4a700f102c62b5885e80fb01f40268c0b037d01f60268c0b0e9901e602680790d3e1034550839080f3114422a804d00fa015403c407d831e1a6a03cc40d15421d2c026cc0b009a03ac058800102ba04e4241807d000e0cc403c407d8002057409c8123033609f4058806700ea0424198807c821300040da81c1199a32fc12483cd15562cdc16c8175190503ae253804c81630d9c1b08a6e809b03ac0cd82770002120c045827d081a2a8403380750212068c05884510e8e296c08c8759009a15da058c001081a2a840cd80eb0212022c0338075034609dc241827d0e8a296c08c87570aea01361e68cbf01620534026818e821303ac0cd82770002120c045827d081a2a840338075009e315c52d8119026e11442ad81090ca104de000806700ea022c0cd80eb009e315c08c8a5b04ee120c13e840d154215643278109879a32fc058814d01f701540c740eb881a2a8406fc0fb166502a613b819a8117022c206801105bd022e00881370139011619c808b008a1b6404580eb00a6159402c818f008e179a045c451008a03ac37585670db6022c32f804700a617a2045c00100821b5c5fb80530d76010c2f4404581d6000402280670a8e103404580df075a042422886e70dd6159c1e6819b04fa09dc054804302de17a415f844f016205340c78147065e070c20f414780821b5c24186e9037a0cac0a3837d06ee11941c6822d128e2e9a0a3c343162e2a6a054c19b04ee09f402086d700021aec5fb865f05d602a424182bd197d042608480df01d60eb41e685650d7a066c13e8277028e0af465f848300aa0bac32e4147833609dc13e83ad0d7a051c35c8043009e179a0a6c1e7069231d20a3c6bd019e0154054865c8213011437240eb8002004403385470082042436b80eb0d9d042602084510daa114400886cd0002019c2a380eb859e000206ac4e90671011619c800100ce151c0bb804502c2123c02083a50b0a022e008819d0d9d011600080670a8e05dc4e181470976011437584550dbe010400886d30b0a1b2a022c00100ce151c0bb89c3028e09241158227096a13f402281e3011608d40c58c47069611041f6846b16521b82045c00100ce151c4e18177028e12ec020808b08a21b5400080670a8e05dc4e181470976022c228858505a61b32045c01100821b3c2c286d6808b05dc45a89c68003022c5ae8001008a022c5118ba118360afc0f8827d13e605340d6408b811601161598044818b0a0c1d7820a808b03f40488045008203aa022c011008902f623483f0808b338405e80450816059a05ec10919a20354062833f017a05c40ad859482e301140848cd10ec206d40fd8a6d01aa0b9c17a80530c3e07243f7832502f2274205ec10919a201143b081b501aa0b9c05e85850976141402e8171038a2cd406b4171966a321a05ec0d505ce0424668804503f61d840da805314da0a2c05e854309ae13fc0b88a93008e07242cb8417082a11fc21f8a7304fa0ef465f40bd8ec203541738327017a07240b8c62502bf114404840c582123344022876101aa0b9c029805d02be266c062813f166a1432062c0d505ce0c940b88605038e03120b8c1c503921db20afc0d505ce187c02381c90b2a0d4c3f7415b808e0b9c029861e821303540844045808a024422887fa817b0c9406280470b2d01160ad804102be02f4022415f82be0354173805919a20d040ad809115420a0c54b840713fa08b411d8a5f16ca06d40a48451096a12e426f84eb11220e341bd83a706221fda0afc0910022337a0adc0d505ce056c33080d682b70354047850c82b3011c66840e3808e189206ac15901c6103406a84b119a1035607180d5012212a402a80ec82b3056407180d50122103419083ad01d90566071809108a2038c4c5414180822e0a06ac0d501c603f209bc40d18160c7a071c13701150356159836f026e0342048c1590fb2054c02087dd01aa0b9c0718627012233ca071c0e301ab03540a0862681ab056c0a980d50fb2057c2cd853d0e72064c0b88cd08327) (ReplayFast.packedGroup 6 0x1b4039804700e2003c5f3801101730b3c299407380ce01c400782ed00da09240c780b917ce0044167880500e6202205cc007031e003c14980cc80e7229426085090666201a004c0110012003c039853305da019c038800f00da02e41678be7008e001c0c780cd8916267c2c18361193d01ce0078cf48013003c67a8009001e3144007807308a213b2039c00f009e1d02004c0cd045609fc634822705da033c2c1800900e60654666844d06120f2c1fe83ff0786115c06e841d00b20efc0c740cd8b060236007846e80e7019c0ae808d00ce01c4007806d00a6154c31985e306822ec2038c07100e502e600788c704820a341c3829f019901ce020810f00e6160c0cb4073821e01cc05c8041058e04b401780e5008e23d4063824f04aa073c0cb813787a6101419b84230536107a012c0e5004a00ba096c2a100e5043e03982a100e602e401780e5021e044c08b8099014b09e409080a503d6104c06b40a5814e025204cc117022608a44fe8c95039e02940f5809906be04b2087c30d0082003c08740c781ca00bc007822718d208ac11a80d7050a23640b44025801e01045528259004a05bc11d822b018e2e6c1424103801e010402640b98206010405c412b857a104a091ccd3046e00bc072811702260afc06b812b024608a2095c237005e039408b812b02da0ef41e18137013208641108bd0826f01041af839d06b62e441bb412b846e00bc072812b022e044c00781d7043e087404c812d80820e741ad837708b61002095c1170456048e34781218a5209ea08bc113154a096408d812d16de31a40c2411384fe233a081c1030b0601040cb41038082003c1e74101852a00fa07dc50509761612075c15700b6014430040df801e044a06bc1eb03fa0afa05fc00b1749012601384ce807f00fc0b7804907b62314606823f04ae08a405f8c23051e0a9415f8449172e074c0d98b7306b628fc21d40bf807e01240c0806705ce08fc1148661118a095c0b782ed01ae0f745ae8661118a0f6c0c8814f00d20afc48b821b07fa0d7451640a9801e1f0403bc0510c31012600780bf08de02a403b803f009210aa05fc03f07c6047c047c05f05cd012600882c7113204f41c4801a807f00fc02f8048807f02fc0078ceb011e00fc067800f0092010402680df01c3003c67840df801e296c67a8663001e0f3417680e1045a278c06e845d06fa03ac0b980de81d7300c4758895049620a2070ca79044e17f41a240df879a037422283fa81bb010422c8b80819f0044060c00f0a65023e04780bf80ce00fc00782370147198414b4049801e11bc024811f05cd0126024808f87ca00bc0ff80e5158613ec50b803f04aa27c410e834f0131012601f8237030d00fe01f804900ce028c05f808e814700fc00781ed0092019c16380a30e6502fe17184fa8147009c26780fe809300fc033800f0092106c1734049801e106c01f806719e500fe01f800f04a61d5201fc7550022003c01f805b0a6500fe01f87550092011c02e808d801e010417380a3023e1ddc167859e8093003c07f403f807e01dc00880e5142e13ec0ff8255031a0a8c0538b60807f00fc024808980e201ce02080ee80e3003c020811f009b040c4084049802200fc3aa805d001e01041738085023e200452d8812807f03941f28a1709f607fc4be825502962d8401f819e801f0004033800f061a0224007830d01ba063c0008067033201cc007830d00ee00440248001018201c4033870300ba1d5454b88e9133a08b4131824902022fbc3808c21009a15a2024c00f0152033c000807300922a5c11688e9049223ac0b9821711fa08ec11a808d016601c40078067058e02fc52f8047112e04045b28909036a14844f688ec819f0374067818e81bb016400740cf809200040608073059e01c405f8c808193019c215408d800203040398a5b001e0c341638077008a023422386e68173014c16540a980b2063a04dc001061a019c02e80a880e30004007830d00ce01c4044cb35085501c604480450002019c007830d00ba1d5454b828313fa01640c7823b14be0004033800f061a01743aa8a97045a01cc5b281b5029212e42528059031e0a0c47480cf02ba22f45e9817f022e01c405c809b06fa31fc1bb40c1800201cc007830d00ce0304064805d086e1d52064c00100e601040ba855c8183003c020805300b2063c02382ca815303043aa4089801e0c3403b40738002019c02080b7166a0126000800f00ce0c34215400f801e00440cd80a916c600ec00f8a9f009205bc0f48347082101260008067003e04cc0ae8041009204da01dc0e10281003e01d800100ce057402082c7001e01d4205812a808712e42628c00801f0044000803b00ce0574021883b059e16fc007854900e6013c4c6875480e70044000803b10760b3c2df800f14b621b403b806700e601f6027875480e70a0c54b88e9017e08ec12b8a47131e03740fc404380ee004401d800100ce114441c8a5b059e16f403e804300e61d541418a9711d202fc11d8257148e263c06e81e480e71144021807280fb1144000803b002220e416785bd00ce02244fe828300f90226000803b002220e452d886b058e0f340908873059e16f403b815d068a04041168089009b0004474804d04922f62044c06700fb1d5402a818f008e01ce0278644809b0004033815d042e)))) (q (q (ReplayFast.packedGroup 6 0x1a402582f5042a024422883ad071501a6008801b19c1012e008801b009601a4038c2e700be0094004800f0f921f2c3e082e50b1901a60258011004a00ac03a811f0182013608f8025001e0b3c5f3404b803600bc17380250022017c036805902b100be007811f08de014c02c818f008e3142015c011003600ac033800f014500ae00383d100ce006c012800f0cc22d7c11f8c0d04520244243829f0056090c4f28069068a2ff4142828f12020fcc1fb83f50a1600bc026837b0632012c66f82f5166101b6004800f0f921f0404c8616809b003c073868f04b500be01280090fea1f5404c8622805708fc114829f16ba198403d8009001e05441458269050a0d141d6812706f6039c088401b800e00240078a67005600bc072804d04520484008853f012601b400d404d84aa093c003802b005e0e6c5194025809a001c04483e100490136044802b005e0134036c007031a299c04982f8809b022412a8007005600bc1cd80e514ce002400780110a7e024c1b481350037103c48383490036029c04b402b94fe001a012c22b044e008607b82311425001e008800700820134003806d004a00ac0388077008200940158021000e0b1c0238049016e1574534885908a2216a03bc041000e20d4228883680e31984017406d80120104058404d83aa2182015c02b0042001c02880410c8100ae01080070082114458240258042001c020811f01dd00860078041009a001e0158007001e106a003c0110056001c16380210092009431d804f046e1d12012c45100d9008603680250042001c0048075063a01c4023845110820ba42d84071801e06ac020852b08a2072a036c0250042001c036807500e2011c0fb40718012210c42382e90b6501b60158021000e0b1c02481f68057003c015806d0042001c03380110cc201da015c0250042001c004807100221f443e982e90b1e015c0158047015101c608f8020804b0044003884908a2212a010c0cf000f001c0078cf5023e001c012802100be0b9c0388595008e02ea038c2ff075a016c39a4025800e0094072802f00e2023402d8b4880e3017c435845110d900963308021800e009432784510ca1001e012800700420c04012800700420bcc10a83ad00e2016c301407188a2016c3004021801e18d40078c4e800f00840388661000e01d4179800f0b0a085424e84bb075a0294072802f03762f9c1ea817b179e11044f58037045a0cfc04f8aa51595029652d80e0800f01c40528007174a010a052c0210cc201d40dc80fb14b633e40388661005e02944b684b0814b1984072802f011a0d24181408d80820eb408b8b9880e30084052800f0cc201d452d807105ce0db43e540718cc201d400782f3005e011c04683250a861bbc26a80710b4a13f4507817b017902960108661023e01d40dc805f01f60b9c0178047065900ae0158cd080430094004802100ce029406686610c4103361798009058e03340c780491886194c03d85e5181a23140c08557049212bc2f640cd8012003c02b86610c61029601080250012198432640218012009401080a500ea033452d80090cd10336179853701ca00bc06e8a4f037603340bd80fb0b0a0bfc0da849d097600dc5e7809f045a08a45528ab106262b2a06ec0090ca903360048260804300240078d030012017c0108870804b0024007804f01320094066802f01ba038c028882081c702641648009001e014441388030dde205206ec009008214ac06e875c819b02640278009019a1d7400480dd88a21d6a066c23700490296443845111110096052809900121fe404c8024814b0264004800f00ce047c03a8a5b104102660298051009e003c04c80cd014a0cac1be82d109aa137c028808d001e0a541ea829506f60e341e6800f00822e9c0c7834906362d5c1b183f906ce11641ce852b14ce08a46098c74819b014c028800f19ea0144027800f12820e3404c837a818f003c3a083ad10310296028804f06f2014c00780998d06003c1d6846e80e70024007882a807708bc1c08493099500960048ce8804311444374009801e002401080ff00e6044c0958009024601ca010c073001e0bac20d40098012003c01d80730836011c1508583004204dc0638255039d002600481ed007601cc150800f0836011c01280270132044c05240cb81c61662039c009023e01cc04740af80b603a2039c5830012047c048805b01d9010e02b818e80430ad415c828513f90026004807302be010c0578021005d02be0218047001e02bc066846e815f0bf4010c3d7004101ce0398043001e106c0238635019a013c23785830e8101ce00780090f9901c6007882c808700240078cf117d600240078cf100e20a8403a802f01ca024c012804300e6003c6864073801e2f9c03880930022003c299845105ea1b2425780af04920fbc67a404381260044038800f100e169c36380430df602bc67a4025805e046c0124043801e14fc1cd840506d20472004c009001e010c008807308a2201c1f5807100ce05740208a5b00a60212039c00900ce01c4007880914b61e0a021c00907d6019c0ae8071001e01040088043010a296c2994043802200240388067001e0b1c186803f00da296c0bb837500860164272897701950026007800919ea003c03980cd08de160c279845101d5033600781cc80e7019c038800f05da) (ReplayFast.packedGroup 6 0x2d9425e81b50966050a00cc00100ce2a8403e4017800e02b200ac007000b16ec01780310009003e08680170215001600a8033006e006c00c842d000e008c002800e8033006c00c8023000a0004033815d007226340354019803600644c380d4803300ec0118005016600e403582170506008c002800102ba2a5c00c8a4711d227e4177403b800e008c0028039018a01aa01cc007020e076a01bc01505ba002c003858b0bd500560198007081a2a84599800700f20b1400a40338b9e009200fc2af003d00c60178031006e10b401940318076102c019803106fe01141e180370002019c02e812900dd00c601d83c3000200cc018801b058600fc01c843d08a6225406d403f8076102c0008125006500ee003803700662a841874037806600c400d840d036e2a8400381090b8d00ce0038031003600cc20681b715420462019c007006600dc592809b15a900de0038b25000e00c400d82c307be26bc01b83250be100de01b80070062006c0198001007210f416682f111aa00a4097403982ea327201bc001006605d464e80070062006c16183df135e17c419f843d09d60b34188805905e20e9c02e85d500d600a44e482aa8067001c07a80008063001c0008067061600cc01882f5000205d401b8bb115ba266426e84e7076e125c259848f007207740a281610746097c143803a806f00040198031007e12d40ee822d006e24f44e6403785ea00dc16683b7096a07741168175028a0e7c49e816111ca12f41078507070213bc250808300c900fe17a8001006200cc01b82cd076e05d426f8499097e0b84043803902c20e341cf83b901e204ec0698249007e11c41dd403f800e152c5ca854c806f05d417a84d509b6137c24c84bf09760b8401c816103ba05141cf83b9016a034c12f8471050e0e54268822e806700c417a8001006623bc0ba89e911e213541dc8499097e00e45d581610742034c12f829d08e20e54126849509e900ce003800100ce0c2a018c00100ce00cc01882f509f223bc0ba89e9071e108426a84df093212fc0438039006e2eac0b0825f041a018c14e824d014212442664033800200cc1b88aaf139a137412484b313820772019c00100ce00c603a840b022a07ec0998455134e062402e87a6805b1154016402f800e2c3a015c2b3000e03f2010c4551635000e1e283c10006008412a8a3480432e8407c401b87ce001c56d400b8036002c0108007004a011c0074025800e10ba010c0071649006e229801a803b001c033815d00de0c14079401b8016173c023850f000e003e029809c8017003c005801d023e00842e78007023e0b144d8801a8043001c162881d002a170a00ec007003a1fac01085c2803b007405f85ce803b001c00080d10061002e00e8453000e0e5c0038001008e2e9400580d10049008651280d0803b001c08f8b0f000e114c162801113620e5a00dc011161d00564d88010801f003c00a802b003600742d88599007a047c00885a6803b2af408f800708a616842d6803d0021006e003802b001e0054017801d000e00ac017811f0036001c007801500560c340108085005e114c082402f800e173c2e1402b800e003c00a82c5008e26c4008802b005e1fac08f881c805f003c00a8047058a26c4008802b005e0184018c245019500be3ed811f101d00ae0038435000e114c012c1310f8d008605f800700ce07ca00ec4530b25005600382c501a2009c48389db0092002c00a85550012013c2b94015800e03440058015143e001c06884530aca16c456381810ad9006e22985a0801f003c0038c0f058a26c467a80118266007a007c007023e004400380d1001e241a008c7f108a61fa2007c00b181d0026003823701a1001e015801b004a00240078011000e14cc52d8cf4803700ac08140078202001a004c01b003a0454033800700420b9c2048009084e142c18a809108a2016c35f400980ce003c00d80090cc2185a004c01b0082003c3e180090f92026406f401d80220094015801d000e0024007803f14520d54061829506460d9c63a81df040207bc4c78c95199a2e5c124846102c60df4262843d05a21512015c11f004b004400e80250036001c007805f05ce030c05740258036003c020806d0f850086003830d007d007600e803f000d007654f80068037001c00d818f05b600fa00dc00f0102106a003c007003608ac113801d07c2008200ec02b001e006c1138025002208fc03a801d023e010c026859c803b0044015801d00e100ae015802f003a023a017c0e1005700bc00ec02b0086003c03380250022006c1468075023e0dbc00e818f0066012c03988090d920264018863680970094004811f001e0c3422888071052026431a896f00aa031c13d401d8056010c00e80328087019c08f800f0022009405c80748067047c0078be6803b006c1158c69001e010400e852b18260a145cd80ab012900ae00d8227045a0094004809101c21144008823f0fae01d43fb81b900b6052439b83290971006e01580090022003c00d811f004a01d402582490a660f541678be70066314404c8d028067047c0078047031e229445881e30686131426083290a1210cc02a846d0e81006e00d800f19e2006c0348033001201443108047008500ce019801b012100ce00d80690066004422880250fae0264065804280d3006c67c801b004a)) (q (ReplayFast.packedGroup 4 0x3444b801788aa0b5a00ac02f02d6002a008c02f0016000401e801f00ce00443aa816b000e085c5de800100ce12ac54b88e9045a092461080248023002c008889f002600e2008c055000e15e2005c02f00160054160808b07b2005c008808b056e001c2d540118b8e0164000801b00aa1d3c474824908aa21d45598876801700bc0058015000e00f400882c100360f6400b801d003210b4434401d80360004033807502ea008c008805d0039006601880350002019c16083d9002e01d40ba8023007a004400c80330076325413b80368077001c0e08c5a806f001c000806705820f6400b8075007a004400c8175004600c401a8455197e190c03f8482806b09f460b4033800200f4008817505820f6400b8045036206bc13b81df1756131424d8455006500c6003800100ce0b041ec801700ea05d4011803d002200641e1806f006231a4113822b046a09f40d482bf006a00dc02e8c5a806f10ac32340358026148a018c001007a0b041ec8017008a00441e1806700ea05d4011806f003209240b084c5097a017424d84b3006208a413b81a9085a00ce003864317b6004c3858ac1013e00d2018c22d044608ec11a814314be2c72011c023000100660008067002e01d40ba80190786013c037802385062a5c47489fd045a08ec1248a5f02c2) (q (ReplayFast.packedGroup 3 0xc5bf8228800b0964002800905520f6c0aa817d032204d2004c00507b6009c0aa81650d1d00165d0800504aa074a002c00505320f6c6114005801200145d080d7004e000c48a8b7b0129000e0018048801f001c006806702a6001c006806700410036005800703ea034461a400b823e0002002c1a10003001c002802f00160044000802d000e002c0178011002a005c01e801f001a03142168001007a007c064400d801600bc44f8013002200540008067007a007c007889f002600340008067007a00a4022801f08aa0b6400c842b00a6085c474855b0bde092406c4019807a007c2164017802e0002006c0010586) (ReplayFast.packedGroup 1 0xb0056000400380d0800304fc00182b700ae0002001c00d001e231411f8ba1000a060c4f2802712e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19618 : (runProg 6 (evenMask 217) (s19618,get4 s19618 0) p19618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h57 h73 h89 h104 h122 h123 h125
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u40 := (R u104 Z2030 104)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u104 Z2474 104) 112)
  have u110 := (R u112 (R u104 Z2478 104) 112)
  have u108 := (R u112 (R u104 Z2481 104) 112)
  have u128 := (R u112 (R u104 Z2484 104) 112)
  have u80 := (R u112 (R u104 Z2485 104) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s19618 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z7644,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1194,Z2680,(R Z6944 u123 123)⟩,⟨⟨Z300,(R Z7828 u123 123),Z300,Z300⟩,Z1506,(R u122 Z3202 122),(R Z7094 u125 125)⟩,⟨(R (R Z614 u80 80) u108 108),(R u104 Z1851 104),Z3799,Z7356⟩,⟨Z1018,(R Z2159 u58 58),Z6799,(R Z7510 u123 123)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7673,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1247 96),Z2784,Z6966⟩,⟨(R Z377 u40 40),(R u96 Z1600 96),Z3399,Z7145⟩,⟨(R (R Z719 u80 80) u110 110),(R Z1923 u69 69),Z4803,(R (R Z7397 u123 123) u125 125)⟩,⟨Z1042,(R u48 Z2249 48),Z6822,Z7541⟩⟩,⟨⟨⟨Z182,(R Z7757 u123 123),Z182,Z182⟩,(R u122 (R u89 Z1343 89) 122),Z2841,(R Z7008 u125 125)⟩,⟨Z503,(R u113 (R u65 Z1695 65) 113),Z3501,Z7211⟩,⟨Z894,Z1989,Z5717,(R Z7432 u123 123)⟩,⟨Z1124,(R u113 Z2509 113),Z6863,Z7568⟩⟩,⟨⟨⟨Z247,(R Z7792 u123 123),Z247,Z247⟩,(R u32 Z1432 32),(R u122 (R Z2995 u121 121) 122),Z7055⟩,⟨Z548,(R (R (R Z1789 u3 3) u33 33) u51 51),Z3645,(R Z7276 u123 123)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R u112 (R u104 Z2065 104) 112),(R Z6746 u123 123),(R Z7485 u125 125)⟩,⟨Z1161,(R u113 Z2605 113),Z6903,Z7606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z7651 u125 125),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1199,(R u113 Z2719 113),Z6949⟩,⟨⟨(R u5 Z314 5),(R Z7836 u125 125),(R u5 Z314 5),(R u5 Z314 5)⟩,(R u96 Z1546 96),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R Z7106 u125 125)⟩,⟨Z647,(R u104 Z1863 104),Z3821,Z7362⟩,⟨Z1023,(R u122 Z2182 122),(R Z6804 u123 123),Z7525⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z7680 u123 123),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z2795,Z6972⟩,⟨Z385,(R u96 Z1604 96),Z3424,(R Z7157 u125 125)⟩,⟨Z724,Z1934,Z5092,Z7405⟩,⟨Z1077,Z2313,(R Z6828 u125 125),Z7546⟩⟩,⟨⟨⟨Z192,(R Z7764 u123 123),Z192,Z192⟩,Z1360,(R u104 Z2876 104),(R Z7020 u123 123)⟩,⟨(R Z508 u73 73),Z1712,Z3524,(R Z7237 u125 125)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R u104 Z2007 104),Z5795,Z7454⟩,⟨Z1131,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R Z6873 u125 125),Z7573⟩⟩,⟨⟨⟨Z263,(R Z7802 u125 125),Z263,Z263⟩,(R u96 Z1446 96),(R u57 Z3002 57),Z7069⟩,⟨(R Z559 u73 73),Z1813,Z3665,(R Z7286 u125 125)⟩,⟨(R Z983 u81 81),(R u112 (R u104 Z2073 104) 112),Z6769,Z7492⟩,⟨Z1178,(R Z2626 u123 123),(R Z6916 u125 125),Z7612⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z7659 u125 125),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u96 Z1229 96),Z2734,Z6955⟩,⟨Z333,(R u96 Z1556 96),Z3335,(R Z7116 u123 123)⟩,⟨(R (R Z666 u69 69) u73 73),(R (R Z1892 u33 33) u53 53),Z3863,Z7377⟩,⟨Z1028,Z2204,Z6810,(R Z7530 u125 125)⟩⟩,⟨⟨⟨Z139,(R (R Z7687 u123 123) u125 125),Z139,Z139⟩,(R u89 Z1335 89),(R (R Z2810 u51 51) u53 53),Z6977⟩,⟨(R u104 Z398 104),(R u96 Z1608 96),Z3437,(R Z7166 u125 125)⟩,⟨Z767,(R u104 Z1954 104),Z5339,(R Z7410 u125 125)⟩,⟨(R (R Z1093 u69 69) u81 81),(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z6846 u123 123),(R Z7551 u125 125)⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),(R Z7774 u123 123),(R u5 (R u1 Z200 1) 5),(R u5 (R u1 Z200 1) 5)⟩,(R u89 Z1389 89),(R u57 (R u49 Z2904 49) 57),(R Z7026 u125 125)⟩,⟨Z518,(R (R (R Z1737 u2 2) u33 33) u50 50),Z3613,Z7257⟩,⟨Z926,Z2015,Z6717,(R Z7467 u125 125)⟩,⟨Z1138,(R u113 Z2552 113),Z6886,Z7591⟩⟩,⟨⟨⟨Z287,(R Z7811 u125 125),Z287,Z287⟩,(R u96 Z1456 96),(R u57 Z3015 57),Z7083⟩,⟨Z565,Z1818,Z3719,(R Z7306 u125 125)⟩,⟨(R Z988 u81 81),(R u57 Z2086 57),Z6781,(R Z7500 u125 125)⟩,⟨Z1185,(R (R Z2652 u50 50) u51 51),Z6932,(R Z7621 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z7665 u123 123),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1241 96),Z2769,Z6961⟩,⟨(R Z349 u69 69),(R u96 Z1560 96),Z3352,Z7137⟩,⟨Z702,Z1911,Z4352,(R Z7386 u123 123)⟩,⟨Z1038,(R (R (R Z2236 u108 108) u111 111) u123 123),(R Z6816 u123 123),(R Z7537 u123 123)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z7746 u123 123),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u89 Z1339 89),Z2836,Z6993⟩,⟨(R (R Z484 u2 2) u9 9),(R u96 Z1648 96),Z3495,(R Z7186 u123 123)⟩,⟨(R (R Z775 u80 80) u111 111),(R u104 Z1962 104),Z5531,(R Z7422 u125 125)⟩,⟨Z1102,(R u48 Z2406 48),(R Z6855 u125 125),(R Z7560 u125 125)⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),(R Z7785 u123 123),(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,(R u89 Z1400 89),(R u122 Z2988 122),Z7041⟩,⟨(R (R Z536 u3 3) u9 9),Z1762,Z3639,(R Z7270 u123 123)⟩,⟨(R Z933 u81 81),(R Z2029 u111 111),(R Z6729 u123 123),(R Z7478 u125 125)⟩,⟨Z1143,(R u122 (R u113 Z2556 113) 122),Z6892,(R Z7596 u125 125)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z7821 u123 123),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u89 Z1498 89),(R (R (R Z3103 u108 108) u123 123) u128 128),Z7089⟩,⟨Z599,Z1834,Z3760,Z7339⟩,⟨Z999,(R (R Z2134 u73 73) u121 121),Z6794,Z7505⟩,⟨Z1189,Z2675,Z6937,(R Z7626 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z7647,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1195,(R u113 Z2708 113),(R Z6945 u125 125)⟩,⟨⟨(R u5 Z304 5),(R Z7829 u125 125),(R u5 Z304 5),(R u5 Z304 5)⟩,(R u89 Z1509 89),(R (R (R Z3208 u110 110) u125 125) u128 128),Z7095⟩,⟨(R (R Z616 u80 80) u108 108),Z1854,Z3800,Z7358⟩,⟨Z1019,(R u122 Z2170 122),Z6800,(R Z7511 u125 125)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z7676 u123 123),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u89 Z1281 89),Z2785,Z6967⟩,⟨Z380,(R u96 Z1601 96),Z3413,(R Z7150 u123 123)⟩,⟨(R (R Z720 u80 80) u110 110),Z1924,Z4942,Z7399⟩,⟨(R u5 Z1045 5),(R u48 Z2255 48),Z6823,Z7542⟩⟩,⟨⟨⟨Z188,(R Z7758 u125 125),Z188,Z188⟩,(R u122 Z1348 122),Z2870,Z7009⟩,⟨Z504,(R u113 (R u65 Z1701 65) 113),Z3503,(R Z7214 u125 125)⟩,⟨(R (R Z904 u2 2) u17 17),Z1996,Z5764,(R Z7433 u125 125)⟩,⟨Z1125,(R u113 Z2511 113),(R Z6867 u123 123),Z7569⟩⟩,⟨⟨⟨(R u5 Z250 5),(R Z7793 u125 125),(R u5 Z250 5),(R u5 Z250 5)⟩,(R u96 Z1440 96),(R u122 (R Z2996 u121 121) 122),(R Z7066 u123 123)⟩,⟨Z555,(R (R (R Z1791 u3 3) u33 33) u51 51),Z3647,(R Z7277 u125 125)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R u112 (R u104 Z2067 104) 112),(R Z6747 u125 125),(R (R Z7488 u123 123) u125 125)⟩,⟨Z1167,(R u113 Z2613 113),Z6905,Z7608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z7652,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1200,(R u113 Z2720 113),Z6951⟩,⟨⟨(R u5 Z315 5),(R (R Z7842 u123 123) u125 125),(R u5 Z315 5),(R u5 Z315 5)⟩,(R u96 Z1547 96),(R (R (R Z3261 u111 111) u125 125) u128 128),Z7108⟩,⟨Z654,(R Z1868 u108 108),Z3823,Z7370⟩,⟨Z1024,(R (R Z2184 u108 108) u110 110),(R Z6805 u125 125),Z7526⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7681 u125 125),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z2796,Z6973⟩,⟨(R u104 Z386 104),(R u96 Z1605 96),Z3427,(R Z7161 u123 123)⟩,⟨Z735,Z1943,Z5198,Z7406⟩,⟨Z1083,Z2314,Z6840,Z7547⟩⟩,⟨⟨⟨Z193,(R Z7765 u125 125),Z193,Z193⟩,Z1380,(R u104 Z2878 104),(R Z7021 u125 125)⟩,⟨(R Z509 u73 73),(R (R Z1734 u2 2) u33 33),Z3569,Z7253⟩,⟨Z920,(R u104 Z2009 104),Z6143,(R Z7459 u123 123)⟩,⟨Z1133,(R u113 Z2549 113),(R Z6876 u123 123),Z7574⟩⟩,⟨⟨⟨Z267,(R Z7806 u123 123),Z267,Z267⟩,(R u96 Z1450 96),(R u57 Z3003 57),Z7070⟩,⟨(R Z560 u73 73),Z1814,Z3668,(R Z7289 u125 125)⟩,⟨(R Z984 u81 81),(R u112 (R u104 Z2074 104) 112),Z6772,Z7494⟩,⟨Z1180,Z2628,Z6918,(R Z7616 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z7661,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z1232 96),Z2750,(R Z6957 u123 123)⟩,⟨Z346,(R u96 Z1557 96),Z3337,(R Z7117 u125 125)⟩,⟨(R (R Z669 u69 69) u73 73),Z1899,Z3866,Z7378⟩,⟨Z1030,Z2209,Z6811,Z7531⟩⟩,⟨⟨⟨Z141,Z7733,Z141,Z141⟩,(R u89 Z1336 89),(R (R Z2813 u51 51) u53 53),Z6978⟩,⟨Z459,(R u96 Z1643 96),Z3488,(R Z7168 u123 123)⟩,⟨(R (R Z772 u80 80) u111 111),Z1956,Z5374,Z7411⟩,⟨(R (R Z1094 u69 69) u81 81),(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z6847 u125 125),(R Z7555 u123 123)⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),(R Z7775 u125 125),(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,Z1394,(R u57 (R u49 Z2907 49) 57),(R Z7029 u123 123)⟩,⟨Z522,Z1756,Z3632,Z7261⟩,⟨(R Z930 u81 81),Z2016,Z6719,(R Z7472 u123 123)⟩,⟨Z1139,(R u122 (R u113 Z2553 113) 122),Z6887,Z7592⟩⟩,⟨⟨⟨Z291,(R Z7813 u123 123),Z291,Z291⟩,(R u96 Z1458 96),Z3052,Z7085⟩,⟨Z567,Z1821,Z3722,Z7316⟩,⟨Z989,(R u57 Z2095 57),Z6786,Z7502⟩,⟨Z1186,Z2663,Z6933,(R Z7622 u125 125)⟩⟩⟩,⟨⟨⟨⟨Z87,(R Z7666 u125 125),Z87,Z87⟩,(R u96 Z1242 96),Z2775,Z6963⟩,⟨(R Z350 u69 69),(R u96 Z1561 96),Z3357,Z7138⟩,⟨Z703,(R Z1919 u69 69),Z4452,(R Z7387 u125 125)⟩,⟨Z1039,(R (R (R Z2238 u108 108) u111 111) u123 123),(R Z6817 u125 125),(R Z7538 u125 125)⟩⟩,⟨⟨⟨Z172,(R Z7747 u125 125),Z172,Z172⟩,(R u122 (R u89 Z1340 89) 122),Z2837,(R Z6999 u123 123)⟩,⟨Z497,(R u96 Z1649 96),Z3496,(R Z7187 u125 125)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u104 Z1966 104),Z5543,Z7424⟩,⟨Z1105,(R u48 (R Z2471 u40 40) 48),Z6857,(R Z7562 u123 123)⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),(R Z7786 u125 125),(R u5 (R u1 Z211 1) 5),(R u5 (R u1 Z211 1) 5)⟩,Z1403,(R u122 Z2991 122),Z7046⟩,⟨(R (R Z538 u3 3) u9 9),Z1763,Z3641,(R Z7271 u125 125)⟩,⟨(R Z934 u81 81),(R u112 (R u104 Z2058 104) 112),(R Z6730 u125 125),(R Z7481 u123 123)⟩,⟨Z1145,(R u122 (R u113 Z2557 113) 122),Z6893,(R Z7603 u123 123)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z7822 u125 125),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1500,(R u57 Z3111 57),Z7090⟩,⟨Z605,(R u104 Z1845 104),Z3763,(R Z7341 u123 123)⟩,⟨Z1005,(R (R Z2135 u73 73) u121 121),Z6796,Z7506⟩,⟨Z1190,Z2676,Z6939,(R Z7628 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z7648,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,Z1196,(R u113 Z2713 113),Z6946⟩,⟨⟨Z309,(R (R Z7832 u123 123) u125 125),Z309,Z309⟩,(R Z1516 u125 125),Z3222,Z7099⟩,⟨(R (R Z617 u80 80) u108 108),(R u104 Z1856 104),Z3813,(R Z7360 u123 123)⟩,⟨Z1021,Z2171,Z6801,Z7523⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z7677 u125 125),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u89 (R (R Z1301 u73 73) u81 81) 89),Z2786,(R Z6969 u123 123)⟩,⟨Z382,(R u96 Z1602 96),Z3418,(R Z7151 u125 125)⟩,⟨(R (R Z721 u80 80) u110 110),Z1930,Z4951,Z7401⟩,⟨(R (R Z1064 u17 17) u53 53),(R u48 Z2261 48),Z6825,(R Z7544 u123 123)⟩⟩,⟨⟨⟨Z190,(R Z7761 u123 123),Z190,Z190⟩,(R u122 Z1351 122),(R u104 Z2872 104),(R Z7014 u123 123)⟩,⟨(R Z506 u73 73),(R u113 (R u65 Z1704 65) 113),Z3505,Z7230⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R u104 Z2004 104),Z5767,(R Z7451 u123 123)⟩,⟨Z1127,(R u113 Z2513 113),(R Z6868 u125 125),Z7570⟩⟩,⟨⟨⟨(R u5 Z251 5),(R (R Z7796 u123 123) u125 125),(R u5 Z251 5),(R u5 Z251 5)⟩,(R u96 Z1444 96),(R u122 (R Z2997 u121 121) 122),(R Z7067 u125 125)⟩,⟨Z556,Z1796,Z3649,(R Z7281 u123 123)⟩,⟨Z967,(R u112 (R u104 Z2070 104) 112),(R Z6762 u123 123),Z7489⟩,⟨Z1175,(R u113 Z2614 113),Z6912,(R Z7610 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z7653,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u32 Z1209 32),(R u113 Z2726 113),Z6952⟩,⟨⟨(R u5 Z316 5),(R (R Z7848 u123 123) u125 125),(R u5 Z316 5),(R u5 Z316 5)⟩,(R u96 Z1548 96),(R u48 (R u32 Z3283 32) 48),Z7110⟩,⟨Z660,Z1871,Z3854,(R Z7375 u123 123)⟩,⟨Z1025,Z2189,Z6806,Z7527⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7683 u123 123),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1307,Z2797,Z6974⟩,⟨(R u104 Z389 104),(R u96 Z1606 96),Z3428,(R Z7162 u125 125)⟩,⟨Z761,(R u104 Z1951 104),Z5291,Z7407⟩,⟨(R (R Z1089 u69 69) u81 81),Z2339,Z6841,Z7548⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),(R (R Z7768 u123 123) u125 125),(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,(R Z1383 u25 25),Z2879,Z7022⟩,⟨(R Z510 u73 73),(R (R (R Z1735 u2 2) u33 33) u50 50),Z3577,(R Z7255 u123 123)⟩,⟨Z921,(R u104 Z2010 104),Z6267,(R Z7460 u125 125)⟩,⟨Z1134,(R u122 (R u113 Z2550 113) 122),(R Z6877 u125 125),(R Z7576 u123 123)⟩⟩,⟨⟨⟨Z284,(R Z7807 u125 125),Z284,Z284⟩,(R u96 Z1451 96),(R u57 Z3011 57),(R Z7080 u123 123)⟩,⟨(R Z562 u73 73),Z1815,Z3713,(R (R Z7292 u123 123) u125 125)⟩,⟨(R Z985 u81 81),(R u112 (R u104 Z2076 104) 112),(R Z6777 u123 123),Z7496⟩,⟨Z1181,(R (R Z2650 u50 50) u51 51),Z6927,(R Z7617 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z7662,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u96 Z1235 96),(R (R Z2757 u50 50) u53 53),(R Z6958 u125 125)⟩,⟨(R Z347 u69 69),(R u96 Z1558 96),Z3339,(R Z7135 u123 123)⟩,⟨(R (R Z670 u69 69) u73 73),Z1900,Z3868,(R Z7381 u123 123)⟩,⟨Z1034,Z2212,Z6812,Z7532⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R Z7739 u123 123),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R u122 (R u89 Z1337 89) 122),Z2834,(R Z6980 u123 123)⟩,⟨Z475,(R u96 Z1644 96),Z3489,(R Z7169 u125 125)⟩,⟨(R (R Z773 u80 80) u111 111),Z1957,Z5378,Z7417⟩,⟨Z1095,(R (R Z2347 u111 111) u125 125),Z6848,(R Z7556 u125 125)⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),(R Z7780 u123 123),(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,(R u89 Z1397 89),(R u57 (R u49 Z2910 49) 57),(R Z7030 u125 125)⟩,⟨Z531,Z1759,Z3633,(R Z7263 u123 123)⟩,⟨(R Z931 u81 81),Z2019,Z6724,(R Z7473 u125 125)⟩,⟨Z1141,(R u113 Z2554 113),Z6888,Z7593⟩⟩,⟨⟨⟨Z293,(R Z7814 u125 125),Z293,Z293⟩,Z1466,(R Z3075 u58 58),Z7087⟩,⟨Z588,Z1822,Z3724,(R Z7319 u125 125)⟩,⟨Z992,Z2110,(R Z6791 u123 123),Z7503⟩,⟨Z1187,Z2672,Z6934,Z7623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z7671 u123 123),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u96 Z1244 96),Z2781,Z6964⟩,⟨(R Z352 u69 69),(R u32 Z1577 32),Z3359,(R Z7143 u123 123)⟩,⟨Z705,(R Z1920 u69 69),Z4758,(R Z7393 u123 123)⟩,⟨Z1040,(R (R (R Z2240 u108 108) u111 111) u123 123),Z6819,Z7539⟩⟩,⟨⟨⟨Z176,(R Z7752 u123 123),Z176,Z176⟩,(R u89 Z1341 89),Z2838,(R Z7000 u125 125)⟩,⟨Z500,(R u96 Z1652 96),Z3498,(R Z7200 u123 123)⟩,⟨(R u48 (R u32 Z797 32) 48),Z1969,Z5547,Z7425⟩,⟨Z1114,(R u113 Z2506 113),(R Z6861 u123 123),(R Z7563 u125 125)⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),(R Z7789 u123 123),(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,(R Z1411 u123 123),(R u122 (R Z2993 u121 121) 122),(R Z7051 u123 123)⟩,⟨Z544,Z1765,Z3642,Z7273⟩,⟨Z936,(R u112 (R u104 Z2061 104) 112),Z6734,(R Z7482 u125 125)⟩,⟨Z1147,(R u113 Z2602 113),(R Z6899 u123 123),(R Z7604 u125 125)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z7825 u123 123),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u89 Z1503 89),(R u57 Z3118 57),Z7091⟩,⟨(R Z612 u80 80),Z1847,Z3793,(R Z7342 u125 125)⟩,⟨Z1016,Z2136,Z6797,Z7507⟩,⟨Z1191,Z2677,Z6941,(R Z7629 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),(R Z7650 u123 123),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1197,(R u113 Z2714 113),Z6947⟩,⟨⟨Z310,(R Z7835 u123 123),Z310,Z310⟩,(R u32 Z1530 32),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R Z7105 u123 123)⟩,⟨Z618,Z1860,Z3820,(R Z7361 u125 125)⟩,⟨Z1022,(R u122 Z2172 122),Z6802,Z7524⟩⟩,⟨⟨⟨(R u65 Z126 65),Z7678,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z2787,(R Z6970 u125 125)⟩,⟨(R u104 Z383 104),(R u96 Z1603 96),Z3422,(R Z7156 u123 123)⟩,⟨(R (R Z723 u80 80) u110 110),Z1931,Z4978,Z7404⟩,⟨Z1070,Z2295,(R Z6827 u123 123),(R Z7545 u125 125)⟩⟩,⟨⟨⟨Z191,(R Z7762 u125 125),Z191,Z191⟩,(R u122 Z1353 122),Z2873,(R Z7015 u125 125)⟩,⟨(R Z507 u73 73),(R u113 (R u65 Z1705 65) 113),Z3506,(R Z7236 u123 123)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R u104 Z2006 104),Z5785,(R Z7452 u125 125)⟩,⟨Z1128,(R u113 Z2516 113),(R Z6872 u123 123),Z7571⟩⟩,⟨⟨⟨Z262,(R Z7801 u123 123),Z262,Z262⟩,(R u96 Z1445 96),(R u57 Z3000 57),Z7068⟩,⟨Z557,Z1799,Z3651,(R Z7282 u125 125)⟩,⟨Z971,(R u112 (R u104 Z2071 104) 112),(R Z6763 u125 125),Z7491⟩,⟨Z1177,(R u113 Z2617 113),(R Z6915 u123 123),(R Z7611 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z7658 u123 123),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u32 Z1215 32),(R Z2731 u125 125),Z6953⟩,⟨⟨Z331,(R (R Z7851 u123 123) u125 125),Z331,Z331⟩,(R u96 Z1549 96),Z3328,Z7112⟩,⟨(R (R Z665 u69 69) u73 73),(R u5 Z1875 5),Z3861,(R Z7376 u125 125)⟩,⟨Z1027,Z2203,Z6808,(R Z7529 u123 123)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z7684 u125 125),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1330 u25 25) u58 58),Z2807,Z6976⟩,⟨Z391,(R u96 Z1607 96),Z3430,(R Z7165 u123 123)⟩,⟨Z764,(R u104 Z1953 104),Z5337,(R Z7409 u123 123)⟩,⟨(R (R Z1091 u69 69) u81 81),(R (R (R Z2342 u110 110) u111 111) u125 125),Z6842,(R Z7550 u123 123)⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z7770,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,(R u89 Z1388 89),(R u104 Z2885 104),(R Z7025 u123 123)⟩,⟨Z512,(R (R (R Z1736 u2 2) u33 33) u50 50),Z3579,(R Z7256 u125 125)⟩,⟨Z923,(R u104 Z2013 104),Z6716,(R Z7466 u123 123)⟩,⟨Z1137,(R u113 Z2551 113),(R (R Z6883 u123 123) u125 125),(R Z7577 u125 125)⟩⟩,⟨⟨⟨Z285,(R Z7810 u123 123),Z285,Z285⟩,(R u96 Z1452 96),(R u57 Z3012 57),(R Z7081 u125 125)⟩,⟨(R Z564 u73 73),Z1817,Z3715,(R Z7305 u123 123)⟩,⟨(R Z986 u81 81),Z2083,(R Z6778 u125 125),(R Z7499 u123 123)⟩,⟨Z1184,(R (R Z2651 u50 50) u51 51),(R Z6931 u125 125),Z7618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z7663,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u96 Z1238 96),(R (R Z2759 u50 50) u53 53),Z6959⟩,⟨(R Z348 u69 69),(R u96 Z1559 96),Z3351,(R Z7136 u125 125)⟩,⟨Z671,Z1905,Z4296,(R Z7382 u125 125)⟩,⟨Z1036,Z2230,Z6813,Z7535⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R Z7740 u125 125),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,(R u89 Z1338 89),Z2835,(R Z6981 u125 125)⟩,⟨(R (R Z483 u2 2) u9 9),(R u96 Z1645 96),Z3491,(R (R Z7172 u123 123) u125 125)⟩,⟨(R (R Z774 u80 80) u111 111),Z1960,Z5381,(R Z7421 u123 123)⟩,⟨Z1101,(R u48 Z2359 48),(R Z6854 u123 123),(R Z7559 u123 123)⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),(R Z7781 u125 125),(R u5 (R u1 Z206 1) 5),(R u5 (R u1 Z206 1) 5)⟩,(R u89 Z1398 89),(R u122 Z2985 122),(R (R Z7036 u123 123) u125 125)⟩,⟨(R (R Z533 u3 3) u9 9),Z1761,Z3635,(R Z7264 u125 125)⟩,⟨(R Z932 u81 81),Z2022,Z6726,(R Z7477 u123 123)⟩,⟨Z1142,(R u113 Z2555 113),Z6889,(R Z7595 u123 123)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z7817 u123 123) u125 125),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u89 Z1497 89),(R u122 Z3093 122),Z7088⟩,⟨Z593,Z1828,Z3756,Z7336⟩,⟨Z993,(R (R Z2133 u73 73) u121 121),(R Z6792 u125 125),Z7504⟩,⟨Z1188,Z2674,Z6936,(R Z7625 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z7672 u125 125),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 Z1245 96),Z2783,Z6965⟩,⟨Z353,(R u96 Z1599 96),Z3395,(R Z7144 u125 125)⟩,⟨Z714,(R Z1922 u69 69),Z4789,(R Z7394 u125 125)⟩,⟨Z1041,(R u48 Z2243 48),Z6821,Z7540⟩⟩,⟨⟨⟨Z179,(R Z7753 u125 125),Z179,Z179⟩,(R u122 (R u89 Z1342 89) 122),Z2840,(R Z7007 u123 123)⟩,⟨Z502,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z3500,(R Z7201 u125 125)⟩,⟨Z883,Z1977,Z5550,Z7429⟩,⟨Z1122,(R u113 Z2507 113),(R Z6862 u125 125),(R (R Z7566 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),(R Z7790 u125 125),(R u5 (R u1 Z213 1) 5),(R u5 (R u1 Z213 1) 5)⟩,(R u32 Z1419 32),(R u122 (R Z2994 u121 121) 122),(R Z7052 u125 125)⟩,⟨Z546,(R (R (R Z1788 u3 3) u33 33) u51 51),Z3644,Z7274⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R u112 (R u104 Z2064 104) 112),Z6736,(R Z7484 u123 123)⟩,⟨Z1148,(R u113 Z2604 113),(R Z6900 u125 125),Z7605⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z7826 u125 125),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u89 Z1504 89),Z3158,(R Z7093 u123 123)⟩,⟨(R (R Z613 u80 80) u108 108),(R u104 Z1850 104),Z3794,Z7354⟩,⟨Z1017,Z2145,Z6798,Z7508⟩,⟨Z1193,Z2679,Z6942,(R (R Z7632 u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19618 ok19618)
