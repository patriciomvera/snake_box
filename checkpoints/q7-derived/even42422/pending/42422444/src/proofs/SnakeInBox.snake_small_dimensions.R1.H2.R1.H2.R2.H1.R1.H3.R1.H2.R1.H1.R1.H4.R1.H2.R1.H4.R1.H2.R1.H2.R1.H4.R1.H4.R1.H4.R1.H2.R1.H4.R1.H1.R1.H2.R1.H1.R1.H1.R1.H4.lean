import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s22103 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 9298086838244058185752) (lf 2113540) (lf 2113540)) (node (lf 3020201989) (lf 141298385207334) (lf 3020201989) (lf 3020201989)) (node (lf 113263389532298) (lf 8781397866791225835556) (lf 113263389532298) (lf 113263389532298)) (lf 3318163)) (node (node (lf 11476787339) (lf 7822320299542938452008) (lf 11476787339) (lf 11476787339)) (node (lf 12684992683) (lf 78074452492296) (lf 12684992683) (lf 12684992683)) (node (lf 1802453) (lf 130855440597066) (lf 1802453) (lf 1802453)) (lf 3408193)) (node (node (lf 114908697059465) (lf 9372081016405773746266) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638307581975) (lf 9396240396) (lf 34638307581975) (lf 34638307581975)) (lf 14832738461) (lf 3244411)) (node (node (lf 87421711769739) (lf 141297579147284) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228309023) (lf 1071967769371164692) (lf 4228309023) (lf 4228309023)) (lf 139654084813006) (lf 9371657641756916432920))) (node (node (node (lf 11074084997) (lf 9297870667660967264284) (lf 11074084997) (lf 11074084997)) (node (lf 100616656707719) (lf 13556596769) (lf 100616656707719) (lf 100616656707719)) (node (lf 61028197556239) (lf 891802891676336164) (lf 61028197556239) (lf 61028197556239)) (lf 3375377)) (node (node (lf 112710479093899) (lf 9372062977818008420398) (lf 112710479093899) (lf 112710479093899)) (node (lf 97318524510351) (lf 747672310437429256) (lf 97318524510351) (lf 97318524510351)) (node (lf 999917878962077846) (lf 909835984299442246) (lf 999917878962077846) (lf 999917878962077846)) (lf 3391821)) (node (node (lf 46732801187861) (lf 17248092168) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639513) (lf 90169483231246) (lf 8120639513) (lf 8120639513)) (lf 17114587343) (lf 7895909104260166680592)) (node (node (lf 8043618171440365453450) (lf 1157515274254319638) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96718788214909369626001440) (lf 7453223278585886048278) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 69827109511223) (lf 7379472332187444281368))) (node (node (node (lf 22541129293829) (lf 9371927859933582409756) (lf 22541129293829) (lf 22541129293829)) (node (lf 11342766217) (lf 1157536168196784198) (lf 11342766217) (lf 11342766217)) (node (lf 8781587041621250719886) (lf 111061815083046) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 3244315)) (node (node (lf 43432789811215) (lf 9150548933142830039098) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288719405) (lf 909801899304763400) (lf 3288719405) (lf 3288719405)) (lf 14564270233) (lf 3473761)) (node (node (lf 100615985488019) (lf 891801246301208588) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685107371) (lf 909809593067159572) (lf 12685107371) (lf 12685107371)) (lf 1810593) (lf 8043564121643404345360)) (node (node (lf 52228882915351) (lf 747686059164614682) (lf 52228882915351) (lf 52228882915351)) (node (lf 9445588753034933305504) (lf 10067279894) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1702428837122097210) (lf 7379508360984463310872))) (node (node (node (lf 110511187370117) (lf 9150422816960100646942) (lf 110511187370117) (lf 110511187370117)) (node (lf 95669055742090) (lf 10805477458) (lf 95669055742090) (lf 95669055742090)) (node (lf 14027399313) (lf 909820591136653354) (lf 14027399313) (lf 14027399313)) (lf 3326247)) (node (node (lf 7600842263877932630150) (lf 8855419053356566134862) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550840467) (lf 76973732954124) (lf 12550840467) (lf 12550840467)) (lf 122060489179290) (lf 3506545)) (node (node (lf 119307280507017) (lf 17248141326) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107741) (lf 909820588183601172) (lf 8389107741) (lf 8389107741)) (lf 136355549610152) (lf 7600761203478323494936)) (node (node (lf 8191075032088930599054) (lf 909817295487451172) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14564270279) (lf 738675009471676442) (lf 14564270279) (lf 14564270279)) (lf 1056895) (lf 7896044216647034552344)))) (node (node (node (node (lf 1138823) (lf 8043744270026546003992) (lf 1138823) (lf 1138823)) (node (lf 810742502202318980) (lf 17248370730) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12249052440094493458444) (lf 7453250307880231714852) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 3449251)) (node (node (lf 13624500363) (lf 7896134297435675148328) (lf 13624500363) (lf 13624500363)) (node (lf 12684992677) (lf 74774978134024) (lf 12684992677) (lf 12684992677)) (node (lf 52232641470487) (lf 15972810834) (lf 52232641470487) (lf 52232641470487)) (lf 3547567)) (node (node (lf 7674566190327676371080) (lf 10805583988) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639127) (lf 909804098328018956) (lf 12416639127) (lf 12416639127)) (lf 8523604059) (lf 3375485)) (node (node (lf 120407060603027) (lf 141298384551956) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325103) (lf 130849266352148) (lf 12819325103) (lf 12819325103)) (lf 139654017433774) (lf 6862945483724127797272))) (node (node (node (lf 10134560903) (lf 7527055294175667142684) (lf 10134560903) (lf 10134560903)) (node (lf 100066833784966) (lf 1318994) (lf 100066833784966) (lf 100066833784966)) (node (lf 131405666967751) (lf 909817292601770020) (lf 131405666967751) (lf 131405666967751)) (lf 3178773)) (node (node (lf 112710479126669) (lf 9371846809433940754486) (lf 112710479126669) (lf 112710479126669)) (node (lf 96218744414351) (lf 765686711362863112) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120901719) (lf 1071965571153510470) (lf 8120901719) (lf 8120901719)) (lf 3195219)) (node (node (lf 1237015) (lf 141296371925000) (lf 1237015) (lf 1237015)) (node (lf 16711622839) (lf 91268994875406) (lf 16711622839) (lf 16711622839)) (lf 761937) (lf 7895918111459421437968)) (node (node (lf 85835946946058649289785356) (lf 10805755926) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564833) (lf 738672810448420886) (lf 1564833) (lf 1564833)) (lf 1684412239320891446) (lf 6715398552731947221016))) (node (node (node (lf 40133852274697) (lf 6420223629252828135454) (lf 40133852274697) (lf 40133852274697)) (node (lf 11342749833) (lf 1157555959406379078) (lf 11342749833) (lf 11342749833)) (node (lf 5436465229) (lf 11141038118) (lf 5436465229) (lf 5436465229)) (lf 3375389)) (node (node (lf 1216014783430656015) (lf 9150566947541339553850) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 7583703057) (lf 74774710206472) (lf 7583703057) (lf 7583703057)) (lf 67626072694859) (lf 3424613)) (node (node (lf 6715326495144419672198) (lf 141296640360460) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819325083) (lf 738675003700232212) (lf 12819325083) (lf 12819325083)) (lf 2105553) (lf 8043618164838932889616)) (node (node (lf 34636696838159) (lf 10805788698) (lf 34636696838159) (lf 34636696838159)) (node (lf 179226167328839) (lf 8781541974282720559126) (lf 179226167328839) (lf 179226167328839)) (lf 140754468700348) (lf 6863008534118911098904))) (node (node (node (lf 110512261243017) (lf 7600977379558972555294) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941055131685) (lf 130852689182830) (lf 26941055131685) (lf 26941055131685)) (node (lf 185823505580115) (lf 93466407878698) (lf 185823505580115) (lf 185823505580115)) (lf 3309867)) (node (node (lf 1187857) (lf 9372026966613175435342) (lf 1187857) (lf 1187857)) (node (lf 1499283) (lf 84671790792716) (lf 1499283) (lf 1499283)) (lf 6241869853) (lf 3277175)) (node (node (lf 7969822190145161576584) (lf 1157536164438687758) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091067) (lf 13288128532) (lf 16980091067) (lf 16980091067)) (lf 16107798700) (lf 6641539518842936737816)) (node (node (lf 1318945) (lf 11141390374) (lf 1318945) (lf 1318945)) (node (lf 972891882211819656) (lf 10335436826) (lf 972891882211819656) (lf 972891882211819656)) (lf 2105599) (lf 7600959361861928157208)))) (node (node (node (node (lf 1089541) (lf 9372026936926361485336) (lf 1089541) (lf 1089541)) (node (lf 98967590576260) (lf 1071950180607967274) (lf 98967590576260) (lf 98967590576260)) (node (lf 13758980237) (lf 765702104794087460) (lf 13758980237) (lf 13758980237)) (lf 3383707)) (node (node (lf 42334217707533) (lf 7895990184446622285868) (lf 42334217707533) (lf 42334217707533)) (node (lf 34637770743847) (lf 675614719083724808) (lf 34637770743847) (lf 34637770743847)) (node (lf 65427317907479) (lf 15972860014) (lf 65427317907479) (lf 65427317907479)) (lf 3293511)) (node (node (lf 10403111059) (lf 1157503178686709768) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 76973733462028) (lf 105015642742935) (lf 105015642742935)) (lf 6375989279) (lf 3473789)) (node (node (lf 102815008776339) (lf 1318932) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819292319) (lf 130850071887892) (lf 12819292319) (lf 12819292319)) (lf 1974511) (lf 7822176175558769311768))) (node (node (node (lf 11208351879) (lf 7896044218846057807900) (lf 11208351879) (lf 11208351879)) (node (lf 26940786663433) (lf 950305) (lf 26940786663433) (lf 26940786663433)) (node (lf 131406606491851) (lf 90168141430820) (lf 131406606491851) (lf 131406606491851)) (lf 3277079)) (node (node (lf 6346382602072256233604) (lf 9372026953419035902006) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015105872015) (lf 9127477256) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564384981) (lf 1071967769774112842) (lf 14564384981) (lf 14564384981)) (lf 3342675)) (node (node (lf 47832447049751) (lf 141296639574028) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622825) (lf 9530130446) (lf 16711622825) (lf 16711622825)) (lf 1827037) (lf 7600833256674315042832)) (node (node (lf 103914386186381) (lf 1157536164975558678) (lf 103914386186381) (lf 103914386186381)) (node (lf 1548449) (lf 765694405528338454) (lf 1548449) (lf 1548449)) (lf 13872528070710259286072) (lf 7600842268271616311320))) (node (node (node (lf 92918464454791) (lf 7379454321087469649950) (lf 92918464454791) (lf 92918464454791)) (node (lf 32438747504683) (lf 141300532723782) (lf 32438747504683) (lf 32438747504683)) (node (lf 7583965257) (lf 11409178666) (lf 7583965257) (lf 7583965257)) (lf 3490077)) (node (node (lf 113809185431687) (lf 9372080998813587701818) (lf 113809185431687) (lf 113809185431687)) (node (lf 16174686383) (lf 78074720927756) (lf 16174686383) (lf 16174686383)) (lf 104576584825608357357961242) (lf 3285391)) (node (node (lf 7896026205551489900678) (lf 1157507577135939598) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094124085) (lf 891802890870751252) (lf 4094124085) (lf 4094124085)) (lf 23891705892) (lf 7896134284241535614992)) (node (node (lf 86441664369572614550765582) (lf 1157555956453589018) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 118211393151111) (lf 909809596288811030) (lf 118211393151111) (lf 118211393151111)) (lf 115457138711704186634616894) (lf 7822239225953552613400))) (node (node (node (lf 7379454317793297612932) (lf 9150566932148176764958) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538124898317) (lf 17247944820) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327135158293) (lf 93466676592682) (lf 64327135158293) (lf 64327135158293)) (lf 3457325)) (node (node (lf 44531361898505) (lf 9150566962934502342742) (lf 44531361898505) (lf 44531361898505)) (node (lf 11363464596172608667668) (lf 91268860657676) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8389369933) (lf 3408249)) (node (node (lf 50029859676187) (lf 1157555955648282638) (lf 50029859676187) (lf 50029859676187)) (node (lf 12684992669) (lf 950292) (lf 12684992669) (lf 12684992669)) (lf 69826572574799) (lf 7526983234382605828120)) (node (node (lf 270353) (lf 909818394999078950) (lf 270353) (lf 270353)) (node (lf 181424653697099) (lf 10335764506) (lf 181424653697099) (lf 181424653697099)) (lf 3162371) (lf 8855337958876459368472)))) (node (node (node (node (lf 1409392645) (lf 6420178592157042720796) (lf 1409392645) (lf 1409392645)) (node (lf 161631833489447) (lf 93469293887530) (lf 161631833489447) (lf 161631833489447)) (node (lf 44535523139655) (lf 130852890460196) (lf 44535523139655) (lf 44535523139655)) (lf 3211535)) (node (node (lf 9887797121270329483268) (lf 8043708253324154880046) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 34637770711055) (lf 7305649318299359805448) (lf 34637770711055) (lf 34637770711055)) (node (lf 122060287959238) (lf 999540) (lf 122060287959238) (lf 122060287959238)) (lf 3244363)) (node (node (lf 29139004497941) (lf 1157507576733286408) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825655849) (lf 9529622542) (lf 3825655849) (lf 3825655849)) (lf 14967070879) (lf 7895891089861657165840)) (node (node (lf 6862900449933387776138) (lf 17247928340) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114325151) (lf 693636813906198550) (lf 17114325151) (lf 17114325151)) (lf 68727597867061) (lf 9150341748868272947224))) (node (node (node (lf 13356032135) (lf 9371783744745506291740) (lf 13356032135) (lf 13356032135)) (node (lf 92919941079177) (lf 2105462) (lf 92919941079177) (lf 92919941079177)) (node (lf 131405532684431) (lf 90168141725732) (lf 131405532684431) (lf 131405532684431)) (lf 3424537)) (node (node (lf 7527046286980775231620) (lf 8043708259921224646714) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8781442908838841073806) (lf 9127804936) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564368585) (lf 130850071887954) (lf 14564368585) (lf 14564368585)) (lf 3318163)) (node (node (lf 1252047979033116695) (lf 1157515273583230988) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 67624193450027) (lf 1071934784425279502) (lf 67624193450027) (lf 67624193450027)) (lf 1826977) (lf 7527055287578597376016)) (node (node (lf 990895282853224588) (lf 141297311449110) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105529) (lf 108861718052886) (lf 2105529) (lf 2105529)) (lf 69827377979451) (lf 9150368770466037219352))) (node (node (node (lf 84122371432581) (lf 7895990176750040891422) (lf 84122371432581) (lf 84122371432581)) (node (lf 163831125229611) (lf 111061479899210) (lf 163831125229611) (lf 163831125229611)) (node (lf 16174948559) (lf 11409506346) (lf 16174948559) (lf 16174948559)) (lf 3211559)) (node (node (lf 113811198697607) (lf 8043744299713359953998) (lf 113811198697607) (lf 113811198697607)) (node (lf 16174686377) (lf 9395404812) (lf 16174686377) (lf 16174686377)) (lf 999920078253801626) (lf 3408241)) (node (node (lf 84628054252200188107210772) (lf 747686058359308302) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094074909) (lf 90168141053972) (lf 4094074909) (lf 4094074909)) (lf 16644964552) (lf 5829873772398985314328)) (node (node (lf 122606218076303) (lf 765702107411333156) (lf 122606218076303) (lf 122606218076303)) (node (lf 117661570228358) (lf 90170288537626) (lf 117661570228358) (lf 117661570228358)) (lf 140754603065534) (lf 9297978751853001097240))) (node (node (node (lf 10403029131) (lf 9372080983420424912926) (lf 10403029131) (lf 10403029131)) (node (lf 11879686315) (lf 7453115184498247565320) (lf 11879686315) (lf 11879686315)) (node (lf 14765719765) (lf 13288505414) (lf 14765719765) (lf 14765719765)) (lf 3424565)) (node (node (lf 82209907429036952849072136) (lf 9298276023513268551766) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 103366442524836) (lf 9395912716) (lf 103366442524836) (lf 103366442524836)) (lf 14832853149) (lf 3506553)) (node (node (lf 1270064574955225115) (lf 88520216494094) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 4228341815) (lf 1071965570347876372) (lf 4228341815) (lf 4228341815)) (lf 1648379043718479918) (lf 8043492068447412797464)) (node (node (lf 1319057) (lf 1071947981584711718) (lf 1319057) (lf 1319057)) (node (lf 113813212455051) (lf 891797396802551834) (lf 113813212455051) (lf 113813212455051)) (lf 3252619) (lf 7822347312344609701912))))) (node (node (node (node (node (lf 1106053) (lf 9371873814539030609944) (lf 1106053) (lf 1106053)) (node (lf 99517413531813) (lf 91270270631974) (lf 99517413531813) (lf 99517413531813)) (node (lf 119860459298954) (lf 747687706016137252) (lf 119860459298954) (lf 119860459298954)) (lf 3326211)) (node (node (lf 13624270987) (lf 7896107275837910876200) (lf 13624270987) (lf 13624270987)) (node (lf 11611234445) (lf 9126969352) (lf 11611234445) (lf 11611234445)) (node (lf 14765719765) (lf 13556940874) (lf 14765719765) (lf 14765719765)) (lf 3440961)) (node (node (lf 114910844559503) (lf 9372063014101892137072) (lf 114910844559503) (lf 114910844559503)) (node (lf 65425170161687) (lf 7453376395475658784780) (lf 65425170161687) (lf 65425170161687)) (lf 16980353181) (lf 3277179)) (node (node (lf 102815008792731) (lf 90170758299668) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341879) (lf 111058459639828) (lf 8523341879) (lf 8523341879)) (lf 139654084812974) (lf 6420223625954293252120))) (node (node (node (lf 11074117765) (lf 9371657643955939688476) (lf 11074117765) (lf 11074117765)) (node (lf 100617059360903) (lf 13557309514) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028197523471) (lf 891802894092255268) (lf 61028197523471) (lf 61028197523471)) (lf 3440913)) (node (node (lf 86321394720901) (lf 9372080992216517935150) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318524477583) (lf 93467615510536) (lf 97318524477583) (lf 97318524477583)) (node (lf 122060220711062) (lf 909835984567877702) (lf 122060220711062) (lf 122060220711062)) (lf 3457357)) (node (node (lf 10182836931263069331460) (lf 891801246032773128) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12416639157) (lf 7453223274187839537166) (lf 12416639157) (lf 12416639157)) (lf 14966972575) (lf 6346391609265000529936)) (node (node (lf 8043618172539877081226) (lf 1157516373765963798) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564861) (lf 738672807764066326) (lf 1564861) (lf 1564861)) (lf 66528440148023) (lf 7600833261072361553944))) (node (node (node (lf 40133315338245) (lf 9372026939125384740892) (lf 40133315338245) (lf 40133315338245)) (node (lf 11879653541) (lf 108862456348742) (lf 11879653541) (lf 11879653541)) (node (lf 8781650092566125297806) (lf 11140743206) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3277083)) (node (node (lf 43433863553039) (lf 9298122885732774887482) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288719377) (lf 909801899438981128) (lf 3288719377) (lf 3288719377)) (lf 16711884953) (lf 3490145)) (node (node (lf 118209782145171) (lf 909815644810723340) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685107355) (lf 82468875190292) (lf 12685107355) (lf 12685107355)) (lf 1777873) (lf 9371729694952907980816)) (node (node (lf 34636696870927) (lf 1157516374034399258) (lf 34636696870927) (lf 34636696870927)) (node (lf 47834058006599) (lf 10067296278) (lf 47834058006599) (lf 47834058006599)) (lf 1702429936633724986) (lf 7600869289869380583448))) (node (node (node (lf 110512261111941) (lf 9297996769550045495326) (lf 110512261111941) (lf 110512261111941)) (node (lf 102266125508746) (lf 10805493842) (lf 102266125508746) (lf 102266125508746)) (node (lf 16174948497) (lf 909820591405088810) (lf 16174948497) (lf 16174948497)) (lf 3195179)) (node (node (lf 7600842271574581174410) (lf 9150566958536455831630) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1482899) (lf 82472767504396) (lf 1482899) (lf 1482899)) (lf 1810525) (lf 3539313)) (node (node (lf 828750302635278472) (lf 891801246435426318) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685107381) (lf 93463991631892) (lf 12685107381) (lf 12685107381)) (lf 16174915757) (lf 6198817661073102192664)) (node (node (lf 8191210140627843104918) (lf 141298250973220) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13490512009) (lf 91269800181786) (lf 13490512009) (lf 13490512009)) (lf 1056893) (lf 8043618169236979400728)))) (node (node (node (node (lf 1204359) (lf 9150548914451132366872) (lf 1204359) (lf 1204359)) (node (lf 98967590600869) (lf 891806195512819754) (lf 98967590600869) (lf 98967590600869)) (node (lf 1495245659191222284) (lf 765702102109732900) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 3482023)) (node (node (lf 1155085) (lf 9372026945722454507560) (lf 1155085) (lf 1155085)) (node (lf 11611185293) (lf 82472499068936) (lf 11611185293) (lf 11611185293)) (node (lf 65426781003847) (lf 950354) (lf 65426781003847) (lf 65426781003847)) (lf 3211591)) (node (node (lf 7674638256168252850316) (lf 725156514947497992) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101717107859607) (lf 909804098462236684) (lf 101717107859607) (lf 101717107859607)) (lf 6376087583) (lf 3391869)) (node (node (lf 102814874558603) (lf 93469293232148) (lf 102814874558603) (lf 102814874558603)) (node (lf 12819325087) (lf 7919517716) (lf 12819325087) (lf 12819325087)) (lf 1974385) (lf 7379454317788934766616))) (node (node (node (lf 11208302727) (lf 7600842270470639566876) (lf 11208302727) (lf 11208302727)) (node (lf 100067236438150) (lf 1056850) (lf 100067236438150) (lf 100067236438150)) (node (lf 122609439695047) (lf 909817292870205476) (lf 122609439695047) (lf 122609439695047)) (lf 3277077)) (node (node (lf 112711552868493) (lf 9371900852629469298742) (lf 112711552868493) (lf 112711552868493)) (node (lf 131403384971431) (lf 765686711631298568) (lf 131403384971431) (lf 131403384971431)) (node (lf 8120901717) (lf 108859570946118) (lf 8120901717) (lf 8120901717)) (lf 3227987)) (node (node (lf 30238650343447) (lf 725157614727577612) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622761) (lf 93468018163726) (lf 12416622761) (lf 12416622761)) (lf 1056861) (lf 8043492064049366286352)) (node (node (lf 85837127537679366701088780) (lf 891801246972297238) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 2105535) (lf 91269531746326) (lf 2105535) (lf 2105535)) (lf 1684415537855774774) (lf 6862972505321892069400))) (node (node (node (lf 40134926082057) (lf 6641584558137745408030) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416524425) (lf 141300532674630) (lf 12416524425) (lf 12416524425)) (node (lf 7583965263) (lf 11141070886) (lf 7583965263) (lf 7583965263)) (lf 3391773)) (node (node (lf 1216014783430770703) (lf 9298140900131284402234) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 11879702701) (lf 1071931486024613896) (lf 11879702701) (lf 11879702701)) (lf 50033349713947) (lf 3539301)) (node (node (lf 7895918115861830975622) (lf 88520215658510) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12550758555) (lf 10334978068) (lf 12550758555) (lf 12550758555)) (lf 1712289) (lf 7600959357463881646096)) (node (node (lf 52228882882575) (lf 1157533966220705818) (lf 52228882882575) (lf 52228882882575)) (node (lf 118211393167559) (lf 891795197376643094) (lf 118211393167559) (lf 118211393167559)) (lf 2089087) (lf 7379517368183718068248))) (node (node (node (lf 6198790635083801870468) (lf 8043708244528061857822) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941055131661) (lf 141303217045614) (lf 26941055131661) (lf 26941055131661)) (node (lf 185823505596499) (lf 93466676314154) (lf 185823505596499) (lf 185823505596499)) (lf 3326251)) (node (node (lf 9346855575561) (lf 9372081009808703979598) (lf 9346855575561) (lf 9346855575561)) (node (lf 1532051) (lf 90169349013516) (lf 1532051) (lf 1532051)) (lf 6241820749) (lf 3309943)) (node (node (lf 972878685320454280) (lf 88520216166414) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 12685058221) (lf 13556596756) (lf 12685058221) (lf 12685058221)) (lf 16913105068) (lf 6715326495137909162008)) (node (node (lf 270367) (lf 17248337958) (lf 270367) (lf 270367)) (node (lf 1663051) (lf 130852219371546) (lf 1663051) (lf 1663051)) (lf 2105597) (lf 7822320290746845429784)))) (node (node (node (node (lf 872488965) (lf 9372062965723380514840) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 1157555957527330858) (lf 1368103) (lf 1368103)) (node (lf 14832738445) (lf 108862657576996) (lf 14832738445) (lf 14832738445)) (lf 3211529)) (node (node (lf 42334217805837) (lf 9372080991117006307372) (lf 42334217805837) (lf 42334217805837)) (node (lf 25841409253391) (lf 84671522357256) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426780905495) (lf 15972876398) (lf 65426780905495) (lf 65426780905495)) (lf 3342663)) (node (node (lf 1237139) (lf 88519813005320) (lf 1237139) (lf 1237139)) (node (lf 855785096552431766) (lf 1071933685047869452) (lf 855785096552431766) (lf 855785096552431766)) (lf 14967070935) (lf 3539325)) (node (node (lf 120407194820755) (lf 2105364) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114325175) (lf 8188248084) (lf 17114325175) (lf 17114325175)) (lf 1974481) (lf 7895963151853741735960))) (node (node (node (lf 13355835527) (lf 8043618171436002656284) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174537) (lf 1056884) (lf 31338833174537) (lf 31338833174537)) (node (lf 122609439694991) (lf 1071946879187402788) (lf 122609439694991) (lf 122609439694991)) (lf 3293463)) (node (node (lf 7526974222789667537028) (lf 9372062982216054931510) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 131403384938639) (lf 130851011411976) (lf 131403384938639) (lf 131403384938639)) (node (lf 14564384969) (lf 111058594201674) (lf 14564384969) (lf 14564384969)) (lf 3391829)) (node (node (lf 1252030385236410391) (lf 1157507577001721868) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16711622809) (lf 130851414065166) (lf 16711622809) (lf 16711622809)) (lf 1827033) (lf 7895981161854204739600)) (node (node (lf 121506572230797) (lf 88520753037334) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105533) (lf 8781415873493153955862) (lf 2105533) (lf 2105533)) (lf 13872528070710125068344) (lf 7822203197156533583896))) (node (node (node (lf 110510650499207) (lf 7895963155152276619294) (lf 110510650499207) (lf 110510650499207)) (node (lf 1342104577880981547) (lf 141300800831562) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 7583965201) (lf 130853293113386) (lf 7583965201) (lf 7583965201)) (lf 3359007)) (node (node (lf 96217938927759) (lf 9372026963314640552008) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879686313) (lf 738667307118788620) (lf 11879686313) (lf 11879686313)) (lf 121510733373595) (lf 3309935)) (node (node (lf 7896026205551422750854) (lf 725164211931660302) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094124077) (lf 90165456699412) (lf 4094124077) (lf 4094124077)) (lf 16712081609) (lf 8043708236831480463376)) (node (node (lf 87421577519247) (lf 141297579884570) (lf 87421577519247) (lf 87421577519247)) (node (lf 117661570236615) (lf 82471560036374) (lf 117661570236615) (lf 117661570236615)) (lf 115457138711704186097745982) (lf 7896026202248525037592))) (node (node (node (lf 7379454317793767399558) (lf 9298140884738121613342) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 90671650296583557193433100) (lf 10805526644) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12544200349672429731860) (lf 111063962566726) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3506477)) (node (node (lf 82208726765350394861289480) (lf 9298140915524447191126) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 93091568025198314593222676) (lf 93467883945996) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 8389369885) (lf 3424633)) (node (node (lf 50031738724379) (lf 88520216444942) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091053) (lf 966676) (lf 16980091053) (lf 16980091053)) (lf 69826572574767) (lf 7600770210677578252312)) (node (node (lf 1319071) (lf 1157536166049300518) (lf 1319071) (lf 1319071)) (node (lf 181425459003467) (lf 7453376403172240179226) (lf 181425459003467) (lf 181425459003467)) (lf 3195139) (lf 9150485864056349065240)))) (node (node (node (node (lf 2483134469) (lf 7600770212876601507868) (lf 2483134469) (lf 2483134469)) (node (lf 161631833538599) (lf 13288128545) (lf 161631833538599) (lf 161631833538599)) (node (lf 52232104534087) (lf 11006804004) (lf 52232104534087) (lf 52232104534087)) (lf 3244303)) (node (node (lf 95117487743115) (lf 9371900848231422787630) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026049777679) (lf 738665111182671880) (lf 61026049777679) (lf 61026049777679)) (node (lf 999917878962077846) (lf 999542) (lf 999917878962077846) (lf 999917878962077846)) (lf 3260747)) (node (node (lf 46731190542357) (lf 747686057956655112) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639543) (lf 6051207674188580175886) (lf 8120639543) (lf 8120639543)) (lf 14967038159) (lf 5829873768000938803216)) (node (node (lf 8043492070650799079562) (lf 17247944724) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 516145) (lf 6272631657866327261206) (lf 516145) (lf 516145)) (lf 66528305913909) (lf 9297915701458217795608))) (node (node (node (lf 7305658333200028598407) (lf 7896134290838605381660) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11342766245) (lf 1319034) (lf 11342766245) (lf 11342766245)) (node (lf 131406606491791) (lf 93469628776486) (lf 131406606491791) (lf 131406606491791)) (lf 3473689)) (node (node (lf 7527046286980976582788) (lf 9298086856935755857978) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8781505959783715651726) (lf 7453376393276635529224) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16711885013) (lf 7919796306) (lf 16711885013) (lf 16711885013)) (lf 3375457)) (node (node (lf 118207768879251) (lf 747686058225090572) (lf 118207768879251) (lf 118207768879251)) (node (lf 67623924883483) (lf 1071934784559497230) (lf 67623924883483) (lf 67623924883483)) (lf 1810649) (lf 7600842263873569800208)) (node (node (lf 1302559) (lf 88520753332246) (lf 1302559) (lf 1302559)) (node (lf 1450145) (lf 111060741341206) (lf 1450145) (lf 1450145)) (lf 68727731871803) (lf 9297942723055982067736))) (node (node (node (lf 92918464454789) (lf 8043564129339985739806) (lf 92918464454789) (lf 92918464454789)) (node (lf 102816082665643) (lf 141300801126474) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448465) (lf 909820588720734250) (lf 14027448465) (lf 14027448465)) (lf 3227943)) (node (node (lf 113811198828687) (lf 8855401038958056620110) (lf 113811198828687) (lf 113811198828687)) (node (lf 16174686353) (lf 909804095509004300) (lf 16174686353) (lf 16174686353)) (lf 122060556427418) (lf 3441009)) (node (node (lf 84628054252200188107210760) (lf 765700456868823054) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8389107765) (lf 765703198936973332) (lf 8389107765) (lf 8389107765)) (lf 16644964520) (lf 6198808653873847435288)) (node (node (lf 122608365592731) (lf 11007172644) (lf 122608365592731) (lf 122608365592731)) (node (lf 1646665) (lf 7453223280784909303834) (lf 1646665) (lf 1646665)) (lf 140754602934462) (lf 9371765728147973521432))) (node (node (node (lf 11476770955) (lf 7379508369780556333096) (lf 11476770955) (lf 11476770955)) (node (lf 103915460059301) (lf 630578720125583368) (lf 103915460059301) (lf 103915460059301)) (node (lf 14765719765) (lf 13288521798) (lf 14765719765) (lf 14765719765)) (lf 3359035)) (node (node (lf 82209907429036952849055752) (lf 9372062999808240975958) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1499191) (lf 130851279847436) (lf 1499191) (lf 1499191)) (lf 16980353237) (lf 3539321)) (node (node (lf 1270064576834273307) (lf 141296774627342) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 4228341791) (lf 108859436351508) (lf 4228341791) (lf 4228341791)) (lf 1648386740299874350) (lf 8855148807692109463576)) (node (node (lf 1351717) (lf 1157555957258895398) (lf 1351717) (lf 1351717)) (node (lf 120410282221707) (lf 6272640672762163413028) (lf 120410282221707) (lf 120410282221707)) (lf 3260675) (lf 7896134288639582126104))))) (node (node (node (node (node (lf 1138821) (lf 7896161310237346398232) (lf 1138821) (lf 1138821)) (node (lf 95119098552453) (lf 141298385240102) (lf 95119098552453) (lf 95119098552453)) (node (lf 119860593516682) (lf 747687706284572708) (lf 119860593516682) (lf 119860593516682)) (lf 3350935)) (node (node (lf 11476885643) (lf 9150485872852442087464) (lf 11476885643) (lf 11476885643)) (node (lf 11879686309) (lf 909801896485748744) (lf 11879686309) (lf 11879686309)) (node (lf 1761367) (lf 13556957258) (lf 1761367) (lf 1761367)) (lf 3506497)) (node (node (lf 114908697043081) (lf 9372081028500401651824) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424633159703) (lf 909804096046317580) (lf 65424633159703) (lf 65424633159703)) (lf 1826911) (lf 3309947)) (node (node (lf 120407194837147) (lf 141298250317844) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341871) (lf 111058593857556) (lf 8523341871) (lf 8523341871)) (lf 131957436039342) (lf 6641584554839210524696))) (node (node (node (lf 90169349832837) (lf 7379454319987958022172) (lf 90169349832837) (lf 90169349832837)) (node (lf 100067236446375) (lf 13557047370) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912858300615) (lf 909817290185850916) (lf 114912858300615) (lf 114912858300615)) (lf 3490065)) (node (node (lf 95117487743109) (lf 9372026952319524274228) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403519221927) (lf 7453250292487068925960) (lf 131403519221927) (lf 131403519221927)) (node (lf 1777753) (lf 108859839103046) (lf 1777753) (lf 1777753)) (lf 3490125)) (node (node (lf 10182981059645284720644) (lf 909815644542287880) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416639145) (lf 738668412133474318) (lf 12416639145) (lf 12416639145)) (lf 17114587295) (lf 7379409277394614468624)) (node (node (lf 1286173) (lf 765700457405693974) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 8781388851895389683734) (lf 1564857) (lf 1564857)) (lf 69826975031351) (lf 7895981166252251250712))) (node (node (node (lf 22541666164741) (lf 9372080982320913285148) (lf 22541666164741) (lf 22541666164741)) (node (lf 101716168319113) (lf 141300532396102) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781650092566125265038) (lf 130853024677926) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3293467)) (node (node (lf 43433863667727) (lf 9371909862027747311674) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288670225) (lf 909801899707416584) (lf 3288670225) (lf 3288670225)) (lf 9150562459341049888920) (lf 3514795)) (node (node (lf 118209782210711) (lf 88520081948684) (lf 118209782210711) (lf 118209782210711)) (node (lf 103916399583387) (lf 1071939182068416532) (lf 103916399583387) (lf 103916399583387)) (lf 2105561) (lf 7896026197850478526480)) (node (node (lf 52228882915343) (lf 765700457674129434) (lf 52228882915343) (lf 52228882915343)) (node (lf 179225630408775) (lf 10067329046) (lf 179225630408775) (lf 179225630408775)) (lf 114852675792889672658288700) (lf 7896017195049270280216))) (node (node (node (lf 110511187435657) (lf 9371783745845017919518) (lf 110511187435657) (lf 110511187435657)) (node (lf 102266259726474) (lf 17247944786) (lf 102266259726474) (lf 102266259726474)) (node (lf 50033618231379) (lf 1071950177185185834) (lf 50033618231379) (lf 50033618231379)) (lf 3244331)) (node (node (lf 7600842271574581174406) (lf 9298140911126400680014) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12550856851) (lf 7453160222693544607756) (lf 12550856851) (lf 12550856851)) (lf 6241869909) (lf 3211639)) (node (node (lf 972865490711134344) (lf 1157533965415399438) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12685107373) (lf 1071950177184858132) (lf 12685107373) (lf 12685107373)) (lf 16913400012) (lf 6346391613663047041048)) (node (node (lf 8191210140627843104910) (lf 765703206922960934) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14027399305) (lf 108861986488346) (lf 14027399305) (lf 14027399305)) (lf 1056889) (lf 9371783742546483036184)))) (node (node (node (node (lf 1204363) (lf 9371909843336049639448) (lf 1204363) (lf 1204363)) (node (lf 94569275629700) (lf 909820594022334506) (lf 94569275629700) (lf 94569275629700)) (node (lf 14027432139) (lf 8781415881189735350308) (lf 14027432139) (lf 14027432139)) (lf 3514795)) (node (node (lf 24740957921293) (lf 9372080988917983051816) (lf 24740957921293) (lf 24740957921293)) (node (lf 6936768500368374268044) (lf 675614716399370248) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 47834326425623) (lf 966738) (lf 47834326425623) (lf 47834326425623)) (lf 3227975)) (node (node (lf 7674638256168252850312) (lf 1157502079175065608) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819292327) (lf 909804098730672140) (lf 12819292327) (lf 12819292327)) (lf 8523604055) (lf 3416479)) (node (node (lf 120407060603019) (lf 141298653020180) (lf 120407060603019) (lf 120407060603019)) (node (lf 17114325179) (lf 8187953172) (lf 17114325179) (lf 17114325179)) (lf 13577380161132323012656) (lf 7527028270378879615000))) (node (node (node (lf 13355786375) (lf 7895990175650529263644) (lf 13355786375) (lf 13355786375)) (node (lf 1384489) (lf 15973228654) (lf 1384489) (lf 1384489)) (node (lf 131405532717255) (lf 1071946878650302500) (lf 131405532717255) (lf 131405532717255)) (lf 3211543)) (node (node (lf 95118293049477) (lf 8043744286519220420662) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015105904783) (lf 108860778528776) (lf 105015105904783) (lf 105015105904783)) (node (lf 8120901705) (lf 108859839381574) (lf 8120901705) (lf 8120901705)) (lf 3277139)) (node (node (lf 47830836387863) (lf 88520081440780) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416622745) (lf 108861181181966) (lf 12416622745) (lf 12416622745)) (lf 729169) (lf 7895963147455695224848)) (node (node (lf 85837127663781805736280084) (lf 1157533965952270358) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548473) (lf 93468555034646) (lf 1548473) (lf 1548473)) (lf 2039929) (lf 7379481339386699038744))) (node (node (node (lf 9740205152083120300036) (lf 6715371534432717832222) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 6789194545579406164104) (lf 108862456643654) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 5436465169) (lf 108863060230186) (lf 5436465169) (lf 5436465169)) (lf 3440925)) (node (node (lf 113809185431691) (lf 9371927876426256826426) (lf 113809185431691) (lf 113809185431691)) (node (lf 11879702697) (lf 74774710485000) (lf 11879702697) (lf 11879702697)) (lf 67626072694811) (lf 3211631)) (node (node (lf 7896026205551489900690) (lf 141296773791758) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 855787295844155546) (lf 765702099425329172) (lf 855787295844155546) (lf 855787295844155546)) (lf 9445732885817342951584) (lf 7600977371862391160848)) (node (node (lf 86441664369572614550798358) (lf 1157536165243994138) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 113812943986823) (lf 909809595886157846) (lf 113812943986823) (lf 113812943986823)) (lf 69827243729007) (lf 7527091320773662916632))) (node (node (node (lf 7379382255801213173892) (lf 8043735266125826129950) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538124898341) (lf 141303217078382) (lf 33538124898341) (lf 33538124898341)) (node (lf 48933972369429) (lf 1071950177722286122) (lf 48933972369429) (lf 48933972369429)) (lf 3391789)) (node (node (lf 26939175854093) (lf 9372026969911710318676) (lf 26939175854093) (lf 26939175854093)) (node (lf 102266796671122) (lf 738667310205927436) (lf 102266796671122) (lf 102266796671122)) (lf 8389369941) (lf 3342711)) (node (node (lf 1269787) (lf 141296774299662) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 671764) (lf 12685058205) (lf 12685058205)) (lf 138554572898476) (lf 6862900447727854010392)) (node (node (lf 270365) (lf 891803996489564198) (lf 270365) (lf 270365)) (node (lf 50033081294923) (lf 10335715354) (lf 50033081294923) (lf 50033081294923)) (lf 2105593) (lf 7896107267041817853976)))) (node (node (node (node (lf 1409359877) (lf 9372080980121890029592) (lf 1409359877) (lf 1409359877)) (node (lf 1324087980348211239) (lf 141298653626410) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 990906280989769868) (lf 111061680865316) (lf 990906280989769868) (lf 990906280989769868)) (lf 3178765)) (node (node (lf 9887652997286160605188) (lf 7600959373956556062766) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 61026049810471) (lf 6272631650169745866760) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311441649815) (lf 15972909166) (lf 119311441649815) (lf 119311441649815)) (lf 3539273)) (node (node (lf 1269907) (lf 141296371138568) (lf 1269907) (lf 1269907)) (node (lf 1515577) (lf 76974002192396) (lf 1515577) (lf 1515577)) (lf 14967070927) (lf 3359103)) (node (node (lf 102815008776331) (lf 108862456250388) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819226783) (lf 6051225692985136201750) (lf 12819226783) (lf 12819226783)) (lf 8389599349) (lf 8043537104443686584344))) (node (node (node (lf 11208417415) (lf 9150422815860589019164) (lf 11208417415) (lf 11208417415)) (node (lf 97318121824421) (lf 2105460) (lf 97318121824421) (lf 97318121824421)) (node (lf 131405532717199) (lf 1071946879455838244) (lf 131405532717199) (lf 131405532717199)) (lf 3326231)) (node (node (lf 7527046280383705464964) (lf 9372080996614564446262) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7010555477762724118670) (lf 9127755784) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16711885015) (lf 111058862637130) (lf 16711885015) (lf 16711885015)) (lf 3424597)) (node (node (lf 1252047977422454807) (lf 725164211797442572) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1531963) (lf 9530408974) (lf 1531963) (lf 1531963)) (lf 1827025) (lf 8043555114444149587984)) (node (node (lf 990895282853224602) (lf 141297311170582) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1515697) (lf 765694407944257558) (lf 1515697) (lf 1515697)) (lf 140754200232120) (lf 7895990173451506008088))) (node (node (node (lf 110511187370119) (lf 7379481342685233922078) (lf 110511187370119) (lf 110511187370119)) (node (lf 163830319906859) (lf 1071967772794011722) (lf 163830319906859) (lf 163830319906859)) (node (lf 14027448525) (lf 11409457194) (lf 14027448525) (lf 14027448525)) (lf 3408159)) (node (node (lf 113811198713999) (lf 9372081006510169096264) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879686289) (lf 747674506507747340) (lf 11879686289) (lf 11879686289)) (lf 122610245001371) (lf 3342703)) (node (node (lf 1253401) (lf 1157509776159227918) (lf 1253401) (lf 1253401)) (node (lf 4094124061) (lf 1071946878649925652) (lf 4094124061) (lf 4094124061)) (lf 16174882985) (lf 9372026932528314974224)) (node (node (lf 105014032031895) (lf 141297579900954) (lf 105014032031895) (lf 105014032031895)) (node (lf 113263121064070) (lf 1071939182606008342) (lf 113263121064070) (lf 113263121064070)) (lf 115457138711701987074490430) (lf 8043600154838469885976))) (node (node (node (lf 7379454317793767399556) (lf 9371927861033094037534) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11068316686594672459788) (lf 17247977590) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12544308438262509879316) (lf 13288226886) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3522863)) (node (node (lf 82209907356971112272592904) (lf 9371927891819419615318) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12416622757) (lf 108861046964236) (lf 12416622757) (lf 12416622757)) (lf 14832853197) (lf 3449251)) (node (node (lf 50031738740763) (lf 88520216461326) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091037) (lf 999444) (lf 16980091037) (lf 16980091037)) (lf 62129856700463) (lf 7822131139562495524888)) (node (node (lf 1319069) (lf 91270270304294) (lf 1319069) (lf 1319069)) (node (lf 181425459019851) (lf 891797394118197274) (lf 181425459019851) (lf 181425459019851)) (lf 3219847) (lf 9298059816646293913624)))) (node (node (node (node (lf 2483200005) (lf 8043492070646436053020) (lf 2483200005) (lf 2483200005)) (node (lf 100617059377319) (lf 13288874054) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028197556295) (lf 11006820388) (lf 61028197556295) (lf 61028197556295)) (lf 3293455)) (node (node (lf 112709673787531) (lf 8043744282121173909550) (lf 112709673787531) (lf 112709673787531)) (node (lf 91277957943850287122137102) (lf 738665113867026440) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122060287959190) (lf 909835981883523142) (lf 122060287959190) (lf 122060287959190)) (lf 3293515)) (node (node (lf 46732801155093) (lf 765700456466169864) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639541) (lf 6051225688587089690638) (lf 8120639541) (lf 8120639541)) (lf 17114587351) (lf 6420169578360718196752)) (node (node (lf 8043618172539944263826) (lf 1157509776696098838) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1056829) (lf 90170020102166) (lf 1056829) (lf 1056829)) (lf 68727329169461) (lf 9371702677753190219800))) (node (node (node (lf 1122313) (lf 9150566931048665137180) (lf 1122313) (lf 1122313)) (node (lf 11879653543) (lf 2105466) (lf 11879653543) (lf 11879653543)) (node (lf 8781650092566125297862) (lf 7305676356389798494246) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3490073)) (node (node (lf 1171471) (lf 9371873833230728282170) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 891787498513547272) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14564368537) (lf 8188248146) (lf 14564368537) (lf 14564368537)) (lf 3408225)) (node (node (lf 118208171548823) (lf 765700456734605324) (lf 118208171548823) (lf 118208171548823)) (node (lf 11585104751533025091626) (lf 10066509844) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 1810641) (lf 7822203192758487072784)) (node (node (lf 17044242358287) (lf 141297311465494) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105521) (lf 10067001366) (lf 2105521) (lf 2105521)) (lf 69827243499579) (lf 9371729699350954491928))) (node (node (node (lf 110510650499205) (lf 7896026205547059920926) (lf 110510650499205) (lf 110510650499205)) (node (lf 837765199746654346) (lf 141300801159242) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14027432137) (lf 8781559999676346351658) (lf 14027432137) (lf 14027432137)) (lf 3260711)) (node (node (lf 6420178585566483398790) (lf 9298122896727891165262) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12550856885) (lf 76971317035020) (lf 12550856885) (lf 12550856885)) (lf 999920078253801626) (lf 3457393)) (node (node (lf 84628054252200188107194376) (lf 1157518572252381198) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094009373) (lf 11140382740) (lf 4094009373) (lf 4094009373)) (lf 16107765928) (lf 6420169582758764707864)) (node (node (lf 122606218043535) (lf 17248321572) (lf 122606218043535) (lf 122606218043535)) (node (lf 1477229061658451976) (lf 738675006787321882) (lf 1477229061658451976) (lf 1477229061658451976)) (lf 1153061708313116862) (lf 7379535382582227583000))) (node (node (node (lf 13624254603) (lf 7379517376979811090472) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 630578722541502472) (lf 95119232770189) (lf 95119232770189)) (node (lf 14765719765) (lf 13288554566) (lf 14765719765) (lf 14765719765)) (lf 3350935)) (node (node (lf 79724190736521) (lf 9372081014206750490710) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772698647) (lf 9396191244) (lf 31339772698647) (lf 31339772698647)) (lf 14832803997) (lf 3187075)) (node (node (lf 1270064576834289691) (lf 88520752545812) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 8523341883) (lf 108859570569236) (lf 8523341883) (lf 8523341883)) (lf 132507191861423) (lf 9150296712871999160344)) (node (node (lf 3020234789) (lf 141298385190950) (lf 3020234789) (lf 3020234789)) (node (lf 120410416439435) (lf 91270471270436) (lf 120410416439435) (lf 120410416439435)) (lf 3285391) (lf 8043708241229526974488))))) (node (node (node (node (node (lf 1204357) (lf 8043735262827291246616) (lf 1204357) (lf 1204357)) (node (lf 99517145063557) (lf 11409825834) (lf 99517145063557) (lf 99517145063557)) (node (lf 1679437) (lf 93469494558756) (lf 1679437) (lf 1679437)) (lf 3416479)) (node (node (lf 13624369291) (lf 9298059825442386935848) (lf 13624369291) (lf 13624369291)) (node (lf 103915460010125) (lf 74774709698568) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106587159) (lf 13556990026) (lf 48934106587159) (lf 48934106587159)) (lf 3522881)) (node (node (lf 6493974569610265067656) (lf 9372081032898448162936) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12416639143) (lf 8781559983183671934988) (lf 12416639143) (lf 12416639143)) (lf 6376087639) (lf 3342715)) (node (node (lf 102814874558611) (lf 91270269943828) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325111) (lf 111058862293012) (lf 12819325111) (lf 12819325111)) (lf 1144046262788145326) (lf 6715371531134182948888))) (node (node (node (lf 9597689991) (lf 8043555121041219354652) (lf 9597689991) (lf 9597689991)) (node (lf 95668787273862) (lf 671777) (lf 95668787273862) (lf 95668787273862)) (node (lf 114912858300559) (lf 8781559996377811468324) (lf 114912858300559) (lf 114912858300559)) (lf 3522833)) (node (node (lf 112709673787525) (lf 9372080995515052818484) (lf 112709673787525) (lf 112709673787525)) (node (lf 105015105904807) (lf 765686708946944008) (lf 105015105904807) (lf 105015105904807)) (node (lf 5973401685) (lf 1071965570885075014) (lf 5973401685) (lf 5973401685)) (lf 3162451)) (node (node (lf 10182981059645553156100) (lf 88519813513224) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12416639129) (lf 738668412401909774) (lf 12416639129) (lf 12416639129)) (lf 778329) (lf 7526983229984559317008)) (node (node (lf 15944730714125) (lf 1157518572789252118) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564849) (lf 738672810179985430) (lf 1564849) (lf 1564849)) (lf 1684415537923154006) (lf 6641611576436974796824))) (node (node (node (lf 22541666230281) (lf 6346436652957855711262) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416524453) (lf 1071965573770756166) (lf 12416524453) (lf 12416524453)) (node (lf 8781650092016033906830) (lf 11141021734) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3326235)) (node (node (lf 1215997190170869775) (lf 8855419042361449857082) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 7583703081) (lf 1071931485487513608) (lf 7583703081) (lf 7583703081)) (lf 1794139) (lf 3539297)) (node (node (lf 118209782145159) (lf 1071945231396356108) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819325099) (lf 82471291109396) (lf 12819325099) (lf 12819325099)) (lf 1777825) (lf 7896044212248988041232)) (node (node (lf 52231030431771) (lf 1157518573057687578) (lf 52231030431771) (lf 52231030431771)) (node (lf 179226167279687) (lf 7453376400973216923670) (lf 179226167279687) (lf 179226167279687)) (lf 14020102025498824769596) (lf 9371756720948718764056))) (node (node (node (lf 110512261177481) (lf 7600959365160463040542) (lf 110512261177481) (lf 110512261177481)) (node (lf 1417261) (lf 17247977554) (lf 1417261) (lf 1417261)) (node (lf 185823237144659) (lf 93466273660970) (lf 185823237144659) (lf 185823237144659)) (lf 3260715)) (node (node (lf 7600842271574514024582) (lf 9371927887421373104206) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1532087) (lf 675616917838544908) (lf 1532087) (lf 1532087)) (lf 8389369947) (lf 3252619)) (node (node (lf 972878685320454294) (lf 909815644944941070) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12685107357) (lf 93466675986452) (lf 12685107357) (lf 12685107357)) (lf 16913399980) (lf 6420178589958019465240)) (node (node (lf 8191210140627843072142) (lf 1157518573862993958) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14564270217) (lf 111061009776666) (lf 14564270217) (lf 14564270217)) (lf 1056881) (lf 7527172385566955733016)))) (node (node (node (node (lf 80273610948740) (lf 9298140881439586730008) (lf 80273610948740) (lf 80273610948740)) (node (lf 98967322140804) (lf 93469293559850) (lf 98967322140804) (lf 98967322140804)) (node (lf 14832738507) (lf 765702104525652004) (lf 14832738507) (lf 14832738507)) (lf 3547567)) (node (node (lf 42333143965709) (lf 7527055302971760164908) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433647) (lf 675614718815289352) (lf 1433647) (lf 1433647)) (node (lf 65426781003799) (lf 999506) (lf 65426781003799) (lf 65426781003799)) (lf 3260743)) (node (node (lf 7674638256168252833928) (lf 725157614459142152) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282290327) (lf 1071933684510769164) (lf 12282290327) (lf 12282290327)) (lf 8523604047) (lf 3441021)) (node (node (lf 120409073885339) (lf 270356) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292335) (lf 130849803452436) (lf 12819292335) (lf 12819292335)) (lf 1657395039200477232) (lf 7600815246673852039192))) (node (node (node (lf 10134610055) (lf 9371765730346996776988) (lf 10134610055) (lf 10134610055)) (node (lf 22542605918217) (lf 17248927854) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813078204559) (lf 90167872995364) (lf 113813078204559) (lf 113813078204559)) (lf 3227927)) (node (node (lf 112711552966797) (lf 8855401025763917086774) (lf 112711552966797) (lf 112711552966797)) (node (lf 131403384971407) (lf 111059801817096) (lf 131403384971407) (lf 131403384971407)) (node (lf 8120901657) (lf 1071967769371230282) (lf 8120901657) (lf 8120901657)) (lf 3293523)) (node (node (lf 47832447000599) (lf 76974471151628) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416524441) (lf 111060204470286) (lf 12416524441) (lf 12416524441)) (lf 106390194915959185433296928) (lf 6420241635954756255760)) (node (node (lf 85837127663781805736230924) (lf 909815645481811990) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548465) (lf 7453250300183650320406) (lf 1548465) (lf 1548465)) (lf 113643749955258445950812216) (lf 7527055291976643887128))) (node (node (node (lf 9740205152083657170948) (lf 6862945487022662680606) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1400875) (lf 141300532691014) (lf 1400875) (lf 1400875)) (node (lf 7583965261) (lf 111062083518506) (lf 7583965261) (lf 7583965261)) (lf 3473693)) (node (node (lf 96216999387271) (lf 9372026955618059157562) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879702673) (lf 74774978936840) (lf 11879702673) (lf 11879702673)) (lf 67626072629275) (lf 3244399)) (node (node (lf 7896026202252887867526) (lf 725162012908371982) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548349) (lf 11006148628) (lf 1548349) (lf 1548349)) (lf 958501) (lf 7896125277042280857616)) (node (node (lf 86441664369572614550798350) (lf 141297579606042) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 118210990497927) (lf 909809596020375574) (lf 118210990497927) (lf 118210990497927)) (lf 69827243728959) (lf 7600878297068635340824))) (node (node (node (lf 7379454313395251101828) (lf 8043744273325080887326) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 24741897609229) (lf 10805493876) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995624981) (lf 1071950177990721578) (lf 51132995624981) (lf 51132995624981)) (lf 3440941)) (node (node (lf 26939175854089) (lf 9372081013107238862932) (lf 26939175854089) (lf 26939175854089)) (node (lf 1482805) (lf 8781388846397831544844) (lf 1482805) (lf 1482805)) (lf 6241820701) (lf 3375481)) (node (node (lf 32437673631771) (lf 1071945231530573838) (lf 32437673631771) (lf 32437673631771)) (node (lf 16980091061) (lf 15972810772) (lf 16980091061) (lf 16980091061)) (lf 1957999) (lf 7379409281792660979736)) (node (node (lf 270361) (lf 1157533967026012198) (lf 270361) (lf 270361)) (node (lf 1486237360290627659) (lf 10335731738) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 2105585) (lf 8043681219631762702360)))) (node (node (node (node (lf 2483101701) (lf 6346391615862070296604) (lf 2483101701) (lf 2483101701)) (node (lf 161631296618535) (lf 93469293854762) (lf 161631296618535) (lf 161631296618535)) (node (lf 1695823) (lf 11006525476) (lf 1695823) (lf 1695823)) (lf 3244301)) (node (node (lf 9887797112474236461060) (lf 7896134300734210031662) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 61026049810447) (lf 90169080578056) (lf 61026049810447) (lf 61026049810447)) (node (lf 122609976533143) (lf 966772) (lf 122609976533143) (lf 122609976533143)) (lf 3195211)) (node (node (lf 15944596496389) (lf 725162012505718792) (lf 15944596496389) (lf 15944596496389)) (node (lf 3825655861) (lf 738668406630416398) (lf 3825655861) (lf 3825655861)) (lf 17114587355) (lf 3383707)) (node (node (lf 120409073901723) (lf 111061479538708) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325167) (lf 84672461881366) (lf 17114325167) (lf 17114325167)) (lf 68727597867093) (lf 8855193843688383250456))) (node (node (node (lf 13355901063) (lf 9297996768450533867548) (lf 13355901063) (lf 13355901063)) (node (lf 101716168335525) (lf 1319030) (lf 101716168335525) (lf 101716168335525)) (node (lf 131406606491847) (lf 90168141709348) (lf 131406606491847) (lf 131406606491847)) (lf 3408153)) (node (node (lf 7527046286980976582794) (lf 7896134307331279798330) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8781505959783715651750) (lf 9127772168) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564384921) (lf 130849803452498) (lf 14564384921) (lf 14564384921)) (lf 3359067)) (node (node (lf 1252047979033067543) (lf 738678858970333196) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 67624059232299) (lf 9530458126) (lf 67624059232299) (lf 67624059232299)) (lf 2105567) (lf 7379481334988652527632)) (node (node (lf 8117414157133615939724) (lf 1157555956185153558) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1515681) (lf 765694408212693014) (lf 1515681) (lf 1515681)) (lf 69827377979483) (lf 8043564126041450856472))) (node (node (node (lf 110512261111943) (lf 7600842271570151194654) (lf 110512261111943) (lf 110512261111943)) (node (lf 163831125213227) (lf 1157555959674814538) (lf 163831125213227) (lf 163831125213227)) (node (lf 14027448521) (lf 11409473578) (lf 14027448521) (lf 14027448521)) (lf 3490079)) (node (node (lf 96217938911367) (lf 9372081008709192351820) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879653521) (lf 765688905285664780) (lf 11879653521) (lf 11879653521)) (lf 122060556427466) (lf 3375473)) (node (node (lf 13745439023113) (lf 738678859104550926) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074925) (lf 90167872618516) (lf 4094074925) (lf 4094074925)) (lf 16711753897) (lf 9372080975723843518480)) (node (node (lf 105014032031887) (lf 141297579933722) (lf 105014032031887) (lf 105014032031887)) (node (lf 117661167575174) (lf 82471560331286) (lf 117661167575174) (lf 117661167575174)) (lf 140754603065566) (lf 9150404799263056248856))) (node (node (node (lf 9597722763) (lf 9372026940224896368670) (lf 9597722763) (lf 9597722763)) (node (lf 97318390292645) (lf 76974940848136) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308438262711230484) (lf 130855172161606) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 3391797)) (node (node (lf 82209907429036952849072140) (lf 9372026971011221946454) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058213) (lf 111060070252556) (lf 12685058213) (lf 12685058213)) (lf 16980353243) (lf 3473785)) (node (node (lf 1270046982769180699) (lf 141296774594574) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1564735) (lf 909835981346619412) (lf 1564735) (lf 1564735)) (lf 1648386740367253550) (lf 7895918115857467949080)) (node (node (lf 1319065) (lf 141298384912422) (lf 1319065) (lf 1319065)) (node (lf 120410416455883) (lf 8781541976481743814682) (lf 120410416455883) (lf 120410416455883)) (lf 3227907) (lf 9371846792941266337816)))) (node (node (node (node (lf 9463472261) (lf 9150296715071022415900) (lf 9463472261) (lf 9463472261)) (node (lf 96218610196615) (lf 17248600134) (lf 96218610196615) (lf 96218610196615)) (node (lf 43435743043599) (lf 11006853156) (lf 43435743043599) (lf 43435743043599)) (lf 3326223)) (node (node (lf 95118293049483) (lf 9372026949020989390894) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318524510375) (lf 91268592222216) (lf 97318524510375) (lf 97318524510375)) (node (lf 118761685827734) (lf 909835984165224518) (lf 118761685827734) (lf 118761685827734)) (lf 3342667)) (node (node (lf 46731190509573) (lf 10805641224) (lf 46731190509573) (lf 46731190509573)) (node (lf 8120639529) (lf 6272631653468280750094) (lf 8120639529) (lf 8120639529)) (lf 14967038111) (lf 7600761199080276983824)) (node (node (lf 8043618172539944263818) (lf 738678859641421846) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 466993) (lf 7305649325995941199894) (lf 466993) (lf 466993)) (lf 69827109511255) (lf 6420241640352802766872))) (node (node (node (lf 13745036271621) (lf 9298140883638609985564) (lf 13745036271621) (lf 13745036271621)) (node (lf 12416524455) (lf 909835987185123398) (lf 12416524455) (lf 12416524455)) (node (lf 8191291231262545068174) (lf 108862791794726) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3195163)) (node (node (lf 25840603766799) (lf 8043744288718243676218) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959233624260750) (lf 909801897023062024) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16711885001) (lf 130850071937134) (lf 16711885001) (lf 16711885001)) (lf 3440993)) (node (node (lf 118209782161559) (lf 10805673996) (lf 118209782161559) (lf 118209782161559)) (node (lf 11585104751533025091610) (lf 891795194289242132) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 2105565) (lf 7895990169053459496976)) (node (node (lf 34636696870935) (lf 141297311498262) (lf 34636696870935) (lf 34636696870935)) (node (lf 2105505) (lf 130851950936086) (lf 2105505) (lf 2105505)) (lf 1702429936701104218) (lf 6715425574329711493144))) (node (node (node (lf 92919001325701) (lf 8043618172535514284062) (lf 92919001325701) (lf 92919001325701)) (node (lf 102266259734699) (lf 141303216980050) (lf 102266259734699) (lf 102266259734699)) (node (lf 14027432081) (lf 909820591002435626) (lf 14027432081) (lf 14027432081)) (lf 3309863)) (node (node (lf 7600770206283894702214) (lf 9371909873022863589454) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12282405011) (lf 1071933684510261260) (lf 12282405011) (lf 12282405011)) (lf 120960977551514) (lf 3482023)) (node (node (lf 101715094462601) (lf 10805690382) (lf 101715094462601) (lf 101715094462601)) (node (lf 8389107757) (lf 11408850964) (lf 8389107757) (lf 8389107757)) (lf 16644636840) (lf 7379400274593406222360)) (node (node (lf 7010483411371519295630) (lf 1157533966891794468) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 14027399367) (lf 738675009203240986) (lf 14027399367) (lf 14027399367)) (lf 2105473) (lf 7600896311467144855576))) (node (node (node (lf 10403045515) (lf 9371765736944066543656) (lf 10403045515) (lf 10403045515)) (node (lf 11611234469) (lf 630578722809937928) (lf 11611234469) (lf 11611234469)) (node (lf 1769685) (lf 13556662346) (lf 1769685) (lf 1769685)) (lf 3375425)) (node (node (lf 97316511015053) (lf 9372026973210245202010) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424767508503) (lf 9396207628) (lf 65424767508503) (lf 65424767508503)) (lf 16980353229) (lf 3219847)) (node (node (lf 87421711769747) (lf 88521021014036) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228309039) (lf 108859839004692) (lf 4228309039) (lf 4228309039)) (lf 140203773255855) (lf 9297870665461944008728)) (node (node (lf 2751766533) (lf 91270270599206) (lf 2751766533) (lf 2751766533)) (node (lf 119860593524939) (lf 7453232293481722200100) (lf 119860593524939) (lf 119860593524939)) (lf 3293443) (lf 9150512885654113337368))))))
set_option maxRecDepth 524288 in
private def p22103 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d6c6b5c3711ad308445a74b5b83ea06d41e085010a060b4c3b8877f0eca0d6c27846a5894a12cc25f84b90eee1df43ba831d0b3613b414344f189e219ce13a840b0ce61b143524ad58742351433fc67f131b1c5c38a4133802a005c2ef85e90bd617b43c0877f0efa0d6c2cc831d05e619dc303868107420df41c18177026618fc427c6ff0c5921362ef85e90bd617b43c0877f0efa0e14425c35b063a19062cc864083bf00f401f816d042a35c409480bd03e6077c0f08395074614c429181b50c9921263d680c30fd1211e2d085a51015124661884cb18550bc61a883170742124417847fd8f7a030c40147618f52030c3e746798f4e030c3e1464d8eba030c3b0464185e60e84248c6770e1a1a02143c5e508ee1acc30386bd0de214bc24885ae842b06f40b68129007e010407781f1017a00540098017042a0c541d283ad1ac20a1c3b1832b064a1da43b583591ad2355c1a6824f05e219e4326860906fe19bc3b3827304b61d92143c3ad074a0c54196832f064e35ac427884d10960d341ac824f05e219e4326860906fe19bc424827304b6211a10ac215037a04a401f8041002a004c00b803d0ffa35c43b1828715a913ee0be86ab05fb1b9c3204287807a00fc09487fd037a00540208d391ae2085414383a305fa0be40de81290ffa35c46b7876285fb005c009801503e203bc01f80410ec6010c3b783ab07460ddc3b483590aae1df418e82fd0c9a0bcc3bf859b0b9213ec3ba4287807a00fc3fe8041034a03a400a801700220a1c4c68b4e93bb27744ed83c0931b1d8c0d28d3d05ee2d6a143c03f00821d8c0748015002e00445a78d3d04220b4c143898c96b705b41a6898d0eda08d419d8b5a931b05b44c6834d06761db256acad304762b520b1c12902c535d62ab877c9ae70844569493985a60dac1018937927224dc1e04d718252358a6b4c3591ad135be11d8b5c9adb07dc34d85450781357e1978d5a8ffb05b405e81f303be05b46af81730ff935ae1aa8315065a0cbc193884b109a35a61bc8d678c9a0bc26b2c36b05a60f026b1c1f702c51ff61d480bd03c20e5429985190a461a6c3db80c30ff935860f981de9abf0ea405e81e107160e5429985230d3635763ef80c30f55356e4288d59898205926abc84f065e1db2328c651074218343424989802a2d724c3c98713120f02443c79b1a26221a6aac9e513ce0f026a9c8551a261d9a6a8c07b016209f45a74d4d8516005400b8b4e9a9711ac687cd0f0c59350e32186d10ccd26364c5898d078133a61f88ce904ad34e600a8b749a2707dc26081688d3707dc0b44659883e31d230cc6190dfe1a5a318cd0f0cb117f61f985d58d321aaa2dfc6b90e0914ae14c868c891300540098ae0867b332c34b4301891a344c1e34215808200fc0de8215002600543188ae085fb0d8469c42998dce186a10ac041007e06f4318852b034a03bc0f880e9042a0a6c14c80c31a86352c19e8015002635041fa83550d2e1a6c2fa85fd0c5a1c0c09a813305fa0c0469c86110b7e1c542f0850d0ba90cf601f81f1067a0fd2243c489090e14ba19ec01500261a5c34d85f50bfa18b4321833c9a9700542678d4b00f62d7a6a5c041007e18c40748017002202c46a68d4a9a9f0f1434585f50d2e0fc26a6c27d1871352e00a8b5e9a87069400a80170022350a19ec17d02660d5419e83010e2e19ea318c3050c610856020803f037a0854182852b034a03a40088d4b00f6315a6a5c0b10506315a6a4c61b0bf2196c10b4d439a9202c405982831a85352603d807d16c1351e2f0850f0ba935162f085d48603192433f83009a73178c27983a1035e1a04386864a860334e41804d43851610446044d4182fa190c2fe869b07e934fe35587018dce1c0269ec07b04fa02c2318c1330c6217f432e821886030bf418083a09a7733a41f9452b8a56010466fc29319be0952295c0ef03e20054009801706ba14ac0d7866d8c9e182c33882748a5706f401f80410526085417e830106ba005c00981f101de14ac1d086810c0e19b413a464d8cee19e430386090d0219341d08d398a5606ba10ac2150266197469bc6d10c61257614a829b12b934d629f8537022a136a699c4cd1a2d34c635c86908c0b198423586050d6134be14982589a5b0064695cd09000233cc3204d298c0a19aa693c6690bff000430085fe9a4b0fd467482589a4718143304d218cc20f2468fc6050d25347637f86189a3717bc2f685590ab60f6c11683c5042e1a4435c865e9a3334441e44d17891634561e48d1388d634463458d0f8dfe1aa234cc6e70d31343651a8d0b8a9e2772455c47d1155340e14685668dfb17bc2f58d028c531bf43144d09834e05ea683c6b90d5d341636886ac9a0709fc2b34d01852a095267fc29b043533f60d38019024d33ee08e899899f3151429f84828c2b1bf430a4cf787e633d6000869919e71b9c2fb4cf180a60432677c0fd004e01dc0704ced80ee3392675cce707e933a63348ce78d721a72672c033001d338e1e48cd50d2d3386133825499bf198c2fa8659042d33760898cdb805e003a66cc077004e003a66bc077001d335637f868a8ccb1b9c3324cd393a2295c2658a5e99a3239c2b988e0999f086c666c66319971bfc32c4cc9883a0f22663c9b7052a269a662c5ef0bd20aac2c14cc3852a0962660c41d07e9) (ReplayFast.packedGroup 6 0x16020cac1f10cf21d841788d5c832304a405e81f3074a079c292851f0a3214c428283b9075a07c40c8875b0f3a1e543c985e109d206ac324864b0c22181c35b86bd090e13442db85c90f35064609480bd03e60e940f385250a46147c28c8d61062a07c4074832b064a065419283310ca20cac1da83a503b6064431f81e10636211c3e9859f0fad0c6e5ab8ae104fa16ba0f0c7c70fca0bc43ed41db876a0e940ed8079010a16bc56941db86560ed41d281a10b3a096c11f82b4832b07c43fe864d0cf21d841ac83831acd06161bc81f30252010c01f8041017a00f4008819507220e5418d81850f161e0c061878f0a4607840bf8181101e003c112803a830b0c6c0ca8399072a0e441c583ab07460ddc1bc81f30252010c01f80ef01e207c405e8015002600440ed852303c205fc0c0818506aa1fdc3ee87ad0f961fbc2f085bd067e11642a684bb0fe6168435a44bb897612d43f583030fd9116628485e108b21fc42b985d308e71c5430886d70b190d5622b880f08e5076e18d8195074607cc1aa853103b606d21aac03f06f206541ca8017002a07c4077838b1aba0e443b083990ffa178417886790086212418d83ab03e604a405e8013002207840c08355096612fc4238b7286ab1ff43b080e90aae0d54409845d0b4211d65ab8ae1040602d21aac54d067f06cc56c431b832a0e641ca839107160eac1bb837903e604cc021803f008203bc0f88015002611d43c5875b0f3a1e243c387830bc20d5406181a90f1e1924325852308ae1844303867b0d020e8418d8799067e12fc2de85b90a9a1e5427b879a88eb06541cc839507160eac1d1837706f207cc0998129008600fc07781f1017a00540098d5f1a82148c23a81e09a830e641ca839107160ddc6a04d5f8ebe1fdc3ee835503521924308867b067e16f42dc87ef0fea13dc2e44475822a03a400a801300221c3c40784749a8307c43b088490ffa357432685e106aa06a432586070d020e8418d8c2f8aae204e3ff80c30f7117d62fa87f688eb2b6423a80b28cdb0fdc336480f879a003a387c07915b119b60598ad8832b0de40f98129008600fc02080ef017a00540098017002235840f385310a6e146428f85230a4a06540bf8181030619b4387879d0f2a1e242de8b748e1f0db41e08129059a21243878711847a0c4a387c2cd1aba1ff41b687610aae211c35acb930b7a16e42e4880e8cdb07c433687850f3a1e3c3c4800f0bc2030c17887830f0e088c189466d8d6a07c433682cd0cf235741788761001e0884189466d878206c456c4195825202f40f981e70a4a147c28c85370a6214141bc8133007e010407881f1002a004c0ca866d0eb61e743ca87930bc213a40d586490c96184430386b70d7a121c26885bd0b6e1e243cd83630b911ad62f086510aae1fda336c011002e004c00a80ef007e04a40998379032a03a405e8d6103e6079c29b8d650d86148c0f8870f059a193435a835d0cda06a2387c3c1002a004c00b82f715a51b0e03c80b08d6b1e7c06187a2832b0de4099803f008203c400a8013002e00440ca46518bc21794409463f801a1672316c60f0d8d16be11d82b4832b04a405e81f303ce149428f85190a6e14c428281f1032a1e143ad879d0f2a1e4c1ac81a90bc213a4324864b0c22181c35b86bd090e13442de85b70f121e6c1b485c8832b02f40f981e70a3214dc6b080e9032a04542d745f58bc216c63e587c105e21f722d7c1a100f235cc56982d305120f020cac1f3032a16741698365078116760588d7286f307cc09480bd007a0de41d281e70a660592283c5b10c121bca232c1ab0a5e192c38686bc86f307cc0b1430389ca0de210ac651035104ce0948043007e010407780f103e202f400a801702da06f410a8133074a0eb41db8d6106061d643b1832b064a0cc43b4876b0efa179417881770c7e17d43168135036a0e7627184f909fa1de43ba83798a0e1192178c37905e10d7e12d821f05690c0e1db8129007a357a0efc5e505e619dc30386810de20e8418185ae826708540de816d007e010407780f1002a004c00b803d1ae2077c3ac876303ea04cc1d1839d036a13f428085030eea1dc43bf8b4f04061d941af867288eb1174239c4450aaa160a204c1f50a0202bc0db439d82660e8c0de803f007a004c00a81f101e203bc0b682151ae2077c3ac81f50ed206d427184f909fa140428187790eea1dc43bf839d0bc6167436185bb0b8a1c3c38886090c161ad4351847509961022232c4a708ca14bc23986b38d7a1c3435946c386ee1db40bb8387071a18fc3b587810bea0c5c2f0862d074204d434284a70a1a1834361852e8d430e24617876c873b13ac099837703be00f400981f101e200fc02181bd042a35c4094839d06a21db40bb8387071a0e2431f876b0f02354c2fa80c30c5a04d4253850d0b4a14bc35d86bd0c22181c38a86a10ba210242678d40985f0ddc1c783970ed61e045adc5e105e113c6611848d185d04ce0de803f007a005c00980f101de01040b682151ae2077c3ac81f50ec604cc1b681b50a02140c4ee87710efe1d941af84f08ce713ac339466f879a00ea13ac5eb0bda1dfc3be84ed06be165c255847704ea1ad437a866e93bb0db4169820313b904ce01e8017002600540f880f101de010401f816d037a08546b881df0ec61d6400887690266)) (q (ReplayFast.packedGroup 6 0x7860fa833e826b004401e8017002a03c4077803f008606040c28163026604a40f880bd026a07240e580c103c20d642528545096612fc25c839d04e60bfc16681f505e61f4c4058805062e17942cd82f103be1f841a7845885e70b340fa81310fae1f442f2831d05e6166c18183c1050e1f5427584bb0f9909ce09487fb05fe09ca1cec12907390d661668129090e0d6422b8557033e0bfc0fa84d10fa6202c2f282f10fc20d9c1c483c10bd220342d0899a89a304c43eb82f309a217a43ed859f133513460fa83c1072e0e243ed87c90b3e076c3ea833f89f20cfa179c31d0bca0d3c1ba83a10fb21a042cc86070cee0bca1acc2cd03ea0bfc3e7831709a2155c3ff85e505e21f7c1b383c10bd60d6440044d1872e0e244018b5b0fbd121e09487c3033e0e763e2813105fe1efa0f0c0bf025207c405e81a90f4e115c0f084a50a7612cc25f84b90f6a1ee43d985e5063a166c18182870f6e13ac3d783f7082a0284057837d042208560c48bd883c3115c05f81cb039204a40f885570f72179418e819f0f6a04c40c8821503c217ac3dd835986b619020f0c1f503c2153210ac4f909fa1edc18187b283c312a418e85e50a2a14843db87bd0b3e076c3d5837f05a61e7c1ab83a10a0e1a0a0edc31d0bca078209ac011007a005c00a80f101de00fc0218181030a058c09481f10ed20d6414782cd0d4208543b58d75030a07d40c0803f01de07c400a80170bca0c7417881db0eda032c1b3861b078217e42f5862f0efe04d41ad85990952077a0edc31d0bca07d4178876d06ce0f042f485eb0bde1e043bf877b070616841ad857103b6351a1acc76903ea04a40f880bd0352354c1ac84a50a7612cc25f84b90d4a1ddc3be87750efe179418e859b06060dd41438779036a13ac0c4818d06fa1dc21acc769109a115c0fa832d0eee0e742ab877d0bca0d621cec32d0eee1da43b585570efa1794178876d073a11961b3845703ea06d40c3818b101e0fa2204c4090ee10d661ac839d0a990d6618e85e50a0a145429087790f02167c1c2835906fe1db40f0c3510b7a07821bfc1f506ce0e1c1e04359870a0c742f282d305b21d943bd83570ae62b52196c45707960fa20b1c1f502c50bfe1c78215843a0c4a0c2c1810266010c01f804101de07c400a8013030a0c5410a82ff0f162144412832d0666072443d846511090bfe18a832b065e0cc43e0876f0ebe121c3f94215830a0c540c08133025200fc02080ef03e20054009803d06fe13443b1875b039203043c784e9042a0d643c2832305fd13a62f285e70f32154c3cb44d1876e12f60948d5886ff061418a8181026600fc07780150026005c008832b064a0cbc198837f15b203a405e8d51076a0e9415a8237169d0dfe0f88191097a02fc1bf87590ed211943be44bd8ece1d743d387b9090f0724232c3590bca085218dc0c301821d9a0c2c181026604a4021803f008203c40f88015002600f40c2831b0f162144412869b0396129425e84c31102221427785e508c90c6e0c28181026604a401f804101d20054009803d1a261d8c05f80c10f060c6c56c445987120f0218dc011002e005401e81291a261d8c3c7831b08ae01e4059845907520eac1c4838f033a1e1c28a84f502621534259879288b3004436182cb00f2121c22c431b825225fc5a48981041e0834165836b07820e3c17fc78702621e4c0d5c4b3033f146c1e584a0830b06040998043007e03bc0f880e9017a00540098017030a0bfc0cf876f0ebe02fc0e481cb01821eb43f484d1126224bc569892d03560e8c18d41ab859a06ac27483c10f4209ec1b282b5043a16c2268c011022a1342274c1ab12721e82268c2cd00f21b0c007819906bf0e241af419f85fe060400a8013033e2b6403c834908b304540cc433f8a2a15320d4c33f06a9067e0d482ff01d20054009801700221164169819e88b311640cfc6c315b106760cf800d03391166101836b08b112ee28a845707560ea427a83f70a9a0f8421f41a981d206a400880170026005431f80150026353456c4487802a12ea19fc0c30182354a0d4c011030a0bfc0c08133007e03bc0f880150026005c24381a9051e0e240ce8199098e01e404280871ae62b5c56d826704aa19a4300869d067e0fd20d4c70f01d202f40cd8199071a06a422b880f0a2a19b421f41a9835217843fe448780220bfc0c080150026005c24344bb86ca264c4c883c0890f1c3c07481990b3a0d941698459051624c449683c088b326144c183c086fb1174407851506f30fdc21f4377872e0e241c785f486ab1dcc05f87b0867f0304350876886370e5c1c48d5e85ff04cc00a8b4a84e704c43e741a986ee07c4326867906b206a432586070d020e8418e8c2e83570b341ae81a90c92192c32786110c0e182c38a86810ce209cc12782b5057608742b7857f0f961fdc2f08d4505fe0e820cac293042d06463b580bf0f510616094803d1ac5060e0c180c3018221520c1c867017e22520c0c1330252010c01f804101de03c40f880bd002a004c00b801103e60de40c28315074a35840f385050a32147c29185250322060c0bf8181032a1e743ca87930f1217841be85bd03560ca419187990f0a167c1a881e18ba2076e33f83a083571e743c987870b4a2dca0cac3b5074a07c405e832b064a0cc42fa8651032a003c10f82bd0aaa) (q (ReplayFast.packedGroup 6 0x1074536416580fe068a0b1c46b026b000435686d10bf504ce33286aa8263198468f83c681e300dc1ec40a180fe003a04fc4c908d1010e2f785eb0ac901061698203049900fe1d5853703c900ee021803f008203bc07881f1017a005400b803d002204cc0c08185026a0c541dc816300761d8c3c580bf0392072c06087830f1e13a422b809f0f220884252853b096612fc3c9879902620c0c3c3879506461e142cd828709d61e341fb8415015e0284104821506f9027e22b83b903ea04a427e84b90a9a0784290851b0f2a1e743c981310f0e0ca419187990f0a167c0ed878905e6061c0c5403b82c60c5409481f1017a0cac192833102ca06440e481cb0182027c3e587e90f821fcc09885e50fda16c401d818703161fac255859b03be0d6c3fa85030319062e27e818c830f062c0c3800e831b0eb4139409f86620c941958315025206340cf809f03560e0c3e987c5101612ac2cd81df06ae1e940d4835104b61f820d4c33110160c943e983b5074a0ad415d82370afe20342d08c1c813f0cc4192832b076a0eb41d283150f861f3c3ff87f90bca12ac2cd82f103be1f7c1ab809f0f45067e242813107061f3c3df87d70956166c14384570bca138c27583170f9a14541fb8443082a15fc05780a10fb60df4108859f03122f7a0c6c331064a0cac1da83ad025212e40d482a5033e1f4c3e2880b0bca0bc40c687e0854b0cc4192832b076a0eb43e187cf0ffe1794178818d0fbd06a625c84fd06620c9419583b9076a0eb40fa81310f9e1efc3eb845703c215343ea85210fb6167c0ed818d0f91064605e8331064a0cac1da83ad074a0c540f887690ed61df42f282f11aae06443ba84ab0b36077c1ab8765013f0d7c12d82b5046e0a3404f800f030e2f620c8c0bd06560ed41d6818d89fa07d40da818b030e003c1af8d6882cb0c940b18129063606441aa8165017e04c43d681ab0f6905960b1831b06aa0c940c8833106560ee41d6831503e21dbc3b4877d0bca0bc46ab81650eea12ac2cd81df06ae1d940c684b30eee0c0c143877909d6063c204418d88ae0cb40f0877706061de20b2c31b06aa13f425c846482c707d4094832f064e06340b1887d0262220c25b8164831b0cbc0fa81291ab5058e0fa84bc826b06140c08043007e010407780f103e203a405e80150026005c01e8011026a058c3b1878b017e072406087830f1e06a40c68931130a09d6145820c831b0db40fa812909d209d43c882210a6614ec259879302620c0c3c38795071e0e741e082cb054a063400782f3844619ba152c1f509b206dc1fe83f7016909d61b6845703ea13f425c854d0a361e4c0988787071e0f04165820d169d06a609487850352177c2f585ed110e212c3cc41a98f0a1e2c22b81f5025213a40d487910442129429984b3097e1e4c3cc813106060c742cd87870f2a0a1c1c784ed09d61e6c3c6837507ee0f0422182a5062508863c8845703c20cb43ca83030f2506a63c584b90f16115c0fa84fd0a9a146c3c981310f0e0e3c6b583c1059635a209ac18503ea06040948043007e03bc07881f101d202f400a8013002e00f40088163026a1dbc05f81c9039603043d687e9059a06a41b68993078208841cb8389071e129429d87f70fba1f2c09887ed096212d43f587f30b420d643f7839d04ea0634007803b87a2087c01d42758a760db4139c1f5036908861b682cd03ea0f041cb8389071e1fdc3ee87cb02621fb428d85b50fe6168413987eb09560d643f7822103c109ce1b681f509fa15340da81b908aa01e413980b4844311543f382210f4209ce1018b4e84430d4c33941a9859a07d43e0837703520f042ef85eb0bda1fd442587f283530d9c1ba87f50bc60bfc2d84135802200f400b8013002a03c4077803f008606040c2816303ea04cc09481f101d202f409a836d04ea07240e580c105e61294299853b0a8a12cc25f84b903520b3413983c1072e0e241c78383067e1f4c40687e1108e0d6440484bb04410cfe1cb838f0ca204c418b87db0fae12ec2cf822197de063423a41a9817e04a40f880bd03521ed43dc87b3026217940c883030f6e0e7411042f38182072c0e481f105e6264c19f43838fa204c4402433f859a0db40fa812907820e5c1c78557067e067c40187cf090e1ffa19fc36d03ea0b341e0839707120e3c2ab865104e6115c0f0833f062e1f4c405880d0fc2201440484ab108e0d6218bc1310fa20c0c3ea42f3839602fc09481f10352067c3da833f0f66129c17985df0bd617b43dd87b90b2e13b429786b308ed0bce22b81e10f6e0c0c2f285570f7109d613a82ff0ed60c5c25984bf05e50c5e17f8383062e1dca179c2f30eed0e0e17f876b09a2177c2f485ed0bde1e043be877b0a1e0e0c2d0857108e63512268c2ff0ed60b341b681f507820e5c3c085570efa121e2d08b7286b3178427285bd0a5e0d642e844598a5e35141acc98d0d7509d60f880e9017a06a413a85330a7612cc25f84b90eee1df43ba85e506061de41ce8359044308840c683fd09b10d661ce877d0eee1dac2d18358873b0db40fa818903690d661ac818d06fa11d21acc36d03ea06dc26c807d07ee02d41018bde84eb115c0cf87770aae1df42f2833f0eea0c0c3bc81e1075609d44ee8764867f13f423d4221901e003c110803a862f1dac0cf87770aae0bce3be85a316e5) (ReplayFast.packedGroup 6 0x17bc2f68903019e12b446984a911ee149c31b805310220c7434086550bd624141b081ed00a2177c499813d027e21dc05783810742074416280ef111601a448640cf8bd217bc2f68903063a17ac48285990549014e18e81ed095e04640ac40518bd617a42f789050bda240c045818d102207bc257832100a6229417880f305e205fc2f485ef019e21dc028818d102207bc29f83bf076606d40b68079030e0c0c00788cf0e1206241bd861111fe194c28581cc860717ac2f485ef120a17b44818053114a16641ad817f00a2177c03c8187001e233c0c488ff09ce16ec2e242f18bde17a40c68811019e21dc09688f70252151429b849c80a7014c1dc83b3042a0be2143c1ef06ad097608881af80f2003a0bfc5e90bde06ba067c0cf00a217a42f7817f001e06be011818d102217ac48285ed1206151429f83b9076609720bfc537077e0eac089811503c503ce42184f3023206bc1048158819f0efc03b8352813714fc1df83b302fe06d2029c05105e2014c04d81ca813b181c143409b8bde17ac2f483bf077a0eac03d807700f203cc15a803f113e21dc05f8755013a026c2b640538bd217bc0c6881100a6033c079805105e2003c2f589050bda240c29f83bf07660c0c45285991332046408a81b510850c0e2f785e90a6e0efc1d582df022a02bc0f1812b10ed0bc62f785ed077a0ee4011801f049a156a12ec48305f223b418188a481e717ac2f485ef120a14fc29b83b3075601ec03b807900fa0d3426e897b119e16ec47f40cf80a601442f485ef031a20442a485450a6e0efc1de83b9075602f40f38877025a04ac0de88f7015e033c079800f0046007c126810d06361d541f480c1079623a2079c07b00f2271c07989c2819f17bc2f4853f077e0ecc16f8115114a06d44c081191085014e02880cf04ba01ec1788053004609f4170800e85e3033c2f785ed05c70f8c2ac42e185c60842161c5ef0bd2160a12ec9a30bde17a44d380f312a2097444f8cc70872161a12ec9a3134e03cc4a885e90bde0ef41d582b701eb10e42c040f38bde17a41de83ab017a0a4c15a889e819f268c2f785e9077a0eac0798951019e0ad423b89a6819f17a42f685ef120606344088321095e07bc2f589050bbe151429f80cf007a056c31e860d0df20fe42d940cf80f617a42f7853707560efc07981e710ee25444d689a30a920ef408680cf0eaa0a3c0608d1a81e7268c4d680f3051e03d4029825d004609f4157820d136e08b410b865b0bf21b3c2bb40f5817a01442f485ed0bde240c0c68811064212bc0f7808b007a007c07e815b0eaa01ac0368639045a0f6c30482170c46197c07a8601089a1a441e2425d87560ef415b828f134626b42f785e91a36105c2c040f380ee268c2f485ef113e03cc0678583198d03ce05e85e90bda17bc481818d10220c8425781ef011600f407e815b0eaa18e416186090c4603ca067c05100a6008c13e800f04220b8412e40539232268c2f785e9077a0ee412689a1045e222a028c5e90bde00241788051006600bc01880cf01a2227c474858700a626b44d189b7198e10744d8826101561002029c5e90bde0bc40c6881100a200cc018802f079d01462f685ef0a920efc1de810d00a601442b044778526227a178c5ef0bda0f4417880570ab10bc617884758bde17b42ac42f18bd217bc0c688110eaa0bc4239c54508a315241f4421f8bde17a41de83ab043e10262c082bc85e3002c00480030bde17a42f68537077e0eac01b803303ce21dc178855911ee203c09688e9018225421e8c5ef0bda156a1e7c5ef0bd2151429b83b90756128418988f7025e02ba178c5ef0bd215241df83bd07a200b41e788e9021a234c3aa8049018224420c6c18d0706044c1cf85ef0bd2003c03b807900fa0bc4421840908a1119614b89fa88a317a42f783bf007e21dc29f853713a605c426e88fe881317a42f785eb120a17b448185450a7e0fe62cb83b588fa23b21cfc545077e0ee400f816a85e314fc1df83b305e10e0e1df83b90a8a059a0dbc5ef0bd2152429f83bf077a0ecc20a83fb0106021c1fc88ff021606dc01f88e90eaa210c43b80c102e225521bec6c50c790dde5048a2f052a27aa1bac0830062003a0d7c361035d0d7e4fe89b907720eac1898a71060a02ba1acc6390dea1afa1abc15d041206ba1aac6ff0dc90d4e03c803e86a3026c007433f8bda17ac2f489070b4623f2196c3bd07720ecc1d5802b006a35b218dc5ef0bda158218bc5ef0bda15242a2831587d21562181c59919f50bfe2f785ed0482156a179c60f0c4d0bc603c81b4854b177c143c6f10b6508862a483bf077a019c08742158bde17b411d855a8413192c386863683c3014400741df8bde17b4101856083b715141df83b902ce06340e5c113001d072610182f88357021c00741a98a8a0efc1dc816a815f17a42f688b30a8a14fc05784ab1155067e2678a5283230b24229858e815f17bc2f585650ace17a429f83bf0766067c0c8882f015e06e20c8c5e90bda22cc2f788b10bd622d42ef8545077e0ee427983610b8e0644385839f063e0c84303887f0fb61b640b5858f00d21144454419f8bd217b445985eb116a151429f8597115506461b084f30b66171c378870d0e15018e031800e831b15141df83b902ce00a40b5418b8a7e0efc1d981b8830b0d2c176418194a2)))) (q (q (ReplayFast.packedGroup 6 0xf20b4c15d11ce16e4472415d8bd617a445c88bd0b6e22ea0adc2fb043504be69d825682431ce43a680c50e4d046608c872b018a1d0208cc0c10186216a07dc1830e9501d60de80cb000233cc30d407380ea000c03940f988c60b6c08640a988aa0de204dc45d09ea1532033c1f50371015e01780dc80ab0c84257852f06b20562028c029039500f61d983b90a7e15141df85e90bd6015402b808100a2019c40a8483007a264c47781b9108a048445382f90042076a033c9930bd617a41df85450a7e0ecc241803d013501462f585e90bda241c1df85490a8a14fc1de83b3007a043c3ab81f100ce04a40d48815064212bc02886f50c720564241809b83720462033c5e90bd615241de83bf007a043c3ab8545077205a440a806711aa012449040678bda17bc2ad85e90bd615241df803d077215140b4881507d201542f689070bbe12bc19080510dea1bcc2d980570102026c0338190813700cc2a483bd077e043c040853f0772093415480e1085e105402140678bd617a42f68907040e33e409740518bd217ac2a483bd077e00f4087875700a2177c0bf405782b600f60ae805500ee02f42f585e900a20efc29f83b300ae00f401380fd001e1d5c0c681f10592114c07c88450c4206d40c3809b03121c5c0b688d110f22404329837b0a16073a02bc5eb0bd2151429f848311de0efc1dc816b102a015c422811b1325015e1d985e90bd6151429f848311de17b448381ad0b36229c1df805702ba015403b808b0a9206d408a800f00660fa446a81df01f6224c3ab80a900cd06b62f485eb077e0ee42a2816b102a14fc24188ef02ba01541d989291332046c0ab8845137206d4017825c82bb007c011805682b717ac2f483bd076605740d68021051a056c44989e3129209bc50a41ad8a7e1524021841500aa020c2f585e90323062c422818d8bd617a42a2853f090623bc4c9811b03b620520aec0430a920ef41df810f00aa17ac2f7853f07660eac20a8083062e00cc21780e100a60adc10a8d02826304c410c411d8552099208cc8ef02362112032c28d0231015602a806508ea0f8c02bc5eb0bd20efc2a2853f07720ecc17c816b02b6120c453881513320474477405580ca17ac2f485ed0bde0efc2a483bd00aa1d5c171810c80ab019402b83e300ae00840748055049201ba02bc18d0046264c2f585e9077e0ee42a2816b102a015429f815d00ad03ee2f485eb077e0ee42a2816b102a17b448380fb00a106362f485eb077e0ee42a2816b102a14fc1d981b9031a015e02b884480cb1514032845108e90636498891501d6253207dc4af08a60b240f8804901f60f7431386890d2905761df853f076606d403c813c80cb17ac2f485ed120e11d40ae8475031a01942f485eb035a1b7436f86f70bda241c2ef8191111a01a41248815095e056c2d941ad80a2177c2c74191845a0f42033c5eb0bde099c2b64065807a17ac2f485ed120e01441df85490a8a14fc1de852d0a52114c227875711ae042c0338065015602a4045888d102a224c422831f06ba0a1c02bc11b00ad063602885eb0bd20b1c164888d00ce1d5a0adc5eb0bd217b448385450a7e0ee41d982f9090604be453859b11dd015e24188ee80ab11d409783cd08e604bc0c8856f079a01442f485eb035a1d5c22982c903e217b448385df077e151429b83ab007a00a402b805503ce223440a8879063e12bc2c686dd0dbe18ec0c6815a825f17a42f581ad0eae17bc1de83ab11d604bc0e88035081217ac2f488eb0bde228c2c380c312e107462f585e911d6074409781ad0eae17bc1df85450a6e0ee41d5816903ce205443c80c1122225c40238587043e22320e8c12f00a2112c2f485eb035a1d5c16481f10bbe0efc29b83ab007a00a40f388790182163407c86e1036f1b1431241ad877e15241de8cf0825f17ac2f480510a8a14dc1de83ab0ade15d445182bd065a088c01a8039102a04bc45a41918a9214dc1e6844481ef0b2422980f6831b04b425088fc82ff1b6c0c8412f894204ba0aec31f064222340348814827b0454007412f8bd617a419f88fd025e26f2067c0cf108220e40ba8822819f033c43281711199046620a856c81db17bc2f58566819f05cc0b78874813b0cec12b40538bde17a42c040518bde17a429f83bf0766014402981b91085014e02981290bd617a42f7890506c213cc2f689030a8a0efc1dc811902da027401e8cf911da04f425581ed0642046c0ae8209035902762f785e901da17a42f685ef12060ef41d583b30772014c0948d6d10220c8425785eb120a177c2cb809d019d04662f485ef00a604a41df85450772046409ec167102104662f485ef075614dc0298129077e078c43b8545025a127447b40ef804e03ba079c089001d03be040800e80a7014c30385ef0bd2033c076ccf911d9033e2f485ef0e1617ac482836109e617b448185df0b2e171a029c5e90bde07b42f689030a8a14fc31b8053102212bc190815902360ed2029c5e90bde014c4528545077e0ee41d9816b019e008417c40cf83b601440db804280a71a0432a86370bd617a42f7890506c207b402885ed1206177c2a483bf077a0c740298811019e149c25484ad11ee234c1c1813d027e21dc05783810742074405e810b0eaa03bc2f785e90a8a0ee41cd82c501da222c0e8806910ee04f434d40ef8bd2) (q (ReplayFast.packedGroup 6 0x14ba1c1c6c10a5d0dee35f852e86f31a141d040018be200021afc603000107c62f98000839b07ac0e640f783e203da020c32b00810d6e0118d3c821f07e4087410983f20422083c1f9020d04360fc810c821707e408541e783e6079a0f1c1f303c505ae0fb816a82cf07dc0b343598bda16d20f2c1f303c90d5e2f485dc867f17a42ed43038bd2176217fc5e90bad0b8e2f585c8857f01ec25540f983f203e215cc4f90739077e044840483930e84297862d0d0d06a61d086890d0d067e0e980de832310e401983d8831701dc07e80b4830f04440e98164830301fc0c8416987ea1754235415d8916132468a40af85360a5c61e40a5888e14d4220404385720e9c15f403f815200fc0528a511492293c2e680af0226057404485ef0bda010a057ca4f07720eac189839f015d0576052803f14a2292452785cd0a8a14dc24c8a450bde17b42f485490a7e10f452084d70976132447a896503be02041ab40a5814a02a62f785ed0a9215142ac82ff07d10296052803f07560ef415e85370a92111429f80a9011210141ad82648153029401f83ab077a0af429b8549088a151424c80a914da0e6c1e681a8815314fc29b84d7014a00fc1d583bd057a1524222854509320574171837b02d102961df8549077a020405482a90062129c08e8261044e0b940c38241001e0374052810e8153060404085450a6e12642f785ed0a7e0ee41d983ab0152101426d8d350696062c13183130ab6072417640a9830202042a28537093217bc2f68417033e0c0c19f839b06ae281453a85ef07720eac189838301520ed2181c081069609941318303090d0cfe0cf80810bde17b419f83578226010e1e885590a92151402183e8867f14dc2a2849903be129419f83538b9a28e219fc03d0b2a0d7a0cfc081007e27ec5368a6b067e0d2c132828f1a35060601f85490a6e10f40c084a7023a12c40c3c3bf0a6e0eac25c41818a7e14dc26b8549007e10f404080bd0a8a12640b4815d073629741ab818106960f74243826282bb14fc29b84d70a9200fc21e854509320d640cf8353083a05741a5818686a7296c2458a52830f152401f8537087a102468d41698a7e14dc26b8545093200fc5368a5f06f2295c0c384c906960d4c08981688977294452285e90a7e14dc52084d706ba132447344b986960c3c0f144b181020aa401880e6823b020408e43578a9214dc21e8a5d030214dc29f84d90a8a126452e8a6707360d5c4eb421f806a087a256c5c30b7e1a72255c28304c50f361ae841d12d10d6629f853709ae151424c83cd13e610741ac44a98bf60002253c2a9006208aa0cfc53f0a6e135c2f48359030e10741a58a5b033e173447a44a58bda17ac2f4853f0a6e23e447d85b90b6e2304478835b8696136a0bfc2a900620b9c1154169807e0de44b8835b010200bc008800e82bb05740bf85eb0bd205a224dc08101cd062e0e9802f0332052c0c5800e890f045429f83b302ca068406b800f015a019a054c0af0ae622ba031c0eb0191010e0148062807f17a42f785810b060abc6628487079a151429b8499007e0d2c50281870152010a243c5e90bde160c2c0828f082e346c52586fd0a9e277a227c4cd08d10e0633e861e863b1ae430e431589260f2201fc5490bd217bc2c085370b060abc21f8089077e00fc1478417198a17b42a28499090e0c741e8831502260e0218ec5450a6e126429f84db03be0c745328a75137a27540de844e890f25944aa896d12f634cc4bb431d83be0ee41d583130a8a14dc24d8487076a0c745024487939626b41cf81bd10b90ed60c483b50705120e266846a88fb2174060874488ef17dc00044758b2e226a232c6d10dd111463688702889f1334437437986f229aa226c0c3018a1ca2204c5370a7e136c2a284990bde17b42f4828f07ba0e6c0cf88e311c2239c2cf857314d50f760d4840914d90e6e528839b14e90f361ee8a0086bb0f341ae8a48881317ac2f4853f0a6e237c46e83590b72136c1a588b687f30fe4149829b14250fe623289e687bb27bc24589f6879f335433143cd8842108c52043b5860a26d4699899c873f27bc18289ac8737122c5334383940a0c144df43818052014402f814a86f714dc2a480bd088a29b45248a5706f2107c1ac43799492122c52f435d883e295a0cfc35d033e273a1aec4cd099227321a9ca5f14d627ec2a2853707720eac189849d06a626da1adca5f19a6058a1acc5eb0bd2237446f85b711b1061e2f585e9030e05fc46285b711850b1e16383c8850f0a1c3464357899623621a9c305091e22b219fca5f1a662742171c5ef0bd229ac52d8a65083a1324171432d89920c7e67a83f4863b27dc69989c28637132c68b43178b9a170a181c3f700850bc626783f485c7334444c41878bd617a40c388be83170e7c0c541d1805e0742163c68d058b1734143c6e70d9e15ea12ec5ff0cbd077e0ef8287149d077e12e81de835317bc2f481a9112d0a961378256850f291424789ac84bb122c24989b4843f0c3c0a942098002096433285f6840f12340dc41df94ca12344de41db8b8634fc23541d18222074c0a941cf892606e20e5c66b0b8619f438341b98792000434586ff0be506d635c86af08d506b62e6857a8353237c2b988da832300bc0e980e6831b1bfc36641899a42086a0c3c8f30b7223d20bfc5bd0b76) (ReplayFast.packedGroup 6 0x191e1c7838704290e4e29083928c7b189c0ef83d507b2026e289809a8c73147c2fc40a9804609f405486390c7a08422cec4c90b39191604282628c870024001863f84c6098410682110c760d8c31f463d86c618f2320c35304c218fe1c4863d859a0f02280c50100cd18ee108832b041909160108245041d18e613e802301520cac108463780720f5231ac031056608aa319c23b041a18be00182288c5b00e41ec462b84f60ebc1d1825f04c60014040820d04760af2313c0890801188e264846a8c0f0cbc0a44169899205a21b2c26506ca09821b3c2410c0d026e259809a84e710841fa418f8072089c3118264816f0a0c15f80b706ce063c1394625811200e410a82270c4709841c383250b191886132858d04c1051605280390722148c052844303ce115c0a283d68c3f0fd430c80ca8c3b148c29285888b1b0b4c1b283c088fb267c48b822383f207dc0158021044511e60f981f708f10c4e0f981f506960662111c23900d504ae0fc81f305520372094c48d1a2901160fc875103e61ca4062873f0c3604ac23e815702520edc1d48313043a088c2c683d9008a012c1af8693078e265230dc1f903e607dc3fd871901821dda1b7c5670ad20dbc30bc4ff05c50e2e28d854c832f0e2c28c819703c5184e1b8827287270e4c19f461189860ccc0b5460f85b6043a0a8c4c302cd05360a6800b02a1183603d82610712098a305c5910c060e5c2c046038b221612209c4130bb316442b4403d807a17622cdc03d0b35026e01e809a89c700f4271437f807a0dfa2a6c03d0a990f0601e83c08bef09e413045ef898e105c20245458a8a21ca2f6c171106d17ae21784048bd30cec12c458d90a62224060872c8a930f6c1e2419f80fe067a2a2c8cb02de20fa29fc085022a068a29bc4cf0676349223cc30f0291062e00f818a88eb132c2344473807208a21e8c1bb051e039a1e6c035044d0ef62e681da875700ac00743538112098a10ac08904c903d620f8d4e81db00e41eb40a984fa008c1064053804208e4106403d81da00f414783bd075603d405482b700a6105c0548a1f1a3627aa07ac0ed01ea085468640ed86a617bc2f585490a7e03b42b283b3850610521aec58d07e103d601e85ef0bd20ef41d582b701ea0ad21a9c603007a0ef41d5835d1a1a1bf41a94377837a032a1aec5ef0bd210b42c041cb839609621a9c215056d0b0e14d821684430a0c03d8260828305040f14205805a003a032c05d021d00fe6758668807b28d42f785eb0ace15942a4853f007a10541458d0a807b00fc1028039044e28d401e80650bde17ac2b385650a92151429f8537082208842fb8297141209fc6854205807a01942f785eb0ace159401f82c30a92151429f853706ee27ac141829b082a17dc044842f0066081201ec3530bda17a4450803d0a8a14fc51a847908e90d4e51e835300c90886041842f01c208841ea42058a6e151401f83d9093a044c2f585ef0aca10442b3853f077a0ecc202800f09b60934146820507a109361a5826480cb0b0c517403f8c06019412682c30c06292405489fb007e25c42f685ef0ab2152429b843d19de11ca01fc03f06ba0f32126c603049a01921fcc01306bd0f361fc8d1a80cb17b42f7855b0ab200fc2a4854507d20924032424d8bda17bc2ad85590c0615241618537087a00fc239824919de0f344ae824d143d0f3605489ea87730f3c12a424d8bda17bc2ad83bd0772084c68d824d19de0f3216ec2dd042101962f785eb0a9214fc1de83b300c9182603e84110801181e01582268c0700fc2f785ed0bd615242a283bd076615642b385650ab60fa4208824905191806041800e8bfb00e411545fb80860aec01c82cd045117e61ca81e480d301a4197816a8bef257c4b0854c8beb0f6c2ae45f381ce037c2f8c2cf021d179620e81b88bc7123c29445df829212de25b816a8bbb349c12b455184ce15422edc4a907ba05e22ecc36b05960f022ebcd2704a916ee24985ba8ba7119432e45d1891e0c1409c45c989160f1a2e3c23b044d17160898bbe8b7f123c2ddc3050a5116de0118cd68b6b09241f1855c8b1b163434f45b3883a0c522d8ca97002a2d3a05dc0bb000a02da194c32906b10f7e21483df07a916be147821a8b4f310c1498b308b4708fc11345a1847e0c2c114459f802a12a22cec3f50baa11a211ec23d044d166e0cd81f5036615322ccc47108cd13f626584fc8b2f0c74334458f826a119a2c6cd2904a915fe14b82548aeb005c2ff4573860a086a2b8c4170376039a2b6c2930435158666782548aaf0cd46974553852609522a8c22d041914be20f8ce307e114b668884668a53055c00a8527826e34dc254450f86be1a7c1f8450b802a0d7a284c0150bfd141e1fa8505890a105c1ec450389960f541eb8417090a13f61fa85d509c913be26585fd09c913b6159822689d70a3c12a409981d6004c23b83b5013113a603f811119b5139e2e585a689cb132c23541ef883e0f2202ac1ef00a90f362b783cc89c70cac6b244d18bca16ca25ec5e10ba512ee2f3858e82b307bc0ac44b98bc6171a255c6890ce9129e362865686bf19f41af44a58cfa191a243c67d0c69111e35c864488831ae431944098dbe1a8a1cec6f507390f763688642877f1b4431543b58dce185a1d0c6ff0c250e7e3658550873b1b242a8439b8d8e))) (q (ReplayFast.packedGroup 6 0xb0e32f82c28ec7123c3b144fb837a13ea3b6c35f0e051dae2e981c285730704208828b05720392086c2d702191da628e82fe8ecb142c3584763860a05423b0c2950ebf133419d875d8b9a072a3adc28f0bd11d6613385dc8beb08b42fa4757882215aa3aac283082215a22c2c5910b091d4e12e856c8e9b0a3c30141518992070c37c846a8277055c09b407182a21204124813b00e11d2e11d820c8e9313dc2b24745837a05f23a0c29704b11096212842b0a9a103c26984028e730d7c0b1869f0a0d1cd6265831e8c7f001c006827f0c7d1cb669487028e57103c26982e2836b131c0da47278e4e12a20a6c2fb0299183e1ea860f07b11bf60de86fd09511ca608a811317311c9e69b81388e2f0a5c2f44657852a17fc32f86690e2d183e1cc842f0c1e195a38cc2950e2f09542a882168e170cec385415184920f8c0a880708e2b133c1f94143828608a216fc00b000e08ec11482df041d05460a8855e8e1f10e4251470d885e128a328c5c70476083c328820c86470c1410c403d864600f22c2c43905661612385cd271985062e133818a8e13147c06f44eb84ce13aa381c4cb0d621a7c28384e4824f069409346c98bfe1b2237fc2970bad0e061c086d48dfb0f740be46f99a0e1baa37bc3990ded18de21783990c79026e202809b0801126e0cb849a81370fdc31b809b0c591bde32b842f0c6e183c31646f582262cf2379c47108d11b1e08986c68de3044c5dd418b880e062a374c41701cd1b9e24684e48dcb090427646e18dba2baa36fc52303c51b7600d8019169d0dc61b882628db700645af46d9960200645ba46d788e2194a368c01d16d91b3e5ec801d16951abe00686af08091b365b8801d18351b2e0898bbc8d9319a42a946c7822a2e5a362c00d0bdf06e42f781628d831a4c35886408d7f08b4035416782ce01aa357c00b001a03f435786bd8a32037a35dc017003a2a0a357c00b001a1aba35cc48d07911ade14a85d68d6b099c0c546b3891a346432946af81fa33bc06f86ad872a078a352c2ab0455130624583c882cf358c0b384c100dd1a8e242862c80e3002c00383e300e102c60fa81f901610ae615c80b88c0f0e1c1c485fc87171014348838a861700d4185860704511a8601582288d2b0c9c0b341e7872a079a33ec2cf021919ce18281c287c30cec66143d7806e0f8424a83d68c870b2c15e4641879217bc2354625803e0142240c02d07c60f5a23fc4810a7611fa307c09b080917b620b86088b7314cc26d45a1834a099c05c459b870e19ca2cac0790b3515160448640816f01ec05b418f831e17f229fc6250bf90b8600382e08a5b09fc321423980fa08e2095c081025511e6089847889c30d2c29f424d810a093226fc0810d290e66041867c855b0e6415640538446014a189c0850625114e231860e82a30ccc0a84069898201a21b4c0350b410d5e22d810a85c7022420142758b22156a10ec423053606220f4c341054106fe270853109bd05d627b82e282e70b2c15a417186d20b8a0b7c02304e9033e166838f043a0ad202ac3b10a820b8c02a80cf02e216540b981bf02de23220b9c3b70a8e0d620b8c1bf03e607d42a240cf80aa0ec42a082e3037e151c1db81f303ea033c0b98175104216541ac881e819f01541d8854105c606fc2a383b70bda16541ac817080ab29cc0df853903e607d41d4805506ae29a406785cd14dd015653989090762150417181bf0a8e14e41db81f903e607a40fa83a903ee164419f835914c2033c26685b9118e232442f88330fc61d2402a88ca8737132c0b1437d883a0c6a12fc27f04bd0d8667e8629000105be0f981f502dd0bce0fc81f50e6a023c41342c983f207cc4358753017e22620e4c33f038f16442c141c5886a10120e1c5cd0b55070603e8411080506fe0f981f5033a27220dbc2490419056629683c881ef108414b835c80ab0b24257832106c201540e381c503820de40db837d02b101561b084f308a60b24257832103920e6c0e181bf05e603dc0d3805482e307cc0fa886102e220d22f6c1f303ea17b20acc0f7034e05620b7c83d02de21c22dcc1f303ea16f42dc85448bdb17b4431469d8916166234dc69b1835184e27c86128d3711c45a7417985fa05e216ac2d5021d1a5615782648c3f108414d861e89f7120c26684fa8d23100c22a84048d1b108418f452586960d4a156c525067d0a8615682a107811a2e00f8cd88d1307e40fa802301651a1e24783bc8d0b07e40f983bb0752038c06f8031056d1a0e0a4814d006e1262340c02f01bd19fe245848d137519f60fc81f3006610bc06f467b87b601b2189c115062519e62498a368cef07e40fb822d008e01cc4854675874207c2324c32704510cae22d864886470cac191822881cb008c145821081c7038c00480e48ce70d0c1e0467180fe074c0c381110cdf0664033c4f900cd128e1f1802d07a9127e2518533093d19b625984988cd700a40a9428585120a141e04661807201dc15880dd072217f232bc083085e1002276c03109d9195621a8400862300d4188822a8ca71234233444588b6145422242398046104414580b480a708e4010802b0b8e083c029865184520e3c191803c8c9f12cc24e427d84c2001410640a984fa02a2326c0210492192e13f820c81530984131860d0151192616780d502150e361cb838d0429) (q (ReplayFast.packedGroup 6 0x28345088a0b134a262c20f82c910561ec442b8117025a06e20b9c1f303ee05240a582fb090a05cc508821d141505ce2a9812f999a15b207ac1f903e614e42a5843d07760ea415b80e312b225bc35f895a80d703d403589e5051a099c1db81f303ea0ec41dd83a9130e136408a819903360cd42638257025e19a420385ff0d12006449d40f58232287407a87d1001607cc0fa814d8336136207ac17301ea099c0fc81f301ba037c147857d082e1f4402a8335140e094c2fa866280d705cc08c81f903e628fc4f8814d00d60a3c07180dd082e009c49289af132e142c349831514b101ae0b989f1141a338433186691996085c116899703f207dc28485ff124a0044013806a829b283413381f903e6015c340828f082e05343318254829b07cc0fb8cd519960f2410d848502990d760f981f5105602fc40d4173823214e42a5843f075205cc30180f481ef00a403640f582320a341338539076e07e40fa83b10a960eec1d481f7087a0adc342828b01ee28345088d551416256c49e87d7053620ac39d80eb011e247429780f5004219ea07bc28d051614e42a58119087a1a141dd83a9056e099c0fc81f506ba03dc2a48a4713f225bc4a3841f052619722a4c0f707760ea415b81f903ea1f5c2a4895912560a5432ec82b011e1cea2a4c3bb07520adc0fc81f503ee0b2412a882b0f621cec331808f19aa332c49d8941042e152433b435d8a72152c21e865d14a903de1ae896301ee291a297c3bb07520adc29c854b087a0edc0fc83b103ee28345088d551416256c3eb852f053603d401487b10e76012448e465d83ea07dc51f89f112ce108c14d86c910561ec408b8996823313642a3853903e607dc08a811903921f64341807f0cba259c4a5897912d625cc23884170b39072629c854109ae0b9c02a4119875202f40b981190a72072451647d98a7207cc0fa854109ae066a08cc7dd023201fc26cc3a9076214e42a084d9069a015208cc26702321f643ed47dd84ce04643ec83bb075215bc15b81f903e603743edc95b12b21afe4a5829504aa198c665866903f207dc28486b706f2243c00886be8fb300b4019890f12b625644a580150d6d046629c854b0ade02f422181190cbb151c29c81f303ea0ec42a083a9093a135c1ec80550012002c232c19b0699046616485390a9615bc05e844307760ea415b826703e607dc01b811302920bec0a584850fb20cd43e8811908ca33fc4f889f50992280a232c65b0cba19942328253142e070c50c47d98a72150426b805485930edc1d883bb07520a5c14d8d54823307e40f9811905911f5e20e842112c500fe01f8254851b0eec1d887cf05191a060fc81f30d011ece24681628767152c2a083b281f707e40f980fa8e6f10d415b472580aa151c29c81f30762152c1d487b28307349c04e40fb830603ec39b80c50e4903ee0fc81f301f51f56263833500a91f4629c854109ad1f3e2a3853903e60ec42a585410752135c02a87b385d616541a6452f8a5e291c4b180f7141514be1db81f307620eec1d481f706ba28446aa895b134a108414d852f0f6204b442b435d8f6625bc4ac8295083a0d723d9c41f01ee0d7414989f88a0f341c673800b0a0e11aa300c0270c0112de25b87b28c5f08dc17a862f041d160e2e58582872b1f24115839507811f361958072865312fc19447cb8106039a3e4c229059a08aa3ddc0350f751f1e16b810e8f4f01e403e84dc83cb0e941d182f883c71e9c0f181e50f8b00bc0a747c38052052227fc41509fe159a3b7c7c317e61dbc64e47c38f8632942678bf48f87132c2648bf88f8316442ae47bf80fa003a3dec021041914461c7838704c9042e231810a82f305e435544a7803207c21bcc295042d07362888379094e07323ddc30f04511ede3db87b98f72132c2668c868f73323c2678c7e8f6f2fc45f484c917cd12462488be117ba13245ed44918922133c2668c24828b02940a285230bf217f20bfc17f02391ed60448347054e09923d9c03502911ebe04482608dbf1b7c0df43ab803e0eaa185c1130615087e089821e8f5b1a5c0c681ac8f57352c09c4371810a0dc40cc47a99886311c2388b5c8f4f045408981e28dbf136c27a862684f709ec1314277846a09da16dc0dd0dbe038209ec0850279042e16d810a84fb0d1c19f427784ee0a7c13e47a3871e0b441e047a182ae00540924495806e12540b581488f3f314c14d8c3a8f3b0a3c12640638532018a3cdc4a3152910960438424815301ec0544479806a11e23ccc01f01fa009c0374797806618023cac48f02c5179e2f385e10aed1e4e15786028197032c26383350376068a3c8c4c703451e3e24685ee8f1b00b407e8077032210e406f8cef0a3e1ab23c5c42d07b11e2611d816e831f128c24083e30482146c2af84b5093904ae01c82a9025602040c746a184821a823c3c2490042083a3c2c08104c51e0e2c886030c1605cc15a836f059a082a307c083085e00cc3074637806618da37bc0830ded1e062c885588573001c00682b88eff153c5e5477d9a220f1a2faccd519960f142fa82168ef70c142b6415b852a056a3bbc23b04511dd62e682950af51dce264841d02511d5e21a86028e27131c0e045b9826a1b9a29dc48b077912e61418756895714ec2dc429d89720a7425587128ee309240b746b58d6a09523b7c4cd1945) (ReplayFast.packedGroup 6 0x30451d8047146e28a4090c4c90f290236062812f12be0304104828f052e02345168417085a2874023835f0d260482097c1f903e604bc018802713d2247c0098209051e0a540718435145904be0238399143a020c0fc81f301be037420b828f04b2198c66a8121862a28da07dc4c7025102363ac808c818b0cd406240f7837a176a062c0550a7207cc0fa854109b6135c08a80c481eb07e40fa82830175018e0318476818700740b140c180322642050c5ff0e0902661558260808f011c4d4408f822a0282035c0471392257c37e89a8808f011c02a81130a8e14e40f981f705ce1a0a023c047062614e42a084da809b19d4026405784ba085a028c1f903ea007c05940478132015c08981f303ee11e4028800902920bec0358077008e28344f089f1132e259c00e8752808f07e40fa8057008a01ac05d840700a2152c29c80470a8e07cc089859503ee00240a5848508f2023c4e084ef13e9023e04c808f0182276400e898a818302640288113008e01540f981f7001205240358077011e030417d8335025d03064ab801d1295023e0fc81f500ae011403580bb080e014403b854b0a72011c2a381f30226165402a81f70012052417d814b090a0cd404789c50736283a047c12f12a613bc4b5406b80a2044c0f981f70012052417d8479011e02641db83b107760ea449d893d126e24b400e806b0ea624aa035c08f00a2015c089804703e607dc004892d07520ec41dd83b7013224dc00e894302961214035893507362512047c0570226011c04784d900d707cc0fa806a817f006c048c26f0bb9023e04c8057008a0eec1d48479056a02444af81f9140e27a448f89db0526023a048c95f03ee07cc02b81130052052c1dd83a908f20ad42a0854b011610540228539011a10fc1e5809101ed026602b8113008e07cc0fa814d00ae0114089804700aa07cc0fb800500120b740a44057808e01541d483b100a2021c1a64051808e01540f98113075207d41d88464808f07e40f983bb075211e43e88047005e020c02b873701bd012669385e8808f07dc0f98113008e12140a58037145228dc2458a1c808f11e4023804900a200442638163141d01460288046811f03ac137872e80a307cc0fb81130006052417d801100a21d4c4b54051802203d2024c011098e058c4fa404783ee151c29c81f30226011c17d8682808f0eec1d48479056a1f4408985470a7207e40f981f50a9607dc341804700fa02cc007805107ee00dc0a38a0713d2257c48f83e90c360a4c07d80490e7d011e1dd83a908f20ad42638047011e25ac49581c91295023e3e881130a72150404780990356136a04cc267001200a42008407127e026448f408f83ee151c29c81f302261a0c3e88479098e105c1fe800f00a200dc0a3808f017e06241498d15141d02fe0fc81591415023e4fa8d1513d9011e0fb85470a7207cc089868307760ea423c82b50fa207e40fa804712b224ec04783f707fa003c0288147123603ac390873301261d3a047c11308f207e40f9808d07f6003c0288147123607bc075844d0ea1011e0da81f70a8e14e40f981130d060eec1d48479056a1f442638047001e0fec1fe808f12d6256c23586a919960d542d585cb04360a542c4896e811f02344a28173127902360fc81f303ea023c09080bf111e023441440bf817e030c434404787760ea423c82b50fa207e40f981f5006e00a40a3804712b624f448e81ef01d6113439087330ea2024c1fb874e808f07e406089631256243c0f780470e660944137874705ba255a023c1f7043a1e940248047026108760fa825104de02344ab82dd106107be0fc81f5105a1cfc0468890818307e40f981f5052620b442c873f112203040468189128106d623c8a63142e27fc4ba856d036a197a0e4c01902c505ce302856c825f04bc69741599282248c14980eb0e7d03de0fc81f701ed04b66a480c8823327242658a2281eb131c0b140c5810e0662048c007000a07cc0fa84d90fa2066a047c1f903e603d4047809101261c8c062872e812307e40f981f50e3a031438d408f83e607d404880c1011e205a07ac0f5011e0d7207ac1f903ea1cc4049871e808b011429c81f303ea150426c84d7022a01ae03f819a808b0a34035822304ce151c29c854b0a8211e4022849d0c5a105c22187d100aa0cd43e781c90bfa05c42be8565080e03d4674895b123a026449e40f592ce249404c8942815f108414b81ac808b01ac23c828d03f6011423e894f135e25f44d589b3083e005433f81b8808b0a3403584790a8e14e4250854b087e088c0fa80af0cf20114492890f124e244c20f861b1076046c0ac40458cf203d44cb894b083e011207ac67902ae167c682861b12ea25ac34e8972815f248c4b18a4d132a290c0ab848f0c350116022803b037101b611d822480d701b4146806b023214e42a584d900fe10fc3c1406d80d60464133800901ea00340f981f700da052c0b9848513e227944fc89ed03de0b241dc406d83f207cc29c854b087a0eec1d482b701c6002407a8253043a02bc0368293052e27e2036c009000a07e40f981f704aa1ec439d88570cc633541e283c907b60124096806d122d02be1dd83a9056e07d40fb8a47015e265441587b1022e1bfa129c253147e1f5c5234253883e108c52a421d87760ea415b85390a9610f40f981f503ee))))) (q (q (q (ReplayFast.packedGroup 6 0x242024235846a08dc09842d385a60cc20eec3470261039e041806b023610d427a818101ce077426d453995f22c040898ae30a722bec29f86eb15fe123c339453f822a2ba457c8b01022614fc5714539822a2ba457c811315c614e429fcd070906123c57f453995f2044c571865f0dd62bfc2c8848f060a15cc2d5828f0b0514be62584c9188514b614f8341868204c2291c51b01bd147e1a080810bee04c228ac48503a1143e00a850d891611c42c74509883e0572277c48b0d81138e00f87be81cf00bc07344dd80fe039a26cc45f02110986208806a81c7022408d806b086a137c157819704c202ae05580e280af0a4c02b44c3860e04c2258c6910962100a25dc113173912d62198146896717b40e744b1881e051a250c32f1ac512762cb80c8865f0cbc3244495884213f223ecbb90bc631ea23dc017151511e6396809c88cb044c5e0446389961bca230c11317591136153813087df002c00683d90e120fba08ec1df0962065c08e43918722113459443918f3e0a4c14b8c44828300dc24a815282230e440a040f5822203d208cc5350231061608a8184829704440a5427b868209ea1eac43907a90e6e27a839a82e313dc0b8445d822600d4187814e878f00b401080f28097335402583c686c7002c00680998d4a0aac04c82270b460d8c132404b9996213c09b804b0431116e02182cf0c1a0af222cc01d0dc1115e28d851d0b010efe23183be889b1134599445596de0a545af444d852a2caa225c26f07ed10fe2a78cb2887b00745b944378a9e3242214c44b0975109627a8513028d1056265868c8817007c67642a1813a0cec150440984ce03120f0c07d004605bc15c81e104710ff6157808104c202ac07043d580660f521fdc02700ee03f416d4047802a011a1fbc379199a34021f7c0df0d5a03821e8cb3f07a22d1a1eecbc1177a11c459e43d189162d0a179c50d0bc2116215ac2b518a90b7625982f283db000c00285150a32039a05ac4230d6502ce0598613016907ae22b846101bd079e29180db03cd050e21b82dc81db00dc0a180ec82f307b40f584cb02f2139206ac45b01a90f2e2458466878300440fa43bf88be15a207cc60908220a2c11c843501f215a21ddc24304190ee61dc8a8300262b621dcc019002a29da1dbcab1002a2db21d9c3070c5d0ec628c83b109b606fc04180db09ea10021d8c5190bf10ea604185ea8737145422a814686b312fc1ac436180320d8206ac0d50cf90b3613f864b04c60984108863b059a0d6a1ccc31d01910e5e01b83d4872b1964598415985da0564131438b861e17f216cc2d9064a04c21c3c3a3075e0aea1b8c397067d0d8e1c3817686630cc4098435d88ba051a055c45f01550cce261833306b10d6e1b1838902610d462c88580869b116c3e343458b8609642e5828f0b110c9e25f8457028d0c5628f8498862712345e142f3896a1e0216ec429028d0b56137801b0bad0b2634d8c16856b31442388b5e854319a4223817a851b102420542858a2a0f6207bc019034e03da0a5c02f03a6052a07ac02f01e9095e1a2837084a710843d683f48397173419d82950395094619d81ca844700b400f80c5049201c41a8806f87c600b403740459a42085a01ec0450079087602287a283f301141c541f7808a0e520fac0450ca107ce022842483df011431f40a9808a02a204dc045013507a602281e8839301142cd41c5808a0a120dbc0450a5906d602282a0835f01143104189808a15120bbc0450b1905ce022863c82d7011429f4159808a138a0a3c0450a9904c602283c0824717441e885728237020c0e240ab81560b5208cc07f03b217ca08bc01f035d03d60e981d10183052c193816a816313240b1408d891a179202ac41d05e1014626483f2808f055c2cf83bf02450116028854b0a82011c0088055082a0114058808d00ee045c4af4055808e04c4060893e808f046c26381f303ea011c07a80510a8e14e40fc81f303ea152c2a08415008a165400386c2808f046c02381191451011e02384170236131c02a83b10752077c1a640478a82152c0288147082a24fc08d84c703e607d41af86931452011c07ac087022a066a023c04701ea257c1cc86b91439051e0a381311445051e02884070a1d045e4c880bd03f207cc0fa83bb075207dc00a801d123e276c1ad8223140e0ad44f482931032045c3b3411b9452046c060814681eb03d44e44147828e011a08dc0510a8e14e40f9854b127e05640b9811b008a023400381770b2a2722046c04703f207d436180b1139201dc0464045876601120bbc93f008e05cc08d81bd12be01dc0ac8a2300a2101c0fc81f30022000c06f841719ea0fba0b9c54102b214e426b4159826224fa08dc1f503e620740fb87790a8e15044c8847b023621b20a6c22d19bd04c6208805081eb04c407a414782c6123c51b4131834e264207ac04709520f7407a412f866a082207ac1bd02ee1f5407b40c5804206da049c4cf19ed01ae041865480a301440628a07062603d449f80c100d60b8c263831313920304695899080d7272451d853903f207cc2a08a2309ba133c02a806b06be11dc34f82fd07ea0fcc0bd84170126038c12d82f281eb014407a8a06811b06f44af4051818a14e40fc81f50a82093c046893f01761c943d3826700a2095c48f86690a122642046c08d1446) (ReplayFast.packedGroup 6 0x1acc60b803b952e2c845ce842300751ace60b8b9d091a0e3c295cbfd0dc630721c7cb9d06ea009430484170d361aca0bac175059f307c5908423052e12da0bac30b0e82028c20b8174814f00bc0e987cb014e0b3c15b8349071e019a28ac2fb0a2905d65fe8c1f052a12da051c02f09d2074c04387cb014e028c07f8175033112de22f82c71839117e60b848b18390e6e22f839b014d032e3328699019512b619d84ac807700ec103430b861e074c0e8830b096d0dde211829706ed00ee211829700761ae429580c88f23108c14b82c680c7004c03145df8bbe2a723c5c2fb0f0b0a3c11545df802a2d6217cc48b03850aee08a8369006a0c3c2ef822b0f920e1c15d82f906920bb22efc031022a0da418781d30bbe074231ec4230c791e0e21184c08e2f2f7c38b8b248ef317340ed42bf86960afa2b5c56b057d1d9e2f58c1c8eb70064286456b88220704141817182e215aa3acc13309051d4e2668d2c8ea313342f5474f802218022f8c5f1014d19ce07486728e8f020c0a983bb08011d1626487388adb0a5c16a43bd899217341de856d095913fe2c884ff0bb11d0601284e88287050c2ec40cb84e6108414b80cb0e81115e22b86608c331864064461789921892129c4c904a5015e02b86c9045a185a39bc133198501be24083e30946160c0c786a104820d9c09f806f0f991cce5618bcf0a522e12398c33b1a591cbe267833b1a111c963028bbe8dc7306460f8397173910a60d486e308511986301837106a10bfe3b482ff07b1185e13387bc8acf185c2b343ef82da03f41f78661082e0fec14785368e471efc22c455b86b2156a390c07107711c7e5ae801915e110f621e8c1c8cf719ec603471d9a722ae238dca8b002a2cf2388c989153d16c635d85b08dff1bfc60f46dd953e004c57844598dba116456c470995a2006458c4489891229f400c8a868e0b2e7400e8b3c8dff005c00e8a888dfb197c33487188aa31b242a880568c6318c45ce45658ca22c82178c6fd183d033620b82f080e301c40168021019a003a192c3250ac914b6153852c850b144c14240f983c203e237ec54f19311b9e5598b6f0a522efa361c54f188d1afe1af84cf067617fc383831f0cd2105c1a2440b82262e9a0f5ca8708162b82032c1eb00c90e261c486a90dcd1abe0618b6e8d5b123c27284fd0d52105c4278ccb02451a9638181050a9e142c55a46a3803a005c542452180fe128c20580db04ae1482022c417008901960e98064862b0b7418a4597845a165a189c48b062517d630184eb0bb116060dd87908653107c2c882930bea198c34b82550b020fc2067c0cf06511a761618c808c63153c5e043238c620c8a344c54f19750dde1bb852b0d711a1610081ff19bd146e2a78bcc888700745b54105805a0f8c281406f803e128c240806f0a3604142214205803e0812341c54f19051a0621181b887fb2f940048bea81c7038c017843507fa01aa33fc48f183919066838d310916190233ec29504b919ee00e8b5e8cf31abc345467786be13ba33ac4c7082e345a339c28f01c119be2a78c8a8cbb153c64b4219882e086232cc54f18cd19562a78c548ca3153c59a41fd8d9207f402b425d84ba15ca2bac54f18f1138e01684e2858708bc2ba82c28c9700a4271464980360c7a31fc29b04a50eae03d83aa8c4301ec310463d853606b2310c0290c4118ee0088624879313241e44639802e189209ac1350de518be2478622854710740e7423d80620a8c11e4625863e15b40b14621803e003a30dc41707b6139a0a1c143046d12b625683f48c2700742ff460d89921eca302c1f10d6e332c0fe83788bdb04d404f45eb8916058a078c31f02c6105c24280f08bcb10740ae45db845e107414a848b0089175e12e83788b37166c5ec45d5851e0e4a1cbc5cd072d02c624084850161174e1a8860301e2115c1b845d188721e4a2dac07b0c490b1614a82c48b3f099c19a836f05d90b1610d841d058a196a2cdc54f17d9165e1ed87988b03101c2c04393838e0e4c3014595829218e40a7458d8d4e18a43d0413b8276070a2c1c24107c61f022c0c2670bb115b620b86a286531f0419482748a3f07a41a3851e844705540a740cd8042092425182230b6a01bc066810a850f332420e828689cf1e041a885ad09cd03ee20b80fa8ad3000c00887388acb1c44098452f8cde068a290c66f02c912d62978c4085ff148417f42199a420862213c53509b61a421e4c41d063d0e26247800b001a33544278ccb0792105c091437384fe1e1216bc5d5013d067e1378cde82eb0e2415b4153884e12d2087c5690aca0dcc0ba40c18182054a053c02f033d016e16b845f014e016c087454d834e0a822a5c0230f7d11065e68ac102ae2e0a09dc6eb088204ea2a4cccd06f10e5e14a839683f3021c0fc8547810e07cc2004425867617a46a1874483f3103c206842503f11516147836687030e04064406589d201fc0c080df059e01921b6c4850cd5076e19d81da80cf044c0e9807f030e0664176836d00cd150609d8d0f0b3114fe2358d0f0275076e26681da892f0ee40b1442d899a0cec24181db0d56172c332875b0b110eee207840d028d0e5e18285730ba616aa1aec35d0036004c54b435d95d6005c53b4331877604c211bc39701e2125c1ae4009885a180c1a8859106e210b422b85170f16)) (q (ReplayFast.packedGroup 6 0xf6c35484c506aa16b42d4865c82a3156c2ae4145861e1a84185405b810610d4159805b00d5050620b84c7025218c2080c54307ca040434a8072827b12343d5405b8062038402d8226823f068c1bf819a814f136c0418535086617ca051c76b0435017e60b80a30ade029c09e805f023e166c2488141028a2c8430f8415037a1b842da8704828b16c439a84211641050660a811f80be15bc05382f9028a0504016860709762f6460f811f087905062b78140828b15bc2d88141814e2f641af86b10d36113c60f405f8ade04f405382f900be2ff41f5859b0ade2c8421084fd090a18b40a2821f0cfe2e72051c56f0145026e24787270b021e5202fc13d014e028c17c8c1500be2f645fe818f0b62022404d841702d60a3c5ce80751641017e5fe8037022603cc044816b01360c3c2ca842b08e6017c089803702d60c3c2ca85f9065e050209ec0a701460be4019845b0b3630543818105025f16c41af411f860a123c0e18482814f028c0538213023e04f40978c14827b0d2c29284b70429047e05182f90066023c15f802506960454290824c814f028c17c8bfd007204f460f803d182a132431d403d814e00e408a816b0f6a14940b9829f007a079c0c282570985029e042834b022a0c3c1c58473054e0562051cc17180e029c0a880a3183e061c5fe859b052a047c2108536830f307c17c8bfd052a047c0c3801108b216c40168c1517b21efc26684250975061e0248bd8823f2c5c58e84cd023d029e0518151014e2ff4097cc1f09922c84210863f087a0c7a053cc0702a2028c0218c1f17fa305408a82f9014e116427185b0814f029c12e8c1c814f0a5417c835f04121ac4164847f0c6211a401b85bd05fe226a051c15105f2028c0538c070b3600cc60f8bfd0e5a0f82053c0a302a2301c17c80a704b2061c12e8bdf087a1c2a053c2f904b2061c05381870226094c0e5870d025d094e0c381cb025e10bc18887968397131c1d48490830f183c615412f8b36072c61440a7972a1d845d340a3980e028c17c8033011e00440a880a7025e061c3b18c1c830f13243ca8c02825f301433e8c38814f2e7417c81510066028c5fe83eb011e004408a8295025e074c03f8033030e066414283ae81470be40a880a7169a30445fd8c0901462e6c607842f091e0c1409d879a814f0be40a880a704a6096412e860f18510976247839684b3183c5ff425385f2094c3078ba084a70be40a88c15014710bc05140a78066023c0088c2b180a10bc14a80a31752097461c40a3822a028c053415185f213e41f5855502a21244603803904b2166c3818d2904a61c5c61c42538816123c24a8b2682a30454295815118222c7c6078b9b0842123c0b44151983a04542958253091e307c1de8151066a0bec17685fd03ca17ea129cb1b17520a5c129455589f2170c60383eb0922166c17c8259183a102c60f45038ad233b2205c33b0d0d09662cd825902262ea419d83bd0815096612c8ba9174e0cec1de425980721c0c6948503061e0e2c239828f0aaa09642cf82548b8713e417c8039011e004433585f10072023c00887450072023c00885c28cd705d45ce45f18e8a30e22e1c48f16b2163c2388c3682eb00e4047811506160c3c0e9817508e513e627c85f10b862c8c6158c090b36124414b833b0eba30a22e1c5f109f2170c60384bb1642307c5ec8297099a10922e1c2f909f214ac01c85c30c0f004439145f189f2305408a82f9007206ac008852b0b873074318848f0592163a295c30f071617ec30381e505d913e617c860f1829070e37c81c2888f132408fc33b07c219a42238d0702f6113c08f870a896f0b2c15e864703ca0612256c335062d117e08a81aa88b700cc21783a9050a1b7a1e6c41700c50ebe27c84d68623182401242f9815a304a0c0c5f103010b3e67a80548553070414184110442116c05b41af86d2022418881af079902b60568c18823b0c1402540ad815a305c25d848d022604545ec84ad182a047459084230d721a3c6828483183d047660f845f023a0aa2056cc17015a0b3c60a40ad982e117c60f80ad173a0aa408e8b21084604a42668bd90f3a12da154c45f01122ff460e83050c820a6e37582f8823b0aa408e8c1d049a105c6998bd8815b117c60f80ad1642108c1d78bfd053612da1d7cc1f006a03cc25b8011051e09341d740ad88be022466e8011015a0ebe60f8c1717b213343b340ad811233741a5852503a6066412b80ad0ce10e8e009831e86cb02241d183af057a0d92291c41d0e6912b620e84fc88bf306401d8c07022a305c60f845f183a1de45ec445d8022335c1ae438f8b9a133c256437789260b1a050c33b0142170a0dcc08319b500ee60c8c17037200ec6038b9d06ee30543b98c1e86ef2e74246852b091a00ac1bb8011000a17ba1bbc60103562c841bb8bd88373305c0dc82cf883a117c0b48c1e8373305460381b9007501660e980588373117c0b08bfd059e1d3c0dc8bd91a4e1b8a0dcc0870bdd058618786a080b300a43e1866b02c20164291849882eb017c3e1403b9832301c01d841d08be16c40dc403b82ea117460a8c17173a2f64246803b17fa1b8c3ac8c1e8077305c1c7803a88bb305416786b3182d013e242845d02aa013c11687ba8d67020c017800f00220d7c35946e387c2307a359c08308be1b020bacc1502ea) (q (ReplayFast.packedGroup 6 0x187408840bd819a0d1205dc33b028e0ef41528afa811b31f46438c9506fa326a02dc05b06e901665dd8bbf0bca2f0a027c0ad1841003e0bf800f0b0a013c644804f0cde017a027c00f0b0a013c30780590b3602345af80310176132c5ba833b08f21c0c13784a51a5205f42f481bb051e0e2c05e83bd168a2b7c24780770dd213f205ec63903d502ee5c28b81170e1734266825108160a3c1c58b40811b003c30780590b36013c04680bb00621a9205dc54f18bd023600e859b006216143b6801d190e13340468bbb0f2a3212046c33b099a0e2c14785e90cce153c2288cb3062e32c202cc00f009e0164018808f0022185c17840598c1e1a0a027c00f0b0a00c402f8c0d186a2d543078c270992013c2cd833b0e061294684850315dd013e2c28c33006205d40478ba500220482007c00f18ea013c0078c4c809f003c080804f00b20acc31a808d0b361dbc18780bb16fa2dfc5bb8b3f091e03fa05dc635061a0c3c2cd82fb0566153c656815501762ee407f848f18f502ee6508bc71606178c1fd8aba811b0164080800f009e023405e854f195600c415980bb091e05a420b84dd055a162205dc635061e2f2a02cc101001e013c01880bb00b2166c3b7833b01c22de45be840b0eba2cfc147830f0455038600e80e1061e050463d840b1771038619d8c7b18ee00c43c2875c80b302ec080800f009e0164070854f16f5038600e80bd0a9e1dfc0908caa817b153c64f40bb801e013c046c54f1959013e6118b5105f20acc31a82fb061e2e7c2f183671531003e027800f0cb2302a007c101001e013c2cd808d18fe061c05e80e1099e1a2c07480bb1716055458840e99712055458740e1817a32e465e8b8d083a00740e7816117a502f664784cf017a32dc564841d002e0c7a05ecc89017710741c7408d8202003c0568bdd09222d4c61882b30c6a0cec05d830f061a0fec04640bb815a06f431a408d9a5a2bb2027c00f0202013c046859b01761b9462780bd18ad02ee080800f009e166c04680bb030e02f45548c6d002e148a05ec4cb09160c6c20e80c316c902ee6308c6317ce1a8c3a8404f8202003c0df808d009e0acc2cd83670c6a0c3c276830d05f60acc01884a1017a132c24f822d05f6038407480ff091a0f4400e8155017601dc57340ff89fa076c20b85cb0b1103a65678b9303462f5a070c4cb05f615bc245831b02f2139444e8809082e106c35486ab06aa19942d585a90a9e172c2f08385095e0c842c384d105b21bbc37d834f131a06a425e82c1013902f605e8733091a2f3a05ec6a301c213343d9851a809f0404007808d009e02f42cd84cb01d2326c07f8b8f02aa1a2c58940ff883a151429b40e989160c6c272841d0d56199464a85450bd102f65f3843f190e133419d853b1901013e074859b017a084c07f804f0a9e2b32027c4cb002e1cd40f885b902c610741e183a1009e2f5207fc4cb09160c6c272841d0d560bf433287010a9e03fc19d81db0bd202742e0817b0b9e09b413484f3053903fe0618b9081d32f9c3518c850ea203865628b870a1e32d2046c00f020202b424882b30c6a0c3c1b385b10f6617ac5d3400f801e03a433d819b0202016433786e501c2023462740e981d218d417d82b3006201fc2d8800f02020c2c07f8c6901a62ec207fc635061a0bec01882b309da01fc09d814502ce132409e81bb09ba03741a680ff0395059e24682fb16ce2aac2a08c70828b123417d8b61154a150462f413b86162eb2074c0310b62003c080830b093e03a462d8c6918ca2d8c6358aa71762124c2e6813b0f160a1a074c0e101d20236306808d18dd03a6070848d18ba31846318b61154a173409d815705f600c4250822b101a0ac418140e1975e2ed45db85e51765034e24981cf0ae21c9a007c187001d02ee18f80c3082e0f0c24580e1151e03a4026400f8336003c337405980fe00c4185830f00b2023a007c19b0202051424f8031047a051403f800f06ce0904350828f05f60c1c0e4816708b2094c31887b309920b5404d8b14801f05142d8800f0c6212343d981f10952132466a8d051992194c5c88471197d003e018807f0b62051411e81c3051e0ac45dd82d5044e0bec114823f001e04c4012834303620bb40d0819906d6076406980bb09ea135a113c48d09422bdc0e587d30a9e11020e5c3070392072c09841c38456089c2d182fb03920c3419281c30a36072e0d881a10332131c0dd813c8387072c12b828f0386123416a82591615095e11585a30392146c246825684b32c1c53c813b15b5095e04d873284a70b5457b416781fa007c0b341cb958a2f445c38157091a149a0e1c2d515c906f65a982fb15360c3c5d18529092613c20d1c48d0a7d066e056818785660e4c31a415584de15320a3caff193609bc04e4141979232a46538bf7023f13343ca410186ea016c080811e81230cec048410186ea016c056866f020205041ba805b015a153c0e08609098e105c68b8c9682830dd402d80ad0cde0dd40128367051e016c05684370273153c1788c9717da1d7c62a4137834e09bc26682a082030dd402d8101023f15d417c410182020dd402d866f015904060a2849f020218240a081c082030dd402d80ad028a11fc11e8083004a0904350810105f60c1c318848d0d82121c09c81370376055408f84c709aa134c180846b028e) (ReplayFast.packedGroup 6 0x9ac1cf8233067206a20bfc35f0d62027c196846d08de106c20c837a82fb323c1e58c9a82f70b5c028406583a600cc1ea843900c905e60c884390b22115a0bbc5ff0da619a432f829506f234042e68209035a08c411982710aee0ce4214417587ae151c0f9840f046d05ae043816b0801059e0438167080905ae206818082cf13543304161849205320acc347068102762c8836f0406071404e860a82870a2c0a180e482ab0c8c31741438b220dba068c1430572152c30480d1047100a601481aa829b1f041ac82748133083c04c8210828f31fc0048c88828b197c2d7414381f2182411c8445038100fe14a841d007d0506189846a827f348c6948718809b0f6c026413d81d60a4c37e8421073104ee14785608273071419840738abe0ccc039412f81023392094c0e1067a0de2090c6fd19ce03862648cc08133099c0a6404d8026013202ac543073500ae02a8c1e801f003c015403d964200f460b406f8a161ac4379403d807a01bc60940958b22174a037c06f183e0b2404f859d0d62105c1af84a30b6101be60a803d012a304a01ec03d005602b40678c1d015a164460b81211a4634a45fe8c0705261dec12a8d2f0976167a01ec06f011202b401e828f013202741168c1d015a00ac60b81211a46085c5fe409d8862164413a87c1097e0c9c1dd8749096102660ef86610a2e0d42037cc170132307201ec603038e10c41c6833e805700f460b803d164200f460e803d005601bc04ccc1f0a123052037c02b01c200f460f8c15182613242c185b10c4900ae01e8129005601bc0b08b9c80df2a5c60d850f169d00ae094848b01c20274015809900de045404381170d8211641af406f807a301c5ec806f183d0276094848b007a027409c8087025e1b0209ccc070272177c0378bd882731e545ec84cd183d027607082ab013a1ed410a87af044a08fc0bb4129807a03840048c1281c300f408040bd88260f5c0a1409d85560b9c10a4075849a13840f381de807b19bc01e856480df0cec05e403d807a01bc32e82f10a121a0a037c66f0ca200f40378075003a10f400886bb08b22dd4015807d0252117c320867b0d9e19a4100809c80eb01bc01e801d00221aec21e8b6f16ea00ac211845f1a661b3a037c03d00de07c41aa8cd50a9e038464b406f807a01d41b386a1051e0c3c09c8b6f16ea2dcc0378b3c82731a8418783130272021c09d4075807a01d45b78b7516e6108c699848b058e2d2c3c8828f16be0d2c10a4075807a01d409c808705760c4c09dc6770d02324a09cc1390a9e122c64b41398d02030c64a84cd17d501d6044807501d101be2118376807b00f400e806f16d102f624784fa80df00f435d80bd00dd00f63288575007a19ba067c0cf072500f601e82f10c2e0024341403d807a15d203ac0890f6a044c01a830f035e0da409d8228807b00f433782f10c2e1a0a01ec66f007a01d401c86550c6210dc1c5830f06d20f5c14b838703ee04e40fc821e80eb19742a78655086e15b43ca871315f900f601c87b5011200f40b58173051e04f420b863103e201d40c68beb17e206b45f7413d82260c3c1b48473027714b40ac4137983a04ce699848b082e10b2095c48d0905032e14c80ca82530d8c1d541218d261bb4070411181d618641fa410b898e1eca076c6090cea0702074c3130bdd038624584c10c361722066c423052e12742bf40c7811219da04bc4c7000218540f88d1d01d6018c06383ed0376025c0d2819c8133022404c40bd8902090435083e3031e03b409f80730aba192c085404d81d6013204ac00902010236075806304aa031c13581cc80b7017c5aa405980362b8a02ac01b1601013e26780bc8093033402d400f82fe0164628804f001e01642c280bb00aa04542cd8115037e1b440898031191e31fc3658b6d0f6e0cec0aa8af907de12840248ab1051e055c2fe82e50fc5015637b804e8093323c0248be8809f003c046805918a20164027800f022a03842cd8c750da2015465c8caf1712133c1af861301d21a7c33484770e2a0bf404a40558da2323c1af869f00a903860078059009e038463a86d1022a044c5f4833b177a17fc33482a5191a12cc57c405580aa31fa070c059191d02ee02f8c2c812b101c07f405980b204ac02c85850062038404a81010b3602ec62786a516bd02ee0078059012a1614070859b0f6e00c4089811102020484094870307de34a405d41299902321420586f0824316c43128c850f2a1bc2088c5850202326c5e28b75003a1e52080c05f1831038608a800e812b1bdc02cc00f012a04543db811300b2304c5b48bb9016700743ca8c7a80b3003c04a8059011b0ba431a4059822a1edc08982f90b360234189805909061aa43d980c319aa110c21e85b316dd02560bf800f019a0be408a8113012a02cc6268c7717722f9419d84cd0d0e31ea059c0cd020204540898007001a038426681c10c121044059841701fa04a4189871b0d89040608a845902022fac57d8c53026e2dba080c11302021334088833b0a761ecc5e141118f661182080c00d0f1e1b1a04ac115022600c462c8c7d16ea2f145f8801d040e105c04a86091601025600e8477076a003413781a705aa19cc04a40ff800e003419d809d0b4205ea070c0e10d8d03ee2278133013903860e080fb0c11033601882b30c6a046c21a87cb0326)))) (q (q (ReplayFast.packedGroup 6 0x844116826707720fdc1af81830d621b1c5a583fd0dae2fb204ec051008e083c108822d04ce026404e83f716dd02761fb808a813301441088267077217fc2ee8669066a09542ea82ec80a301441dc8099013902be5b48b730f062c6204ec65716dd026602380510772195c045cab3192231dc2878c9280a30bd42c8814d04060dba023c041008e0144038802307d6051c1db865680a3011c0688040808f323c0288047035606a45f440518082011c01081150c0206ac02b8b30808f01040458b6d191e011c1f5805117d21c2c0a34051808e2ac40288af881172db46478c75008e010410980af011601041098115010e2ac457c8c8d0b760f7404e8b310b4e03ac04c8003013e322421183810c79026608a81d901320bdc09c834903aa14ba045c0470082084c04580af9562289c5158af917d2323419d81771a5a082464484c70236169a045c041042604540438ab108fe2be464685bb177a022c001809d1662169c075809f1912010c066873d04ce0efc084409f80d2033c0a78315029102760b58055082e322414a82c7035a121436a81d11a46056a045c04115f211fc10981d903722cc42d3809901d60bdc04e813900860e9c083873c80a332345158a27042605dc644819302ce2cc42d383cc808f068c00c8a7a8083010462c8c4f18a2132462a804716be31440b7824900de2a8a023cb5f189e31540cd86b102da0d7a020c08b00a2011c020847f19062dac238802300e2076455780150aa22cbc67681cb00ee1bc40df87b71ac60322045c051008e01040458b750992008c0a18b6f027e1bf434f850704e633b458c408b8046022c64c84c9013e17fc0b186fd090a154464881911669027e045801500e22ad2045c08b039a008c07a408b811601c438e408b802a008c0cd8d070dfa01c40574051808e01c40288b6b0082320c2388af7003228946438a21008e2abc0d38be7022a163c2428c850b7e05dc5dd8c81006e064403480cf029d0146023804101162dd43908ad900a201c4541405189920fe41d185ff0d3e105c3348051080e15a42fa86fd16dd022e0458afd193206c404f8021005a154459a81cb17da1cbc2528702813f32642648afd146228cc0d881fb156a125c0c384851922064459a85690aa1022e39081cd1602022c0388ab8811711c403784a70bfe1edc66586690b1e022c0e78b36811712141fc86d5006606441ec818f082e0a542bd821b0b4a326a023c041008e022c5b58771155e00540b7822d0286175c640408b81162da45ba8023028604845b7408b8116032c63c8a331462326404f846f08da0444196835f0836106434f8383051a0142088c0150ee22ad204fc59d013e17b420b841f0d56005459a86650d322ad46778051051e101c35a40cb819631f4264806f0ee22ab2065c4710046032c2f680f58bfe1bf40a18c948197005406587710e39032e238859d083a1dc4057c1431565011e020804718e62bdc5b58c830eb63212023c04716d22dd426480af0f662cf40658021018a099c0c1803f16962dbc27483291631032e5ba84c916d22b6454180cb163200bc5ba84c907920c7c5b784170385032e149841f022102be00883b903b209240628267007e05345b7404783f6011c63c81b1146628c40bf8c98808f02bc0088046815f11c40ec80af0f0e031417780cb0aa217b463e8b01166e0d7c1b0858f0d622fc424684e90231032e13381af0db20064264859d038a00fc20b860b15f502be1dc8047839a31f4580875b1935010602380af008103260ab8806815f008c03883b70bfe1bf40a18c8880cb045408b404198fe2be45b6804700e22ac40528c8f042601040328b310b4e03ac0658c8908420324646831d0da602ba065c0471662000c0d583df09fe099c3644065956228ac5138af9035601946448177191901060388ab1042607640e58b31027a02646448591029a01041b740a583ce323a023c0a518fe011c5b6404f85ea0912023cc750ee2008c0ec8c8f076e05bc072822d04860bbc17b8131008e2fa432b8477009e3222023c079022a0d240238b310652065464480cb0cb5011e03c8ab103ae05940cc81a50366011c26b8bbd0a66144c07a40a598fe323c5b680a5004207640d580c504ce1adc0b08c88814b076c0018ab118ea2be40de8bbd014a07ac0f340a595f231d41098b31072a169c0758329025a32240528043045a033439d826708a60dbc10541eb98ea32340f58c89052a10741628515058d07ae03481c3029610ec16e849883b72be40ed81e797d21edc39841db956231d457c81bd177a13a4598813d065232220ecc2f5048e083a0dec5bb1919069e0d381bc839f0a4c2ab8096839b11c42f641cb8066023a0e4c4710b1a1b5a060c4170181013e19d86650d321c0402741c3822603061a88661055a147429980c0837b2c145868b0914f22b6c266806e83770b441ad41a9867606a203bc07719b906c657e801916e106be57a801916d106ae5b6801915f105b636d8af2805305b43948bc3005232120d4c4090bb9069e19d8752834700540098adc833b13bc64b4055886a01ac08d80550301066e26486f2832710d408d875706a2145c1b8411987ba027c5e240698c221e04034827480cb000c002843907aa064403281190c9d063e64a8745190105fe1ce817e830f17fc334865f052a34041bc820904e2) (q (ReplayFast.packedGroup 6 0x31d436886cb00ae3232022c02b022600ec08a800b001a1edc022804b18fa286c5b48be5177231cc19d801d088e024c35687350bda058c0508209089211bc236829105e5012e08a8001009601541af86b10226050202ac1130002110c38283890879012e36386cf0f6501163db8c8f18fe2db436880a517d2024c2ff847715f2101c33482fd01fd010608d810b0e5100ee0158001022a0be46098c1717b204dc60f402b807600ac2ba403f899205540ff879480570004015866f007e01043458045005e117430280ed19250116189804b052a01540228a8b04ba2ae202acab7008b182411780448097324c5df8ab3060a182411782188083020c02081b90022181404180410372004433b8c928083010400d87250082006c05f8605066a324c02a83050135010657f8b0115f60974571403f84c200fc073828f0a9e0b5457e403f8236131c33783130a9e2bf400d816280571a0c337802b0096019c01f80411926325424584c90d5d00fe01f8c9b192a2c04245826f1a020f3c664403f8992016457f8c9304de00fa033c06700020bc2033c68b0992000422c85eb0002132422c8aff04de060c5f781d316e6019c1b680c2809719bc0258069193632542ed8ab880d31324034822f0252324c24586ae80d32adc2f28ab280b3122c26485e50d5d012e015866f00020bc4000804b099217ac2648059090a01a435f8bee80d301a40a5405981862dca025c02f08b900ae337804b0d16009c189802b00b22f1426480c31679016610381f10f66105c4278ccb0f6e132403f8123193500ae000802b003601640358afe8097000403e86310f66012c2648305193501f6000801708f61bfc55b81ff02a9012e24681f10f66012c2648ab880cf0bec09d83928077093c000803b00fa09840008c171826307460f8001182a122c345806680fb000460e8c13182e093c01d807d086a307c099816717b101f60008c15182e304c60e848b183e13240b1800108b101ae00084c908b21e52033c4c90b62058a02bc3050bfe05140694055992a2fac0488afa807700ec6094051886a19e2020c41d052a0104331869704aa062c1f840478102336a020cccb19aa0f142cb8216800b07840024001800209fc02080890f5e0d4c13d80470416091c0c4404785ea06ec1b7404180021934000827f005202a4023805100aa1edc1dc847709521a64682804107e6101c2ec805708c62dbc3468b1880af2cd43468c9080ab011c028800104fe00a43db8a93169601bc5f64051800209fc01480a9036e07bc5f487b707722be45988c7f16da03dc5de868d063e03046444047800209fc1b9851f05ea091c1054041955e2dac0378c8280530d2c32240158696045404281a08003010400081e100020104002c02305720052000c00116be01040008047000a11fc15a8051005201c46264029800a0004014405182da2d7c028821315e631546268aa30c1e010c595839101d6018c037873d082e131c26c83fe80a331542868c56802b034411c816f051633b400a4047808203e4023402998aa00a4579404780020014020800918aa31345798b5f00531d6c62b400598a200060208001057201040028001004633b403e8205047205bc1458015877e0432002c04101a2000600080710002011c0208015000a00a40108b6f0dfa34c405740298042009c300808f16d21bd45a58b7516de04ac68386fc802b000401080150db2001406440158002011c0208005002a008401481af0aa22cb2014c02100a20314133802107d6015c2a981b10032198c334847115f63354683844f016a1e0c0148ae880a31c242ff86fd1676143459c40158042180429c801906be17fc35886fd18ee171436b8c90800b0004010824903b20532000c047008200040028b750c1e005414a83b906be17fc23b82090daa197c33482990bce0ce419b833b06f2086c18c8295131e2b645418b1916e60974046401580122dba002c0410002011c002800900a2000c307801506be1ac41098c9916022ae459b83910b3214140314051800a0054020800100120322002c00500060ee423f8047008200041af85ff0d621b5432f86690c1e014414a83791a020824116826704160dbc2c585770b9a16f43798c9680a3002417f821300862acc6488b33072201bc2388d2f0b7a226a002c3b9008200042ff80090dfa15443078b32800300045ba800100a2000c0028011008e010402a8b6900d6084c5b9845516de1d7c2458b4b0f22028c1638b1905f6105c0e980670f96037c0c0834902060ada02ac047000201440208b69000e000c008805500d72dcc5418b3d062604740f8400180a20044023800106be1ac464c8c7d08e205f2000c06b008e0144002801100820264002801101160d7c2ff82950cbe19a412a83790436099c11682fb04160bbc0008471033a31e2000c007000600441af80010d6218a42338125090a088a04cc35f0d621b5404c84c7080a105c074808b0eea31ea035c04700a2001c00180050022010404e8055813e015408d806b01ce13d41d880a6813b0d7c2ff86b10cbe0264263811b01d231ec596877b17710266379814118f10146020805101320ee408981b9013902661dc80510192011c1dc805106be010404c800d18fa0c4c36040c98bfe1bf464a409d8aa22cda00ac019002a29fa028c0470082027408a8051041e) (ReplayFast.packedGroup 6 0x31fc55880810002009c0498af9182e323463a8c8f00362db402b8bbd00c2137c1318c8905020b3c338859a80c3000419a834b0b361edc696405f89be0abc30181c7087609f2028c0010042014402dc6831829014602d805d00020bc42458001099205742f2841700a211ac1ed86a906aa139c21b80ac80bb00042ba8c1280b7000432e8c1c8093014c00740218042010404740218092027c010800f0131012602d8a9f155a2ac40078049012e00b4559801105f617fc14d8ab880b7016c55b809f18920084007405b803e315c020c041000d011e144820a805f11dc17d8665003900b601887768057071411a820c803b01b42758632802b00c404e400d80620acc2e340078032000400380470079001e00e8065075a0064307821300560224003840303be140420b80150002153c337857505e2325c6998bec800f0074006824d000e1b7c0f68519010601d2003c019001a09342558215066a131c00e8065075a0e94307821300560004219849900c2001c012815f00b6028a006c019042600ac00e860f005a131c0328001001a017431380d90656026c02f8024801b007403283ad074a0064109802b066a0d2c006806100b600ba030c54f00320004337843705e218c43438c9680bb0d4c2b183ad074a15741698558805b01941d6808900320004016821500ba009404d807f00c603641f480a50a661b7a02ec05d0e5613541f3874680bb020c02e80270a9e08542638089001a037c20b8c9718f2345c645402d80ca0eb41d28089069600b425583e9004e020c02e806100d614c4207866d00f6096c06e82db00b6078a035c4ab09b6054c35e402d8a7a109a00ec037003a00b4034c54f0aea19bc0638c9680b70c240348131043a0b2c02d402d8032084c1b2802d0f5e0d4c1a382bd05a2016e2b3807a805b0064109836500b601a413c8001086e00b42a7856505862ad2016c019042600ac016817306ae0f8c02fc24b00e5016e13c80190002084c12d82bd0c8e079402f405983ca0af2023c60f05f100be00c8001000e00bc02c815f004900de00c800100b6153c5b84019803201ac007801998862d7401b8047188e006425a8134808f2bc436180a917f9001e0038046814b001c29740a3800e1f12050c007025d027e0038600813b001c2db409b800e03ca04bc00706e9024e003868a8107001c0774059800e052201bc03700b2310a03fc40d0b26043c348407b85c602240b88262806f00dc02cc06b001d00de01b86c300b100de044824f006e30fc16680110125016601e804100b101d6041862680c700bc03f405f800e0bb201dc013012d00de6218c3b00be002401b84c70752131c62584cd17c600a4126807509c20b2c01d40378ad6312c0038637165202641e38a9f0dba2bc40048c45188631243ca8bab006e05cc20b806306be0a3c38384ad0429017e03d8bab00be12d438f8c4101e2310a02fc00700f62eac01b8c411876310c310871100bd01ee0038c3b013601ec10284b50e220284621409b98862d7438f84b5026a311a02fc4b50e71011601e85d10201003606d83b103bd002e11087550c1215f401540078016001c2a78464801702740224007801607bc04d800d000e310a006c007001a02ec003866e801b001c005800d00be0bac01e8265051e1b442ff865f0ae61a2204ec1ef00150116022800a800f027464b80070002027464c86cd022a047c5f6409d800e0004005854f008b011408040078136002c003800d188e153c1668bfc808b017c01e400b8016001c04e808f013e04545f1809918760b843d48045189502863ca8c48813f026c0478c42813b07d4007409b85be003a047c01f0002023c60340998d862ff2049c0c7189102462a78c47011f007c32a408d8eb62d72045caad16d211f463a408381561eba03fc0d7032e0852035c3b300d609dc0ac407d841e0844144823480d709dc035825f0c56113203bc283017901ae155825e80d3022410a85f703b9019e59480eb15e10196032851f050206d410a40658f5e07a41a9405f85d6137a02cc05f180101560e280c480a31df4311404b8002301a022c26701f5010615784df01c610d408d80e7004e126a01dc1d5057900ae11084b90822070430484f7016e0aa407e80d4803f010401d802b008201140258055005a019400f80590c1e014202cc001003a1b3c5ba8b6f07c207fc2a4405580b21aec02a40598c1e1aec019817900a318140c7404b8082012c028801b00ab07f4328405195a21a14028404b80020bc40158041008a012c2408485094610bc20b870f00aa00ac02080450096153c57e84a3082e0f8c13782951a02198c0c685790b161574116844a80ab05a4640404b80020d74025854f00a20154117819f166901560fe8a8080a307f4568404b80020d74028822f00aa0164137844b192a060c0258bea80b300041ae860515f501562a7843915fa1d3416a40518066000455c8a7704de183c55784791526012e01281ca808b19bc020401f803e00b403280770f190106020800102010106000803d02f200ae0158001007a00ee01d80010ac900ee34281fc805700ec015811502260114025804118fa2da45f28bb9099a02ca020c113022a003402080e9000200742d884590e0a2dd4028812b06761cdc5b74041822a000436786c70016003402b860500822faa025c00b001a))) (q (ReplayFast.packedGroup 5 0x2a7a004c00b000200246208c43002a1aac0278699189612d41fa841700e20154305801301c2311200ac001188e00246208c4316ba066c625400b801200045ae8a9f1882310c62587650002066c62340098016001c0008c4318920054009800900e2183c62280430722312c54f80670b9a1d7c5f1808702ea01fc5d58109091e1d0c3b4873e802b00046248c4715e202346214011801a003c5fe400d803e001a005c24f000f005400c800b000e1744008800d000200f4004854f0d062f0464c803f192d004600680150032000400580070ba200f4004854f0d06326404a80770992105c3248afc801b005400c80010016001c2e8866f0079001e00a80190002001c3378c16800f005400380150032000402d8015006e0064000800b008a003405080110066005c00d854f0162326200dc0150032000400580a1057e009200bc00b002a006400086a50b35003600a8019000200f43418017002a0064000803d0a9e2ad400a800d0016005400c8001020a166a00bc0150032000400b859b0036005400c80010d0600f200dc0150032000401e854f06960afc1268afd192e194421b82f1051e00ec31f4017802a0064000803d002e1ee40138163090a006a013c0150032000401e869d165d006e00a8019000200f42a7822f002e002c39a85ff082e197c10b828f04420f4c57e804d0ca1003600c80010426009c014824d05960162005c00b002a0064000800d007a004c328866f0a9e0bc42848c968017005400c8001001a00f4109854f0d06002c57e801b00d100360068013005a005400c8001005e19bc2a7868305e2017c21b85e5192d00be00a80190002305c60f8c15183613240378b4e805b010400a4027810a006410981850a2200a4321824c804308ec3bb85c70766054410e82f7008d005662880150042012c61d40218092003c62b8aa300422eb45af848f004e000c3bb82fb0a823152013c00f04762d7c0108bad00922a8c0fa820f00720bbc62a81c9002500560fd800f0121004e02e8013001e30fa009c02715ea000461f801500920084556808b002600ba013c0010f1230fa00ecd270039008601a8060802b313402e8018801b003400a8053004e00340288c3f1892024c623871f0a1a2d7200ac00f004e0262006c027001a003c54f400d804e2a7c0288021155a0054006848b047600b427682fb061e1b9a006c00d159500560188ac3083a00b400a8489061e081c547403180622abc02b8061861e1dda02bc0310bca2a4420e83c1040d0146013802100a22b245508abd157e003c018823b005a07d4276830f00222b1c1518a8c80a301246214027803e014462880510042) (q (ReplayFast.packedGroup 2 0x2001c00f03f6000600380110002000c024874b0516001418683b9003900161d9807d05ee00aa001c0030041000600880011886002401180050516039462082ef188e2d743d4800b17c601e4625819b02f61a9c20380c50c5202e438881268017000400487a916ba0014620828b188611d435880c50a16) (ReplayFast.packedGroup 0 0x680030d86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22103 : (runProg 6 (evenMask 217) (s22103,get4 s22103 0) p22103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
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
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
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
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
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
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h74 h89 h98 h116 h118 h121 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have good : Claims4 f s22103 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z5034,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u50 Z902 50),(R Z6444 u123 123),(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R (R Z1920 u97 97) u117 117),Z7497,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,Z3326⟩,⟨⟨(R u65 Z232 65),Z5375,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u118 Z1130 118),(R (R Z6738 u34 34) u98 98),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R (R (R (R Z2187 u74 74) u98 98) u105 105) u122 122),(R (R Z7744 u34 34) u98 98),(R (R (R (R Z2187 u74 74) u98 98) u105 105) u122 122),(R (R (R (R Z2187 u74 74) u98 98) u105 105) u122 122)⟩,Z3615⟩,⟨⟨Z386,Z5868,Z386,Z386⟩,⟨Z1377,(R (R (R Z7000 u34 34) u98 98) u125 125),Z1377,Z1377⟩,(R u112 Z2389 112),Z3869⟩,⟨⟨Z646,(R Z6176 u74 74),Z646,Z646⟩,⟨(R u32 Z1578 32),(R Z7268 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R (R Z2834 u115 115) u117 117),Z4936⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5071,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z970,(R (R Z6537 u34 34) u98 98),Z970,Z970⟩,⟨Z1993,(R Z7532 u105 105),Z1993,Z1993⟩,Z3392⟩,⟨⟨Z282,Z5585,Z282,Z282⟩,⟨Z1177,(R Z6811 u105 105),Z1177,Z1177⟩,⟨(R Z2240 u123 123),(R Z7774 u123 123),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3672⟩,⟨⟨Z478,(R (R Z5992 u34 34) u98 98),Z478,Z478⟩,⟨(R u32 Z1432 32),(R (R Z7085 u34 34) u98 98),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2435 112),Z4762⟩,⟨⟨Z669,Z6240,Z669,Z669⟩,⟨(R u32 Z1642 32),Z7312,(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z3006,Z4956⟩⟩,⟨⟨⟨Z153,Z5186,Z153,Z153⟩,⟨(R u116 Z1025 116),Z6572,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2026,(R (R Z7589 u34 34) u98 98),Z2026,Z2026⟩,Z3445⟩,⟨⟨Z309,Z5740,Z309,Z309⟩,⟨(R u32 Z1203 32),(R Z6860 u122 122),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u112 Z2286 112),Z3761⟩,⟨⟨Z550,Z6066,Z550,Z550⟩,⟨(R u89 Z1497 89),(R Z7180 u74 74),(R u89 Z1497 89),(R u89 Z1497 89)⟩,(R u112 Z2480 112),Z4821⟩,⟨⟨Z737,Z6298,Z737,Z737⟩,⟨(R u96 Z1658 96),(R (R (R Z7359 u34 34) u98 98) u122 122),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z3130 u53 53) u57 57),Z4981⟩⟩,⟨⟨⟨Z182,Z5265,Z182,Z182⟩,⟨(R (R Z1091 u81 81) u117 117),(R (R Z6642 u105 105) u122 122),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u112 Z2074 112),(R Z7665 u123 123),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3506⟩,⟨⟨Z349,Z5828,Z349,Z349⟩,⟨(R u89 Z1286 89),(R (R Z6915 u74 74) u123 123),(R u89 Z1286 89),(R u89 Z1286 89)⟩,(R (R Z2347 u105 105) u125 125),Z3831⟩,⟨⟨Z600,(R (R Z6132 u34 34) u98 98),Z600,Z600⟩,⟨(R u32 Z1535 32),(R Z7230 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u116 (R Z2680 u114 114) 116),Z4913⟩,⟨⟨Z772,Z6370,Z772,Z772⟩,⟨(R u116 Z1852 116),(R Z7410 u125 125),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u48 (R u32 Z3274 32) 48),Z5006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5042,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z930 u81 81),(R (R Z6456 u34 34) u98 98),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1946 u34 34),Z7504,(R Z1946 u34 34),(R Z1946 u34 34)⟩,Z3333⟩,⟨⟨(R u65 Z239 65),Z5391,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u118 Z1139 118),(R (R Z6763 u74 74) u125 125),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2202,(R (R (R Z7750 u34 34) u98 98) u105 105),Z2202,Z2202⟩,Z3620⟩,⟨⟨Z401,(R Z5943 u122 122),Z401,Z401⟩,⟨(R u89 Z1389 89),(R Z7013 u122 122),(R u89 Z1389 89),(R u89 Z1389 89)⟩,(R u48 Z2404 48),Z3873⟩,⟨⟨Z651,(R Z6184 u74 74),Z651,Z651⟩,⟨(R u96 Z1600 96),(R (R Z7274 u74 74) u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R (R Z2839 u115 115) u117 117),Z4941⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5106,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z986 u81 81) u115 115),(R (R (R Z6542 u34 34) u98 98) u105 105),(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z2009,(R Z7544 u123 123),Z2009,Z2009⟩,Z3412⟩,⟨⟨Z288,Z5671,Z288,Z288⟩,⟨Z1186,(R Z6827 u123 123),Z1186,Z1186⟩,⟨(R u48 Z2248 48),(R Z7793 u125 125),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3699⟩,⟨⟨Z512,(R Z6020 u122 122),Z512,Z512⟩,⟨(R u96 Z1446 96),(R (R Z7097 u34 34) u98 98),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2462 48),Z4778⟩,⟨⟨Z692,(R (R Z6254 u34 34) u98 98),Z692,Z692⟩,⟨(R u96 Z1646 96),(R Z7319 u125 125),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R Z3023 u51 51) u57 57),Z4967⟩⟩,⟨⟨⟨Z159,Z5194,Z159,Z159⟩,⟨(R u116 Z1031 116),Z6588,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u48 Z2032 48),(R (R (R Z7595 u34 34) u98 98) u123 123),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3451⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5744,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1221 32),(R (R Z6867 u105 105) u123 123),(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2312,Z3778⟩,⟨⟨Z559,(R Z6092 u122 122),Z559,Z559⟩,⟨(R u89 Z1504 89),(R Z7188 u74 74),(R u89 Z1504 89),(R u89 Z1504 89)⟩,(R u112 Z2484 112),Z4854⟩,⟨⟨Z741,(R (R Z6310 u34 34) u98 98),Z741,Z741⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z7366,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R (R Z3207 u122 122) u125 125),Z4991⟩⟩,⟨⟨⟨Z187,Z5277,Z187,Z187⟩,⟨Z1096,(R Z6690 u122 122),Z1096,Z1096⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7671 u105 105) u123 123),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3524⟩,⟨⟨Z353,Z5834,Z353,Z353⟩,⟨(R u121 (R u89 Z1296 89) 121),(R (R Z6936 u34 34) u98 98),(R u121 (R u89 Z1296 89) 121),(R u121 (R u89 Z1296 89) 121)⟩,(R u48 Z2352 48),Z3855⟩,⟨⟨Z616,Z6140,Z616,Z616⟩,⟨(R u96 Z1549 96),(R (R (R Z7248 u34 34) u74 74) u98 98),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u118 (R (R Z2783 u114 114) u117 117) 118),Z4924⟩,⟨⟨Z777,(R (R Z6410 u34 34) u98 98),Z777,Z777⟩,⟨(R Z1866 u98 98),(R (R (R Z7446 u34 34) u98 98) u105 105),(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R u112 (R u96 Z3300 96) 112),Z5013⟩⟩⟩,⟨⟨⟨⟨Z35,Z5053,Z35,Z35⟩,⟨(R (R Z934 u81 81) u114 114),Z6478,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u118 Z1960 118),(R Z7511 u125 125),(R u118 Z1960 118),(R u118 Z1960 118)⟩,Z3341⟩,⟨⟨Z263,Z5425,Z263,Z263⟩,⟨Z1159,(R Z6778 u125 125),Z1159,Z1159⟩,⟨Z2208,(R (R (R Z7763 u34 34) u98 98) u122 122),Z2208,Z2208⟩,Z3649⟩,⟨⟨(R u65 Z443 65),Z5960,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1403,(R (R Z7020 u105 105) u123 123),Z1403,Z1403⟩,(R u48 Z2410 48),Z3877⟩,⟨⟨Z656,(R (R (R Z6194 u34 34) u74 74) u98 98),Z656,Z656⟩,⟨(R u96 Z1604 96),(R (R Z7289 u74 74) u125 125),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u118 (R u116 Z2867 116) 118),Z4945⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5142,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z995,(R (R (R Z6557 u34 34) u98 98) u122 122),Z995,Z995⟩,⟨Z2017,(R (R Z7551 u105 105) u125 125),Z2017,Z2017⟩,Z3427⟩,⟨⟨Z294,Z5704,Z294,Z294⟩,⟨Z1191,(R (R (R Z6841 u34 34) u98 98) u105 105),Z1191,Z1191⟩,⟨(R u112 Z2269 112),(R Z7812 u122 122),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3706⟩,⟨⟨Z531,(R Z6036 u74 74),Z531,Z531⟩,⟨(R u96 Z1457 96),(R (R (R Z7130 u34 34) u98 98) u105 105),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2472 112),Z4805⟩,⟨⟨Z705,Z6264,Z705,Z705⟩,⟨(R u96 Z1650 96),(R Z7336 u105 105),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R Z3077 u52 52),Z4971⟩⟩,⟨⟨⟨Z173,Z5198,Z173,Z173⟩,⟨Z1044,(R Z6600 u125 125),Z1044,Z1044⟩,⟨(R u48 Z2047 48),(R (R (R Z7645 u34 34) u98 98) u105 105),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3456⟩,⟨⟨Z333,Z5752,Z333,Z333⟩,⟨(R u96 Z1236 96),(R (R Z6891 u34 34) u98 98),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2318,Z3823⟩,⟨⟨Z563,Z6108,Z563,Z563⟩,⟨(R u32 Z1520 32),(R Z7206 u74 74),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),Z4877⟩,⟨⟨Z749,Z6336,Z749,Z749⟩,⟨Z1809,(R Z7376 u125 125),Z1809,Z1809⟩,Z3234,Z4995⟩⟩,⟨⟨⟨Z191,Z5304,Z191,Z191⟩,⟨Z1103,(R (R Z6704 u122 122) u123 123),Z1103,Z1103⟩,⟨Z2146,(R (R Z7686 u122 122) u125 125),Z2146,Z2146⟩,Z3531⟩,⟨⟨Z360,Z5854,Z360,Z360⟩,⟨(R Z1328 u25 25),(R (R Z6961 u34 34) u98 98),(R Z1328 u25 25),(R Z1328 u25 25)⟩,(R u48 Z2362 48),Z3859⟩,⟨⟨Z622,Z6156,Z622,Z622⟩,⟨(R u96 Z1559 96),(R (R (R (R Z7254 u34 34) u74 74) u98 98) u122 122),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2795,Z4928⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6418,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z7452 u34 34) u98 98) u125 125),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z3317,Z5017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5059,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z6490 u125 125),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1978,(R (R Z7527 u34 34) u98 98),Z1978,Z1978⟩,Z3384⟩,⟨⟨(R Z270 u5 5),Z5561,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1165,Z6797,Z1165,Z1165⟩,⟨(R (R Z2236 u105 105) u123 123),(R (R (R (R Z7767 u34 34) u98 98) u122 122) u125 125),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3665⟩,⟨⟨Z471,Z5968,Z471,Z471⟩,⟨(R u32 Z1418 32),(R (R (R Z7043 u34 34) u74 74) u98 98),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2431 112),Z4745⟩,⟨⟨Z665,(R (R Z6224 u74 74) u122 122),Z665,Z665⟩,⟨(R u96 Z1608 96),(R Z7305 u123 123),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2959,Z4949⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5147,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1018,(R (R (R Z6564 u34 34) u98 98) u123 123),Z1018,Z1018⟩,⟨Z2022,(R (R Z7566 u123 123) u125 125),Z2022,Z2022⟩,Z3434⟩,⟨⟨Z298,Z5727,Z298,Z298⟩,⟨Z1197,(R (R (R Z6847 u34 34) u98 98) u125 125),Z1197,Z1197⟩,⟨(R u112 Z2279 112),(R (R Z7829 u105 105) u125 125),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3756⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6048,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1481,(R Z7167 u122 122),Z1481,Z1481⟩,(R u112 Z2476 112),Z4817⟩,⟨⟨(R Z723 u74 74),(R Z6284 u122 122),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1654 96),(R (R Z7353 u34 34) u98 98),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z3109,Z4976⟩⟩,⟨⟨⟨Z178,Z5229,Z178,Z178⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z6622 u123 123),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u112 Z2064 112),(R (R (R Z7651 u34 34) u98 98) u125 125),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3500⟩,⟨⟨Z345,Z5823,Z345,Z345⟩,⟨(R u96 Z1245 96),(R (R (R Z6907 u34 34) u74 74) u98 98),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R Z2343 u105 105),Z3827⟩,⟨⟨Z588,Z6118,Z588,Z588⟩,⟨(R u32 Z1531 32),(R (R Z7214 u74 74) u125 125),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u116 (R (R Z2675 u114 114) u115 115) 116),Z4904⟩,⟨⟨Z765,Z6354,Z765,Z765⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R Z7401 u34 34) u98 98),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,(R (R Z3259 u123 123) u125 125),Z5000⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5312,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u118 Z1125 118),Z6723,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R (R (R Z2183 u98 98) u105 105) u122 122),(R (R (R Z7738 u34 34) u98 98) u122 122),(R (R (R Z2183 u98 98) u105 105) u122 122),(R (R (R Z2183 u98 98) u105 105) u122 122)⟩,Z3566⟩,⟨⟨Z378,Z5860,Z378,Z378⟩,⟨(R (R Z1359 u74 74) u122 122),(R (R (R Z6994 u34 34) u98 98) u105 105),(R (R Z1359 u74 74) u122 122),(R (R Z1359 u74 74) u122 122)⟩,(R u112 Z2378 112),Z3863⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z6166 u125 125),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1573 32),(R Z7261 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R (R Z2810 u51 51) u53 53),Z4932⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6434,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1901,(R Z7460 u125 125),Z1901,Z1901⟩,Z3322,Z5029⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5035,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z920,(R Z6446 u125 125),Z920,Z920⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z7499 u123 123),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,Z3327⟩,⟨⟨(R u65 Z233 65),Z5376,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u118 Z1131 118),(R (R (R Z6754 u34 34) u74 74) u98 98),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R (R (R Z2188 u74 74) u98 98) u122 122),(R (R (R Z7745 u34 34) u98 98) u122 122),(R (R (R Z2188 u74 74) u98 98) u122 122),(R (R (R Z2188 u74 74) u98 98) u122 122)⟩,Z3616⟩,⟨⟨Z389,Z5870,Z389,Z389⟩,⟨Z1379,Z7001,Z1379,Z1379⟩,(R u112 Z2390 112),Z3870⟩,⟨⟨Z647,(R Z6178 u74 74),Z647,Z647⟩,⟨(R u32 Z1579 32),(R (R Z7269 u74 74) u122 122),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z2835 u115 115) u117 117),Z4938⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5072,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z979,(R (R Z6538 u34 34) u98 98),Z979,Z979⟩,⟨Z1996,(R Z7537 u123 123),Z1996,Z1996⟩,Z3394⟩,⟨⟨Z284,Z5586,Z284,Z284⟩,⟨Z1180,(R (R Z6819 u34 34) u98 98),Z1180,Z1180⟩,⟨(R (R Z2241 u105 105) u123 123),(R Z7775 u125 125),(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3675⟩,⟨⟨(R Z480 u9 9),Z5994,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R u96 Z1440 96),Z7087,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2436 112),Z4769⟩,⟨⟨Z670,Z6244,Z670,Z670⟩,⟨(R u96 Z1643 96),(R Z7313 u105 105),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z3009,Z4958⟩⟩,⟨⟨⟨Z154,Z5189,Z154,Z154⟩,⟨(R u116 Z1028 116),(R Z6574 u105 105),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z2027,(R (R (R Z7590 u34 34) u98 98) u105 105),Z2027,Z2027⟩,Z3446⟩,⟨⟨Z310,Z5741,Z310,Z310⟩,⟨(R u32 Z1209 32),(R Z6861 u123 123),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u112 Z2287 112),Z3762⟩,⟨⟨Z554,Z6070,Z554,Z554⟩,⟨(R u89 Z1498 89),(R (R Z7181 u74 74) u105 105),(R u89 Z1498 89),(R u89 Z1498 89)⟩,(R u112 Z2481 112),Z4825⟩,⟨⟨Z738,Z6300,Z738,Z738⟩,⟨Z1770,(R (R (R Z7360 u34 34) u98 98) u123 123),Z1770,Z1770⟩,(R (R Z3131 u53 53) u57 57),Z4983⟩⟩,⟨⟨⟨Z183,Z5266,Z183,Z183⟩,⟨(R (R Z1093 u81 81) u117 117),(R (R Z6646 u105 105) u123 123),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u112 Z2076 112),(R Z7666 u125 125),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3519⟩,⟨⟨Z350,Z5829,Z350,Z350⟩,⟨(R u121 (R u89 Z1290 89) 121),(R (R Z6922 u34 34) u98 98),(R u121 (R u89 Z1290 89) 121),(R u121 (R u89 Z1290 89) 121)⟩,Z2348,Z3832⟩,⟨⟨(R Z612 u74 74),Z6134,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1546 96),(R (R Z7231 u74 74) u105 105),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u118 Z2776 118),Z4921⟩,⟨⟨Z773,(R Z6392 u122 122),Z773,Z773⟩,⟨(R u116 Z1854 116),(R (R Z7413 u34 34) u98 98),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u48 (R u32 Z3280 32) 48),Z5007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5044,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z931 u81 81) u114 114),Z6458,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R (R Z1950 u34 34) u54 54),(R Z7505 u105 105),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,Z3335⟩,⟨⟨Z247,Z5414,Z247,Z247⟩,⟨(R u118 Z1140 118),(R (R Z6769 u34 34) u98 98),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2203,(R (R (R (R Z7751 u34 34) u98 98) u105 105) u122 122),Z2203,Z2203⟩,Z3644⟩,⟨⟨Z403,Z5954,Z403,Z403⟩,⟨Z1394,(R Z7014 u123 123),Z1394,Z1394⟩,(R u48 Z2405 48),Z3874⟩,⟨⟨Z652,(R Z6186 u74 74),Z652,Z652⟩,⟨(R u96 Z1601 96),(R (R (R Z7276 u74 74) u105 105) u123 123),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2840,Z4942⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5107,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z988 u81 81) u115 115),(R (R (R Z6543 u34 34) u98 98) u105 105),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z2014,(R Z7545 u125 125),Z2014,Z2014⟩,Z3417⟩,⟨⟨Z289,Z5692,Z289,Z289⟩,⟨Z1187,(R Z6828 u125 125),Z1187,Z1187⟩,⟨(R u48 Z2254 48),(R (R Z7794 u122 122) u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3701⟩,⟨⟨Z518,Z6030,Z518,Z518⟩,⟨(R u96 Z1450 96),(R (R Z7108 u34 34) u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2463 48),Z4779⟩,⟨⟨Z693,Z6258,Z693,Z693⟩,⟨(R u96 Z1647 96),(R (R Z7322 u34 34) u98 98),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R (R Z3025 u51 51) u57 57),Z4968⟩⟩,⟨⟨⟨Z161,Z5195,Z161,Z161⟩,⟨(R u116 Z1035 116),(R Z6592 u122 122),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u48 Z2038 48),(R (R (R Z7596 u34 34) u98 98) u125 125),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3452⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5745,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1229 96),(R Z6879 u123 123),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2313,Z3783⟩,⟨⟨Z560,(R Z6102 u74 74),Z560,Z560⟩,⟨(R u89 Z1509 89),(R (R (R Z7192 u34 34) u74 74) u98 98),(R u89 Z1509 89),(R u89 Z1509 89)⟩,(R u112 Z2485 112),Z4860⟩,⟨⟨Z742,Z6316,Z742,Z742⟩,⟨Z1796,(R Z7367 u122 122),Z1796,Z1796⟩,Z3211,Z4992⟩⟩,⟨⟨⟨Z188,Z5287,Z188,Z188⟩,⟨Z1098,(R Z6696 u123 123),Z1098,Z1098⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z7672 u105 105) u125 125),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3525⟩,⟨⟨Z354,Z5837,Z354,Z354⟩,⟨(R u121 (R u89 Z1299 89) 121),(R (R Z6949 u34 34) u98 98),(R u121 (R u89 Z1299 89) 121),(R u121 (R u89 Z1299 89) 121)⟩,(R u48 Z2359 48),Z3856⟩,⟨⟨(R Z617 u74 74),(R Z6142 u105 105),(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1556 96),(R (R (R Z7249 u34 34) u74 74) u98 98),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u118 (R (R Z2785 u114 114) u117 117) 118),Z4925⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R (R Z6412 u34 34) u98 98),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1871,(R (R Z7449 u34 34) u98 98),Z1871,Z1871⟩,(R u112 (R u96 Z3306 96) 112),Z5014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5055,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,Z6480,Z936,Z936⟩,⟨(R u118 Z1970 118),(R (R Z7522 u34 34) u98 98),(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z3352⟩,⟨⟨Z267,Z5508,Z267,Z267⟩,⟨Z1160,(R (R Z6783 u34 34) u98 98),Z1160,Z1160⟩,⟨Z2209,(R (R (R Z7764 u34 34) u98 98) u123 123),Z2209,Z2209⟩,Z3651⟩,⟨⟨(R u89 (R u65 Z446 65) 89),(R Z5962 u74 74),(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R Z1411 u123 123),(R Z7032 u123 123),(R Z1411 u123 123),(R Z1411 u123 123)⟩,(R u112 Z2428 112),Z3879⟩,⟨⟨Z657,(R (R (R Z6196 u34 34) u74 74) u98 98),Z657,Z657⟩,⟨(R u96 Z1605 96),(R (R (R Z7292 u74 74) u123 123) u125 125),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u118 (R u116 Z2878 116) 118),Z4946⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5143,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z997,(R (R (R Z6559 u34 34) u98 98) u122 122),Z997,Z997⟩,⟨Z2018,(R Z7562 u123 123),Z2018,Z2018⟩,Z3428⟩,⟨⟨Z295,Z5706,Z295,Z295⟩,⟨Z1193,(R (R Z6844 u34 34) u98 98),Z1193,Z1193⟩,⟨(R u112 Z2273 112),(R (R Z7815 u122 122) u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3708⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z6040,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),(R (R Z7133 u34 34) u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u112 Z2473 112),Z4807⟩,⟨⟨Z706,(R Z6266 u105 105),Z706,Z706⟩,⟨(R u96 Z1651 96),Z7339,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R Z3078 u52 52),Z4972⟩⟩,⟨⟨⟨Z174,Z5202,Z174,Z174⟩,⟨(R (R Z1063 u5 5) u17 17),(R Z6604 u105 105),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u48 Z2050 48),(R (R Z7648 u34 34) u98 98),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3460⟩,⟨⟨Z334,Z5785,Z334,Z334⟩,⟨(R u96 Z1238 96),(R Z6903 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2330,Z3824⟩,⟨⟨Z564,Z6110,Z564,Z564⟩,⟨(R u32 Z1521 32),(R (R Z7208 u74 74) u105 105),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u116 Z2671 116),Z4878⟩,⟨⟨Z761,(R Z6340 u122 122),Z761,Z761⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7382 u105 105) u125 125),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,Z3235,Z4996⟩⟩,⟨⟨⟨Z192,Z5305,Z192,Z192⟩,⟨Z1116,(R (R Z6706 u122 122) u125 125),Z1116,Z1116⟩,⟨(R Z2158 u34 34),(R (R Z7733 u34 34) u98 98),(R Z2158 u34 34),(R Z2158 u34 34)⟩,Z3533⟩,⟨⟨Z374,Z5855,Z374,Z374⟩,⟨Z1333,(R (R Z6972 u34 34) u98 98),Z1333,Z1333⟩,(R u48 Z2364 48),Z3860⟩,⟨⟨Z628,(R Z6158 u122 122),Z628,Z628⟩,⟨(R u96 Z1560 96),(R (R (R (R Z7255 u34 34) u74 74) u98 98) u123 123),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2796,Z4929⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6420,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7453,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z3319,Z5018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5065,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z6533 u34 34) u98 98),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1988,(R (R (R Z7528 u34 34) u98 98) u122 122),Z1988,Z1988⟩,Z3385⟩,⟨⟨Z276,Z5571,Z276,Z276⟩,⟨Z1167,(R Z6799 u105 105),Z1167,Z1167⟩,⟨(R Z2237 u105 105),(R (R (R (R Z7768 u34 34) u98 98) u123 123) u125 125),(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3666⟩,⟨⟨Z472,Z5978,Z472,Z472⟩,⟨(R u32 Z1420 32),Z7054,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2432 112),Z4751⟩,⟨⟨Z666,(R (R Z6228 u74 74) u123 123),Z666,Z666⟩,⟨(R u32 Z1629 32),Z7308,(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2962,Z4950⟩⟩,⟨⟨⟨Z139,Z5166,Z139,Z139⟩,⟨(R u116 Z1019 116),(R (R (R Z6566 u34 34) u98 98) u125 125),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z2023,(R (R Z7568 u34 34) u98 98),Z2023,Z2023⟩,Z3436⟩,⟨⟨Z299,Z5730,Z299,Z299⟩,⟨Z1198,Z6848,Z1198,Z1198⟩,⟨(R u112 Z2280 112),(R (R (R Z7830 u105 105) u122 122) u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3758⟩,⟨⟨Z542,Z6050,Z542,Z542⟩,⟨Z1486,(R Z7168 u123 123),Z1486,Z1486⟩,(R u112 Z2477 112),Z4818⟩,⟨⟨Z724,(R Z6286 u123 123),Z724,Z724⟩,⟨(R u96 Z1655 96),(R (R Z7354 u34 34) u98 98),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z3115,Z4977⟩⟩,⟨⟨⟨Z179,Z5230,Z179,Z179⟩,⟨Z1070,(R Z6624 u123 123),Z1070,Z1070⟩,⟨(R u112 Z2065 112),(R Z7660 u105 105),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3501⟩,⟨⟨Z346,Z5824,Z346,Z346⟩,⟨(R u96 Z1247 96),(R Z6909 u74 74),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R (R Z2344 u105 105) u125 125),Z3828⟩,⟨⟨Z590,Z6122,Z590,Z590⟩,⟨(R u32 Z1532 32),(R Z7215 u74 74),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u116 (R (R Z2676 u114 114) u115 115) 116),Z4905⟩,⟨⟨Z766,(R (R Z6362 u34 34) u98 98),Z766,Z766⟩,⟨Z1818,Z7403,Z1818,Z1818⟩,(R (R Z3260 u123 123) u125 125),Z5001⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5342,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1126,(R Z6724 u105 105),Z1126,Z1126⟩,⟨(R (R (R Z2184 u74 74) u98 98) u105 105),(R (R (R Z7739 u34 34) u98 98) u123 123),(R (R (R Z2184 u74 74) u98 98) u105 105),(R (R (R Z2184 u74 74) u98 98) u105 105)⟩,Z3589⟩,⟨⟨Z379,Z5861,Z379,Z379⟩,⟨Z1360,(R (R Z6997 u34 34) u98 98),Z1360,Z1360⟩,(R u112 Z2386 112),Z3864⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z6168 u125 125),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1575 32),(R (R Z7262 u74 74) u122 122),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R (R Z2813 u51 51) u53 53),Z4933⟩,⟨⟨Z883,Z6436,Z883,Z883⟩,⟨Z1906,Z7489,Z1906,Z1906⟩,Z3323,Z5030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5036,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z921,(R Z6448 u125 125),Z921,Z921⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z7500 u125 125),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z3328⟩,⟨⟨(R u65 Z237 65),Z5379,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u118 Z1134 118),(R Z6756 u74 74),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2189,(R (R (R Z7746 u34 34) u98 98) u123 123),Z2189,Z2189⟩,Z3618⟩,⟨⟨Z392,Z5871,Z392,Z392⟩,⟨Z1380,(R Z7009 u105 105),Z1380,Z1380⟩,Z2401,Z3871⟩,⟨⟨Z648,(R Z6180 u74 74),Z648,Z648⟩,⟨(R u32 Z1581 32),(R (R Z7270 u74 74) u123 123),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R Z2836 u115 115) u117 117),Z4939⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z5078,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R (R Z984 u81 81) u115 115),(R (R Z6539 u34 34) u98 98),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z2004,(R Z7539 u105 105),Z2004,Z2004⟩,Z3397⟩,⟨⟨Z285,Z5649,Z285,Z285⟩,⟨Z1181,Z6821,Z1181,Z1181⟩,⟨Z2242,(R (R Z7781 u105 105) u125 125),Z2242,Z2242⟩,Z3677⟩,⟨⟨(R Z483 u9 9),Z5998,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1444 96),(R Z7093 u123 123),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2437 112),Z4774⟩,⟨⟨Z671,Z6246,Z671,Z671⟩,⟨(R u96 Z1644 96),Z7316,(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z3018,Z4960⟩⟩,⟨⟨⟨Z155,Z5192,Z155,Z155⟩,⟨Z1029,(R Z6576 u105 105),Z1029,Z1029⟩,⟨Z2028,(R (R Z7593 u34 34) u98 98),Z2028,Z2028⟩,Z3447⟩,⟨⟨Z320,Z5742,Z320,Z320⟩,⟨(R u32 Z1218 32),(R Z6862 u125 125),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2292,Z3763⟩,⟨⟨Z557,(R Z6074 u105 105),Z557,Z557⟩,⟨Z1500,(R Z7184 u74 74),Z1500,Z1500⟩,(R u112 Z2482 112),Z4843⟩,⟨⟨Z739,Z6302,Z739,Z739⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z7361 u34 34) u98 98) u125 125),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,Z3181,Z4985⟩⟩,⟨⟨⟨Z185,Z5267,Z185,Z185⟩,⟨(R (R Z1094 u81 81) u117 117),(R (R Z6648 u105 105) u123 123),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z2084,(R Z7669 u105 105),Z2084,Z2084⟩,Z3521⟩,⟨⟨Z351,Z5830,Z351,Z351⟩,⟨(R u89 Z1292 89),Z6924,(R u89 Z1292 89),(R u89 Z1292 89)⟩,(R u48 Z2349 48),Z3852⟩,⟨⟨(R Z613 u74 74),Z6136,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1547 96),(R Z7234 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u118 (R (R Z2781 u114 114) u117 117) 118),Z4922⟩,⟨⟨Z774,Z6402,Z774,Z774⟩,⟨(R u116 Z1863 116),(R (R Z7444 u34 34) u98 98),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u48 (R u32 Z3283 32) 48),Z5011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5046,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z932 u81 81) u114 114),Z6462,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u118 Z1953 118),Z7508,(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z3337⟩,⟨⟨Z261,Z5417,Z261,Z261⟩,⟨Z1142,(R Z6772 u105 105),Z1142,Z1142⟩,⟨Z2204,(R (R (R (R Z7752 u34 34) u98 98) u105 105) u123 123),Z2204,Z2204⟩,Z3645⟩,⟨⟨Z404,Z5956,Z404,Z404⟩,⟨(R u89 Z1397 89),(R Z7015 u125 125),(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u48 Z2407 48),Z3875⟩,⟨⟨Z653,(R Z6188 u74 74),Z653,Z653⟩,⟨(R u96 Z1602 96),(R (R (R Z7277 u74 74) u105 105) u125 125),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R Z2865 u52 52),Z4943⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5109,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z989,(R (R Z6554 u34 34) u98 98),Z989,Z989⟩,⟨Z2015,(R Z7548 u105 105),Z2015,Z2015⟩,Z3424⟩,⟨⟨Z290,Z5693,Z290,Z290⟩,⟨Z1188,(R (R Z6839 u34 34) u98 98),Z1188,Z1188⟩,⟨(R u48 Z2259 48),(R (R Z7795 u122 122) u125 125),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3703⟩,⟨⟨Z519,(R Z6034 u74 74),Z519,Z519⟩,⟨(R u96 Z1451 96),(R (R Z7128 u34 34) u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2465 48),Z4793⟩,⟨⟨Z694,Z6260,Z694,Z694⟩,⟨(R u96 Z1648 96),(R (R Z7333 u34 34) u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3052,Z4969⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5196,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1036,(R Z6594 u123 123),Z1036,Z1036⟩,⟨(R u48 Z2039 48),(R (R Z7643 u34 34) u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3454⟩,⟨⟨Z330,Z5746,Z330,Z330⟩,⟨(R u96 Z1232 96),(R (R Z6881 u122 122) u123 123),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2314,Z3820⟩,⟨⟨Z561,(R Z6104 u74 74),Z561,Z561⟩,⟨(R Z1516 u125 125),(R Z7203 u74 74),(R Z1516 u125 125),(R Z1516 u125 125)⟩,(R u112 Z2487 112),Z4868⟩,⟨⟨Z747,Z6320,Z747,Z747⟩,⟨Z1798,(R Z7374 u122 122),Z1798,Z1798⟩,Z3222,Z4993⟩⟩,⟨⟨⟨Z189,Z5293,Z189,Z189⟩,⟨Z1100,(R Z6700 u125 125),Z1100,Z1100⟩,⟨Z2140,(R Z7683 u123 123),Z2140,Z2140⟩,Z3528⟩,⟨⟨Z356,Z5849,Z356,Z356⟩,⟨(R u89 (R Z1301 u81 81) 89),(R Z6952 u105 105),(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,(R u48 Z2360 48),Z3857⟩,⟨⟨Z618,(R Z6144 u105 105),Z618,Z618⟩,⟨(R u96 Z1557 96),(R (R (R (R Z7250 u34 34) u74 74) u98 98) u105 105),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u118 (R Z2786 u114 114) 118),Z4926⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6414,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1873,(R (R (R Z7450 u34 34) u98 98) u122 122),Z1873,Z1873⟩,(R u112 (R u96 Z3309 96) 112),Z5015⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5056,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z957 u3 3) u17 17),(R Z6484 u122 122),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R Z1972 u98 98),(R (R Z7523 u34 34) u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z3372⟩,⟨⟨(R Z268 u5 5),Z5543,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1161,Z6794,Z1161,Z1161⟩,⟨Z2224,(R (R (R Z7765 u34 34) u98 98) u125 125),Z2224,Z2224⟩,Z3660⟩,⟨⟨(R u89 (R u65 Z449 65) 89),(R Z5964 u74 74),(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨Z1413,(R (R Z7036 u123 123) u125 125),Z1413,Z1413⟩,(R u112 Z2429 112),Z3880⟩,⟨⟨Z658,(R Z6198 u74 74),Z658,Z658⟩,⟨(R u96 Z1606 96),Z7293,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u50 Z2957 50),Z4947⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5145,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1016,(R (R (R Z6560 u34 34) u98 98) u122 122),Z1016,Z1016⟩,⟨Z2019,(R Z7563 u125 125),Z2019,Z2019⟩,Z3430⟩,⟨⟨Z296,Z5707,Z296,Z296⟩,⟨Z1195,(R (R (R Z6845 u34 34) u98 98) u122 122),Z1195,Z1195⟩,⟨(R u112 Z2274 112),(R (R Z7816 u122 122) u125 125),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3710⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z6042,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1466,(R (R (R Z7134 u34 34) u98 98) u122 122),Z1466,Z1466⟩,(R u112 Z2474 112),Z4808⟩,⟨⟨(R Z720 u74 74),(R Z6268 u105 105),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1652 96),(R Z7341 u123 123),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z3101 u122 122) u123 123),Z4973⟩⟩,⟨⟨⟨Z176,Z5225,Z176,Z176⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z6614,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u112 Z2058 112),(R (R (R Z7649 u34 34) u98 98) u122 122),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3462⟩,⟨⟨Z336,Z5788,Z336,Z336⟩,⟨(R u96 Z1241 96),(R Z6904 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2336,Z3825⟩,⟨⟨Z565,Z6112,Z565,Z565⟩,⟨(R u32 Z1522 32),(R Z7211 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u116 Z2673 116),Z4900⟩,⟨⟨Z762,(R Z6344 u123 123),Z762,Z762⟩,⟨(R (R Z1814 u97 97) u115 115),(R Z7393 u123 123),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,Z3236,Z4997⟩⟩,⟨⟨⟨Z193,Z5306,Z193,Z193⟩,⟨(R Z1121 u54 54),(R (R Z6712 u123 123) u125 125),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z2161 u34 34),(R (R (R Z7734 u34 34) u98 98) u105 105),(R Z2161 u34 34),(R Z2161 u34 34)⟩,Z3543⟩,⟨⟨Z375,Z5856,Z375,Z375⟩,⟨(R u89 Z1335 89),(R (R Z6992 u34 34) u98 98),(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R u112 Z2376 112),Z3861⟩,⟨⟨Z634,(R Z6162 u123 123),Z634,Z634⟩,⟨(R u96 Z1561 96),(R (R (R (R Z7256 u34 34) u74 74) u98 98) u125 125),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2797,Z4930⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6422 u105 105),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7454 u105 105),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z3320,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5068,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z967,(R (R Z6534 u34 34) u98 98),Z967,Z967⟩,⟨Z1989,(R (R (R Z7529 u34 34) u98 98) u123 123),Z1989,Z1989⟩,Z3388⟩,⟨⟨Z277,Z5572,Z277,Z277⟩,⟨Z1173,(R Z6805 u125 125),Z1173,Z1173⟩,⟨(R (R Z2238 u105 105) u123 123),(R Z7769 u105 105),(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3668⟩,⟨⟨Z475,Z5982,Z475,Z475⟩,⟨(R u32 Z1426 32),Z7068,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u112 Z2433 112),Z4754⟩,⟨⟨Z667,Z6236,Z667,Z667⟩,⟨(R u32 Z1635 32),(R (R Z7310 u34 34) u98 98),(R u32 Z1635 32),(R u32 Z1635 32)⟩,Z2965,Z4951⟩⟩,⟨⟨⟨Z141,Z5184,Z141,Z141⟩,⟨(R u116 Z1022 116),(R (R (R Z6568 u34 34) u98 98) u125 125),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z2024,Z7569,Z2024,Z2024⟩,Z3437⟩,⟨⟨Z300,Z5731,Z300,Z300⟩,⟨Z1199,(R Z6849 u105 105),Z1199,Z1199⟩,⟨(R u112 Z2281 112),(R (R (R Z7832 u105 105) u123 123) u125 125),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3759⟩,⟨⟨Z545,Z6054,Z545,Z545⟩,⟨(R Z1488 u25 25),(R (R (R Z7178 u34 34) u74 74) u98 98),(R Z1488 u25 25),(R Z1488 u25 25)⟩,(R u112 Z2478 112),Z4819⟩,⟨⟨Z735,(R Z6288 u123 123),Z735,Z735⟩,⟨(R u96 Z1656 96),(R (R (R Z7355 u34 34) u98 98) u105 105),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z3121,Z4978⟩⟩,⟨⟨⟨Z180,Z5252,Z180,Z180⟩,⟨(R Z1089 u81 81),(R Z6628 u125 125),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u112 Z2067 112),Z7663,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3503⟩,⟨⟨Z347,Z5826,Z347,Z347⟩,⟨(R u89 Z1281 89),(R (R Z6910 u74 74) u105 105),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R Z2345 u125 125),Z3829⟩,⟨⟨Z591,Z6124,Z591,Z591⟩,⟨(R u32 Z1533 32),(R (R (R Z7217 u34 34) u74 74) u98 98),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u116 (R (R Z2677 u114 114) u115 115) 116),Z4907⟩,⟨⟨Z768,(R (R Z6364 u34 34) u98 98),Z768,Z768⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z7404 u105 105),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,(R Z3261 u125 125),Z5002⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5353,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1127,(R Z6729 u123 123),Z1127,Z1127⟩,⟨(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z7740 u34 34) u98 98) u125 125),(R (R (R Z2185 u74 74) u105 105) u122 122),(R (R (R Z2185 u74 74) u105 105) u122 122)⟩,Z3613⟩,⟨⟨Z380,Z5862,Z380,Z380⟩,⟨Z1368,(R (R (R Z6998 u34 34) u98 98) u122 122),Z1368,Z1368⟩,(R u112 Z2387 112),Z3866⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z6170 u74 74),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1576 32),(R (R Z7263 u74 74) u123 123),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2823,Z4934⟩,⟨⟨(R u50 Z896 50),(R Z6440 u122 122),(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1912,(R (R Z7491 u34 34) u98 98),Z1912,Z1912⟩,Z3324,Z5031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5037,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z923,(R (R Z6454 u34 34) u98 98),Z923,Z923⟩,⟨Z1924,(R (R Z7502 u34 34) u98 98),Z1924,Z1924⟩,Z3331⟩,⟨⟨(R u65 Z238 65),Z5380,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1138,(R (R Z6762 u74 74) u123 123),Z1138,Z1138⟩,⟨Z2193,(R (R (R Z7747 u34 34) u98 98) u125 125),Z2193,Z2193⟩,Z3619⟩,⟨⟨Z400,Z5872,Z400,Z400⟩,⟨(R u89 Z1388 89),Z7012,(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u48 Z2402 48),Z3872⟩,⟨⟨Z650,(R Z6182 u74 74),Z650,Z650⟩,⟨(R u96 Z1599 96),(R (R Z7271 u74 74) u125 125),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2838 u115 115),Z4940⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5097,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z985 u81 81) u115 115),(R (R (R Z6541 u34 34) u98 98) u105 105),(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z2007,Z7542,Z2007,Z2007⟩,Z3399⟩,⟨⟨Z286,Z5652,Z286,Z286⟩,⟨Z1185,(R Z6822 u105 105),Z1185,Z1185⟩,⟨(R u48 Z2243 48),(R Z7792 u123 123),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3697⟩,⟨⟨(R Z484 u9 9),(R Z6002 u105 105),(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1445 96),(R Z7094 u125 125),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2457 48),Z4775⟩,⟨⟨Z676,Z6248,Z676,Z676⟩,⟨(R u96 Z1645 96),(R Z7318 u123 123),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z3020 u51 51) u57 57),Z4966⟩⟩,⟨⟨⟨Z158,Z5193,Z158,Z158⟩,⟨(R u116 Z1030 116),Z6586,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2029,(R (R (R Z7594 u34 34) u98 98) u122 122),Z2029,Z2029⟩,Z3449⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5743,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1219 32),(R Z6865 u105 105),(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2295,Z3764⟩,⟨⟨Z558,Z6086,Z558,Z558⟩,⟨(R u89 Z1503 89),(R (R Z7186 u74 74) u123 123),(R u89 Z1503 89),(R u89 Z1503 89)⟩,(R u112 Z2483 112),Z4853⟩,⟨⟨Z740,Z6304,Z740,Z740⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7362,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R Z3184 u54 54),Z4990⟩⟩,⟨⟨⟨Z186,Z5269,Z186,Z186⟩,⟨Z1095,(R (R Z6652 u105 105) u125 125),Z1095,Z1095⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7670 u105 105) u122 122),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3522⟩,⟨⟨Z352,Z5831,Z352,Z352⟩,⟨(R u121 (R u89 Z1293 89) 121),(R Z6930 u123 123),(R u121 (R u89 Z1293 89) 121),(R u121 (R u89 Z1293 89) 121)⟩,(R u48 Z2351 48),Z3854⟩,⟨⟨(R Z614 u74 74),Z6138,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1548 96),(R (R Z7237 u74 74) u125 125),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u118 (R (R Z2782 u114 114) u117 117) 118),Z4923⟩,⟨⟨Z775,Z6404,Z775,Z775⟩,⟨(R u116 Z1864 116),(R (R Z7445 u34 34) u98 98),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u48 (R u32 Z3284 32) 48),Z5012⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5049,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z933 u81 81) u114 114),(R Z6466 u105 105),(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u118 Z1958 118),(R Z7510 u123 123),(R u118 Z1958 118),(R u118 Z1958 118)⟩,Z3339⟩,⟨⟨Z262,Z5422,Z262,Z262⟩,⟨Z1148,(R Z6777 u123 123),Z1148,Z1148⟩,⟨Z2205,(R (R (R (R Z7753 u34 34) u98 98) u105 105) u125 125),Z2205,Z2205⟩,Z3647⟩,⟨⟨Z405,Z5958,Z405,Z405⟩,⟨(R u89 Z1400 89),(R Z7018 u105 105),(R u89 Z1400 89),(R u89 Z1400 89)⟩,(R u48 Z2409 48),Z3876⟩,⟨⟨Z654,(R (R (R Z6193 u34 34) u74 74) u98 98),Z654,Z654⟩,⟨(R u96 Z1603 96),(R (R Z7288 u74 74) u123 123),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R Z2866 u52 52) u54 54),Z4944⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5137,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z992,(R (R Z6556 u34 34) u98 98),Z992,Z992⟩,⟨Z2016,(R (R Z7550 u105 105) u123 123),Z2016,Z2016⟩,Z3425⟩,⟨⟨Z293,Z5694,Z293,Z293⟩,⟨Z1190,(R (R Z6840 u34 34) u98 98),Z1190,Z1190⟩,⟨(R u48 Z2261 48),(R Z7799 u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3704⟩,⟨⟨Z522,(R Z6035 u74 74),Z522,Z522⟩,⟨(R u96 Z1456 96),(R (R Z7129 u34 34) u98 98),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2471 48),Z4799⟩,⟨⟨Z697,Z6262,Z697,Z697⟩,⟨(R u96 Z1649 96),Z7335,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3075,Z4970⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5197,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1042,(R Z6596 u123 123),Z1042,Z1042⟩,⟨(R u48 Z2044 48),(R (R Z7644 u34 34) u98 98),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3455⟩,⟨⟨Z332,Z5749,Z332,Z332⟩,⟨(R u96 Z1235 96),(R (R Z6883 u123 123) u125 125),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2315,Z3821⟩,⟨⟨Z562,Z6106,Z562,Z562⟩,⟨Z1519,(R (R (R Z7205 u34 34) u74 74) u98 98),Z1519,Z1519⟩,(R u50 (R u49 Z2531 49) 50),Z4870⟩,⟨⟨Z748,(R Z6324 u105 105),Z748,Z748⟩,⟨Z1800,(R Z7375 u123 123),Z1800,Z1800⟩,Z3224,Z4994⟩⟩,⟨⟨⟨Z190,Z5298,Z190,Z190⟩,⟨Z1101,(R (R Z6702 u122 122) u123 123),Z1101,Z1101⟩,⟨Z2143,(R Z7684 u125 125),Z2143,Z2143⟩,Z3530⟩,⟨⟨Z359,Z5852,Z359,Z359⟩,⟨Z1307,Z6955,Z1307,Z1307⟩,(R u48 Z2361 48),Z3858⟩,⟨⟨Z621,Z6154,Z621,Z621⟩,⟨(R u96 Z1558 96),(R (R (R Z7253 u34 34) u74 74) u98 98),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2787,Z4927⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6416,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R (R Z7451 u34 34) u98 98) u123 123),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,(R u112 (R u96 Z3310 96) 112),Z5016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5058,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z6486 u123 123),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1977,(R (R (R Z7524 u34 34) u98 98) u105 105),Z1977,Z1977⟩,Z3375⟩,⟨⟨(R Z269 u5 5),Z5560,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1164,(R (R Z6796 u34 34) u98 98),Z1164,Z1164⟩,⟨Z2233,(R (R (R (R Z7766 u34 34) u98 98) u122 122) u123 123),Z2233,Z2233⟩,Z3663⟩,⟨⟨Z470,Z5966,Z470,Z470⟩,⟨(R u32 Z1414 32),(R Z7039 u74 74),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u112 Z2430 112),Z3881⟩,⟨⟨Z660,(R Z6202 u74 74),Z660,Z660⟩,⟨(R u96 Z1607 96),(R (R Z7297 u34 34) u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2958,Z4948⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5146,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1017,(R (R (R Z6562 u34 34) u98 98) u123 123),Z1017,Z1017⟩,⟨Z2020,(R (R Z7565 u122 122) u125 125),Z2020,Z2020⟩,Z3433⟩,⟨⟨Z297,Z5726,Z297,Z297⟩,⟨Z1196,(R (R (R Z6846 u34 34) u98 98) u123 123),Z1196,Z1196⟩,⟨(R u112 Z2275 112),(R (R Z7828 u105 105) u123 123),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3733⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6046,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1475,(R (R (R Z7136 u34 34) u98 98) u125 125),Z1475,Z1475⟩,(R u112 Z2475 112),Z4816⟩,⟨⟨Z721,Z6280,Z721,Z721⟩,⟨(R u96 Z1653 96),(R Z7342 u125 125),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z3108,Z4974⟩⟩,⟨⟨⟨Z177,Z5227,Z177,Z177⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z6616,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u112 Z2061 112),(R (R (R Z7650 u34 34) u98 98) u123 123),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3465⟩,⟨⟨Z343,Z5816,Z343,Z343⟩,⟨(R u96 Z1244 96),(R Z6905 u74 74),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R (R Z2342 u105 105) u125 125),Z3826⟩,⟨⟨Z567,Z6114,Z567,Z567⟩,⟨(R u32 Z1530 32),(R (R Z7213 u74 74) u123 123),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u116 Z2674 116),Z4903⟩,⟨⟨Z764,(R Z6348 u125 125),Z764,Z764⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R Z7397 u123 123) u125 125),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,(R (R Z3258 u123 123) u125 125),Z4999⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5309,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1122,(R (R Z6721 u34 34) u98 98),Z1122,Z1122⟩,⟨(R Z2162 u34 34),(R (R Z7737 u34 34) u98 98),(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3564⟩,⟨⟨Z377,Z5859,Z377,Z377⟩,⟨(R u89 Z1338 89),(R (R Z6993 u34 34) u98 98),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u112 Z2377 112),Z3862⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z6164 u123 123),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1572,(R Z7257 u74 74),Z1572,Z1572⟩,(R (R Z2809 u51 51) u53 53),Z4931⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6424 u105 105),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1899,Z7457,Z1899,Z1899⟩,Z3321,Z5020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5070,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z968,(R (R Z6536 u34 34) u98 98),Z968,Z968⟩,⟨Z1990,(R (R (R Z7530 u34 34) u98 98) u125 125),Z1990,Z1990⟩,Z3390⟩,⟨⟨Z281,Z5583,Z281,Z281⟩,⟨Z1175,(R (R Z6808 u34 34) u98 98),Z1175,Z1175⟩,⟨(R (R Z2239 u105 105) u123 123),(R Z7773 u122 122),(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3670⟩,⟨⟨Z477,(R (R Z5990 u34 34) u98 98),Z477,Z477⟩,⟨(R u32 Z1431 32),Z7083,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2434 112),Z4760⟩,⟨⟨Z668,Z6238,Z668,Z668⟩,⟨(R u32 Z1636 32),Z7311,(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z3005,Z4952⟩⟩,⟨⟨⟨Z152,Z5185,Z152,Z152⟩,⟨(R u116 Z1024 116),Z6570,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z2025,(R (R Z7588 u34 34) u98 98),Z2025,Z2025⟩,Z3443⟩,⟨⟨Z308,Z5738,Z308,Z308⟩,⟨Z1200,(R Z6856 u105 105),Z1200,Z1200⟩,⟨(R u112 Z2285 112),(R (R Z7850 u122 122) u125 125),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3760⟩,⟨⟨Z548,(R (R Z6062 u34 34) u98 98),Z548,Z548⟩,⟨(R Z1489 u25 25),(R Z7179 u74 74),(R Z1489 u25 25),(R Z1489 u25 25)⟩,(R u112 Z2479 112),Z4820⟩,⟨⟨Z736,(R Z6292 u125 125),Z736,Z736⟩,⟨(R u96 Z1657 96),(R (R Z7358 u34 34) u98 98),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R (R Z3126 u53 53) u57 57),Z4979⟩⟩,⟨⟨⟨Z181,Z5263,Z181,Z181⟩,⟨(R (R Z1090 u81 81) u117 117),(R Z6640 u105 105),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u112 Z2071 112),(R Z7664 u122 122),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3505⟩,⟨⟨Z348,Z5827,Z348,Z348⟩,⟨(R u89 Z1283 89),(R Z6913 u74 74),(R u89 Z1283 89),(R u89 Z1283 89)⟩,(R (R Z2346 u105 105) u125 125),Z3830⟩,⟨⟨Z599,(R (R Z6130 u34 34) u98 98),Z599,Z599⟩,⟨(R u32 Z1534 32),(R (R (R Z7228 u34 34) u74 74) u98 98),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u116 (R (R Z2678 u114 114) u115 115) 116),Z4911⟩,⟨⟨Z771,Z6368,Z771,Z771⟩,⟨(R u116 Z1850 116),(R Z7409 u123 123),(R u116 Z1850 116),(R u116 Z1850 116)⟩,Z3264,Z5004⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5362,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u118 Z1128 118),(R Z6730 u125 125),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R (R (R (R Z2186 u74 74) u98 98) u105 105) u122 122),(R (R (R Z7741 u34 34) u98 98) u105 105),(R (R (R (R Z2186 u74 74) u98 98) u105 105) u122 122),(R (R (R (R Z2186 u74 74) u98 98) u105 105) u122 122)⟩,Z3614⟩,⟨⟨Z382,Z5865,Z382,Z382⟩,⟨Z1370,(R (R (R Z6999 u34 34) u98 98) u123 123),Z1370,Z1370⟩,(R u112 Z2388 112),Z3868⟩,⟨⟨Z645,(R Z6174 u74 74),Z645,Z645⟩,⟨(R u32 Z1577 32),(R (R Z7264 u74 74) u125 125),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2833,Z4935⟩,⟨⟨(R u50 Z899 50),(R Z6442 u123 123),(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R (R Z1918 u97 97) u117 117),Z7493,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z3325,Z5033⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22103 ok22103)
