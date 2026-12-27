import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s30769 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 7600977371862391160848) (lf 945846089620799524) (lf 2113540)) (node (lf 99517145063557) (lf 9372026971011221946454) (lf 99517145063557) (lf 99517145063557)) (node (lf 51132458688581) (lf 141300801060938) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712114361) (lf 945833992576712718) (lf 16712114361) (lf 16712114361))) (node (node (lf 42333143932933) (lf 7822257242551085383708) (lf 945849387484594218) (lf 42333143932933)) (node (lf 25841409253391) (lf 1157562552583929868) (lf 25841409253391) (lf 25841409253391)) (node (lf 46734814781461) (lf 675614718144200712) (lf 46734814781461) (lf 46734814781461)) (node (lf 3178765) (lf 93461844148244) (lf 3178765) (lf 3178765))) (node (node (lf 115459056910483) (lf 9372026945722454507560) (lf 137447141720132) (lf 115459056910483)) (node (lf 12752183446) (lf 141297311399958) (lf 12752183446) (lf 12752183446)) (node (lf 121510733439131) (lf 9224011624975863758860) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522871) (lf 82471291240470) (lf 3522871) (lf 3522871))) (node (node (lf 120409073885339) (lf 9297996782744185028662) (lf 120409073885339) (lf 120409073885339)) (node (lf 8523341879) (lf 141298653085738) (lf 8523341879) (lf 8523341879)) (node (lf 892997) (lf 945832893065232396) (lf 892997) (lf 892997)) (node (lf 3309943) (lf 84669643653146) (lf 3309943) (lf 3309943)))) (node (node (node (lf 9463472261) (lf 7379409281792660979736) (lf 115454224252966) (lf 9463472261)) (node (lf 22542605918217) (lf 725164211529007112) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 8657944684) (lf 1695823) (lf 1695823)) (node (lf 2072701) (lf 78073244991502) (lf 2072701) (lf 2072701))) (node (node (lf 112710479093893) (lf 9372026939125384740892) (lf 134148203774002) (lf 112710479093893)) (node (lf 3288719405) (lf 909815644944941070) (lf 3288719405) (lf 3288719405)) (node (lf 52232641470535) (lf 9224110701968642834440) (lf 52232641470535) (lf 52232641470535)) (node (lf 3277079) (lf 111055641018388) (lf 3277079) (lf 3277079))) (node (node (lf 30238650343447) (lf 9371864818334892130348) (lf 1098989367538319434) (lf 30238650343447)) (node (lf 16711622837) (lf 1157536165243994138) (lf 16711622837) (lf 16711622837)) (node (lf 8389369947) (lf 6051207673089068548108) (lf 8389369947) (lf 8389369947)) (node (lf 3293511) (lf 945838390623371286) (lf 3293511) (lf 3293511))) (node (node (lf 51129237069837) (lf 9372026953419035902006) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564833) (lf 141298653642794) (lf 1564833) (lf 1564833)) (node (lf 7584194605) (lf 1125976880844734476) (lf 7584194605) (lf 7584194605)) (node (lf 3441021) (lf 1125984577426128922) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9740205152083657170948) (lf 9371864807339775852568) (lf 115455969345574) (lf 9740205152083657170948)) (node (lf 163831125213227) (lf 1157503178955145228) (lf 163831125213227) (lf 163831125213227)) (node (lf 122059683872910) (lf 630578715964833800) (lf 122059683872910) (lf 122059683872910)) (node (lf 115457138711701987074490430) (lf 909809593067159572) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1216014783430656015) (lf 8043600158137004769310) (lf 134148204101682) (lf 1216014783430656015)) (node (lf 32439284441139) (lf 93469293232148) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973401685) (lf 945830694041829384) (lf 5973401685) (lf 5973401685)) (node (lf 3490079) (lf 115456103563284) (lf 3490079) (lf 3490079))) (node (node (lf 819742003801809042) (lf 9150422825756193669166) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 138001394393259) (lf 90170758578212) (lf 138001394393259) (lf 138001394393259)) (node (lf 6376087583) (lf 9224065668171392303116) (lf 6376087583) (lf 6376087583)) (node (lf 3391829) (lf 82470754942998) (lf 3391829) (lf 3391829))) (node (node (lf 86441664369572614550798358) (lf 8855419042361449857082) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 46734143692805) (lf 17247944754) (lf 46734143692805) (lf 46734143692805)) (node (lf 1648386740299874350) (lf 675618014128947214) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 6862891436130552741904) (lf 7748398213060121411620) (lf 6862891436130552741904) (lf 6862891436130552741904)))) (node (node (node (lf 10403029131) (lf 6862963500321660567580) (lf 909820588183814186) (lf 10403029131)) (node (lf 59926403915789) (lf 88520081833996) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 738665108095533064) (lf 1728595) (lf 1728595)) (node (lf 3219847) (lf 90163309215764) (lf 3219847) (lf 3219847))) (node (node (lf 82208726765350394861289480) (lf 8855364983772758523934) (lf 111058593857604) (lf 82208726765350394861289480)) (node (lf 103366442524836) (lf 1157509776696098838) (lf 103366442524836) (lf 103366442524836)) (node (lf 9150562459341049888920) (lf 945830695921139720) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3244331) (lf 9224065673668950442006) (lf 3244331) (lf 3244331))) (node (node (lf 1269787) (lf 9372026949020989390894) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 10805100582) (lf 8389107741) (lf 8389107741)) (node (lf 1827037) (lf 1125976880844161036) (lf 1827037) (lf 1827037)) (node (lf 3342701) (lf 84667093270554) (lf 3342701) (lf 3342701))) (node (node (lf 1319071) (lf 9298276018015710412876) (lf 1319071) (lf 1319071)) (node (lf 1663051) (lf 141300800766022) (lf 1663051) (lf 1663051)) (node (lf 138555110105300) (lf 738668412133474318) (lf 138555110105300) (lf 138555110105300)) (node (lf 7527055287578597376016) (lf 90167201792036) (lf 7527055287578597376016) (lf 7527055287578597376016))))) (node (node (node (node (lf 9799024772) (lf 9150512881256066826256) (lf 1125990074984267812) (lf 9799024772)) (node (lf 94569275629700) (lf 9298276037806919712880) (lf 94569275629700) (lf 94569275629700)) (node (lf 59928551710733) (lf 1126010968322555978) (lf 59928551710733) (lf 59928551710733)) (node (lf 69827377979451) (lf 1125977980355887118) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 9887797121270329483268) (lf 9150422815860589019164) (lf 9224317886243199926314) (lf 9887797121270329483268)) (node (lf 61027123585063) (lf 725164211931660302) (lf 61027123585063) (lf 61027123585063)) (node (lf 102762974726248130400632852) (lf 693629116653715464) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3293455) (lf 93465870680084) (lf 3293455) (lf 3293455))) (node (node (lf 29138736029701) (lf 7600842279266732589100) (lf 115455969345606) (lf 29138736029701)) (node (lf 8120639543) (lf 1157562553255018518) (lf 8120639543) (lf 8120639543)) (node (lf 138003676356811) (lf 76968364245004) (lf 138003676356811) (lf 138003676356811)) (node (lf 3408193) (lf 7748398205363540017174) (lf 3408193) (lf 3408193))) (node (node (lf 120409073868939) (lf 7896134305132256542774) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819325103) (lf 141298653233194) (lf 12819325103) (lf 12819325103)) (node (lf 565285) (lf 76973733347340) (lf 565285) (lf 565285)) (node (lf 3449251) (lf 1125984577425801242) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122313) (lf 7600842268271616311320) (lf 115454224400422) (lf 1122313)) (node (lf 10920724719606218129416) (lf 88519813251080) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 43435743043599) (lf 17247944812) (lf 43435743043599) (lf 43435743043599)) (node (lf 114852675792889672121417788) (lf 945833994992893966) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7526974222789667537028) (lf 6862963501421172195358) (lf 115454224416818) (lf 7526974222789667537028)) (node (lf 3288702993) (lf 88520216379406) (lf 3288702993) (lf 3288702993)) (node (lf 52232641372183) (lf 74774172975112) (lf 52232641372183) (lf 52232641372183)) (node (lf 3424537) (lf 134148203773972) (lf 3424537) (lf 3424537))) (node (node (lf 1252030385236410391) (lf 9298140892434703007788) (lf 115456103776338) (lf 1252030385236410391)) (node (lf 33539064487979) (lf 141297579819034) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389369933) (lf 675616917167456268) (lf 8389369933) (lf 8389369933)) (node (lf 3244363) (lf 82471291486230) (lf 3244363) (lf 3244363))) (node (node (lf 121506572230797) (lf 8043681238323460374586) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105533) (lf 10805100594) (lf 2105533) (lf 2105533)) (node (lf 8389501005) (lf 765690004797292558) (lf 8389501005) (lf 8389501005)) (node (lf 3359103) (lf 90164517191716) (lf 3359103) (lf 3359103)))) (node (node (node (lf 92919001325701) (lf 6346391615862070296604) (lf 134148204101670) (lf 92919001325701)) (node (lf 102815948431499) (lf 1157507577001721868) (lf 102815948431499) (lf 102815948431499)) (node (lf 5436465169) (lf 630578717172793352) (lf 5436465169) (lf 5436465169)) (node (lf 2105473) (lf 82471291109396) (lf 2105473) (lf 2105473))) (node (node (lf 96217938911371) (lf 7600896314765679738910) (lf 137447141654578) (lf 96217938911371)) (node (lf 168229171806259) (lf 10805084180) (lf 168229171806259) (lf 168229171806259)) (node (lf 8120901717) (lf 74771488866312) (lf 8120901717) (lf 8120901717)) (node (lf 3211559) (lf 134148204101652) (lf 3211559) (lf 3211559))) (node (node (lf 963870386419851410) (lf 9371864819434403758126) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 138001260044443) (lf 1157559255659610148) (lf 138001260044443) (lf 138001260044443)) (node (lf 6375989279) (lf 738667309266403340) (lf 6375989279) (lf 6375989279)) (node (lf 3473751) (lf 82471291830294) (lf 3473751) (lf 3473751))) (node (node (lf 105014032031895) (lf 9372026955618059157562) (lf 105014032031895) (lf 105014032031895)) (node (lf 5167947781) (lf 111061479538756) (lf 5167947781) (lf 5167947781)) (node (lf 2007157) (lf 693632410490978318) (lf 2007157) (lf 2007157)) (node (lf 9371648630159615164432) (lf 9224137738959569895460) (lf 9371648630159615164432) (lf 9371648630159615164432)))) (node (node (node (lf 11476787339) (lf 7527055294175667142684) (lf 1098971775351947306) (lf 11476787339)) (node (lf 103915460059301) (lf 1157536164304470028) (lf 103915460059301) (lf 103915460059301)) (node (lf 185823505596499) (lf 74771354255368) (lf 185823505596499) (lf 185823505596499)) (node (lf 3293443) (lf 945846087204503572) (lf 3293443) (lf 3293443))) (node (node (lf 82209907429036952849055752) (lf 8043744273325080887326) (lf 1098993765584617540) (lf 82209907429036952849055752)) (node (lf 1499191) (lf 141297310810134) (lf 1499191) (lf 1499191)) (node (lf 52232909905995) (lf 74774710419464) (lf 52232909905995) (lf 52232909905995)) (node (lf 3375405) (lf 738672806824542230) (lf 3375405) (lf 3375405))) (node (node (lf 50031738740763) (lf 7896026217641687826484) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091067) (lf 115459526115366) (lf 16980091067) (lf 16980091067)) (node (lf 1826977) (lf 9002776796880513089548) (lf 1826977) (lf 1826977)) (node (lf 3309935) (lf 765696602404110362) (lf 3309935) (lf 3309935))) (node (node (lf 1351717) (lf 9371909873022863589454) (lf 1351717) (lf 1351717)) (node (lf 181425459019851) (lf 134151224066118) (lf 181425459019851) (lf 181425459019851)) (node (lf 69827109511255) (lf 78070023503886) (lf 69827109511255) (lf 69827109511255)) (node (lf 7379517363785671557136) (lf 945846087204782116) (lf 7379517363785671557136) (lf 7379517363785671557136))))) (node (node (node (node (lf 2483101701) (lf 9372080975723843518480) (lf 93463052107814) (lf 2483101701)) (node (lf 1324087980348211239) (lf 17247862817) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 114912724082829) (lf 141301337931858) (lf 114912724082829) (lf 114912724082829)) (node (lf 1702429936701104186) (lf 78072573886478) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 95118293049483) (lf 8043699236229295472668) (lf 1125993373519151146) (lf 95118293049483)) (node (lf 97318524510351) (lf 141296773939214) (lf 97318524510351) (lf 97318524510351)) (node (lf 1098999269854716114) (lf 6272631650169745866760) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3440913) (lf 4698030100) (lf 3440913) (lf 3440913))) (node (node (lf 46731190509573) (lf 9371765739143089799212) (lf 134148204101702) (lf 46731190509573)) (node (lf 3825541145) (lf 1157518573057687578) (lf 3825541145) (lf 3825541145)) (node (lf 138003407855771) (lf 76970511728652) (lf 138003407855771) (lf 138003407855771)) (node (lf 3522881) (lf 82468070113302) (lf 3522881) (lf 3522881))) (node (node (lf 8043618172539944263818) (lf 9371873831031705026614) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819226783) (lf 1157536166317735978) (lf 12819226783) (lf 12819226783)) (node (lf 1646761) (lf 909804097791148044) (lf 1646761) (lf 1646761)) (node (lf 3187075) (lf 84670314758170) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40133852209157) (lf 7379517368183718068248) (lf 7919403046) (lf 40133852209157)) (node (lf 12416524453) (lf 88519813414920) (lf 12416524453) (lf 12416524453)) (node (lf 100949364644900102929432590) (lf 17247944814) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153060609606779068) (lf 1125977980356362254) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 7527046286980976582788) (lf 7600842271570151194654) (lf 945866977925742642) (lf 7527046286980976582788)) (node (lf 7583703057) (lf 141296774594574) (lf 7583703057) (lf 7583703057)) (node (lf 119311441748119) (lf 765686708007419912) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277083) (lf 7248330772) (lf 3277083) (lf 3277083))) (node (node (lf 100615582834835) (lf 6863008546213539004462) (lf 115456640663634) (lf 100615582834835)) (node (lf 67624193450035) (lf 88521021767706) (lf 67624193450035) (lf 67624193450035)) (node (lf 14832853149) (lf 6051225687487578062860) (lf 14832853149) (lf 14832853149)) (node (lf 3359055) (lf 82470754631702) (lf 3359055) (lf 3359055))) (node (node (lf 990895282853224588) (lf 9371864826031473524794) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1450145) (lf 115459526115378) (lf 1450145) (lf 1450145)) (node (lf 13429788193594314162220) (lf 909805195020632078) (lf 13429788193594314162220) (lf 13429788193594314162220)) (node (lf 3539327) (lf 90167201546276) (lf 3539327) (lf 3539327)))) (node (node (node (lf 110512261177481) (lf 7895918118056491204636) (lf 93463052173354) (lf 110512261177481)) (node (lf 102266125508746) (lf 1157515273583230988) (lf 102266125508746) (lf 102266125508746)) (node (lf 7583965257) (lf 7453115184498247565320) (lf 7583965257) (lf 7583965257)) (node (lf 1056881) (lf 84665750994964) (lf 1056881) (lf 1056881))) (node (node (lf 927837190414786698) (lf 9150422816960100646942) (lf 7382548548) (lf 927837190414786698)) (node (lf 29140480991253) (lf 10805411860) (lf 29140480991253) (lf 29140480991253)) (node (lf 8120901657) (lf 74774173220872) (lf 8120901657) (lf 8120901657)) (node (lf 3326247) (lf 6051225692985136201750) (lf 3326247) (lf 3326247))) (node (node (lf 84628054252200188107210760) (lf 9150512897748741242926) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9224227824150619963546) (lf 1157562554194542628) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17114587343) (lf 738667312084975628) (lf 17114587343) (lf 17114587343)) (node (lf 3375457) (lf 738675005847797786) (lf 3375457) (lf 3375457))) (node (node (lf 8191210140627843104918) (lf 9372026963314640552008) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 179225630408775) (lf 8657928260) (lf 179225630408775) (lf 179225630408775)) (node (lf 8121131093) (lf 6272631653468280750094) (lf 8121131093) (lf 8121131093)) (node (lf 7526983229984559317008) (lf 945846087204618276) (lf 7526983229984559317008) (lf 7526983229984559317008)))) (node (node (node (lf 13624500363) (lf 6862999529118679597084) (lf 93465736691754) (lf 13624500363)) (node (lf 103915460010125) (lf 141296640294924) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410953375891) (lf 74774038609928) (lf 120410953375891) (lf 120410953375891)) (node (lf 3416479) (lf 1125990074983677972) (lf 3416479) (lf 3416479))) (node (node (lf 114908697059465) (lf 9371927861033094037534) (lf 134148204101700) (lf 114908697059465)) (node (lf 65424633258023) (lf 141297310908438) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626072694859) (lf 6051171644292049518604) (lf 67626072694859) (lf 67626072694859)) (node (lf 3359023) (lf 738672809508896790) (lf 3359023) (lf 3359023))) (node (node (lf 1270064576834289691) (lf 8043618184630142189620) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 16980091053) (lf 10805428262) (lf 16980091053) (lf 16980091053)) (node (lf 1810593) (lf 909804095509250060) (lf 1810593) (lf 1810593)) (node (lf 3441009) (lf 84666959151130) (lf 3441009) (lf 3441009))) (node (node (lf 3557105701) (lf 9298239990318203011150) (lf 3557105701) (lf 3557105701)) (node (lf 120410416439435) (lf 137449758998598) (lf 120410416439435) (lf 120410416439435)) (node (lf 1684415537923153974) (lf 765690005334343694) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 7527109330774125920272) (lf 1125990074983956516) (lf 7527109330774125920272) (lf 7527109330774125920272))))) (node (node (node (node (lf 4630618117) (lf 7895909108658213191704) (lf 93465870680102) (lf 4630618117)) (node (lf 161631833538599) (lf 88519813005320) (lf 161631833538599) (lf 161631833538599)) (node (lf 114362968260748) (lf 141301337997394) (lf 114362968260748) (lf 114362968260748)) (node (lf 139654890217658) (lf 1125977980356034574) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 95118293082253) (lf 8855419025868775440412) (lf 111055641018418) (lf 95118293082253)) (node (lf 96768768688270) (lf 141296774037518) (lf 96768768688270) (lf 96768768688270)) (node (lf 1761367) (lf 7748371176069194350600) (lf 1761367) (lf 1761367)) (node (lf 3178773) (lf 7382384660) (lf 3178773) (lf 3178773))) (node (node (lf 10182981046451145187332) (lf 9297996777246626889772) (lf 137447141654598) (lf 10182981046451145187332)) (node (lf 12416639129) (lf 141297579491354) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029675162) (lf 76973196083212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162439) (lf 82470754467862) (lf 3162439) (lf 3162439))) (node (node (lf 15944730714125) (lf 9371909859828724056118) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788214909369626001440) (lf 141298653560874) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16711753897) (lf 9224317869750525509644) (lf 16711753897) (lf 16711753897)) (node (lf 3309947) (lf 9224317877447106904090) (lf 3309947) (lf 3309947)))) (node (node (node (lf 40134926082057) (lf 7527109335172172431384) (lf 7382548518) (lf 40134926082057)) (node (lf 32438747504683) (lf 141296371859464) (lf 32438747504683) (lf 32438747504683)) (node (lf 999913480378728590) (lf 1157562559563251828) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 69827243728991) (lf 738672804676943892) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 43433863553039) (lf 6862999530218191224862) (lf 115456103563314) (lf 43433863553039)) (node (lf 11879686313) (lf 90170758299668) (lf 11879686313) (lf 11879686313)) (node (lf 999917878962176150) (lf 9224137723566407106568) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3440925) (lf 111057922768916) (lf 3440925) (lf 3440925))) (node (node (lf 118209782161559) (lf 7527109347266800336942) (lf 134148338385004) (lf 118209782161559)) (node (lf 67623924949019) (lf 765702105263849508) (lf 67623924949019) (lf 67623924949019)) (node (lf 14832738461) (lf 693631312992616460) (lf 14832738461) (lf 14832738461)) (node (lf 3227987) (lf 909809596020375574) (lf 3227987) (lf 3227987))) (node (node (lf 52228882915343) (lf 9371873833230728282170) (lf 52228882915343) (lf 52228882915343)) (node (lf 46734412161093) (lf 17247879218) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826438094895) (lf 6051207674188580175886) (lf 69826438094895) (lf 69826438094895)) (node (lf 7895891089861657165840) (lf 765702099962249252) (lf 7895891089861657165840) (lf 7895891089861657165840)))) (node (node (node (lf 900812294115631236) (lf 9371657643955939688476) (lf 93465736527914) (lf 900812294115631236)) (node (lf 24741897609229) (lf 1157518572118163468) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448521) (lf 9224002615577585745928) (lf 14027448521) (lf 14027448521)) (node (lf 2105585) (lf 84669777526804) (lf 2105585) (lf 2105585))) (node (node (lf 9346855575561) (lf 7600977379558972555294) (lf 945866977925742660) (lf 9346855575561)) (node (lf 93091568025198314593337380) (lf 17247944724) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564368585) (lf 74774710108168) (lf 14564368585) (lf 14564368585)) (node (lf 3457321) (lf 693636810550755350) (lf 3457321) (lf 3457321))) (node (node (lf 828750302635278472) (lf 9371909855430677545006) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4094074909) (lf 17247387686) (lf 4094074909) (lf 4094074909)) (node (lf 778329) (lf 76970377658380) (lf 778329) (lf 778329)) (node (lf 3490145) (lf 738675008666370074) (lf 3490145) (lf 3490145))) (node (node (lf 270367) (lf 9298086866831360507980) (lf 270367) (lf 270367)) (node (lf 40136939708425) (lf 134151224066116) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104933028053) (lf 7453223274187839537166) (lf 139104933028053) (lf 139104933028053)) (node (lf 6862963493724590800912) (lf 1125990074983792676) (lf 6862963493724590800912) (lf 6862963493724590800912)))) (node (node (node (lf 42332338626565) (lf 7896026204447548293148) (lf 909820590465564714) (lf 42332338626565)) (node (lf 846773498580074636) (lf 88520082243596) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119860996235410) (lf 675614713446580232) (lf 119860996235410) (lf 119860996235410)) (node (lf 3547567) (lf 7248068628) (lf 3547567) (lf 3547567))) (node (node (lf 7674638256168252833928) (lf 7379517376979811090472) (lf 7919747140) (lf 7674638256168252833928)) (node (lf 104465954168982) (lf 945844442500841494) (lf 104465954168982) (lf 104465954168982)) (node (lf 104576584825608357357961242) (lf 7748272099076415275020) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3309875) (lf 82467935797270) (lf 3309875) (lf 3309875))) (node (node (lf 102814874558611) (lf 7527109351664846848054) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341791) (lf 17247944742) (lf 4228341791) (lf 4228341791)) (node (lf 2105553) (lf 76973733199884) (lf 2105553) (lf 2105553)) (node (lf 3539313) (lf 84670314594330) (lf 3539313) (lf 3539313))) (node (node (lf 3557072901) (lf 9372081009808703979598) (lf 3557072901) (lf 3557072901)) (node (lf 119860459298954) (lf 111059332333642) (lf 119860459298954) (lf 119860459298954)) (node (lf 113643749955258445950812216) (lf 765690009897746446) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 9371783738148436525072) (lf 909817292601770020) (lf 9371783738148436525072) (lf 9371783738148436525072)))))) (node (node (node (node (node (lf 1138821) (lf 9371864802941729341456) (lf 9224317882944665042980) (lf 1138821)) (node (lf 99517413499013) (lf 9372081014206750490710) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928551710789) (lf 1157559258209747018) (lf 59928551710789) (lf 59928551710789)) (node (lf 1153058410180837560) (lf 78072573739022) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 42334217805837) (lf 7896044218846057807900) (lf 945849387618811946) (lf 42334217805837)) (node (lf 61026049810471) (lf 88520215658510) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135158293) (lf 6051225685288554807304) (lf 64327135158293) (lf 64327135158293)) (node (lf 3244301) (lf 93463052107796) (lf 3244301) (lf 3244301))) (node (node (lf 15944596496389) (lf 9372080988917983051816) (lf 111057922768966) (lf 15944596496389)) (node (lf 3825655861) (lf 1157559254720086038) (lf 3825655861) (lf 3825655861)) (node (lf 138003542139083) (lf 675616911396077580) (lf 138003542139083) (lf 138003542139083)) (node (lf 3506491) (lf 765694403380854806) (lf 3506491) (lf 3506491))) (node (node (lf 102815008776331) (lf 9371846809433940754486) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228243487) (lf 93463052107809) (lf 4228243487) (lf 4228243487)) (node (lf 892965) (lf 76973062258700) (lf 892965) (lf 892965)) (node (lf 3342711) (lf 84669777870874) (lf 3342711) (lf 3342711)))) (node (node (node (lf 11074084997) (lf 8043492068447412797464) (lf 7248166950) (lf 11074084997)) (node (lf 31338833174537) (lf 738678858701897736) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535523139655) (lf 17247879276) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727732084845) (lf 7748542316153569624078) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 112711552835717) (lf 9372080982320913285148) (lf 7919403058) (lf 112711552835717)) (node (lf 3288719401) (lf 1157536164438687758) (lf 3288719401) (lf 3288719401)) (node (lf 65426781003847) (lf 765686706262556680) (lf 65426781003847) (lf 65426781003847)) (node (lf 3293463) (lf 115454224400404) (lf 3293463) (lf 3293463))) (node (node (lf 47830836387863) (lf 8043708252224643252268) (lf 111058594136138) (lf 47830836387863)) (node (lf 12416524441) (lf 945844442769276954) (lf 12416524441) (lf 12416524441)) (node (lf 6241869853) (lf 6272568601973985820684) (lf 6241869853) (lf 6241869853)) (node (lf 3342663) (lf 82470620397590) (lf 3342663) (lf 3342663))) (node (node (lf 85837127663781805736280084) (lf 9372062982216054931510) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105535) (lf 1125993376136511530) (lf 2105535) (lf 2105535)) (node (lf 68727060930637) (lf 1125976880844750860) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473789) (lf 84670315085850) (lf 3473789) (lf 3473789)))) (node (node (node (lf 84122371432581) (lf 8043744270026546003992) (lf 115456103563302) (lf 84122371432581)) (node (lf 163831125229611) (lf 88520081440780) (lf 163831125229611) (lf 163831125229611)) (node (lf 5436465229) (lf 5534653800828964536328) (lf 5436465229) (lf 5436465229)) (node (lf 140204578693311) (lf 945838390622994452) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1216014783430770703) (lf 9371765731446508404766) (lf 7919730738) (lf 1216014783430770703)) (node (lf 1378133375436881971) (lf 141298653020180) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5973401673) (lf 74774038855688) (lf 5973401673) (lf 5973401673)) (node (lf 3522847) (lf 115456640434196) (lf 3522847) (lf 3522847))) (node (node (lf 963857191877664914) (lf 9297996778346138517550) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 105015911211163) (lf 90170758889508) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376054863) (lf 738667307253137420) (lf 6376054863) (lf 6376054863)) (node (lf 3424597) (lf 1098960780235997206) (lf 3424597) (lf 3424597))) (node (node (lf 86441664369572614550798350) (lf 9150566947541339553850) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4899512325) (lf 137449758998578) (lf 4899512325) (lf 4899512325)) (node (lf 13577380161132323012656) (lf 7748308128972945932302) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 7379400270195359711248) (lf 765702103854563364) (lf 7379400270195359711248) (lf 7379400270195359711248)))) (node (node (node (lf 11476770955) (lf 7527046286976412385308) (lf 945849385739649066) (lf 11476770955)) (node (lf 90673421238059478307602444) (lf 141296639967244) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 50033618231379) (lf 74769340989448) (lf 50033618231379) (lf 50033618231379)) (node (lf 3227907) (lf 90164517175316) (lf 3227907) (lf 3227907))) (node (node (lf 82209907356971112272592904) (lf 9150512888952648220702) (lf 1126010965704917060) (lf 82209907356971112272592904)) (node (lf 1098981675520925860) (lf 738678859641421846) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1794139) (lf 9224317867551502254088) (lf 1794139) (lf 1794139)) (node (lf 3260715) (lf 738672804811276310) (lf 3260715) (lf 3260715))) (node (node (lf 32437673631771) (lf 9298276001523035996206) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107381) (lf 17247551526) (lf 12685107381) (lf 12685107381)) (node (lf 1827033) (lf 765688905822715916) (lf 1827033) (lf 1827033)) (node (lf 3211631) (lf 84669643407386) (lf 3211631) (lf 3211631))) (node (node (lf 1319069) (lf 9372062994310682837068) (lf 1319069) (lf 1319069)) (node (lf 50033081294923) (lf 141301337702470) (lf 50033081294923) (lf 50033081294923)) (node (lf 138555110105268) (lf 9224110705267177717774) (lf 138555110105268) (lf 138555110105268)) (node (lf 7600842263873569800208) (lf 90167336009764) (lf 7600842263873569800208) (lf 7600842263873569800208))))) (node (node (node (node (lf 1089541) (lf 9371873810140984098832) (lf 90167873224740) (lf 1089541)) (node (lf 98967322140804) (lf 9372063014101892137072) (lf 98967322140804) (lf 98967322140804)) (node (lf 44535388872717) (lf 1126010966175072330) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727731871803) (lf 78070023749646) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 9887797121271134789636) (lf 9297996768450533867548) (lf 93465871220778) (lf 9887797121271134789636)) (node (lf 61026049777679) (lf 693632416597884942) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762974726248130400518164) (lf 693629116787933192) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3326223) (lf 93466407550996) (lf 3326223) (lf 3326223))) (node (node (lf 46730922074117) (lf 8855220876281263800364) (lf 115456103563334) (lf 46730922074117)) (node (lf 3825639465) (lf 738678859909857306) (lf 3825639465) (lf 3825639465)) (node (lf 138003676356763) (lf 765688905285664780) (lf 138003676356763) (lf 138003676356763)) (node (lf 3440961) (lf 765694407273168918) (lf 3440961) (lf 3440961))) (node (node (lf 6862900449933387776138) (lf 8855364996966898057270) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325087) (lf 93469293461546) (lf 12819325087) (lf 12819325087)) (node (lf 1603345246266621988) (lf 1125976880844406796) (lf 1603345246266621988) (lf 1603345246266621988)) (node (lf 3473785) (lf 909811792090808346) (lf 3473785) (lf 3473785)))) (node (node (node (lf 22541129293829) (lf 6715425574329711493144) (lf 7248314406) (lf 22541129293829)) (node (lf 97318121808009) (lf 74771354361864) (lf 97318121808009) (lf 97318121808009)) (node (lf 61028197556239) (lf 137449758998636) (lf 61028197556239) (lf 61028197556239)) (node (lf 114852675792886373586534460) (lf 78072708431886) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 7527046280383705464964) (lf 7527046288075924013086) (lf 7248330802) (lf 7527046280383705464964)) (node (lf 7583703085) (lf 141296774512654) (lf 7583703085) (lf 7583703085)) (node (lf 65426780905495) (lf 74774709846024) (lf 65426780905495) (lf 65426780905495)) (node (lf 3490073) (lf 7919403028) (lf 3490073) (lf 3490073))) (node (node (lf 1252047979033067543) (lf 9372026947921477763116) (lf 1098993765584830546) (lf 1252047979033067543)) (node (lf 33539064487963) (lf 141297579835418) (lf 33539064487963) (lf 33539064487963)) (node (lf 8389369885) (lf 675616917301673996) (lf 8389369885) (lf 8389369885)) (node (lf 3260747) (lf 1125982378402545686) (lf 3260747) (lf 3260747))) (node (node (lf 846764701413228684) (lf 7822338323837052616762) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1515697) (lf 17247551538) (lf 1515697) (lf 1515697)) (node (lf 8389500973) (lf 78068681179150) (lf 8389500973) (lf 8389500973)) (node (lf 3383707) (lf 90164651409444) (lf 3383707) (lf 3383707)))) (node (node (node (lf 110511187370117) (lf 6862900449926877265948) (lf 7919730726) (lf 110511187370117)) (node (lf 102816082649227) (lf 725164211797442572) (lf 102816082649227) (lf 102816082649227)) (node (lf 5436448841) (lf 6272523563778688778248) (lf 5436448841) (lf 5436448841)) (node (lf 1056895) (lf 738675003700232212) (lf 1056895) (lf 1056895))) (node (node (lf 113811198828687) (lf 7822257243650597011486) (lf 111055641034820) (lf 113811198828687)) (node (lf 1482805) (lf 10805100564) (lf 1482805) (lf 1482805)) (node (lf 5973385241) (lf 909801896486141960) (lf 5973385241) (lf 5973385241)) (node (lf 3227943) (lf 7919730708) (lf 3227943) (lf 3227943))) (node (node (lf 1253401) (lf 7896134300734210031662) (lf 1253401) (lf 1253401)) (node (lf 855787295844155546) (lf 90167872618529) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8523603999) (lf 738667309400621068) (lf 8523603999) (lf 8523603999)) (node (lf 3391835) (lf 738675003834531866) (lf 3391835) (lf 3391835))) (node (node (lf 122606218076311) (lf 9372062984415078187066) (lf 122606218076311) (lf 122606218076311)) (node (lf 5704818693) (lf 115459526115396) (lf 5704818693) (lf 5704818693)) (node (lf 8389599349) (lf 693632412504244238) (lf 8389599349) (lf 8389599349)) (node (lf 6346391609265000529936) (lf 90164517290020) (lf 6346391609265000529936) (lf 6346391609265000529936)))) (node (node (node (lf 13624270987) (lf 7600842270470639566876) (lf 93466407764010) (lf 13624270987)) (node (lf 95119232770189) (lf 945844441829752844) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410953392339) (lf 74771488473096) (lf 120410953392339) (lf 120410953392339)) (node (lf 3318163) (lf 90167201529876) (lf 3318163) (lf 3318163))) (node (node (lf 79724190736521) (lf 8855419026968287068190) (lf 115456640434244) (lf 79724190736521)) (node (lf 31339772796967) (lf 765700457405693974) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626341195859) (lf 1125974681821478920) (lf 67626341195859) (lf 67626341195859)) (node (lf 3391789) (lf 738672806958759958) (lf 3391789) (lf 3391789))) (node (node (lf 1270046982769180699) (lf 9371765743541136310324) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12685058221) (lf 141301337702438) (lf 12685058221) (lf 12685058221)) (node (lf 1810649) (lf 9224137725765430362124) (lf 1810649) (lf 1810649)) (node (lf 3342703) (lf 765696603612069914) (lf 3342703) (lf 3342703))) (node (node (lf 29140078370853) (lf 8855419053356566134862) (lf 29140078370853) (lf 29140078370853)) (node (lf 120410416455883) (lf 141303619682374) (lf 120410416455883) (lf 120410416455883)) (node (lf 69827109511223) (lf 909805195020779534) (lf 69827109511223) (lf 69827109511223)) (node (lf 7527091316375616405520) (lf 90167201808420) (lf 7527091316375616405520) (lf 7527091316375616405520))))) (node (node (node (node (lf 4630585349) (lf 5829873772398985314328) (lf 93463186325542) (lf 4630585349)) (node (lf 1324087980348211239) (lf 725156514947497992) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 121509793849485) (lf 1098993768604794962) (lf 121509793849485) (lf 121509793849485)) (node (lf 1702428837122097210) (lf 78072708104206) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 112710479093899) (lf 9371864809538799108124) (lf 93466408108074) (lf 112710479093899)) (node (lf 105015105904783) (lf 765700456868823054) (lf 105015105904783) (lf 105015105904783)) (node (lf 120960776315090) (lf 738665109035188232) (lf 120960776315090) (lf 120960776315090)) (node (lf 3457297) (lf 111055640870932) (lf 3457297) (lf 3457297))) (node (node (lf 46732801187861) (lf 7527109346167288709164) (lf 7919730758) (lf 46732801187861)) (node (lf 8120639529) (lf 88521021210650) (lf 8120639529) (lf 8120639529)) (node (lf 138003407790235) (lf 909804095509004300) (lf 138003407790235) (lf 138003407790235)) (node (lf 3547567) (lf 909809593067388950) (lf 3547567) (lf 3547567))) (node (node (lf 8043618171440365453450) (lf 9371900852629469298742) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325167) (lf 945849391041364010) (lf 17114325167) (lf 17114325167)) (node (lf 16712081609) (lf 909804097925365772) (lf 16712081609) (lf 16712081609)) (node (lf 3219847) (lf 909811794372542490) (lf 3219847) (lf 3219847)))) (node (node (node (lf 22541666230281) (lf 7896026202248525037592) (lf 137447141310502) (lf 22541666230281)) (node (lf 11342749833) (lf 909815644542287880) (lf 11342749833) (lf 11342749833)) (node (lf 114912858300559) (lf 141304022384750) (lf 114912858300559) (lf 114912858300559)) (node (lf 1153060609204125884) (lf 78073245319182) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1171471) (lf 8855220868584682405918) (lf 111057922768946) (lf 1171471)) (node (lf 11879702701) (lf 1157562552718147598) (lf 11879702701) (lf 11879702701)) (node (lf 122609976631447) (lf 7453250292487068925960) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293467) (lf 7382548500) (lf 3293467) (lf 3293467))) (node (node (lf 118207768879251) (lf 7600878309163263246382) (lf 134148204118124) (lf 118207768879251)) (node (lf 34638576050203) (lf 141297579900954) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832804045) (lf 693631310979350540) (lf 14832804045) (lf 14832804045)) (node (lf 3457359) (lf 82471291502614) (lf 3457359) (lf 3457359))) (node (node (lf 1302559) (lf 8043708259921224646714) (lf 1302559) (lf 1302559)) (node (lf 2105521) (lf 141301337702450) (lf 2105521) (lf 2105521)) (node (lf 69826572574799) (lf 945833992576466958) (lf 69826572574799) (lf 69826572574799)) (node (lf 6715299469142098378768) (lf 90167335764004) (lf 6715299469142098378768) (lf 6715299469142098378768)))) (node (node (node (lf 110512261243017) (lf 8043492070646436053020) (lf 93463186391082) (lf 110512261243017)) (node (lf 102266259726474) (lf 88520081588236) (lf 102266259726474) (lf 102266259726474)) (node (lf 5436416017) (lf 630578721870413832) (lf 5436416017) (lf 5436416017)) (node (lf 2105599) (lf 84666958954516) (lf 2105599) (lf 2105599))) (node (node (lf 927837191354318991) (lf 9297996769550045495326) (lf 134148203790404) (lf 927837191354318991)) (node (lf 64324987412517) (lf 17247862804) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564384981) (lf 1098953083654275080) (lf 14564384981) (lf 14564384981)) (node (lf 3375401) (lf 693636808537489430) (lf 3375401) (lf 3375401))) (node (node (lf 84628054252200188107194376) (lf 9298086850338686091310) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094124085) (lf 93469293232166) (lf 4094124085) (lf 4094124085)) (node (lf 14966972575) (lf 738667312621846540) (lf 14966972575) (lf 14966972575)) (node (lf 3408225) (lf 738675005982015514) (lf 3408225) (lf 3408225))) (node (node (lf 8191210140627843104910) (lf 9372081006510169096264) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 179226167279687) (lf 17247862852) (lf 179226167279687) (lf 179226167279687)) (node (lf 8121131061) (lf 738668407570071566) (lf 8121131061) (lf 8121131061)) (node (lf 7895918111459421437968) (lf 90167201644580) (lf 7895918111459421437968) (lf 7895918111459421437968)))) (node (node (node (lf 7453250302387237781643) (lf 8043591149838238384156) (lf 93465870909482) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 141296640311308) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119861130461395) (lf 74774709698568) (lf 119861130461395) (lf 119861130461395)) (node (lf 3449251) (lf 93461307244564) (lf 3449251) (lf 3449251))) (node (node (lf 7674566190327676371080) (lf 9372026940224896368670) (lf 7919730756) (lf 7674566190327676371080)) (node (lf 65424633258007) (lf 88520752922646) (lf 65424633258007) (lf 65424633258007)) (node (lf 50033349713947) (lf 6272532573176966791180) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195187) (lf 738672809643114518) (lf 3195187) (lf 3195187))) (node (node (lf 87421711769747) (lf 9371864822732938641460) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564735) (lf 17247879206) (lf 1564735) (lf 1564735)) (node (lf 1777873) (lf 945832893065084940) (lf 1777873) (lf 1777873)) (node (lf 3457393) (lf 945840589646479386) (lf 3457393) (lf 3457393))) (node (node (lf 2751766533) (lf 9372026966613175435342) (lf 2751766533) (lf 2751766533)) (node (lf 119860593524939) (lf 141304022384710) (lf 119860593524939) (lf 119860593524939)) (node (lf 1684412239320891446) (lf 765690006542303246) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 7600896307069098344464) (lf 7748542328248197529636) (lf 7600896307069098344464) (lf 7600896307069098344464))))) (node (node (node (node (lf 2483200005) (lf 8043483061248158040088) (lf 93466407551014) (lf 2483200005)) (node (lf 1384489) (lf 141296371138568) (lf 1384489) (lf 1384489)) (node (lf 990906280989769868) (lf 1126015366369067090) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1144052860663316666) (lf 909805195021041678) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 112710479126669) (lf 9150566931048665137180) (lf 115454224400434) (lf 112710479126669)) (node (lf 855780697969082510) (lf 88520216051726) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 48934106587207) (lf 738665112927502344) (lf 48934106587207) (lf 48934106587207)) (node (lf 3277077) (lf 134148203626516) (lf 3277077) (lf 3277077))) (node (node (lf 10182981059645284720644) (lf 9371783753541599313964) (lf 945866979670638666) (lf 10182981059645284720644)) (node (lf 16711622839) (lf 88521021374490) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029609626) (lf 1098955282677137420) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211591) (lf 82471291338774) (lf 3211591) (lf 3211591))) (node (node (lf 33537051025429) (lf 9371927874227233570870) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564861) (lf 93469293789226) (lf 1564861) (lf 1564861)) (node (lf 136355549610152) (lf 76973196804108) (lf 136355549610152) (lf 136355549610152)) (node (lf 3342715) (lf 84669778198554) (lf 3342715) (lf 3342715)))) (node (node (node (lf 9740061028098951421956) (lf 7822257240352062128152) (lf 7919419430) (lf 9740061028098951421956)) (node (lf 1342104577880981547) (lf 1157559253780561928) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 114363102478478) (lf 137449758998646) (lf 114363102478478) (lf 114363102478478)) (node (lf 69826975227999) (lf 765694402843820052) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 43433863667727) (lf 7896017198347805163550) (lf 115456640434226) (lf 43433863667727)) (node (lf 11879686289) (lf 141298250317844) (lf 11879686289) (lf 11879686289)) (node (lf 118761685926038) (lf 74771354501128) (lf 118761685926038) (lf 118761685926038)) (node (lf 3490077) (lf 111058056986644) (lf 3490077) (lf 3490077))) (node (node (lf 100615985488019) (lf 7600896323561772761134) (lf 1126034055449444460) (lf 100615985488019)) (node (lf 67623924883483) (lf 90170758414372) (lf 67623924883483) (lf 67623924883483)) (node (lf 6376087639) (lf 7748326142271943819276) (lf 6376087639) (lf 6376087639)) (node (lf 3277139) (lf 945838392368316438) (lf 3277139) (lf 3277139))) (node (node (lf 52231030431771) (lf 8043735281518988918842) (lf 52231030431771) (lf 52231030431771)) (node (lf 5167980613) (lf 134151224066098) (lf 5167980613) (lf 5167980613)) (node (lf 1648386740367253582) (lf 675618011981463566) (lf 1648386740367253582) (lf 1648386740367253582)) (node (lf 5829873768000938803216) (lf 765702101170208804) (lf 5829873768000938803216) (lf 5829873768000938803216)))) (node (node (node (lf 900812294652502148) (lf 6862945485923151052828) (lf 93466407616554) (lf 900812294652502148)) (node (lf 59926403964965) (lf 88520081686540) (lf 59926403964965) (lf 59926403964965)) (node (lf 16174948559) (lf 6051171642093026263048) (lf 16174948559) (lf 16174948559)) (node (lf 3162371) (lf 1125984577425457172) (lf 3162371) (lf 3162371))) (node (node (lf 26939175854093) (lf 8043699237328807100446) (lf 111057922768964) (lf 26939175854093)) (node (lf 93091568025198314593222676) (lf 137447141023764) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16711885013) (lf 909801898767892488) (lf 16711885013) (lf 16711885013)) (node (lf 3506473) (lf 693636813235109910) (lf 3506473) (lf 3506473))) (node (node (lf 972878685320454294) (lf 8855419035764380090414) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 8389107765) (lf 4563714081) (lf 8389107765) (lf 8389107765)) (node (lf 761945) (lf 76973062012940) (lf 761945) (lf 761945)) (node (lf 3514795) (lf 738675009203240986) (lf 3514795) (lf 3514795))) (node (node (lf 270365) (lf 8855419052257054507084) (lf 270365) (lf 270365)) (node (lf 48933166964745) (lf 10805493828) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104933028021) (lf 7748371179367729233934) (lf 139104933028021) (lf 139104933028021)) (node (lf 7527046280379342618640) (lf 90164651655204) (lf 7527046280379342618640) (lf 7527046280379342618640)))) (node (node (node (lf 24740957921293) (lf 9371765730346996776988) (lf 9002920928561263624234) (lf 24740957921293)) (node (lf 1433647) (lf 141296640376844) (lf 1433647) (lf 1433647)) (node (lf 119861130453138) (lf 6272568599774962565128) (lf 119861130453138) (lf 119861130453138)) (node (lf 3383707) (lf 7382286356) (lf 3383707) (lf 3383707))) (node (node (lf 10403111059) (lf 9371765736944066543656) (lf 137447141654596) (lf 10403111059)) (node (lf 12752191671) (lf 1157540563022135318) (lf 12752191671) (lf 12752191671)) (node (lf 104576584825608357357895706) (lf 639588120148426764) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326259) (lf 82468070014998) (lf 3326259) (lf 3326259))) (node (node (lf 120407060603027) (lf 7600896327959819272246) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341883) (lf 137449758998566) (lf 8523341883) (lf 8523341883)) (node (lf 1712289) (lf 1125976880844259340) (lf 1712289) (lf 1712289)) (node (lf 3211639) (lf 84667093516314) (lf 3211639) (lf 3211639))) (node (node (lf 10773132750418941878276) (lf 9372026969911710318676) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 119860593516682) (lf 141300801044554) (lf 119860593516682) (lf 119860593516682)) (node (lf 13872528070710259286072) (lf 78069889384462) (lf 13872528070710259286072) (lf 13872528070710259286072)) (node (lf 7822320286348798918672) (lf 9224281854147646013476) (lf 7822320286348798918672) (lf 7822320286348798918672)))))) (node (node (node (node (node (lf 1204357) (lf 8043708236831480463376) (lf 90167336337444) (lf 1204357)) (node (lf 810742502202318980) (lf 9372026973210245202010) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 42336231399437) (lf 111061479899210) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056315) (lf 78072707956750) (lf 2056315) (lf 2056315))) (node (node (lf 9887652997286160605188) (lf 8043618171436002656284) (lf 9002956957358282653738) (lf 9887652997286160605188)) (node (lf 61027123585067) (lf 1157507577135939598) (lf 61027123585067) (lf 61027123585067)) (node (lf 64327135043605) (lf 693629111956094984) (lf 64327135043605) (lf 64327135043605)) (node (lf 3211535) (lf 909820588183601172) (lf 3211535) (lf 3211535))) (node (node (lf 29139004497941) (lf 6862972516317008347180) (lf 111058056986694) (lf 29139004497941)) (node (lf 3825655849) (lf 88520753332246) (lf 3825655849) (lf 3825655849)) (node (lf 122610245066955) (lf 693631310173995020) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 765694404588814358) (lf 3350935) (lf 3350935))) (node (node (lf 120407194820747) (lf 7896125297933001785398) (lf 120407194820747) (lf 120407194820747)) (node (lf 8523341855) (lf 93469293445162) (lf 8523341855) (lf 8523341855)) (node (lf 958533) (lf 76973196476428) (lf 958533) (lf 958533)) (node (lf 3408249) (lf 1098962979258925082) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074117765) (lf 6862963498122637312024) (lf 4698177574) (lf 11074117765)) (node (lf 10920724719606218145828) (lf 88519813152776) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 52232104534087) (lf 141303619682412) (lf 52232104534087) (lf 52232104534087)) (node (lf 68727329366077) (lf 909805197302775822) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 112711552966797) (lf 6862945487022662680606) (lf 137447141310514) (lf 112711552966797)) (node (lf 3288719377) (lf 945844441963970574) (lf 3288719377) (lf 3288719377)) (node (lf 47834326425623) (lf 74771354402824) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326231) (lf 7248314388) (lf 3326231) (lf 3326231))) (node (node (lf 47832447000599) (lf 8855364991469339918380) (lf 1126010965705195594) (lf 47832447000599)) (node (lf 16711622825) (lf 1157540563290570778) (lf 16711622825) (lf 16711622825)) (node (lf 6241820749) (lf 675616914483101708) (lf 6241820749) (lf 6241820749)) (node (lf 3162443) (lf 82470754615318) (lf 3162443) (lf 3162443))) (node (node (lf 85837127663781805736280076) (lf 9372080996614564446262) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548465) (lf 1157562554597195818) (lf 1548465) (lf 1548465)) (node (lf 68727060930605) (lf 9224470992137856385036) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506557) (lf 765702099425345572) (lf 3506557) (lf 3506557)))) (node (node (node (lf 92918464454789) (lf 9372026936926361485336) (lf 1098993765584617510) (lf 92918464454789)) (node (lf 102816082665643) (lf 141296639574028) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465225) (lf 5682227753418909384712) (lf 5436465225) (lf 5436465225)) (node (lf 1153061709118423230) (lf 82470620020756) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 96217938927759) (lf 7379535385880762466334) (lf 137447141638194) (lf 96217938927759)) (node (lf 168228903354419) (lf 10804936724) (lf 168228903354419) (lf 168228903354419)) (node (lf 8120901719) (lf 74774173073416) (lf 8120901719) (lf 8120901719)) (node (lf 3309861) (lf 1126015363751493652) (lf 3309861) (lf 3309861))) (node (node (lf 963870386017198226) (lf 9371783754641110941742) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 138001528610987) (lf 141298250907684) (lf 138001528610987) (lf 138001528610987)) (node (lf 8523604055) (lf 6272631652368769122316) (lf 8523604055) (lf 8523604055)) (node (lf 3539285) (lf 82471291813910) (lf 3539285) (lf 3539285))) (node (node (lf 86441664369572614550765582) (lf 9298140900131284402234) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 5704884293) (lf 141304022384690) (lf 5704884293) (lf 5704884293)) (node (lf 13577380161132188794928) (lf 9224047654872394416142) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 7600761199080276983824) (lf 765702103988781092) (lf 7600761199080276983824) (lf 7600761199080276983824)))) (node (node (node (lf 13624254603) (lf 8043555121041219354652) (lf 93465736675370) (lf 13624254603)) (node (lf 97318390292645) (lf 88520081850380) (lf 97318390292645) (lf 97318390292645)) (node (lf 185823237144659) (lf 765686706262409224) (lf 185823237144659) (lf 185823237144659)) (node (lf 3252619) (lf 90164651393044) (lf 3252619) (lf 3252619))) (node (node (lf 82209907429036952849072140) (lf 9371873817837565493278) (lf 115455969345604) (lf 82209907429036952849072140)) (node (lf 134153036562613) (lf 1157515274254319638) (lf 134153036562613) (lf 134153036562613)) (node (lf 67626206978131) (lf 74774173548552) (lf 67626206978131) (lf 67626206978131)) (node (lf 3309867) (lf 6272631657866327261206) (lf 3309867) (lf 3309867))) (node (node (lf 50029859676187) (lf 9372062977818008420398) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107373) (lf 111061479538726) (lf 12685107373) (lf 12685107373)) (node (lf 1827025) (lf 765688907030675468) (lf 1827025) (lf 1827025)) (node (lf 3244399) (lf 84669777625114) (lf 3244399) (lf 3244399))) (node (node (lf 1319065) (lf 9372081008709192351820) (lf 1319065) (lf 1319065)) (node (lf 181424653697099) (lf 10805428294) (lf 181424653697099) (lf 181424653697099)) (node (lf 136355885252788) (lf 78068681326606) (lf 136355885252788) (lf 136355885252788)) (node (lf 8855220860888101011472) (lf 90167872880676) (lf 8855220860888101011472) (lf 8855220860888101011472))))) (node (node (node (node (lf 872488965) (lf 9372026932528314974224) (lf 1125990074984284196) (lf 872488965)) (node (lf 98967590576260) (lf 9372081028500401651824) (lf 98967590576260) (lf 98967590576260)) (node (lf 51132458639373) (lf 1157562556744679498) (lf 51132458639373) (lf 51132458639373)) (node (lf 69827243499579) (lf 909805195021025294) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 95117487743115) (lf 9371783744745506291740) (lf 1098971775352274986) (lf 95117487743115)) (node (lf 61027123585039) (lf 1157509776159227918) (lf 61027123585039) (lf 61027123585039)) (node (lf 134704738771155) (lf 9224065665972369047560) (lf 134704738771155) (lf 134704738771155)) (node (lf 3375377) (lf 1125993373518610452) (lf 3375377) (lf 3375377))) (node (node (lf 46732801155093) (lf 9297942734051098345516) (lf 115456640434246) (lf 46732801155093)) (node (lf 3825639449) (lf 141297579245594) (lf 3825639449) (lf 3825639449)) (node (lf 138003407855819) (lf 76969169551372) (lf 138003407855819) (lf 138003407855819)) (node (lf 3473729) (lf 9224137731262988501014) (lf 3473729) (lf 3473729))) (node (node (lf 8043492070650799079562) (lf 9150512902146787754038) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325179) (lf 141298653249578) (lf 17114325179) (lf 17114325179)) (node (lf 2040009) (lf 76973062275084) (lf 2040009) (lf 2040009)) (node (lf 3506553) (lf 84669643669530) (lf 3506553) (lf 3506553)))) (node (node (node (lf 40133315338245) (lf 6862999526919656341528) (lf 7382532134) (lf 40133315338245)) (node (lf 11879653541) (lf 88519813398536) (lf 11879653541) (lf 11879653541)) (node (lf 61028197523471) (lf 141304022384748) (lf 61028197523471) (lf 61028197523471)) (node (lf 139105067245789) (lf 1098956382189486094) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 7527046286980976582794) (lf 8043555122140730982430) (lf 7382548530) (lf 7527046286980976582794)) (node (lf 3288670225) (lf 88520216395790) (lf 3288670225) (lf 3288670225)) (node (lf 103367511432038939215151126) (lf 1125974681820905480) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3522841) (lf 137447141310484) (lf 3522841) (lf 3522841))) (node (node (lf 1252047979033116695) (lf 9298276000423524368428) (lf 115456640647250) (lf 1252047979033116695)) (node (lf 33539064422427) (lf 1098966830100152346) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832853205) (lf 675616917838544908) (lf 14832853205) (lf 14832853205)) (node (lf 3293515) (lf 909809593067552790) (lf 3293515) (lf 3293515))) (node (node (lf 990895282853224602) (lf 8043699252721969889338) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1515681) (lf 111061479538738) (lf 1515681) (lf 1515681)) (node (lf 7315497005) (lf 78069889138702) (lf 7315497005) (lf 7315497005)) (node (lf 3441023) (lf 909817289648685092) (lf 3441023) (lf 3441023)))) (node (node (node (lf 92919001391241) (lf 7526983236581629083676) (lf 137447141638182) (lf 92919001391241)) (node (lf 837765199746654346) (lf 1157509776025010188) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7583965261) (lf 630578717978099720) (lf 7583965261) (lf 7583965261)) (node (lf 1056893) (lf 84664945688596) (lf 1056893) (lf 1056893))) (node (node (lf 783713206245908618) (lf 8043618172535514284062) (lf 115454224416836) (lf 783713206245908618)) (node (lf 31339638579221) (lf 111061479538708) (lf 31339638579221) (lf 31339638579221)) (node (lf 8120901705) (lf 945830694041976840) (lf 8120901705) (lf 8120901705)) (node (lf 3260711) (lf 137447141638164) (lf 3260711) (lf 3260711))) (node (node (lf 13745439023113) (lf 8043708253324154880046) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004373065261226) (lf 90168611487780) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 17114587355) (lf 7748371178268217606156) (lf 17114587355) (lf 17114587355)) (node (lf 3539291) (lf 6272631660065350516762) (lf 3539291) (lf 3539291))) (node (node (lf 105014032031887) (lf 9372080998813587701818) (lf 105014032031887) (lf 105014032031887)) (node (lf 11953868503918762827780) (lf 7248314401) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 68727597867093) (lf 693632415322816526) (lf 68727597867093) (lf 68727597867093)) (node (lf 6862900443329807499280) (lf 90164651507748) (lf 6862900443329807499280) (lf 6862900443329807499280)))) (node (node (node (lf 11476885643) (lf 8855220867485170778140) (lf 1125993373518823466) (lf 11476885643)) (node (lf 103915460059277) (lf 1157540562351046668) (lf 103915460059277) (lf 103915460059277)) (node (lf 118211795902611) (lf 909801896485748744) (lf 118211795902611) (lf 118211795902611)) (node (lf 3326211) (lf 90167335747604) (lf 3326211) (lf 3326211))) (node (node (lf 97316511015053) (lf 9150566932148176764958) (lf 1126015363751493700) (lf 97316511015053)) (node (lf 34638307680295) (lf 1157518572789252118) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909905947) (lf 74774710435848) (lf 52232909905947) (lf 52232909905947)) (node (lf 3457325) (lf 7453223278585886048278) (lf 3457325) (lf 3457325))) (node (node (lf 1270064574955225115) (lf 7822257255745224917044) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12685058205) (lf 10805411878) (lf 12685058205) (lf 12685058205)) (node (lf 1810641) (lf 76970377756684) (lf 1810641) (lf 1810641)) (node (lf 3375473) (lf 7748398207562563272730) (lf 3375473) (lf 3375473))) (node (node (lf 3020234789) (lf 9298140911126400680014) (lf 3020234789) (lf 3020234789)) (node (lf 113813212455051) (lf 10805493830) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528440148023) (lf 78072573640718) (lf 66528440148023) (lf 66528440148023)) (node (lf 7896026197850478526480) (lf 90167336026148) (lf 7896026197850478526480) (lf 7896026197850478526480))))) (node (node (node (node (lf 1409392645) (lf 6862891440528599253016) (lf 945849385739436070) (lf 1409392645)) (node (lf 161631296618535) (lf 1157502079175065608) (lf 161631296618535) (lf 161631296618535)) (node (lf 120960239378634) (lf 1157559258746617938) (lf 120960239378634) (lf 120960239378634)) (node (lf 1702429936633724986) (lf 1098956382189158414) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 112711552835723) (lf 8043708243428550230044) (lf 9224471008630530801706) (lf 112711552835723)) (node (lf 855780697969082510) (lf 1157518572252381198) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 1098999269854716114) (lf 738665110243147784) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 3490065) (lf 115454224252948) (lf 3490065) (lf 3490065))) (node (node (lf 46732801122309) (lf 7600896322462261133356) (lf 137447141638214) (lf 46732801122309)) (node (lf 8120639513) (lf 141297579343898) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675210) (lf 945832893064839180) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178821) (lf 945838390623223830) (lf 3178821) (lf 3178821))) (node (node (lf 8043618172539877081226) (lf 8855401025763917086774) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325151) (lf 93465736462369) (lf 17114325151) (lf 17114325151)) (node (lf 16712081577) (lf 945832894810177548) (lf 16712081577) (lf 16712081577)) (node (lf 3244411) (lf 945840591391571994) (lf 3244411) (lf 3244411)))) (node (node (node (lf 40133852274697) (lf 8043600154838469885976) (lf 111055641034790) (lf 40133852274697)) (node (lf 828759099802157192) (lf 945844441561317384) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 122609439694991) (lf 141303619698804) (lf 122609439694991) (lf 122609439694991)) (node (lf 2089087) (lf 1125977980356378638) (lf 2089087) (lf 2089087))) (node (node (lf 25840603766799) (lf 9371729702649489375262) (lf 111058056986674) (lf 25840603766799)) (node (lf 11879702697) (lf 141297310679060) (lf 11879702697) (lf 11879702697)) (node (lf 122060287959250) (lf 765686710691774472) (lf 122060287959250) (lf 122060287959250)) (node (lf 3375389) (lf 7919419412) (lf 3375389) (lf 3375389))) (node (node (lf 100615985504407) (lf 7896026214343152943150) (lf 7919747180) (lf 100615985504407)) (node (lf 32439015923739) (lf 1125988427864424474) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832803997) (lf 6272586616372495335436) (lf 14832803997) (lf 14832803997)) (node (lf 3162451) (lf 1125982378402562070) (lf 3162451) (lf 3162451))) (node (node (lf 17044242358287) (lf 8855364999165921312826) (lf 17044242358287) (lf 17044242358287)) (node (lf 2105505) (lf 10805411890) (lf 2105505) (lf 2105505)) (node (lf 69826572574767) (lf 78072707710990) (lf 69826572574767) (lf 69826572574767)) (node (lf 7379382255796850196496) (lf 90167872634916) (lf 7379382255796850196496) (lf 7379382255796850196496)))) (node (node (node (lf 756688309946753156) (lf 8855148809891132719132) (lf 909820588183666730) (lf 756688309946753156)) (node (lf 1417261) (lf 141296639721484) (lf 1417261) (lf 1417261)) (node (lf 7583965201) (lf 630578722004631560) (lf 7583965201) (lf 7583965201)) (node (lf 2105597) (lf 945840589646282772) (lf 2105597) (lf 2105597))) (node (node (lf 927837191354310794) (lf 9371783745845017919518) (lf 7919419460) (lf 927837191354310794)) (node (lf 64324987412501) (lf 134151224066068) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564384969) (lf 74774710091784) (lf 14564384969) (lf 14564384969)) (node (lf 3408169) (lf 6272586621870053474326) (lf 3408169) (lf 3408169))) (node (node (lf 119307280507017) (lf 9371873826633658515502) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094124061) (lf 141298653020198) (lf 4094124061) (lf 4094124061)) (node (lf 17114587295) (lf 9224110704167666089996) (lf 17114587295) (lf 17114587295)) (node (lf 3440993) (lf 7748371185964799000602) (lf 3440993) (lf 3440993))) (node (node (lf 8191210140627843072142) (lf 8043708269816829296716) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 179226167328839) (lf 17247879236) (lf 179226167328839) (lf 179226167328839)) (node (lf 66528305913909) (lf 738668408778031118) (lf 66528305913909) (lf 66528305913909)) (node (lf 8043492064049366286352) (lf 90167335862308) (lf 8043492064049366286352) (lf 8043492064049366286352)))) (node (node (node (lf 1155085) (lf 9371756723147742019612) (lf 93466407780394) (lf 1155085)) (node (lf 846773498580123812) (lf 1098966829160628236) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 981902380739747986) (lf 1125974681820758024) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 3482023) (lf 4563714068) (lf 3482023) (lf 3482023))) (node (node (lf 7674638256168252850316) (lf 9372080983420424912926) (lf 137447141638212) (lf 7674638256168252850316)) (node (lf 65424633159703) (lf 88520752939030) (lf 65424633159703) (lf 65424633159703)) (node (lf 67626072694811) (lf 639588116256112652) (lf 67626072694811) (lf 67626072694811)) (node (lf 3227955) (lf 738672810179985430) (lf 3227955) (lf 3227955))) (node (node (lf 102815008792731) (lf 9372026952319524274228) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341815) (lf 141303619682342) (lf 4228341815) (lf 4228341815)) (node (lf 2105561) (lf 76973062111244) (lf 2105561) (lf 2105561)) (node (lf 3482023) (lf 84669643505690) (lf 3482023) (lf 3482023))) (node (node (lf 3557138469) (lf 9298276019115222040654) (lf 3557138469) (lf 3557138469)) (node (lf 981897982156300426) (lf 945866983227408458) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1684415537855774774) (lf 7748398200965493506062) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 7822257235954015617040) (lf 909817291930681380) (lf 7822257235954015617040) (lf 7822257235954015617040))))) (node (node (node (node (lf 4630683653) (lf 6641539518842936737816) (lf 1125993373518610470) (lf 4630683653)) (node (lf 26940786663461) (lf 725162012505718792) (lf 26940786663461) (lf 26940786663461)) (node (lf 120960038027404) (lf 1157562557281550418) (lf 120960038027404) (lf 120960038027404)) (node (lf 138555311210682) (lf 78072573902862) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 112711552868493) (lf 9298140883638609985564) (lf 7248314418) (lf 112711552868493)) (node (lf 104465417232526) (lf 88520216068110) (lf 104465417232526) (lf 104465417232526)) (node (lf 65426915254355) (lf 738665113061720072) (lf 65426915254355) (lf 65426915254355)) (node (lf 3293461) (lf 7919255572) (lf 3293461) (lf 3293461))) (node (node (lf 10182981059645553156100) (lf 7600977387255553949740) (lf 945866979804856394) (lf 10182981059645553156100)) (node (lf 12416622761) (lf 141297579507738) (lf 12416622761) (lf 12416622761)) (node (lf 6241869909) (lf 76973732954124) (lf 6241869909) (lf 6241869909)) (node (lf 3227975) (lf 82468070260758) (lf 3227975) (lf 3227975))) (node (node (lf 51129237069845) (lf 9150666024534118629430) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564857) (lf 141298653577258) (lf 1564857) (lf 1564857)) (node (lf 8389533805) (lf 1098955282677858316) (lf 8389533805) (lf 8389533805)) (node (lf 3391869) (lf 1098962979259252762) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9740205143287027277828) (lf 7896044216647034552344) (lf 111057922768934) (lf 9740205143287027277828)) (node (lf 1342104577880981547) (lf 1125988426656464904) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 999913480378728590) (lf 141304022384758) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 115457138711704186634616894) (lf 82466727706644) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1215997190170869775) (lf 8043591150937750011934) (lf 1126015363751493682) (lf 1215997190170869775)) (node (lf 16174686381) (lf 10804838420) (lf 16174686381) (lf 16174686381)) (node (lf 122060287959190) (lf 74771488718856) (lf 122060287959190) (lf 122060287959190)) (node (lf 3359007) (lf 1126010965704917012) (lf 3359007) (lf 3359007))) (node (node (lf 118208171532435) (lf 8043618181331607306286) (lf 137447141720172) (lf 118208171532435)) (node (lf 94905178124558541550600218) (lf 90168610930724) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6376087631) (lf 693631315676971020) (lf 6376087631) (lf 6376087631)) (node (lf 3293523) (lf 945838392502534166) (lf 3293523) (lf 3293523))) (node (node (lf 34636696838159) (lf 9371900854828492554298) (lf 34636696838159) (lf 34636696838159)) (node (lf 42336097181701) (lf 141303619682354) (lf 42336097181701) (lf 42336097181701)) (node (lf 1648386740367253550) (lf 675618012786769934) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 6420169578360718196752) (lf 765702101304426532) (lf 6420169578360718196752) (lf 6420169578360718196752)))) (node (node (node (lf 900812294652559497) (lf 7379454319987958022172) (lf 1125993373518676010) (lf 900812294652559497)) (node (lf 33538124898317) (lf 141296639819788) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027448465) (lf 7453124191697502322696) (lf 14027448465) (lf 14027448465)) (node (lf 3187075) (lf 90162503909396) (lf 3187075) (lf 3187075))) (node (node (lf 26939175854089) (lf 9371864810638310735902) (lf 111058056986692) (lf 26939175854089)) (node (lf 134702591025317) (lf 137449758998548) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564368537) (lf 9224281838754483224584) (lf 14564368537) (lf 14564368537)) (node (lf 3522857) (lf 693636813369327638) (lf 3522857) (lf 3522857))) (node (node (lf 7969822190145161576584) (lf 9371927869829187059758) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4094009373) (lf 10805084198) (lf 4094009373) (lf 4094009373)) (node (lf 1056857) (lf 76973196230668) (lf 1056857) (lf 1056857)) (node (lf 3539297) (lf 9224110711864247484442) (lf 3539297) (lf 3539297))) (node (node (lf 270361) (lf 9371927886321861476428) (lf 270361) (lf 270361)) (node (lf 14564270217) (lf 137449758998596) (lf 14564270217) (lf 14564270217)) (node (lf 136905641074869) (lf 738668411462385678) (lf 136905641074869) (lf 136905641074869)) (node (lf 7600833256674315042832) (lf 909817289648930852) (lf 7600833256674315042832) (lf 7600833256674315042832)))) (node (node (node (lf 42333143965709) (lf 7379535384781250838556) (lf 909820591136653354) (lf 42333143965709)) (node (lf 26941189349415) (lf 1125988426924900364) (lf 26941189349415) (lf 26941189349415)) (node (lf 1744981) (lf 675614715459846152) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 134148203528212) (lf 3178761) (lf 3178761))) (node (node (lf 14161207443) (lf 8043618178033072422952) (lf 134148338384964) (lf 14161207443)) (node (lf 12349530262) (lf 88520753250326) (lf 12349530262) (lf 12349530262)) (node (lf 121510733439179) (lf 639588120282644492) (lf 121510733439179) (lf 121510733439179)) (node (lf 3391797) (lf 82470620151830) (lf 3391797) (lf 3391797))) (node (node (lf 102814874558603) (lf 7896044233139708969014) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228309039) (lf 141304022384678) (lf 4228309039) (lf 4228309039)) (node (lf 9445732885817342951584) (lf 76970512121868) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3252619) (lf 909811792090791962) (lf 3252619) (lf 3252619))) (node (node (lf 99517413531813) (lf 9372081013107238862932) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679437) (lf 111058056986657) (lf 1679437) (lf 1679437)) (node (lf 13872528070710125068344) (lf 78070023602190) (lf 13872528070710125068344) (lf 13872528070710125068344)) (node (lf 7896107262643771342864) (lf 945846088949710884) (lf 7896107262643771342864) (lf 7896107262643771342864)))))) (node (node (node (node (node (lf 1204363) (lf 8855364976076177129488) (lf 90167873208356) (lf 1204363)) (node (lf 98967590600869) (lf 9372081016405773746266) (lf 98967590600869) (lf 98967590600869)) (node (lf 51132458688525) (lf 141300801126474) (lf 51132458688525) (lf 51132458688525)) (node (lf 69827377979483) (lf 78073244827662) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 9887797112474236461060) (lf 8855274910680699322396) (lf 945849388155682858) (lf 9887797112474236461060)) (node (lf 61026049810447) (lf 693632410155433998) (lf 61026049810447) (lf 61026049810447)) (node (lf 102762974726248130400632900) (lf 693629113969360904) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3244303) (lf 93465736462356) (lf 3244303) (lf 3244303))) (node (node (lf 46731190542357) (lf 7527055302971760164908) (lf 111058593857606) (lf 46731190542357)) (node (lf 3825655833) (lf 141297311465494) (lf 3825655833) (lf 3825655833)) (node (lf 138003676356819) (lf 738667307118788620) (lf 138003676356819) (lf 138003676356819)) (node (lf 3375425) (lf 7453250300183650320406) (lf 3375425) (lf 3375425))) (node (node (lf 120409073901723) (lf 9371864823832450269238) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325111) (lf 93467145961514) (lf 12819325111) (lf 12819325111)) (node (lf 958501) (lf 1098955282677530636) (lf 958501) (lf 958501)) (node (lf 3424633) (lf 84670314741786) (lf 3424633) (lf 3424633)))) (node (node (node (lf 90169349832837) (lf 7527046284777389129752) (lf 111055641018406) (lf 90169349832837)) (node (lf 10920724719606218145800) (lf 765700456466169864) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 61028197556295) (lf 10805493868) (lf 61028197556295) (lf 61028197556295)) (node (lf 114852675792889672658288700) (lf 945833994321805326) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6346382602072256233604) (lf 8043537107742221467678) (lf 111055641034802) (lf 6346382602072256233604)) (node (lf 3288703017) (lf 1157540562485264398) (lf 3288703017) (lf 3288703017)) (node (lf 65426781003799) (lf 74774038757384) (lf 65426781003799) (lf 65426781003799)) (node (lf 3408153) (lf 7382532116) (lf 3408153) (lf 3408153))) (node (node (lf 47832447049751) (lf 9371873825534146887724) (lf 111058594152522) (lf 47832447049751)) (node (lf 1531963) (lf 88521021685786) (lf 1531963) (lf 1531963)) (node (lf 6241820701) (lf 7748308127873434304524) (lf 6241820701) (lf 6241820701)) (node (lf 3195211) (lf 1098960780235669526) (lf 3195211) (lf 3195211))) (node (node (lf 85837127663781805736230924) (lf 7822320309438543102010) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1548449) (lf 10805084210) (lf 1548449) (lf 1548449)) (node (lf 62129722466349) (lf 738668406630416398) (lf 62129722466349) (lf 62129722466349)) (node (lf 3539325) (lf 90163309232164) (lf 3539325) (lf 3539325)))) (node (node (node (lf 110510650499205) (lf 9372080980121890029592) (lf 7382859814) (lf 110510650499205)) (node (lf 96218878664843) (lf 725162012774154252) (lf 96218878664843) (lf 96218878664843)) (node (lf 7583965263) (lf 6051162634893771505672) (lf 7583965263) (lf 7583965263)) (node (lf 140754602934462) (lf 82470754238484) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 113811198713999) (lf 7527109338470707314718) (lf 7919747122) (lf 113811198713999)) (node (lf 168229171789875) (lf 17247387668) (lf 168229171789875) (lf 168229171789875)) (node (lf 5973401625) (lf 1125974681821003784) (lf 5973401625) (lf 5973401625)) (node (lf 3162407) (lf 7382859796) (lf 3162407) (lf 3162407))) (node (node (lf 963870386419859607) (lf 7600977388355065577518) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 138001528610971) (lf 1098968479837356068) (lf 138001528610971) (lf 138001528610971)) (node (lf 6376054815) (lf 738667308058443788) (lf 6376054815) (lf 6376054815)) (node (lf 3424599) (lf 1125982378402873366) (lf 3424599) (lf 3424599))) (node (node (lf 87421577519247) (lf 9371927876426256826426) (lf 87421577519247) (lf 87421577519247)) (node (lf 46734412128261) (lf 10805100612) (lf 46734412128261) (lf 46734412128261)) (node (lf 140753663295664) (lf 6051225688587089690638) (lf 140753663295664) (lf 140753663295664)) (node (lf 8043483056850111528976) (lf 765702104525652004) (lf 8043483056850111528976) (lf 8043483056850111528976)))) (node (node (node (lf 10403045515) (lf 9371720694350722990108) (lf 93465870893098) (lf 10403045515)) (node (lf 97318390292621) (lf 909815644810723340) (lf 97318390292621) (lf 97318390292621)) (node (lf 185823505580115) (lf 74770146295816) (lf 185823505580115) (lf 185823505580115)) (node (lf 3260675) (lf 909817289648668692) (lf 3260675) (lf 3260675))) (node (node (lf 82209907429036952849072136) (lf 8043735266125826129950) (lf 115456103563332) (lf 82209907429036952849072136)) (node (lf 1098981675520925860) (lf 88520752676886) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 51133398212635) (lf 1098953083654602760) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326251) (lf 738672805616582678) (lf 3326251) (lf 3326251))) (node (node (lf 50031738724379) (lf 9372080992216517935150) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107357) (lf 141300800765990) (lf 12685107357) (lf 12685107357)) (node (lf 2105567) (lf 765688909715030028) (lf 2105567) (lf 2105567)) (node (lf 3285391) (lf 84670314496026) (lf 3285391) (lf 3285391))) (node (node (lf 1319057) (lf 8855401038958056620110) (lf 1319057) (lf 1319057)) (node (lf 181425459003467) (lf 17247879238) (lf 181425459003467) (lf 181425459003467)) (node (lf 138554908508340) (lf 78069889286158) (lf 138554908508340) (lf 138554908508340)) (node (lf 9371729694952907980816) (lf 1125990074983940132) (lf 9371729694952907980816) (lf 9371729694952907980816))))) (node (node (node (node (lf 1409359877) (lf 9298275985030361579536) (lf 1125990074984349732) (lf 1409359877)) (node (lf 30239724216359) (lf 9372081032898448162936) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551661581) (lf 115459526328402) (lf 59928551661581) (lf 59928551661581)) (node (lf 1702429936701104218) (lf 945833992576860174) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 112709673787531) (lf 8043681221830785957916) (lf 93466408091690) (lf 112709673787531)) (node (lf 91277957943850287122169870) (lf 88520215805966) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134705007206611) (lf 738665108229881864) (lf 134705007206611) (lf 134705007206611)) (node (lf 3408145) (lf 4563812372) (lf 3408145) (lf 3408145))) (node (node (lf 29139004465157) (lf 9371729710346070769708) (lf 7382859846) (lf 29139004465157)) (node (lf 8120639541) (lf 765700457674129434) (lf 8120639541) (lf 8120639541)) (node (lf 120410684874907) (lf 76970377510924) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506497) (lf 82467935895574) (lf 3506497) (lf 3506497))) (node (node (lf 8043618172539944263826) (lf 9298086854736732602422) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12819292335) (lf 909820594022334506) (lf 12819292335) (lf 12819292335)) (node (lf 2039977) (lf 76973733363724) (lf 2039977) (lf 2039977)) (node (lf 3539321) (lf 84669777887258) (lf 3539321) (lf 3539321)))) (node (node (node (lf 22541666164741) (lf 7896017195049270280216) (lf 134148203773990) (lf 22541666164741)) (node (lf 101716168319113) (lf 74775448289288) (lf 101716168319113) (lf 101716168319113)) (node (lf 100949364644900102929465358) (lf 141303619682414) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139105067245757) (lf 78073245302798) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 7527046286980775231620) (lf 6862972508620426952734) (lf 7919419442) (lf 7527046286980775231620)) (node (lf 7583703081) (lf 141296774529038) (lf 7583703081) (lf 7583703081)) (node (lf 103367511432038939215052822) (lf 765686706799460360) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3244315) (lf 111055641034772) (lf 3244315) (lf 3244315))) (node (node (lf 87421443301523) (lf 9372080991117006307372) (lf 1126015363751706706) (lf 87421443301523)) (node (lf 34638576115755) (lf 1157559254988521498) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832853197) (lf 9224047653772882788364) (lf 14832853197) (lf 14832853197)) (node (lf 3342667) (lf 82470620413974) (lf 3342667) (lf 3342667))) (node (node (lf 8117414157133615939724) (lf 9298077849736501100602) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 2105529) (lf 141300800766002) (lf 2105529) (lf 2105529)) (node (lf 68726792233005) (lf 78070023356430) (lf 68726792233005) (lf 68726792233005)) (node (lf 3473791) (lf 945846087204519972) (lf 3473791) (lf 3473791)))) (node (node (node (lf 110511187435657) (lf 7600770212876601507868) (lf 137447141654566) (lf 110511187435657)) (node (lf 95669055742090) (lf 738678858970333196) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436448785) (lf 630578719186059272) (lf 5436448785) (lf 5436448785)) (node (lf 1056889) (lf 765696601867108372) (lf 1056889) (lf 1056889))) (node (node (lf 927828394321764490) (lf 8855274911780210950174) (lf 7248330820) (lf 927828394321764490)) (node (lf 33538661834773) (lf 115459526115348) (lf 33538661834773) (lf 33538661834773)) (node (lf 5973286937) (lf 74774039003144) (lf 5973286937) (lf 5973286937)) (node (lf 3309863) (lf 7919747092) (lf 3309863) (lf 3309863))) (node (node (lf 84628054252200188107210772) (lf 8855364992568851546158) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1126004373065261210) (lf 1125990077601628196) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14967038159) (lf 738667311950757900) (lf 14967038159) (lf 14967038159)) (node (lf 3318163) (lf 738675004639838234) (lf 3318163) (lf 3318163))) (node (node (lf 105014031999119) (lf 9371864833728054919240) (lf 105014031999119) (lf 105014031999119)) (node (lf 47834058006599) (lf 10805411908) (lf 47834058006599) (lf 47834058006599)) (node (lf 68727597867061) (lf 738668406764765198) (lf 68727597867061) (lf 68727597867061)) (node (lf 7379409277394614468624) (lf 909817289648783396) (lf 7379409277394614468624) (lf 7379409277394614468624)))) (node (node (node (lf 13624369291) (lf 9371729701549977747484) (lf 945849385739665450) (lf 13624369291)) (node (lf 97318390243469) (lf 88520082161676) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410819158163) (lf 945830694041583624) (lf 120410819158163) (lf 120410819158163)) (node (lf 3350935) (lf 90167872618516) (lf 3350935) (lf 3350935))) (node (node (lf 97316511015049) (lf 9298140884738121613342) (lf 7382859844) (lf 97316511015049)) (node (lf 30239992635415) (lf 88520752775190) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909840411) (lf 5682236762817187397644) (lf 52232909840411) (lf 52232909840411)) (node (lf 3506477) (lf 7748371183765775745046) (lf 3506477) (lf 3506477))) (node (node (lf 1270064576834273307) (lf 7896044232040197341236) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12684992669) (lf 17247862822) (lf 12684992669) (lf 12684992669)) (node (lf 2105565) (lf 76970511974412) (lf 2105565) (lf 2105565)) (node (lf 3408241) (lf 765696606296424474) (lf 3408241) (lf 3408241))) (node (node (lf 29139809902597) (lf 9371927887421373104206) (lf 29139809902597) (lf 29139809902597)) (node (lf 120410282221707) (lf 17247944774) (lf 120410282221707) (lf 120410282221707)) (node (lf 69826975031351) (lf 78072707858446) (lf 69826975031351) (lf 69826975031351)) (node (lf 9371765723749927010320) (lf 90167872897060) (lf 9371765723749927010320) (lf 9371765723749927010320))))) (node (node (node (node (lf 2483134469) (lf 7526974227183351070744) (lf 93465736462374) (lf 2483134469)) (node (lf 161631833489447) (lf 725157614459142152) (lf 161631833489447) (lf 161631833489447)) (node (lf 990906280989769868) (lf 115459526410322) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139654890217690) (lf 78073244975118) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 86321394720901) (lf 8855364982673246896156) (lf 4698177586) (lf 86321394720901)) (node (lf 104465417232554) (lf 88520215904270) (lf 104465417232554) (lf 104465417232554)) (node (lf 134155184308437) (lf 7453223270889304653832) (lf 134155184308437) (lf 134155184308437)) (node (lf 3522833) (lf 7248166932) (lf 3522833) (lf 3522833))) (node (node (lf 10182836931263069331460) (lf 8043618180232095678508) (lf 7919747142) (lf 10182836931263069331460)) (node (lf 12416639157) (lf 88521021358106) (lf 12416639157) (lf 12416639157)) (node (lf 8191345281055680184474) (lf 76973061865484) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3342661) (lf 82470620250134) (lf 3342661) (lf 3342661))) (node (node (lf 1286173) (lf 9298122883533751631926) (lf 1286173) (lf 1286173)) (node (lf 516145) (lf 93469293772842) (lf 516145) (lf 516145)) (node (lf 16174882985) (lf 945832895481266188) (lf 16174882985) (lf 16174882985)) (node (lf 3277179) (lf 945840591525789722) (lf 3277179) (lf 3277179)))) (node (node (node (lf 40134926016521) (lf 9371765728147973521432) (lf 7248330790) (lf 40134926016521)) (node (lf 1400875) (lf 1157540562082611208) (lf 1400875) (lf 1400875)) (node (lf 122059751022794) (lf 1126034058066739316) (lf 122059751022794) (lf 122059751022794)) (node (lf 69827243729007) (lf 693636807732150292) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 43432789811215) (lf 6715425577628246376478) (lf 115455969345586) (lf 43432789811215)) (node (lf 11879702673) (lf 88521021014036) (lf 11879702673) (lf 11879702673)) (node (lf 999917878962176150) (lf 765686710825992200) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3391773) (lf 137447141326868) (lf 3391773) (lf 3391773))) (node (node (lf 118208171548823) (lf 9150404811357684154414) (lf 137447141654636) (lf 118208171548823)) (node (lf 67623924949035) (lf 1157562553523453978) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353229) (lf 693631311784656908) (lf 16980353229) (lf 16980353229)) (node (lf 3195219) (lf 909809595349286934) (lf 3195219) (lf 3195219))) (node (node (lf 52228882915351) (lf 9298086856935755857978) (lf 52228882915351) (lf 52228882915351)) (node (lf 9445588753034933305504) (lf 17247862834) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 62129856700463) (lf 78073244581902) (lf 62129856700463) (lf 62129856700463)) (node (lf 7526956208386795044880) (lf 1125990074983694372) (lf 7526956208386795044880) (lf 7526956208386795044880)))) (node (node (node (lf 900803498022609028) (lf 9297870667660967264284) (lf 945849385739501610) (lf 900803498022609028)) (node (lf 26941055131661) (lf 765700456734605324) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448525) (lf 630578722541502472) (lf 14027448525) (lf 14027448525)) (node (lf 2105593) (lf 84669643309076) (lf 2105593) (lf 2105593))) (node (node (lf 1187857) (lf 8043681222930297585694) (lf 137447141326916) (lf 1187857)) (node (lf 64324987297813) (lf 141303619682324) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384921) (lf 1125974681821151240) (lf 14564384921) (lf 14564384921)) (node (lf 3424553) (lf 693636809342795798) (lf 3424553) (lf 3424553))) (node (node (lf 119309428007063) (lf 9150548926545760272430) (lf 119309428007063) (lf 119309428007063)) (node (lf 8389107771) (lf 10804936742) (lf 8389107771) (lf 8389107771)) (node (lf 778333) (lf 765688905285812236) (lf 778333) (lf 778333)) (node (lf 3473761) (lf 738675008532152346) (lf 3473761) (lf 3473761))) (node (node (lf 1318945) (lf 8855365009061525962828) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 134148203773985) (lf 1646665) (lf 1646665)) (node (lf 8389566517) (lf 738668408912248846) (lf 8389566517) (lf 8389566517)) (node (lf 6420241635954756255760) (lf 90167872733220) (lf 6420241635954756255760) (lf 6420241635954756255760)))) (node (node (node (lf 15944059559941) (lf 7527091322972686172188) (lf 7748542331546732412970) (lf 15944059559941)) (node (lf 846773498580123788) (lf 1157559254048997388) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 117661972979858) (lf 6051207670890045292552) (lf 117661972979858) (lf 117661972979858)) (node (lf 3514795) (lf 115454224154644) (lf 3514795) (lf 3514795))) (node (node (lf 7674638256168252850312) (lf 7379508369780556333096) (lf 134148204118084) (lf 7674638256168252850312)) (node (lf 93696104730989123407757334) (lf 141297311072278) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626072629275) (lf 639588117464072204) (lf 67626072629275) (lf 67626072629275)) (node (lf 3277107) (lf 9224110709665224228886) (lf 3277107) (lf 3277107))) (node (node (lf 120407194837147) (lf 9372080995515052818484) (lf 120407194837147) (lf 120407194837147)) (node (lf 4228341807) (lf 10805493798) (lf 4228341807) (lf 4228341807)) (node (lf 1777825) (lf 76973196328972) (lf 1777825) (lf 1777825)) (node (lf 3506545) (lf 84669777723418) (lf 3506545) (lf 3506545))) (node (node (lf 3020201989) (lf 9372062995410194464846) (lf 3020201989) (lf 3020201989)) (node (lf 113263389532298) (lf 111061479817290) (lf 113263389532298) (lf 113263389532298)) (node (lf 2039929) (lf 765690009226657806) (lf 2039929) (lf 2039929)) (node (lf 8043618164838932889616) (lf 909817292064899108) (lf 8043618164838932889616) (lf 8043618164838932889616))))) (node (node (node (node (lf 4630814725) (lf 6862900447727854010392) (lf 4563812390) (lf 4630814725)) (node (lf 31338833174565) (lf 1157507576733286408) (lf 31338833174565) (lf 31338833174565)) (node (lf 120960239378572) (lf 7382859809) (lf 120960239378572) (lf 120960239378572)) (node (lf 139654822838458) (lf 78072708120590) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 95118293049477) (lf 9371927859933582409756) (lf 7382532146) (lf 95118293049477)) (node (lf 104465350082702) (lf 141296774201358) (lf 104465350082702) (lf 104465350082702)) (node (lf 48934106488855) (lf 738665113598590984) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211543) (lf 4698177556) (lf 3211543) (lf 3211543))) (node (node (lf 1237015) (lf 8855355984270085161004) (lf 945866980341727306) (lf 1237015)) (node (lf 12416622745) (lf 909815645750247450) (lf 12416622745) (lf 12416622745)) (node (lf 6241869901) (lf 1125976880844013580) (lf 6241869901) (lf 6241869901)) (node (lf 3260743) (lf 909809593067536406) (lf 3260743) (lf 3260743))) (node (node (lf 33537051025421) (lf 9298239977124063477814) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564849) (lf 1098971778372239402) (lf 1564849) (lf 1564849)) (node (lf 7584194637) (lf 76973733675020) (lf 7584194637) (lf 7584194637)) (node (lf 3416479) (lf 84670315069466) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740205152083120300036) (lf 8043618169236979400728) (lf 111058056986662) (lf 9740205152083120300036)) (node (lf 163830319906859) (lf 725157614727577612) (lf 163830319906859) (lf 163830319906859)) (node (lf 122059751022734) (lf 5239505895649074839560) (lf 122059751022734) (lf 122059751022734)) (node (lf 115457138711704186097745982) (lf 82467935666196) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1216014782356914191) (lf 7896026205547059920926) (lf 7382859826) (lf 1216014782356914191)) (node (lf 11879653521) (lf 17247289364) (lf 11879653521) (lf 11879653521)) (node (lf 122060220809366) (lf 909801896485994504) (lf 122060220809366) (lf 122060220809366)) (node (lf 3408159) (lf 115455969345556) (lf 3408159) (lf 3408159))) (node (node (lf 118209782210711) (lf 8855274920576303972398) (lf 118209782210711) (lf 118209782210711)) (node (lf 103916399583387) (lf 90170758561828) (lf 103916399583387) (lf 103916399583387)) (node (lf 8523604059) (lf 693631315811188748) (lf 8523604059) (lf 8523604059)) (node (lf 3342675) (lf 945838393039405078) (lf 3342675) (lf 3342675))) (node (node (lf 86441664234464075638292494) (lf 9371909862027747311674) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 5704851525) (lf 10805493810) (lf 5704851525) (lf 5704851525)) (node (lf 1648379043718479918) (lf 675618013994729486) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 6715317483540607893520) (lf 7453250307880231714852) (lf 6715317483540607893520) (lf 6715317483540607893520)))) (node (node (node (lf 9597722763) (lf 8043537106642709839900) (lf 93463186538538) (lf 9597722763)) (node (lf 59926403964941) (lf 76970377617420) (lf 59926403964941) (lf 59926403964941)) (node (lf 16174948557) (lf 639585921125171208) (lf 16174948557) (lf 16174948557)) (node (lf 3195139) (lf 765702099425329172) (lf 3195139) (lf 3195139))) (node (node (lf 26939175837705) (lf 8043708244528061857822) (lf 1098989367538040900) (lf 26939175837705)) (node (lf 134702859460773) (lf 137447611514900) (lf 134702859460773) (lf 134702859460773)) (node (lf 14564270233) (lf 945830695786921992) (lf 14564270233) (lf 14564270233)) (node (lf 3195179) (lf 693636813906198550) (lf 3195179) (lf 3195179))) (node (node (lf 972878685320454280) (lf 9298239972726016966702) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107757) (lf 8657600550) (lf 8389107757) (lf 8389107757)) (node (lf 106390194915959185433296928) (lf 76973733101580) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3539301) (lf 84666959052826) (lf 3539301) (lf 3539301))) (node (node (lf 270353) (lf 9372026965513663807564) (lf 270353) (lf 270353)) (node (lf 118761216090248) (lf 111061479538758) (lf 118761216090248) (lf 118761216090248)) (node (lf 139104664330421) (lf 738668411596603406) (lf 139104664330421) (lf 139104664330421)) (node (lf 9371720687753653223440) (lf 945846087204765732) (lf 9371720687753653223440) (lf 9371720687753653223440)))) (node (node (node (lf 42334217707533) (lf 7527109337371195686940) (lf 9224281857446180896810) (lf 42334217707533)) (node (lf 34637770743847) (lf 1125976881314611212) (lf 34637770743847) (lf 34637770743847)) (node (lf 64327135158341) (lf 7453160220494521352200) (lf 64327135158341) (lf 64327135158341)) (node (lf 3211529) (lf 7919157268) (lf 3211529) (lf 3211529))) (node (node (lf 14161240211) (lf 9371864816135868874792) (lf 1126034055449444420) (lf 14161240211)) (node (lf 104465954168982) (lf 141297311383574) (lf 104465954168982) (lf 104465954168982)) (node (lf 138003542139091) (lf 639588120819515404) (lf 138003542139091) (lf 138003542139091)) (node (lf 3424565) (lf 82470754369558) (lf 3424565) (lf 3424565))) (node (node (lf 120407060603019) (lf 8855274924974350483510) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228309023) (lf 93469293297706) (lf 4228309023) (lf 4228309023)) (node (lf 958573) (lf 909804095509397516) (lf 958573) (lf 958573)) (node (lf 3277175) (lf 945840589646626842) (lf 3277175) (lf 3277175))) (node (node (lf 95119098552453) (lf 9371927891819419615318) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535388921869) (lf 111061479833674) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712114393) (lf 909805195020877838) (lf 16712114393) (lf 16712114393)) (node (lf 8043681215233716191248) (lf 945846089083928612) (lf 8043681215233716191248) (lf 8043681215233716191248)))))))
set_option maxRecDepth 524288 in
private def p30769 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x484e0af88368d5b19e43565211855e1712907c1670c162cda906c56f076a0ea40d8520b87520e8c2eb834ea4132e64611828316dd481e5f98427186548160338194a40711a439dc0010e761d9c3334791838e0632363c6c70cfb1e4433e52018caa194c30b85110bad464e368919307a547fe1779186a3fb03fc0338008a3f713c423351f98a6205fc0d741838716060c0e951f7857207f411a51f58c9e131429d855e82fb0e8c2b381d282f305f40bc8008a3e7078c0d651f18abe18f43d48750a3df0db40f1817b035947b60308008a3d71c6c1e9419183fa0b820c7c191000e063a531ca6114c60eda8f4c5670ad20eda8f3c533082d2aee55d8ab9076d479638483988dcf1b9c8c983d0a3b347641cc51e3866e0b2252ec6790eb91a7e52e869ea3c319cc3c351df83c614e405281aea3bb1e7c3a047598cee1d642af51db8dda1dd43d151d98e0e1ea63d587a8a3af1e4c34f51d58f3e1bf28e9c73916a31df43574a5186724142527ca51149e0eda139c2b906d607f41394b4f969e2d441db46ff83ca05742ba83b68d73069c16d86b90f121bfa8e8c0630011473e19a8e5e85c707f41b582e282b307940ac4abf801e004c73a4abd957a2afc1db51cd97022dfc1db51cb96a62d541db4c15982a1a7a8e4c7670dc52b0e5608ac3076d05760f2815ca38f10a486651c594121ce28e1c74f0f3147068dd871ca37f451c39351bd81861b2c8ddc77d0d0d19861e8871b0cc21c9c1f246418c9619028dcc79f0d6d46de32885c307321dcc3ba870ca36b1e7c3b747958e721df43ca476d80c609ac05347318eda1eac3985165a2ca0f9a8abc28122ae08fa8d9c6cd0d431d9c35051b18cb2195432989f90b6a27c28d7c28305162a528d6c6590caa194c4b389610b4625228d5c5790ade00248d4c021083d463e8c783d0a34f1d3c39051a58502090a8d1c01523432f8c000919fa2ce1aba8cec1b302e119be33786e6a3371b94334c0010cd619a28ccc3e922ca090a8cbc66f0da1465636883d5232719bc39146858f261a128c3d1870431464617891850cb9463e390874f0d9d46361e8871b0cc21c9c1f4518b985e0f528c4c4a322e70f542348c2f8e3630563c9873694131df439445d78caa194c2eb86168cbb0bc416445d78bae19745048bbc97d7066400a808a941315fc5db465d8cba195432b85e113eb15d42b784928d331e4434c45d78cba138c32a86530c320c9c2eb89f513ee305450482f118312f8e0cc816e9413195432b85e305960b0c37986610d921c6c504498b8b7216d44c54a09875e0e8c17d8be293ef195c32a89f708d2119c23e85e1186a128c5f549f78cae195439e866b0df20b2416382f10596178c61a49f58cae19546088c2f0bc2178c23e82cb1259175e19384e322e6175c6188be713c30bc42518b4892c7173c2e6892d858e2b1c233480f8e9e1cf22ebc32722e6138c2eb86f90cd61cf4233847f0afe2f4a2ebc3a907460d2c193856f0ace145c32c86570caa194c1d982c722e2175c2e98a09141e16d42d9896313ea091414e80c707d624b440789e100fe169c53889f7168945ee3b3873aa2e730441d783a305f6306417882c90de61984364871b17c7196432b865317c6085c10c821b0b360f5c1e885b70b7226828acc6590cae194c4d1899d0b6626328aac21b042d300e141823e97ab30d42bf8c28969311a41648ac78e7a1d3c37c4a778516086252ec7930de51c96618842717dd197632a86530c3214348aa8a77176e2c54271865d22f645dc2bf8bbc8cbb2ebc32b865514ba10241f387250cba1a642bf8bbd0bc2178c23e82cb158e2cbe0cc8015023929de28686550ca618648aa8bd509c645cc8ac850d0caa194c30c915517aa138c8b98b4922f60ebc1d182fb0ade15e420d83a9076a06bc2bf8b2f180629dc56b8409033221da8c3c6c90cc21bcc164515985e245628c0c6590cae15e42ba83df0b3545fe2ba856f092d2f568aa84e317aa45cc1938b4922f6195c32a8575076a0ebc2f085e308d611bc165917f2302000c1018023049e057c13d918705d20bc41778145160d461e16191858432451c379518184120924004517f859615e42b3821b03fa45fc1278069087a46041789183858a1bcc33086c9042d46062b785790836301c5588a7b08560a2c2048946a2ff0c9c13d82150d92198437982c6a2fb0bbc583517b8af215bc20a89f6969345dc2bf8583169145ce5fd832722e60ff48bc89f714e210145e949f78ade0ed41d48063004a09ac4fb5179968a45dc2c38c24a2ef195c32a83af075245d617085e2a2e7195c32a83e70e52199437a917322ea30942f182cb058d45d632b8655058e174c2eb89e0a2e715e42b78414a2e30b4c163516f85aa0b1a340c7910d012f565ea8c22a2db1d9c37b516b87ce45a6000872922cf1df433149f7835a02ba4b2c5ef12c9257e2f689f6921b196432a895f1219459637291638e9e1cb28b0c40307cd457e21383e922bb0f548a787268e2b1e4438a4bd58b022f528adc04b02bd257e32c86550b4e16bc4af490d921a168c48551598afe30d28abc6df0cc21b2410a515587520e8c1a551538036098420481990115454602f8008a29f1e4c38d46e18efa1b828a6c2832282452e10c91498dbe451e3c986c8a28b109c1ea514396020a0c57651418506090a89fc2830431) (ReplayFast.packedGroup 6 0x194c6128657141e17444fe480382a61dcc0d3477b8bea1bcc37ec7930ef51bb62328ac705891bae030817c8dab1b3435cd16d0589155e119820a8663196432a86530662155c5064697976e30a41d783a311f5171632b86550ca6283c2f68a028aaf169c49743318cb2194c198435f978245f45bc435b8cb2195c2cd43318b4616bc49541758cb2194c4ef865513ca16740ba917885b30bbc0bf41778ca619644ef865513ca0ea41d9817504f224842d28b45075e2b4c0bb8bb6851b19e434b417785c20b444b94175851a00940ba82090ca60a3432a89e50cb2277c1d983a304d60a5c4a4859d241105d6146807503d2194c32b89e30caa279432c89df0c9205d44e784cd08a205dc49081fd12e6173c1ad830f0bfa1e1433886fd05b221ec0dfc6570caa178a0bbc2ab0b4a0d7c13185c5236a1baa0bac28d00ea07a4329865513ca19644ef81770052014440181df05621154074868f0ce21bac0ba897303fa24842d2835f04c505d6329817700a6210402888030cae278c32a89e50b9e05d20bbc6530cae278c32a89e5075e0ea40bb85c90b9e0b944b94177851a009403a81e90cae194c4f1865513ca15e42ba83b507660ebc0bb880301ee017c0df8893015e14ac1b081fd12e60c3c19881050da90cc60ed86b8837f15e41d983b501ee02cc146807503d2194c32a89e50cb2277c32485750ade0ebc1d4809912420aac2d2835f142228e413186e90dda19ec33a86bd0f46057c56981ad0c5621040a681610aae2bfc0df81c711b905de14680250ade0ed41d480d702ee07f405880ab037b01840d641778ca615d41da83af12e61b540bac6570ca6278c187865513ca0d6c32c89df0562077c146802503d219242b783b5075213440de8105112606b447f86710dfa1e7416c817507321c2c33987870bf905d6329865513ca192448888dd02ea05dc4d889dd0662148431349118ca60de40bc89b091ff195c32989e3061e230e324878b8f0a17f20dec6570ca6278c268830f0caa27941ad865913be115415881df051a01d40f486490ace0ed41d182db0dfa19c434786a70e1203940a783990166047c0de81d511b91dc616d91d50d4d0a36329856f076a0ea414688c30362224a146c6530cae278c32a89e50b960a32311c6550ca62edc5ac8623178a18641a485d6851b196432b865313c623fc189859b03d2194c32a89e5075215bc1da81b111260d8429581db0aea0ebc3c58803051a00a401986d582be2102146c6590ca6277c22a82af0caa279432483b3074608a436a86d70ce219cc3ce86910e161dc431580e70732170c059828d053a46b23c5c6590ca6277c157865713c619242bc83b5076603e4014804f0452210436c84d10cea1e2c2fe48c38ca6230c4b9865513ca19644ef8579076a0ecc0fe82010466248407c86dd1005230e32b865313c619544f282cb0b9e230c2f18c2491f721d45b748c38ca619544f286590b3a277a43dc3af07462dd461a887585f620de178817e8ee71adc3cf86a68edf19d43b9420387660ea43b782030fdf008413c476f8af20ed41d983a900121dbc0fe8059011a03d403482768edf0ecc1d4827900c609d236ec19704aa169403d80b114e114a6086810710e903160628966877319e436e417f82fe45fc1dc417f8ca619644d08657134626444c184cd08a219544d286490aea15bc1da83af075217242f187ef12220aac2d2835f0b8a1dbc3b886710ce61e743c3862b0bfa14ac2908529062a21ec4cd8987106e06b48f7815f02fe46aa3f7c6570caa19644c885e30b360ebc1d481908773195432989a50cae268c4c985cd0cb226844c889830af215bc1d783a90772261c20f8075243630942d28911013a02943f7887b11860c4c187896b11f50ee62d183b917a5487e2db8c2292d725ac0fe82e69323264401491818b22460290dc6570caa1782461c6550ca626941b0852b0cb2268422a82b103be195c4d18649076a173426485fd0f0a1e1c33886730d6e1a443aa81a501ca157c0b081b9016605f4461521380de00224c8c6530cae268c32c89a10caa26942bc85750ade26442d285a31222261c9099223082a107c0328075013a02943f7887b03be0ac4295836124361a3c33886b7034a069c90f8493098a13444cc883708da46ac91052138ca6195c4d18575076a0ebc18a922b2425488e32986571346264c32a89a50b9a488c2f08a3aa447194c32b89a31326132432a89a50b9a19242fe87870ce61a4432c89a11322168c4c385a5122215e42b79223083e486e03a809d0fde077c90d49918ca6195c4d18659134219544d286491472488c4c887710ce61e1c91592291326173426485fca453194c32b89a3147248ac32c89a1244626443b886730dae2f4c91484d1106e014c47d858904511c5638a8718a4570c4c18a88fb00a620da914ca390ca619644d0922313221dc433987870cae268c32485750ade489e2fe92258b92125a4c8c6530cb2268432485790ade159c2e2844d088e11544c389910fde107c075843ea4470abc15888fb00a21fba910c575076a0ebc0af521f82c2194c32b89a30cb2268432a89a50c9215e42ba856f076a0ea424b81ad0b9221ec2fe921703321e1c2d285a30ce624444c38691083e02743f7921d8562486e22a80e8a4330ac422a85c4a42f0d8429585fd0c561e1490ac79f0f39)) (q (ReplayFast.packedGroup 6 0x19642bc83b3076a038407c880d0d6e1954506852b03b615bc06e80db81b6069a06ec6590ca615d41da83af020e0372097c6530cb215e41d983b501c203e44068575075e285401a80dd82be211206dc07d083e05da064c6530cb2076c32b8a0b0c9215d42b786a70f0a032442284d1062a053c083922713f503262ba83b5075e056c07086530cae19642bc83b50766032440680f9009a013c2cd40c98ca6195c32c8a0b01ba280406d897502660324189812f12010326329865901b625d406e8a010e12076c32a86530cb228341b086490f0a195c50584c502660e643a98575076a0ebc1d4815f0192008c17385c90bf903261d786530cae196450584c50c920ea4064800902620b942e485f88193194c32b86591416131432a8a0d0a56076c0708649019223cc2a3855f089e23740bb40c98cb2194c2b383b5026a05fc1ba837d139225840648182825f0ed41d7857502be00a432986570cb2282c26287530d1e1954506852b03b61924029804913a2114c2af91f501ce151c50280b311e604bc0be8185001104ce32c8653075e0ea415682a91202064449540dd8ca619643848655141a0d840ed86571416192409b8133027223cc0bf830906fe0e64329865901b625d432b8575076a0ebc0af80dd02ba2034026859a82bb038432c8653055a0aa41528901125625840248273048e002206ec6590ca6013c029880d055a240206dc7090d7e1a9c32a86530cb228341b081db01c2195c50586490af20ed41d9830f0cd6211435d8559098a133450089d111f604dc09c88f302fe0dfc1cc81c5016603d440680dd0cb2194c2ba83af072e0ab406d8901038a014c479813702b9037632986590cae282c35d84cd13a2131450085590d4e19ac422830f0e121afc32a8a0d06c2076c0708649149204dc09c88f302fe0dfc1cc81c5055a0374480805314291aee32986590cae282c1878655141a173c46146a98c9217f2098c6530cae19645058133026228042f6817e8cd70c3c0ed84d1020a053a332c1dd0a5604140d345298eea1b6216cc1dd100506f607d91ec82e71e24354413d8e160e6209dc3b500be1baa071c56f076a0ea40b981ac81c319643298657141619ac07080e3001203ec0de88f3027604f40bf8a010bda2ccc5bc8bc10bae482c61e8339139106f6329865901c219ac0718009037a211416c85c90cae282c18a84d10c9214a42dec6710f1514a632a86530cb228341d480e10cd6038c00480fb0ade0ed40d688a106c214ac0de884505b2172407e81dd00ea19242b386b70f3a069431381650c0a146450240e38cb2194c1da83b30746018c02f80610cca0a540be896111e602d4406808f011a05d41988b9901c62dba16cc6550ca619645068657141615d42b783b5075e0ea407e80fb05ca12540d6897513f614a42e78ad681c319ac3298659037a21141d783a901c216f4332800905b20b94236c6590cae195432985750ace0ebc1d182f90bc205fc0928a0108da12da16cc6590cae195432989750bc619543298659141a195c50585cf05b119de1d783a905cd19ae2bc857507660ebc0128021046a0f7c1ad46658caa194c32c8a0d0ade159c1d483a300c6017c03080651522175c1a8851b156627243058a048b7b03843298659037a21142b383b5075e0e8c05981d511e6112609082f902fd038e32c865307660e8c0598281052a2582070cae90cb2194c1d983a301c22a1407182950d762bb2071c6530cae196450581bd108a0c5426881dd0caa283432483af0752038c01481510d5619dc3c689210bf9038e03183a301c20ecc14e88fe81c32ba457b80e104f6038c3808949004a09ac1048b010436085436586650eca16f2071c0b30ca6195c32c8a0b037a211418a84d103ba01d4014802101d60544406805500ae1aa410d83d70ce6085434886cf01c619ac224872107a125261d183b3052d038602f8ae90ca619644b080e111fe450a070c0b30ca6195c32c8a0b037a211418a84d103ba01d401480eb02a2203435482a50ce61a4407048ff8e0209ac1274701943e2ba432c865307660ebc11a8ae50442240235dc28112c119ee0ee815301d21aa43c48690837b23ec0de82f7823e19643298655141a195c5058649025e23fc099813101fa03ec47988a1140205fc26285ed06120dfc5998c19178205940b18963139217e4905878f05ee19e438041bd922223ec08f80750cb2194c1da83a907460024031805f00c201940de817d114223cc4a4897302fe04e4500854712d619ea35ac28716e519ee32a86530cb228341b0852b03b619241d483a3034a1ad435d867b0cee1af43d281c10c4e0de43028351139125ce32a86530cb228341b0852b03b619242b7856706fe25cc0d286b50d7619ec33b86bd0f4a070431385410c0a146c50249738ca619641d483a312d7058c1a589c89293194c32c8655141a195c50583af075224862e485cf05ca25d2488c575076a0ebc010815e91ff15bc1da83a911f603ec0d641bd8ade0ed41d481bc91f70ed41d7857502b5237632c86530af215bc1da83b30752105c1f7806b00de0fb450280f5035e05f44f9880d114223cc05b81651519224e3ad86aa90832d8c5c6828317cd1d460358008834f0d840d342d9977a2dd41d783a316060be416c469390821d4233ac6750d251d3633c874c90831eac35e45d18caa) (ReplayFast.packedGroup 6 0x195432980470aea15bc1d783a905ce25dc1018ad7021a08020c8c6530caa23ec423856707460ed40ea88f503222b92101c6550ca6159c1d183b503aa23d416b8ab50323195432985750ace0642100c49713f906fe21f829d0caa194c4fc80c912ce16dc32a865313f2259c05c8aae818b1ddc029c75b0d29012e158845501c9011e2e486550ca6195c5078649076a15d42b78567075e0ea41d180c5005206fc0d888a303b6011c423831509a217f43c6875b0d56054408f84bd05fe0e5a023c6550ca60ea42b783b5037e06c445181db018a012c02380290cae283c2bc8575075e056c02780531022240c2f08313092603f4004820100fa279417b91e68403032422a82b10af215bc1d983a901d21a543ad86db045207a413c841f025d06fe062804b008e00a432a86530cae283c0648649076a15d42b783b3075e0e8c03a81bf108e056c02780531022240c2f081df05621154189849301d203f434a80090eb6018c02f86db0eee0a5411385c3235e259a0dfc075018a00a42e486550ca6195c50780c90c92077418a84d10bfa1e1c3c48691037e487440841bf8caa194c32b8a0f09a20c54062802903ba172432485fd0f1a1d6c3558151023e0ed42ba8567074603ac0ea88f50323048c25e8a028097031432a86570cb20ebc1d4859b046645d2023c0c50052172432a86530cae283c06486590c920ed42b783a9000a00840df81b11146076c02389d30b3611442668049008a211c4088315056217f43c387890d2203a403d8203125d011e32a8653075215bc1da80210362228c0ed80230052172432b8a0f019219241d9804b008e211c408831509a20ac422a85fd0f0e1e2434880e900f609e449740c5a30219543298657141e17241da83af0aea057c42383150c9213442fe878d0eb61aac3c387890e1619642b383b30746274c2cd85e3046a47dc100892f05f61a5c4d2833113ca031425e837c818b195432989a501920aac32b8a0f108e134418a81dd0c920ed42bc85750ace0ecc08f8151006a204407c80f7011e026c00488a301fa0d7425a8191018a051a1cbc37d13490bde32a8653076a15bc2b383a9074601c403583ef00de0d2c0e981af139a186c17b88a2825f04bc0ba437d8caa194c2e2837d14050dfe03e817486fb0494583427384e6227c446816910b109ce13988d502ca271a1bac589149d0a96152837506720cec5c04375974a0cd45e2435b82d22cda187c6790d850bde3298273054b2c4459b8337162903860ba833101c109ce0b3816311e1069627b89ee83470ea40c2c3b304ed0576329815d10dd05de19d824082bb1954329896712ba483c4a2413582ce2cda070c65307660ea4538827701bb03743e480830fbd037603e807f10cd032632c86530ade0ed41d480e1019206c445040c981c2194c32c8579076a0ecc1d783a90746032408f80dd01f21bfc4068845034605d403e8a15029a2912097c33114e1037606e80e10af215bc0bb827303b619543298659141a14ac1b08029025e27ec09a815d034a061442280c9023e03842bc83b507660ea403e8083101a24ac07a827704f201a4011846d001109ce3298659005204bc8bf89fa834715bc06e80e10af2106a0bbc41b02ed05763298659005204bc4fd85750ade489435b86710f0a194c32c8185108a195c50584d1062a1aa209ccb210812293209ac0c9023e196432985750ace0ed41d783a302c207444798165026a2812097c0dd0192047c32a86530cb228341b0852b0cae282c32485750ade159c1da83af07461734264812f02c207444798165140a146c28b860508c2189c3d086730e861224083815c825f194c32b86591416195450680c9023e0d842958575076a0ebc0d140dd8192047c32a86530cb228341b0852b0cae282c2ba83b5075e04e40b080dd005204bc4fd81a382ba13240ed8315020e054c3b981a2834f02dc55540dd8cb2194c06e812f13f5037632986570cb2282c1d983a307520ebc064811f0dfe211418a84d10caa283432485cd0b7a0372097c6530cb204e40978a050a1e27d2097c4e3027201bc09783f883230c241be8398830b032408f88fa826b04d40aec15b108904d632986590746159c064811f076a07444798575026904e632986590746159c064811f076a07444798575075e056c2248844826b048c500846b097104c6235849281930324097c0e10af215bc20f40c98192038432c865307660ea40ba827912560cc406dc08314e1032607085790ade107c09780db0046032433885750ade05d40988139026a124c07e80ff156a06645704139819219c406d812f026205d401180e10aea15bc1d983af07520e8c5248a6314e2100c198849314d209dc07e813780e2002209ac0e10cb2194c2bc83b507660ea403e8083101a24ac07a8277026701a4004413182ea008c3ce86550ca6196450683610a56038432b8a0b0c920ecc1d489fb0b9a1324315833104ee04c43a086b70a56076c0d3840f091504c607086590ca60ecc1d783a90746041c4228131009e0024406807100fa29a42018a6282630ed41d7857505ee056a097c0db04660d6a06dc0c90ce21adc06d91810ca619641da83af0aea057c422810512ea15e41d980e101f220344e8835b025e07f403d892a81b7194c32c857907660ed407080f9101a1954506852b03b615bc06d40dd8ca6))) (q (q (ReplayFast.packedGroup 6 0x4e61f0856f0ace146c1d483b5035e1964329854702720cec27b89b3138222144e389170b66020c539413982722ca22acc9170c1224a22a3ca81081230b224ac4f9025e0e5c1d983a305362abc2ac80610a8e04bc1cb84f907660f841d1829b155e15640308a8d0ade159c1d484948ab32aac1f085790ade2a4420d8a410506097c204890689f3068c02f806109f2151e2eb8a9089f3068c02f8061151a0f8409783970ade159c1d483a3092b0d4428d8ab3092a0cec27b89b2834704bc0d144d5875209da262d165048112e61f0856f0ace146c1f383e5049604d609a84398b7216dc06441358cb205742d9893f10da183409a424b965613dc619424996560cec6194247a35e2a42097c5790ace01a4038843d00e201b412385d716ce194c32a82470c32092c32c806900e2018c03685d704922a442bc856f08360ed40be83b301ea10e422c84b914e229cc097890d085616d440344b980c60ecc1da857900d203d4036817d0ca619541238619049601c42b7841b0bae2a4421c845908122dba22cc7e1100202ec3e844398ca619541238619049601a4038806300da175c1248a910af215bc20d83b502fa12e45388a73087210ac22c890c8973194c32a82470c32092c034807100c601b42eb8a910af215bc20d83b502fa0ea40d78b730856113c05a894700fa21aa22cc0b5089d10e62158438848f01c42b7806d0ace146c1da806902fa0ea403181af076615e407a83a3087a091c5908aa318020a7432c865308b22d9c14587e50fc616cc3f344598cb2194c22c80b7017222cc2d988b4848f01a41238495085610a45f34495955e105e2138a9e848f01c42b380690af210f42b7806d0a360ed40be83a900c606bc1d980f50caa194c1238b2b14e62abc61984f713da22544f7880511be182403d80b51366248c122894c848f01c42b7806d0ace146c1da806902fa0ea403181af076615e407a841715662cdc23682470492113c22c87f302c61f12236ca810af215bc20d8c2d081210e222cc44f016a21ac0b2894c889f196432988e511c216d4458441780c601c4036844f09ee293432a85790ade105c58c840502ea114630389d8889f196432a865313d627b44f785b50c12253412589b28893195432986190312185a21cc1750cb219544eb813b8b6624742d289d8811f04ec32c8655129e23844f880b5100e023c04689d70b5e24921cbcb890ca615e42b383b3075e0ea41d18297173a2e348e58ba1087229642248b9100d601bc54a843f235e175c2168396889319642bc856f0ace0f842138405086e105c4eb81750b6a251a21ccb9d0ca615e42b3806500be01845c8843d152a46bc2eb842b072f255431b8ba486fb06d4190c0c30002459c34342f783b6041c188815285b30dbc0c842d78ca24842157c5bf07ca458c3b442ab8a9a191a113c93712ca255a100c2f1066e08640e9d149047906c632885c2835b195419085db0c0506460f181b082f70aec13b417986c218a2089c4d50a9e11642be40e783b2110c05d855f0d260712071c1c109f202663a686c280a300048cf816a809b01941fa404782260644026805f0166195432980c9076a15bc1d48047005203ac004881100a2077c158845501ce228c34681ad02f2038c0bd87ab02c2273447a8a070d7a0de42a081c2808f011c1d783a90ca619542ba856f092e27f432b8a0f0132194c32a83b5075e15d40af8847008e15bc24b89fd03220ea451d8ad7020e05344518b03037a06b20c8c021004a0642089c6550ca648344518051808e195432985750ade0ebc1d4849713fa074c089805083a7195432980470aea15bc24b89fd0cae283c1d783a901322b5a0dfc5790ade0ecc1d48277083603820d3d193042d064602386550ca60ed42ba856f075e0ea4173815f044e125c4bb884715ae04344fe40998baa01461728976809b014432986550af20ecc1da804d01ee20442b783a903620264451409b80ca02a2028c6550ca60144451857907660ed402680f7102202663298655076a0ebc2ba815f108e011c2bc856f07be125c4e989fd006a041c50d4051808e195432985750ade01440c888f50132026c0044191808e195432983b50aea15bc2b383a303aa074c0de809b8142027c24b82af125d014632a865300a2274c2bc83b3076a013407b8811000a011c32a8653076a15d42b78567075e0ea40af81ad108e06f407f817b006a125425b8a07146e27f42318a028133194c32a857907660ed402680f7102203242b380650122024c21c892f13ca27e42d381a680a301348c0404f81fe47b2026c6530caa06fc02681910052011c32a86530cae283c1da8579076603d4028804f00ea240c423831303ba134404d820113fa0abc49780991146041c155815306b21aac4bb875b0cee1b6c0f48228855f194c32a89e5008e03242d385d08403011c8bf409b8caa194c32b8a0f09a201d402385750ade027404d892f11460d7410082ab820e149c16c41918192195432982af0562240c0288810809b194c32a8191108e195c32c859b009a06fe40885790ace0ecc1d181be8323064408f86550ca6195c50789d3099a00a432c864903ba0c540a886ab0eb61e342fe859b0466089e02386550ca6195c50785750ade0ebc1d482e7092e25dc2ea89fc8407143c25a41918ca6195447d88470cb2195c2cd82330322) (ReplayFast.packedGroup 6 0x2df461e8283086e2fcc903895112aa17ac2f4813fa32a086209dc3b307462acc06e8aaf15620a6c31b82470273194c20b8954826b01cc2ba856701fe11ec0ca81c7097904be24c83d481eb2dbc61482f1176d023e2b7856707520e8c1a8851b011e03d45d28b91162213dc5ce8b910caa194c2bc8567171a10dc21380e113de18244f640f58ade159c28d83a907460d4407a8c0d18020ecc1d18297025e301a07ac0f50ade159c28d83a907460d443298579076610dc09a80e1052e1c9449e89450c6e092a09ac3a907460d441d9824906760a5c599812f8c6e024207acc2d07520e8c1a880f504861b943a7872d0cb219542bc8567086e481c4db89b50b460f9207acb370ade159c28d86570ca615e42ba856707660e8c21b9207052e30f44a88955129a17a42f58169129624cc458813f0979023e2b785670a360ea41d18351011e2e945c88b1109ee2e7421c812f01ea26ca097c579092903d621c8653236218244f7408f811e30041418b66811f15bc2b3851b07520e8c1a88579011e036c07a812f087210dc070412f8cb21954611824b122e27042d289c481c3195432989b31372181c4db408f84f615bc2b3851b07520e8c1a8825501b603d412086e50e9e1cb407084b923be023a070c12f07d2092c27b80e0825f196432a865307c6271c4e089c50b72168c61140f584920cec070c2831619036e619828316f9023e32a8175135e181c4d640738cb2195432983b50af215bc2b383b307520e8c001812f072e036c059829b00e6186430b84490306023c03283f107de03d40d7827701c2062403984490bae2dca047c0730892175c0478b6680e70ecc06d80b3074604bc14d808f072e19642bc856f00e601840378a6901ba3004143813508362fec8d6825f027504d609780730766018426a40918ca6011c4ae860b128901ce06d80b3025e0e5c2bc8567012201cc21f856f07520ed403281af01660ecc2bc80f507460d440be829b0006196432a813907de068c143813502ba04ec3f1886b1276151c03d8a80834715bc1d483b5035e2cac124833110c222a40b28916827315bc1d483b5035e02cc1d9857901ea0e8c1a8817d0536196432a80e102720626143813b0312253c4a987e30dba21aa0c4c5b30fca02dc459413b921616cc48441398ade0ea41da81af049229cc19889130127218403e87d880e702441d4812f07460d441d980db01660a6c0478397164203746008c0d00e62fec14381390676243404989388123036c059812f07660ea4048818901b902460d183a9025e0e8c1a883b501b602cc0be83b305360e5c32a856f012201940d781bf02ba04ec09a844f12a625341ad893a827719546198249027504d60ae8659026a16cc4ad41bf825e036c1f6839681230ea409783a306a20ecc06d80b30536023c1cb8c0100e6024409c41a3825e15bc2b383b30752146c0c4c06504ed023e06d80b3025e0e5c32a865307660e8c1f084510536023c03084490312068c26281bf06620a1c236895512a6181c4a641bf8ca613e4493418981b602cc1d983b50af2023c03080f508920e8c09783e1053611441cb8655075247e40c481a3037e131427c833108da151c143893a8a8f08e4304895289f315e41f0856f0836196448e8925121216d42a344c5811e01842bc83e10ade106c1d980db01660e8c097829b072e10ac262854706620a0448341a3811e01840d143ed850e0a045b9408f8766036c05983a3025e0f8414d8451072e1954329807307da175c30c8617064e138c26283e90e5a1d3c372824104860a1c61185a1011d13162158b7287db0ecc05983a305360f842b7856707520d4428d83ed098a24ec4d98287049513161f0856f0ace146c1da80b302fa10ac12588cd017624f21f6c3e10ade159c28d83b5016605f432a865304920a1c215844f12aa254c4a6835b8c120d6a06dc3ed00d615e406d84958ace10da1f6c0db08a204bc1cb86550ca60ed42bc856f07660ea41d18aa300ca01bc1f683f101ea29040d78a8d0c2e09dc5558ab306a2038412f833b0ab2181c48c44518af2159c1f08436830b102412f84c481bb15e42b3843c81b7036c06e806700d606142eb8b66830b01ac60080670ade0ea41da805f035e04bc1cb83b307460d4414b81399642303419d856f0ace146c09c8637180d04ee49e8607128504e632980c902ba16dc4dc40dd81b604bc1cb86590caa194c1da85790ade0ecc1d483a305362abc551806500de03d452081af02722aac12f80dd030a185c1f780e10276247a0c2ca8d0ca60ea41d18ab306a20cec482891b0b72245206ec6590ca6037448685b90b6a249209cc3a900ca04bc0c240db825e0e5c32c86550ca615e42b783e109f2125402f8067083604e42eb86190c2e0c9c27180db02ea0f9c396874f0dca090412183310b7216d44eb433194e6097c61140db8ade0ea41da81af025e0ecc1d182970cb2151c097839708a20cc406d9199121a16cc538808310d9036e32c85b90b6a46c444b85af01b50cc61988b6e88a3196412086e50e9e1cb41f484510b6616e4485454794e6102461144518ca60324198921f121d04e62b783a9076a017c03381af0af20f8420d812f072e159c1d983a306a2146c09c85470496114414b813488a319542bc83e10ade106c0ba845108d9151e0ba865913b626b44ea85b30491)) (q (ReplayFast.packedGroup 6 0x9ec2da8253133e267419380918c0e0242070c3a3075e0bec32a8c3316e630c45dc8c1105e2128c0bf89970c12181c5a440498aea159c25a80c700e6194c2b783a907460d3c28c825304f60fb402480e102ea0bc45be8b6b026a2c320bac5670ade14643298bc5162a2ecc09ac637094613d44ff40e18ace15bc28c83a907460d3c32b8655187a2de45e08c19166613d419c89c50122270a024c07307520e8c1a7825304f60ebc17d8135072d011e06383a3075e0bec2bc85750ace05d413d804701fe012425e813902fa05fc21b80e1066218dc1138c0c86630e8c1d782fb027205fc32a8c3316e62ee4198899706bf18248c340e187460ebc17d813902fe195461e8c3116f22f04603842706be18244c7404980e60ed42ba83af038e00240a080e10092057a070c6590cae0ed42ba83af22b6166a023c17504f6031c1d183af05f601cc1da85750ade0fb402380e1026a04e407e8145001211dc0af8023035f45dc24b41358cae19540bf863716fa2f1410c86c90f261bcc16282cb0bc630e42bf8c2c81c30e8c1d782fb00e630f45e08b33072e0ce409c80fd028a00240a48911001606cc53d8ad903320142063c3a3075e0bec5f38bf317de2d8c09a8baa808f159c2ba84bd01fa01cc004849907520e8c1a7817504f60ebc17d8653076a15e42b783ed089203840238421086e032c0638141122206bc2628b7d16b22c3452a8637067209cc44687f907d60dfa262c2f107aa2f1425cc71d089f18dc0d2c77d0eca1702023c3a907460d3c03986570caa194c0d28b7d16b22c3431b8339008e272c4dc842716ce0fec23585e1137a173443d41a580e6194c1788bc5162a18dc023844f07f62ebc21381a4889f195c32a846b0bc2188c5de40e181fa01cc004800b09320ea41d1834f187a2f04599833901c2108423640e1987a01cc22783fb01c2109c603444f8cae195423585e117a9112600583a3075e0bec0bf83970c6e2df420dc21907df19a43674397987a2de45e0839716650fb66198b7318622ee459582f1072f0ce48c3417587460ebc17d80730af215d42b383a904a60d3c07f8175097a05f423d8437030e0352198cc3109562c02101c33104050d7e32c835e82bb1964329815d12950d7e8c3898b02fd04ee09d8ab281bb09ec8c3408f811e037454a86530caa0ecc1d183af0752472c2eb86170a260e5a198c4a309562bea14dc00104861b843314247894a11b206ec08f01ba194c32a86190c2e138c123807307660e8c14b86590af2159c1d783a905f60d2c2898437031204e40bf898b053624cc3928c06848f0c9c1d783a316e630c42eb920118220bec5dc82f11692126425380db160104e61f78ae906be0bcc5ac40dd8ca61954047861709c6186419383b3075e0e8c14a8a911562175c9008513154e2a8c06e82fb15322abc1788b49050604e42f49158811f023c5ce8ba5174218dc1f642039832129458341a38c2a1e54234417d8a1e11ea0bac073038e0cc4066413b87460ebc17d8aaf15222ac454c81358c6e20da06dc0fb038e0522048c96313ed023e047813b07520e8c1a683b3052e036c0d183af05f604d40488bc1066e113c22440918aea159c31b81bf0406024209ac3a3075e0bec1d9829707520d3409d808f07c201cc0be82830c6e2a445ac817502fe0cdc179841b15d20fac07d81c70329036e55980db0aea159c1d783a305f630f40df84b50a1e04d20d1caaf186601cc1d783a305f6091c61885750ace12f40d14495895611b221cc49908d904ee1d983a3052e0ea41a8808f07c201cc32b86530aea159c1d782fb054a04ec20d8421089e05f4420843916e62d6431b89cb02fe17b417989bf15d212d407e8009001611b61ea845180021c6c3c9865e82eb032402381750b464822227c3a3075e0bec32c86550ca625144a1893f1262181c49e83eb1272168c07a443987460ebc17d86590caa05f41418bb905e226044bf859d1845106e1d183af05f6194c224817d08362dcc31b84391371112632c86570ca624ec4a28941127e24c4223c5eb0b6630c220dc3a3075e0bec32c864902fa0a0c13e8bb905e205fc4bf897b0c72111c2e18731085d04ee5be80db0275010e02180f8882f1e4c8f543f18bc62dd21f7c35f05e20bd4578413b987a46445e2408f811e04ec54a839780e60e5a1f6cba107660e8c1d783a9239621d48e6439797420ecc1d18297075e0ea48e58b9d172215e42ba8567171a10dc213818915da12f417f82f506b712ac4c4433180e600241da8575075e0504021815e848f071c12380cc8277023c09d8aa318022d9c14183b307460a5c0398c07053715e42ba8567075e0e8c21b8189097a0bfc0df424b8c6e1702113d207044e2f12123c0fb00e615bc1d480090316025c0c8422797e615d42b384bd161212ac1798988837f195c32982268347068c5f3415d93d216d44f3413b811e04ec03986570ca615e42ba856707660ebc1d1829702ba10dc0c484bd05fe06fc1238227844e092c2f585e91269092e3298657044e05fc2f68958848f0ebc1d1807303120bfc392835f126506fe1d783a300e60ecc14b818905fe159c2ba84bd02fa210432983a907460d340d18283087218dc5ac83371371068e5b98bb916020bc419b84ab12f906260e380d483071e4c3b1417d98620a0c5bc415d8cae194c2bc85671866) (ReplayFast.packedGroup 6 0x16be38683988003196c00045798cda000216cc65f000107060ec81c0838707640e141c583b2071204fc09f05b10aae32982aa8097077c02545758ca248622b7c31d23ed159e012876c85c70c7417140f983ce03e2079c1e701e506ae0f181aa83ab07840ea41d183c207422a3c6590b8d057e0f2815e82b707940ad45178caa18ca27cc6530c8d135632b8602898b194c32244b98caa18c2223c07107f511063c486d688770b241d18240876b0e642af8a5d0e210ece3838398875f0e64389871087530b2412183a3a3921bda1adc1c7019d0d4602f80eb01550c2607d81c7240906260338188854b0fa48e28468853f128c278917285330a2c1439012852b11042b2843a84930a641cf829e83ff1eac37841bf8c2a470c39641bd885a45ca0d7c6670001061e005800882ff01a406a415d81b2030207bc021037903268a786f2818f13d423340918e0a1a2a047c74f0d1101ce25583d4808b13d423440438492024402180b300e615e42b383b3074610fc14e8253008a023c184817d24150116039804301660e8c1d9829d04a6093c2b38579087e032404885750ade057407f817d0692031c07b8045030e11e400481ff035d03de02180b307460ecc14e80c90436195432981bf16f2301c61e895512a6085430380f58da20fa4382872e808b010c1d183af05f602cc1d9829d0192086c32c86570ca60ed42bc80f502fe0f54390874f0d9e011411980f7052901161d183af05f6010c05983b3053a03d4064821b0cb2195c3298235008a0a5615282950bd6262c10b8b72808b03240398045001105761d183af05f601cc02180b307660a7412985670af210fc9058b6316f205740bf915c837f06fc5bc42a591ca02d4405429591c602d4404417f8cae194c14a895f02fd0a562f485ef1319032606482498492024432a865307520e8c30c86170a220d2a124c0430972159c2bc80b3087e0ecc1d18295012201cc32a8653075e0ea41a6824902fa023c4aa8953127618241ad8c3c84930ea41d1834d008612e42b38579016610fc1d982950cb2195c32982a5127624fc4a08945088e010c25c830904321b243c986df04922fcc2168c32849313541d483a306a21314124833b085a2c7226acb8d085a2e72262c4b907660e8c05982950cb2194c49f89450b66090c5ce44498cc60002064c04301660ecc1d1829d01910fc639987750e9103260648b7907e2032403982530122010c05986590cae195432985790ace4804905843f02fa023c4aa89530b362fbc61e8c0707ae181c8c643f181922de40648043037f0a2c61840c98192010c05985790ace0ebc1d181bf087e0c241adc2fb01e906fe064807304a6024402180b30af2159c1d783a305f6482c21f80f5011e05f628783fa81eb24cc32b865312aa17ac4a840c980e6094c02180b30cb2195c2bc8567075e0e8c2cd843f07ae0bec0be8b6316e60c248d883d10e361e4c393815d06922df431b80c902fe167407a415d8caa194c1d483a3069e185c0ae84e307d22d9a0bec3a3075e0bec32b86590b360f5c193809100864804145920b018e2ee4178817d09320f4c38d87930de619720bec17f012203fc2b38579008602cc21f865702fa023c4c485e913190606135841e82bb024432a86530a1a185a09cc7670efd03863b387968123010c05986570ca619242bc85750ace0ecc1d783a3096a0bec21f829d012212e40df8bef16f22f0460c8c31085a252c499895512a2126c25082eb05da06042fd86050f0e18f43c487ac8123010c05983a307660a742b38579087e0ebc17d8575096a01cc32b86550ca6094c193835b018e057407083f1027210b414581bf12aa25444a98bc1012230621adc073008602cc1d183b3053a094c1a4835b24160c220aec0b307460ecc14e85670af210fc2ba84b5018e0384216815c82732fcc09c8c3c87e311245bc435b8caa194c30b834909c6482c5b183f116f10c265b1842d16e5023e1ad808f17cd060632a804317420a044a9865712a2194c4aa8659129e19241d483a3187a1824303893b234a25341a881810dbe21ac3c986c914ee172c184859d242d12e625c828105162e7225cc6b516a911265b184a316d50fc68c48b6a87db0f541cbd14f0dbd0d6e215842d17c104e62518c1c811f10a4600404781fe1452021c08f0caa194c02386190692175c54886530caa18641a485d716b22c345b1861709c60c9c2ba8567075e0e8c17d8b7906b6010c28684b516d6128c2348b490e7204e43be81490d5e4672021cb7316b20e8c1d782fb16c601cc2bc8567086e2d9c21383e90e521cac3be87670dea1ac41648171027206cc0a080cf008600221adc6530caa18641a485d716b22de45b1861709c60c9c32b83b3075e0ea41d1835b0a1a2dac25184690e7a1d3c37c8abd058e0b2c16a83f086b72dcc5bc83a3075e0bec5b185790ade159c28b843716ce03f4238842702720d6c574437fa31e08621afc4b907a906960d2871c86631df43b2422789e2080e8b483e882eb13cc8c4413b8c6e185209ac4f707d1010e48883b50af20ecc021404983320212023c13b011e196432a85750ace0ebc1d182fb018e011c25a804901c2036c09c820302fe265c4ca81350c6e16cc2da813f16f904d61d183af05f605fc06385750ace12d40708c3d16f22f0460c835f02fe01cc32c86570caa)))) (q (q (q (ReplayFast.packedGroup 6 0x6cc13d80d4901701bc28783f88d7b1af4061480980e20942403c07104a5201613a80a68cc310a4330480384d60094104480185e204fa3fcc00d23351d2e10d874a8d6f1adc1f247f3836a030a3f3c28b04291f9690a85b6818b15d4062804a8fc3019c0c5809701991d0e036834904a51ad61f782168bef0e5c11f45ad801a19a2228c51101fe11e2180c45107a10abe18085810b5a40a414182af084e43322d6c3010f0e15fc2c087010b5a0abc21390251c16434c2fb8f7b0d56425a2fbd02507c2425c17885f707520c9c35a45f785e2086436786cd101e19a48b6846500161d7c23e82cb0bed1ad624c84a71e3a03ec0e386b501b6050c1c7831905f51a2606a80cf056e03e22d6c3010b0209ec14190250946109c3448581204a109c25186631ebe407c3c38de707c216b41ea871d0e3e1b848bd824108ca0c9c35a8ef90e8639d4085846c8fbf035c04447d9884e0f923e4c2830d551eb614187ab884e0aba3d0c42708d91e7e104820b04aa0b2c26646ab866a1aaa3c3c42b050e0aba26bc1490282135c0af4729a42a479211cc239058d1c2e1988a090dc210ac143870b047d0c0638083010016000c0028025004616046c2825f081240b4394909e8eff0c9c3ce472985e21ca4000843b0e5e1a04193833507ce022c7c184e3032e064a180c581213e1c942c0870106024344274877f1f06144407f91fd08f61e1c709479da33609023cbc0150332022c2e384488e531ca4668479389d23e0a3c5c281230d1e2612f80150ead1e1e24c868a8eff1604204877e8f0b03f478c477f9b0a013c7c1477d89321dd628880ff08f51dce17982c88d1f0954347476d8c9209023b3c1af0ba205b23b2c36b05660eda3b1c2f104251d765368a6b076d1d6e5928b23076d0c0618087010e4a1d7400580250b021d6a3aec7010b021d7410d823319a208548a387631d4d1d763ae909e8eb71d6c6c24763801e0b62398c5df0c39084e398821b0425081610d82048ebf0bc4162421384261b2c36686e122da08fc32982c48ebb0bc4398475b84be1d5e8cd823e8eab15fc6c347538812100c6b6447f88fe39f23a7c40908063562398c20b04120b2c12a82c5074608fa180c3010e610af615e85468e970b2c10544e985e21bdc19a86f30876451c12a868f042d13262c090cc86031d2c392827f060210962c0909e8603128c380860505e216042bf90f709920c0439b82d9001613a2180d14f228e1bf41ea8425060113a617884a308ca11a423e84e90bee0b2c16286f3228e1bf418045f78416179410d85f7042e17cc3a6c1390d991d2e2c090d08e9305043a3c4d709691d0e80f82f31df11d060d9812c8e7b129c17a812c8e67128c1e947318b02439a396c57f21d11ca63398ea68e4b1604816472184621c6e16e820a8e271b9437c86568e2300948a8470f84be0222386c2fb02811c062c187010b023f6c21382af05063ea2383d16908a21c1a35bc6b70e5d1c2e1f285a70b7d1c260098c8e855f0abc2cf85ad0b7e08fc337876a8e0f109c8a287058dba0fa2381c42700e51c062c185a08dff004c22446fba2da06ba058c0b10026003c73140b1992a007463040ad8162000c05646a9866a3e0a1b4c61f0c2e0da428b431b86361352266c24106270e8c16343018432085c13f85f50be6133431483130d510bf6180839d05f91bde19a865c8de3007473046eb89ce0ed2071c54101c51b762718507893211ea27fc4ff0a0e15f236dc01b1ce91b6681482811c1d1b5e00781ae8da3109c1f287270d93453c8a2445f88be151a22dc45b0a8d1b0e1f486c1a38a119a0d4c18d03c606a42be46bf89061192331c4f30cc51af604786e48d771cec23245a18b023f8a157c3e5055e1cbc2d086b78cde08fa35ac06703120c240e3850b019a117421b46b3850e08fa358c0110cd11abe17a82188d570bc41d446198c320e62318c1390c61132617883d3034e1c7c8b6917b02720b1423284690bea17cc18584e90c521324354c5fd23c21eb2353c6190e051a9614082188bd7452c11f45c38bd6170a351c32706111a7e2c08fa88d3b007c0088ca48d370054334469789c60f9a34ac281047d1a4e07580588d1f086c104468d8cd209ec372823e8d1710a4344d15d07c91a1e1e98683985e119233fc6690df20b1233cc5790cef1cbc1f24673801e15e2338c2c5021a1192102c2cb040919b600786688cd731dc0098ee88ccf128c2538eea8cc70fa48e2863c8cbf120c16a86ec8cb709ec11f4659866a10ea32bc3350cab0b1c12086538596192612a820c81cf0e0c073464781920f4a20bc06701f6002208ac41705b1042e08a810b058a1a7c095464588120f9231fc4f3066a0fa4164860b0e5d18f627984688c7310a41ea46338ede170a318c5f508d218d4271861e81c70764071417d80de05f217bc4cb05ed05e632681788bfb193c2fe462b8c9618f2314c64b0c7d03a60ef80e881cb077c072415383ba054a0a7c1dd029d05460ee81508c4f193431346238c9a18aa30cc75b0d8115e638285788c171c1437d46038e0a1a922fdc74f0d6517e63a786a28bdb1d3c34e45eb8eea1cca2f4c7890e8d175e3c487428bab1e7c3a545d18ece1ac22e6c7670d35171e3be86828b8b1e4c33f458b8ebe162a2afc75d0abd170e3ab855e8b7b1d542af45b78ea6157a1ccc70f0731) (ReplayFast.packedGroup 6 0x223c2cc885e8fdf079c2bd857103ca1fbc2cc91a900a91fbe0f383a70762079402e805704661fba2f4c1e303ce1f1c0f285950b26217c02e8033147913162b483a109f107162b483a10c0a13140e244ad8b7a17a4256477983ce07843e682b1119d18660f081e311a20594444460d83c2078c445460983c2078c0f2881502ca207a303c04b0332053a2e5c1630a5623ba2acc1e103c607944118163103507162b883a70c0a12e40f381e103c615ec13986090c0e1fdc0e285cb05520ac42ac82bd1381172e0f188850ae20e9c30284b9138a14ac1b081e1119a152c1c281e5107e079c3fb864b03ae18341d7878f0c3227042e589c30b2626a422984cf0769172e2b883a70c0a12e44e281e5107e13442e585fc8c33075c1d7877903ce12ec3fb460d83c223342a581e5107e079c3fb864b03ae0c4418a88fd138616544e084550b3206c44d48777099e1d620e2c571074e181425c81e103c609cc30486070af60ec42a389c10b6a22542b883a70c0a12e430486070af60ec42a389c10b6a078446689c50a960e1432583a1053a079c3fb857b0762151c4e082b103c622141b081e5107e078446681d7016607142ce8b6d230e2ed20e2c121060e18640e2460983c2078c3068609113d181e0f081e30c0e222e44588d2887b15a42bd806900e210f2484c50d088e242430f41bf867213dc09a8637037d25461598278929f076c0ef8084929b029448c42bb857603e24a5c36b05c11af635e824292930fe422b83fa928f06bc2e6916d023a059c16349458856080a3c8c00500061e422aac555098904ce011813291b70a4c14883b68a5f115c297847b11b611e24a1c48108cd250601091508f2b119c3ca86128d4f0d141c9861e867b0de419e86a7038509d60f381e3074e15ec2b883b1082a02b449e8274927f0014054493d83ce078c01280a892771604537480583ce078c1d383b1100924e62538b48926f128c2528b04926b2eec2c28ba692632fa42c28bc68cbf1294177865e925f12941778b489257079c0f080ce91f3304c2c28bca91ef2cfc2c18bce90bb079c0f081e3000a0fac0544821962e1ffe2c08b268ffb0eb41d383b107421d742878a4a8ff72c6c1ec8a2087d70fac06747e9970a1f3e2c08b968f870f6408247b597160f6451342118b02303a098c1e703c20332082c1e703c2078c0f28003000a084401281050f861ed43e78821020e1fec3fe8131031a1ffc0b287e9162d1ff60f381e10f9e07943da81430ffa048c571858915e520c60b9813c904308440128ac9074e0eb41d883a1104104161088025075a0e9c1d883a1020a2b24410c589157508d61b08626820b0844082800b004a008411a47e98b122c2a11ac2350d8f16242c08b42846b28b459f80010cfa01041108b5c820b08440108025000a002c0828235145a053457986c705a22e9a363c1e503c20504174867f174d08d6108802500421624082c3ad03c60ec45118033020a08d442e4105944600cc1d683b1020a1b1c11a88f68d8f0eb41d382e086eb108406741318aee15c409842118422079c0f2805d1426294c1ba86c7075a0e8417d46c783ce079447c883100661fa21bac00503c207941ba421194a600140f081e5148608441bac2e90282291c1778a5a8423086c00181e703c2079449587b51042084413d80b5019a28fa108ca6100160eb41d383b107420844509802306e9084602086c7042124ae10d8a61000a0eb40f083a707620e840f28589149e008c509814d148e050c24c81a714c924a62e282d8908b0f64422492780ce071c18480fb124b062c3e9c53103211ee63e981210f7112fe214846c89770ac422a81b084e312fc2b184ba84df09bc13883b692471294232491b92362486490842b085a429a490d0b5085242b248dce051bfa109c6ff476584d6093c12887651235247e2b0841e87270e4c1c68806923b0e4c484491b804a09ac401890f12360832361c4f10d851f963f2862692370d8c15a83b6923314e40c84915804608bc1044911804608bc105490f84d60094401831d04192436104836b0415107603883f6883310742b68418921709a42b3802506da0832484c55109f1241631a861e9207053402049018a1a11ea47fc42b07d10d061a0825091eb094c47a824e91f7108406b80d091eb0ae41b283b691e712948b948f1874e0ec413a48e5869a062a471cba711c3162459d48df825a0f5446ec6030e45236e269854f0af92356002800b229e17148a383d30082085c24c814b05d20512461c50d07f1204620183e486a30bbc35a42b780be03ac010835101520dbc8f940f381f203cc15b8810877301ac1fc422587720ebc1768224916b00840c8476580c6093c1c482508a5f14bc29984788087010c3b241a9808606a227fc04309fd044e02181128afb010c2be43b780860eda459c337067639420aac02102aa219a456c1b505e622fa451c4e308420fea450c4e3088d227e42088ee91170594445423d8d1e08f244bc6fb059122564a189450c0e24f2428c25f047d20664288121103122463d48628911b224446d8163135921ee07f8511031921d6489886302c622aa437c849115a059c454486d816e02d435b486781d6015a42cc34904a1211e19d8242908b12ac17a81a686b7019c1ad4841938a058c44e4837866e0ea21a8c02106a12046034824e901b)) (q (ReplayFast.packedGroup 6 0x14bc1fd441389e645aa1ccc72f07cd0e561a4861e86f30b241b4c21906c30c9c13d825286bb1084450434184da0d021acc4130af90d5e28c802886ab0ce427a892c8647019428688c308260da218dc4a50d750c4639d8466844b0c1411241c58ca207120d4c0610351067e011819e8577001c42e413180ca04c2079c2bb01e50c1e0108866846b14ac11a42f786de2532173c3950aa90b8e0368858813f14d404f42bd8646056a158c07107f10aa6216828b027d0a3625583d284e70a2c53b85c104030cc436541d783ba0c348f241c588aa18cc2ba41bb8b5e14a411441b9894606de2799202836301941fc41ad8c6e17d20d3c2830401068603d887e833f079c0f2823300a905e658b85770af61fec082c3df020905ce1198208805307840f1818f005220820a7c68307a9028e2518800809709ec06640298ad20e8427c814f0b92028c0f18029009605a40f381e102ce1eec40d885508aa0ac432881e5102607140eb83a70ae209cc30f837b0972215c29083570c4e1e943d38759075e2dec5f884c7099e0c4418381a6829f15a41d084f90052012c0b481e103c6059c2b883a70a2e215c40d8855038a186c32740a38052078c0f081788097079c0f0857b0762012c3e680a308aa151c46740a38af60ec42a380290c12028c30c84d103ae07840f1804b1096148c0b984c504e614fc3ac87770f1a0c540f387cd119e17f42bf8574820f145c30e40a382e60784025802903c6053c051810702f314fc3c7417383c2078c325878e8147078402581e3005218240e284cf118a131413981730b261de40f088cf098a053c0f387cd0ad20e9c2bd83b1074207942cc88a500660c44074869100a611043bb8229036207a42da85b3115e232414b843d086e202430f83f904f228f4051805482e707840f387cd03c6212c2bd857100ea01f420f88c6829f07840f387cd08aa114c46785931189041e01481e103c6012c425852303ce1f3430481d70eb216dc2af87a52372477414686ad020e233c2ca8593114a231415683110bd1041e01481e103c6012c425852303ce1f3430481c5074e15ec2b882b1020e172428b860d02f2168c2d288c710de053c45c866502cb01d420f414f83c2079c3e683ad074e053c03a80e900660b9c0fe88a4829f15ec2b8841e820f07840f1884b074e15c411a88d30a2e17644658107091604f62c08ad080970e9c2b884c50096187c25c404b83ce078c01481650f82206c44384550562078426282730c96012c2a08609038a075c306861b0a4230ac2d285a310c221fc09e8619062a13441da87590c4a1e342fe413d83ce078c3e087ef147a00d4019887d0b32216a025c1e303c20d52014c1730af60ec40d681e502e620fc09e89c309a20c5415481e3110a079c3fb81e1119a075c158845506c2012c1ac835d0336067c4b889170cf600a4019856f11f9012e0db845505620ed41cc819d0342014c449804b036a053a0dbc2b1037606e40db839900a6224c303413d855205cc0f2883f03c6079c3fb81e1119a07142bb83ad063604f4188830d11fa25c42ca84c5138209cc22a854b09aa079441f81e3110a078446681d70b9217742ed89bb1082149c26587e4855305cc2bd83b10ca206b62a389c0827b05cc1b0831b035a079441f81e3110a079c3fb81e1119a07140eb83a70ae20ec41cc91e5027a014c44982bd242a11044d482e311fa00cc17b89bb0552145c42085930a5605e411489c103d211542d280e9122e01d413c42e382e60d8418d81ad05c50d860f088cd03c60d561c2878e8637078c0b9888503c223341d3857106b20d844b8831b10810b8e0f2883f03c622140f387f703ae0e6415e859913510af64498053099e17a2154c5c90bb221042958626835b079c3fb82ad056223f42ca89c082e707140f381e103ae1564154816306aa1f540b9855d0ab6132c26784d111ce235c47681ad057a0b8c1d782ad0562229c2cb88ea85c707841888599114d0af62bb83ad03c21e9c26a85c90bb2173a0d6c1e103c61f1a0b9c1e10552058c0f18173114e1e3c2ac831103ce07840b187d5055a00cc1aa81d70af60ec4325837b057a0e640cc805301d21154171417383c20aa40b18559038a0de40b98307062a0c3446088ed117a16540d688ea8637176c28b41ad83c2078c0b184c504e6079c3ea845506aa15dc0eb81ad0636172c477861b0b9230ec31387a30f4a1dbc3ac863b097505ce0f081e302e61f1e1bd878f898a09ca327c59d185505ce154816303ce07843ea857b076205cc15882e38a8e23aa0b9c2a902c60de40f381e10faa0d542ac81d7027a0e640b980530bd2235c171859911d9173e31388ee85c70aa40b181e10ab2079c3ea81d706f20d5409e81730732014c2f488d70b2e23ac1d787a70f1e0e9c2b882e30a2e17242fe42e385520d540b181c503c2078c2e588ef02f2189c2e785a50b9222f4171886e8bd300d42298153033203a21bcc1e10ca2193c475859511d90af601982ad1062054a154c1e3055222742b883a70972131430f42a983c2078c429837903ce1f1c2ac857b06ae17a444d881f05520ac443282bd1131207e26883150c9a078c1d681d7074e0ebc3c785fd0b92173c1728872903715ec1d885468bd318842ac84c50c36071461581e303ce1f1c0f085e91132168c2d2888d10ca1fbc51e80350066) (ReplayFast.packedGroup 6 0x1bec37b49e58596086c8c149e3864e19722f1c4a70d75124e19a89a488a7179c2f184530925277e2c08ddc93bb129c17981af24061a848b6812d02d21dca4e4c4811392031a4edc581201127662c489d78b02401a4eac5811cd5274e2c08fb093a33b8c07d8f4a939f0fbc53b49cda3a62f8a4e5c2f114ed272639f801d0af1271e8aa820a938b3e8407d8f46937326e479b49c3984e1d946cf49c19e1603ec7b7489b89e206b444d8468937f053409549bd880a356a4ddcf9f01f63d124dcc0fb1f2526de2c0903c936b160473c49b385e20014009896f8cd21b3c37c896e936316047fa476d890213c419b8943125a1ce416586e10ed926be2c48fc2935b0bbc141841a9353004c33446c1836a05c225cc4f30d8212e24d2c2ef112d268e19c909093430a1c121498f8b02263a446c2ef1119267e19b8896911b0cdc446499d8b023b324cdc5810b5d265e77e80fb1ec526562c2912a826b45a409a49938b0a38b24c5c581131526462798202931f1614764498d8e76250a4c5c5851f3926261419198918b0cdc46249878b0216147a149838506260619b829a92ff16047b1497d8b023bf21abc3a10ae20e9c1a7835692f713c44a244db880a34a2249c4db092525de305875e91a30bcc46849759dfe03ec7b248c191823b024b9cec301fa39224b8c1b512cb25940d7465984b6196244fc1b5113e06ba4b7c2170e961d7a4b5c0190cd125a6407877a92cf3de407d8f1a92cb1a8409649639eb603ec77a4961850e0a6a47ec1af0cd223f2187c30f0f61255e14186690d9e1b944ab495f8592257613d8327100d23ae39c88eb0e7d256e10b874b058925661418957847e1a3c10a495584d6083241bc281106d254e27b83e6929b17942f1862d0925251e1db88db123b0d0c126491785ea085a47ed16d0dca195a477c38d09f114de29b841e91db1d94135851891d71b84473c60b0cad234676f82ef1ecd188631088d091af0a0c7a648d3866a0ce47e448d18596179a37fc6e10dfd233e19a82ef22992336177841a840b19a410248cba00203fc7ad48c9a33645023eac1990fa9231e46380fb01fa3e5a463cedd01fe3cf2462d19b2349230607e8e46917b0c9c16448bb8cd2225245cc2ef0cfd22de00c8d4c840b1be437286cf000a0cd42e782c304aa081410b48af85aa0b1205fc1b5066a1af2055c3fd000a001c05540af84b608fa055c0ab015e035c0cb80bf07c605b2456c3ef0fcd1a4634882c8914f13cc1f491c5128522960cb811c9147144c1fc4395923a144c1ca45fd8cd217f2450c2870ead227e2e88170913b093c19380dc9137203c3c04899866a450244ac2ef0ef5223e1778a7686f31b3c37c8378911b0a0c8c3488b85e606b2444c2f7031d0ade2b58573082a0ada443c4f322c1221678780fd213521fe78b80fd216d21f6241846690e73c4c07e90b090df10a410148679e1e03ec7b847ef8fde03fc07e8ed690cb006c687486190c203fc07e8ed090c33d5407d8eee90bf3f7c07e8ee8822304440b7485d9dd203ec7a8485b81fe03ec79048599c7e03f475148559e0a03f483148539efe03f476c43a3866a173c1d19170908310a41be483fa3e216ea418c337048520be0ed81dd022d20b60938170905738e407e8e6890473afc07e8e44904303fc73447f78fee03fc07e8eda8fcb3ff407e8ef08baf175c3f280fd1c6d175e0b080ff0fc912262eb8488903f15e4214867690371cbc3ec4777a32e182c3bb48138f9a35223e3c0190f8d1fee12f82408c4b06d431247f79e7603ec7ca47ef9e2a03ec7b947e59c8603ec72a41d18aa60742097c421025d1f56207826101151f3600b80151cc51f1e00e8d068f833dd407d8f168f4f14a461789228f4b19a419a86068f47351400c8fba835706ac1b3836f86de09423c7c019002a3a0a3c6c78d00320054752478d9b06007468b47858f0a006400a8eac8f0b362c00e8d1e8ef71b3c37c87768ef3340c07d8d048eef001c1bc4759a02e09846ab46f18d0a02fa356cf510036394a348c1710bf61be2265c2d509951a0e28683fa8cf712ac17988de8ccb3f2c327c01b1d1d18ce216828b06f9189e00f86f08c4b12ac096461b803e007472e4619885a0a1c0da86bc8c1b144c1fd460981ae0162303c6e5048117f637286948bd346ec061416782ce04722eed06d1f120cd485245db84f61d0a2ecc8ad2061173e19a82408b97001c23688a3240516d619b82408b671c8c39f828e8b5f395c07d8e448b4b453c39945a3843601522cccef301f63d622cbc785217116561ec83d08b270bcc3bd457585aa046a2b7c579128e1cfc233456d894a04522aec0eb000a15722afc4f30621157618382bd857a01622adc5610ada10da2acc15b00a91556008801b18d114fe25283d48a5b0a0c3ab452b894a462c4914529894a0f4a293c4a307a9056e0ac815b09be0162291c0a7015614e48f9426784ce0942290c3b723d215dc25b451983c6079c053451789a6125a26acac708c913461c383b686b310441ac44c787b20f4a0d4c4c70351132e19a82c6898f15b42b98496898b25a445b8123105512ee4b788b9024620b2092c125117604844174125824e049440e41d5872207521a0c063068112e627983e689173054095445586764502229c52d0a660fe2147c3d5114611a20ffc1ff051d110628688c3087b))) (q (q (ReplayFast.packedGroup 6 0x16240db811b133a00144dd84a308ca1cdc8a7845309aa45144ba4453a28a16620cec581033a046c4ce89b8833b067408d899d0f810f7639f89c8862b0bc4352419d836e06740cd8481023626740028581062a13544cb4315933a046c2c089ba836f046c4ce8a1a833b066c00e811b133a16942c48a0b12c5066e08d899d1335046e2c0811a82ab0f740aa415192ae42b208dc11b02a23a5c00e848113f5054608d8e97215600742e584a32185046e2c08151023625a40db8481003a00140cd84d5114e40f20cdc55f224505462c0811b12d206dc002819b11d605420cdd11320e2046c0db89af101e05464a184f32205046e2c08969036e007400288fd02a2046c4b481b70902001480b84d5211d0546003800512d223b408d81b70902066c25184d508ca1cdc39a914f0d32131c0a8419ba09615bc6cf41519ab6329c2ab8b2e823716042299113206e06dc240800512d223ac232849d128613b419a81e9003a26740ce860505e21bdc3e486ab136610ec37986f9054209fc12a86fd0bda08341658b2f023a046c0cd82630dd21bbc3d488930c52054418a85f088a71e542c28581033a25a40db8481000a001c23088ed222626bc88885ed101e250c27183f91292114c1658b2f1b19114e106862d08a527262718942935f40dc178877a92d306dc240858912d2160400e855f1fe925a62c485811f6225a42c089d10b12272480349698b0225a44d749e189463f1a4e8c5891f5625a42c48fbd1fda1f247f748a7914e109c82349698b0216247d881b7090216944b489d88adf11840b081b70202120400e819912d615bc35d81af0ef60b0424c85cd05d201443bbc1190366188e0a581468b4b16241e0c5811fd506de0db89b4840b109c0ba41b78c46281c4e8800505e21ddc4f084d5036e3a141e58204836f128c31e81b70e6e0f042d249e18eee188c50384a313a2287c27981b713c2007c8e74a1f9d0a399c37b801f0df51dde50382f10c4625a43bb8723077e1cca4e8c9b50c46287c4e889c9147716047434a39a32e28de3af876d0cb9272625189c90dee172c1e085a50de5287e4e885891cfe39bc0028e8b1d9e285619a89c693a316044e8462d8c5a06024e8c623140e274473c4a0b8946172a4e8c4a3000e0bc43bb85b2938b0c9c129499d93a2178e3b885810bc6188a3cac58120e11dc61c984a50f2a1aea2d7c6a102d204b21aac581222506760ce85af06aa16044e244d58946135423287370e7e451c305876d0ebd1bd62c090c486ab0d5437a801d09020c6a37ac5af1339054e3b8815286ab0d542d7c6f5003a16ba4e8c01d0b020f2c1e187a71d611bd60ce8a0b0dea1f062c087c0938f0a0c11e49c184fa0ed20eec1db03b91db616582c1138d07760ee81188deb1db44e083370b5e12040ce85890b021bd407d89d11e9600147b384a308ca1cdc39f914f0c16131c16382cb041608cc64249d1866e13547cf46f58b5e282c4e083370eda1604240819d13a21bd40028f010946119439b873f229e182c26382c70aae31e237ac3371376135625184d50cb908f60e982cb058e1bcc37a91470dc208f410a41d38416083410d825503a608524e8c58912c6128c232873f0c1619744e8476d9382282c2d7819d000a162451b8a150eda287a50ac19d141616bc4e08337000e28e407d8f91142a3d8251cc337000e3ccc77d8a158cba1bcc37c8183101e250c27183fb0842285431b82830b8128de7a980fb1dd5155e1658556938328dc505819d0b0227042c085af0902067451c80fb1f3e25a47b14a398b02282c2d784811dfa25a47a24a379416067450d4a1f9e5a03ec7c54a1b8b023cbc07d8f8c942b3cc407d8f8e942307640ee812882ff06cc13d817e941716bc240831b0b0216bc2f1c4810bc6444a491cfb50aae32aa2d7c19d0b0216bc2c08e970c46248c37c8a0b066e1dcc16482ef1cfd283e325864d0c21282e311819d0b02282c2d74a0d89e2109c479495b85de256a505c5811d2e248c74388951cf1248e8d3880f0a520efc49149c98946135437b439387960f0c3d3419d8b0206741c9801d1d990e4e0ce85811d9a12044e48393227925a625182f112d21192502c58120990d761ae8468939306741aac581222906761aa89c90b023a5c2c285810b1212040ce49c986aa13d42c485811d2e250c39f90590b020d5400389c3176a280c3b28d74938716047e9435586aa27244da435586aa13d44e18a050b12263427a833913c239ba4e1c58906aa13d419c89e11416250c39f85811406423c00389c3200d282e1aa84f506722784503c5811d95263600e898c940b13d400288eb08ce0f2c47e4a03803215e2500c5850b02423249cc5812091211e2c090aa8c4345b40708621058d0d561aa86228c431884309473985e624e21aac355090216242c08585033a41c21aac4f512861ce45a88481000a16242c08feb21560ce41aa8be3059625546c64795877e15b2311c5811d610e4e25186ba833b13d4063833b0e721e545a886e117c605bc4238241033a066c150862323b6098a155c39305550e561ca874293ff1b3c3f3460f8c6e183a4f6c4a713d927f6240855e93eb16044fa49fb8abe42ca4fcc11f020127de2c28e9a93eb161486049f389e60fa24f8c01312ad27be2c08e9693db0bd444d49eb8b0241624f4c2550f39227644e825093cf) (ReplayFast.packedGroup 6 0x12d450e8a25075a0e840f28a3506ea00a4193834905f228a451082ef0592182c3488a3314621ee625285b28d230b2437c880f09e618f4348812310690dd62718a35144a12d450e83ad074e0ec41d08a310a420dd4193892f14510dd625a8a1d146212940f381e1144a094c128827b06ea12d450e81e703c2078c0f2813f08da1ee440c800b00ee284c0f381e3015206045164929925200ea50bc929007d041603a85770af60412483c00d0022003c0f381e31486159c55c48e5a3260862470c3ef0429236608d8bb0917b079c0f18021015122c652d802114520f7c5d3486b885627ca434c01704b21e72427c00f12ad11660068578816f079c0f081e3016e1164427890700f621a2427c0b5017223623eec4e307ce0fa421080b68b23079c0f285908d4b1a948d247c38a1e144c14c41858f862eb452d8b7f09c607840f1818b064e06145da47c380c2025401288e087bf15dc2bd83de812b079c0f18519012a02a22c8c0550b221f721efc3df0f8520a61d383a10a1a00a41a5870d11c91f8e03388e48fbb079c0f280568faf0a0435547c5806a02b2386c3a7074201bc038834a896b12d407e83ad03c20e840f2870c8f7b0eb41d383b107422d3c19c8b0a8f67480c33484e30df222f401446fb8442085225ac5770ad20eb40f083a103ca12d417d81468bef2b241688b3e8b47138c90143578df60b1a14cc29903c2078c1d383a1142e0d34037818a853315a41ab40b783ce078414c80b70b46020c3e580bb0fad168e0f381e103c61ef405d87ba816f07840f1807f016e01f44244299853201f4427429983ce078c3ee80830f8909d625284ab182d040e0078928805f0bbc17a8bbe8057079c0f2802f00561eca01ac27504aa168c00381e103ca00d40a18a8109322d945a98b7116c218e453885f6806b079c0f085690af610dc1d883a1052e034c2d18a6d150a040c01a8281050e2dc201ac00303ce07840f2823f10521f8c45886df229e0f441ea83d7006a048c02b8a1c82070ec41d0829703c607945f28299159621ac4148103114129b65468bdf14da2f92546c429085a2ffa542c3b107420a5c2b4857b086e07840f181e5171e2e6c5c58aeb158210a4538886b105222c4081812308d92a060f081e50282050c17484990d2a2e6c1548b8a8d2b1a54352d1490d49168e0f381e10ad215ec21b83b107420a5c0698a8f155a168c5494a7b8fd2239450b484f83c2078c43580b5109d285e2b483a70ae20e841a68515005123960f081e3074e0e8407f887b11c9168e5418283047e1b7c8a386e503ce0794336852d1492285c00585a284eb0e9c1d8827504ed29ce5828ae705e22bba538c3ad074e0ec41d082870516472a49fc1e703c6001c49f4a6d884e10ac54e47e98ad215c428d87e894d315a40f081e30ae206340c583490a29286621683d4830328642bd857103021b1a532c57b0ae21052523c5690af610fa50cc3a70762025413b46ff8dfe05da478ca5714b6291c5258335113d16d600e801914850256478819f012a09540f081e3074e0e8453285b500521fa443d834a8fd300a41d383a1069916d612a82750a1a143c3f48a1914d2466c2da4a6b95ba19b451e45b58b9e16d459a4a6996262f0c8cd817694cb299450c87e914d22da42fe8aa494d329a427181af089245ec3708943075a0e9c1d883a115061a5455e4a698efe00a2532c27507620e8414b81308423046c1084a198026007450c4a6389c60c9c01442bf80d6035207cc2bf01f129766f58def084e37a22f3c1fd0bcd296619d83371e9d175603080650a3516de1f1851f0b6e175427d4431879e10c252ac0230411293e279816c845709941158208949b143430f448f972a16045c14383891e11e20e1c3830385134600a82d8862f0c5c2684313866a0c4c2e74a4985060852262c3350dca1be42e781f583ea0b1a092c12509892916038824e94833bcc80584ab1fd9287e0c1824a86df01b41b7818a88ff287c23f8e76943f1214240904483a303340e880d094170d4c18583b2887b10f41fc49fb8b02405a4f2c40507cd27761c5834c93a3162480849af86724072159d06705164042072c2b301c905768dd815c8bc7046c2f1800b003206dc00e89ae939316046c649af935e26ee03280089373160463849b38b0232d24d7d2131a0926760d980c293371604629499780ca01bc69849758016046c09b4395872a18324b4c9490a72107a4afc581221d251e1a8874b1171152636786f912be08620efc067128d039e2a480e6838b077c0e247e1800a1f82481c00f1205214e42d88528f9b00643e6426780c6099a451c06f11451836037860c8d27008434949638b023f0a1c8c327032903960ca83910539014e02980e492bb0c9c476c1b30329229e2718194912708344f282088f83160464d47658b02387239ac5fb0e251ba614091fe8c5b0d941a54629883e0fd22f8c5cd023106de3b881b70be200741e583c909723aba2f8c1b70b02157c4ee91228abf157c1e284128b97160488841b78ee216040db801d1d6106de0db85af13ba40ea2d7c3ef05de26944ae8218836f27740db45a5866a46922b7c4e302d9155e17784a5035e480c2d789a4893b018c3b2445386c21dca046c209011a01620dbd03b092641d20cec2330046082a0cdc06904a1046e4ce811b0f82066c240819d0b02)) (q (ReplayFast.packedGroup 6 0x220440a810d10e105e60cc8485110104960f18bd9170a2c5c56482d508fe0664438410583021fa41ba804b03ce078c0828bd914c22e1458b8065015a24f412a83a3167d04160c087e9009615dc2b88497074e0eb4172837505a60a641d0834d09760684035810508a629d2082c4bb0aee15c424b81e703c602b404a81250152041412a81790f6a124423f83c714d512ee0f381e3156e290c56e8ac1015a0cdc12a83c683431fa41d383ad05ca0e841a6802909c6079c0f1801d034201940568095024a095424889a914d6289c5108337078d12463728491165a30dc0bb8b9e89230b5424285870f7a25b20d0c4b511e228fa0c0c04b0aee15c424b83a7075a0b941ba82d305320e841a680290ad207840f1818b03021f8c2ea81a1148629d4530845394fa19b452b41a18c4206821bac04b12690b4e02583a707420d3401483ad000a24fc24880ff08e211bc172852105a62eec5e18b7f14b62c4c56284850676114c4d542d384ea07840f2837508fe1a4425d8ad5156e2b7416983c70c922ae21bac37514ad1a4601484e304ea07840f2847f09760b541688b2d14ea2d1c39a8be28a430e9c1d6849105ca0e841a6802908e203fc13a81e103ca2e9c5ec8b85159211fc16a84ba89230e9c1d0834d0aee0eb42b8849108d60b943488bd9170a2f745e58ac9066e120c29046918236304c60d8b93159e19b619b84850a430b544b6404b874e0e841a683ad0762012c14c893f08d614843ae811b14c1148631085208b1b23cc5e345218a420954336811b183616345c9466d970a2f742c6c3370f39148601484e304ea14845c28bdd17960cdc39c8bda8a43046c60d8b93066e1634607446b91b22e9a025c3a707420d3401484e30ad207840f18571009611ac0c581810fc61754290862103422e9c3368bac834300d401484e303422e143368b8e834300a427181a117ba3024336c40522d506860f381e3066e19b454d8aa1080a244c0d087f08cdb0cdc13a80290cd2112437286f91412090c3b9827b0fba3012310c0190b230054564452194b6298453e8a570b6a0cdc13a89a514a511ae02583a707420d340f381e30fd214842c8846b170a295c03281250152289c1ef8b8a88d7079c0f1847f08d6292c58b8065015a0254092825516162884358860688d7079c0f1846b14c20194056893d04aa17dc189446b83ce078c2358a7d00ca04940548a3d07be2fc2235c2750052079c0f183c704aa02b4235824304f6188437c863b8ee629e2310c4e304ea079c0f085fb0d8228fc03580cc88d709d401484e30dca17ec3608a3f0cd2061e0358186878f09d401484e303ca05dc21d86e50bf605c409081270cd220e441e83c708d620ea2c8c7e903ce078c5d38bc316fe296c5898065015a049412a86ff145114861d383a1069a00a42718521174e2f0c5bf8b1300320cec8d08ac48a431fa401484e304ea079c0f08521170a2e8c58780190672227c549806b1716033c334842108921be45a882c9105a11b2290c47f0a422c5c00c89e90b1a2c9a290c47f0052138c2c88bdd0a4209540bb86e5159217ec5f1459188fe00a4271801900ea0e9c1d882770b1a4684568458d881e097c489452184ea07840f28bcf04be10ec454812110490cf619a86188097001c1d383a1069a00a423780ff127e138c25a81e703c20cf452d8a4b14c229f452b83350b6a188447886e3147e012c121433d800e29ec1fb83a707420d34014847101fe09d40f081e303ca14845628bc316fe2c4c0cc833b06791486014846f08e203fc49f800709c6079c0f0837508fe148431086e3048609ec0668a468a4311fc2718785166a468456e447f866a0cdc59a445383ce078c3fa807d11010dd613a83ad03c2078c1d383b1074207945d18ac3161e0ce40cc833d902a212c091888281bb03fc06e416383ce078c0b141258042049445e4275896a2bf42c08af2830307840f1806f0f86063206ec1e103c603720b1c0a9024b060428c409583ce078c0128567012900ae034802a81eb0b541ab40dd8a1e01bc0c6402f896a2c5c54d889f15e500ae06e802f0056164401188e281bb00ac34884b50aee15a42c88005097a2402017c4b5075a079c0f083a105f200ac34880cd04f624ac2108577074e0ec40f285210b22008c170802f00ba163c4a680dd01e900be0158591075a0e9c01182e103ce0784066827b125610842bb83d70b1a253407a802f05de0dfc49840f5896a2b9c5b08b5d08fe14ac5b440dd805e049447c85e30bed00be25a8af506ea03d409f402b81ba00ac25a85770ad212f413a86cf0df21e042298163005e2d5c1798b7682c7114c30281e1075a0e8425a82ff016608dc0f1866d064e094c13d821916ae2ddc5b884ab0bea0b1445f88790c760d4c0b1833c8cdb0eb41d084b505fe19b41648bbe8cdb079c0f284ab0ee61fb44198b570066085a229c4b5160a2b9c1ba821904f6094c4f18aee84eb09d406e4375896a29ca13ac9070cd103d625a893704ea2be2015c0dd005603d4367402b896a2bd45b08ba905de0eb41d082f917da0dd410b86f9005619a21bac4530d5d03d63368aca81bb12d450e8375144a28a417780dd09c6143407a8a328d2315a40f381e10af610dc06740f583ce078406780cd084209ec07a821881bb12d450e81e703c2289451482ef00520c9c06e80cc86eb) (ReplayFast.packedGroup 6 0x2f2a03bc591009701f4025403580f2011c13a808314c201ec01a8077016a0d2407f802917962b2427180152406129c5ed407780f2011c03d803500562a6c0418a6104ea07840f18b17036a01dc426807d83322b2203bc0791792020c03b8a60809709d40d785d1009501ee03c808314c22e9c0f381e103c60e9c1d0807d012a2e1404d807b162e0d2c19a809310e901ee03c8bc90106298404d807d012a2e145d3827503ce18845e7840900f61f6c090812310da1ecc54d87e31795026e03c807d012a06845c2409580f2011c13a802b05c62a6c0da8b16810701e45d3804704ea0eb40f381e103c6079449f80ad012a00d40128021005602d4564894b0bee28b454d8b17029a06d440e407980f2002c04185b5012b079c0f180ad0152018c01a408380f2006400581e703c6026c235407984ea0e9c1d8808300ea025405b8079036a09dc03e4079808e01e445187fe816f011c03c88a304ea0eb41d383b1074202dc544806b05a6230c58d8421048e1d6a05bc095008e01e413a80d300d620a405b8aa481a70254023807903ce07841d883a11186034c55282970199034e13a81b701a612945d440d380f2168c1fc4095808e01e445182750562107401584e30a1a108404a8aa5151202de0db8a96812b09d403880810af21cfc1d083a7075a0ec43ad8943156d020e023807901060eb41d383b1074215e439f809509c614343ae894314850256014870d07f100ce01980bc810701e4032809502c622f42c481048103227c1b0837c80f3079c0f180790106020452580ad08a600d2040c083008e0eb40f081e3074e0ec41d080b700da02d443d893f010102de04181e703c600d4056893a816b07840f1806d10f629a2041c3c700f2011c13a81e703c202d4015803500f601f409181210af2112439786e101062c3c58f83e508422c9c10880d2810700ac0f081e300ce21ec041811b0f6606140c64083925610841f28bf480fb020c03e407b83c6079403d8816816b011c03c813d02d600d422486e100021a0405b8b8f17ee097c11f870f016a01f205bc0350af21cbc2c08b9707ca0f9c21084e3016e00a413d83270535084612f865a82d709d402380790cd21be42bc872f02d60844014832716261dcc59842118d2e2c7a0b5c1e103c601b41a4887b0422062a09ec1e103c62a2409e806d069221ec0c5811b154904f6550813d152501ee0f381e5104e01ec3db413d8af21cbc1f384e3155200a412f877e80f3011c13a84b5075a07840f183a103ca01e42248b5107be00ac0b58405027a2a0c0cc884d102e048417f8876827b101413a81e103c606d44268199027905ae13a8acd15420664025c1b502d6298c025408383ce07840f18083109a01ec3e8408383ce07840f1808300fe1eea1efc079006a078c3e783df159a2fdc0cc840f04be218a1efca030e5e05841d383a10922279203cc1e703c611fc242803507be02b453384490dc2090c13d85790e5e079c0f180ad03c2125c51f80d3084201e224bc16104ea0e9c1d0889f0923138c1a58028890b11fc13a81e703c61b1c2b386690df218ec52d447f88fe0f7c36381e703c6159c49d447f864e00a42bc872f09c6079c0f18237006a02b453383e7080629ba0b9c02302e511ae00e8a4288a7159c36343df83ce078c3e28a56878f10142078bf6874713c48b5437589ee45aa17cc4f7113d0b4e035892a8533079c0f1856711ed01f60f381e103c622ac424807d0f95068612f8bce83030f64180410594460f7c5a04079902229ba03bc409179d017658b8bdd06762e12025c1b50ecd011e0f081e300960174036807700f20c9c0c58047127e03fc40385b508d609ec0c0407980ee017403c810501ba09d45d68acd003a26945b241058532012c02e807700f2041427181a105a6263456242d380da29a42f182748343012c02e806d053229a403b8079020a0584092827517621ff400c81a08533017403b8275127e03fc08d846b0b6a06864d28b68820b01b40f081e30562063407f811b17e9020608d875c80f3017403b804b00da020403c800b003a058c521407980960174036808100ee01e42018105024a225c52d410584ea2ed41778b6c8103012c02e80770032101403cc06d00f245a45e183e703c2078c27184f1031a03fc5d8407984ea26945bd916b03c2078c27184f1031a03fc5b44077809601740368275096a0eb40f381e307422e9c08282f916ba0bbc0238327134a002c0548a6100f21fac03b887680f3079c0f1808100f21efa023c56903c2078c2b88029008e062a082c04b0562138c20e805d0a1e04120aec15d089105e600d9202820b09d45e584210b19017602582750ad20e9c2b883a1069e00a428d880704f601745d38b1717ba0ce48ff8b5c80bb0e841d3834f009615a42b880290a36201c13d841d084201c40f381e5020a05e400c8b5717520c0447083d707b2086c02e8a2882f3079c0f18a5b015222c45d4410587420e9c1a7804b0ad215c4014851b100e09ec13a84b5075a04140d082f902f2292c529833903020bbc1e48978834309ec00c818184ea16044668b6c820b09d40bc8a7d003204120bcc071024b02543634105919a2dea025c577075a078c1d3857107620e841a6804b06ea0b9424b8181020a04940d08ba3161e2b0c5cf833902f106860f181e508fe16145968ad50332))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ba39cc4a705e604b2090c10902420b12336c409002a104a29ec2ef0e710e2e00380eb0b460e2c066434b82361fda159c2b30a7a379a159c2b305020a1c816433f86960cfc6b183391ad5152e09591b304311116222866c8a5f0034297409381f6024a222c11f11a10e162a5838487d7007c1f5426f81f609ba1c0c381088908ae011822a8eb7008c09b4757a13a160c7e5473985e640c201cd14f00720f4a39ac5831a2d1c362c18eb88dff160c70846f182361b8e2c18ea48073451c8eb812b0072085a36dc11b203d0e8e20483a28bef17dc12c825b19f5098612c82611bed1b1e1418e2a8d830cd414d46b380360074409453d8a7a384a34fcea705063a0a29ec2831be50df629e837c8d2f12040c245a18b4240122e1c5891b050df61be851f0b851a4685784a521751a361418f488ce33cfc1788f148cdb3b4c1788ede8cb7160478b44c58cd21312324c583224518ee00d8eaa8c57162487546298b1236fa310ce0d0236388a17fc51d05fd186e6e48de51b7606dc6f345f799e2097c6ee45ef93420a1c50f86de8bab13d44e680c68b7b0f6421383008b6f25f477c45b58c361b6c7d445a380be03ac0e8402b801e00aa2c9c2f1042d164625582f5055116362c08d74813f01b404f800887d3192c1bd889114150e161c2862a83b701bc28285650ac218a20b7c06b0261043e19c84f707d21cac39785d122da05bc163810f0af107562a980cb03a90646235830906ce06420ecc1db03b2293a299c5330169161e25184648afb243413b457b8b02161467344b987920f2c25c45778b02337a2b8c337099915a648585228acf004c00e89b8825f062409780da8a9b0bc415445458a8a007400c8013188115162a28c69001a343a2a2c015001e313a297c0d90de20b6215ac1b3093205220b1c36302c5037615a83ab073e0372290c0650261146628c800520b23a1c832801d202e19a436786f905de256c16282d11f85146e0a381b302d9146678580fd2102046c83240c980e603243b94515832a06341b389188a071acc21686e681f3033407c80d489ff01c409844db8806136a26ec77d1ff5027e03684510a220b8c1a4809f03251306210860c8397072c0c644bba38e383a25bc50d08f112d600681ae88a701cc255871f0272222a222c54508a510c62228430867f34d419f8d40893b160c7c6449784420bc41db449185e219fa244c54d0a29121600c8310864b0c94056436586ca02b41a2827688ff435c19b905e88d71e4420b44538bde18aa218c543086111061b18389015910f628983490c3910be2138988882b0bd4255812a81f3117407c41bd894606f21f5c0130032311a1efc5930ee50c3e0e3814083830cbc2a58335066e0704187862a878f160c86143b986720d5a1dbc2d123050ec6110801111c10eb612c80170ead0e9e28183f8874b162482843a18b1242721bec44307c610ba1b7c2591ab50c5e18b8fc286b31a7c7d8434fa13a1014859434b867e35ec19a8d40867f0cec19b8d36862f16047dd42ff8a76118c26084890b790b4e29e84430b6d0aee2c490da853341e4202906484eb0e941d582e4828706d48de40838286052426e808284df071c0a1421585de08648d9812c84230cfc1b741e78de61cdc33841e58b12160c7c041e38b063d420f0c5811ff9077e2c4906283633e6419b8f7283430a0435e419f8b123daa0c2c3d90f4d05ae271847482cb465410a4029805210f20b1c029062d057e01481de827b00a424e413180521102092c02906b1048e014826e822700a446d4105805214ba06ec02911e9010e014804281a700a427f40b78052044a05ac0290af902b601483b681531cf440686ae813710a41804095804247b2049c1c701b6050c041c31902bd01f630585b280f3053449440778cd21be43b9405d9202143400383fa809710a41f24047894a1e8201ac4f107cd00be21583e48053012c01a80290af615c420f8065024900ae0a686d70b9a045a014c03514ca00a40f381e3005601dc0178028805700a4015802f8b222982015c029001601944028ac9001e067c51640298056138c01483a7074200bc21080470096111c306834c8097299401a4047806a15ec2b88415162e00bc210802b09c60fec032806b00962982017c5710af600d420f802f008e2f22017c03507fa19e2015c03514ca00bc54d807917960174015882880bb01740148079179603741d383a1069d01760178a9b00fa298402f803503ce07841f5402f80ba01e45e580b301060374017807d05322982041c05d006a0ff48b58bc880bb2b24007801b145a067c59f402f805e0c9c02e850d00510206177889280f301e403ec5710af6059401a404b80962a6a03cc57b0ae200d420a8a6100f200a4193846104ea12d42bb856903c207945e384b7094a210c474812116922e9a03cc04700f22a6c15d8941010101e6032800b0a32095403c8b8500fa0206516800f159101f60f381e500aa2d7403dc21b22ad01e60f381e300ef159c59f801b1591011e03281e703c623dc2b38025170a146412a8047153617f45ae40478d1a04c201ac27503ce078c0238079006a228c58b807b153601dc5308065036202a41fb84e300161084040837d170a0a045ae407780f201ec54d8047006a228c03b8b1680f701e401a804704ea01ac16983b911862f1c21084e311e6) (ReplayFast.packedGroup 6 0x14c243dc7d5216d21e670089e71c5121de35790ba90eb415c84389cb210521c633486e510e2279c4038e0490e3381c44c8e3290db160c6674863802e2122426c281015d212e00b8532909309642fe48438992444a0f6c5fd03da054a41ec4a70c6120ee2c4862f8b06433a2f0c01f0cc903be0778113068a094a2a3c5831c4d13263348290863b132488442e1891a17fc23985e10bca02dc31782e107560c742a3859a8ac3252415e841f0c3a185c2b088ee90731e5482f4837a15a445c70f87d720e514ce2c48d7c81a714cc25e80d28d63088435889fe906b160c85b482d803e005c6b246cd802e080a318c2f50d5e1b348bd8630902f214c40b8f8684970a2c1254829880a1ffa413c6d5043120963919144903b128c90140478036011a40dc5811f19206623686dd8dba080a031c0630042002240bc6ad0929205614183b0901b096c296480785b214b48a381ed14911cee39d91fa900b0f2c04d47ff8af2206a3fec01b1a090a7e213829e8fef160c7cf47f58b063e523f8c1f10cfd163e31b858e8fdb100c02546cb88521652227c44f0d95078e0f185890f6d1fae2c08f748f7f1efc0d647e9894a0bbc376453785e225ba146c4ab051a23744df4415829a10521fccf7d0b023e4a0d2d145084e069215ec3f9129214da02bc2bd00ad14ce22b853287e3130c1f847e385a20d5a3eec5891c151f6e1cf834c8a8724940ca44af8b020e22218c2ef0f9d0fc62a183cf08620fc425747d183ee07e42b847cfa32a085a3e5c58921311f162c48f7087130e241cd89a31edd0e6e19b83351f410e2682c90c506763dd214bc389052d02d621980b4871b22940c9436b81fa020a069c0d308e509de19388070ba509d613a836b04ed041e1cd838d020d1f0e01289ba8f7703fc3dd47bf8f0217e44df458f8506163a3ded0a50c6e427a0d1c33b03451eee037850f00511ede2c08f568ef71604785474d8e9a3c8a0f1c1e31f011d362c18ee88e7b3e142bf8f80834713d40d146fd8b0244ea374c5811c611a0e00c801d1a29199e00f88b68bef16044ca45f38b0241022eec581216d174e2ee85d306760cdc7b845d394a23daa2ccc3370dd1163e17a86af0e9a17d2298c2f512e1141676581991f3d13f62c48d8089c3160484044cf899e005c0068c94899f35240088c4e8983007c0098c98891341446fd8281203d09862fb8cf304c2374213cc2832296300a126c38f070e0e7c1cd827904990c9616f80ac85730ae41924293801608241058255059615c2148c2f10a91066e251863880870a4414980430882066a077c0ad022601a407781d083130864210818888e31264480418984f60622237c49901b50fb621683ed1341106e1788836872b052c0a0435380de03fc098430d894616ca0a1c28b0286223a185c021137509b600e801f1cd50946136806304a10b9e1b889508557019c06a41bb9bee0cdc701415385022382078c42b050e466205dc9650af21c8c1ea80bb08350276173818b032a14c42444031813a03c40188fdb1f523f8c7f281bb0946001c21083fb09c611a440781528377128c1ea91a702a73f2c17887c90ef63eea09cc4a30d0d04862168300806302740188fca816b10d405a4031813a3ea404e8fdb013a3f7c018812105e2086413d80f102c2027400380fd10be3f8c3e489cb1f76375412985af10260e2c058412b8672468a090c09d1fc900c604e8fe501e20274366916d0cba0ce436791a7000e217c039803108423ffc341900c80631b348b6865d06560bc416281390d9e17e48d3828d082a12ac03984cf061a17d42f985b9119a174c084803102a503c604e812101e203fc7a84121813a3d4404e8fe5013a3f2c07d866702423fb47d58e651dd60bc40958fbd050608642a5914703cd04ae17883950a923fc42fc888b02561bf40f34121813a3ea407d8667000e0bc42d991970c16086432e827b064e094c090859905063b92090c60b0cba0bc41628353232e164c18583770546180c39e8a11082a06ec1418e6d024215e20ddce5f167226fc0dd40f19fbe0276003811b013a218408f88cb01e23fa47ff8faf1eaa09c425582f51fa20bf42378fc1072a400c22986370842266415583fa88df22341419003098204fa078c11b1196218408f80ff1ea63d3c7ac8f4b088a03c4367877b11ae1aba078c0ff023621847ac88cb1e9616446e384ab000a001c8d385f900e60a34263841508420f5c641814b07f6016c02b847108de13f4282858f01e2138405a409d813a275a3dac0d70109027604e86358236078204ec9c301fa0274154c5811de102763db809d003a275204ec2f3013a3eac25589711b9e0aa437c8781059206b42fa83270c6a3eda154c4ab234e17e44b5828d098e04ac6a183d70f6a323a04ec2f3000a001c3e483c109560aa43dd8dd1112a22748d385f912d601cc14684c7082a33c421083d718b6052c1fb809d00ad1eee17984ab0b5e1eec37c87810cba17d419388d30c6b18d452647bb8956469c2fc896b051a131c20a8d4507ae1ed464847b785e603f47f68e6d14823ecc00e897113ce377c7e28895234e17e434d828d098e10546a883d7193a1ed60a583068f6707847ef47a793ae3f923d0c1e702551e4619d85ee8eff0bbc1798fb48093035c0248d6e817f0a1c05f477d9f0203ec79147679e5203ec7c3475d802a)) (q (ReplayFast.packedGroup 6 0x2292238c2ef094a04fa21ec7fd050219a437280af1a790c8e01b819f0477162469c419f833e183408b81010842005c23684a30476005c42488708477005c210846d094622020cfc23b020200dc173819f055a1fda173c01704b2212433486e51806373211dc43d020200dc173860d084201bc289801704b211b425283231b7a3c3c08d823a8647096400b860d084201bc28980fb047622a2173c58905cd067e01b819e82030c8c08085891afa382c78e801705de273c8684391806e127211dc66905020c8437281b3072208ea21ec0370f890c8e01b85891ef603ec08b905f064633dc909800b03d90c8e45185130c1a108482f806f002e03ec705832103661452190c28106410b9e7b89051022f1d0c17182e7087904062c49096806f034c2308037022e04941918161020202c21e0c2a91dd10c8e238803700d6034c1e083230dee155a1e0c47101a60c5c26487a684530f047ed4117822e034c27c41178c4a11c401b806b01a608a408b89e70aaf19a43728899201508a631284710992155c0698ef5006e1894238806b01a613246a98fe51cde12044b58a03033206bc2a485b30b9a0ba411482c10239045e08b8fba8c4b034c19184f98f8e204a191c4710c4a034c4f38fee834310b41f682b5034108a60cc849900021a648d1805108c61dda01bc4f908e2034c1148065006e0c8c37b86d28647034c01b832301a61b4e7f2811b00260c2c64f4323855a3eec08d8013064500de06980650a36378406980650a3618142bc85b3201619a436789cf05d600da114c47101a608a43d4880d0fae1b4a406cdd5003233c23d4c4710452098619a86690dca08dc8d282610b9d08a606982290f4625d440946d39fca00646a942ad80e20a3c148422981a613e423885790cd21b3c4068071099215242d982eb201618146f08037889246ec2bc876b0fce10b41458301018200dc15682290da61ea41c085c0901b034c18b4609889246ec2bc87230fce10b4145821b0602165406083d70c12324227cc0d31fb6169408d84f9001626ea2d2c0d31fb6034c3e384f981a611c46eb86690dca13e42d28fbc8f9f0cd4464462581a63ef423884f981a613247f7447181a63f2c06989c2851f203c8d384a3051d045e6a28a03022d0c8e1858c9085c300746d34117861a3f1a083cd4b002a3992069c0d308e2049408b80650a1a0fec2b9856b05c213e40838322820325040aa810089f3019428683fb0ac615cc2b582e109f20c8a2a8c589213e4144406909c822f045c284c5890d550e9e17a84ab0f9d049603283a707ee0fec2848124874f019421a80b5024a0e9a238c1171076235c238855109fe21d400f801b10b236b43128eaa90eb14343538447084213fc07e8909064e21d42c48dbf0192385a43ac4ff01fa13242c48f290c6643e22a8c47111ae045c2a8878b803e1aae2c190e48c4b0bbc14885f90c491546264862a88e3235c08b80d310760194238801f00363a0c7518dad066a1e2c09882ef10b111c6032887508e216246f982b30d56385a238c50d07f6252421f85510c3e0c9c33485890dca469423848758cd21b3c372887910ea279c44c913090f321e46fa48d7822e20ec46c85e10b1237ec46b888491b3034c08b85211069235e319909e91a7160c79148b19c0e18cc863411781a6045c032883b10f6234c00f801b1d560c3445882f10fab182c3ea48d38992232a468c01f0c9d21ee2c485058b06427208bc83b01a6019408b85050dee131400f863a8def0c3430586f690cb006c74145059076034c08b850500ca219443d88818b1241aa43dc30d11620bc43058221058a0b44632486580ca250408d8e8320d60b444bb830c8fab07bc1624505822e034c41d8505098a007c00d8dad0fae3aaa32cc01f0aa9141603285891d061414835451b8af20c3208bc0d310760f1c032830d022e1416186801b0af1045e2bc801f1d1d034e0698865022e220400d8734822f227c069c0170cb201ac43281170a0a132428d850d09fe230c223894901fa107c21a856b01a5146e00b84490b8e005c8968ec30faa43aa282c8ab002e11242e3909b10f63a5208bc8650cb220ec00b81af0b9a11245a8806b0af20c343348161078e155c2a485b305d212642c18ecb0a0a3d141688b2f022e118c0a5851a828f06cc0a348cb8b1220b245fc5831acd22f61688490916f160c74348658cb201ac45b88650b1235946b68d81026203f46c288cf1a49219645b865910761624432858900d615e41868d88916f196445b801700d619a43728589117a096460185cf213d22f64559062916f196441d858900d6005c2bc830d0cd21b9445b82590b9e428a45bc06b0af20c3483548b1861a465c2c9488189922292438c5831c5d19662c4865910e235b443284c91b1121c600b865900e2162441d88711102132487588ab8a1a15844614881a136143427f8447110a108424a90a290e3005c2bc8071061a20b62c190f28cb320b4440887119ea33fc178865919f521c64168881002e21c2454c5831c0522066f88cf3002e19a46fc86f905e20b141688da8905b20b4440889f0fae22962c18d9e913f160c6ba488190c620b62c4883b20a220b44408471a0c60acc83388cd085a2154238846c910315e4440906a912f162444ac58320c9224600b88838b0633ea440c7230a4e10b483345318956) (ReplayFast.packedGroup 6 0x7ac18e8508838b026c25f84c3085211248dd85790e5e19a43b481c483d719a436781eb21620b9c88f41eb8cd21be4367800703d60fa433dc11b213119ae3ee807d006e19ac2c4867b00363a7a33dc5790e5e433443590d08cd7432c08d8581223518967198db5117a38121f2c01b1b5901f61e083e50cb201f2304d09f0b9f160485f45398b02330a28ec08308ed01f603e85390a56147229cc3e50a72173c16c91471396155a2e7ccd90d62445a2d2d1970c160da22b0c2d9228e0bc43f8859287cb0f9400d8017003e14e475587d71d06018c68741438856050a1f2c51d0a720f9403e454185a222e21f2c52b0a82018c22485c705b2451c2bc872f07ca155c75a8d8f22a6444a2abc2f10cfe0b4475943e58856272c1f28d8f080a43522a0c52b106e112437082d9228e22644e590748a3b14e401b84330a8214742a9c5530c66155a28ec5410a3a155e89388bd1d75147616c8685085a14722a9ce41117a3ce22a0ceaf05a21244883453980fa00dc27e88d10a563a4c00d853900360b643428921216a1476145899d0a3914e678985338c6642d2296c4ab05ea237a295c42910311476216846d139e1264282c2e9029113f6423909689f727ac82844f98b123a7a0f7c4a303de18f222bc1f703f20c4a03ec45700fa13be00d801f1b5913b60da867a88af01f43c5807d006e115a24ec42d028512260fb81f322ad115e00d801f086610f475341ef8e7e182c39b91470b2607bc3af443d90d61c9c8a381f30fcd10ce00f80d2883f160489441c585161ffc47f85bf0182100420184ef038901f603e850886430a04101832102d20a6a173c9cb223901f6173807d006e099c1cbc4f3103a21c203ec03705ce0c74302839700f90fa61b4864880fb449c85a8bfd00f90e5e16c86850af21c8c216828b0c66273c236852701863ce415ac2e9056907ae33486f90dca0e5c42681532166173c19a81eb058d01f633487810df21b3c251881d09da01f218ec4f310dd0b9e18e82e70783162437f42e7806e15e439782e710d6443c44390d086d30bc41b4865c872f162483042e78b12432a133c5831c4909862c18d8283cb102420940d38b06436a03ec2f11396164c32e875f0bea08741f44037806e034c03e852081a700dc069816f00fb01f401841c380de115c4cb40d380fa00c4069803700fa04c40378f51006e04c4037807d0f6d034e03e84f90386098406941c380fa13e403e80310b4a01f433486cf006e13fc0988dd11f76000c3048fc4822f153c21f40d380fa13e401b850d00fa034c018847b0932374c0528fd4820b160480240d380fa3f32052c42d08d9026648f843e806f00dc3d9807d806e026428988a30c1a01f42844099813201ac0698037014a14340b783fb0b12108440b8f7a814b034c01b87f48133034c04c80a50a4203fc0f240a5806e142204cc03701321834451851300fa151c01b80990a261834451807d09fa00dc04c811710c6144c30688a300fa077a04cc0d3013202941738cee814b034c04c82e7087902660698589013234e400b8f6b09923e1a04cc58901a63dc203ec0ff020900de03e83c10c1a228c2898421006e070c04c829d014a099c7dd8fcb1fc614b47744267872e270a04cc1c3006e01f41e0860d0842099c04c8fbb1baa3f2c14080af81463f9204cc037013202bc1cbc5e30551070e01b807d0782228c28981c3053a3f6c7e685e31dd5070e01b8fdb006e0f040e1807d04ce1834210851300ca046c1cb80af0bc636e4185866b07210e5e7dc85e31dc9070e01b8fdb013300dc03e83c101f603dc30684210a26019404c85811bba326c0098390815f00dc4e1409980fa0f041338963006f01f41e088a30c1a108428980371076026414e8589014a225428285831e4614b487740a586921d0c17180cb014a063a04cc60d084201941f0860504ce107c2c48433015e234c25282ef11e614ac23888df0a82147414081c3013213ea057cf0f0912427429f8397015d10ce6f98f0520a2129417784310b661f5405d441f84ce03dc2c4889510da088400881530dfd0a7620b80a108d5099e28983490e861a9c133829c87830f0401b8f51006e1edc1e0c03703c908ee1939204833f097c601407d80fa13e403e823b033e127445185130c1a10cc210846d094a107c29c846b0781127601b807d1ea200dc03e87b688af0054725419f80fa13e403e823b033e155c451860d08ae10842898037087e154c037846d094a14cc0ca849d064e23246ef45578c1a108408b87a313c211b20cfc07d006e371c7a8819f00fa00dc1408d31003219a437288511ead14ce08d885c847708ec28988a300de158224ec06f07230a0414d895d064108ee03e80371ea5067e01b807d1ea234c47a68f4f003213247ad41018b0641c203ec101033e08ec3068421022e144c451858900fa0e4407d849d1b0a35b4692852d850611c224ec01709390e46210806b0a2a06cc0e39213001612746b683911a49127612c866908da1b942528c031e4901f60358e8320a20b4424e851501f63c1417784a500fa0b1224ec1b3038e3c141c8c2ef094a237a11dc533002e067c08b858920be434412c852c833f00dc11d8037033e162412c801708921b84191cc031f05067e1c880370b123dc47b582ad1f0d0406080819f0646183408b8421117e227c44182810146))) (q (q (ReplayFast.packedGroup 6 0x14041c1410b8cd21da2084c10b0dda1194084848a82ff1c7c8a786a10f4105e61eb837e813f03fc04f416780d2094a096c94118d5034e1748394815336442c08d7e812b14440c8845080b70964189404991aa0b62023c167012a016c02380d3009202a40bc812d03c6175c07f80fb0e860b44338827b104d05e604a805b1176011a096c00705b219a400091470df21a641b4897305a220bc096913101fa0e12096c5790ed61c8c21387ff228a080c180844b0a76139c26184ad0ca2192c2dd40a9812a016c023858903d5016e02d801b003e011c04a844d1d06115c0f180ff1d45016e41d804701a60254024805b03c603fc05481ef135a162487340a9812a034c023883b0092016c0ef81e280b7131424786690df215e4391805b05de23341a8821f043a16245c38e8320ce0b4421387ff228a0a2416182030602112c29d849f06561baa02dc58910a9012641d804701a6025408d82e703c603ec2c183a51e45011e04a80d3009205e4023805b0bc20b648a391d70af21c8c0548345218e12ac17a80730d5e04b4210817e868b15e43918703078d02a62cb88850ffe100c43f404982f2011c04a805b0092078c07f90a88093001c0b0883501fa3a4405490af00360bd416c8001228e1a0410c891704f608841278253197a09541a2838b009207420bcc5e10aa102a685480fd1e21011e04a844d01a6127405484a502f2078c1a4874304f618c474e8047218d05e625284f322be046c0bc8ea68153127404a844d01a6016c05481e3215e0d241db87428153046c00380a921a9127604a80d3093a046c84f88671d1e109c279801b0405127608d90968153129c31e86630e6e10848eb91470151113604a811b0de2006c2c190ef100e41921dbc4a7076d10f605d9060886742cc2c0909887d312ac17a814d0a950ede13d86308643109c051409590f60c8404a8037013e099c2848743107609ec2c4858321de109c051882c8763160c2c48ea484c3098485c419188d614d40c84239844200441a841fb85a207ea04ac167012a16241f4886d044210cc16883b705e241ac1d886690d8a1be40fdc23903f510ce34f83b087d302542c4886d20a20e841d843a585de0b6445c914703e2085a09fc427050604fa04ac321074a16242c180951b050e961d286690b061b3c372858920ca09641cb824103e20b0410b43a58b1241441d683a18506427a1cbc2590cd219fc36283ad041e07ea190c321003e155402d8321003e005c00d89411a1d0c8601b883b064216241cb90991d420b4424890e0872f1c1c2c190ee864314240b381e301a620ec173c5790e5e0c7415dc5830b1243ba133c583057509862408e988337128c2528f2881a7162401b80d28177160483c407d93de3a3a02dc07d09de01f402d81e3017603ec07f819b1c0236cc2a08dc2833701f402d81e3017603ec08d819b1b5a15046df419b823637ea03ec16700b6078c05d807d03da066c07f80070cd21b3c37c81ef111e420c1b4862a83df1624429419b81fe1fbc33486cf0dca066c82b884d216d066e3a1827b10ed01f60f6803700b6078c05d819b023603ec03e8e830a823c120cdc11b0cd21b940cd884d2139066e33486cf0af21c8c07d80ff03de1d0c13d867b04c2066c25f869112cd098678886af215d07be82990551e06129425f41df81fe077a03ec6690df21b3c08d800703d60da403e876683d7001c0e2c6690d9e1be41b490d4817702ec0b3c01b003e1b8a094c3ef062902ee2c486ff03da016c0f181290176162444b80610cd21b3c37c8369105904a609485831092170a094c1290b120982094c05b03c604a405d82d102ce19a42c482d90d0a1be416383270c5e10a42c1906500da1d0c13d80c30d9a06cc4534167817604a401b82d10922192203ec2ef00f904a639a8849006e1c3402d81e305b21a1427c8429116e01b41a4874304f6030c0d982110a8502ee46880bb006e016c0f1812901ca138c48d8202825302ec1d287010741039603683490e86039417140e98b12384205dc0370f9501f625280ba80b701f40f580fd03de0b9c13381ef00fa07ac07e8461006e071402d862508c203f402d80010d3219a437c85790e46109c8a282030932138c239847d0c520bbc0398db705a2059c161405b85b2475c33486f9000a001c302809b08520c8407483d7070a14c442082ef036a0d4413d81291d9e086c110814b05a2016c16189c5196d0e1646082d109223d220e2c0fd08c2246c0e28dbd092a22c20e2c1c50b2e14c445841c58c660714442426783de01f40f580fd04ce0b9e00f801b0cca38fc75381431b59099e07e826705ce37041a88e2103e21242173cdfb05af1604701426781fa181413380e91e62155c2a08ece81d311248dd85790e5e19a43b486cf051610ac35888ad139600bc06180c10b7e170410e8385089a1ebc33a876f01d2191416b426781fa182422491bb051610ac3f98f1083df01f40f580fd006e07bc133801b1b62390475d849d1d25099e01b807d03d607bc13380fd08c2154c299887283df386c21980fd0cd21b3c8539105111e3cb20f5c07d006e19ac0f582e7072e151c00d83e903de36da1f4ce9d09e6128c8af8db4872f0b9c0f583970a8d0c7621389f285cf18840f5c16103d6007c00d82e7063a27e442c431d8852006c279843d23123b3a173c43303d7) (ReplayFast.packedGroup 6 0x3ea414187ab1fc10d6e23286c90e6d0cc618b835b06623f3c0f187b71f590cc601383d31386009c1e9830b070200640c38d3119e20cd4216833087a70c2c7e58f511a921f341858d49066a112437087fb1fc10d6e1ad83d3001600749098e6687a70f4c1af8ff887a7270c1c0c35f1f6a00dc1418981201d0d7e2bc872309461ccc1df86ba86b73f2c7ee921300160afe7d48037050626047f34027804e1682057c2f10fb9009e18b8027015e02c414bc427030b0c040c0c3bb0cf102be0138fa905063f7c21380af1f9503164678fa8804f009c0c08185052e031414b82bf1926316c6418335085a1a3c198c9a107861b9a15fc3d900260c0408a842d0946378214bcc951baa3d447e5802d850e10b4347833513421b7c8a786850059079e22486e111323eba0c2c18500d6002400584490dc2079c7a78fa7006e11547ec41e788921b844e98037050622647ae8a5905350616035800900163d4433486e51f9622647d44027804e06067ee8ff3030a325c1ec8180830b128c7fc418187a61c7c8bd84650902399a013c0270301031664c8ddb098203120c0c18103c21f0415487bf0309072e19b8702830305040a7c0371f5105067748fcb1fce22347d441218026060204bc1c70e92036a013c097004d03b61c280d3006e18346478fa908420602069c38501a502ce6e789831bc5009e03792130016009c07684210166228c28984110142072c21f40b3816606046508c5b0cf6324a076c60d01a702cc4ef842d06020f643e04027804e484a062c3d9024102ce7e58fe70cf6375204bc7c7012e1f1c3b780b31fa2400c7d783370506464480040b388421f1c3b780ed0166324c6308c8f070212041419187029e0ba423740b3882e01bc1ec85950e321c7438f8723229e19f4198916d232e16047e980750016071c05980d304f616fc062803d029609bc0a0849905d244fc0f38e5c81a7002c0e380cd0fc2035c193803d01a60b22076c4211f523f9c141835e812f105c0e3806f057e0d6c04b80ed052e062a3b7c8a30a260a721afc42f06be3f92217cfdf09463f921c0c327066e0c242898ca0866710a4196c28102b90c16255876e854f109c59e8fa7050610bc89f8a4908aa300c8af85c1065a0ccc18282a723b20e023f9d1c1018100b601683d089bb19ec26e846c82bb00340ae402d805a03023f8c7f90ff51fbe19b87fa8c0f097c19b85ad0c0d1f2e19c87ca8fcf0ce427a8be28fbb128c0d647d785de14a4252817e8b1f12ac2c74791885a1e42125c42d0495149e21685268fab120409c47cb89ea468a024c00b0091096612c84cc8ac307cc2b047c7804e105a3e2c95d018500be4e591bf005d1efe2c084811cd5167e33486cf0df20da21f7c2ef04250c5618a859f07dd059e08981668f6f3fe47df87c91fed1cd60a985fd04361cd23d7c481067217523d4c66f11cd1e9e3558fde8abf12e42af47a38c1628e23d0c01d00323412126c06904de036c18c824d05f51e2e17480da8efb007c00c8d428c431d3c4de46099fc63eec3e48fe48aa7170c2a985e10c12198c46786208eef006400a8e8e805706640154135826a276a3b7c2f50f7d1d562c48d588ad3008c034826b01d615a23a0c7551b051a86012895485570bbc46681af04f61a843a082aa8a2f03fc3ba851108a2064c29a85168e6b095452a470d93ca280c3974317912e0c5a144ca0105111c262c08e2a8e0718dc1ef46ff8032132237bc6f10b0a160489046f1a1b615fc86f46eda1c21bae2c091228dc726dc81346d58b0242ca369c01d0032344a359c6690d9e1be41b480030a6d1ac600589bb0af51abe7f380191aa90b9e2c482e68d4f16043f246918b0244da347c33512c101de19a80768cf70cdc4b046638ace198a33ac57f205519c6726801d1ebd19ae833801d1d1118c673d801d2059155e2ab86308ccb3ca400f8ef48cc73a9c0078cd08cb33614328c0151d4d192e6c480151d55192673a80151ab118ee31d801f003a38e2319c633003e0074737463d9fc60074736463b9dd2006c71f46338c763f92318c8651f7518be140823c8b3f0bc42cf462b9ba6007c6fd40bf885602fa314cfa9002e35622cfc00b0b3e1a52312c01b1d5918862b38c87001e394a304c56718fa003c71f45e18ace32c40078e828b87159c652800f1ce902c632c80b08b7b10ec2cfc25511250f9617083e51ba90b8600f82e08b2f159c652800d1ab115ee3e686b30716343a2abc01f003a397a2a0c69d0a811556448880c8aa7159c65d800f1d1d15462bd8ccf0afe334a2a3d0310032357a0f9c2f103e607e436a85928a831c247d4453b85e2224a299c6cf0dca2562298c5311c2215fc70a45318b02264a280c58119f513be4c384ee894f27d425344f99d4a15fc75444ef9e4e15fc79144cf8b3e16fa256c5fd0d1e054a253d0a10afe427224fc8cb0f4d1276835848f8b02423a245c5812271113e215828b089e272a1b0c9a506c2233222bd0c30b02428a226d0f90b0244d20b5c47d02d50fae2028952878f160482543b78b02379a1bec44306f90e561df880486970d2c3be438b803e1f1a1c2c3eb099d011e0f480468707004c2de4351927240ba1a2c9fb20210cae80f858120450b9e2c190f48587009c0044289a0d215fc832421f8b1208762c1902a83df3f8c2f78fe483d7281481941df81fe)) (q (ReplayFast.packedGroup 6 0x252404c4097812e07840624097818a270c0d280c5004e025c25281b703c602743a1827b027e109c23889d2827f1d0c13d834900d23eb4177821511ca152c0d983d707b2052c10892050316325c18387d2813b06940628097036e078c01380690139025e0d280c5004e070c03481e7084e0a9c0f18743012e09ec09f8ef4812f071c1a4874304220c2408984e30a1645cc04b8499063209ba0f3cff91f5a1694391873f0e660efc2c341c3834a03144ed8581093e0a7c7fa41a5818a270c0d1c027018a276415689d2818b3f8c0628fca830701c428d4141894a05020bfc6110b3a16ea064c427085a376204ec11f05fa05fc252809d1ff63edc21388f30a5a032427181b304750276179811f04e218dc0768999064e02720bfd00f141a3fe20a0c88b051e1e02062c027018a3f7c2178fe5029e3f7421381751ea21d0c13d88011f5104fe77183211dd903c6213899081c7029423684271bb103160138fdf1fca3f9c14f8fdd055a3ea203bc427044d009e013807701c603142d0813f01e2189c01885791f9e1cbc21388111fa504fe2ab80311f7e15e439787d908063f0a078c605028205fc19a80f1169a2d2c31980311ff204fc803417f81fe078a0a0c0fd08c200c477687010fc9031601380e301fe11847f18fbb10be3f2c0628f50827f109c19a80f10f4a1b042bc846d04060c0433c82850ed6130c25484e70896169c41f40f185e612ac0bf40e3804e060c01380e31f96046c7e840e3804e03c4071811b2002050417984ab027e20840d18f54827f046c00e8031027d050608d900110c21f247d740e39fbe009c0788077085e3f940a082f301c63d440d1c33502ff0f7c06485b907510506013885d0c123ea2071ce6302fe14fc8a284210c1a3f7203bc02701c603fc07e80771f8a3f5431e8f591de6124c7d9407782820c5c4e180fd01fe01dc00e86330c7639c445980ec80ef03f407f807701fe296407e81a301da0b0a0d1c0fd055101de77b900f00ee3d720a0c0fd02823eea071c02701c6060e7f1811b1ffd04fe14b8ff281c7009c07180f19f76046c7e040e381c6046c80190011fa20cdc076882b003a046c800833701da079c43040ed89561c0a071cfdf1f963f9c2178fe5066e1c0c31b81a310b9009e01385a08167272c100824a805b04fc1ad4027862e060c07680b3005a0f8414a8427004e070c14380f101c6092417e89330efe3e9c2c88fd681c73b9c07181a503c507be1e4868a81e33f2c078847b093218e438e870b1fc1070e1f28706830f3ba47e58fe708a63f92059c027005a03b408f8183030e277c07181e30166189c0d2c0f1066a0a9423d40e3850e1814213846102c21dd424c83ed22be1b448a281a506f6100407141878c0a109c2308fcb1baa0a1c078847b09320fb48af86d1228a06941bd83350a3e038e38e80e30bd103c6271851101e20cd40f14183805a03b42138187052e007431381831ce1061e7e58fe71baa0cdc0f74183866e0ad2093c00b22a20e12076c0b30016002402f857a816700b43838026805b060c4d8802d0306009c0598187003203b42908131038615546a3833d1a4103b60c380ed07ca10b4143829d063a29641f686bd0c32049c1d48f4e863b3d7419e8fd8853b3bdc76887910cc903b600e806f026203b421682870c7639c414e831d07da1af409386a51f690c7619b862681db36e46f1862b111a373a059c02d0306009c059831d01da104401b8901093202946e740ed94b225840768dd2863b01bc09889db063a115414ec29d0956072c6e9431d9dea0a746dc42bf87fa10841fa40b3804e05bc016818301660cc415f831d1da21f3c77142bf82de0afa18ec88d13a5076e287847908f6134c25e854f03b502ce013816f0306276c4e18027005a060c19b80b305873bd44468fb48167143c23d84990e060aa2016c183005a00743588e66805b02cc7e780b3005a3764143842d004e1b0426e81e2805b02cc0168fce8323064423c402d816600b40f187cf1f5900b60598027005a250404a8ffb1f5a0a0c16140b3805a060c18e802707a6119420883310cf602ca232c901093202944ef44119fb23d743478de287a70c2c03781310a1e0f4c22a829d0166374a14ec411053911567eb867b1bc1104619b89c287a735546f18e71085a0a1c268829b0d0a1f121c0c8ed01850c7601681830616009c1ad816f06390d6e035850f038e145440542c3866e46447fc402d830626c40c18027058600b429089c313b60cdc076c67b1b9e3784069c283232100b616180ed005a1814069402d805a3f6401b8fa6805b0afc01b8c8f1e9600b46e740ed81da0b0e0b782c3027e0c7618e83319fb23e9c52c88c8863b0afc52c829b0506274a161c06b05850afe7db87cf1eb90ad67378da7053b10b42f7413f8a1e04fa0c1cfdd053a0c2c2bd8182854b12641f6429d8162060e15f8fca827f0a7440540278b421ecc18b8027027e1dc4154413f9dd23f2c7d484a505de223409f8fe7006e3f72013c1831fbe009c7f984271cd200740c2402783063f447ef8fc1004e0c2c3338faf006e0a0c4c0900283070cc40c182a4854f12e44c842a59f76397c2408fc703b3128c1ad41838662109c1c081e3063a13cc393872b0e5e451c0c185d10cde076415383350c7e0a940b8c2b502e10e06013833107020a5c07b838a8703) (ReplayFast.packedGroup 6 0x6341b181cd0699114e2298d010382368a229c8c50a0110d62408a03035e0d5c39f85cd064e05c44a141c98ace0722200c5811a2d07261ab8581066e3b320b1c2cb0ace058c0e4908920ae0ee47b641c983923a0482e8caf1ac63da424080c722f612d20e4c5670b02072424083bf87123dbc6b385d52121072672783b91d19058e0e484350596100416f82dd015a058c2b383bf11723c221dfc3bf058a0bbc71d8f0d1a463c1c240845189e212121dfc6f30df2453c22887e9077e14a2228cc7b0b5a348a21ac9eb0392280416f82dd015a13842f1877a815b105c49387db01590726165843482c73a0482b8caf0d2e3c0a056c0ad000607242a1816309ad10d621a85811d0e420482c8f0b09021fa2200c585080110d62b384350df21604743908120b232d46b38df709020b141ec800d0d0d10d621a844b8b02359a21ac5810d363a1a20ec45b08be1072217c06d12390156104890d02f60152161d0ff0afe43d2127c0690226093a079c06901aa033422e80f2849f094c161824e882306bc224833722da1b8432a44038b0a1bf2200d095210a41ec6b483f5880a13c400c916a87df15fc6c143ed80f638121f2d05120ce37cc2a6906a87bf4184213906680f7082c03d820c87a716bc2648f2886cb048c104416786ca059a1e4cf29055a3c7a1d4d0cf21a2067c6be402f9c16432c86790d521a235f4204802e873b43e487087ad21e50db61b68df2872b161424540c9884e14cc8d3916301920f421c6c7a306190e2e00c8956870b1cb4872438180d60c321bfc53106fe0d6c4c5437f86b61cf21b6d067085a0db21bdd1970cde25621b6d06320d60acc051436b8a6213bc14083ee86cf172c869403b85de00ea1aec3350b790d6e19a862e86833da42998f7686630cc483840438086093a198d0ab1c3a445420d9112864309ec097431d847a18bc363403b8a92129401d4307866e271a0afc80304d608b40af42f3831a0d8c4ee42e18d9e1be44ad423b851608ea161c265068602b203dc25500f5028600280a0832303ec0c842bb8006145a0d2c0fb0349007e00f86ae856f1df431442b585761682083c84b020d00b607d802c85630bc48c2875e828f19cc39f887c817b19841e4809a813b0f241e18660807b10a404e403b901e469c1ae83d4801b126417480010cfa11248dd80d9001a0f3c01f803d041e052c0a380bc801b0ba400680010cfa03640ae852f041e06cc311803a8553165406c87f2854f12ac3238772854b138c014429d885219120bbc1772191089e214822680bb0454210849900b90a56216859483830b6434285790ed61c8c216828712c2149c12385c10382030a136ce0f061a385a124c4f717c508ee216815c808b17448b6804484530cdc0fac6690f3a1be40fa417189c60e32022d17b067213d40228171059108562c08e0a8403160488140a180de228c28980a103cf144c451806f12d2064a0f0c47d08e5074622491bb128a10ac27183808387100c3ec41a98b0235b200fc01f002e362a0d2c77508a214440e38095096612c40d441a3884e1912050c0a10325062e2c0912e830f1ef4851418190763f6a0bfc0fb03c505e600d87e2829f128c2528d2c8287160c6d04135866e43ea087c589006104060808fbc814f029c1b68522820b007c312402181d600842ac40ef81d6008402a40c5829a20ca04fc42101a1025e0358565086a1a2202bc2290063015c018810480af3f8c018c09708c2009c02b80c5013e00c41f0842703c60a5c00e810f000e03f4415857b0c4e159c1a085b502860bbc17080eb01de0e740e882b704f605e42ae410f804e015c0188297001647441c540c987761f62018c097018a009c02b80c9003a043c0188e66821f007427f8e668193009c064810f00623f3a087c0311f5a3fe4003859e8193031402b8097004e13fc4d840c580ae032402b8097018a03fc08781e3084e04d2087c0c500ae00c44d8410b8216092a062c10f029e031402b85811bba3ec4059849e829f276c02b40c5818a015c0a789410b0220a46a7414f8b020e0c64d40c5818a043e4e18056818b031402b8027021e26c209fc4ab1115043e2c08ef10b5e3ec2062c097004e015c0348581093e3fd48048fb10c6e00b42d28f5700521e6c19c84e30c29015e04b8461004e0314005810f013e3f2c7a8814f1fba109c09f800701fa217c2bd80b100ae37542768fe480af0d0407580ef073a168c15b827b00ae3ea41eb82ef06fd04fe01380c50af6018c058410f818a025c0138fcb1fce04fc7ee842702fe03fc731810f03c505fe09f8fdd0016109c7f38fcb1fca06fc7a8806d001104fe7e58fe708c204fc07f885f0d5a0ce40768fe4827f002c09b40e381fa1d42062c097018a053c7ee842701c612547f240e388c2217c40c40c5818a109c04b8fe7030e04fc07e80e2827f3f2c2138fe5037e3d4404b81c7082e03f423682030932138c235920508ea0d9c29a88b506d5038e21383e10dba038a062c0c51fba025c0138071027e3f2c7f38fe51fc23d446ea8637067219a421687690f3205fa09fc0ff0a1e05f44a4843f0a9e11ea062c0271f523f2c034859f1fc9025e04b81050189025e0628635018a025c0f040c98b0209b204bc0c51386025c0d180c9018a277c09f83c3079219844d8413f9362060404d409d872a1b0a04cc2b1088e)))) (q (q (q (ReplayFast.packedGroup 6 0xf32020c0450ace020c020807f189a31644628c3f010e043662289e718ad021e0168c43111a315203fc0830082011429c87bb0ace19a40d785810ba2322419a89e70e26000c0028c73054a2f8a020c083008a159c03f858d07b21eec19f8581010e34f436085790cd20b6409083570e2e1be438985c508420b2400183f7041e0ff40868040810f34144f38d1c80ff159c022808300fe16041ec8121022a108424c817d1d2e3dd4043847b09c60e248d14087833211242e381af0ba2001c00284ad07f60fdc27183fd234605b4043833b0366035c0678e0880ff16041ec8a030cd20b6438b86f90b8a062419a87a509261b0438983570592083c0208049007e01fc722410d821a0f320c4c12108420f640be8a030e2e160407381c91f41053e178913e81cf07a40568e5a810726cc0228567010627aa063c1b30add020e2c0866902421be4210817d211e0e2432e4045808a046c2bb80450236020c06384e08107011408d80830bba039c0eb8c6e81cf011408d80830bba039c0eb8d1481cf046c00285670cd2251c38981930bad020e08d84e0808b01142bb80450ace0bea022c189008a020c063c0c70b02446c1c1841e818f17742b38581024210843068f9513ce44b2041c567008a062404183d901ce031c2408139029e35e2063c3d91a1a3a4c5018581080a04543978717018e0f32073c3d90ace0a64240858101ce19cc090873f0e2e250c1e683e31b21039e1ec84810d0e126c3eb8605140606bc090873f0e2e17344a183cd03ba0f8c2068bf905a60cd4360819901ce014214cc40107b2280c2c08121022a1cfc3978717018e119c1e683e31d71031e23183c507ce3ae2041c0c713de020c001806b0b020d32063c605057e12040638581053234f42bc86690e7e1c4c4a1800302c7138c0b1429987b21204343849b14060efc33481210e7e1c5c001806b12860f34256871315162a1c169418989c226cc22583d90ace16040c48e87090219cc14c418987b23a1c24084b5140645ec0908717128610841e684e307fa0fca063c3d90c1a228c21083fd0b2a1c541e64045808a177402282a90ace062406341c9866e07241ab41d78ace06260c48ce3066e0a6c1418ce08313064c6cc8337118a33e46cb89e71a760f64178865d054e1bcc0c48d2683270f6450181930b021c5c89781c98cd21be426885c5066e478c14d879d041e010450b807f821a01fc1e640c78ace07a468a8c6f1d8a02b61ec8a030b0a1e6c0eb4045808a0aa4056856713de1204063843514061cfc0a78943198e13c465f414f8b0212041ec8a030e2e0d3c1e640c78ace14e4041800300d627c41f64083877e1632022c083055202b42b381c90736120416782cd008a15e40d7873f0b9a250c0ee814f05b61cec06383f885b732342af8cdc829f1aec250849b0cd21b942bc879b0e2e0f6409083cd07c6110c1fc8319066a232460591a506f901161cd85670bc6053c16d8c59188a011462142db8b0232243d78cea829f12041ec8687093616040a7833f1a7a1b042bc88c9035e048438b873f050217341e68943018e077453f837c829f12041ec86870936280c1df866902421cfc38b800300d6250c1e6807b07161c4c5458a8706f9011602281ae81070aa40a7856701060b6c24082f318a21cec62c42f38902280c334831b0d761c5c37c849905e633742028185079e0f32179c8c50e76478c62e878b18fd0b6e6368c7507ea3102041c56707b20b6c24086870b020bcc6d081390ace0cdc462808285e70f6424086870942126c0b08a0305e606bc090873f0e2e1e6c16782cd0b9a250c1e681dd080a102c18c8c0b05a50b6e16d8d131a3e1cec2788579078a0e6216dc3d903d2280c2c28121022a1cbc38b879b03ae3af456f8adb080a108c1f382ff0799075e16c85c50cd21be419b91e3141e0d5c14d879d05da0bac13e820f04ba0b6c02091d503ad053e2b3814f05f50c6633486f9066e478c272829b141e0bb44e042fb8b020d7c674414f80de159c1ec839b090204e42c083bf1b3d020e24c814f19fe071c049826f01b6020c18c84df05f60e1c4d343bf8902280c1ee81628737159c15fc35f140d0aa615484e08313453c8a381890b290aa61548a3b090216041df42a9889628ec24082a9057e32e42288cb2857f16042b383d90af20a6638b829907990aa651d856700de12042c0875d22f6250c2718cb502c715e438b83d902420afc1e640ad8596058c05681c98ace07240c982a883630cd40d842a9a17a35cc6608f7306761fc485b41c98ace07242bc81af0b021cfc2e689ef090204747ba8199018e35ea0e4c5670b020e6c1ab40ad82c602b42ee82cb0ace064e1ab8581066e44ba056c1630ace0aa40e480ad0902064c21acd710e7635ea0c9c1930b02000c033834d895a380a056c56718ce343474983d9080a15b44fb86611c7a0b7c16e80ad1b550726165856703920bcc1ab8581066e3682179c4350b020d5c0018067066e12b471841c985960722154c1630ace01bc1a682a90b1a064e24082cb140606bc39f85cd12860474271819705e6064a154c163069a159c6338d0d07b215b471e82a91b5627dc16f82dd01590aa614082a9085a3a621a6c06f0596159c2f181c9090210d4229834d064e0cdc6978585124e0b7c6d2434d85960b1c49686f909c617b408e81970326) (ReplayFast.packedGroup 6 0xce0458053009201042a2805d014219a437c80331d0641a445782f120d500ce01980bb017a0b546d681291d5500ce1a9806f0c1a144c05684210066343c1968dac806719a437c88af05aa0bbc1ab83270066216c1c88e0e8143151405080af1d3e030472989e71d5503061a9860d0a263a8c34f8421048e0a6c3518e3e815f02bc05d82d5017b0d5c24883351f0d02ee7c289e721f902be03583530a2602b416a866911720d5c19383091e4a3c840578532815b0d4c6c390d321d2116418690fc80bb151402e86690df202b48308e8320d2417c6b28df305aa22bc25f88b9001a3c12056c2d90d0a19a437c80ad017a0b5426588af11720d5c19380c1006602ec15d80d9895a14c2060c3f91a723b647bd8dcb001a12fa05ecea11a1e3a7c1998dac80670b5424882d90d0a000434c81470906138c2ba811d032e063c0d98e17050200cc0a940bb8db2383c6c0815d09764362057c0050006000434c8147090605c2056cd871c2a437c86980d9050210a4060405d8a8a181405686690df21bc427c874100ba43c416a88b9015e132c7c040af8cd21be42bc873f015e0694791405d8cd21b3c00086810af21d8439787890afe097c3f8827d04fe0a0c5eb90d306520172057d0cf21e24394457865f0d7e0ba42378f22815b1514050ce8320d20b54248906a8117014c25340879ada414484f82830f124272041c0fb242501fe69f8d2b082e33f202ec0830115014e024804100fe1514029906520be028402e9061008a021a02ec05d1ac902862a280a10af2418c835838106d902868328d650a8a418402ec4090ffe419a029c1e900ba02841a98053015e16b412f86e50f4a0c8a050c6690d9e1b941d480ad015e19a436780830dca000434085790ec21cbc30285c904be1fc44288c03129e0cbc194827d01164372041c2eb0446085a02ec05d0106014c05080af8cd21b3c6c2814f1b11028622c85ad04be1fc437287a50bfa300c1938e1300d6439c7c185b30142105c0cd405383d2360c2d686cf0dca014a041d0cf1afa3a7c3c4828321a1017604180af00ba35fc3d68d8480bb19a437286cf00021a042bc87610e5e1c8c30285c904be1fc4428894f0f4a17f4601832f065209ec13e805d128e1db433f82e905d6022c1fc8f1f025e3832045c4090c8a022c21191b70b621934394823480bb437402e82af1c2d02be33486e50d9e07a4056c0531b0502a629b90f280a72f445e685c90b1643bc6018a4900a644fa041c6690dca0ea2024c041009201fe84e8e8f1ada41441d0878880930104024807f20be01048328545010e151433486f90af21cbc020906d010641843dd85d30cba41aa041c0051aca14ac204864512a637cc1f384211ed6138c23d819109320aac782407f8a8a01fc2a286690df2362c19b865d1b1101fe334807e809301040248082810f14dc8354083a0da418c82f85450af21e0c83380af20d5012602085450106360c6c58d0f14be360419b85790cd20a6c3ce879b0df209fc14185ab0092197430986110f6213ac3204083808215142d6807f8dca01fc87a819f21f501fe19b87ef05360a0c877405d80062144204864504f623ec38740498cd21be419b91e30536283c1ab82ed05d609f416783ae808b000c00281308083011402088470082159c024405384ba095c11240498b0219a4367910f050608641789112808b1e54020c0450ace010402480531896313402e8c51030a109c62a405d86a60432029c04900820114029805d00fe32fc66287ad198501fe2b386690dca160403f808307162264002870707f1020e64589e719d901fe2b3877501fe126467289ad0e0e029463f809518b9017629c85670b0219a437283531912279c44c8cec80a726cc024c041008a159c024844b00a601746b883831aed01761ec81150b0212643ba86690dca01741c18d9a80bb0fe444c8d9280930104022856700fe01242c0805307b205aa024c0530b020f6402e8669022a1be424c877507f20cd424986c10e260b24002820f08f6012427191a31c8901fe02080450ace0f6402980bb00bb10142bc81150e5e1c5c24c80ac80a70f6402e812080830104029899b136614e42b38a030b021cbc03f8cdb080a33ac4a98c8880ff280c397872300fe10140258ceb0cd21b9419b899f10622694174827b18be04bc640407f8cd21be466e8337118a478c4d2829b18ba0ba41908c7e80a70104022856700fe020c043833f0b1a0f640f480a90b02345c0c280bd0cd21e7414d835708461be415082cf0592098c10786ef00a6285a043c58d01fe0f642b385850af204543978581093202a405e8d9d08f611dc271848d07ce159c6d08cfb066e024c4d284da8107112c03fc08307b2010402285670b0201fc043816b940604543978717093242cc073c405015b27941e684e303c1021e1ec80ad140619a404387170dca1be400280fd0392251c32b8ee0815b19a40738087000a1c4a03fc0830082011405680ff07b2159c50181150e5e1c5c24c807f0da902b607f8567010f16041ec8a03022a1cbc38b849900fe021c0e49124810f07a40568ebc8107010402289eb0b020f642b380830af219a408a8e870e5e1c5c24c8087000a03f41708f0d1e0e0fac76a408780fe11ec83f83f909c604aa041c58107b2159c07f8579022a1cbc38b849920f201fe20289e502d6)) (q (ReplayFast.packedGroup 6 0x5c203fc025003a0e74178821300fe09ec15980eb0115030606081ff02e319a4299844c82470094390812302e20834116832481830bc429b853b04aa03020ffc00f003a33520f0d0cf021238720eeccc9109e43420ecd1171e66233c7c8411d89fa000c09e811d20a204f44f5411d8006009408e801d03af19a429985ce82b7386418a910080430094094823301b2008208ed09d0f5a427a054c4290e461cbc382863880970804865402f8d664352001c04b000602bc024802f0d660d52017c0af21aa00bc034859e809713f4001c04b023a02a40ad80490cd21b3c37c80030dd507262078796837f446c0d7c48109a9056e054804b009243746bf811d035e332c0ad823b1c19056e034815a82cf008c0b341af804614dc870415b8b3e4382072c2dd02b502a6219804b8152039400e84810b02012c6cd81d91b3d012e202804a81cb02a40d78049037e07240eb90ef084e03c403b824704063e0487a8f230696138c1a4830901c9075e2bc872f0cda0e8c20487ff1f0643ec14e83e700da0d2470984e306c20c2479241c98092361421380f11a72362414f80a30bb6362a0dfc00b0cb2192c25187a3104902a60d781bf0f1a072405490e5080a1ffc89440a98f1a072433486f90d9e15e43918049046e02a420287ff1842307c89a82f10cba28dc2c984910432008c16682cf05460ddc67283b30d9607fa054d0ef084e11b4101849909c611ec00280a8800728dc001836883931e346c182971b3506fe0df81af0b02102400a85790e5e0a743ff80491c2601a42cf90f8837f16040d78d81037e3614213846d04061264271847b000a14dc6c441bf80823604024800b0a8a08ac0948d85084e072469c819d0596192c17881bf058a362c3798043228e29dc67b41c9801601b407f800880971aec2bc87710ffe128c39787170cee012c1f883cc835f06a405e81af069e1ffc85f41af817a1d4c3ff8424835306a46ba41a580d2010c06ec26501ba08220b3c22b0252010e034804304d2059a021c043041904a6117871a808301040944137904604da0cfc22b004629144048915088208320c9c5811d4102ee2c08d0e8083010409e80ba830b01c41a48513057a187205dc193008202ec0c2801d13ea13241ca4185808202ec8508d87002a01c40c241938b0a064a0cbc0230105064e02080bb094e0fbc2bf90f303231a6c148418f80e222aa090c769049502ee05d86f6823b1b4c00a8d7e8177010405d86a1121e0b941b182508177047405d812106ce063c87888292265063e2c084090ffe43da0c4c339049106162cf90fc823b129c16a811d0b0a15fc24890f2828f1a6c6ba40ef804a038c79283071e550106020828881b303f43884041894e010401280d9033a08cc0b982cb121a09541728313063e051c07780f706d505ee40d8f7a825f3cbc2c08f1c81b3010409784a7004a04a42a8817b001e19cc02289470cd21cfc06c8327066a13bc29981470612138c43e894321ed04be253812f008200940c2836b01ee0dfa0c2c12f0082250407e817d833a08cc0b5831f01dd04be0978041004a129c0948551001e19a44a380d90e2613bc0d28146825f01042538129004a15440078411025d05ee2fb838482e300941b2416b8466008402a415b8462081a0a9c00d139d053e4e7800d0149051e4c5873c825f100c1614129931e13e2090c741024217242c28740824316046ce411d8afe1e3207cc1b301f2081a086c3d90519023601282330119042600e84ac818317ac1418662817b1ddc686801d1ad902ee05d8d87003a346a05dc019002a3aa2057c0af1a2200746be40af8032005474f40a1804608cc2be817280930124050878f1aca00746854055804608cc0b9819d121a01540bd831f02b50286024803300460282056c537211d028629b849c8117019c06681c70ab101fe2f5843b05061aa202ec1610ece484c870405385de12940844049809200cc011823302e6067448682550596014c6c2828305623622029c313099a0c9c02982ef128e09e4328405380a6005434f82b10c95014e25686690a663e0c70989271e49012602e8053009200cc0118173033a09541658313011601fc00e87a11a320d4c0648d1280ff12b44a386690a6601fa045c17304aa067416583130046022c00e868307261e843bc8d190192484c369408b82e609540ce82cb004608cc48684ad0626251c33484cd0b0214cc1938f9b19fa249c695406f8236231a02ec053003206bc8b68033033a0b2c16282e9058e0cd40b98255004619a43678a3708921b8450185810e46251c1c584ad047e09ec7a08e33025e3e8a029c9c90066067416580230466243400c894707160d5c19383351f1e3cc449387351c3d0126024803300a600cc01184110cd214cc6d1404980660124029c78504660a4a024c0490066008c33484110a6643ea024c03300460e2c0244041808200ca024c03300461044348404586ae194c3ce404182e609d40ce40338066010465d8033008232c402480330082014c2a28cc900ba00140228ccb0e0e3342029c03300821514666805300bb19a42998cd080a7313c63485451992000c2bc805319960c3466a40538cd21b9426891470af21c8c5158a2f19a21ffc6019145227e0ffc203825d04ae126c25082ed05d60ed2024c033008215146278cb119ae0cdc3ce825f199d) (ReplayFast.packedGroup 6 0x1434092855307f61234210843908e501fe0208003001a04f4012872101b205ac01780ef05c217e403e84151d4e163c756407da202223487c405f80be425c00680250006019484f909b21460dec186405f800600340128461212e427c14190a300be37ec2c8842d0a663c3c44291a7011e14841ea80c3030e12640d9850504e5017e00680411d1e0094390813d01b205ac78783e91975013671881bb0639012e7038dfd074e36f2024c0fd061500ee84e811b216d00ce05a804c805f335c63e8cd1111a32c2006c00d000600bc011804b009200ec758878d1d960ab42d78136805f003401780030066012c01d8d170dfe3b2a025c00d13de00ba01dc581005f0034001802f00763a3c74f8eab055a3a8c0c787bb1d5a394c19c865d0de6451c75389cb01da36b442c8132807700340248e8e805f003400180331d1e15142648eaa801b017c001804b001a02bc0178581108500be057802e801b000c02f80710096003400e803b055a046c24085810eb60c440b18ce88077003400e800300be01f40c7804b00761acc896403b8b020036001805f00fa063c025800d05221a6c041400d8006017c03e81850082063c038804b07c2020c875864b21e63e1c01d83c903321d7434d85790b9a17443b483790b660ba403f8e17001a33540cf82550f2e43e4216828b099d01fe0c7807f07560b743008231083a17944a684d90b3501fe24c81a5000a05240a281b3029605b4231811880fb012c001805f010e064403e835500fd021e03f807d139101fe03e804b21aa35f4001819100bd01f6001805f009601fc03e808b010e1bfc0258581225a3e7c3d7913c810f01fc001804b00be0644045807d00fe005402080030096017c0388581225a44d401d811b09023d143ad8ce907b2021c34381531c5d022e03e807f00be012c001808b032243ac7c387cb2201022e03e807f002a0104001804b00be01c40b0808b055a0bc42d290ed21ce22744e7878304d209b409f824f1e42214c16e8911010d022e0b080150006017c038804b07c2010487590f900760f243b3875b19aa021c0a78e16810f071c10880f30a86093c12280e480fb01fc001804b00be021c2c086ff00061eec00a80711f3e44f419c85af234601f47a2408780be01fc00a804b0d66000c3dd801500e23e1c880833907a601f48d1407f8006012c02f807f010616046ca82ad1b3d020e6c082ad1b1101fe001804b00be01c43dd807f0b02366c6d08d9f1a7a169419c879b01da04ec03e8d2880ff000c3dd80711b16361469c8d8906721694076879b1a4a04ec03ec0fd0549017e024804b8006012c038805f031e13f403f809909c601f42c090c3217e380c0de90b680fb02f403e407f8082012c02f81670006063c03880870006426c8518cbb0ce60c3203ec0032136146c851405f89fa017c03e85812186051c86290bf0242380a03ec0bd213e428c852810b1bf5017e27e80030096010404181a900fe021c011819f025204cc12a8269049e017c08d807d0f2d021e2c090c3198642dc1ec87d480ff000c0258083035201c484d909f2146429403f828f094605843c081ad05d20bd47878867038e036c099830f012e1d1a041c4fd0082000c02581a90f7602f4038807f0106066422485c7010e008c0cf81290466038c12a87b50ab1021e50187230eba17440cc84610006160486190c5217e330c18284c71e2e21fc24c8029018e1472041c7bb0fd501fe001804b00e206ac05e909d213e428c0c390a51ee206643ae844901c2171c03f860f0c22138c0b48277088e0af4065885680ff16ac2d48bea80fb103c85b405f9ee6046c7b8405582260352025c087108e021c4f58033010e008c025858d14060e2c39f90b9218e09842c3404b800601040198173033a02841cf804b06a6143402a862d01fa1cc425b404b800600cc0b98255004602f4043804b009e358c82c81c91ed1013e22486690dc214cc0bb83408097020c07f81da8007000c02581931d71012e001804b009e3a94758805f027a3a1a02fc02501923b1a027c003009e012c001805f0b0204f4741405f8f5a1604753404b8006012c68b8ea51d621e3420287ff1d8d012e001804b009f160474f404b8096000c05d8409009e008c0ce82cb00be00643ff85371d9d017e7538eab0fb20bc435c872a809f151420485810ffe3a9a025c07d0007017c0258003004a017c027826b00fe14ec376404f8082000c012872100be01fc027808b015a0bc429d835d04aa0fe434a80cf1c1a105c13882fd02d6056406640cf815a01fc027805f000600942c081be819b43640cd8f1f018a332a060c4150bf20b82056c05f0dd9022e02f8003004a41dc83e84d509024182027c05f087a01fc001805f004a1bb4178835d009e0fe203fc43300bf000c09e805f1072000c012813d00be04740458233033a0b2c03f801d0cd60f7c83582f1058a1bcc8a7914707a2272c1eb86931be5022e0018025027a017c08e85e100ff15e429b80ad0e5e41ac0e1909280bf01040018123004a1c8408e813d00fe022c0b98233033a095416580c10bfa05c402f816b01d61a4c0e780cf019a156c189838f016e036c0bd4171842a0782060c01d21a2435414182f10bd5022e03f8003004a077400e86690a66257a03fc04100060094390811d027a03040b98233033a0954165807f0922))) (q (q (ReplayFast.packedGroup 6 0x46c7d440d38006046c06580fb01a63d442c1834a81a70034001811b01a6398c02384c50fa23ab2069c00d066a000c0bc805681a3046c812811b00060602067c00511f9033600287a88197032c00185b681971d342c085891de103260818902818f081481240c5853e40b2060c74f205502f6251903081731b6c8104089802a006473a40678842022411f80d7017209ec033807a817705342f886d6816f3c3c84f909b2132283485240b586a202ce2c28674815f1d6412d836e815b08cc3cf40a18be640a204cc581206d025e04b9035085640e204bc42d085240fa047c21f06b1022e19a89ae810f405408d9010810704f40c74081823e0bf430d81b70bb100de001803680ff410c08d902c80fb41041a98f6280f70edc6f6406780ce0342037c00300610196023805f8006015a02ec0031fb6011c86b405386be0f0c1e58138809f006400e8d08809b228c289860d06921d0c17181d51111012e3929046809314f433f404180060c5a01dc12d1b5d00360068589001a000c4e14039880a1e5a019c48903d9003643d8fcb0007003409e803300721e54006813d000600cc01d8039004a0134024803980760104001c0390006003409e80330096013c29085810a31013e01c804b001a00cc09e8795001a04f40198039009600ec02785811bee4244059908a809f00e4024804b8006003401d8461006604f482f906b07ca37cc83385910166126442a890120d900e6019800d027a00e401d80410096014c837404b8076012c01c800d008204f40198025009b160484081af1d0d012e01c803b00920106001800d027a00cc032802520c6417c1c6906a807700cc006813d09f500e60198041001a048c1cf80250e42000c09e806501b205ac01c803b0096049428688c30ad617fc24683fb08e6117c2f280b70b3607f429d848e8097003409e80330092160465a8f0b2122422c743830520e10126006813d0066123a01dc0390066003409e80251d06417c7828cb1018241aa01cc00d027a00cc740905120a63c0c65783d920b60bd41464033809200ec0198039009a012c3b2404d8b02003401284ad062a0074765404b8006003403280250b02389c1c68e2e809300ec01c804b0092115a025c033007200340128e91021237f2024c581216e3a5c00e835e807700cc01c8041001a048c0018065004a00ec286894907f6045c21f84730c86187c30b83270bbe01ec0e982830e1100ee01d80330072003409e80490b020cc2024c003001a009402580490ace12b4006813d004a1604026404b80060034012804b009e14cc02f91a70a1e03fc2838a18809f0034012804f060e3712027c88d0dd1012e3848581226e106c89a403b8082000c019800d02460194012803b0a42143407e894907f6108408b843f08e6190c30b85df041601ec10d804a807700cc01c88470006173c00680250076012416b85330b02469c14a8cc28077013c00680251d3a04247034033801a0094019800300760174092803900de01fc0aa807c80ff00e40198041007601bc00680250e4204f40b5807d8ace255a037c00d00fa01bc388405d806600e4006803b00fe0174040811f0e22046c50d87c92219020601c800d006600ec03f805d0506009411e833701023cd203fc00d004a01fc08f8711082e046c03781b1138d01be08d800d004a01bc274913080ff003401280410e4204f40b5856712ae01fa040c0030bc6062a03fc00d004a01f47a48e47035e3cf203ec0030bc6107a01dc0330072003403e89410b0200ea03ec00d004a159c0eb404f8cb6163c37a403380820034091839f004a1c84001813d00ca03640b587bb0066049428688c30ad617fc24683fb08be11cc2f28421016e12642cd821b03fa013c29d81d902ca10c4346404f8072159c006802508da0542019c00d01b2010400180390f7604f4012872102d6159c027803303b2279c40d40338066017e006813d004a12bc4e340338082000c006813d004a1c8406c816b024600cc02f85811e8100ce2b3825500661e942228fa31dba39640868c8a809f00e44238041001a04f4012872101b205ac2b3804f0412086c2c08cc32186211478b404f8082000c006813d004a048c12a804f006701940ef850f039a03fc0c6847905ee1234019405f801a0094040405d801a442c029c11b0e2100e602f807f0072014c86a83151c15014e006813d056600943b1800d004a000c1f090eb21f23aac70b81c106b6014c02e8f86807301fc02f8041001a048c001803900fa435486690d105061f247bd876f068e20f478e407d800601fc006802500be019403e811f0e22020c178838d06ba214a041c00d004a43e450a876680fb0104001800d004a1c8409e806505fa09c40b5815900fa0e347518ccd01823c8203ed0eb19aa3aac794819b05de031201cc00d00be04f401c90d521a211fc0694039801a04f40128039082e174c4e3879321f100e6006802500821c8409e816b005e01f401c82550a7500e601c8f2b034e3c9201cc2f1001a009417084ab0bf200e44df86f323c63ab203ec07d1e5101fe02f800d004a01fc86a90d105e20a0c109407f8082000c006805f024604f4032802500fe0acc041850d12920fec08b843f08e6190c30f8617064e177c0e94083801a009411e833702b501fe0208003001a0094390813d00ca03640b5807f06a6) (ReplayFast.packedGroup 6 0x1b6001849e80ab20ec01a402b805601542c490db0b06015600380031fba001c00189b0807b00f40038003056900f60038035008e00ac014800300aa162401e90972196435c16890d513da0bc424b889b0ebe113c78e8cc909321be470580990bf609346be87e703c500f601a802b0b12160c86d8007006a01540148589007a109c168804700360d5c193825304f6028c03b9100807b001c02384610052006c01580032132429405b80f1084e25ec27881e31bf61b348b98d6d0932026401e405580aa21ec01a4055805600d41338509006a00a4003801b0b12071401a80290036033a01ec02b038e024c13780b90ae6158c0ab843700a900d602f8006805700a4003800300ae127c43d80070006015c00d84c88053001c00183b100ad001e047800700f2036402983c7000f00a405a8007205a01b46ac402980f2036401486e300ea00ac816902b084e1d3c32286d10e5e128c2a385788057036401486e3003210142bc85810e5e1f648234021810a3562003c02b00f2036401486e30042023c09e84130372001c3a790f2804300a43718079016a023c01081eb027a03642cb816700fe05d42a34021806a00a437180d900f200842e18081014e1b8c03d803d2061020602980c48043150401082b6806b01e401486e301b213c42bc831124061cbc2518035078a40c203cc0a100f20362036c06d00521b8c350826b121e200c16f812302be08cc1a1842f00f6170c13d80da80f3023c02580290dc608dc0408079019d020601486e3027a013c06740718b02411a01dc4e3010d00a6014813d011d00a604080710076356c0558f630a1e00a2055c0811cf201c434d8799015607ac81180290672138c825813b208d00ee0388081015607ac2c080291ab239d4271850f203e04ac7af4005800a00ea054c0050151037600281e681b700140e840d5800a14aa014c005005103460028126819f001438340cd800a0682065c0050615032600287c2818f00140b740c1800a148205dc0050e2102e60028210816700143a840ab800a04c2053c005026502660028940812f0014480408b800a4812043c00508f500260028008810700140ca40818142020404c808100a60f1a040c00500e24094004800b00e2146c818405580d2015203ec03700f901fe04b8a5c80c726b4006404d8b320032021c88d001900e600186e280430014031400f850e109c28186b7077a2282003c4f30e1a27f468440058042003c06a8021001e1184002808701060d6408d80b9094a01fc01c8007206214f40e590330086409c3dc828f0c1603343c087731ebe17d419385131209010e010800f023602e404184a508c201fc01c81cb20660abc8154005810600841ac80b9001e129401c811b08c2047c815813d05fa14f41388005204e10643a78984800b02e408f8083001e1184138811b004240c409e84a500fe00e400280070f72050430180b320661ce41a880dd009a06cc390804301023d7a041c021001e046c8124049800620ec02b4039801e046c3ab800f00061b6a007c00f0043000c02b80cb0761003e00789b51ce9003e19580d1043e003c02b80d90092008400e803900f3404409e86488073008403c80c7003a3292010c079000a19a438980790dc602e433486f908922d4404180390042022c0538d611ab61d3c1ba40a788922d442bc872f031241340d1904e811702e42248b51237603fc135856900f606d4055881e80431b8c045901d049245bc17c8d5706a2008403d40398dc615e439780a7007202ec03d90110fda405a05dc0b9023e05f201cc0a70dc6355c0b9901104aa00e2053c6e3027a029c0b380b4814f01ec40f86210181020e2bc872f1946329c09e8c49034632a2024c0790172001402485c3014e328c041813d195a312419c869b06ae1be416587731245029e02485c3019e01e2024c0790092007406390110c9209ac0cf4049814e067416580490171029e03c817304aa1e940ce82cb0466160480b8803031e0ee4826407981fe00ae4bf8f5e801f0cac068821f01b203fc03c800f00ae25fc1ec802b010b16046ad402b81720014015874b0191003e06c8057001e03fc4bf400f801e021412a826b0f4a27ea042c3d901720014104821b019101e6007832b0172034410f80ff000a3ea47af8b5f16b602146ac80bb041a029c10480d7043601e2053c0ff000a001c05340bb84aa09ac3d29010810b003c19580b901b20014015819908920b2c16a82cd059e02ec2e3820d04160d4423e82550436179c3cb8085019217941b8852501be0f6c15c848706e60ebc3a240d981324092069c1f70875034628487b300060282065c87b043e0b4400d88b90173034400180b9019603f406986ab10bd034e06880030172162435340d1819603f405c80a0818f0cd400280ac8173046c06c821d01a6036405c86e3023640b406390308173015c06c80b90236404406c80d1023604f46ac80890306046c81840d98006015c069887b008e046c2c18ea502f20ce417340d381a6032c001817e81a7046c06580fb1ebd02e605c80d301ab046c10e40b981a6046c06a8fa901a2034c08d80cb01f63d7c05c80d3000e046c0028713051e40c205cc0d3019603f405c40d581a6032c07e80d50172034c37180cb01f6046c7af80d30236001419a84f30e2623ac2fd86691cea044423340d581a6)) (q (ReplayFast.packedGroup 6 0x7d416081f10d6900360038009000a000400b8396801701940024009801a001610f8000800707a4000c00b00ae000c8158001007203246ac8007000601d412f901f000a1e943ce8f5f064e0cdc06e9032800b000c0444001801601540058057000640ac00086490006001403d80990b85001600380030f0e40b2000c0570006002c05a8005000640a481580090002003c03d80bd097d003e00280070246009400190290cd215e402287130e7e0c9c7af81cd0116138c05e84688003000c00280071ab2097c3a7902903ca19a400086791ebe1b9434080668017015c2c0800320960024002800300a64102003c01500260014008800f0016001a00ac011001e001c001863300ae07cc3274013802600f400740138026002400780070006015c00a8019001e15840034019801e001c03280111bf642941139098802b003c003800300ae0ab443d401380d2003a008c00f001216240378006801f0c5c00183448017000c3d34005801200140068009000a0caa004c04901b100160048085001200ac004800f000a013c0658566800b001400480290016009c008800f00260f8400a807b01760204059806b005a0cdc0118c49190a318c0cc87a50d820d5c028825504f60b2c07c4015814a19ec24c8014802732a40b980cb032e095402787a51ec9003e00880290016009c00486e3001e1264009807b0176013c2248297022a171c6548d5d07ae008c0b98233080a016412a87de802707bc25f400f80121b8c009807b001e00641dd809a801f01ec014800b004e002400e85c31cf605cc12a800e802700a40058027001202ec0278009052e357401d870c802300a400580270012004c1ec85790e5e1c5c180811509320044371807f052e039c05d8d5c802b025c50240118012004c2bc8723002201ec14a807080230f8400480130052002c01380010cfa19a437283d9010201ac19b835704820a6c165825504f6081c10d803f01ae027c180400b8b12002600480310016005400d806d194a0014008902d019e1b8c01684c51ebd006e0058009006200a400f8cb10052006a00fc0090062011c005801f21f6205466b401f8012005400580d1045200c200ac009006200a400a8047003e00841598e19066e464470b4021805237ca00fc0090062002c00a8033005232c400dce83092e41aa00ac00b001200c400a807b00524044816869d05660eb433d8d59018207aa00ac07b0016002401886e30d3a0352005c00b002a00240188029202240b415983ad1ab2032c37185b5019d00560058005001200c40148047056600542e9918705d20bc470b906b019a43e200ac009001600c42b0800501ee00a470b8d8910c641aa005c01b001200c400a8047013200a400585d30ac221a46c4400b803600240188015008e47f400581f5100e04d200dc01500520024018856120d50056004803100da02640048031000a356473a82d104b2016c19b8f5f012a07aa004c0050052000c00a802302e6067400482550596006c20b8f5f0626404200dc17304aa000c03d9011205a2284281864907ae023200ac0030052005480840198dc601fc33c4015800607a48168b5b16be329400a81eb066e006405d8d590b2e16b4303829b06ae1e7437c804305420a1412e91e30b160c0c1d74019800607ac816807b0b8619ea00ac003194a40b4014801500f60acc216815d1ab2030437185c301a900563028003017602042cb80ce800b00540248015000a00dc03b82ef000600a400c87bb0ba6461c18b82830569006600a800300f1005600280150032015c00d802908c202bc00f81eb0042160c03e4021856e1e9200fc01b066e21a43aa401b805201b47d2401980520d1400a807701b2001401783370042006400d801f0dc9006619b80190cd21e7437c825f0ee6412a017c3e1010207ac03d8353012e126401780351aba0cf46994035803216040529046805f3d7c19e902c803f19a400580ad0b2d006e81587fb1ab1005600280c901b200a410f8026800b001400a80d8800b007c00a807705de00bc02f80050b12267c02e4005808e004400d8005009a3ada017c07705de007c00a802f0cd2018c37c91e30006446402385a0805f000c083401f802a00a480980290006040200ac077003e00bc00a8029006a328c04c8041013201ec3718029013a4042020c6e300f610a401485790e4601cc80d4015805e00a400f8d57008200547394041805e00a400f86e3019e4062017c01f0052010200fc0350096000c018804700ee0bbc0148589005e01841d280830132007a041c0770106011c0824083808e07b40318e3480c30cdc069899e80971b8c01a807700961b8c0148083205a32942138649013201ec15980a9017e02443378f5f01862684418806081071b8c00c801d0c62109c2b38d09013201ec05480bf050e024433786711062090c061806180c207ac19381b30a22020a01ac077006a021c55f804b819e012a043c003047200c2021c3370b0a000c07a8e74806b00e43718077005200c42c49061006a010c86e40858006043a040c6e3018e07aa03bc077000625f403b80031df101de03b812f00f31624014802680ef04bc01488d3004d01b601489d080ab003480f40359fba011c871402b93f600a6014802b00aa01b401a801b01a901b601e80350b0603a401a406980da001a01ec0690079) (q (ReplayFast.packedGroup 2 0xc04c8001000e001401983c08007000c00580050012000400380b103ea19a419b86c50d9e1be466b8ead044207ec37d400d8012001c000800f001a0cdc2b881f703e90036000800b001a050a007c0010012001c005800d05a2003c19b8d1e801f0024003800103f207d2006c00d000e00240008005002e) (ReplayFast.packedGroup 0 0x8589001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30769 : (runProg 6 (evenMask 217) (s30769,get4 s30769 0) p30769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 60] [63] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 60] [15] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 60] [63] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 53] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h67 h74 h89 h98 h115 h116 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u119 := (R u116 (R u115 (R u113 Z2602 113) 115) 116)
  have u123 := (R u116 (R u115 (R u113 Z2603 113) 115) 116)
  have u99 := (R u116 (R u115 (R u113 Z2604 113) 115) 116)
  have u83 := (R u116 (R u115 (R u113 Z2605 113) 115) 116)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s30769 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z4868,(R Z7550 u123 123),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z923,Z5859,Z923,Z923⟩,⟨Z1929,(R Z6616 u119 119),Z1929,Z1929⟩,⟨(R u116 Z3093 116),(R Z7121 u89 89),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z265,Z5141,(R Z7668 u118 118),Z265⟩,⟨Z1160,Z6100,Z1160,Z1160⟩,⟨Z2145,(R Z6774 u118 118),Z2145,Z2145⟩,⟨Z3372,(R (R Z7227 u74 74) u89 89),Z3372,Z3372⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z5414,(R (R Z7768 u98 98) u123 123),(R (R Z455 u74 74) u89 89)⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),(R Z6280 u119 119),(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,⟨Z2328,Z6900,Z2328,Z2328⟩,⟨Z3579,(R (R Z7330 u83 83) u123 123),Z3579,Z3579⟩⟩,⟨⟨Z654,Z5661,Z654,Z654⟩,⟨(R u32 Z1579 32),(R Z6452 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z6994 u98 98),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3856,(R (R Z7448 u98 98) u118 118),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4927,(R (R Z7581 u83 83) u89 89),(R u65 Z62 65)⟩,⟨Z992,Z5970,Z992,Z992⟩,⟨Z1977,(R (R Z6675 u118 118) u119 119),Z1977,Z1977⟩,⟨Z3158,(R (R Z7143 u99 99) u123 123),Z3158,Z3158⟩⟩,⟨⟨Z291,Z5189,(R (R Z7694 u89 89) u98 98),Z291⟩,⟨(R u32 Z1203 32),Z6138,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2200,Z6805,Z2200,Z2200⟩,⟨Z3427,(R (R Z7249 u74 74) u98 98),Z3427,Z3427⟩⟩,⟨⟨Z518,Z5480,(R Z7809 u118 118),Z518⟩,⟨(R u96 Z1452 96),Z6320,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2351 48),Z6918,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3649,(R Z7355 u98 98),Z3649,Z3649⟩⟩,⟨⟨Z680,Z5704,Z680,Z680⟩,⟨(R u96 Z1646 96),(R Z6488 u123 123),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u50 Z2747 50),(R Z7030 u118 118),(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3876,(R Z7482 u118 118),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z5028,(R (R Z7613 u83 83) u118 118),(R Z165 u3 3)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z6032,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R (R Z2029 u99 99) u119 119),(R Z6714 u74 74),(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨Z3236,(R Z7180 u74 74),Z3236,Z3236⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5253,(R (R Z7724 u89 89) u118 118),(R (R Z323 u3 3) u5 5)⟩,⟨Z1255,(R Z6186 u74 74),Z1255,Z1255⟩,⟨(R u48 Z2243 48),(R Z6832 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3465,(R (R Z7274 u74 74) u119 119),Z3465,Z3465⟩⟩,⟨⟨(R Z559 u67 67),Z5539,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1501,(R Z6366 u99 99),Z1501,Z1501⟩,⟨(R u48 Z2405 48),Z6945,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3708,(R (R Z7388 u118 118) u119 119),Z3708,Z3708⟩⟩,⟨⟨Z747,Z5743,Z747,Z747⟩,⟨Z1727,(R (R Z6528 u89 89) u123 123),Z1727,Z1727⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7059 u99 99),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z4757,Z7505,Z4757,Z4757⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5091,(R Z7644 u98 98),(R u65 Z225 65)⟩,⟨Z1114,(R Z6062 u98 98),Z1114,Z1114⟩,⟨Z2083,(R Z6750 u74 74),Z2083,Z2083⟩,⟨Z3320,(R (R Z7204 u74 74) u89 89),Z3320,Z3320⟩⟩,⟨⟨Z374,Z5288,(R (R Z7746 u98 98) u123 123),Z374⟩,⟨(R (R Z1354 u74 74) u89 89),Z6236,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2292,(R Z6865 u119 119),Z2292,Z2292⟩,⟨Z3521,Z7306,Z3521,Z3521⟩⟩,⟨⟨Z618,Z5583,Z618,Z618⟩,⟨(R u32 Z1535 32),(R (R Z6414 u83 83) u99 99),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2472 112),(R Z6970 u83 83),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3817,(R (R Z7414 u83 83) u99 99),Z3817,Z3817⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5814,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1871,(R Z6572 u99 99),Z1871,Z1871⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7093 u123 123),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,⟨Z4817,(R (R Z7526 u98 98) u118 118),Z4817,Z4817⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z4880,(R Z7560 u118 118),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R (R Z932 u81 81) u114 114),Z5869,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1934,Z6626,Z1934,Z1934⟩,⟨Z3109,(R Z7127 u89 89),Z3109,Z3109⟩⟩,⟨⟨(R Z270 u5 5),Z5145,Z7672,(R Z270 u5 5)⟩,⟨Z1166,Z6110,Z1166,Z1166⟩,⟨Z2159,(R Z6788 u118 118),Z2159,Z2159⟩,⟨Z3388,(R (R Z7234 u74 74) u119 119),Z3388,Z3388⟩⟩,⟨⟨Z473,Z5423,(R (R Z7777 u99 99) u118 118),Z473⟩,⟨(R u32 Z1420 32),Z6292,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2335,(R (R Z6904 u74 74) u83 83),Z2335,Z2335⟩,⟨Z3615,Z7336,Z3615,Z3615⟩⟩,⟨⟨Z664,Z5681,Z664,Z664⟩,⟨(R u96 Z1600 96),(R Z6456 u98 98),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R (R Z6999 u98 98) u123 123),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3861,(R Z7452 u98 98),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z141,Z4971,(R (R Z7590 u83 83) u98 98),Z141⟩,⟨(R Z1015 u52 52),(R Z5986 u89 89),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1990,(R (R Z6684 u118 118) u123 123),Z1990,Z1990⟩,⟨Z3182,(R Z7156 u123 123),Z3182,Z3182⟩⟩,⟨⟨Z295,Z5211,(R (R Z7698 u89 89) u99 99),Z295⟩,⟨(R u32 Z1215 32),(R Z6150 u118 118),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2207,(R (R Z6814 u83 83) u119 119),Z2207,Z2207⟩,⟨Z3434,(R (R Z7254 u74 74) u98 98),Z3434,Z3434⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5501,(R (R Z7823 u118 118) u119 119),(R (R Z533 u3 3) u9 9)⟩,⟨Z1471,(R Z6332 u118 118),Z1471,Z1471⟩,⟨(R u48 Z2362 48),(R Z6927 u118 118),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3665,(R (R Z7360 u98 98) u123 123),Z3665,Z3665⟩⟩,⟨⟨Z706,Z5712,Z706,Z706⟩,⟨(R u96 Z1651 96),(R (R Z6498 u89 89) u99 99),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u50 Z2751 50),(R Z7041 u74 74),(R u50 Z2751 50),(R u50 Z2751 50)⟩,⟨Z3880,(R (R Z7491 u83 83) u98 98),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z181,Z5058,(R (R Z7624 u83 83) u118 118),Z181⟩,⟨Z1076,Z6040,Z1076,Z1076⟩,⟨(R u48 Z2039 48),(R Z6718 u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3264,(R (R Z7186 u74 74) u123 123),Z3264,Z3264⟩⟩,⟨⟨Z340,Z5260,(R (R Z7729 u89 89) u119 119),Z340⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6194 u74 74) u98 98),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2254 48),(R (R Z6839 u98 98) u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3500,(R (R Z7284 u74 74) u118 118),Z3500,Z3500⟩⟩,⟨⟨(R Z564 u67 67),Z5558,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1512,Z6392,Z1512,Z1512⟩,⟨(R u48 Z2410 48),(R Z6949 u98 98),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3721,(R (R Z7393 u119 119) u123 123),Z3721,Z3721⟩⟩,⟨⟨Z762,Z5749,Z762,Z762⟩,⟨(R u50 Z1731 50),(R Z6538 u98 98),(R u50 Z1731 50),(R u50 Z1731 50)⟩,⟨Z2946,(R Z7069 u83 83),Z2946,Z2946⟩,⟨Z4767,Z7511,Z4767,Z4767⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5106,(R Z7649 u98 98),(R u65 Z232 65)⟩,⟨Z1126,Z6072,Z1126,Z1126⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6754 u74 74) u98 98),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3325,(R Z7208 u74 74),Z3325,Z3325⟩⟩,⟨⟨Z379,Z5298,(R Z7751 u98 98),Z379⟩,⟨Z1360,(R Z6244 u83 83),Z1360,Z1360⟩,⟨Z2306,(R (R Z6876 u118 118) u123 123),Z2306,Z2306⟩,⟨Z3527,(R Z7310 u98 98),Z3527,Z3527⟩⟩,⟨⟨Z634,Z5592,Z634,Z634⟩,⟨(R u96 Z1549 96),(R Z6422 u83 83),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2476 112),Z6979,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3824,(R Z7423 u89 89),Z3824,Z3824⟩⟩,⟨⟨Z883,Z5827,Z883,Z883⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6590 u99 99),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z3005,(R (R Z7098 u83 83) u99 99),Z3005,Z3005⟩,⟨Z4839,(R Z7532 u99 99),Z4839,Z4839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4903,(R (R Z7568 u83 83) u98 98),(R u1 Z38 1)⟩,⟨(R (R Z957 u3 3) u17 17),(R Z5934 u118 118),(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1954,(R Z6640 u119 119),Z1954,Z1954⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7132 u98 98) u118 118),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z281,Z5160,(R Z7681 u118 118),Z281⟩,⟨Z1177,(R Z6120 u83 83),Z1177,Z1177⟩,⟨(R Z2183 u98 98),Z6794,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3394,(R (R (R Z7239 u74 74) u89 89) u99 99),Z3394,Z3394⟩⟩,⟨⟨Z477,Z5453,(R (R Z7788 u99 99) u118 118),Z477⟩,⟨(R u32 Z1430 32),Z6304,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2340,(R (R Z6908 u74 74) u99 99),Z2340,Z2340⟩,⟨Z3619,(R (R Z7344 u89 89) u99 99),Z3619,Z3619⟩⟩,⟨⟨Z668,Z5686,Z668,Z668⟩,⟨(R u96 Z1606 96),Z6464,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u116 (R u115 Z2664 115) 116),(R Z7011 u118 118),(R u116 (R u115 Z2664 115) 116),(R u116 (R u115 Z2664 115) 116)⟩,⟨Z3866,(R (R Z7459 u99 99) u123 123),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z156,Z4992,(R (R (R Z7595 u83 83) u98 98) u123 123),Z156⟩,⟨(R u116 Z1030 116),(R Z5994 u99 99),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2002,(R (R Z6696 u119 119) u123 123),Z2002,Z2002⟩,⟨(R Z3208 u118 118),(R Z7166 u118 118),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z299,Z5227,(R Z7705 u89 89),Z299⟩,⟨(R u32 Z1221 32),(R Z6164 u123 123),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2219,(R Z6819 u98 98),Z2219,Z2219⟩,⟨Z3446,(R (R (R Z7260 u74 74) u99 99) u118 118),Z3446,Z3446⟩⟩,⟨⟨Z541,Z5521,(R (R Z7828 u119 119) u123 123),Z541⟩,⟨Z1479,(R Z6342 u123 123),Z1479,Z1479⟩,⟨(R u112 Z2378 112),Z6932,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3680,(R (R Z7366 u99 99) u119 119),Z3680,Z3680⟩⟩,⟨⟨(R Z723 u74 74),Z5724,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1655 96),(R Z6506 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R Z2758 u53 53),(R Z7045 u74 74),(R Z2758 u53 53),(R Z2758 u53 53)⟩,⟨Z3886,(R (R Z7496 u83 83) u118 118),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z186,Z5067,(R (R Z7633 u89 89) u98 98),Z186⟩,⟨(R (R Z1093 u81 81) u117 117),Z6048,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u48 Z2047 48),Z6723,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7191 u74 74) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z349 u67 67),Z5265,(R (R (R Z7737 u98 98) u99 99) u119 119),(R Z349 u67 67)⟩,⟨Z1315,(R (R Z6214 u74 74) u118 118),Z1315,Z1315⟩,⟨(R u48 Z2261 48),(R (R Z6844 u98 98) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3506,Z7293,Z3506,Z3506⟩⟩,⟨⟨Z590,Z5563,Z590,Z590⟩,⟨Z1516,Z6400,Z1516,Z1516⟩,⟨(R u112 Z2435 112),(R Z6955 u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3758,(R Z7401 u98 98),Z3758,Z3758⟩⟩,⟨⟨Z773,Z5785,Z773,Z773⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R Z6551 u98 98) u118 118),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u50 Z2960 50),Z7083,(R u50 Z2960 50),(R u50 Z2960 50)⟩,⟨Z4775,(R Z7515 u89 89),Z4775,Z4775⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5116,(R (R Z7655 u99 99) u118 118),(R u65 Z239 65)⟩,⟨Z1138,(R Z6084 u118 118),Z1138,Z1138⟩,⟨Z2122,(R (R Z6759 u74 74) u118 118),Z2122,Z2122⟩,⟨Z3331,(R Z7214 u74 74),Z3331,Z3331⟩⟩,⟨⟨Z386,Z5306,(R (R Z7760 u98 98) u118 118),Z386⟩,⟨Z1375,(R Z6252 u89 89),Z1375,Z1375⟩,⟨Z2312,Z6887,Z2312,Z2312⟩,⟨Z3536,(R Z7315 u118 118),Z3536,Z3536⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5603,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1560 96),(R (R Z6434 u83 83) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2480 112),(R Z6984 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3828,(R (R Z7434 u89 89) u98 98),Z3828,Z3828⟩⟩,⟨⟨(R u50 Z898 50),Z5833,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨Z1912,(R Z6598 u99 99),Z1912,Z1912⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7107 u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z4850,(R Z7538 u99 99),Z4850,Z4850⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4915,(R (R Z7574 u83 83) u119 119),(R u1 Z42 1)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z5962 u74 74),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1973 u98 98) u118 118),(R Z6648 u123 123),(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7136 u98 98),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z287,Z5183,(R (R Z7689 u89 89) u98 98),Z287⟩,⟨(R (R Z1197 u83 83) u119 119),(R Z6128 u89 89),(R (R Z1197 u83 83) u119 119),(R (R Z1197 u83 83) u119 119)⟩,⟨Z2189,Z6799,Z2189,Z2189⟩,⟨Z3412,(R (R (R Z7244 u74 74) u89 89) u119 119),Z3412,Z3412⟩⟩,⟨⟨(R Z481 u9 9),Z5462,(R (R Z7793 u99 99) u119 119),(R Z481 u9 9)⟩,⟨(R u96 Z1445 96),(R Z6312 u98 98),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2344,(R (R Z6913 u74 74) u119 119),Z2344,Z2344⟩,⟨Z3642,(R (R Z7349 u89 89) u119 119),Z3642,Z3642⟩⟩,⟨⟨Z676,Z5697,Z676,Z676⟩,⟨(R u32 Z1642 32),(R Z6476 u118 118),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u116 Z2674 116),Z7021,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3871,Z7473,Z3871,Z3871⟩⟩⟩,⟨⟨⟨Z161,Z5003,(R (R (R Z7601 u83 83) u99 99) u119 119),Z161⟩,⟨Z1044,(R Z6012 u118 118),Z1044,Z1044⟩,⟨(R Z2025 u99 99),Z6708,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨Z3223,(R Z7174 u74 74),Z3223,Z3223⟩⟩,⟨⟨Z310,Z5236,(R (R Z7714 u89 89) u119 119),Z310⟩,⟨(R u96 Z1238 96),(R Z6178 u74 74),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2238 u123 123),Z6828,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3454,(R (R Z7267 u74 74) u118 118),Z3454,Z3454⟩⟩,⟨⟨Z548,Z5533,(R (R Z7846 u118 118) u123 123),Z548⟩,⟨Z1485,Z6355,Z1485,Z1485⟩,⟨(R u112 Z2389 112),(R Z6936 u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3701,(R Z7375 u123 123),Z3701,Z3701⟩⟩,⟨⟨Z739,Z5731,Z739,Z739⟩,⟨Z1723,(R (R Z6520 u89 89) u119 119),Z1723,Z1723⟩,⟨Z2807,Z7054,Z2807,Z2807⟩,⟨Z4745,(R Z7501 u89 89),Z4745,Z4745⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z5072,(R (R Z7638 u89 89) u118 118),(R Z190 u67 67)⟩,⟨Z1101,Z6056,Z1101,Z1101⟩,⟨(R u112 Z2061 112),Z6730,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7198 u74 74) u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z354,Z5277,(R Z7741 u98 98),Z354⟩,⟨Z1329,(R (R Z6228 u74 74) u123 123),Z1329,Z1329⟩,⟨(R u112 Z2279 112),(R (R Z6854 u99 99) u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3512,(R Z7297 u98 98),Z3512,Z3512⟩⟩,⟨⟨(R Z612 u74 74),Z5576,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1531 32),(R (R Z6408 u83 83) u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2457 48),(R (R Z6961 u83 83) u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3762,(R Z7407 u119 119),Z3762,Z3762⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5794,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1822,(R Z6558 u98 98),Z1822,Z1822⟩,⟨Z2984,Z7087,Z2984,Z2984⟩,⟨Z4802,(R Z7521 u89 89),Z4802,Z4802⟩⟩⟩,⟨⟨⟨Z260,Z5132,(R Z7662 u118 118),Z260⟩,⟨(R Z1147 u118 118),(R Z6094 u123 123),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6766 u83 83),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3339,(R (R (R Z7222 u74 74) u83 83) u118 118),Z3339,Z3339⟩⟩,⟨⟨Z405,Z5353,(R (R (R Z7764 u98 98) u119 119) u123 123),Z405⟩,⟨(R (R Z1407 u83 83) u89 89),Z6266,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2318,Z6894,Z2318,Z2318⟩,⟨Z3560,(R (R Z7322 u83 83) u98 98),Z3560,Z3560⟩⟩,⟨⟨Z650,Z5654,Z650,Z650⟩,⟨(R u32 Z1575 32),(R (R Z6444 u83 83) u123 123),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2484 112),(R (R Z6990 u89 89) u123 123),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3832,(R (R Z7442 u89 89) u123 123),Z3832,Z3832⟩⟩,⟨⟨(R u50 Z903 50),Z5837,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6611 u118 118),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z3075,(R Z7116 u123 123),Z3075,Z3075⟩,⟨Z4858,(R Z7544 u123 123),Z4858,Z4858⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4875,Z7551,(R u65 Z20 65)⟩,⟨Z926,Z5862,Z926,Z926⟩,⟨Z1930,Z6620,Z1930,Z1930⟩,⟨(R Z3101 u123 123),(R (R Z7123 u89 89) u118 118),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z267,Z5142,(R Z7669 u119 119),Z267⟩,⟨Z1161,(R Z6102 u74 74),Z1161,Z1161⟩,⟨Z2146,Z6779,Z2146,Z2146⟩,⟨Z3375,(R (R Z7228 u74 74) u98 98),Z3375,Z3375⟩⟩,⟨⟨Z470,Z5417,(R (R Z7771 u99 99) u118 118),Z470⟩,⟨(R u32 Z1414 32),Z6284,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2329,(R Z6901 u74 74),Z2329,Z2329⟩,⟨Z3595,(R Z7332 u89 89),Z3595,Z3595⟩⟩,⟨⟨Z658,Z5671,Z658,Z658⟩,⟨(R u32 Z1580 32),(R Z6453 u98 98),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R (R Z6996 u98 98) u118 118),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3857,(R (R Z7449 u98 98) u119 119),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4932,(R (R (R Z7583 u83 83) u89 89) u118 118),(R u65 Z64 65)⟩,⟨Z997,Z5974,Z997,Z997⟩,⟨Z1978,(R (R Z6676 u118 118) u119 119),Z1978,Z1978⟩,⟨Z3163,Z7145,Z3163,Z3163⟩⟩,⟨⟨Z292,Z5192,(R (R (R Z7695 u89 89) u98 98) u123 123),Z292⟩,⟨(R u32 Z1206 32),Z6140,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2203,(R Z6806 u83 83),Z2203,Z2203⟩,⟨Z3428,(R (R Z7250 u74 74) u98 98),Z3428,Z3428⟩⟩,⟨⟨Z519,Z5483,(R (R Z7810 u118 118) u123 123),Z519⟩,⟨(R u96 Z1456 96),Z6322,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2352 48),Z6920,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3651,(R (R Z7357 u98 98) u118 118),Z3651,Z3651⟩⟩,⟨⟨Z694,Z5706,Z694,Z694⟩,⟨(R u96 Z1647 96),Z6490,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2748,(R Z7033 u119 119),Z2748,Z2748⟩,⟨Z3877,(R (R Z7484 u119 119) u123 123),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z178,Z5042,(R (R Z7614 u83 83) u119 119),Z178⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R Z6034 u74 74),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u48 Z2032 48),Z6715,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3253,(R Z7181 u74 74),Z3253,Z3253⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5257,(R (R (R Z7725 u89 89) u118 118) u123 123),(R (R Z326 u3 3) u5 5)⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z6188 u74 74),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2247 48),(R (R Z6834 u89 89) u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3467,(R (R Z7276 u74 74) u123 123),Z3467,Z3467⟩⟩,⟨⟨(R Z560 u67 67),Z5540,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1506,(R Z6382 u118 118),Z1506,Z1506⟩,⟨(R u48 Z2406 48),(R Z6946 u83 83),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3710,(R Z7389 u118 118),Z3710,Z3710⟩⟩,⟨⟨Z748,Z5744,Z748,Z748⟩,⟨(R u50 Z1728 50),(R Z6530 u89 89),(R u50 Z1728 50),(R u50 Z1728 50)⟩,⟨(R Z2865 u52 52),Z7061,(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z4758,(R Z7507 u118 118),Z4758,Z4758⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5093,(R Z7645 u98 98),(R u65 Z226 65)⟩,⟨Z1121,(R Z6064 u98 98),Z1121,Z1121⟩,⟨Z2084,(R (R Z6751 u74 74) u83 83),Z2084,Z2084⟩,⟨Z3321,(R (R Z7205 u74 74) u98 98),Z3321,Z3321⟩⟩,⟨⟨Z375,Z5289,(R Z7747 u98 98),Z375⟩,⟨(R Z1355 u89 89),Z6238,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2295,Z6868,Z2295,Z2295⟩,⟨Z3522,(R Z7307 u83 83),Z3522,Z3522⟩⟩,⟨⟨Z621,Z5584,Z621,Z621⟩,⟨(R u96 Z1546 96),(R (R Z6416 u83 83) u99 99),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2473 112),(R Z6971 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3820,(R (R Z7418 u83 83) u118 118),Z3820,Z3820⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5815,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1873,(R Z6576 u99 99),Z1873,Z1873⟩,⟨(R (R Z2994 u114 114) u121 121),Z7094,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,⟨Z4818,(R (R Z7527 u98 98) u119 119),Z4818,Z4818⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z4882,(R (R Z7562 u119 119) u123 123),Z35⟩,⟨(R (R Z933 u81 81) u114 114),Z5870,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1937,Z6627,Z1937,Z1937⟩,⟨Z3115,(R (R Z7128 u98 98) u99 99),Z3115,Z3115⟩⟩,⟨⟨(R Z272 u5 5),Z5146,(R (R Z7678 u118 118) u119 119),(R Z272 u5 5)⟩,⟨Z1167,Z6111,Z1167,Z1167⟩,⟨Z2162,(R Z6789 u119 119),Z2162,Z2162⟩,⟨Z3390,(R (R Z7236 u74 74) u123 123),Z3390,Z3390⟩⟩,⟨⟨Z474,Z5427,(R (R Z7778 u99 99) u119 119),Z474⟩,⟨(R u32 Z1424 32),Z6294,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2337,(R Z6905 u74 74),Z2337,Z2337⟩,⟨Z3616,(R Z7338 u118 118),Z3616,Z3616⟩⟩,⟨⟨Z665,Z5683,Z665,Z665⟩,⟨(R u96 Z1601 96),(R Z6458 u99 99),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R (R u50 Z2548 50) u52 52),(R Z7000 u98 98),(R (R u50 Z2548 50) u52 52),(R (R u50 Z2548 50) u52 52)⟩,⟨Z3862,(R Z7453 u99 99),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z153,Z4979,(R (R (R Z7592 u83 83) u98 98) u118 118),Z153⟩,⟨Z1027,(R Z5989 u98 98),Z1027,Z1027⟩,⟨Z1993,(R Z6686 u118 118),Z1993,Z1993⟩,⟨Z3184,(R (R Z7163 u118 118) u119 119),Z3184,Z3184⟩⟩,⟨⟨Z296,Z5213,(R (R (R Z7700 u89 89) u99 99) u118 118),Z296⟩,⟨(R u32 Z1216 32),(R Z6152 u118 118),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2209,(R (R Z6816 u83 83) u123 123),Z2209,Z2209⟩,⟨Z3437,(R (R (R Z7255 u74 74) u98 98) u123 123),Z3437,Z3437⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5505,(R Z7824 u118 118),(R (R Z536 u3 3) u9 9)⟩,⟨Z1472,(R Z6336 u119 119),Z1472,Z1472⟩,⟨(R u48 Z2364 48),(R Z6928 u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3666,(R Z7361 u98 98),Z3666,Z3666⟩⟩,⟨⟨(R Z718 u74 74),Z5718,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1652 96),(R (R Z6500 u89 89) u99 99),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u50 Z2752 50),(R (R Z7042 u74 74) u89 89),(R u50 Z2752 50),(R u50 Z2752 50)⟩,⟨Z3881,(R (R Z7492 u83 83) u99 99),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z182,Z5062,(R (R (R Z7625 u83 83) u118 118) u123 123),Z182⟩,⟨Z1082,Z6042,Z1082,Z1082⟩,⟨(R u48 Z2041 48),Z6719,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7188 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z346,Z5261,(R (R Z7733 u98 98) u99 99),Z346⟩,⟨Z1307,(R (R Z6198 u74 74) u99 99),Z1307,Z1307⟩,⟨(R u48 Z2255 48),(R Z6840 u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3501,(R (R (R Z7285 u74 74) u118 118) u123 123),Z3501,Z3501⟩⟩,⟨⟨Z565,Z5560,Z565,Z565⟩,⟨(R Z1513 u89 89),(R Z6393 u123 123),(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u48 Z2411 48),(R Z6950 u99 99),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3735,(R Z7398 u83 83),Z3735,Z3735⟩⟩,⟨⟨Z763,Z5751,Z763,Z763⟩,⟨(R u50 Z1732 50),(R Z6542 u98 98),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨(R u50 Z2957 50),(R Z7072 u98 98),(R u50 Z2957 50),(R u50 Z2957 50)⟩,⟨Z4769,(R (R Z7512 u89 89) u98 98),Z4769,Z4769⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5107,(R (R Z7650 u98 98) u123 123),(R u65 Z233 65)⟩,⟨Z1127,Z6074,Z1127,Z1127⟩,⟨Z2110,(R (R Z6755 u74 74) u99 99),Z2110,Z2110⟩,⟨Z3326,(R (R Z7210 u74 74) u118 118),Z3326,Z3326⟩⟩,⟨⟨Z380,Z5303,(R (R Z7752 u98 98) u123 123),Z380⟩,⟨Z1362,Z6246,Z1362,Z1362⟩,⟨Z2307,(R Z6877 u118 118),Z2307,Z2307⟩,⟨Z3528,(R Z7311 u99 99),Z3528,Z3528⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5597,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1556 96),(R Z6424 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2477 112),Z6981,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3825,(R Z7424 u98 98),Z3825,Z3825⟩⟩,⟨⟨Z894,Z5828,Z894,Z894⟩,⟨Z1899,(R Z6592 u99 99),Z1899,Z1899⟩,⟨Z3006,(R Z7099 u83 83),Z3006,Z3006⟩,⟨Z4840,(R (R Z7534 u99 99) u118 118),Z4840,Z4840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4904,(R (R Z7569 u83 83) u99 99),(R u1 Z39 1)⟩,⟨(R (R Z958 u17 17) u51 51),Z5954,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1959,Z6642,Z1959,Z1959⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7133 u98 98) u119 119),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z282,Z5164,(R (R Z7683 u119 119) u123 123),Z282⟩,⟨Z1188,Z6122,Z1188,Z1188⟩,⟨(R (R Z2184 u74 74) u98 98),(R Z6795 u89 89),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3395,(R (R Z7240 u74 74) u89 89),Z3395,Z3395⟩⟩,⟨⟨Z478,Z5455,(R (R (R Z7789 u99 99) u118 118) u123 123),Z478⟩,⟨(R u32 Z1431 32),(R Z6306 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2341,(R Z6909 u74 74),Z2341,Z2341⟩,⟨Z3620,(R Z7345 u89 89),Z3620,Z3620⟩⟩,⟨⟨Z669,Z5692,Z669,Z669⟩,⟨(R u96 Z1607 96),Z6466,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u116 Z2671 116),(R Z7012 u119 119),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3868,(R Z7463 u118 118),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z158,Z4996,(R (R Z7596 u83 83) u98 98),Z158⟩,⟨(R u116 Z1031 116),Z5998,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2007,(R Z6700 u119 119),Z2007,Z2007⟩,⟨(R Z3210 u118 118),(R (R Z7168 u119 119) u123 123),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z300,Z5231,(R (R Z7707 u89 89) u118 118),Z300⟩,⟨(R u96 Z1229 96),Z6168,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2228,Z6821,Z2228,Z2228⟩,⟨Z3447,(R (R (R Z7261 u74 74) u99 99) u119 119),Z3447,Z3447⟩⟩,⟨⟨Z542,Z5524,(R (R Z7843 u118 118) u119 119),Z542⟩,⟨Z1480,(R Z6344 u123 123),Z1480,Z1480⟩,⟨(R u112 Z2385 112),(R Z6933 u83 83),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3684,(R (R Z7368 u99 99) u123 123),Z3684,Z3684⟩⟩,⟨⟨Z724,Z5727,Z724,Z724⟩,⟨(R u96 Z1656 96),(R Z6508 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2795,(R Z7046 u74 74),Z2795,Z2795⟩,⟨Z4739,(R (R Z7497 u83 83) u119 119),Z4739,Z4739⟩⟩⟩,⟨⟨⟨Z187,Z5068,(R (R Z7634 u89 89) u99 99),Z187⟩,⟨(R (R Z1094 u81 81) u117 117),(R Z6050 u83 83),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R u48 Z2048 48),(R Z6726 u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7192 u74 74) u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z351 u67 67),Z5266,(R (R Z7738 u98 98) u99 99),(R Z351 u67 67)⟩,⟨Z1316,(R (R Z6216 u74 74) u118 118),Z1316,Z1316⟩,⟨(R u112 Z2269 112),(R Z6845 u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3508,(R Z7294 u83 83),Z3508,Z3508⟩⟩,⟨⟨Z591,Z5564,Z591,Z591⟩,⟨(R u32 Z1520 32),(R Z6402 u83 83),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2436 112),(R Z6957 u123 123),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3759,(R Z7402 u99 99),Z3759,Z3759⟩⟩,⟨⟨Z774,Z5788,Z774,Z774⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6552 u98 98) u118 118),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u50 Z2961 50),(R Z7084 u89 89),(R u50 Z2961 50),(R u50 Z2961 50)⟩,⟨Z4778,(R (R Z7517 u89 89) u118 118),Z4778,Z4778⟩⟩⟩,⟨⟨⟨Z244,Z5122,(R (R Z7656 u99 99) u119 119),Z244⟩,⟨Z1142,(R Z6088 u119 119),Z1142,Z1142⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z6762 u74 74) u123 123),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z3333,(R (R Z7215 u74 74) u83 83),Z3333,Z3333⟩⟩,⟨⟨Z401,Z5309,(R (R (R Z7761 u98 98) u118 118) u123 123),Z401⟩,⟨Z1376,(R Z6254 u98 98),Z1376,Z1376⟩,⟨Z2313,Z6889,Z2313,Z2313⟩,⟨Z3555,(R Z7316 u119 119),Z3555,Z3555⟩⟩,⟨⟨Z645,Z5624,Z645,Z645⟩,⟨Z1572,(R (R Z6436 u83 83) u119 119),Z1572,Z1572⟩,⟨(R u112 Z2481 112),(R Z6985 u89 89),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3829,(R Z7437 u89 89),Z3829,Z3829⟩⟩,⟨⟨(R u50 Z899 50),Z5834,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6600 u99 99),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7108 u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z4851,Z7539,Z4851,Z4851⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4916,(R (R Z7576 u83 83) u123 123),(R u1 Z43 1)⟩,⟨Z989,(R Z5964 u74 74),Z989,Z989⟩,⟨(R Z1974 u118 118),Z6650,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R Z3155 u117 117),(R Z7137 u99 99),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z288,Z5184,(R (R Z7690 u89 89) u98 98),Z288⟩,⟨(R Z1198 u119 119),(R Z6130 u98 98),(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z2191,(R Z6801 u118 118),Z2191,Z2191⟩,⟨Z3417,(R (R Z7245 u74 74) u89 89),Z3417,Z3417⟩⟩,⟨⟨(R Z483 u9 9),Z5463,(R Z7798 u118 118),(R Z483 u9 9)⟩,⟨(R u96 Z1446 96),(R Z6314 u99 99),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2345,(R Z6914 u74 74),Z2345,Z2345⟩,⟨Z3644,(R (R Z7351 u89 89) u123 123),Z3644,Z3644⟩⟩,⟨⟨Z677,Z5701,Z677,Z677⟩,⟨(R u96 Z1643 96),(R Z6478 u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R Z7027 u118 118) u119 119),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3872,(R (R Z7479 u118 118) u119 119),Z3872,Z3872⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z5005,(R (R (R Z7603 u83 83) u99 99) u123 123),(R Z162 u3 3)⟩,⟨(R (R Z1063 u5 5) u17 17),Z6020,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R (R Z2026 u99 99) u119 119),(R Z6710 u123 123),(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨Z3228,(R Z7176 u74 74),Z3228,Z3228⟩⟩,⟨⟨Z320,Z5241,(R (R Z7716 u89 89) u123 123),Z320⟩,⟨(R u96 Z1241 96),(R Z6180 u74 74),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2239 u99 99) u123 123),(R (R Z6829 u89 89) u98 98),(R (R Z2239 u99 99) u123 123),(R (R Z2239 u99 99) u123 123)⟩,⟨Z3456,(R (R Z7268 u74 74) u119 119),Z3456,Z3456⟩⟩,⟨⟨Z550,Z5534,(R Z7847 u118 118),Z550⟩,⟨Z1486,(R Z6358 u89 89),Z1486,Z1486⟩,⟨(R u48 Z2402 48),Z6939,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3703,(R Z7378 u118 118),Z3703,Z3703⟩⟩,⟨⟨Z740,Z5733,Z740,Z740⟩,⟨(R u50 Z1724 50),(R Z6522 u89 89),(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7055 u83 83),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,⟨Z4751,(R Z7502 u98 98),Z4751,Z4751⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z5077,(R (R Z7641 u89 89) u123 123),(R Z191 u67 67)⟩,⟨Z1102,(R Z6058 u89 89),Z1102,Z1102⟩,⟨(R u112 Z2064 112),Z6734,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3317,(R Z7201 u74 74),Z3317,Z3317⟩⟩,⟨⟨Z356,Z5280,(R (R Z7743 u98 98) u118 118),Z356⟩,⟨Z1333,(R Z6229 u74 74),Z1333,Z1333⟩,⟨(R u112 Z2280 112),(R Z6858 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3514,(R Z7302 u118 118),Z3514,Z3514⟩⟩,⟨⟨(R Z614 u74 74),Z5577,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1532 32),(R (R Z6409 u83 83) u98 98),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2461 48),(R (R Z6966 u83 83) u118 118),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3763,(R Z7409 u123 123),Z3763,Z3763⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5807,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1827,(R (R Z6562 u98 98) u123 123),Z1827,Z1827⟩,⟨Z2985,Z7088,Z2985,Z2985⟩,⟨Z4804,(R (R Z7522 u98 98) u99 99),Z4804,Z4804⟩⟩⟩,⟨⟨⟨Z261,Z5137,Z7664,Z261⟩,⟨Z1148,(R Z6096 u123 123),Z1148,Z1148⟩,⟨(R (R Z2135 u97 97) u121 121),Z6767,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3341,(R (R (R Z7223 u74 74) u83 83) u119 119),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z443 65),Z5362,(R (R Z7765 u98 98) u119 119),(R u65 Z443 65)⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),Z6268,(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨Z2319,(R Z6896 u118 118),Z2319,Z2319⟩,⟨Z3561,(R (R Z7323 u83 83) u99 99),Z3561,Z3561⟩⟩,⟨⟨Z651,Z5655,Z651,Z651⟩,⟨(R u32 Z1576 32),(R Z6446 u83 83),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2485 112),(R Z6991 u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3852,(R (R Z7444 u98 98) u99 99),Z3852,Z3852⟩⟩,⟨⟨(R Z904 u17 17),Z5849,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6612 u118 118),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R Z3077 u52 52),(R (R Z7118 u89 89) u98 98),(R Z3077 u52 52),(R Z3077 u52 52)⟩,⟨Z4861,Z7545,Z4861,Z4861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4878,(R (R Z7557 u118 118) u119 119),(R u65 Z21 65)⟩,⟨(R Z930 u81 81),Z5865,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1931,(R Z6622 u123 123),Z1931,Z1931⟩,⟨Z3105,(R (R Z7124 u89 89) u119 119),Z3105,Z3105⟩⟩,⟨⟨(R Z268 u5 5),Z5143,Z7670,(R Z268 u5 5)⟩,⟨Z1163,Z6108,Z1163,Z1163⟩,⟨Z2156,(R Z6780 u83 83),Z2156,Z2156⟩,⟨Z3384,(R Z7230 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z471,Z5420,(R (R Z7772 u99 99) u119 119),Z471⟩,⟨(R u32 Z1418 32),(R Z6286 u123 123),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2332,(R Z6902 u74 74),Z2332,Z2332⟩,⟨Z3613,(R Z7333 u98 98),Z3613,Z3613⟩⟩,⟨⟨Z659,Z5674,Z659,Z659⟩,⟨(R u32 Z1582 32),(R Z6454 u98 98),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R (R Z6997 u98 98) u119 119),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3859,(R Z7450 u98 98),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4955,(R (R (R Z7588 u83 83) u98 98) u99 99),(R u65 Z67 65)⟩,⟨(R Z1011 u52 52),(R Z5978 u83 83),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1988,(R Z6680 u118 118),Z1988,Z1988⟩,⟨Z3176,(R Z7147 u118 118),Z3176,Z3176⟩⟩,⟨⟨Z293,Z5197,(R (R Z7696 u89 89) u98 98),Z293⟩,⟨(R u32 Z1209 32),Z6142,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2204,(R (R Z6808 u83 83) u98 98),Z2204,Z2204⟩,⟨Z3430,(R (R (R Z7252 u74 74) u98 98) u118 118),Z3430,Z3430⟩⟩,⟨⟨Z522,Z5484,(R Z7811 u118 118),Z522⟩,⟨(R u96 Z1457 96),Z6324,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2359 48),(R Z6922 u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3661,(R (R Z7358 u98 98) u119 119),Z3661,Z3661⟩⟩,⟨⟨Z695,Z5707,Z695,Z695⟩,⟨(R u96 Z1649 96),Z6492,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2749,Z7035,Z2749,Z2749⟩,⟨Z3878,(R Z7489 u83 83),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z179,Z5053,(R Z7615 u83 83),Z179⟩,⟨Z1070,(R Z6036 u74 74),Z1070,Z1070⟩,⟨(R u48 Z2035 48),Z6716,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3260 u123 123),(R (R Z7183 u74 74) u118 118),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z334,Z5258,(R (R Z7726 u89 89) u118 118),Z334⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6190 u74 74) u89 89),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2248 48),(R (R Z6835 u89 89) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3495,(R Z7277 u74 74),Z3495,Z3495⟩⟩,⟨⟨(R Z562 u67 67),Z5541,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1507,(R Z6384 u118 118),Z1507,Z1507⟩,⟨(R u48 Z2407 48),Z6947,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3715,(R (R Z7390 u118 118) u123 123),Z3715,Z3715⟩⟩,⟨⟨Z749,Z5745,Z749,Z749⟩,⟨(R u50 Z1729 50),(R Z6532 u89 89),(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R Z2866 u52 52),Z7067,(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z4760,(R Z7508 u119 119),Z4760,Z4760⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5097,(R (R Z7647 u98 98) u118 118),(R u65 Z227 65)⟩,⟨Z1122,(R Z6066 u99 99),Z1122,Z1122⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6752 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3322,(R (R Z7206 u74 74) u99 99),Z3322,Z3322⟩⟩,⟨⟨Z377,Z5291,(R (R Z7749 u98 98) u118 118),Z377⟩,⟨(R (R Z1356 u74 74) u89 89),Z6240,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2301,(R (R Z6874 u118 118) u119 119),Z2301,Z2301⟩,⟨Z3524,Z7308,Z3524,Z3524⟩⟩,⟨⟨Z622,Z5585,Z622,Z622⟩,⟨(R u96 Z1547 96),(R Z6418 u83 83),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2474 112),(R Z6972 u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3821,(R (R Z7419 u83 83) u119 119),Z3821,Z3821⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5816,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6586 u99 99) u119 119),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2996 u114 114) u121 121),(R (R Z7096 u83 83) u89 89),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,⟨Z4822,(R (R Z7529 u98 98) u123 123),Z4822,Z4822⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4900,(R Z7563 u119 119),(R u1 Z36 1)⟩,⟨(R (R Z934 u81 81) u114 114),Z5871,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1942,Z6628,Z1942,Z1942⟩,⟨Z3121,(R Z7129 u98 98),Z3121,Z3121⟩⟩,⟨⟨Z276,Z5147,(R Z7679 u118 118),Z276⟩,⟨Z1168,Z6112,Z1168,Z1168⟩,⟨Z2165,Z6792,Z2165,Z2165⟩,⟨Z3392,(R Z7237 u74 74),Z3392,Z3392⟩⟩,⟨⟨Z475,Z5429,(R (R Z7780 u99 99) u123 123),Z475⟩,⟨(R u32 Z1425 32),(R Z6300 u83 83),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2338,(R (R Z6906 u74 74) u89 89),Z2338,Z2338⟩,⟨Z3617,Z7342,Z3617,Z3617⟩⟩,⟨⟨Z666,Z5684,Z666,Z666⟩,⟨(R u96 Z1602 96),(R Z6460 u99 99),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u116 (R u115 Z2662 115) 116),(R (R Z7004 u99 99) u118 118),(R u116 (R u115 Z2662 115) 116),(R u116 (R u115 Z2662 115) 116)⟩,⟨Z3863,(R (R Z7456 u99 99) u118 118),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z154,Z4980,(R (R (R Z7593 u83 83) u98 98) u119 119),Z154⟩,⟨(R u116 Z1028 116),(R Z5990 u98 98),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1996,(R Z6688 u118 118),Z1996,Z1996⟩,⟨Z3190,(R Z7164 u118 118),Z3190,Z3190⟩⟩,⟨⟨Z297,Z5217,(R (R (R Z7701 u89 89) u99 99) u119 119),Z297⟩,⟨(R u32 Z1218 32),(R Z6154 u119 119),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2212,(R Z6817 u83 83),Z2212,Z2212⟩,⟨Z3439,(R (R Z7256 u74 74) u98 98),Z3439,Z3439⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5506,(R (R Z7825 u118 118) u123 123),(R (R Z538 u3 3) u9 9)⟩,⟨Z1474,Z6338,Z1474,Z1474⟩,⟨(R u112 Z2375 112),(R Z6930 u123 123),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3668,(R Z7362 u99 99),Z3668,Z3668⟩⟩,⟨⟨(R Z720 u74 74),Z5720,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1653 96),(R Z6502 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u50 Z2753 50),(R (R Z7043 u74 74) u98 98),(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3883,(R Z7493 u83 83),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z184,Z5064,(R (R Z7626 u83 83) u118 118),Z184⟩,⟨(R Z1089 u81 81),Z6044,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u48 Z2044 48),(R Z6720 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7189 u74 74) u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z347 u67 67),Z5263,(R (R Z7734 u98 98) u99 99),(R Z347 u67 67)⟩,⟨Z1310,(R Z6202 u74 74),Z1310,Z1310⟩,⟨(R u48 Z2259 48),(R Z6841 u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3503,(R (R Z7286 u74 74) u118 118),Z3503,Z3503⟩⟩,⟨⟨Z567,Z5561,Z567,Z567⟩,⟨(R Z1514 u89 89),(R Z6395 u123 123),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2430 112),Z6952,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3741,Z7399,Z3741,Z3741⟩⟩,⟨⟨Z764,Z5752,Z764,Z764⟩,⟨(R Z1734 u33 33),(R (R Z6549 u98 98) u118 118),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨Z2958,(R Z7078 u119 119),Z2958,Z2958⟩,⟨Z4773,(R (R Z7513 u89 89) u99 99),Z4773,Z4773⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5111,(R Z7651 u98 98),(R u65 Z237 65)⟩,⟨Z1129,Z6076,Z1129,Z1129⟩,⟨Z2113,(R Z6756 u74 74),Z2113,Z2113⟩,⟨Z3327,(R (R Z7211 u74 74) u119 119),Z3327,Z3327⟩⟩,⟨⟨Z382,Z5304,(R Z7753 u98 98),Z382⟩,⟨Z1371,Z6248,Z1371,Z1371⟩,⟨Z2308,(R (R Z6879 u119 119) u123 123),Z2308,Z2308⟩,⟨Z3531,Z7312,Z3531,Z3531⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5601,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1557 96),(R (R Z6430 u83 83) u118 118),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2478 112),(R (R Z6982 u89 89) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3826,Z7427,Z3826,Z3826⟩⟩,⟨⟨(R u50 Z896 50),Z5830,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨Z1901,(R (R Z6594 u99 99) u123 123),Z1901,Z1901⟩,⟨Z3009,(R (R Z7102 u83 83) u118 118),Z3009,Z3009⟩,⟨Z4843,(R (R Z7535 u99 99) u119 119),Z4843,Z4843⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4910,(R Z7571 u83 83),(R u1 Z40 1)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5956,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1971 u98 98) u118 118),Z6644,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7134 u98 98),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z283,Z5167,Z7686,Z283⟩,⟨(R Z1195 u83 83),Z6124,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨(R Z2185 u74 74),(R Z6796 u98 98),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3397,(R (R Z7241 u74 74) u89 89),Z3397,Z3397⟩⟩,⟨⟨Z479,Z5456,(R (R Z7790 u99 99) u118 118),Z479⟩,⟨(R u32 Z1432 32),(R Z6308 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2342,(R Z6910 u74 74),Z2342,Z2342⟩,⟨Z3632,(R Z7346 u89 89),Z3632,Z3632⟩⟩,⟨⟨Z670,Z5694,Z670,Z670⟩,⟨(R u96 Z1608 96),(R Z6473 u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u116 Z2672 116),(R Z7017 u118 118),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3869,(R Z7469 u118 118),Z3869,Z3869⟩⟩⟩,⟨⟨⟨Z159,Z4997,(R (R Z7597 u83 83) u99 99),Z159⟩,⟨(R Z1036 u83 83),Z6002,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z2018,(R Z6704 u123 123),Z2018,Z2018⟩,⟨Z3211,(R Z7169 u119 119),Z3211,Z3211⟩⟩,⟨⟨Z308,Z5234,(R (R Z7708 u89 89) u119 119),Z308⟩,⟨(R u96 Z1232 96),(R Z6172 u74 74),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2236 u99 99) u123 123),(R Z6824 u118 118),(R (R Z2236 u99 99) u123 123),(R (R Z2236 u99 99) u123 123)⟩,⟨Z3451,(R (R (R Z7263 u74 74) u99 99) u123 123),Z3451,Z3451⟩⟩,⟨⟨Z544,Z5526,(R (R (R Z7844 u118 118) u119 119) u123 123),Z544⟩,⟨Z1483,Z6346,Z1483,Z1483⟩,⟨(R u112 Z2387 112),Z6934,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3697,(R Z7369 u99 99),Z3697,Z3697⟩⟩,⟨⟨Z735,Z5728,Z735,Z735⟩,⟨(R u96 Z1657 96),(R (R Z6514 u89 89) u118 118),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2796,(R (R Z7049 u74 74) u119 119),Z2796,Z2796⟩,⟨Z4741,(R (R Z7499 u83 83) u123 123),Z4741,Z4741⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5069,(R Z7635 u89 89),(R Z188 u67 67)⟩,⟨Z1095,(R Z6052 u83 83),Z1095,Z1095⟩,⟨(R u48 Z2050 48),(R Z6727 u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7195 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z352 u67 67),Z5267,(R (R (R Z7739 u98 98) u99 99) u123 123),(R Z352 u67 67)⟩,⟨Z1317,(R Z6222 u74 74),Z1317,Z1317⟩,⟨(R u112 Z2273 112),(R (R Z6846 u98 98) u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3509,Z7295,Z3509,Z3509⟩⟩,⟨⟨Z600,Z5565,Z600,Z600⟩,⟨(R u32 Z1522 32),(R Z6404 u83 83),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2437 112),Z6958,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3760,Z7404,Z3760,Z3760⟩⟩,⟨⟨Z775,Z5791,Z775,Z775⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z6556 u98 98) u119 119),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2962,(R Z7085 u98 98),Z2962,Z2962⟩,⟨Z4779,(R (R Z7518 u89 89) u119 119),Z4779,Z4779⟩⟩⟩,⟨⟨⟨Z247,Z5126,(R (R Z7658 u99 99) u123 123),Z247⟩,⟨(R Z1143 u118 118),Z6090,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R Z2131 u97 97),(R Z6763 u74 74),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3335,(R (R (R Z7217 u74 74) u83 83) u98 98),Z3335,Z3335⟩⟩,⟨⟨Z403,Z5312,(R (R Z7762 u98 98) u118 118),Z403⟩,⟨Z1380,(R Z6258 u99 99),Z1380,Z1380⟩,⟨Z2314,(R Z6890 u89 89),Z2314,Z2314⟩,⟨Z3557,(R Z7318 u123 123),Z3557,Z3557⟩⟩,⟨⟨Z647,Z5649,Z647,Z647⟩,⟨(R u32 Z1573 32),(R Z6440 u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2482 112),(R (R Z6987 u89 89) u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3830,(R (R Z7439 u89 89) u118 118),Z3830,Z3830⟩⟩,⟨⟨(R u50 Z901 50),Z5835,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R Z1919 u97 97),Z6602,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7111,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z4852,(R Z7541 u118 118),Z4852,Z4852⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4924,(R Z7577 u83 83),(R u1 Z44 1)⟩,⟨Z990,Z5966,Z990,Z990⟩,⟨(R (R Z1975 u98 98) u118 118),Z6652,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7140 u99 99) u118 118),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z289,Z5185,(R (R (R Z7692 u89 89) u98 98) u118 118),Z289⟩,⟨(R (R Z1199 u83 83) u119 119),(R Z6134 u99 99),(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨Z2192,(R Z6802 u119 119),Z2192,Z2192⟩,⟨Z3418,(R (R (R Z7246 u74 74) u89 89) u123 123),Z3418,Z3418⟩⟩,⟨⟨(R Z484 u9 9),Z5473,(R Z7799 u119 119),(R Z484 u9 9)⟩,⟨(R u96 Z1450 96),(R Z6316 u99 99),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2349 48),(R (R Z6915 u74 74) u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3645,(R (R Z7353 u98 98) u99 99),Z3645,Z3645⟩⟩,⟨⟨Z678,Z5702,Z678,Z678⟩,⟨(R u96 Z1644 96),(R Z6480 u119 119),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u50 Z2745 50),(R Z7028 u118 118),(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z3874,(R Z7480 u118 118),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z5006,(R (R Z7607 u83 83) u118 118),(R Z163 u3 3)⟩,⟨(R (R Z1064 u17 17) u53 53),Z6026,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z2027 u119 119),(R Z6712 u123 123),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3234,(R (R Z7177 u74 74) u89 89),Z3234,Z3234⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5242,(R Z7717 u89 89),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1242 96),(R (R Z6182 u74 74) u83 83),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2240 u99 99) u123 123),(R (R Z6830 u89 89) u99 99),(R (R Z2240 u99 99) u123 123),(R (R Z2240 u99 99) u123 123)⟩,⟨Z3460,(R Z7271 u74 74),Z3460,Z3460⟩⟩,⟨⟨Z551,Z5537,(R (R Z7848 u118 118) u123 123),Z551⟩,⟨Z1490,(R Z6359 u89 89),Z1490,Z1490⟩,⟨(R u48 Z2403 48),(R Z6941 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3704,(R Z7379 u119 119),Z3704,Z3704⟩⟩,⟨⟨Z741,Z5737,Z741,Z741⟩,⟨Z1725,(R Z6524 u89 89),Z1725,Z1725⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7057 u89 89),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z4754,(R Z7503 u99 99),Z4754,Z4754⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5078,(R Z7642 u89 89),(R Z192 u67 67)⟩,⟨Z1103,(R Z6060 u89 89),Z1103,Z1103⟩,⟨(R u112 Z2065 112),Z6740,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3318,(R (R Z7202 u74 74) u83 83),Z3318,Z3318⟩⟩,⟨⟨Z359,Z5284,(R (R Z7744 u98 98) u119 119),Z359⟩,⟨Z1348,(R Z6230 u74 74),Z1348,Z1348⟩,⟨(R u112 Z2281 112),Z6862,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3515,(R Z7303 u119 119),Z3515,Z3515⟩⟩,⟨⟨Z616,Z5580,Z616,Z616⟩,⟨(R u32 Z1533 32),(R (R Z6410 u83 83) u98 98),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2466 48),(R (R Z6967 u83 83) u119 119),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3764,Z7410,Z3764,Z3764⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5810,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u116 Z1864 116),(R Z6566 u98 98),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2988,(R Z7090 u118 118),Z2988,Z2988⟩,⟨Z4805,(R Z7523 u98 98),Z4805,Z4805⟩⟩⟩,⟨⟨⟨Z262,Z5138,(R Z7665 u123 123),Z262⟩,⟨Z1149,Z6098,Z1149,Z1149⟩,⟨Z2136,(R Z6769 u98 98),Z2136,Z2136⟩,⟨Z3351,(R (R Z7224 u74 74) u83 83),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z447 65),Z5368,(R (R Z7766 u98 98) u123 123),(R u65 Z447 65)⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),(R Z6274 u118 118),(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,⟨Z2326,(R Z6897 u119 119),Z2326,Z2326⟩,⟨Z3564,(R (R Z7327 u83 83) u118 118),Z3564,Z3564⟩⟩,⟨⟨Z652,Z5657,Z652,Z652⟩,⟨(R u32 Z1577 32),(R Z6448 u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2487 112),(R (R Z6992 u98 98) u99 99),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3854,(R Z7445 u98 98),Z3854,Z3854⟩⟩,⟨⟨Z920,Z5852,Z920,Z920⟩,⟨Z1924,(R Z6613 u119 119),Z1924,Z1924⟩,⟨(R Z3078 u52 52),(R (R Z7119 u89 89) u99 99),(R Z3078 u52 52),(R Z3078 u52 52)⟩,⟨Z4862,(R Z7547 u118 118),Z4862,Z4862⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4879,(R (R Z7559 u118 118) u123 123),(R u65 Z28 65)⟩,⟨(R (R Z931 u81 81) u114 114),Z5868,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1933,(R Z6624 u123 123),Z1933,Z1933⟩,⟨Z3108,(R (R Z7126 u89 89) u123 123),Z3108,Z3108⟩⟩,⟨⟨(R Z269 u5 5),Z5144,(R Z7671 u123 123),(R Z269 u5 5)⟩,⟨Z1164,Z6109,Z1164,Z1164⟩,⟨Z2157,(R Z6783 u98 98),Z2157,Z2157⟩,⟨Z3385,(R (R Z7233 u74 74) u118 118),Z3385,Z3385⟩⟩,⟨⟨Z472,Z5422,(R (R Z7774 u99 99) u123 123),Z472⟩,⟨(R u32 Z1419 32),(R Z6288 u123 123),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2333,(R Z6903 u74 74),Z2333,Z2333⟩,⟨Z3614,Z7335,Z3614,Z3614⟩⟩,⟨⟨Z660,Z5679,Z660,Z660⟩,⟨(R u96 Z1599 96),(R Z6455 u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6998 u98 98),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3860,(R (R Z7451 u98 98) u123 123),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4957,(R (R Z7589 u83 83) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R Z1014 u52 52),Z5982,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1989,(R (R Z6682 u118 118) u123 123),Z1989,Z1989⟩,⟨Z3181,(R Z7153 u118 118),Z3181,Z3181⟩⟩,⟨⟨Z294,Z5203,(R (R Z7697 u89 89) u99 99),Z294⟩,⟨(R u32 Z1212 32),Z6144,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2205,(R (R Z6813 u83 83) u118 118),Z2205,Z2205⟩,⟨Z3433,(R (R (R Z7253 u74 74) u98 98) u119 119),Z3433,Z3433⟩⟩,⟨⟨Z531,Z5487,(R (R Z7813 u119 119) u123 123),Z531⟩,⟨Z1466,(R Z6330 u118 118),Z1466,Z1466⟩,⟨(R u48 Z2361 48),Z6925,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3663,(R Z7359 u98 98),Z3663,Z3663⟩⟩,⟨⟨Z697,Z5710,Z697,Z697⟩,⟨(R u96 Z1650 96),(R (R Z6494 u89 89) u98 98),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2750,(R Z7039 u74 74),Z2750,Z2750⟩,⟨Z3879,(R (R Z7490 u83 83) u89 89),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z180,Z5056,(R (R (R Z7623 u83 83) u118 118) u119 119),Z180⟩,⟨Z1071,Z6038,Z1071,Z1071⟩,⟨(R u48 Z2038 48),Z6717,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3262 u119 119) u123 123),(R (R Z7184 u74 74) u119 119),(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨Z336,Z5259,(R (R (R Z7728 u89 89) u119 119) u123 123),Z336⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6192 u74 74) u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2249 48),(R Z6838 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3498,(R (R (R Z7283 u74 74) u118 118) u119 119),Z3498,Z3498⟩⟩,⟨⟨(R Z563 u67 67),Z5551,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1508,Z6390,Z1508,Z1508⟩,⟨(R u48 Z2408 48),(R Z6948 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3719,(R Z7391 u118 118),Z3719,Z3719⟩⟩,⟨⟨Z761,Z5746,Z761,Z761⟩,⟨Z1730,(R (R Z6534 u98 98) u99 99),Z1730,Z1730⟩,⟨(R (R Z2890 u118 118) u119 119),Z7068,(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z4763,(R Z7510 u123 123),Z4763,Z4763⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5101,(R (R Z7648 u98 98) u119 119),(R u65 Z231 65)⟩,⟨Z1124,Z6070,Z1124,Z1124⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z6753 u74 74) u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3323,(R Z7207 u74 74),Z3323,Z3323⟩⟩,⟨⟨Z378,Z5293,(R (R Z7750 u98 98) u119 119),Z378⟩,⟨(R Z1359 u74 74),(R Z6242 u83 83),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2304,(R Z6875 u118 118),Z2304,Z2304⟩,⟨Z3525,(R Z7309 u89 89),Z3525,Z3525⟩⟩,⟨⟨Z628,Z5586,Z628,Z628⟩,⟨(R u96 Z1548 96),(R Z6420 u83 83),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2475 112),(R Z6977 u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3823,(R (R Z7421 u83 83) u123 123),Z3823,Z3823⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5824,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R Z6588 u99 99) u119 119),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z7097 u83 83) u98 98),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,⟨Z4825,(R Z7530 u98 98),Z4825,Z4825⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4901,(R Z7566 u123 123),(R u1 Z37 1)⟩,⟨Z941,Z5872,Z941,Z941⟩,⟨Z1943,(R Z6634 u118 118),Z1943,Z1943⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7130 u98 98),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z277,Z5152,(R (R Z7680 u118 118) u123 123),Z277⟩,⟨Z1172,(R Z6118 u83 83),Z1172,Z1172⟩,⟨Z2168,(R Z6793 u83 83),Z2168,Z2168⟩,⟨Z3393,(R (R (R Z7238 u74 74) u89 89) u98 98),Z3393,Z3393⟩⟩,⟨⟨Z476,Z5430,(R (R (R Z7787 u99 99) u118 118) u119 119),Z476⟩,⟨(R u32 Z1426 32),Z6302,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2339,(R (R Z6907 u74 74) u98 98),Z2339,Z2339⟩,⟨Z3618,(R (R Z7343 u89 89) u98 98),Z3618,Z3618⟩⟩,⟨⟨Z667,Z5685,Z667,Z667⟩,⟨(R u96 Z1603 96),Z6462,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u116 (R u115 Z2663 115) 116),(R (R Z7007 u99 99) u123 123),(R u116 (R u115 Z2663 115) 116),(R u116 (R u115 Z2663 115) 116)⟩,⟨Z3864,(R (R Z7457 u99 99) u119 119),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z155,Z4985,(R (R Z7594 u83 83) u98 98),Z155⟩,⟨Z1029,(R Z5991 u98 98),Z1029,Z1029⟩,⟨Z2001,(R Z6692 u119 119),Z2001,Z2001⟩,⟨Z3191,(R (R Z7165 u118 118) u123 123),Z3191,Z3191⟩⟩,⟨⟨Z298,Z5224,(R (R (R Z7703 u89 89) u99 99) u123 123),Z298⟩,⟨(R u32 Z1219 32),(R Z6156 u119 119),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2214,(R Z6818 u89 89),Z2214,Z2214⟩,⟨Z3445,(R (R Z7257 u74 74) u99 99),Z3445,Z3445⟩⟩,⟨⟨Z539,Z5508,(R Z7826 u118 118),Z539⟩,⟨Z1477,Z6340,Z1477,Z1477⟩,⟨(R u112 Z2376 112),Z6931,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3670,(R (R Z7365 u99 99) u118 118),Z3670,Z3670⟩⟩,⟨⟨Z721,Z5723,Z721,Z721⟩,⟨(R u96 Z1654 96),(R Z6504 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2754,(R (R Z7044 u74 74) u99 99),Z2754,Z2754⟩,⟨Z3884,(R Z7494 u83 83),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z185,Z5065,(R (R Z7629 u83 83) u119 119),Z185⟩,⟨(R (R Z1091 u81 81) u117 117),Z6046,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u48 Z2045 48),(R Z6721 u98 98),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7190 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z348 u67 67),Z5264,(R (R (R Z7736 u98 98) u99 99) u118 118),(R Z348 u67 67)⟩,⟨Z1313,(R Z6206 u74 74),Z1313,Z1313⟩,⟨(R u48 Z2260 48),(R (R Z6843 u98 98) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3505,(R (R (R Z7288 u74 74) u119 119) u123 123),Z3505,Z3505⟩⟩,⟨⟨Z588,Z5562,Z588,Z588⟩,⟨(R Z1515 u89 89),Z6398,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2432 112),(R Z6954 u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3756,(R Z7400 u89 89),Z3756,Z3756⟩⟩,⟨⟨Z767,Z5760,Z767,Z767⟩,⟨Z1770,(R (R Z6550 u98 98) u118 118),Z1770,Z1770⟩,⟨Z2959,(R Z7082 u83 83),Z2959,Z2959⟩,⟨Z4774,(R Z7514 u89 89),Z4774,Z4774⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5114,(R Z7653 u99 99),(R u65 Z238 65)⟩,⟨Z1133,(R Z6082 u118 118),Z1133,Z1133⟩,⟨Z2116,(R Z6757 u74 74),Z2116,Z2116⟩,⟨Z3328,(R (R Z7213 u74 74) u123 123),Z3328,Z3328⟩⟩,⟨⟨Z385,Z5305,(R (R (R Z7759 u98 98) u118 118) u119 119),Z385⟩,⟨Z1374,(R Z6250 u89 89),Z1374,Z1374⟩,⟨Z2310,Z6886,Z2310,Z2310⟩,⟨Z3533,Z7313,Z3533,Z3533⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5602,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1559 96),(R (R Z6432 u83 83) u118 118),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2479 112),(R (R Z6983 u89 89) u99 99),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3827,(R Z7429 u118 118),Z3827,Z3827⟩⟩,⟨⟨Z897,Z5831,Z897,Z897⟩,⟨Z1906,(R (R Z6596 u99 99) u123 123),Z1906,Z1906⟩,⟨Z3018,(R (R Z7103 u83 83) u119 119),Z3018,Z3018⟩,⟨Z4848,(R (R Z7537 u99 99) u123 123),Z4848,Z4848⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4912,(R (R Z7573 u83 83) u118 118),(R u1 Z41 1)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5958,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1972 u98 98),(R Z6646 u123 123),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7135 u98 98) u123 123),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z284,Z5168,(R (R (R Z7688 u89 89) u98 98) u99 99),Z284⟩,⟨(R (R Z1196 u83 83) u119 119),(R Z6126 u89 89),(R (R Z1196 u83 83) u119 119),(R (R Z1196 u83 83) u119 119)⟩,⟨(R (R Z2188 u74 74) u98 98),Z6798,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3399,(R (R (R Z7243 u74 74) u89 89) u118 118),Z3399,Z3399⟩⟩,⟨⟨(R Z480 u9 9),Z5459,(R (R (R Z7792 u99 99) u119 119) u123 123),(R Z480 u9 9)⟩,⟨(R u96 Z1440 96),(R Z6310 u98 98),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2343,(R (R Z6912 u74 74) u118 118),Z2343,Z2343⟩,⟨Z3641,(R (R Z7348 u89 89) u118 118),Z3641,Z3641⟩⟩,⟨⟨Z671,Z5696,Z671,Z671⟩,⟨(R u32 Z1629 32),(R Z6474 u118 118),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u116 Z2673 116),(R Z7020 u123 123),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3870,(R Z7470 u119 119),Z3870,Z3870⟩⟩⟩,⟨⟨⟨Z160,Z5001,(R (R (R Z7600 u83 83) u99 99) u118 118),Z160⟩,⟨Z1042,Z6004,Z1042,Z1042⟩,⟨(R (R Z2024 u99 99) u119 119),Z6706,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨Z3222,(R Z7173 u74 74),Z3222,Z3222⟩⟩,⟨⟨Z309,Z5235,(R (R Z7713 u89 89) u118 118),Z309⟩,⟨(R u96 Z1235 96),(R Z6174 u74 74),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2237 u99 99),(R Z6825 u119 119),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3452,(R (R Z7264 u74 74) u99 99),Z3452,Z3452⟩⟩,⟨⟨Z545,Z5529,(R (R Z7845 u118 118) u119 119),Z545⟩,⟨Z1484,Z6348,Z1484,Z1484⟩,⟨(R u112 Z2388 112),(R Z6935 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3699,(R Z7372 u118 118),Z3699,Z3699⟩⟩,⟨⟨Z737,Z5730,Z737,Z737⟩,⟨(R u96 Z1658 96),(R (R Z6516 u89 89) u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2797,(R (R Z7051 u74 74) u123 123),Z2797,Z2797⟩,⟨Z4742,(R Z7500 u83 83),Z4742,Z4742⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5071,(R Z7636 u89 89),(R Z189 u67 67)⟩,⟨Z1098,Z6054,Z1098,Z1098⟩,⟨(R u112 Z2058 112),(R Z6729 u123 123),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7197 u74 74) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z353,Z5272,(R (R Z7740 u98 98) u99 99),Z353⟩,⟨Z1327,(R Z6224 u74 74),Z1327,Z1327⟩,⟨(R u112 Z2275 112),(R Z6847 u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3510,(R Z7296 u89 89),Z3510,Z3510⟩⟩,⟨⟨Z601,Z5574,Z601,Z601⟩,⟨(R u32 Z1523 32),(R (R Z6406 u83 83) u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2456 48),(R Z6959 u83 83),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3761,(R Z7406 u118 118),Z3761,Z3761⟩⟩,⟨⟨Z777,Z5792,Z777,Z777⟩,⟨Z1818,(R Z6557 u98 98),Z1818,Z1818⟩,⟨(R u50 Z2964 50),(R Z7086 u99 99),(R u50 Z2964 50),(R u50 Z2964 50)⟩,⟨Z4799,(R (R Z7520 u89 89) u123 123),Z4799,Z4799⟩⟩⟩,⟨⟨⟨Z258,Z5129,Z7660,Z258⟩,⟨(R Z1145 u118 118),Z6092,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R (R Z2133 u97 97) u121 121),Z6765,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3337,(R (R Z7220 u74 74) u83 83),Z3337,Z3337⟩⟩,⟨⟨Z404,Z5342,(R (R Z7763 u98 98) u119 119),Z404⟩,⟨Z1385,(R Z6260 u99 99),Z1385,Z1385⟩,⟨Z2315,(R Z6891 u98 98),Z2315,Z2315⟩,⟨Z3559,Z7319,Z3559,Z3559⟩⟩,⟨⟨Z648,Z5652,Z648,Z648⟩,⟨(R u32 Z1574 32),(R (R Z6442 u83 83) u123 123),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2483 112),(R (R Z6988 u89 89) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3831,(R (R Z7440 u89 89) u119 119),Z3831,Z3831⟩⟩,⟨⟨(R u50 Z902 50),Z5836,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6610 u118 118),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z3052,(R Z7113 u118 118),Z3052,Z3052⟩,⟨Z4854,(R Z7542 u119 119),Z4854,Z4854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4926,(R (R (R Z7578 u83 83) u89 89) u98 98),(R u1 Z45 1)⟩,⟨Z991,Z5968,Z991,Z991⟩,⟨(R (R Z1976 u98 98) u118 118),(R (R Z6673 u118 118) u119 119),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7141 u99 99) u119 119),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z290,Z5186,(R (R (R Z7693 u89 89) u98 98) u119 119),Z290⟩,⟨(R (R Z1200 u83 83) u119 119),(R Z6136 u99 99),(R (R Z1200 u83 83) u119 119),(R (R Z1200 u83 83) u119 119)⟩,⟨Z2198,(R Z6804 u123 123),Z2198,Z2198⟩,⟨Z3424,(R (R (R Z7248 u74 74) u98 98) u99 99),Z3424,Z3424⟩⟩,⟨⟨Z512,Z5477,(R Z7801 u123 123),Z512⟩,⟨(R u96 Z1451 96),Z6318,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2350 48),(R Z6916 u74 74),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3647,(R Z7354 u98 98),Z3647,Z3647⟩⟩,⟨⟨Z679,Z5703,Z679,Z679⟩,⟨(R u96 Z1645 96),Z6482,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u50 Z2746 50),(R (R Z7029 u118 118) u123 123),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3875,(R (R Z7481 u118 118) u123 123),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z5007,(R (R Z7608 u83 83) u119 119),(R Z164 u3 3)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z6030,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R (R Z2028 u99 99) u119 119),Z6713,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨Z3235,(R (R Z7178 u74 74) u98 98),Z3235,Z3235⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z5252,(R (R (R Z7723 u89 89) u118 118) u119 119),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1244 96),(R (R Z6184 u74 74) u83 83),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2241 u99 99) u123 123),(R Z6831 u89 89),(R (R Z2241 u99 99) u123 123),(R (R Z2241 u99 99) u123 123)⟩,⟨Z3462,(R (R Z7273 u74 74) u118 118),Z3462,Z3462⟩⟩,⟨⟨Z557,Z5538,Z557,Z557⟩,⟨Z1500,(R Z6362 u98 98),Z1500,Z1500⟩,⟨(R u48 Z2404 48),(R Z6942 u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3706,(R Z7381 u123 123),Z3706,Z3706⟩⟩,⟨⟨Z746,Z5742,Z746,Z746⟩,⟨(R u50 Z1726 50),(R (R Z6526 u89 89) u123 123),(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7058 u98 98),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z4756,Z7504,Z4756,Z4756⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5083,(R (R Z7643 u98 98) u99 99),(R u65 Z221 65)⟩,⟨Z1105,(R Z6061 u98 98),Z1105,Z1105⟩,⟨(R u112 Z2070 112),(R Z6743 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3319,(R Z7203 u74 74),Z3319,Z3319⟩⟩,⟨⟨Z365,Z5287,(R Z7745 u98 98),Z365⟩,⟨Z1351,(R Z6231 u74 74),Z1351,Z1351⟩,⟨(R u112 Z2286 112),(R Z6864 u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3519,(R Z7305 u123 123),Z3519,Z3519⟩⟩,⟨⟨(R Z617 u74 74),Z5582,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1534 32),(R (R Z6411 u83 83) u98 98),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2471 48),(R (R Z6969 u83 83) u123 123),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3783,(R (R Z7413 u83 83) u98 98),Z3783,Z3783⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5813,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1866 u98 98) u99 99),(R Z6570 u99 99),(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,⟨Z2991,(R Z7091 u119 119),Z2991,Z2991⟩,⟨Z4812,(R Z7524 u98 98),Z4812,Z4812⟩⟩⟩,⟨⟨⟨Z263,Z5139,Z7666,Z263⟩,⟨Z1159,Z6099,Z1159,Z1159⟩,⟨Z2144,Z6771,Z2144,Z2144⟩,⟨Z3352,(R (R (R Z7225 u74 74) u83 83) u123 123),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z450 65),Z5389,(R Z7767 u98 98),(R u65 Z450 65)⟩,⟨(R (R Z1411 u83 83) u123 123),(R Z6276 u118 118),(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨Z2327,(R Z6899 u123 123),Z2327,Z2327⟩,⟨Z3566,(R (R Z7328 u83 83) u119 119),Z3566,Z3566⟩⟩,⟨⟨Z653,Z5659,Z653,Z653⟩,⟨(R u32 Z1578 32),(R Z6450 u89 89),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z6993 u98 98),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3855,(R Z7446 u98 98),Z3855,Z3855⟩⟩,⟨⟨Z921,Z5856,Z921,Z921⟩,⟨Z1928,(R Z6614 u119 119),Z1928,Z1928⟩,⟨(R u116 Z3092 116),(R Z7120 u89 89),(R u116 Z3092 116),(R u116 Z3092 116)⟩,⟨Z4863,(R Z7548 u119 119),Z4863,Z4863⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30769 ok30769)
