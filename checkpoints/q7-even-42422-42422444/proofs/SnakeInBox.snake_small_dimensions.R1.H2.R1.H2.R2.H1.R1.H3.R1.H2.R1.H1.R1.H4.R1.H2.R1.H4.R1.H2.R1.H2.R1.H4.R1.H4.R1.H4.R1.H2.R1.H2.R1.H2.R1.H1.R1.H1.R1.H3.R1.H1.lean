import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s36474 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 8043465042451602014224) (lf 127556905664586) (lf 1138823)) (node (lf 11745452171) (lf 7896107275837910876200) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453641) (lf 1157536164036034568) (lf 44535120453641) (lf 44535120453641)) (node (lf 136905372803273) (lf 8707664918298619166728) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 82209907429036952849072136) (lf 7600761203478323494936) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3691421747) (lf 8855419035764380090414) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 1157516373631746068) (lf 130305886822541) (lf 130305886822541)) (node (lf 68177774944340) (lf 13153894414) (lf 68177774944340) (lf 68177774944340))) (node (node (lf 3959676955) (lf 1134990677437808664) (lf 3959676955) (lf 3959676955)) (node (lf 12416639145) (lf 9150666024534118629430) (lf 12416639145) (lf 12416639145)) (node (lf 990910679573102740) (lf 1157533967026012198) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 114852675792889672121417788) (lf 16375513110) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319071) (lf 981870489130188828) (lf 1319071) (lf 1319071)) (node (lf 8523341855) (lf 981896877409255500) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 1157555959406379078) (lf 8389369941) (lf 8389369941)) (node (lf 3440961) (lf 8707773023381373927466) (lf 3440961) (lf 3440961)))) (node (node (node (lf 92918464454791) (lf 702640715162943504) (lf 134156257230956) (lf 92918464454791)) (node (lf 15906349221) (lf 981877086199955496) (lf 15906349221) (lf 15906349221)) (node (lf 128107132035269) (lf 1157509776025010188) (lf 128107132035269) (lf 128107132035269)) (node (lf 16980517101) (lf 9224479997138087886856) (lf 16980517101) (lf 16980517101))) (node (node (lf 1220629) (lf 8855148807692109463576) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 7896107282434980642868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 61029271330831) (lf 141298653020182) (lf 61029271330831) (lf 61029271330831)) (node (lf 66528440148023) (lf 909808493555531796) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 981886983952629915) (lf 7600815248872875294748) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 67623924949035) (lf 9298086856935755857978) (lf 67623924949035) (lf 67623924949035)) (node (lf 135254427492550) (lf 1157532867782803498) (lf 135254427492550) (lf 135254427492550)) (node (lf 1056895) (lf 111061009776666) (lf 1056895) (lf 1056895))) (node (node (lf 100617059377319) (lf 7379517371482252951582) (lf 100617059377319) (lf 100617059377319)) (node (lf 1564857) (lf 1080977168723214414) (lf 1564857) (lf 1564857)) (node (lf 6376087631) (lf 17248878696) (lf 6376087631) (lf 6376087631)) (node (lf 3424597) (lf 8560172053591711318066) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13624254603) (lf 7600842263873569800208) (lf 13624254603) (lf 13624254603)) (node (lf 61026049777679) (lf 8855256906177794457646) (lf 61026049777679) (lf 61026049777679)) (node (lf 113813212455051) (lf 1157555955514064908) (lf 113813212455051) (lf 113813212455051)) (node (lf 131957436039342) (lf 107761535320076) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 954862087519273109) (lf 8043591147639215128600) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 6936804533563976614036) (lf 963869284760207412) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436448841) (lf 1157516374034399258) (lf 5436448841) (lf 5436448841)) (node (lf 66528306077753) (lf 9076689878363098628116) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121506572230797) (lf 6863008536317934354460) (lf 121506572230797) (lf 121506572230797)) (node (lf 138001260109979) (lf 9298276008120105762874) (lf 138001260109979) (lf 138001260109979)) (node (lf 14564384921) (lf 1157533967831318578) (lf 14564384921) (lf 14564384921)) (node (lf 3490065) (lf 135250937036836) (lf 3490065) (lf 3490065))) (node (node (lf 57727112224777) (lf 918821193858514974) (lf 57727112224777) (lf 57727112224777)) (node (lf 46734412161093) (lf 9150666042126304673878) (lf 46734412161093) (lf 46734412161093)) (node (lf 778329) (lf 1157562559026380908) (lf 778329) (lf 778329)) (node (lf 3457393) (lf 129754318340146) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13758472331) (lf 7822338300747308433424) (lf 13758472331) (lf 13758472331)) (node (lf 7583703087) (lf 7822338317239982850094) (lf 7583703087) (lf 7583703087)) (node (lf 100344237589254090412032012) (lf 108856349040654) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9445818464107210014896) (lf 127550328324110) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 84628054252200188107194376) (lf 8043699234030272217112) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 135802505322663) (lf 7896125297933001785398) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 1157562553523453978) (lf 1744981) (lf 1744981)) (node (lf 69827243499579) (lf 891803990382395414) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 34636696838159) (lf 900805695837372444) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685107357) (lf 963880279876485192) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139083) (lf 13154394180) (lf 138003542139083) (lf 138003542139083)) (node (lf 3490079) (lf 134151559610406) (lf 3490079) (lf 3490079))) (node (node (lf 128105521160357) (lf 7600842277067709333544) (lf 128105521160357) (lf 128105521160357)) (node (lf 5771952199) (lf 141300398063649) (lf 5771952199) (lf 5771952199)) (node (lf 1810593) (lf 81372987424776) (lf 1810593) (lf 1810593)) (node (lf 3539325) (lf 134153572876356) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 13356032135) (lf 5829873768000938803216) (lf 135253487173706) (lf 13356032135)) (node (lf 11879669901) (lf 918826691416653864) (lf 11879669901) (lf 11879669901)) (node (lf 99135754527527676485877828) (lf 1071945231127920648) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136355549880520) (lf 107761266884616) (lf 136355549880520) (lf 136355549880520))) (node (node (lf 792721505079361672) (lf 8855139800492854706200) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12282405043) (lf 9298276001523035996206) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 882786895388745748) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980582645) (lf 13288128526) (lf 16980582645) (lf 16980582645))) (node (node (lf 87421711769739) (lf 6862900449926877265948) (lf 87421711769739) (lf 87421711769739)) (node (lf 12416622745) (lf 1135007170112225334) (lf 12416622745) (lf 12416622745)) (node (lf 9003002018649834291348) (lf 11141128230) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9445872513900345000124) (lf 1099009158747635734) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1351717) (lf 6715371534432717832222) (lf 1351717) (lf 1351717)) (node (lf 12819292335) (lf 1135019264740130892) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 1157562556476244038) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 129753781469226) (lf 3547567) (lf 3547567)))) (node (node (node (lf 110512261111943) (lf 6862900443329807499280) (lf 135255903092846) (lf 110512261111943)) (node (lf 1062952877965000868) (lf 1116985075021316136) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 128106595131529) (lf 765700456734605324) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 9395421196) (lf 1957999) (lf 1957999))) (node (node (lf 46731190542357) (lf 6715371531134182948888) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973740181) (lf 7822338320538517733428) (lf 101716973740181) (lf 101716973740181)) (node (lf 131405666967751) (lf 270358) (lf 131405666967751) (lf 131405666967751)) (node (lf 65978684325942) (lf 90169885884436) (lf 65978684325942) (lf 65978684325942))) (node (node (lf 15944730714125) (lf 6862972507520915324956) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550665754) (lf 9298113878533520130106) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 5973401685) (lf 11408850977) (lf 5973401685) (lf 5973401685)) (node (lf 2105597) (lf 134150754304026) (lf 2105597) (lf 2105597))) (node (node (lf 819750800968704134) (lf 9150404802561591132190) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1548473) (lf 9298122900026426048596) (lf 1548473) (lf 1548473)) (node (lf 6376054815) (lf 17248977012) (lf 6376054815) (lf 6376054815)) (node (lf 3359067) (lf 8781541989675883348018) (lf 3359067) (lf 3359067)))) (node (node (node (lf 909820593553113227) (lf 7896026197850478526480) (lf 909820593553113227) (lf 909820593553113227)) (node (lf 105015105904807) (lf 7600896323561772761134) (lf 105015105904807) (lf 105015105904807)) (node (lf 119860459298954) (lf 1157562552583929868) (lf 119860459298954) (lf 119860459298954)) (node (lf 62129856946281) (lf 129751768203276) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 30238650343447) (lf 7822239225953552613400) (lf 30238650343447) (lf 30238650343447)) (node (lf 1499191) (lf 1116991672091082804) (lf 1499191) (lf 1499191)) (node (lf 5436416017) (lf 882790193923629082) (lf 5436416017) (lf 5436416017)) (node (lf 113643749955257345633878072) (lf 130851816718356) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 6936696433977169445004) (lf 7896026204447548293148) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 9224227824150620029082) (lf 9150503904843137646664) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711885001) (lf 1157552659529269298) (lf 16711885001) (lf 16711885001)) (node (lf 3408153) (lf 7305712385186817523750) (lf 3408153) (lf 3408153))) (node (node (lf 97318121824421) (lf 954849990877544478) (lf 97318121824421) (lf 97318121824421)) (node (lf 5637767237) (lf 1135024762298269782) (lf 5637767237) (lf 5637767237)) (node (lf 761889) (lf 1157560360539963508) (lf 761889) (lf 761889)) (node (lf 3375481) (lf 137450899849266) (lf 3375481) (lf 3375481)))) (node (node (node (lf 918820095555379338) (lf 9298113855443775946768) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1450159) (lf 8043708253324154880046) (lf 1450159) (lf 1450159)) (node (lf 130306155323595) (lf 141302814277646) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023669) (lf 11006148622) (lf 2023669) (lf 2023669))) (node (node (lf 828750302635262088) (lf 7896161310237346398232) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1107986675685277862) (lf 7896134305132256542774) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12544308438262711230532) (lf 11006148641) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 69277487677498) (lf 1125993373518610454) (lf 69277487677498) (lf 69277487677498))) (node (node (lf 86441664369572614550798350) (lf 9298077833243826683932) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2072765) (lf 9298239987019668127816) (lf 2072765) (lf 2072765)) (node (lf 122610245001371) (lf 1157555959272161348) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457321) (lf 97867943788586) (lf 3457321) (lf 3457321))) (node (node (lf 8560118009301034123428) (lf 9150395800859894513704) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 118210990497927) (lf 141303619682337) (lf 118210990497927) (lf 118210990497927)) (node (lf 2105553) (lf 90169080578056) (lf 2105553) (lf 2105553)) (node (lf 3441023) (lf 9224281872839343685702) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 40133852274697) (lf 7379400270195359711248) (lf 9003083075740035301450) (lf 40133852274697)) (node (lf 15906201765) (lf 927833890671411240) (lf 15906201765) (lf 15906201765)) (node (lf 114912455614661) (lf 1157560353292206088) (lf 114912455614661) (lf 114912455614661)) (node (lf 1117024664621220008) (lf 9076707886164538376200) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 7674638256168252833928) (lf 6420178589958019465240) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1482805) (lf 7527091336166825705524) (lf 1482805) (lf 1482805)) (node (lf 44535523139655) (lf 1157552657516003348) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443416757) (lf 15972810766) (lf 16443416757) (lf 16443416757))) (node (node (lf 120407060603019) (lf 7822131141761518780444) (lf 120407060603019) (lf 120407060603019)) (node (lf 16711622809) (lf 900822188511789114) (lf 16711622809) (lf 16711622809)) (node (lf 12617996333166656798742) (lf 1157554857747251238) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 69827243728991) (lf 91269800181786) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 426021) (lf 8855193846986918133790) (lf 426021) (lf 426021)) (node (lf 516129) (lf 9298122896727891165262) (lf 516129) (lf 516129)) (node (lf 14832853149) (lf 1157554860163170378) (lf 14832853149) (lf 14832853149)) (node (lf 3490121) (lf 137450362978346) (lf 3490121) (lf 3490121)))) (node (node (node (lf 110512261243017) (lf 7895918111459421437968) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062952877964951692) (lf 9150395804158429397038) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 8560262142083443769480) (lf 1157533965281181708) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 69826438094895) (lf 93467883945996) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117108525703317) (lf 6641611576436974796824) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702322573477) (lf 918833288486420532) (lf 134702322573477) (lf 134702322573477)) (node (lf 131406606491847) (lf 127554154201110) (lf 131406606491847) (lf 131406606491847)) (node (lf 136905775308983) (lf 7231925398996240449556) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 85835946946058649289785356) (lf 6862999529118679597084) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 103916399583387) (lf 9298122885732774887482) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120901717) (lf 1157552658992398378) (lf 8120901717) (lf 8120901717)) (node (lf 3449251) (lf 93469494558756) (lf 3449251) (lf 3449251))) (node (node (lf 100067236438150) (lf 837756400565698590) (lf 100067236438150) (lf 100067236438150)) (node (lf 1515697) (lf 9150666041026793046100) (lf 1515697) (lf 1515697)) (node (lf 14967070935) (lf 1157555961688080488) (lf 14967070935) (lf 14967070935)) (node (lf 3408225) (lf 111062620389426) (lf 3408225) (lf 3408225)))) (node (node (node (lf 41783321034765) (lf 9297996761853464100880) (lf 41783321034765) (lf 41783321034765)) (node (lf 855780697969082534) (lf 9297996778346138517550) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 59928551710789) (lf 84664610144270) (lf 59928551710789) (lf 59928551710789)) (node (lf 111225898279995991998988336) (lf 693635708220506126) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5838725143) (lf 8043618169236979400728) (lf 5838725143) (lf 5838725143)) (node (lf 65424633258007) (lf 9297996782744185028662) (lf 65424633258007) (lf 65424633258007)) (node (lf 16174948559) (lf 1157536165243994138) (lf 16174948559) (lf 16174948559)) (node (lf 9445854497302812360888) (lf 9076843000750429503508) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8117414157133615890572) (lf 7822257242551085383708) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094124085) (lf 9150512912042392404040) (lf 4094124085) (lf 4094124085)) (node (lf 67626206978123) (lf 1157560356110778418) (lf 67626206978123) (lf 67626206978123)) (node (lf 3522841) (lf 7453376409769309945894) (lf 3522841) (lf 3522841))) (node (node (lf 97318121824393) (lf 8855419026968287068190) (lf 97318121824393) (lf 97318121824393)) (node (lf 13691846853) (lf 9298276025712291807322) (lf 13691846853) (lf 13691846853)) (node (lf 1827037) (lf 5460866824533992112136) (lf 1827037) (lf 1827037)) (node (lf 3473785) (lf 9003083062545895768114) (lf 3473785) (lf 3473785)))) (node (node (node (lf 43433863667727) (lf 1134986279391297552) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450153) (lf 927837189206294574) (lf 1450153) (lf 1450153)) (node (lf 112713566560397) (lf 141303619682318) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 882803388063301646) (lf 2023603) (lf 2023603))) (node (node (lf 7969822190145161560200) (lf 954846692342661144) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3825655833) (lf 8855392018564662329398) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771141) (lf 1157555957124677668) (lf 134704738771141) (lf 134704738771141)) (node (lf 2072701) (lf 1071954575231434774) (lf 2072701) (lf 2072701))) (node (node (lf 999903581619609754) (lf 8043735265026314502172) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 4228341807) (lf 927853681880711244) (lf 4228341807) (lf 4228341807)) (node (lf 999920078253801626) (lf 1157562556342026308) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3424565) (lf 107763548586026) (lf 3424565) (lf 3424565))) (node (node (lf 8560118009301034107016) (lf 8855256902879259574312) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 117661167575174) (lf 1157502079175065608) (lf 117661167575174) (lf 117661167575174)) (node (lf 66528037642313) (lf 93467615510536) (lf 66528037642313) (lf 66528037642313)) (node (lf 5756068777307456864272) (lf 134153707094086) (lf 5756068777307456864272) (lf 5756068777307456864272))))) (node (node (node (node (lf 39584029343753) (lf 7895909104260166680592) (lf 134155988795496) (lf 39584029343753)) (node (lf 11879620749) (lf 9150548923247225389096) (lf 11879620749) (lf 11879620749)) (node (lf 128107132035271) (lf 1157506477490077708) (lf 128107132035271) (lf 128107132035271)) (node (lf 8322416749) (lf 134149546344456) (lf 8322416749) (lf 8322416749))) (node (node (lf 221207) (lf 7526983234382605828120) (lf 221207) (lf 221207)) (node (lf 64325255864357) (lf 7896044232040197341236) (lf 64325255864357) (lf 64325255864357)) (node (lf 61029271330891) (lf 1157560354097512468) (lf 61029271330891) (lf 61029271330891)) (node (lf 1135043461982617780) (lf 738671705165316116) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 120409073901723) (lf 9150296715071022415900) (lf 120409073901723) (lf 120409073901723)) (node (lf 67624193450035) (lf 918836587021303866) (lf 67624193450035) (lf 67624193450035)) (node (lf 135804653068487) (lf 1125991174495322145) (lf 135804653068487) (lf 135804653068487)) (node (lf 115457138711704186634616894) (lf 8781451904489196240922) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 30239724216359) (lf 7822230222052832739358) (lf 30239724216359) (lf 30239724216359)) (node (lf 466977) (lf 9298140911126400680014) (lf 466977) (lf 466977)) (node (lf 16980353229) (lf 1157560357721391178) (lf 16980353229) (lf 16980353229)) (node (lf 3490125) (lf 9003083058147849257002) (lf 3490125) (lf 3490125)))) (node (node (node (lf 900812294652502150) (lf 9297870661063897497616) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 25841409253391) (lf 7379517380278345973806) (lf 25841409253391) (lf 25841409253391)) (node (lf 5235114059) (lf 17248124940) (lf 5235114059) (lf 5235114059)) (node (lf 69276682272814) (lf 8707664920497642422284) (lf 69276682272814) (lf 69276682272814))) (node (node (lf 116558702772373) (lf 7379508360984463310872) (lf 116558702772373) (lf 116558702772373)) (node (lf 134702591025301) (lf 9298113875234985246772) (lf 134702591025301) (lf 134702591025301)) (node (lf 1071978771065200838) (lf 141303619682326) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 66528440393833) (lf 9076680871163843870740) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85837127663781805736230924) (lf 7896017197248293535772) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 105015911211163) (lf 9298140900131284402234) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901657) (lf 1125993376136511530) (lf 8120901657) (lf 8120901657)) (node (lf 3383707) (lf 111061680865316) (lf 3383707) (lf 3383707))) (node (node (lf 31338833174537) (lf 7822338308443889827870) (lf 31338833174537) (lf 31338833174537)) (node (lf 2105521) (lf 8855419057754612645974) (lf 2105521) (lf 2105521)) (node (lf 14967038111) (lf 1157555961956515948) (lf 14967038111) (lf 14967038111)) (node (lf 3514795) (lf 9002920932959310135346) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9731940491) (lf 8043681215233716191248) (lf 9731940491) (lf 9731940491)) (node (lf 1071961176731410598) (lf 8855337970971087274030) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 44535388872717) (lf 141299189956622) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192107217) (lf 84664140349454) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1253401) (lf 9298059816646293913624) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 9150485880549023481910) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027432081) (lf 1157554856941944858) (lf 14027432081) (lf 14027432081)) (node (lf 2056315) (lf 891802890870751254) (lf 2056315) (lf 2056315))) (node (node (lf 52228882915351) (lf 837755301054070812) (lf 52228882915351) (lf 52228882915351)) (node (lf 8389107765) (lf 9298113886230101524552) (lf 8389107765) (lf 8389107765)) (node (lf 67626072629275) (lf 1157533969039278148) (lf 67626072629275) (lf 67626072629275)) (node (lf 3473693) (lf 8781559997477323096102) (lf 3473693) (lf 3473693))) (node (node (lf 128104447402121) (lf 1080950780444147742) (lf 128104447402121) (lf 128104447402121)) (node (lf 47834058006599) (lf 1117024657439916144) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826977) (lf 9126920200) (lf 1826977) (lf 1826977)) (node (lf 3416479) (lf 111063828348996) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1187857) (lf 6715317487938654404632) (lf 1187857) (lf 1187857)) (node (lf 16174686377) (lf 9298113871936450363438) (lf 16174686377) (lf 16174686377)) (node (lf 130306155323589) (lf 88520618328084) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727597867093) (lf 1044932977064558606) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50029859676187) (lf 8855419023669752184856) (lf 50029859676187) (lf 50029859676187)) (node (lf 3825541145) (lf 963870384271835190) (lf 3825541145) (lf 3825541145)) (node (lf 121510330671253) (lf 1157522971909570598) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329366109) (lf 1126010965704917014) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270367) (lf 963856090620674076) (lf 270367) (lf 270367)) (node (lf 4228309023) (lf 954875279644983372) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 1044943972181000225) (lf 6241869901) (lf 6241869901)) (node (lf 3473723) (lf 9002902914162754109482) (lf 3473723) (lf 3473723))) (node (node (lf 376875) (lf 9297996775047603634216) (lf 376875) (lf 376875)) (node (lf 48933166964805) (lf 1157509775756574728) (lf 48933166964805) (lf 48933166964805)) (node (lf 65978214719560) (lf 7305712368694143107080) (lf 65978214719560) (lf 65978214719560)) (node (lf 7526956208386795044880) (lf 9224434995226674561094) (lf 7526956208386795044880) (lf 7526956208386795044880)))))) (node (node (node (node (node (lf 1130630) (lf 9150269686876188377104) (lf 129755928952906) (lf 1130630)) (node (lf 12550758539) (lf 8043681228427855724584) (lf 12550758539) (lf 12550758539)) (node (lf 57729259986953) (lf 17248092168) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803241) (lf 8781451894593591590920) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 82209907429036952849055752) (lf 7822122132363240767512) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3959857203) (lf 981880384734838830) (lf 3959857203) (lf 3959857203)) (node (lf 8707854109071898132676) (lf 765700457271476244) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68177774944308) (lf 1044942872669356046) (lf 68177774944308) (lf 68177774944308))) (node (node (lf 6107160603) (lf 6198817663272125448220) (lf 6107160603) (lf 6107160603)) (node (lf 12416639129) (lf 1080963974583681078) (lf 12416639129) (lf 12416639129)) (node (lf 1098999269854716052) (lf 909818389160312865) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 114852675792886373586534460) (lf 16509747222) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319069) (lf 1080949680932519964) (lf 1319069) (lf 1319069)) (node (lf 12819325111) (lf 9298239989218691383372) (lf 12819325111) (lf 12819325111)) (node (lf 6241820701) (lf 1157559257941311558) (lf 6241820701) (lf 6241820701)) (node (lf 3473729) (lf 9002920928561263624234) (lf 3473729) (lf 3473729)))) (node (node (node (lf 110510650499207) (lf 6198817656675055681552) (lf 135255768875116) (lf 110510650499207)) (node (lf 15906152589) (lf 9298239969427482083368) (lf 15906152589) (lf 15906152589)) (node (lf 114912455598217) (lf 738678858970333196) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175177933) (lf 801717702841450508) (lf 16175177933) (lf 16175177933))) (node (node (lf 1946361877) (lf 9150296712871999160344) (lf 1946361877) (lf 1946361877)) (node (lf 93091568025198314593337364) (lf 9150485879449511854132) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644900102929432590) (lf 107762944606230) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826975031351) (lf 9932292116) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 981886983818403978) (lf 7895963154052764991516) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 67623924949019) (lf 927843786276061242) (lf 67623924949019) (lf 67623924949019)) (node (lf 1108007568621101254) (lf 1157533967294447658) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1056893) (lf 127553684439066) (lf 1056893) (lf 1056893))) (node (node (lf 96218610196615) (lf 7527091324072197799966) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564849) (lf 1117005965742243918) (lf 1564849) (lf 1564849)) (node (lf 8523604059) (lf 17248911468) (lf 8523604059) (lf 8523604059)) (node (lf 3539285) (lf 7453376416366379712562) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11476885643) (lf 7379508356586416799760) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510375) (lf 9150404811357684154414) (lf 97318524510375) (lf 97318524510375)) (node (lf 120410282221707) (lf 1157559254048997388) (lf 120410282221707) (lf 120410282221707)) (node (lf 131957436039342) (lf 108861046964236) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 2080579607) (lf 9297969744653746339864) (lf 2080579607) (lf 2080579607)) (node (lf 9002857885867424759972) (lf 8855419039062914973748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7583965261) (lf 765700457674129434) (lf 7583965261) (lf 7583965261)) (node (lf 113643749955258445950943288) (lf 111060607123476) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121508719730843) (lf 7379517370382741323804) (lf 121508719730843) (lf 121508719730843)) (node (lf 138001260044443) (lf 1116994970625966138) (lf 138001260044443) (lf 138001260044443)) (node (lf 14564368585) (lf 1157536166854606898) (lf 14564368585) (lf 14564368585)) (node (lf 3522833) (lf 137449960325156) (lf 3522833) (lf 3522833))) (node (node (lf 57728185999369) (lf 8043708244528061857822) (lf 57728185999369) (lf 57728185999369)) (node (lf 46184589230149) (lf 1080981566769725526) (lf 46184589230149) (lf 46184589230149)) (node (lf 778321) (lf 1157559260625666158) (lf 778321) (lf 778321)) (node (lf 3482023) (lf 130853829984306) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10537279629) (lf 918813497277120528) (lf 10537279629) (lf 10537279629)) (node (lf 3288670225) (lf 918829989951537198) (lf 3288670225) (lf 3288670225)) (node (lf 100344827939109294114947084) (lf 141300532297742) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9445818464107209818288) (lf 135247849242638) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 101715094446217) (lf 9298077831044803428376) (lf 101715094446217) (lf 101715094446217)) (node (lf 855785096552530086) (lf 9150503894947532996662) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 51132995510293) (lf 882795691481792545) (lf 51132995510293) (lf 51132995510293)) (node (lf 69277555056730) (lf 11140382742) (lf 69277555056730) (lf 69277555056730))) (node (node (lf 52228882882575) (lf 7822338307344378200092) (lf 52228882882575) (lf 52228882882575)) (node (lf 1548469) (lf 8855419050058031251528) (lf 1548469) (lf 1548469)) (node (lf 121510733373595) (lf 17248583748) (lf 121510733373595) (lf 121510733373595)) (node (lf 3522847) (lf 135251071254566) (lf 3522847) (lf 3522847))) (node (node (lf 128104447385737) (lf 8855220874082240544808) (lf 128104447385737) (lf 128104447385737)) (node (lf 5772001351) (lf 141300800765985) (lf 5772001351) (lf 5772001351)) (node (lf 1777873) (lf 801715503818260488) (lf 1777873) (lf 1777873)) (node (lf 3359103) (lf 135253084520516) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 108862792335495) (lf 6198808649475800924176) (lf 137452510462026) (lf 108862792335495)) (node (lf 15906250923) (lf 7896134297435675148328) (lf 15906250923) (lf 15906250923)) (node (lf 99135164195684672269221896) (lf 1157555955245629448) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136355549880488) (lf 108860778528776) (lf 136355549880488) (lf 136355549880488))) (node (node (lf 936836693155217544) (lf 9297861658262689251352) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12550840499) (lf 1116988373556199470) (lf 12550840499) (lf 12550840499)) (node (lf 8707854107422429315212) (lf 9932382228) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712114389) (lf 13556596750) (lf 16712114389) (lf 16712114389))) (node (node (lf 102815008792731) (lf 7379409283991684235292) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 7822320309438543102010) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 17248337958) (lf 1761367) (lf 1761367)) (node (lf 9445872513899808129212) (lf 1126030756914511894) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 3489988645) (lf 7379454321087469649950) (lf 3489988645) (lf 3489988645)) (node (lf 12819292319) (lf 8043744299713359953998) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 13556596769) (lf 14832853205) (lf 14832853205)) (node (lf 3408201) (lf 130853293113386) (lf 3408201) (lf 3408201)))) (node (node (node (lf 92919001391241) (lf 7379409277394614468624) (lf 137454926381166) (lf 92919001391241)) (node (lf 1062946280492531852) (lf 1134999473530830888) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 128107132035209) (lf 1157518572118163468) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826572574799) (lf 84671790792716) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46732801155093) (lf 7895963151853741735960) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996995749) (lf 7896125296833490157620) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609439695047) (lf 1318934) (lf 122609439695047) (lf 122609439695047)) (node (lf 69277219209270) (lf 6567788569145960087572) (lf 69277219209270) (lf 69277219209270))) (node (node (lf 51129237069845) (lf 8855220867485170778140) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178124558541550600218) (lf 954865384040333370) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901719) (lf 11409825834) (lf 8120901719) (lf 8120901719)) (node (lf 2105593) (lf 135250265948186) (lf 2105593) (lf 2105593))) (node (node (lf 100067236446375) (lf 819742002056183838) (lf 100067236446375) (lf 100067236446375)) (node (lf 1548465) (lf 963886876946251860) (lf 1548465) (lf 1548465)) (node (lf 8523604047) (lf 17248993398) (lf 8523604047) (lf 8523604047)) (node (lf 3391835) (lf 9002902918560800620594) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1155085) (lf 9150404794865009737744) (lf 1155085) (lf 1155085)) (node (lf 131403384971431) (lf 8043618181331607306286) (lf 131403384971431) (lf 131403384971431)) (node (lf 119860593516682) (lf 141297176444942) (lf 119860593516682) (lf 119860593516682)) (node (lf 62129856913457) (lf 130851279847436) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 47830836387863) (lf 819738703521300504) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638307680295) (lf 1135006070600597556) (lf 34638307680295) (lf 34638307680295)) (node (lf 7583965201) (lf 882794047985975322) (lf 7583965201) (lf 7583965201)) (node (lf 136905775456473) (lf 134150351650836) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 8117288054694580748428) (lf 9297978754052024352796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9224227824150619963546) (lf 9298077857433082495048) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564270233) (lf 1157554858552557618) (lf 14564270233) (lf 14564270233)) (node (lf 3424537) (lf 97867675353126) (lf 3424537) (lf 3424537))) (node (node (lf 101716168335525) (lf 8043744273325080887326) (lf 101716168335525) (lf 101716168335525)) (node (lf 117111747322053) (lf 9150666044325327929434) (lf 117111747322053) (lf 117111747322053)) (node (lf 729121) (lf 1157562559563251828) (lf 729121) (lf 729121)) (node (lf 3408249) (lf 9003056040948131495986) (lf 3408249) (lf 3408249)))) (node (node (node (lf 25840603766799) (lf 954842294296150032) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879702697) (lf 8855364992568851546158) (lf 11879702697) (lf 11879702697)) (node (lf 114912724082829) (lf 129749620105230) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056437) (lf 11140382734) (lf 2056437) (lf 2056437))) (node (node (lf 972865490711117960) (lf 8043735262827291246616) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1107989974287311014) (lf 8855364996966898057270) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 12544200349672429617172) (lf 11006910500) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16980599003) (lf 909824986230177814) (lf 16980599003) (lf 16980599003))) (node (node (lf 122608365592731) (lf 918820094346887196) (lf 122608365592731) (lf 122608365592731)) (node (lf 16980091037) (lf 1080973870188331080) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356763) (lf 1157559257807093828) (lf 138003676356763) (lf 138003676356763)) (node (lf 3506473) (lf 8560090984400371990570) (lf 3506473) (lf 3506473))) (node (node (lf 8560081976655523119240) (lf 7379517376979811090472) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 118211393151111) (lf 141303753916449) (lf 118211393151111) (lf 118211393151111)) (node (lf 1712289) (lf 6567788562548890320904) (lf 1712289) (lf 1712289)) (node (lf 3473791) (lf 127556637229126) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 40134926016521) (lf 7526974222785304559632) (lf 9224444004624952574026) (lf 40134926016521)) (node (lf 12684976269) (lf 8855392010868080934952) (lf 12684976269) (lf 12684976269)) (node (lf 119310502125765) (lf 1125988426656464904) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941613) (lf 127552476479496) (lf 1941613) (lf 1941613))) (node (node (lf 188437) (lf 6641539518842936737816) (lf 188437) (lf 188437)) (node (lf 33538661834789) (lf 7822239241346715402292) (lf 33538661834789) (lf 33538661834789)) (node (lf 52232104534087) (lf 1157554856539291668) (lf 52232104534087) (lf 52232104534087)) (node (lf 139104933028053) (lf 16375513102) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120409073885339) (lf 7895918118056491204636) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 7822338323837052616762) (lf 1531963) (lf 1531963)) (node (lf 12618104422856315822102) (lf 1157555957258895398) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 69827243728959) (lf 93468823470106) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 12148088997) (lf 6715425577628246376478) (lf 12148088997) (lf 12148088997)) (node (lf 499769) (lf 963883578411368526) (lf 499769) (lf 499769)) (node (lf 14832804045) (lf 1071967769371164705) (lf 14832804045) (lf 14832804045)) (node (lf 3539273) (lf 8781695107665167712298) (lf 3539273) (lf 3539273)))) (node (node (node (lf 756688309946753158) (lf 8043492064049366286352) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1433647) (lf 9297969756748374245422) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443753096) (lf 1157536164304470028) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 69276749652046) (lf 7305712370893166362636) (lf 69276749652046) (lf 69276749652046))) (node (node (lf 117110136316053) (lf 7527055291976643887128) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322573461) (lf 8855364995867386429492) (lf 134702322573461) (lf 134702322573461)) (node (lf 8781650092566125297862) (lf 141302814277654) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577650871) (lf 97866467393556) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127537679366701088780) (lf 7379508363183486566428) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 138001394393243) (lf 963872583295090746) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973385241) (lf 1157555957527330858) (lf 5973385241) (lf 5973385241)) (node (lf 3482023) (lf 97867541135396) (lf 3482023) (lf 3482023))) (node (node (lf 1384489) (lf 7896107270340352737310) (lf 1384489) (lf 1384489)) (node (lf 1515681) (lf 1080980467258097748) (lf 1515681) (lf 1515681)) (node (lf 14967070927) (lf 1157559260223012968) (lf 14967070927) (lf 14967070927)) (node (lf 3440993) (lf 8560199075189475590194) (lf 3440993) (lf 3440993)))) (node (node (node (lf 5100404749) (lf 837748703984304144) (lf 5100404749) (lf 5100404749)) (node (lf 8781505959783715651750) (lf 837765196658720814) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 42336231399437) (lf 141297579147278) (lf 42336231399437) (lf 42336231399437)) (node (lf 111225898279995991730552880) (lf 9932275726) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 5838921751) (lf 7822320290746845429784) (lf 5838921751) (lf 5838921751)) (node (lf 65424633159703) (lf 837769594705231926) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027448465) (lf 10805788698) (lf 14027448465) (lf 14027448465)) (node (lf 9445854497302812229816) (lf 9224416953340374351892) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1302559) (lf 7896044218846057807900) (lf 1302559) (lf 1302559)) (node (lf 4094124061) (lf 927851482857455688) (lf 4094124061) (lf 4094124061)) (node (lf 67626206978075) (lf 1125997771565187105) (lf 67626206978075) (lf 67626206978075)) (node (lf 3375389) (lf 108862791794726) (lf 3375389) (lf 3375389))) (node (node (lf 128104984289447) (lf 9150566932148176764958) (lf 128104984289447) (lf 128104984289447)) (node (lf 14228717765) (lf 1117012562812010586) (lf 14228717765) (lf 14228717765)) (node (lf 1827033) (lf 76974940848136) (lf 1827033) (lf 1827033)) (node (lf 3506553) (lf 9224443991430813040690) (lf 3506553) (lf 3506553)))) (node (node (node (lf 25290780835855) (lf 5829873772398985314328) (lf 25290780835855) (lf 25290780835855)) (node (lf 1450129) (lf 8043735274921919152174) (lf 1450129) (lf 1450129)) (node (lf 130306960629963) (lf 141303753916430) (lf 130306960629963) (lf 130306960629963)) (node (lf 2056371) (lf 891810587452260366) (lf 2056371) (lf 2056371))) (node (node (lf 1269787) (lf 8043744270026546003992) (lf 1269787) (lf 1269787)) (node (lf 8120639543) (lf 954863185017077814) (lf 8120639543) (lf 8120639543)) (node (lf 119311307415701) (lf 1157559255659610148) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727732084845) (lf 13153894422) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 999903581619609754) (lf 9298113862040845713436) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 4228341791) (lf 7896161338824648720460) (lf 4228341791) (lf 4228341791)) (node (lf 1126021967399051418) (lf 909835981346619425) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3359031) (lf 108863060230186) (lf 3359031) (lf 3359031))) (node (node (lf 1400875) (lf 9150404808059149271080) (lf 1400875) (lf 1400875)) (node (lf 117661570228358) (lf 141296371089416) (lf 117661570228358) (lf 117661570228358)) (node (lf 66528037642281) (lf 9002776794681489833992) (lf 66528037642281) (lf 66528037642281)) (node (lf 5829855753602429288464) (lf 135253218738246) (lf 5829855753602429288464) (lf 5829855753602429288464))))) (node (node (node (node (lf 39585103085577) (lf 8043483056850111528976) (lf 135255500439656) (lf 39585103085577)) (node (lf 15906250917) (lf 8855419032465845207080) (lf 15906250917) (lf 15906250917)) (node (lf 114912455614601) (lf 141296639590412) (lf 114912455614601) (lf 114912455614601)) (node (lf 7517085772) (lf 135249057988616) (lf 7517085772) (lf 7517085772))) (node (node (lf 417815) (lf 7822131139562495524888) (lf 417815) (lf 417815)) (node (lf 64325524299813) (lf 8043618184630142189620) (lf 64325524299813) (lf 64325524299813)) (node (lf 61028197556239) (lf 1157562553120800788) (lf 61028197556239) (lf 61028197556239)) (node (lf 2023543) (lf 747678904554274836) (lf 2023543) (lf 2023543))) (node (node (lf 120409073868939) (lf 711654511487467548) (lf 120409073868939) (lf 120409073868939)) (node (lf 34638576050203) (lf 7896134307331279798330) (lf 34638576050203) (lf 34638576050203)) (node (lf 1108007568621101254) (lf 1157562554328760358) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 115457138711704186097745982) (lf 9224173762259030786074) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 3087335463) (lf 7896017198347805163550) (lf 3087335463) (lf 3087335463)) (node (lf 401441) (lf 981897976920883278) (lf 401441) (lf 401441)) (node (lf 14832738461) (lf 1126010965704917025) (lf 14832738461) (lf 14832738461)) (node (lf 3539277) (lf 9224443987032766529578) (lf 3539277) (lf 3539277)))) (node (node (node (lf 900812294652559497) (lf 7895963147455695224848) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 61026049810471) (lf 7600878309163263246382) (lf 61026049810471) (lf 61026049810471)) (node (lf 6040420427) (lf 1157552656979132428) (lf 6040420427) (lf 6040420427)) (node (lf 132507191861423) (lf 8781451896792614846476) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 954862087519273109) (lf 7527082313574408159256) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 103915996881045) (lf 954862085505450036) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436465225) (lf 141303753916438) (lf 5436465225) (lf 5436465225)) (node (lf 66528440295513) (lf 9224254823753788719124) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 86322065875085) (lf 8043591149838238384156) (lf 86322065875085) (lf 86322065875085)) (node (lf 138001528610987) (lf 981886981804605498) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564384981) (lf 1157562554597195818) (lf 14564384981) (lf 14564384981)) (node (lf 3408145) (lf 127554355527716) (lf 3408145) (lf 3408145))) (node (node (lf 57727112241161) (lf 7896125284738862252062) (lf 57727112241161) (lf 57727112241161)) (node (lf 2105505) (lf 9150566962934502342742) (lf 2105505) (lf 2105505)) (node (lf 14966972575) (lf 1157559260491448428) (lf 14966972575) (lf 14966972575)) (node (lf 3539297) (lf 9076707909254282559538) (lf 3539297) (lf 3539297)))) (node (node (node (lf 112709673787531) (lf 9150485859658302554128) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176664260774) (lf 9150485876150976970798) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 59928820162573) (lf 107756703195150) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192074449) (lf 97859890495502) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13745439023113) (lf 900803496814116888) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957927) (lf 9298059833138968330294) (lf 101717107957927) (lf 101717107957927)) (node (lf 16174948553) (lf 1157555956453589018) (lf 16174948553) (lf 16174948553)) (node (lf 69827377979483) (lf 11006148630) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 34636696870927) (lf 7822320292945868685340) (lf 34636696870927) (lf 34636696870927)) (node (lf 8389107741) (lf 954873080621727816) (lf 8389107741) (lf 8389107741)) (node (lf 12765570287955624935450) (lf 1157536168062566468) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3490077) (lf 127554489745446) (lf 3490077) (lf 3490077))) (node (node (lf 97318121808009) (lf 1116979577463177246) (lf 97318121808009) (lf 97318121808009)) (node (lf 47284235075655) (lf 1135039055949430896) (lf 47284235075655) (lf 47284235075655)) (node (lf 1810649) (lf 1044909887320080392) (lf 1810649) (lf 1810649)) (node (lf 3441021) (lf 127556503011396) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9346855575561) (lf 6862891440528599253016) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686353) (lf 954858786970566702) (lf 16174686353) (lf 16174686353)) (node (lf 114912724033677) (lf 725164212334313492) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727597867061) (lf 1062947375842476046) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3959660571) (lf 981868290106933272) (lf 3959660571) (lf 3959660571)) (node (lf 8120639529) (lf 8855419040162426601526) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206549) (lf 882796790993436705) (lf 134705007206549) (lf 134705007206549)) (node (lf 68727329366077) (lf 15570108438) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270365) (lf 8855419025868775440412) (lf 270365) (lf 270365)) (node (lf 8523341879) (lf 9298122895628379537484) (lf 8523341879) (lf 8523341879)) (node (lf 8389369947) (lf 1157552660871446598) (lf 8389369947) (lf 8389369947)) (node (lf 3522875) (lf 9076689890457726533674) (lf 3522875) (lf 3522875))) (node (node (lf 475179) (lf 837761898123837480) (lf 475179) (lf 475179)) (node (lf 57729259987013) (lf 1157516372826439688) (lf 57729259987013) (lf 57729259987013)) (node (lf 65978214719528) (lf 7453286321284087955464) (lf 65978214719528) (lf 65978214719528)) (node (lf 7600743184681767469072) (lf 9224444002425929318470) (lf 7600743184681767469072) (lf 7600743184681767469072)))))) (node (node (node (node (node (lf 11208302727) (lf 9297843639466133225488) (lf 130855440597066) (lf 11208302727)) (node (lf 102266259726474) (lf 900812292907139112) (lf 102266259726474) (lf 102266259726474)) (node (lf 57729259970569) (lf 1157552656710696968) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 9002812823478508863496) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 97316510998665) (lf 7895909108658213191704) (lf 97316510998665) (lf 97316510998665)) (node (lf 3959873587) (lf 9150666020136072118318) (lf 3959873587) (lf 3959873587)) (node (lf 8117504253868195217548) (lf 1157518572655034388) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 65978550091828) (lf 1098986069003108366) (lf 65978550091828) (lf 65978550091828))) (node (node (lf 50031738740763) (lf 6420178592157042720796) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622839) (lf 9298276005921082507318) (lf 16711622839) (lf 16711622839)) (node (lf 1098997070629994644) (lf 1157536166049300518) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 139104664527037) (lf 16778215446) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1319065) (lf 1116978477951549468) (lf 1319065) (lf 1319065)) (node (lf 12819325103) (lf 1080976069211586636) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 1157560357452955718) (lf 8389369933) (lf 8389369933)) (node (lf 3506497) (lf 9224281857446180896810) (lf 3506497) (lf 3506497)))) (node (node (node (lf 92919001325703) (lf 6420178585559972954128) (lf 137454792163436) (lf 92919001325703)) (node (lf 15906349197) (lf 1080956278002286632) (lf 15906349197) (lf 15906349197)) (node (lf 128107668906181) (lf 1157515273583230988) (lf 128107668906181) (lf 128107668906181)) (node (lf 16980484301) (lf 9395355660) (lf 16980484301) (lf 16980484301))) (node (node (lf 5704687637) (lf 9297870665461944008728) (lf 5704687637) (lf 5704687637)) (node (lf 93091568025198314593222676) (lf 9298059832039456702516) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912858300615) (lf 108856349040662) (lf 114912858300615) (lf 114912858300615)) (node (lf 69277286588502) (lf 1044916484389912596) (lf 69277286588502) (lf 69277286588502))) (node (node (lf 981886983952621706) (lf 8043537106642709839900) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 67623924883483) (lf 7896161328929044070458) (lf 67623924883483) (lf 67623924883483)) (node (lf 135254830145734) (lf 909820594022334506) (lf 135254830145734) (lf 135254830145734)) (node (lf 1056889) (lf 129752707727386) (lf 1056889) (lf 1056889))) (node (node (lf 100616656707719) (lf 7896026205547059920926) (lf 100616656707719) (lf 100616656707719)) (node (lf 1564833) (lf 1135020364251758670) (lf 1564833) (lf 1564833)) (node (lf 6376087583) (lf 17248927854) (lf 6376087583) (lf 6376087583)) (node (lf 3359063) (lf 108863597101106) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13624369291) (lf 810727106220032016) (lf 13624369291) (lf 13624369291)) (node (lf 131403519221931) (lf 9297978763947629002798) (lf 131403519221931) (lf 131403519221931)) (node (lf 119860593524939) (lf 1125976880844120076) (lf 119860593524939) (lf 119860593524939)) (node (lf 16040706222) (lf 111060070252556) (lf 16040706222) (lf 16040706222))) (node (node (lf 3691192343) (lf 810731504266543128) (lf 3691192343) (lf 3691192343)) (node (lf 9002857885867424759956) (lf 981883683269722164) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5436448785) (lf 1157518573057687578) (lf 5436448785) (lf 5436448785)) (node (lf 113643749955258445950812216) (lf 127553281785876) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 121506572181645) (lf 7527091322972686172188) (lf 121506572181645) (lf 121506572181645)) (node (lf 7010609527555859234970) (lf 1135009369135480890) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16711885013) (lf 11946696754) (lf 16711885013) (lf 16711885013)) (node (lf 3424531) (lf 6567806593440074252326) (lf 3424531) (lf 3424531))) (node (node (lf 89464347826477860678582280) (lf 7896161313535881281566) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5100863557) (lf 9298276023513268551766) (lf 5100863557) (lf 5100863557)) (node (lf 778273) (lf 1157560360137310318) (lf 778273) (lf 778273)) (node (lf 3506545) (lf 134152364916786) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13758505101) (lf 927820696531877904) (lf 13758505101) (lf 13758505101)) (node (lf 7583703081) (lf 7822347324439237607470) (lf 7583703081) (lf 7583703081)) (node (lf 100344827939109294114897932) (lf 141300800765966) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9445818464106941382832) (lf 801725399422943246) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 119307280490633) (lf 918817895323631640) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651925158) (lf 9298077847537477845046) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327672045589) (lf 891802890870751265) (lf 64327672045589) (lf 64327672045589)) (node (lf 69277555056698) (lf 1071947978161569814) (lf 69277555056698) (lf 69277555056698))) (node (node (lf 52231030431767) (lf 7896125283639350624284) (lf 52231030431767) (lf 52231030431767)) (node (lf 12685058205) (lf 9298140907827865796680) (lf 12685058205) (lf 12685058205)) (node (lf 138003542139035) (lf 1157552660737228868) (lf 138003542139035) (lf 138003542139035)) (node (lf 3375401) (lf 137450094542886) (lf 3375401) (lf 3375401))) (node (node (lf 128105521160329) (lf 9150368779262130241576) (lf 128105521160329) (lf 128105521160329)) (node (lf 118211393167559) (lf 141302814277665) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105561) (lf 9126985736) (lf 2105561) (lf 2105561)) (node (lf 3383707) (lf 137452107808836) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1122313) (lf 6420169578360718196752) (lf 9003056054142271029322) (lf 1122313)) (node (lf 12684976293) (lf 8855364989270316662824) (lf 12684976293) (lf 12684976293)) (node (lf 99135754527527676485877768) (lf 1157559253780561928) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 131957033337000) (lf 111059801817096) (lf 131957033337000) (lf 131957033337000))) (node (node (lf 936845490254913676) (lf 702645113209454616) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12550856883) (lf 1135002772065714222) (lf 12550856883) (lf 12550856883)) (node (lf 8707854109071898083468) (lf 10805739540) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16712114357) (lf 15570108430) (lf 16712114357) (lf 16712114357))) (node (node (lf 120407194837147) (lf 7526983236581629083676) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416524441) (lf 8043681238323460374586) (lf 12416524441) (lf 12416524441)) (node (lf 65427317907479) (lf 1157552658723962918) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445872510601273245884) (lf 90170288537626) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 327717) (lf 7895963155152276619294) (lf 327717) (lf 327717)) (node (lf 12819226783) (lf 8855401038958056620110) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 17248632906) (lf 14832853197) (lf 14832853197)) (node (lf 3424585) (lf 134151828045866) (lf 3424585) (lf 3424585)))) (node (node (node (lf 110511187435657) (lf 7526983229984559317008) (lf 135256305746036) (lf 110511187435657)) (node (lf 1062952877965000844) (lf 7600869301964008489006) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 8560262142083443769540) (lf 1157522970164740108) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 69826572574767) (lf 90169349013516) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801187861) (lf 8855193843688383250456) (lf 46732801187861) (lf 46732801187861)) (node (lf 103915996995733) (lf 8043699249423435006004) (lf 103915996995733) (lf 103915996995733)) (node (lf 131405532717255) (lf 1056790) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130775) (lf 91269397528596) (lf 16712130775) (lf 16712130775))) (node (node (lf 51129237069837) (lf 783712105525526556) (lf 51129237069837) (lf 51129237069837)) (node (lf 103916399648939) (lf 8043744288718243676218) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973401625) (lf 11409563690) (lf 5973401625) (lf 5973401625)) (node (lf 2105585) (lf 137449289236506) (lf 2105585) (lf 2105585))) (node (node (lf 95668787273862) (lf 8043618172535514284062) (lf 95668787273862) (lf 95668787273862)) (node (lf 1548449) (lf 9298140914424935563348) (lf 1548449) (lf 1548449)) (node (lf 6375989279) (lf 17249026170) (lf 6375989279) (lf 6375989279)) (node (lf 3539291) (lf 9076689894855773044786) (lf 3539291) (lf 3539291)))) (node (node (node (lf 42333143965709) (lf 819734305474789392) (lf 42333143965709) (lf 42333143965709)) (node (lf 131404458746027) (lf 8855274920576303972398) (lf 131404458746027) (lf 131404458746027)) (node (lf 1679437) (lf 2214772750) (lf 1679437) (lf 1679437)) (node (lf 111225898279995991999184976) (lf 135249326424076) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 47832447000599) (lf 7527109335172172431384) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 7822257256844736544822) (lf 30239992635415) (lf 30239992635415)) (node (lf 14027448525) (lf 891797393312587802) (lf 14027448525) (lf 14027448525)) (node (lf 136905641238745) (lf 135249863294996) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 8117414157133615939732) (lf 819740902544556060) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9224218816401005428890) (lf 918844283602698312) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16711884953) (lf 1157555958064201778) (lf 16711884953) (lf 16711884953)) (node (lf 3473689) (lf 8781451911086266007590) (lf 3473689) (lf 3473689))) (node (node (lf 92919941079177) (lf 9298122870339612098590) (lf 92919941079177) (lf 92919941079177)) (node (lf 116561924391109) (lf 9298239996915272777818) (lf 116561924391109) (lf 116561924391109)) (node (lf 663585) (lf 1126035157578367094) (lf 663585) (lf 663585)) (node (lf 3424633) (lf 9224416969833048768562) (lf 3424633) (lf 3424633)))) (node (node (node (lf 43432789811215) (lf 1080943083862753296) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879702673) (lf 9150512897748741242926) (lf 11879702673) (lf 11879702673)) (node (lf 121509793849541) (lf 130849265950734) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007219) (lf 801734195516096526) (lf 2007219) (lf 2007219))) (node (node (lf 972878685320454292) (lf 9150539907251877609496) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1107989974220161190) (lf 9150512902146787754038) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12544308438262711230484) (lf 17248321572) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16846119099) (lf 11945787414) (lf 16846119099) (lf 16846119099))) (node (node (lf 104464343359642) (lf 927827293601644572) (lf 104464343359642) (lf 104464343359642)) (node (lf 1564735) (lf 1117002667207360584) (lf 1564735) (lf 1564735)) (node (lf 138003407790235) (lf 1157560357318737988) (lf 138003407790235) (lf 138003407790235)) (node (lf 3522857) (lf 8781451913285289263146) (lf 3522857) (lf 3522857))) (node (node (lf 8560118005452542083208) (lf 7600878305864728363048) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 117661570236615) (lf 141304022384673) (lf 117661570236615) (lf 117661570236615)) (node (lf 9445732885817342951584) (lf 91268592222216) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3506559) (lf 129755660517446) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 40134926082057) (lf 7600761199080276983824) (lf 129757942218856) (lf 40134926082057)) (node (lf 15906349227) (lf 954855488435683368) (lf 15906349227) (lf 15906349227)) (node (lf 128106595147973) (lf 1157562552315494408) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930637) (lf 129751499767816) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 221205) (lf 6862900447727854010392) (lf 221205) (lf 221205)) (node (lf 29140480991253) (lf 7896026217641687826484) (lf 29140480991253) (lf 29140480991253)) (node (lf 61028197556295) (lf 1157555956050935828) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104933028021) (lf 16509747214) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 102815008776331) (lf 8043492070646436053020) (lf 102815008776331) (lf 102815008776331)) (node (lf 67624059232299) (lf 8043699252721969889338) (lf 67624059232299) (lf 67624059232299)) (node (lf 103367511432038939215052822) (lf 1157559255793827878) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69826975227999) (lf 7305712378589747757082) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12080971941) (lf 6862999530218191224862) (lf 12080971941) (lf 12080971941)) (node (lf 499745) (lf 8855419053356566134862) (lf 499745) (lf 499745)) (node (lf 16980353237) (lf 1157555959674814538) (lf 16980353237) (lf 16980353237)) (node (lf 3391821) (lf 9003056036550084984874) (lf 3391821) (lf 3391821)))) (node (node (node (lf 900803498022609030) (lf 8855148803294062952464) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26941189349391) (lf 810743598894448686) (lf 26941189349391) (lf 26941189349391)) (node (lf 1663051) (lf 9395511308) (lf 1663051) (lf 1663051)) (node (lf 69276749652014) (lf 97865930522636) (lf 69276749652014) (lf 69276749652014))) (node (node (lf 117110136348821) (lf 7600842268271616311320) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973625493) (lf 927840487741177908) (lf 101716973625493) (lf 101716973625493)) (node (lf 999913480378728646) (lf 141303082745878) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 136356019486902) (lf 8560090972305744085012) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 85837127663781805736280084) (lf 7527082315773431414812) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015911276715) (lf 8855419042361449857082) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901705) (lf 1157559256062263338) (lf 8120901705) (lf 8120901705)) (node (lf 3514795) (lf 107763145932836) (lf 3514795) (lf 3514795))) (node (node (lf 22542605918217) (lf 8043681222930297585694) (lf 22542605918217) (lf 22542605918217)) (node (lf 2105529) (lf 1117009264277127252) (lf 2105529) (lf 2105529)) (node (lf 14967070879) (lf 1157560359734657128) (lf 14967070879) (lf 14967070879)) (node (lf 3473761) (lf 8707773027779420438578) (lf 3473761) (lf 3473761)))) (node (node (node (lf 5100503053) (lf 7600959357463881646096) (lf 5100503053) (lf 5100503053)) (node (lf 1071953480082866342) (lf 7600959373956556062766) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 59929625469003) (lf 141298384551950) (lf 59929625469003) (lf 59929625469003)) (node (lf 111225898279994892218925104) (lf 1044916484389896206) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 47832447049751) (lf 7896107267041817853976) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 7896107283534492270646) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14027432137) (lf 17248239642) (lf 14027432137) (lf 14027432137)) (node (lf 9445854497302006923448) (lf 747682203089190934) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 17044242358287) (lf 8043618171436002656284) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389107771) (lf 7896161336625625464904) (lf 8389107771) (lf 8389107771)) (node (lf 67626341195851) (lf 1125997774183022642) (lf 67626341195851) (lf 67626341195851)) (node (lf 3391773) (lf 8781541983078813581350) (lf 3391773) (lf 3391773))) (node (node (lf 101716168335497) (lf 9298140884738121613342) (lf 101716168335497) (lf 101716168335497)) (node (lf 14228750533) (lf 1135026961321525338) (lf 14228750533) (lf 14228750533)) (node (lf 1827025) (lf 666607512983814152) (lf 1827025) (lf 1827025)) (node (lf 3375485) (lf 9076897060438632464434) (lf 3375485) (lf 3375485)))) (node (node (node (lf 42884040622095) (lf 6420169582758764707864) (lf 42884040622095) (lf 42884040622095)) (node (lf 1974449) (lf 8855392014166615818286) (lf 1974449) (lf 1974449)) (node (lf 121509793849485) (lf 137447141023758) (lf 121509793849485) (lf 121509793849485)) (node (lf 137455464251570) (lf 909824986230177806) (lf 137455464251570) (lf 137455464251570))) (node (node (lf 2080612379) (lf 9298122867041077215256) (lf 2080612379) (lf 2080612379)) (node (lf 3825639449) (lf 8855401025763917086774) (lf 3825639449) (lf 3825639449)) (node (lf 134704738771093) (lf 765703206922960934) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727732019293) (lf 13288128534) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 122058542678175) (lf 954848891365916700) (lf 122058542678175) (lf 122058542678175)) (node (lf 8523341883) (lf 8043735291414593568844) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029609626) (lf 1157536168196784198) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424567) (lf 8560181056392919564330) (lf 3424567) (lf 3424567))) (node (node (lf 3892690987) (lf 819747499614322728) (lf 3892690987) (lf 3892690987)) (node (lf 1646665) (lf 1157506477221642248) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 9224137723566407106568) (lf 62129453998121) (lf 62129453998121)) (node (lf 6420151563962208682000) (lf 137452242026566) (lf 6420151563962208682000) (lf 6420151563962208682000))))) (node (node (node (node (lf 39585103151113) (lf 8855139796094808195088) (lf 137454523727976) (lf 39585103151113)) (node (lf 15906250893) (lf 9150566937645734903848) (lf 15906250893) (lf 15906250893)) (node (lf 128107668906183) (lf 693631310643806220) (lf 128107668906183) (lf 128107668906183)) (node (lf 8322392140) (lf 137448081276936) (lf 8322392140) (lf 8322392140))) (node (node (lf 417819) (lf 7895918115857467949080) (lf 417819) (lf 417819)) (node (lf 64324987297813) (lf 7527172400960118521908) (lf 64324987297813) (lf 64324987297813)) (node (lf 61029271330887) (lf 88521021014038) (lf 61029271330887) (lf 61029271330887)) (node (lf 69827109511255) (lf 882786895388655636) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 837756402579759242) (lf 6420223628153316507676) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 67624193450027) (lf 8043708259921224646714) (lf 67624193450027) (lf 67624193450027)) (node (lf 122060287959238) (lf 1157522972178006058) (lf 122060287959238) (lf 122060287959238)) (node (lf 115457138711701987074490430) (lf 107762474844186) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 3624206375) (lf 8043591150937750011934) (lf 3624206375) (lf 3624206375)) (node (lf 96718788214909369626001440) (lf 9150666037728258162766) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353181) (lf 1157562556744679498) (lf 16980353181) (lf 16980353181)) (node (lf 3457359) (lf 7305793456577180106802) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10403029131) (lf 8855193839290336739344) (lf 10403029131) (lf 10403029131)) (node (lf 34637770743823) (lf 7822239238048180518958) (lf 34637770743823) (lf 34637770743823)) (node (lf 6040436811) (lf 1157554856002420748) (lf 6040436811) (lf 6040436811)) (node (lf 16108085454) (lf 9076599801972504543244) (lf 16108085454) (lf 16108085454))) (node (node (lf 116560313385109) (lf 7822230218754297856024) (lf 116560313385109) (lf 116560313385109)) (node (lf 134702859460757) (lf 8043744285419708792884) (lf 134702859460757) (lf 134702859460757)) (node (lf 7583965263) (lf 137447141023766) (lf 7583965263) (lf 7583965263)) (node (lf 66528440295481) (lf 108861583835156) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 103914386186389) (lf 9297969746852769595420) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001528610971) (lf 9298239979323086733370) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384969) (lf 882803388063301665) (lf 14564384969) (lf 14564384969)) (node (lf 3440913) (lf 130852890460196) (lf 3440913) (lf 3440913))) (node (node (lf 26940786647049) (lf 8043699237328807100446) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445588753034933305504) (lf 9298140915524447191126) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1004422578034032798) (lf 1157560360003092588) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3408241) (lf 9224281861844227407922) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10537246859) (lf 9298059812248247402512) (lf 10537246859) (lf 10537246859)) (node (lf 3288719401) (lf 900815591442022446) (lf 3288719401) (lf 3288719401)) (node (lf 59928551661581) (lf 107762944606222) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192074417) (lf 108856348950542) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84628054252200188107210772) (lf 7822338305145354944536) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 135802102669479) (lf 900819989488533558) (lf 135802102669479) (lf 135802102669479)) (node (lf 14027399313) (lf 1157559254988521498) (lf 14027399313) (lf 14027399313)) (node (lf 69827377979451) (lf 765703198936973334) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52228882915343) (lf 7896107269240841109532) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107381) (lf 8855401035659521736776) (lf 12685107381) (lf 12685107381)) (node (lf 12765696389844770185242) (lf 13153894433) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3522845) (lf 129753513033766) (lf 3522845) (lf 3522845))) (node (node (lf 128104984289445) (lf 1134993975972691998) (lf 128104984289445) (lf 128104984289445)) (node (lf 47284235075655) (lf 1135043453995942008) (lf 47284235075655) (lf 47284235075655)) (node (lf 1810641) (lf 1098953083653832712) (lf 1810641) (lf 1810641)) (node (lf 3473789) (lf 129755526299716) (lf 3473789) (lf 3473789)))) (node (node (node (lf 44531361882121) (lf 7379400274593406222360) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 9150548926545760272430) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 1157515274120101908) (lf 130306960629957) (lf 130306960629957)) (node (lf 66528305913909) (lf 1071954575231434766) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6107144219) (lf 1080947481909264408) (lf 6107144219) (lf 6107144219)) (node (lf 8120639513) (lf 9298140897932261146678) (lf 8120639513) (lf 8120639513)) (node (lf 134704470204565) (lf 1157532867514368038) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852675792889672658419772) (lf 15838576662) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270361) (lf 9150566931048665137180) (lf 270361) (lf 270361)) (node (lf 4228243487) (lf 963882478899740748) (lf 4228243487) (lf 4228243487)) (node (lf 6241869853) (lf 1157554859894734918) (lf 6241869853) (lf 6241869853)) (node (lf 3375425) (lf 9224263843047671382058) (lf 3375425) (lf 3375425))) (node (node (lf 3892690987) (lf 7527172394363048755240) (lf 3892690987) (lf 3892690987)) (node (lf 40136939708425) (lf 1157532865501102088) (lf 40136939708425) (lf 40136939708425)) (node (lf 61579698176040) (lf 97865662087176) (lf 61579698176040) (lf 61579698176040)) (node (lf 7822104113566684741648) (lf 9076897071433748742214) (lf 7822104113566684741648) (lf 7822104113566684741648)))))) (node (node (node (node (node (lf 13355786375) (lf 684626316653428752) (lf 134153975529546) (lf 13355786375)) (node (lf 11879669925) (lf 8855355982071061905448) (lf 11879669925) (lf 11879669925)) (node (lf 57729796874249) (lf 1157554855733985288) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835670185) (lf 9224173752363426136072) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 114908697043081) (lf 8043483061248158040088) (lf 114908697043081) (lf 114908697043081)) (node (lf 102816619602099) (lf 1080959576537169966) (lf 102816619602099) (lf 102816619602099)) (node (lf 8707800064226900869260) (lf 1157522970701611028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68177573347380) (lf 1107993268392067086) (lf 68177573347380) (lf 68177573347380))) (node (node (lf 6107389979) (lf 6641539521041959993372) (lf 6107389979) (lf 6107389979)) (node (lf 12416622761) (lf 1116992771602710582) (lf 12416622761) (lf 12416622761)) (node (lf 1098999269653250196) (lf 11140382753) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445872513900345131196) (lf 1099005860212703254) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1319057) (lf 1134992876461064220) (lf 1319057) (lf 1319057)) (node (lf 12819325087) (lf 1117004866230616140) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 1126008766681628705) (lf 6241755165) (lf 6241755165)) (node (lf 3522881) (lf 127554758180906) (lf 3522881) (lf 3522881)))) (node (node (node (lf 110511187370119) (lf 6641539514444890226704) (lf 134156391448686) (lf 110511187370119)) (node (lf 846773498378748044) (lf 9298275998224501112872) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 119310502109321) (lf 1157516373094875148) (lf 119310502109321) (lf 119310502109321)) (node (lf 138554573168844) (lf 81373255860236) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 29139004497941) (lf 711652312464211992) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740197) (lf 900818889976905780) (lf 101716973740197) (lf 101716973740197)) (node (lf 131405666967755) (lf 141300532297750) (lf 131405666967755) (lf 131405666967755)) (node (lf 69277286588470) (lf 84672327663636) (lf 69277286588470) (lf 69277286588470))) (node (node (lf 1286173) (lf 756690507761254428) (lf 1286173) (lf 1286173)) (node (lf 94902964506261946789871642) (lf 8043735281518988918842) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1777753) (lf 1157536166317735978) (lf 1777753) (lf 1777753)) (node (lf 1056881) (lf 130852219371546) (lf 1056881) (lf 1056881))) (node (node (lf 100617059360903) (lf 8043600158137004769310) (lf 100617059360903) (lf 100617059360903)) (node (lf 2105535) (lf 8043744303011894837332) (lf 2105535) (lf 2105535)) (node (lf 8523604055) (lf 16375513121) (lf 8523604055) (lf 8523604055)) (node (lf 3424599) (lf 8560181060790966075442) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13624500363) (lf 7379517363785671557136) (lf 13624500363) (lf 13624500363)) (node (lf 131403519221927) (lf 819750798149206062) (lf 131403519221927) (lf 131403519221927)) (node (lf 113263389532298) (lf 1125988426924900364) (lf 113263389532298) (lf 113263389532298)) (node (lf 1974385) (lf 127552744914956) (lf 1974385) (lf 1974385))) (node (node (lf 5838675991) (lf 7527091320773662916632) (lf 5838675991) (lf 5838675991)) (node (lf 9002857885867424645268) (lf 1080962875072053300) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7583965257) (lf 1157522971104264218) (lf 7583965257) (lf 7583965257)) (node (lf 113643749955258445145505848) (lf 129752305074196) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121508719730837) (lf 7822239228152575868956) (lf 121508719730837) (lf 121508719730837)) (node (lf 9224227824150620029098) (lf 8855355999663247949896) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564368537) (lf 17248436274) (lf 14564368537) (lf 14564368537)) (node (lf 3375385) (lf 93469628776486) (lf 3375385) (lf 3375385))) (node (node (lf 89464347826477860678565896) (lf 8043735266125826129950) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5637734469) (lf 1117010363788755030) (lf 5637734469) (lf 5637734469)) (node (lf 761945) (lf 1157562559160598638) (lf 761945) (lf 761945)) (node (lf 3539313) (lf 135251876560946) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13758603405) (lf 7896161305839299887120) (lf 13758603405) (lf 13758603405)) (node (lf 7583703057) (lf 7896134300734210031662) (lf 7583703057) (lf 7583703057)) (node (lf 114912724082885) (lf 2105358) (lf 114912724082885) (lf 114912724082885)) (node (lf 9445818463007429755056) (lf 10334978062) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 119309428007061) (lf 927825094578389016) (lf 119309428007061) (lf 119309428007061)) (node (lf 1107989974287311026) (lf 918834387998048310) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 64327135043605) (lf 1157536165915082788) (lf 64327135043605) (lf 64327135043605)) (node (lf 68177976049722) (lf 11408850966) (lf 68177976049722) (lf 68177976049722))) (node (node (lf 86441664369572614550798358) (lf 8043699236229295472668) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548445) (lf 981894678385999944) (lf 1548445) (lf 1548445)) (node (lf 138003676356811) (lf 1157554859760517188) (lf 138003676356811) (lf 138003676356811)) (node (lf 3424553) (lf 7453286339975785627690) (lf 3424553) (lf 3424553))) (node (node (lf 6789194545579406164104) (lf 783718702595293224) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 113812943986823) (lf 141303082745889) (lf 113812943986823) (lf 113812943986823)) (node (lf 1777825) (lf 84671522357256) (lf 1777825) (lf 1777825)) (node (lf 3408255) (lf 111063962566726) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 22541666230281) (lf 6862891436130552741904) (lf 9224416983027188301898) (lf 22541666230281)) (node (lf 11476967565) (lf 9150512894450206359592) (lf 11476967565) (lf 11476967565)) (node (lf 99135754527527676485861384) (lf 1107974028146950152) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136355079848104) (lf 9002920909869565952008) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 936845490254913672) (lf 6198817661073102192664) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 102266796671155) (lf 7379517383576880857140) (lf 102266796671155) (lf 102266796671155)) (node (lf 1695823) (lf 17248190484) (lf 1695823) (lf 1695823)) (node (lf 16980549845) (lf 15838576654) (lf 16980549845) (lf 16980549845))) (node (node (lf 102814874558603) (lf 7600770212876601507868) (lf 102814874558603) (lf 102814874558603)) (node (lf 16711622825) (lf 9298059835337991585850) (lf 16711622825) (lf 16711622825)) (node (lf 65426780905495) (lf 1062940778772611105) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827243729007) (lf 6567788572444494970906) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 3489988645) (lf 8043537107742221467678) (lf 3489988645) (lf 3489988645)) (node (lf 860289795624386718) (lf 9150548944137946316878) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 16980353243) (lf 1157552661139882058) (lf 16980353243) (lf 16980353243)) (node (lf 3457353) (lf 135251339690026) (lf 3457353) (lf 3457353)))) (node (node (node (lf 110512261177481) (lf 7822131135164449013776) (lf 137455463252086) (lf 110512261177481)) (node (lf 1062952877562298508) (lf 7822230230848925761582) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 7969930299079227113608) (lf 1157532865769537548) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129856700463) (lf 91268860657676) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 99516339658901) (lf 756688308737998872) (lf 99516339658901) (lf 99516339658901)) (node (lf 99517816152213) (lf 9298077846437966217268) (lf 99517816152213) (lf 99517816152213)) (node (lf 131406606491851) (lf 2105366) (lf 131406606491851) (lf 131406606491851)) (node (lf 16712130743) (lf 93468420816916) (lf 16712130743) (lf 16712130743))) (node (node (lf 51131384569877) (lf 6715425576528734748700) (lf 51131384569877) (lf 51131384569877)) (node (lf 103916399648923) (lf 9150548933142830039098) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973385289) (lf 17248370730) (lf 5973385289) (lf 5973385289)) (node (lf 3416479) (lf 91270471270436) (lf 3416479) (lf 3416479))) (node (node (lf 100066833784966) (lf 9297996769550045495326) (lf 100066833784966) (lf 100066833784966)) (node (lf 2105533) (lf 981901275455766612) (lf 2105533) (lf 2105533)) (node (lf 8523603999) (lf 1157554862176436328) (lf 8523603999) (lf 8523603999)) (node (lf 3375457) (lf 9224263847445717893170) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1879179277) (lf 8043618164838932889616) (lf 1879179277) (lf 1879179277)) (node (lf 131404458746023) (lf 9150422825756193669166) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928820162635) (lf 17247158286) (lf 59928820162635) (lf 59928820162635)) (node (lf 111225898279995991999184944) (lf 81365337014286) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 3691241495) (lf 7822257240352062128152) (lf 3691241495) (lf 3691241495)) (node (lf 65424633258023) (lf 8043618185729653817398) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027448521) (lf 909815645750247450) (lf 14027448521) (lf 14027448521)) (node (lf 136905641238713) (lf 137448886583316) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8117414157133615939724) (lf 7379535384781250838556) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224227823600260169882) (lf 8855365006862502707272) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1794139) (lf 1157559256599134258) (lf 1794139) (lf 1794139)) (node (lf 3490073) (lf 107763280150566) (lf 3490073) (lf 3490073))) (node (node (lf 128104447402149) (lf 963857190132301854) (lf 128104447402149) (lf 128104447402149)) (node (lf 116561924391109) (lf 1080983765792981082) (lf 116561924391109) (lf 116561924391109)) (node (lf 106390194915959185433296928) (lf 1157562559697469558) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3449251) (lf 8781713126461723738162) (lf 3449251) (lf 3449251)))) (node (node (node (lf 43433863553039) (lf 1116971880881782800) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686383) (lf 9298086850338686091310) (lf 16174686383) (lf 16174686383)) (node (lf 130305886871749) (lf 141303216979982) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056439) (lf 11408850958) (lf 2056439) (lf 2056439))) (node (node (lf 972878685320454280) (lf 9298113859841822457880) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 3825655861) (lf 927841587252805686) (lf 3825655861) (lf 3825655861)) (node (lf 102762974726248130400518164) (lf 1157552658589745188) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 138555311210682) (lf 1044932977064558614) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 122056529404058) (lf 7896161312436369653788) (lf 122056529404058) (lf 122056529404058)) (node (lf 4228341815) (lf 1135017065716875336) (lf 4228341815) (lf 4228341815)) (node (lf 1126021967399051466) (lf 1126007667169984545) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3391797) (lf 9224173771055123808298) (lf 3391797) (lf 3391797))) (node (node (lf 8560118009301034123400) (lf 7896026211044618059816) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 113263121064070) (lf 137449759055994) (lf 113263121064070) (lf 113263121064070)) (node (lf 1908841) (lf 6567806576947399835656) (lf 1908841) (lf 1908841)) (node (lf 3539327) (lf 130855172161606) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 21991843299337) (lf 7822122127965194256400) (lf 130857453863016) (lf 21991843299337)) (node (lf 15906201741) (lf 8855401018067335692328) (lf 15906201741) (lf 15906201741)) (node (lf 110514274869385) (lf 141296639524876) (lf 110514274869385) (lf 110514274869385)) (node (lf 68177238007884) (lf 130851011411976) (lf 68177238007884) (lf 68177238007884))) (node (node (lf 417813) (lf 7379409281792660979736) (lf 417813) (lf 417813)) (node (lf 64324987412517) (lf 819754096684089396) (lf 64324987412517) (lf 64324987412517)) (node (lf 43435743043599) (lf 1157559254585868308) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905641074869) (lf 16778215438) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120407194820747) (lf 8855148809891132719132) (lf 120407194820747) (lf 120407194820747)) (node (lf 34638576115755) (lf 9298077849736501100602) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804250415303) (lf 1157560355305472038) (lf 135804250415303) (lf 135804250415303)) (node (lf 115457138711704186634747966) (lf 97866870046746) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1368103) (lf 7527082316872943042590) (lf 1368103) (lf 1368103)) (node (lf 466993) (lf 9150566958536455831630) (lf 466993) (lf 466993)) (node (lf 14832803997) (lf 1157559258209747018) (lf 14832803997) (lf 14832803997)) (node (lf 3457357) (lf 9224416965435002257450) (lf 3457357) (lf 3457357)))) (node (node (node (lf 900812294115631238) (lf 9150296708473952649232) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 61026184060971) (lf 6863008546213539004462) (lf 61026184060971) (lf 61026184060971)) (node (lf 50033081294923) (lf 10805673996) (lf 50033081294923) (lf 50033081294923)) (node (lf 61580100878382) (lf 8560090967907697573900) (lf 61580100878382) (lf 61580100878382))) (node (node (lf 98966516727957) (lf 6715425574329711493144) (lf 98966516727957) (lf 98966516727957)) (node (lf 134702591025317) (lf 7896161325630509187124) (lf 134702591025317) (lf 134702591025317)) (node (lf 1071978771065200842) (lf 141303216979990) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2039929) (lf 107762072190996) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280076) (lf 7822230220953321111580) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 105015911276699) (lf 9150566947541339553850) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973286937) (lf 1157560355573907498) (lf 5973286937) (lf 5973286937)) (node (lf 3547567) (lf 108862657576996) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241189) (lf 9150485867354883948574) (lf 57727112241189) (lf 57727112241189)) (node (lf 1450145) (lf 1135023662786642004) (lf 1450145) (lf 1450145)) (node (lf 14967038159) (lf 1157562558757945448) (lf 14967038159) (lf 14967038159)) (node (lf 3490145) (lf 8781560004074392862770) (lf 3490145) (lf 3490145)))) (node (node (node (lf 86321394720907) (lf 7822320286348798918672) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176731410602) (lf 7822320302841473335342) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 59928551710733) (lf 141298653020174) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507192107241) (lf 1107966880112607246) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 387339256781275159) (lf 8043681219631762702360) (lf 387339256781275159) (lf 387339256781275159)) (node (lf 93696104730989123407855638) (lf 8855337975369133785142) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16174948557) (lf 1157552657918656538) (lf 16174948557) (lf 16174948557)) (node (lf 9445854496202495295672) (lf 10334978070) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 34636696870935) (lf 9297996768450533867548) (lf 34636696870935) (lf 34636696870935)) (node (lf 4094074909) (lf 8855392028460266979400) (lf 4094074909) (lf 4094074909)) (node (lf 67626341195803) (lf 1157562555134066738) (lf 67626341195803) (lf 67626341195803)) (node (lf 3440925) (lf 111061815083046) (lf 3440925) (lf 3440925))) (node (node (lf 128105521160359) (lf 981871588641816606) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630279) (lf 9298276037806919712880) (lf 1630279) (lf 1630279)) (node (lf 2105567) (lf 801715503818194952) (lf 2105567) (lf 2105567)) (node (lf 3391869) (lf 108864805060676) (lf 3391869) (lf 3391869)))) (node (node (node (lf 42884040736783) (lf 6641530511643681980440) (lf 42884040736783) (lf 42884040736783)) (node (lf 11879653521) (lf 9150539919346505515054) (lf 11879653521) (lf 11879653521)) (node (lf 130305886871693) (lf 141304022384654) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007157) (lf 11945787406) (lf 2007157) (lf 2007157))) (node (node (lf 32437673631771) (lf 963853891597418520) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639541) (lf 9150548930943806783542) (lf 8120639541) (lf 8120639541)) (node (lf 134705007206597) (lf 1157518573862993958) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727732019261) (lf 13556596758) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1318945) (lf 9298122869240100470812) (lf 1318945) (lf 1318945)) (node (lf 4228309039) (lf 9298113888429124780108) (lf 4228309039) (lf 4228309039)) (node (lf 6241869909) (lf 17248600134) (lf 6241869909) (lf 6241869909)) (node (lf 3359035) (lf 8781541985277836836906) (lf 3359035) (lf 3359035))) (node (node (lf 3892690987) (lf 8043618178033072422952) (lf 3892690987) (lf 3892690987)) (node (lf 44535120453701) (lf 141296371154952) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500509225) (lf 7231925392399170682888) (lf 66527500509225) (lf 66527500509225)) (node (lf 6862873421732043227152) (lf 9224416980828165046342) (lf 6862873421732043227152) (lf 6862873421732043227152))))) (node (node (node (node (lf 84122371432583) (lf 9150287701274697891856) (lf 130857722298476) (lf 84122371432583)) (node (lf 12684927117) (lf 9298140890235679752232) (lf 12684927117) (lf 12684927117)) (node (lf 128106595147913) (lf 725164211797442572) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091597) (lf 9076897037348888281096) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1234013787435221012) (lf 8043492068447412797464) (lf 1234013787435221012) (lf 1234013787435221012)) (node (lf 93089501971846011145191444) (lf 7822320306140008218676) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 61028197523471) (lf 141298384551958) (lf 61028197523471) (lf 61028197523471)) (node (lf 69827109511223) (lf 891794094777614356) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 981871590655615114) (lf 7379454319987958022172) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 32439015923739) (lf 8855364999165921312826) (lf 32439015923739) (lf 32439015923739)) (node (lf 135254830153943) (lf 882798996258062378) (lf 135254830153943) (lf 135254830153943)) (node (lf 2105473) (lf 108861986488346) (lf 2105473) (lf 2105473))) (node (node (lf 3624255527) (lf 810734802801426462) (lf 3624255527) (lf 3624255527)) (node (lf 1564861) (lf 9298239990318203011150) (lf 1564861) (lf 1564861)) (node (lf 6376087639) (lf 15570108449) (lf 6376087639) (lf 6376087639)) (node (lf 3391829) (lf 107764085456946) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11476770955) (lf 756683910691487760) (lf 11476770955) (lf 11476770955)) (node (lf 61026049810447) (lf 7896026214343152943150) (lf 61026049810447) (lf 61026049810447)) (node (lf 120410416455883) (lf 1071933684510367756) (lf 120410416455883) (lf 120410416455883)) (node (lf 16108085422) (lf 9224173754562449391628) (lf 16108085422) (lf 16108085422))) (node (node (lf 116560313417877) (lf 7896017195049270280216) (lf 116560313417877) (lf 116560313417877)) (node (lf 134702322458773) (lf 9298122882434240004148) (lf 134702322458773) (lf 134702322458773)) (node (lf 5436465169) (lf 141304022384662) (lf 5436465169) (lf 5436465169)) (node (lf 66528306077785) (lf 8560181044298291658772) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 121506572230805) (lf 810733703289798684) (lf 121506572230805) (lf 121506572230805)) (node (lf 102816351084699) (lf 1080966173606936634) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885015) (lf 1157532868319674418) (lf 16711885015) (lf 16711885015)) (node (lf 3457297) (lf 134151425392676) (lf 3457297) (lf 3457297))) (node (node (lf 31338833158153) (lf 9298077834343338311710) (lf 31338833158153) (lf 31338833158153)) (node (lf 1613893) (lf 981902374967394390) (lf 1613893) (lf 1613893)) (node (lf 778333) (lf 1126029657402867745) (lf 778333) (lf 778333)) (node (lf 3441009) (lf 127555295051826) (lf 3441009) (lf 3441009)))) (node (node (node (lf 112710479093899) (lf 900799098767605776) (lf 112710479093899) (lf 112710479093899)) (node (lf 3288719377) (lf 7600977388355065577518) (lf 3288719377) (lf 3288719377)) (node (lf 100344827939109294114947140) (lf 141300398063630) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057856689) (lf 180238) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 84628054252200188107210760) (lf 7896125281440327368728) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 105015642841255) (lf 7822338321638029361206) (lf 105015642841255) (lf 105015642841255)) (node (lf 16174948497) (lf 1157560354500165658) (lf 16174948497) (lf 16174948497)) (node (lf 68727731871803) (lf 801731996492808214) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 52231030431771) (lf 9298059818845317169180) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548475) (lf 9150548940839411433544) (lf 1548475) (lf 1548475)) (node (lf 104576584825608357357895706) (lf 13154656324) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3359007) (lf 130853024677926) (lf 3359007) (lf 3359007))) (node (node (lf 101716168319113) (lf 7379481348182792060968) (lf 101716168319113) (lf 101716168319113)) (node (lf 5235081287) (lf 141298653020193) (lf 5235081287) (lf 5235081287)) (node (lf 2105565) (lf 1107960283042791432) (lf 2105565) (lf 2105565)) (node (lf 3506557) (lf 130855037943876) (lf 3506557) (lf 3506557)))) (node (node (node (lf 82209907429036952849072140) (lf 7526974227183351070744) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 32439284441139) (lf 963865986225324078) (lf 32439284441139) (lf 32439284441139)) (node (lf 121509793800333) (lf 747686058761961492) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727329169461) (lf 1107983372787269646) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738724379) (lf 1116976278928293912) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639157) (lf 981884782781349942) (lf 12416639157) (lf 12416639157)) (node (lf 1098999269854716100) (lf 891803990382395425) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 114852675792889672658288700) (lf 15972810774) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270353) (lf 9298140883638609985564) (lf 270353) (lf 270353)) (node (lf 8523341871) (lf 9298140910026889052236) (lf 8523341871) (lf 8523341871)) (node (lf 6241820749) (lf 1071965570347876385) (lf 6241820749) (lf 6241820749)) (node (lf 3408193) (lf 111062083518506) (lf 3408193) (lf 3408193))) (node (node (lf 12550791339) (lf 7600959370658021179432) (lf 12550791339) (lf 12550791339)) (node (lf 57729796874311) (lf 1157533965012746248) (lf 57729796874311) (lf 57729796874311)) (node (lf 65977744687144) (lf 8560090965708674318344) (lf 65977744687144) (lf 65977744687144)) (node (lf 7895891089861657165840) (lf 9224480031222948347974) (lf 7895891089861657165840) (lf 7895891089861657165840)))))))
set_option maxRecDepth 524288 in
private def p36474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc4048514ba292028439687290c4e2b4c309872b160e2c0c38f914b0d921f2c3e687d30e5e1cc439a87d70f7e1d3c8a888cb02fa0384006913d109a454e13384cb0ca945463948b090e3e02c40578af3152e16048a7c3590e05452e17e82f7119602bc54b51498e5a1ca431385df07760ebc8a4914b229b25340338150a2972b4c309872b160e1cb4581872916121c7c2f283bb076a16241ad8703228e1f5c1cb82fb05fa1cbc4fa88cb0f7a03c432a8031098e2b728a4c72b160e1ca458485e50bbe19dc33c850315e5451e1ad85890d921c0c8a2c7cb22871f643eb51418a7244fe07688caa27b17a41dd83b900ca024289dc6790a62160436484ed219a1f2a89cc72b0e5a182a89bc18b19dd44863048db295a71cb4581872b160e17c456e85f313ea17bc309872916121c7c1dc83b515a644dc13e8627224212041e58af30cf2160489481f10312064c54b835905ee0a8438191358ee244b63e787daa2531ca4584872b160e2bcc33c872d160617c456e85f313ea00a40189129217602f489651218e5a2c0c3958b070be22b742f989f50bde1ca458485e90bca177c1da83af09fe10cc216913515e600c40c98679058e02e489090d28ea31cdc3a8513795a61cb4581872b160e17cc4fa83b5215e44d63958b070e522c2454b91338cf636a2569c613226619b43958b070e5a2c0c2f88add0be627d42f485ef0bca10cc01888cb0a720bf4017884d0996099c0bf800d0cee1ca4584871f0bbe0eec1d791350d22140454b80a106b203843a4874b0e5e1cc43b787d70e7a1e0415187030dfa020c1ce85890af6012c18c894d15fe2b4c089814ea26b1cac583853905fa1cb4581817f0cee17cc4fa872916120ed41d7869915e6064c2c082c1014203843a4872f0f3e13b2899c72d0e52189c581872b160e17c456e85f313ea17bc38f85e50bbe175c1dc83b5075e0efc23783cb0d322bcc334866b0cda064c2b781f105822bfc01784170142213428d817f0996429457c4c9999321ae4648513181fe1b7c670512f8b1204e2896cc97075e177c1dd8151129a44ac05188caa25717941dd83b501d944a68918cdd0bae0eec1d38cb902e226ac0aa8c70a24f0cfc1475125845a448e0218002a24304ec62191210e522c24001810f02222b4c57f86df0dde372a890c00718e217a41dd83b9181a023c03d884ca23f0ebc1d3906b069144766c484951b8d446e396863ca23300f4001511787720e9c0048250a22b0a740c851138e5a1ca431351118b2204440a7510f8c061b5a886c2710326079a885c7250a56167c2e743778a561c9417983770d420e7436390d50f0143e626a90f8a213434409c50dd8bae4372883c3a70bae05ca087c10f0005441633882e2a19f173c86784eea203173c8808718a207173c8479101a1861eba87fc76f05491f8e3f187e50fa943f60c1836107060ef286bc3890342436c86b50fb84d208b287cc3cb085d43de2a18502a1c3133c2d990ed21c217b421f90f58a860f52333c72d09b6199a879c66f05cd43c61e58593090943be3968666a1db162c2c683d4a1d71dfc1ce50e98c9218da870c4cf21c217b2873c001008a0fc425a50e5832607c2871c6b500060fa428e50e1882612d286fc3e70005437631f84b8a1b719c417550d98e6e1eea86bc1a105c5435639887cca1a3173c3aa87d90f6142962bb90d08263429409850d18b3e434214fc36f053d434e0c1859b00ce053a868c5290b9e13ae27590cf8f6243363ec879e8f6f1cd43db85cea197174c25a50c987ce002a3ccc7b90f311df617786a3073a423c3be90c38fca1f8a14fc35105de09fc1ce90c3053d431e3ec876ea18b07bc0048430a1871dbc3ec877ea183152436a50bf801210ba85ec6070dad3096452867b1145308e13883630326309461183bca17709c41b18193044d42e60c290970bca0ef285bc481045142d609c90b3854a1d5c858c7cf0ee142be0c990ad86c60b0a855c36304e20ef2074c18501d105b60c0816ca153150c26a90a7879610ca852c75b073a1cd43c24c81849e191263fcc7f19020ef2851c5990e1933d667a8cf7077942860048002a13f0ad484ec1cb0329426e05b80bf0a8e425a642c2af016d320e6418c85077942660c2854b01dd425e0c280eea12b125c7eb509383020e1c0b6508d86b6423238ec7210b4e1c72848c7e50eed423e390871ca11b1c8c2c4839d02721dfc845c7d90ea942263938653210f0e743e087c30f05421620a83eca1071cb43948ba50c5a2e7a840c23b0482315a83fc5e907760ee483ec065011941ee11c81fca0e31cb4395907099bf354404e8cdea0f3125c21e50778e5a1cac30483f507bd41d61fa83fb07a235b2839c72d0e5617d42fb8b00a0e317d42fb8bc0a0df3354836c09d1a8d41ae81f90698ce6351a833c72d0e524182832c47107a9418e20a8608a0c311bc313505f836e063a82ec241033d416e6e284951b0941660558c96a0af115c21d5055859a32ea66dccdb013a3532829c023011d41463518a8aa09f1a845d1504d99ce06dc6c7504b85a60672824c12900a9411e22883c8945b1cac3948a2d14da19ec53750458e5a092c31f5043847607f2820cd31047636c281fc09d19a940f66d2903b8476342a81cc09b195d40de26382650bea194a81ac3b9076a40ce0d081e8a06317a42f283e50859) (ReplayFast.packedGroup 6 0x26ac465852b15ba0034008913d109926ae577872d16061cac583852b15ba17c429a83970e522c2438f83b9075e449489580a1016602c454b894d06b20bdc36489ab0f9608c4397818921fd4496577872b160e1ca4584867b20622a5a5f3c72d0e5614ac3048be6a06302cc8954c3d80961cb4581872b160e14ac56e85f10a6a131c38f82fd0d921f3439889ab02fa1cf44a68063109a099c04149ab80961cb4581872b160e14ac56e85f10a6a1ca4584871f228e26ac30a884d00ca2b9a5f3c6770e5a2c0c3958b070a562b742f88535072e1ca458485e90bbe36bc30a8ae717ce1234025806500ce21344a689ab05f60bdc4fa8a97032644da5f3c72d16061ca458483970e562c1c2958add0be236bc30a8ae70cee2bbc29a85e507760ed427e8be700960194033884d129a26ac17e913e97cf1cb4581872b160e14ac56e85f119220e5c2f285df07760ee41da83af046205444a6913f03121cb4581872b160e14ac56e85f10a6a1c7c17e80a70d922a5c3e881930e6627d43b48265002a071a577c52b07a62bcc2958af915dd2bfe012909695df177c2f483970e522c243968b030a562b745778ae7091a012c24180410e562c1c2f883b9076a0194033884d129a2bfc17d82fd05ee27d44658a97032607c4012800295f31cb4395860895df18541e08d668a570e5c3968b030e522c242958ae70c2a368a327c193058d14ae29589f50c9e00342f283b5227a213400791568a5714ac1cb8da28a57193c00683970e562c1c3948b090bd217942ef83b522b244f44268aef09061234219842f0082012c03385ef129a14ac4d5867b152e4284886452b8e562c1c2958af907d2000a4d5c72916120d6c2c4872d1606132c133817f0e562c1c38f83bb13552bfe3948b0906b616243968b030996099c0bf872b160e1c7c1dd86790a6226ae36487cb0f9a1cbc39887550e7a1ecc09b807f0b9e03cc0ae910713552bbe3948b0922b2193c006872b160e1c7c2f285df07760ed41d783bf07962bcc33c85310b022bbc2f786c90f961cbc3cf84ef014203c446580a922992bbe3948b0907962bcc3958b070cf21cb4581864f001a0e5c2f485e507720ed41d7843103e207bc004819303621a646d986491b86092c8aa822c8c9f0e5c3958b070e5a2c0c3948b090bd217941dc83b50c9e17bc2f989f515de301c21981f10c2a2b9c0c983cb152e1a6433d8c0c95df1cb4581872b160e193c2f989f50bde0e5c3948b090e3e45448a48031005200bc465884d02fa14e42658aff15ce161430a8be70096020c39d873d0e7e1d0439787310e661cd43ca874b0f6a1f14232846301be173c32883bf09322bbc8188af90d6a14346de4be78e5a2c0c3948b090c2a0e5c2ef83bb07720ebc61e804d129a44940a74aff8e5a2c0c3958b070c9e17cc4fa802f109a00c44658029229245441cb85e90bbe2bfc24683cb17cd45060a79129808a000a5f3c72d16061cac58385f313ea0e5c39483b9075e08c489481930d312bfe3968b0309961cac583853902fa012c041873b0e7a1cfc39787310e661d543a587830f6a037c0b2894d15a7017c00141658e522c2438f85d707760e9c2c4835b0b9e04dc1ce816501e605c44d5464f872e1cac583872d16061ca458485e90bca177c1dd83b50c9e1854573915917ce2bfc246804b00ca019c426894d02fe099c2c4835b08121cec3978755026e04e4050914115a545663958b070bca0ed417e914922af425c465515580c2000a5f3c72b160e2bcc2988729161219e43968b030c9e185457383970e3e0ee41d786c90f9a1cc439e8be7180a44f4606884d04ce1a6420482310326182a5f3c72b160e2bcc2988729161219e438f86c90fa21ccc3b487cd0e621cf43968b030c9e185457383970bd2177c1dc83af22a210242468231085206246d981c70d32064c4fa440980960194426817f0811193e1cb872b160e1cb4581872916121c7c6038daf083e454432787bf0e621f348a48be715e619e429886c897cf1cac5838397180e45246d7841f1afa0fd45f3852b07c1452617d82fd13ea00c44654be7872e301c6d7841f08521cb458191510c9e1efc39887cd0e962f9c3958b070e522c2438f85e50bbe1b2436386770cf645242848a9701be02cc465464f8e5a2c0c38f85e90bae195432784bd0c5212e4577515184ca099c4fa802f1099452e2f283b5212d452634d83970bca175c6d7841f1afa148c2878af895ff0e5c3968b030e522c241e58ae70c2a301c2148dae95a703cc1cb872b160e1cb4581872916121c7c2f485e50bbe0eec1d780a10a12053433b894d0d92451c09487cd0c2a1cc4573873d091a019442682670813132c04143978e562c1c39687290bca177c2eb8627072e14ac298853515f22bcc56e83cb09fe19a428f43978e5a1ca43138ad30c261cac5838b090e3e17942ef85d7229202841cb86770cf219ec5798a9709fe02cc05a83bf08de0f2c465894d15ba05f42c4835b08121cbc3aa87d7026a1c04079857115fe1e2e2ac8d8c88131cb458184c70e562c1c17e817d0e3e17942eb87490f161f2c06e84090d8e143c34d851f15f10e5e8a480a115a6184c3958b070e5a2c0c3948b090e3e17a41dd83b9229625340bd858906b6451c381839705f60bf43eb87df13ea232c39787350f7a1d6c32a8139098e132c0258add109a)) (q (ReplayFast.packedGroup 6 0xa8c364876f0fb21f2a57fc72b170e17941da82fd15fe239288fc72b170e1ca45c482a1076a0ebc1619133156143fe89c8130a18f10a41e850b58e5a1cac0ec860a99e70a84649d11307720ebc1184b819a960ed41d380051a220b8c65a8b19859a0592581c7370e850dde33682c682631ca45c483af22260ee4150822902620ddc3958b870e5a2e145c08a090be6324c66b833f16320d5489588e50a7209f464882fb03e608c4025871f0bae0eec1d38cb302ea036c4e08b0306e61b2419390910f91324e3958b870e5a2e145c08a090be6175c1dd83a7192504c63958b870e5a2e145c08a090be6175c1dd83a70262324e0798c92826304c4150911313920ebc1dc82310e562e1c3968b85170228242f982290bae0eec1d38cd702760cfc165c175023904c6150911313920ebc1dc8231000602843958b870e5a2e145c08a090be62f9413282fb00961ca45c4871f0bd20eec67980f3027625ac034835b02620b2c002808e859735241da83a71a1a0b2c171816499e71cac5c3872d170a2e0450485f31a92335c835911f1b6e0c8c58c4c93996605c46348155138130f60078c0486ef1cac5c3872d170a0ddc5c0c2a1222627241dc83b5169b07c40f48b07800a000a1bec15518d10dde50485f3160e3522150c72b170e1cb45c282a1141217cc6d0872b0e5a182c150c1890e562e1c3948b890e5a2e1438f82a1169a14d42f8819315620f4433d835905ee1b243e5872f0ede0a94050912106331cac39485e50bbe140434c42a1987a0c6401888e5005e218c3958b870e522e2433d82a086331cac5c38729171244dc1bb804b03121cac5c38729171217941dd83b50632218c1be896b0b120d6c0c98ab105ee298c05080a719e5298e0bd90b486fb018c1bb431983261cb45c284cb04ce05fc1bb804b03121cac5c3872917121c7c2f283bb076a2ac41ac82f70542239407880a1054a1dbc3b8872f0e621cec3bf875700fe0e7418c912f12d50c663958729077604ec05891070d3227040ad8cdc85431cac5c382f70e522e241ac872d170a099c0bf837703121c7c2ef83bb075e14e464980a1014e25ac0a6803d21fe1cbc3b787d705420c641ce87810e621f34863431984fa1ca45c4871f06fa2704085810d16322e0418c857b0dfd0df61da83a706e60df41bc8b1914c6059408781a305c543fe3958b8705ee1c7c3e590c78d9217bc64ad0c50005324e3958b870a720bdc3948b8906b21cb45c284cb04ce05fc1bb804b03121c7c2eb83bb074e0a943b7872f0e761d243bf807f01ba0e740b0817513810dde0c491130e562e1c3948b890e5a2e142f285df07760ee41da83af06ee17bc2f885f3169a282487f8863227e05fc116819315620d648a6815112d6431c0f780f111ca41140538c950c92324a863c2f7001a00c44728539014e038415290c70e9145363958b8705ee1ca45c483590e5a2e142f98a090be22d3488980a1054a1dbc3978749229a003401888e522a314e4070514d8bde17a42f283b9076a10cc0f783d509fa36ec32490451b8543162f485e507720ed401490c4a29300240f7513f8e562e1c3968b8506ee17cc5048729171244de33d8c3ca1ff17a41dd83b9005e02421bbcda10e561cb41bb860a99e703c4472437786ee30f60c98ab097fb1cb439581cf0c152f9e5f38d1086ef1cac6d0872d076a0e9c1bb866d0cd2182c0e782e502ca0a046a34be785ca2dc6167816486ef1cac5c38729171219ec5f483591b421cb45c285e907760ee430586090366078c0e783f501223454431819b033a099c1e283771ad60f8420a8d82960f025c6484b038e562e1c3948b89076a0ebc33b867b0cf22ac45bc82c7014202d4059896b11ca05ec2c4835b027214e417e80e115df1d543ec874895bb298c0378b70948f1ccc3e049f58bd20eec1dc80031392064c01b8059011927261dc83af046200fc11449ab8e5a1cac30580310c11267e396872b1b6633cc0f186108a570b4c5fb440988120594066852a91972ffc5fe83fb180921363e1878e8a570fd40b2872d0e5617942eb86690cda182428f8bc3178e17c46a482d11b6910260b280c90142175c1dd83a7081205d41fa80a10e5a1cac39483b5075e27744ec89db139217c433c80ab181a36cc4cf861103c60b1a204c5e50bbe140a1cbc78d0f9e1efa0b2cbe715de1cb4581872b160e14ac56e85f1072e1ca458485e907760ee41da83af187a19ec54b816515ce18546d78465058e08a411880b5007e1024034800d011d1196396872b03261842204c3970e5a2c0c3948b090c2a301c3958b070a562b742f88daf0b0a26ac46582fd17ce2bbc29a84c70e3e0ee41d3804b08121954326826104ca18a452389f503b20962204c17d0bca177c3de87bf0e5e1cc43ca874b08ca03841df80a10a1105963958b071356232c17e817d0a562b7429a872d1606131c87f91370096019c032894d109a099c204873b0e7a1cfc39787310e661d543a587830f6a059406f5137a1fe1cac5838729161230f433d8a971356232c17e872d160614ac56e85f10a6a131c1cb85e90bbe0ee41d7848d04620efc0c48193081e27d43c98265038e449639b876c987b1cac58389ab11960bf45f3872d160614ac56e85f10a6a131c1cb872916121c7c2f485df1b761b2430a87d115ce1ccc3c790ff081e30f41df848ca1ff) (ReplayFast.packedGroup 6 0x44dc5d1843f17a603e42d281350eba156c39bc7370f5944de1dc83b5075e0e9c85c8be98e561cb45ec801f004e00944378b6d1452184403685f518d12b262eb83bb074e05c24bcc0f30e560eec2218bd3220e03e44ed475f8e5617a42ef83bb075e457c0578ac90cfe1d7c001805f090a01140a7475f9b0635ac2f485e50ebe009c217475f8e5a1cac5b683fd07f630346d980250c211246395817b02fa261447f915f015e2fa433f8ac8822f444c270872b0bd20eec1dc848107a6124408b817d02fe23fc437802d0121045e248872b022e14a45e385e50bae1472275c7e50ebd045e39584910e5a2f64889846f077e160438f85e90bae13ac08b91370b9d045e889846f092213841e9914b0e5617a42eb915717a6045c4ed85ad12f1045e2f283b5022e043400180b9004e425a8abc72b0bd2175c2d08978a2971cac2ef85d7229615c45e9512da25a1e828a5c72b0bae0eec1d385a502e2276a275c581014213aa89fc72b0e5a2f642f485d7226f12f44bcc4b51745124627083d3222611bc1df844d0b02028438f85e90bca175c1da83a70cf214c4277879f0f421cbc39887490f621f2c3ed870307260e541ad86c90d8a17bc34d8431001a0384248866d0a3625e435082e702c925e64bc915f11ed124638f8d831b2e10e424884930b9d44d60238002985b1f6c4e7c7310f4213b2431c72d0e52277430a89d88d231cb439486910e56189c34c82bf139e2bfa348d113139e28244318c2d0d222bfc85fc1cd032930b63368c2c9aa344d41514c2d82621cb43948c3302ca19a43138a630bca175c28f8c2d0541350e01e910698670ed41d382e2985b1cb43959136970f016400149c9919610146a84863939e0ed41d388631392444c3368c2d170e19a46b68aff17fa0b945b88cfc970f273c5c389cf1b4604c422e845107720ebc6a18c330006011c1164d438006017405b4c2d8cda273c0988d4b1a7e11742288c2d1a862f9e02080029393444c4e781311392368a531cd4b1b7a0ed41d38be693930ee48af867701421cb439587290bd20eec4e48bdb17b2260c2c2835b170e2b1c17b8aff0312298c025804d1acf024443649c98772457c33b80a10e561ca42f483bb0c2a2f744c38587170e2b2c17b8357000627240c48a63009601340488870970f0afc57f4863939e04c4889914b10c52e062fb8a2490c7177c1dd83b9076a0ebc43181f1057e000c05b805d045a010c0a748638bd21794219872b0e522e145c0861517ba2dbc4808a2b0be2218a5c0c5e90bca10cc3958daf1ace301c202916116d9273e09885e90bca0ee41da8a09217e2e0489f91570866457c88989cf001207bc5c286151b5e359c6038d110376101450249cf94122e048ab90bf22be456c89f800102621cb42f485e50bae0eec1dc83b5074e444c5c381ef0346069486e81650a3a05d43348447139e36f48b1cd6d08a236625c3c5e90bca10cc5c28b870c2a41546d791618be628128adc5e90bca10cc8ad915ca2bf1cac39480b1015e1a628aec5e90bca10cc396872b11fa23fc82a88daa2b71cac2f485e507760ee41da8009011e07bc84b8807170a22bc47f88db0be645660098c04a2af28245c0913f02621cb439587290bd217942eb83bb076a0e9c57c842f07d219a433680090c4e0bac0ba909702ca0a844e788ff0d4223da4e7c72d22b2273c5e180c922ad4566396872b0d4203345ec91578c2a32d289fc7290bd217942eb83bb07720ed41d3913f0012023c0ba909710e22774480914d15f243241f48ba5179201b40658c4ea29b1ca43958bdd0e5a2f6c2f485e508662dbc2f88011180944fe394872b17ba1cb45ed85e90bca10bc57c905516dd2e06003800502621cb439587290bca175c1da83a70cd219b4313851b05d62e040b282a1226f44bc30a8bd922671a845e1512f8e561ca45ee86a11791448615f80b7223f00940ca50bf87720ed41d783a7217e02e405f82bf217200041dc83af003e01a487fd113046142fe0008691222602dc8a58025003e01a41dc83af032a08c282cc3b9076a0ebc1d38005217141562f888cb1aca35461fe8d7a970f1cb439585e50bd210bc3088b6d11fe28a400a88ca970b1cb4395861117b223f45128b6b0bee218e00a8c048543354482a8d1682631cb43959113054204c44e4905910c62824001860b0bd217941dc83b515f200a485f81e695bb1cb439585e90bca10bc3044a0989fa0f52431ca0920b219dc679804b026217bc150872b170e1cb45c2871f0bd2175c1dc83b5223e44ac472817d0a721b243e687310e7a1efc87f912f10c6099c265808300fe194c006862903ce00240d184b915b9447e150911315ff27240014a098542444c4e4872b170e0bec5048aff00054166150911313921cac5c3800320b20bec57f8a08a0b31cb45c28729171233cc89b806310c6132c133817f20b204ec050911f04fa012c09885ef0e562e1c38f85d707760e9c8998b790a6219e489086c919ba2ac43e687d3015e1cc439a88e50e7a1d3c06e807f02aa05c44e051378542444c39689c9000633cc098872b0bd20eec1dc8069225e414c308505985421ca45c4872b170e17942ef83b5075e0b1c8958503156223945bc867b20b144ce05081310bde1cac5c3872917121c7c05880b511ca2ac429c9120a25f17a41dd83b90042023a890c67b06b2))) (q (q (ReplayFast.packedGroup 6 0x12fc0988ba1096a11c4305842ca27b05f407080830e961f3c39e510b819614745e150d1976602d4563508d8e5a17942eb83b5074e148c175907f978603340b250558ab22f3a820c72d0bd20eec1dc83eb000e0fa45d0808f16d621b4008806d17e5353e050872b0e5a2f6439d88fd05fa14e40be804b0e522f6c65c80dd0cf219ec3a48bb3158e1cbc61ec0b50eaa13ac4c14be999ba31c40aa8cb897031cb42f483b90776023c43685e50bae12fc26484c517422dac09884b508e210ba58cc7290e5a2f6c3958bd90cf219ec5d980b3158d2ad611f8d128ee71f943b9473b87720ed41d783a72172012c396872917b61cac5ec85e507760ed407680a10e76000c01280270f5a007c51286110ab6276443682fb17ca32cc634826302c205548468cd70276260a508c5730db21bfa39dc3bb076a179407680a10e5a175c1d3817513b21cec502c05d13051cee394872d17b616240bc804b09d61d54397873b007e00341dc83af074e0164030886d02621314041825f04c62a1c5128251039a444c11449c9a12e23f24d5d0d1026d23de39685e90bbe0eec1dc83af090a110c0228441179e02340a79107174221b44c189d900da03e462948e785fa1b1407087d310bf1ee43a747af892611941fd90411a1911966808d23047636020b4c72d0e5617a42f28465085e18240b444939a4235a411d8cfc82d3177c23281690bca045c2f4842f053e13fc5ad44658e5a1cac2f485e50bae119421883d108de124c5b68da10f5e2ffc42f8c0b119712d431e485f8e5617a42eb8629119612cc5d147af880635da37ec5f522b1124e2f485e508ca10c41e8846f0bae12d4396863d02d211942f485e508620f4c1dc83bb07a2120404887af08de1cb41da86fd03e221944738b6b10be05fc13384931356125447b8d829357365c47bc67b03262a9a249c72d16d612f438f8dc31b023654328867b0d7e124c3e08aa70e6602d43da89610b12173a473c72d0be221b447384031196302a473c72d1b062ffc33d8011158e02cc47e48cb8806125460048659af6363c24a8db08f5f1cb45a98ba110ca17c46028db3002219ec47380b315691bf62f485e50862156c6bd8c051b1e36c424a8b531422004c43244658e5a1cac30481170e5a1cac39485e508ca2ed487c86268d87113431344eb86b604e2232c11702d217bc396872b0e521c7c2f283b50c16189c83390f9227a2ecc435817f0996099c32a87bd0f7e1f0439787310e661f5c3e687b50d862eac23284eb175e1b6433986ed215e2cac55d83510cf61bf2361c71f0bca175c1da851b0d3619c435990af02ca2aec179867b0d851dfe33d914e89d7177c2eb84650ade2eba232c57b221505a608b872d0e561c7c2f485e50bbe175c1dd83b90d2205a427e846f09020f4c5d98bb5012210c4334866b10d617bc28d856f02fe132c133865517562ebc3e0857b0e661ed488541698e5617a42f2842f15ba0a7c0b48b6c853f27244658d59080635920b4cadd0bca17a4217866d0d2219dc050872d0e3e0ee41da83af074e2dac0b481f103de062415f8aa70cd6084489e82f706b20a941a3885f0ede2c440bf82670e5e0a7c3bf8165073a06841b88a5c82d317942f4842f15ba23da08bc72b0e5217a42f284e12226045c0b4867909d61ebc21784650d322b7424888f78ab63682232c5e50bd210bc39683b9076a30346b58d8307fa2dac23288f7140a2b740f848f78e5a1cac0d985f30c2236ca232c0031356064c232855b1b651ebe27581690a6219e408b9113089a13842f485e50f5e10b447b8db31ad6360c4edc3fb078926ae2f485df075e02fc0338be921a523de395872907720ed434c866d057e19a447b81e9076a0e9c17380030362018410090ba91ef41fc01b47af801a028438f85e50bae0ed41d385ef216a1ebc336866913560b9428d816505e60a8436486a10fa623dc39a817d0e9e03823d7c44d1ad61cb439586090ebf0fd41e244eb82d219e408b84e10e5a1cac275875f0c1200a4305475f800a17a42f283b5074e10b43d7855b1b6632cc686866d0ebe35223d7c00507720ed41d3802503d202f415f82af197234546a7875f85c62c62275c5e907720eec04781170bca05a427083b5212e13aa2adc72d0ab617c45c0455b8e5a45845b544eb817a2b742f285e9085e45742488b8520aa217c1b98a0489230ee41da90e486e717cc61e4169822e444c2c084e10e5612442ad88ff0a661d7c05c8067227e0004395871f0bd2177c1dd83b9075e12140a780f3228202342258ba310de043408989db168616b403683730b9e05a427587aea2831cac3968bd90e3e17a42eb83bb074e10fc5e9914110de099c25c86290ca21f0439987b50b9e16940ba89daa28317a41dd83b9011944fe395872d17b217a41dd83b9099644fc437847701191d7e889875f09c217a42ef8485226f177c1dd83af228202e2569c5cf12f31d2c3e787b28ebf444c56984e10171156e248872b022e444c2c080a10ebe26141ad855b000625e44ed85e90bbe175c1dd83a700c205c45f4c045090925e639585e90bbe0eec1dc8061090a01144bc844118a62e8c046806d10dd2b26399873e8ab70ee41da83af074e42e439587ad13b600044c285e90bae2fa45d184b5087e11dc08f855a8f5b175c1dd83a702e9156e2f485df090a10d43958ac913b6) (ReplayFast.packedGroup 6 0x179423090a6987b1cb437c8bb30bd20ee41dd8327012221b42f285df076a028461e80f10a12326447e4be98e5a16b439786f9176617a41dc83bb064e024443687d70eaa1ca45ed835b0b121c7c2f283b50e06184c5f480a101e223f40538ac7187a11842198c99879604c40268bf10326003c5124c3d8e5a0eec1da85e5014203c447e80a7158e064c5c24be98e5a17a41dc83bb064e0244436872917b616240bd85df09d60134679848d07962dac5438ba189fa36a2543c72d0bd20ee41dd8327012221b42f283b501e22fd400888fc8df31cb42f483b907760c9c048886d0fae1e7c3aa872917b60d6c2c4817b0e562f6438f85df0cf214c438186130df213ac277804d077e123467946f98e5a17941dd83b5014202a407888fc88c31cb42f483b907760c9c048886d0b5a1cbc3ca87550e522f6c1ad858902f6177c2eb86f9077e0f2c098804d098a04dc23080f320d610d4624857520a91be639685e907720eec193809110da16b439787d70e522f6c2c4872b17b21c7c2ef860b183601346798193091a2b1c309877e8b5b1cb40bd83270e562f642f483bb07721d243e585ad158e1be447e853905fa037c06e800d01420244436800f144a064c38f83b9076a0ebc16381f10cee17bc36446f98e5a16b456387cb0e562f642f283bb076a0e9c0768b19016632e45d982b30a621be417991568df30eec1da85e501da2c641d3872b0e5a2f6438f86c50d360b9c88581648b5b1d24394872d17b61cac5ec867b0b5a23f437c85310a6a2ecc5b583270bca0eec1dc83b5075e0e9c07690b919721a4427e802711ee000a37cc72b0e5a2f6417b872917b619ec38f87cb0d8a1a6c3a485ad11fa1be4895473b97861a840b246f98e521cb45ed872b17b219ec1488327076a0e9c65c86990d2213f447b910b00060594336905905c516b617b817b0a72029c06e43278e521cb45ed872b17b2012c39d88fd02fa14e417e85ad158e1be41938a868df31ca43968bdb0e562f642d68ac70cf6350c4ec873b11fa0bf429c804b0e3e0ed41d380c902ca1be4173869b0d8a1f2c3978755140a0c9c4c14a0582fa162405384ea864f0c9c02e80028df31cb439d88fd1a8627640658bc30bca175c338851e8b5b1be433683270b5a000c3968d4313b200f45f445ad8b5a1cb43948bdb0e562f642f285df0cf2140c5d947339932325a2d6c5ad0df20c9c395872d17b21cec47e82fd0a7205f4025872917b602841578cb500061ccc07087490e5e1d542758a048e671cb42f483bb07720ed400681f1011e2894007886c8b5b1ccc395872d17b21cec47e82fd076a0ebc2f78bfd1a9e0b1c0508ba10b5a2eca5d0c7290e5a2f6c3958bd90e3e44ea5c0c571179d16b6395872d0e66182485a85ad082a353c2f285df09fd16b639685e907720eec193873317fa353c001808f10da01041da83af058e32d40508d4313b21cac5ec873b11fa14e40be804b0e522f6c38f85d7170212d45d085ad00da173c63887b10cf21cbc61e8bb29a9f19b437cc72d0e5644cc305872d2266350c4ec873b11fa1cac5ec83b5075e353c16282c30df245626a7c3270e6644cc0d783b5074e453a3b4c74d0f861da237cc733064e1cb40d78d4313b21cec47e82230df2032c3598bc2996b1ca43968bdb0b1216044c180b517651be6394872d17b632e46a786f9196944ce1da9133215d45661da83a705ce05940648cb919661ae465d515782ca453e33482e6a2671cb46a189d90e7623f41da83a70cd20b9c0b280c922171cac3968bd90bca175c65d851f226542363e7874a9a870c9c3bb8002950f260c2c480a709d62bbc06e47c98f020e723bbc3bb1a851cce19380030e5a0eec1dc83a7007e00f43998251220e2a1c4ec806b00b221b2399c7290e5a2f6c2ef85d7075e0e9c01f803d008241ac1a5857518ee2cfc36f8bce893b1cb431f43278e5a1cec47e849d0e561cb45ec82fd0a721c7c2f485d707760ee41da83a7011e001c0028023004205d42ad861113b232cc6348d0d211a03240b081550d36059466b86c705c61f2439c8777064e09446988239150d0c9e13e87290e5a2f6c0f9833f167e0d54193449d8e5a1cac8858733005218243968733000a0ee41d3886d221600a45b584c9076a07a41078251150e001c2f490dd229612743d7514b8e5a17a486e86428e67442c396886d0e7623f42f483b9076a41043998b6b09922be40f7829f0346437424e47338e5a1cec47e886d221641042f285e9085e0ee41da83a71702127486e81a304a2083c0f3449da2161cb4436872b17b21cec47e853902fa012c3948bdb0e3e2e848a08a870c8601bc12f8c6f18c601fc24e84950e7e319439984710f6a04c42c285cea2831cb41dc83a7034618f412c504180021cb439585d707760ee41da83a7001205d40f789d9208218245e190df01962e840368c4ea2171cb443680010e7623f40be804b144a003c131910b170a4504398873d010612fc5d090df17014506131800f0e561cb45ec82fd0a7205f438f85e90bca1d2c3b387cd01be44fc21885ef038a1b1c0cb869b211944fe000872d0bae0eec1d390df17422fcc0ba806d13b1442e396886d144a098c39d88fd001e1cac5ec82fd0a7205f402585e50bae0eec1d38007007605d44ec913f01061cf4398874b2216037a89fc72d0e5617a42f285d7098a)) (q (ReplayFast.packedGroup 6 0x1ca45ed872b17b219e433d90d081831cb4193872917b61cac5ec80c1158e19ec2ef8327075e0eec396807d130605443488da880fb0c9c394872d17b61cac5ec85e907760ee41da83af074e11840b88091217221b447e807d026201345f880db001e30645128691188619ec56380c187720ebc0c990fe80fb1cac3968bd907720e9c1d783b502e242e447e82fd0a7217a41dd8327012221b4280872917b60d6c2c4807d018219e433d8bb3158e28448788b6b170a004439880a10c9d030603e85e9064e14042ef84890c261cac3968bd907720e9c1d783b508c205c485c88fd05fa14e41dd809110da049c3948bdb0e3e30348a380db0022003c2f78c9716d628948788491018101f62f483270a02177c24486130e561cb45ec83b9074e0ebc1da846102e242e447e82fd0a720eec048886d0e522f6c1ad858902f61c7c2f285d70cee1c0c3eb872f0f621f2c362869b0a3e2f0c2868c39180601f42e741718a021184394872d17b60d6c2c483270e562f6438f85e90bca177c2eb83b5074e00340b88bb3142216b447e853905fa1cc437c86770e6a33cc878848916d6184c20487030fae1cbc3e586c50d36147c1758bc3000a143c1f88d768e6b05ec394872d17b616241ad8a110e6a04dc193876e8df305ec394872d17b616241ad8a110e6a04dc3a487290e5a2f6c2c4835b001a05c45d98a110b5a23f43958bd90a720bf439880a10bca177c0538ac7076a0ebc28482c7064e17a41dd83b907961be239ac72d001a05c45d985ad11fa1ca45ed858906b628443958bd90a720bf439880a10bca177c39a86770a051cd63ad87350fbe1cb43948bdb0b120d6c193871f0e0630e419385010bbe17a430984890e932fa4098473999a2115c610473182f61d4a2d6ca110e521cb45ed835b0b1205ec193872b17b21c7c2f283bb07720ed41d780ed163202cc0508ac7026a1d5c3ad87310e6a1dc43ef8a870e060624309823082e3140439685df0bae0eec1d385ad01e605c44ec80f9170116b6395872d17b214c43948bdb0cf214041ad858902f60c9c38f85e90bca177c1dd83b50eaa23f407680a1026a1d5c3ad87310e6a1e843ef84ef0e060efc24281310d22117462145018e521cb45ed835b0b121cac5ec85e507760ed42d680f30e7200342808bb30eaa23f43a480ec8eab14c40bd82fd01521d4e0708aef02691d26395872d17b214045d985310e522f6c33c87390b5a0114079835b0b1205ec093871f014204d400180b90eaa0094013872f144a156c3e582fb0d91140639c85ad0e5a011407984610e522f6c1ad858902f60c9c38f85e90bca177c3a4850109fe028433b8691026a12343ad86130e6a1f7c38147498e5a17942eb83bb076a0e9c001800702ea14744ec8bc3019623f40768b1917411ce63a48c030e5a16b4079872b17b20ee41d383af076a118485c88fd05fa14e42f483bb064e02444368739179e15b4022872917b60d6c2c4817b0e3e17942eb80db001e04d451287550e5e1f2c64a85ef0d921b1c33b867b0d362b1c33a851f051241fa3a4c72d07720e9c1d783b5217223f42f483bb064e02444368b6b0022300a39cc54f0b5a011409385d707760e9c0ba811e82d3184c0b445ad886a1184193872d0e52175c1dd83b5074e05c44ec85ad179e03e42d28c210e7223f406481650e92029c563875319c21bbc14390f28ea71ca43968bdb075e0e9c36c86df167e0a1c1a447498e561cb45ec82fd0a721ca45ed835b0b1205ec193871f0bd20eec1dc81350eaa1cbc3a487b101c2173c006807d1acd1ce639683a70bae0eec0b889d90b4a03e43948bdb06b616240bd85e5076a0ebc07680a1163204d466e87530e721ea42af86d90dbe2cfc33683488b5b1ca43968bdb06b616240bd85e507760ed45088c1b11fa03b40508b19026a33743ad87350fbe16b260dc4610e5a0e9c2eb83bb02e2030c4ec4a11813211822d6c35b0b121c7c2ef85d70cee2842230c7290e5a2f6c1ad858902f61cac5ec871f0bca177c1da83af0b5a1cbc3aa87d708c2306c309877f0e061c0456386770cf20b1c5d980a1026a326483384fe993303cc36c872d0bbe175c2ba878b179d306e19383af077208c4230c7290e5a306c313872d0e522f6c3958bd906b616b439787d70b121c7c60d86130e0619e45d987010db219dc3bf8ac708c21d540bd85e50bbe0ebc1d383cb0a12084405082af068e04d459f83251941306e23085ad0e5e1e7c394872d17b61624193872b17b217a42f285df07760ed460d848d077e0f2c5d986790a6213bc05080a901da23f260dc131064e306c5f4c3270e5a1dbe2f483bb077201345f444618b5a1cbc3eb87290e5a2f6c1ad8589064e1cac5ec871f0bd2177c5b58461176619e4381861307a6123409883c11ad61a640c9876e987b184c1dc83af008608b2230c72d08c202843b78193158e029c89588fc8edf1cb43958bd90ab61844659446188c206242d6872f0ede1ca43968bdb06b60c9c3958bd90bd20eec1dc8a87158e1be637c8be9811a21b237cc0790df12a1e33d82f705491be60c99031007511862d6872f0e521cb45ed872b17b21be45d98be90cee19ec5638c3d032611845b58b8501662a1a230c3270e5a17a41dc83bb012221b43948bdb0b1205ec2d6872f0eaa2fa433b872b17b219ec5638c3d09d6013467986f91766) (q (ReplayFast.packedGroup 6 0x2a34317886e897b1cb439485e9124e21c425e848f07ce22bc4b690dc915f12f447f862907ce01f4394892710e2132c133817f0e562f7438f83bb0bca175c1d3800d0052009c0ba8a2b120227742f982fb0a72194c3e087c30fa21d3436380df0d3622ba4b6c72d0e5617a42f283b9076a0e9c218860b0346079c128896d041e41dc5ff807b186125b683b8c6290df1ca45d2872d151a190c0378c6e897b1ca45d284bd10de249c438872d077617942eb83b5074e03bc0ba890113ba01b45f98c6f001e190c8a08a2a897b21bc03e84bd0e52249c438826702fe1cac5ee871f0776175c1d3800d005205d451589dd0be601b432980810f8a24b63dc8740924f0eec2f483b920a521be000872900fa1cac2f285d707720e9c314862f151a096482c81a70012240458490e310dd23fe2f485d707ce12e247ec72d0e560eec2f483b9011e008c010861091ef099c265807e91cf05d40b189dc915f032c3cf486f8a4616b2436c05b0005218e438837386e628aa41fc5f11b411dde0c982c086fb1ca43bb803d13ba0df466b47d788ba12345c447ad85f60bf4515803112011e7e28d8bc88ee344640a6476f89fa0f4a397c66d0cd21ca439787ad13b91d6e58486b50b591d56396872b0bd2175c25a83e70c111d4e03689dc8e9301f439485e90bca0ee41da81f1086228ac37ec6fd16dd1cbe394872b17ba17942eb83b5074e147c1738bc902ca1a8406a8cba89d71624275872f0e051cee20b83d08b5b1ca489785ad17911cd62c4835b0e0604d4397c7df0df31ee43ad45ad819a32ea048c0910005124e249898112b2041448d4493892626c407c8b3a88c330ec66b8129192106660cc846106460c9468e44619a760c7c6ab43c38e521bba0ccccc519c20c846634169a10e1952048c0910776441c2f483b9011a177c1d7814f00fa1cac2eb83b502d2011c1008203093a12dc1e18461192612140cc81e90d22368437c85ad130a17cc49346f980fa1cac43785f3107d1a4620b80368b5b177c2eb85710776441c6d0850d09263084629807b17f1143603e872b168617cc4fd449381fe03dc4eb44618bd2177c3368211091204c4230866914c511862ef83af0776053c03e87290c2a1ce4431898701ee2d120ccc72d0e56182c1f7841503310f0e0b480470bae17a4100849d096e080c2ef83af077602440a783b9076a0fbc0d68199082e10542b881f10cd619b410884091b42336c03e86490c5e33646e08d910ab22e6a0ccc5e90bbe12143488c9303260c620b4c0910e5a1ca42f485e507720ebc1d38049045a089c83386270882446c12b816917fa0fbc0d681cd086505a604885df075e0eec0a783a7077219b41a280490e5a1ca4116862708861bbc220911b04ae1024619816502d2066467b8d13047e31520b4c3af077219b404883a7068a08b4024872d0e52189c22186ef0882446c12b85df0776053c204844d20ce1cac0b4869909c20fbc1fa83c282d317a41dc83bb011a42ec0b4883e8813102449643c38786124a0b8c32503f505a61dc83a7075e08b404880490e5a1ca431384412236095c22182270cda0d1437782bf217605a40d68c3282d3059403e8267099605fc2ef83af0776053c1dc83b5074e095c0d4817102d210242308cc1025231fa230c729033242045108a2b13f61b7c6e344098e522a34541913114a50c9e07f8ce082d3305c6138c2b1892308411c832514a502460218091222605a20b8c07d0e561ca44c2898712b2249c4b6892d05e60d541b785f30c5e42220b4c3b9075e08b2048c3bb008a010c2f483b9011a30f407985e50bae02448788669022f147c1f840c19a1a36d41678d488123177c2f48485075e0eec04881510cee1cac39485e50bae0ed41d3869907a642ec20b84150cd619b4078856f068e030408b8bdd176a21bc51488ff0b120d6c29980a9001e0be4398411787760ed42f280f100fa1ca438f81710a720bf408b887102d220fa0b8c07d0e521c7c47888af120214c417d81698be6451a08bc07d0e520dcc5108a15145627ec36f80a91935030603e872b130a249c41083731119024639587290bd2177c1dc83af0d22121427e8699057e089a03ec72d0bd2177c1dd83b9075e0c9c03e898302a20244060915f0d22045c003800311ee023420b8034822f0ebc19385df07761cb403e898302a20304348814f0e522f6c2f48169000630f402288f7091213f408b8bb282d31cac3968bd9075e0c9c2ef83bb00fa260c0a880a102e203048af88fd02fa0244006871f0a72239c34d85e50bae0ed41d3800505d6148c39d40c182e236a2048c171064e02442048c4281230304193872d00fa260c1d785df077605443948bdb0e5617a48af84610d3213f424688f702d2024400144618e5a01f44c183af064e177c1dd815122be053c1dc82bf08c20244280c0030923010c11340918e5a23f42f483b907760c9c048886d208228945c2800f227d118639683af064e177c1dd807d1306054405a8bb3196a1cac5ec915f11fa0bf429c80c102e202843948bdb0e3e17a42f28169091a0efc27783d30f3e10c439785ef0f961b22204c72d0bd20ee41dd8327012221b40b88c0d00f631c2060c72d0bd20ee41dd8327012221b40b885df075e01f44c181510bca0ed43488c0d0182289400789c882e30ebc19385df07761cb403e898302a2) (ReplayFast.packedGroup 6 0x5d465989dd02aa448c66b43739b6231a439483b9074e0dcc686412f801a04241eb84bd0e521cac5ee807d0e3e0ee41d38b6f098e17c429a840d0f221ee43e28af918d204bc438803704ce07343298d0d08c318a41b9c241124d04be1dd85e90772023457c807d0e521cac5ee8b6f0be212f4001837d196501e60c48109097a1cbc394872b17ba01f41dd85e9077201e4438808f011a04bc5b785f1133e0dcc43683d0825f1cbc394872b17ba01f420b841f005e0dcc51585f31b6501e6084872f0e521cac5ee807d077617942ef83af025e138c0a8898700f2105c20f850906e62edc6d98c97015a17cc5658193145501e639483af0bbe0eec09784e302a2261c006807d099601e408483d7097a1cac5ee871f16de00dc2f8853503c61184206879100061ee461e87c522a5138e006807d0996099c0bf810907ae1ca43958bdd0096020c3a1873f0f121f0c3dd87930e9a138c5b785f10a6a1032271c00d02121cbc394872b17ba01f438f83bb0bca177c2eb83a7082e107c2848bb70a62323c1b98c711b6635ac2f984e31456173c018890105fa239c06f4373991e22bc6b1412f89ca323c394804b0dfa2dbc1dd83b50bca03c44808109097a1cbc3958bdd00fa177c097898701522edc28484150c9e0dca37ec72907760ed42f280f112021cbc3958bdd00fa00443a08c0d115e2fd2272c72907760ed42f280f112020624397807d0bbe0ebc0a887ad130e02a40538bb715961424272804d1712064c1e58a2b22721bf2272c729076a0e9c5f8800f184628aa084c4e507720e9c39485e90776042404788710bae12e44378257097a080400144e587721f343a484e5075e411411347498e5217a41dc83bb0212023c43887490e5a1cac1da81e70c151f3639485e907720eec084808f10e212f439685e50bae0e9c3eb843117fa1f348a582510c7a44d425a47d789ca1ca42f483b90776042404788710e562f7403e8b6f0be22be46348c0500f630ea3d6cc1917ea01ec62544e5897a1ca41dd85d7074e1eb427289dc8f5b12f45f387290bd20ee41dd8109011e21c439685d7096a2e940368c6518c6125431e8c6e8ee311c43a9c04100d11d0629c84cb04ce05fc2f880110106103c3a187890f25139688c8172825f0eec2ef83af01421dc2084c4bd0e521cac5ee807d0776177c1d7800d09ca17c42f98b6f145625b4018802f120221c40be82fd0a72132c0848083227a1d043a1873f01421ee43c487c30f0a1eec3a680df025e1dc4327c0a10e5e1ca41da83af130e029c3278aca825f1ca42eb83a7077605d44ee80a10e3e177c1d78c1702a205840b18987073a04bc2e741098e5201f43958bdd09ca17c45b785f3145600bc4388031120217a42f285ef085a25b400684bd0776177c1d7804b021207343e686290d8e02840a88987014e064c56546c7809601f426587290e562f74480853905fa05f4397871f01c21d3c3dc87c50ca214044c3804d1712064c1e58acb017a2edc33e8c968a030eec2ef83af029e30f40014109809601f4394872b17ba13942f88b6f0be628ac0178871099600c4480853905fa05f42f485e50bde10b44b6800d097a0eec2ef85d7075e1b1c070874b0f9e1cf404087330a02000c05c9137029e12d408487531749140602587290776177c1dc83af07962e2402689870a02053a399c72f0e521cac5ee83b5075e1ccc64b82c718fa19c45658297190d1b1e39787290776177c1da83af014205441638987014e2b2a272c7290e562f7427287ad09ca25b4363842913061ca44c2887102fe00344e487b90e82020404187d70f821f0c3e8874f0e562f7438f89d9145600c40f189010a72038436480a10f3d1f5e025807d0e521c7c2f485df0ca6195447f86130fae35624ecc1b322712726394898510e21394363898312da00343958bdd00fa1c7c3b587c50ca618a43e6819703b228ac17d81c4930b12f41dd85e907722e1c04649838e5201f41dd85e90772132c261887120fa2e224c0cc91058e0a74565496d80fa1ca41328267145600bc43848ff8e5217a42eb8629093e12e45d248af8e5e1ca42f285df077e139c4c147cd8bd2175c1dc83a713011e7e39787290e562f742f285df076a0ebc1638509159619f45db44e58e522dbc006872f0776175c1d3817513ba1e7c4808af91b6631a4659816309c91e7e39485d7074e0eec0ba89dd02f201f45b784c7001a12f4396872b0e3e1b1c30881d903c600ac438826700061e7c04087410f721f143e6861322a51f3625e8afe8f3f1ca42f485d707720e9c036806b174a2a3425a804704a11b1e39485d7074e0eec0ba89dd097a17a46348d7b1966055466b8003008a23fa25ec72f0e521cac5ee807d0e3e0eec2f485e50bae0e9c25e8b6f098e17c429a896d001a001c0ba89dd115e36cc6348d7b1966058c2728901003e00944388a2b04ce01b417d8ba5097218a432987c10f861f443cf86c689cb05e4394872b17ba14d403e85f1098e1cbc38f85e50bbe175c17e80cb1792148c34d86c70f9a1f443e987cf0f861ee43d9878f0e9e173c20780e109ca0efc05089838a122eda4c0c4b904b221ba3cfc69b0a1e1e7a4b6c07d0e521cac5ee84bd16de17c41dd85e90bca0ee41da808f10e203bc480801115f23012493c259151923fe6c784b5092e2e92457c4bd15f121be3948ba500fa))))) (q (q (q (ReplayFast.packedGroup 6 0x2e8c536862d17391e36396878d14cd267e574869f171d26162878cae8f3f1cb43cf4983891e21be1198642854321bc64f82a105a233e23a7c72d0e561ca43a7479f942e41c45ae455b8e5601f42ad879f0bea2db24c0c70f1b5525e62f88a5c92db17cc2fa8a5a92572a144f185f714b1249e1d383b505ca31bc62a8c7318b21c3c5b848ff8e7e1cb458f862d1645239e396872b1492294c5278a4d146e1a7c3158dc4915f0b4c65348638e5a1cac431907315ae17cc56c486f8ec60a82431c72d0e5627c44f985f113d51f5e57a89ef0be62bda3e6c72914e229bc3e0c6db08791eb6653809b1a811e965068a0f0be227fa3cfc72b0ab628a23c9ccb701363532291cd890bca175c2918cbf0a1e0b4457446c78e561b1a3c7c72d0e5629b453585f114a91e365c9862d17191b1e363878d0d3e1a7451f478d8e561b1c0b286a114fd03061da83a705ca03040b2476d891e10f23b5c5f114311da66858763859e351a3adcbbd0dba2efa3a7cbd7144617dc5b4474d8e52059456786db15a11d2e37086df00f11d263a38b9b0dba2e623a3c729163a2c8c36d8b208e8701e454186df14a51d063158a808e7310d439c85590e811ce639c8cd88e83312422b8dc0864f0c9c39fc6310c5e01f2193c72d081218ac526892b0dc20c9a39ecd13039a302a39bc4810c4d1cce52a8b530c5a2d3a397c17b01520be407042658e4e09942fa865482a3179c2ed836502a11bf6139808c8d8f290c8288a7c81df0094077465389be09ec047464f89aa16342f645ad8e4e194a2d4c4dd011914c6394830b0d2a1b4a28ac18302a114260ff90fa8a0309cc11644e5877a0a9c11344e386b61c0225ec5d10baa1222248c53d0b6e133c2f6437d82f60d4c07f813486e7059c2ae87370ec50bee31283d4827305fc026858702710b1e39185810cfe1c0a0b1c2fd0a72173c4bc80dc82ab36c411d8d0c825f2ff411341098e5a1cac831407998ce04241dd85e5076a04bc0aa841f01de01e20b0c03f000501e639485e907720eec084812f02aa107c0478871082a01e439785e50bbe175c1da83af074e240460184ff001e058451582c303ce19c40ba851f13ba16b40358b0903422a320b0c079021204bc0aa841f082a02f43978729077617942ef83b5075e0b1c078879f0a122b2c4808161192d0556097807902121cbc394872b17ba01f42f285df07720ed41d78155058e0bec56585f3145607c420b80310e661424480816181562eda0aac12f00f20424394872b17ba01f41dd85d707720ed41d381550be628ac0f8802f006221c4480817513ba01ac0368a8d174a40d41f2875a82ab02840978729077617941da81611202055407741618e521cac5ee853902c10556097807902121ca41dd85d707720ebc1d3802d10e205d465989dd02aa01b466b8ba521be0df4248416182c600344c1816082c701e4394872b17ba01f41dd85e907720ed404781f110c50586394872b17ba0bf403c8cef17ca01f438f8c0501c225b43a787b90ed61f14329862906e6065c0e2818c825f01e408483d70e521cac5ee807d16de131c2f88535025e10343c787c30e9a2be45f282fb0142058448082fd01c105863948161159601e403e872b17ba2dbc2f8812f15f20bec5f284c70a6a04241eb840d0f1a1f3c3d9871f0776175c1d380b3015e05d46598bb7130e27740b185830b9d0586097807d0e521cac5ee8b6f0be22be403c8be50e5e36cc67784c70a6a04241eb840d0f221ee43c284bd0e3e0eec2f485d707720e9c17b829b000605d4659837d13ba0584046839d04ce21c217dc72f1b6633bc39483b5075e2602097c72916de0eec2f485e507720ed4006808f10e200440778900810331c463486b918e501e609787290bd20ee41dd8081011e21c40bf8079014204241eb85e50bae0ed41d380ef02ea24044ee8011001e2dbc51582fb07ca2e94437806d189e032486b8b0885f71ca43958bdd0a720bf439783b5074e2f2406585a9197203743a387e50f4a145434d86b9225e32cc5848bfd05d504be04087290e562f741dd85e5076a03bc480853905fa01f439485e907720eec040808f10e2132c133817f00f2028425e872b17ba0e9c06c80e1227a1d3c3dc87c5025e17bc2f885f3229a2dbc51586c70c52192460382fb08c3084412b42fb8c521ca42f483b90776023c43885d710de419c25b412f80fa1ca42f483b90776020404788710996099c08484bd0e3e301432a8af9082a1402040c07901420624394872b17ba01f4006812f12da0204017802d145624042f982fb09ca05f429c876901c102060978109082e260c4b6800d00f2028425e872f0e521cac5ee807d0e3e0ee41d3887102fe138c2f98a2b0062073448080811a2a0bf429c80e1227a31c43a785010f721f14230865081031ca4097872b17ba01f427185f3145600c448081cd10e205fc0848417130625b40068079014212f438f83b9074e1b0435f80e1227a1d3c3a587b90f9e1f1439e80810a0219443148259151a090411f8d11042233da280c04b0e5217a42ef86130a0212344c3804d1711138e394887102fe04bc4c1896d001a01e405081890e562f7403e871f09c618a432987c10f8e1f0c3c4874d0eda1394515803112020bf48a844e585f6071a271c109025e107c63484bd0e520eec2eb83b9074e0dcc0e681ad04ae) (ReplayFast.packedGroup 6 0x173a3c1c7b10b9d0e763c2839c8e8b1e0c1ce409f8e8a027a546c70f0c71059e0bc816684cb131c1324a878e56430237ec1870df916a60c385a88a130d7c28442c786b20b1a47bc17f11ed0df62be837c9507150c87c4a818306444253fc307221929f626a90f094cf1ca48514a63860e42ba52dc73f2105022e0c3808a8113061c044408f830e023a0a6c183029902360c3808c8297060c0a54149830605220a7c183029d05d60c081748ccb1cb433246638e5a198a330c72d0cc12956393903681e3061407840eb830a03aa076c18501d91c36394870c8daf1cac36b46d58e561b52369c72b0da51b4639586d082df06040b74173830205ca385c7290e151c2639487088e0f1ca43834653830e194a529c36721a5293e023844a949b02046914781838a0e743c087678f9e1d9a515c6471443123c3204787873a173c86c878684b7096c7df8f33143706dc0c648af873a1e243c3425b84b622ba4c2c6ef0de218644c0c6470c7d22be79d87ad83f60a0c0c8479f836e067212dc2cf013606740db8eda84ab09541d1825a8f1711441e2474da16a2b72291c99f0e7e1b1a1ddc287016d0206040866f010219cc3d683bb115e0204339879f13d617a42eb84b314990eee510808085971ca4377834320d502066bb8a1b115e17a42eb83b5074e12e404082e70596371c6ab8dcf18ee127c29142cb915e1e4c4c2874c810302044c08bfd0bae17a445784b90776177c1dc83af074e1e2c0238447089615cc19f8a2b0462019c1654a2b8e5a1cac2f485e508de182485a842e930322bc5158793130236b2515c8af074e0ee412c85d70bd212e42ef878b008e112c515820493030e9c1da82e5054226040b2478b8f3e1e2c6d64081810235da51fc04314470cfc10240818102286e3388749a072351a040c8af0e9228fc0238a1b089602046d6856d19b6288c24f903f18b1288e3a48a3f008e286c22580811b5a15b42eb85e50a36337c1da83a705ce267a50dc8af0bae17a425c474994461d240408a1b0bd222bc2eb84b30e52179428d89eb1b5a293c02183430dde08142a78a53133e10f46cc4a53834e000a527ca3f20dd29362eb85e50a360ed41d382e7133e36aa51fc0810ce636b2511c081115e371c45786730f25286e2f488af0bae12cc2f283b5074e344c68b8d051a36125433982e50a36267e50d872b133d2856395807d174617c45a949eb92da12546324081930a02043a6c5e50bae146c45785e9097226043a68b928103288c52685e50bae146c45785e90cda12e44c286d9147e020424f8a148f1717942eb851b115e17a425989850bbe175c36c856f13d61d6c24a833f1b321e2c3878bbe949b17942eb851b115e36c46e289df147e1ae43368dc2947f1b6439587290bbe175c5e28bc70dba1b6c5978bbb14570cfc2b94a21940641aa3cfc8af1b491d3624f8c668e93065c3a6879f14411d1e3a3874b0e91288e45787928f3f19c43a6478d80fa1cb4394878c8e931ca43a4478d963e1b745cf47639b0236146bd8d8913521c3c03e474d8f1a1e7c3a68043040a08cc0cb8a228e9b41ac6d685d70bbe41ac2b98197074e0ed4172874d0ec636aa3cfc79f0f1a065c45783b9074e010c12c82048f3f19cc6d6878d0ce6175c2ef85730bca146c4c2875a8f1b1e344578793032e0e9c1da82e50bca175c28d872d0542261451181650c5a2bd23c6c5d70bbe19cc19f8573051a19b439685e9040607fc3c690dd08951e362eb85df0ae6179428d88af0e5617a42598dad0f1636ac363878d10ca1cfc3cf8dc30d722eea457d045115e28a63388a218e5617942eb83b5074e0b8c51048afa08a22bc6854a038e520d0c50186ee915f4114396863f046622bc511c2a1033d22be396863d091e22bc83b8d76915f1cb431f8233208a19b45118d851af6360c35c88af144b0b240cf48af9b0a17942eb851b0e5626144578af694471cb431e848f130a0f8a0c5c2970315288628e86b4941f143c1f149a5941e156a424c9a500da212250ecd231a620fec6904a1b8e56286c827816494371a743518aec935336043248d7c909726a4036884a936f1ae4354485b936e01b442d47a58e5a1e9450d85f70be62d3a50dc72d0e562e742fa8b50941f283c3b54a198376067250bc67914f528461698cb6941f1a8c43149e18e5a1cac4f08a6d0be629aa501c56d20d527960038002933f267c5c949df8f3e37123c6c5d70bbe15cc2f2851b0e5a1cac119878d1b5a1e2c5cb8b9517361a743168dc48f1b1e3450a8dc692571cac49547a58e5a1cac3d247d78e5a1cac3eb49dd8e5627724b6ca11141e3602495c92b12da27942f889de93bb277450e85f11405285639485df0bae2e4c5c889eb0dba15cc19f8b1a9403280411c82411a65280655a8cf68ed71cac3b58a009423126c24f8d74915f22bc680406b909201ac4d249d988a210ea3cfc9d91b011dae395879f20e21daa507c4971b2928063cf8b5f0be628023c5c78b19a927fe395807d17a617cc5104927924e31da3a6c74d0e961ca40b2874d0dba2bf24fdc72d0e5201f45e686dd166927ce37986e68e671cb439949eb8e522e445c986db17151d6e394875b0e962ccc36d8b308dd31c3c37449e38ab210f23adc7290eb62cb24eec72d0e562d8c5e585f7143524ae396872b125527662878cb6930b35dc4c28daa9393)) (q (ReplayFast.packedGroup 6 0x6cc675873f19e702040fc8d210f720f12677d06701021cb439587290bd217941dc83af0c12189c305842f08ee078c1134ceb99d6293423281f899d70f7c3d783fb033633f2674c3fb07bd33862eb85e9093a12e266fcc0b1b6206ec6894cdd8002023404582770071336e0a5814f06ca02f266cc59706c2053a66bc367045933461378662998f00240d84cc58a8614ec1f64c5f8c92186a62ecc5d18be17b2660c6b90bf532fe1fa860c996706541b190fa996332cc65883bc997302647784cb581363b92653c3d509c21a1a64fc2710459326e1878a8699330d8c13483bc992f19cc7d24c39987230dc1de4c9599aa334c1de4c93849e18fa648c6b90bfd1a0e35c8682990f2f3c13c83d109ae43ba63fc44d0e7531f620b81ee98e3151c0764c5984ea198a629c09b1dfd312e1578c4983c60652621c1b3187b1adc3074c3ba1aa1b22618c40307bd30ae3398e76984f125c21c4c2189a20fba602c1cf03592f3e13a86669303049c02a46bb89b21bf224cc4e7208d096e0f1841f0c19070e0e18c0504b62604797823b1842067a0e1cc0504b6070c79b849515ee2b5c79a41c3980a30ac12d8c0507ae33a467583bf184e2f3c79d86490c6e123c24c83ef03860fd435d85f8984f0efc12d8c05184e3cbc1eb8ce919d608cc0d681b103660b24618850b0d521aac38a8bcf1e761aec0e14c3194aa0fc479d8bb387ea2eca615c5a51e69309e12d8c23847607e2610c2cf0ce63cca602c25b03f208ec11f8c0518323a2460dcc171cbd30660048e6a982f12545074c0584b607e411f823b15ea39aa5b5c4a910991ef618286d28edb12a420c83ee84b7096c3b68f3d0f7a3cd457b848f13022dac6028f36981b3c34603c0991db51ef63358f3f13021ef479d8bcf1e6e2b5c602c4971cd11ef64c086b90f7926060048e691e6e2ccc76d47bd963626023b6c6d90eda30143de8fde980b1db457a80091d223fbc5ffc49715ad26060d681b313012fe67d28b8581363bd2591c0971c4d0bb679180991df50ba617683a105d12b5e56b83de8b4b1144591425b84b62fd45c243738b4a0dca5fac1f9047239a25c2c25b1e5d2c8e57b848f1645096e36c825b0f7b114421d861d0c360f141e48191031a15dc1ac867f0f792c661e28b19087128ae73080931ca9096e12d8bf503f228ac5c28f531cd62ccc7714bf5800e2fc45f2cbe503f12fc6771867317d3026c7a54be584722be62058dd884b72be412d4bdd861e1b4a57cc1f914572be40fc8a2b1ebe2f6611c8e90945719cc5ec840b1456113486387ad1bf92f663d68f4a97af377488a8dd484b7096c5eb8b851e9d2f5e5eb8b851ea628ac22683d107ea0f7c24b8e6a84b7096c3b68fdf179f10541f7848f179d261620a83d084b726145ec83ef0ce6096c7a7841717b73d6c5978dec97b30f9424781f915f22f3e5688438930b261452a8bce930b0fcc4c28bd7970a3d7a4c2c48f087a153c0fc823303f60c4c4c24bcf83f22be67a782391d010cce01e813b159e047c05c80bf06660cf40c08af8979b125421c4bc789ae198a5e2c4d10cc52f0e0d98bb2977f0ec412381d317770b9c0d54bb58a7e147a5d9c6490bf9050608f8183028217b25d2c42907a52e8e0048a549743192421d81fd0c2e153c18986f10ddd2e6e20b83d2909b10441f746bd882a0fba205c1b5031908de11f81f8838719240fd81f90c32186c1b882370b0a0d5422787870f621af442685f90bf6070c2054b99892a0f8a1edc49507b52e5e11c8b9585a6067a5c9c239033d295620a83f08f7b295437f91430f792e4614b8190971f06ec0cd4b8b836a066a5c2c67304b52e0611c81f896db100c1f04b6b87de0fd43c54b638866175428f46858d721a125afc33316bd0ade15b909c96bf0cf41de4b5d862607ea3e5c7cb22861bfa5a9c247039206b25a8c47f07a92d161c58174967f115c59dc07b00a52cce24b8a0e966306b4322863f09a209e4877476d83f607e418982330ed926064c085fa965f07040c64b2d83660632591c75f07dd28ae0fc84390c3608cc5154b2186d21c3258fc1b1163708cc0fc4b1987ea123c1f74aff8466191c3204afd83a206b257cc30907792bde228843895eb06340fc81b3046606b2574c35f04592b762fc86470c792b66247843895af10e41fa8ad1889a0f42567c03d0276048a563c417000e00d255ac45708711db64c286450a9e1db250ec291032127ae24b83e28fcb04ec05f477d86f61df2193c54f064d0dce0bc837289cb0d8c27247d982f644220b1c17d02c513ae0bd84ea8f5f02043d747cf8602435a3e1c62913d51cd60bd87348f771c8c89d47b9810228723bfc0811a5d1cbe299872e81df0c3407744e38e46138a392c7250efd119604084648f6b1cac88747b3860e42aa3c4c72b21791b2639286c8826f05ec09b413582f604d2099c17b02651c6639087188e371c8438d47178e421c5a362c7250d89020e0bf808280ff05fc03f464d8e4e193232ac7270ca903860be80e081bb05f406e40df82fa037a37fc7230dfd1c0e39187028e031c8c38046518e4e19423bdc7890ef51d763c4875c8f231ee43c847618f721d823cec7c30f391e5e3e18796813f1f3c04f47a78f9e1e9a3d0c7cf0f411dd63e787748f571f643d547958fb21e523d4c7e50f51173e3dd85ce8f631ed42e747858f66) (q (ReplayFast.packedGroup 6 0x2a2c03c85e50bbe1d1c336878f9ad613fc50b474799fa0ed41d382e516e234fa0f3c1e7033319cc33781988e7b07e469a4199876a0e9c172906b064e17942eb819903f234da193c043068608120f3c15503ce19c418c41e7876a0e9c171815502361cac0f386b50e7a0c9a3a0c43f0add1cf66a38caf059a342a193c72d0e56290c520862b14760f94304883f1471079e2f285d71b56066628f86c680c3046c0cc8009000e01841df81550e5a1ca4313849d0e5617a42f285df0bae13fc3a3874103ce29d453b8a790e7a29ec25b843f07ce29cc3048a570db617c46db41e78bd217941dc83b5064e08440f3913908661e3c686824118d11e3e396872b0ab618b45d88a130bee2d5a3a0c5df077e179403084ff023606641da8007212e002400081550e5a1ca431385e9075e1d0405e80b914fe294c89c84331b4224ac193821114460b0a3a3c5df077e179403084ff023606641da8007212e00240aa872d0bd2175c1d783a70cde19cc173851f054205943a38741017a0b0c531821122720c9c21986c7125636d23a3caf10c5a28f23a0cda909ce323a39ec72d14f629d43158a64833306643a4473787e21acc09744098cf628ba18ccdab0e1e36b20ccc19906321ca439687af0c4d0c9e1dc83b5075e0e9c840903b19e90c662ef86730e521cb4313819908ee05541d783a7000601140238443029e0d2c18c87471b590c66396873f064e1d042044199877e1cb439486270bd2177c8aa848480c30efc0aa872d0e52189c08d849d0bd2177c2eb83af074e19ac33686690e7a12142b78217044601841a38319159e066400185e90bae0ed41d38009096e0bac39b473d8e521cb431384770cd219b433583bf02aa046c1dc83b5075e0e9c39e8227008e000c003800905d60a843c7816486330ed41d782c106311e3e2f485e507720ed461981e7227210cc43187928e7b1ca4396862708ee19a4336866b077e055408d849d04221cf42f787c305421e3a3e1c5e90bca0024325843307de1ebe22080028e7b1cf43c7800917fa02443c9cdb70e1e36d23c7c3af074e0d1c3948c3302ca1e3c51b8a450dba07e469d478f9402249a39ec2c9198e0a8239bc8ff11cd055624e8da4825f17942eb851e82371274396872b0236182c0d9812f02aa344c39e873703391cf633887928e6f344c5088dc488cb25b483b41558102046c1dc83af17fa1cdc113412f823602041dc83af0e7a04bc08d872d0e5618243c7860b03660fd43e683df093a046c396872b0c1606cc3c7873d02aa1ebc3e685e90bae12cc2328a2d0f851f3639f8495033634023e1c4650f9a36223d7c72b0e5a182c30480810bd2179421781e319c11cf608d815501021ebc840873d11691ebe39b808107720ed41d783a719ea08dc62a47378e5a046c39487370e991e3e0aa811b1aea1cf63e190768e6708ec0cd411b82aa17a424e85d7096602041dc83af0236349c6ca873d044e1ccc3258c231a091cce6ba8d8f0bd21794600843108061cca39ec7af0e5a1ca439b411b893a046c6d880810f5e17a42eb815509661e3c0008c6f12da215452d91190e7a33dc50089e08e7b127400680811a660ee41d7822717021cf252dc72d0e521cdc024478f82361e3c00147eb948e1faa3c7c49d1b621ebc2f485d702aa12cc0408c6f12da21540028a010f1e43144f0485598de36c46c085e90bca0ee42188c0b011e0f44201848110aa01ec6204a498a9e0c4c377411b8236285639f8495116b07e4526411b8bd2179424e85d702aa12cc50a873308621ebc040872d0e520ee41d7811b0c4e1204113877f108308ec685864b839a33da08dc7af0bd2179424e85d702aa12cc50a873308620034040872d0e561ca438f8a7114d629bc5368a5b13c2192c862802f0062210445a817f05fa14e4516811b14d229241aa8375073a217c06f809301c129a669d831303f9046e3948a6f14e20ebc1d386dd0db62924534834b0236000a516c5e9093a175c0aa84b301021cb439481f90c4e19ac69a8481217628b252dc08114b528560aa85e9093a175c259808107ea2a1424a8a150f1e296e0fc8d30942b020450a8d31047e31a250ac5e9093a175c0aa84b314b62a1424a83f50f5e020452c8a150c5a2e343e08d3b047e31da675c44d08712e36395872d173a020439485e50bae189c33584810cde42ec28d8ab3171a19ec34e8dc8950b0fd42f4849d0bae0554259872d0e5635ec542878f142a18b45ce8ceb0cd6360c3378cf98d723612675c081075e0e9c6c4870f0f1a36143388346950b293439f81f88f731cfc396872b150a18ac54547af8bca17a4216849d0bae055425987af0e661ee40fc85e50bd210b424e85d702aa12cc3d787330f72177c11f8ceb18ba0fec6344cf1890a189a675c5e50bd210b424e85d702aa12cc3d787330f7208fc63147af82aa12746b48d951b0236c41fd87af19e20f14229822318811ebe24e87af031933861dc83af044d1ebe0db81c10366344c67b8c0a853f010423b844682ab33bc67085e50bd2419c216849d0e5a1ca4313844d08ee05546758733053e33dc3d78cf299ef00140d64a5992561cfc3d24155875e02041dc82270bca17a42168155053e1ccc1e28d688e671cb4399873f14b218ac52e415582aa33ae6b48d8113b636c20aac1cd036602046758d311a1a05540cd4ceb839a) (ReplayFast.packedGroup 6 0x19ac33786f79b761ae46de446187720ed423046f587ea0bdc22683d10ae91b1622881f9087a1e4c39f8d688aeb03042ba85ab9b3a11446b845758b561144335866f0aea35aa2d5c66b0cde365c2bac6b922c50bce6ce866f0cd60bca230c3ef000e4522179c83f1b310306060807d08c21b6c17982f788763632179c461018201f436d86d90e5a1cac179892717950bce23088b5089a1bcc060807d0db61b641fa85df0bae0ebc1d383d105e603cc2ba89fb06960d240ff849d0ce219b48b1870f1b850bce1fa80c1089a11841e8807d05e616ac17b807d0f82356a17bc8b507ea0304226846107a201f4179871122c61bcc22886691b2d0bce45a83f5089a11841e886c50a6a130437a871f0f060bcc84582f68d8b2f842288be285ef177c36c85d707ea030445a807d08c21b6c37a86f70ade1134396897b07a204dc22e84571ab50bce45a84610dea14d438f84c10f6e17dc22686f3018201f436d86d907ea1cb42f285df0bae0bcc2b783d122c61a7428f8bb885e71f4c36c85df0bae1a6c36282fd05e60bdc2b7872d076a0ebc4ee89fb11f22bec56180af050e1dda230c8b5018218620f3c6db0dba018439687c1091e079c0fe886f1b7103066c683f50bea17c43d780c1116a17c432486f30f861b6c33c86d9075e0e9c23086d90bbe175c2b787cc8f871b642ef85d7075e0e9c33c866d068e15bc3e146799a6a21546e140c1916a19243798615010223fc4bc8dc5018219e46898a11033919e600481b107e20b2433c40c1810217a42eb86b3018125e656c911a91ff25e424e9045046619a447f49798cd2370a352c70f0d49094e129811a8f73123c12987b88f5f36341fa87af025d23fe0cd8d148f5f1ebc45ac0611b451ebe2f786490c3a1134228845707a235a461787af1a42215604887928f5f0ee41da820f208a07a23c9c72d03f2260c21e478f832608a2230c66d068d018623080611b191d3e19081fc80c31e4c03091130e9b113456c43c3836e066a097c3f50e561ca43a785f50be2289a030c12f07ea018488d82538d660fba0aac5e90bae12d2097c0610e5a1ca41dc83af074e055409781090102189c240822717fa09420d1c29d031d04be0978da082ab04bc45a81550f1e34c20aac8b500c20ee41d381550e9a094c88d9113091e11341e290771ab10556889844d0e561cb43058061116a1ebc0d09117078a2c7c690412f88c21cb439485e90bbe25e410b8cf112f22154230812f13920f0c2f788ff0422020423080610bd2175c1dc83b503d207c482281a302a9215642a89789393177c2eb866f0add25e63c78d2e924f177c2eb856e91ff14346d648e79a3a026c650412f825e36b42f7872b07720ed41d78dab0cd636a435c878f1a5e02041088673116a33b41618d47052e2a8c20b8c0303e207044f448b588c217a42ef9113042e1212097c78f025d20fe35c8d968a1b20fc28647af80c20ee41d38250825f04bc03087af0102080486f800322361aca286c50d0e9627fa42ac1ff00c120fe396872b0e5220fc3a586db167a2d042f989f8907f1ca44fd87cd0be6287c36e89f68f9b1cac3948bd10dba2cda3d7c06107720e9c3d782568f871cac5e9874b16851ebe889844d0e5a18f424784610872349a361c6c3087104be3c980610f5e445c09783f08f5f1b6423080610e52177c2eb81ff0ade1f0c3a587ae8f871ca45868b670dba2d923d7cb110db62c3a3c9c77f0f1f2c6c03047479b620fec6c04461a0ce1184677806104661cb43948627089a33ca230c0610e860ee41d384610e521cb431383af08ee0ee4113804700c21d0c35980028e871cb439ec4ad0c791ace1dc83a7001209621e1c06103fe0f0a33ec2410335102600383f083cf07f439f843c8333450c3c1411b8f721cb439589c881231d2c0fd40618122046c3a181090e521cb4313846f00c200240d6849d0bd2175c1dc83b5042207c40aac417018312dc1f7409182aa0244394872d0c4e1d0c237844d0e7e10e4693823f18c90186048806102aa17a42f285df0bae030467e824118b90306394872d0c4e11bc0aa80910e7e113406084391a09030608d810902aa024411d87290e5a189c23780c11a4e0844826818d19cd0306394872d0c4e0554048873f19d5024639687290c4e046c39580c10012331c0d68743021212040f3807d00f22a2c04881991b6610244bc41e783ce055433e866b0cd20c6233ec11b01820024663873708131d0c08d8109018200240d683b9076a105c0f882110e79079e3a1811b018200240d68cc70e5a1ca4313872b0cee1d1c33886b314c60fc41e581e7151228cc33e8a7883cf079c204474782aa1d1c18c4409881229da3a3c6770e521cb431387430236030466382c9001206b43398a631b56042439587290e8e1e3c544474782121d1c3c7c6b91b411d1e39581e714ee0f2c1f886798a161aa20f3c67903cd1d0e0308d6283cf19fc51841998cee19ec51a828914c50306030872b0bca177c0f3807915160304334878f023604246d081090e562a2c03e83b9076a1e4a060c72b03ce2a2c03e806102360ee41da80c11ada04243c98db48183066439581e7151601f403087290e5a189c08d83b9076a1d1c23781090e8603043c9c5f30be2279c63e8a5c8e87177c2eb866d0ade36a43958a8b00f219ec35c8a351b6e0a2c3a147478e56)))) (q (q (ReplayFast.packedGroup 6 0x32dc63782d302ca01aa24ec72d0e5601b430581b3032e15d40408ca1209628a469b406d8aea01b4040811b1a6101b60cb8d8d0bd217942eb83b9076a0e9c003909702ea023c0f7849d07ea0f9c1f4853505d617c40368c4f17e631cc0dd82d3131227bc06588a880db0ed41d381970a6a0bac35987d700da06ec2958c1080db2634505806d10751ace1da83a7032e0bac2f290970d661b045fb8cbb03761a842ff46c185a603540668c110376223a359c72d0e56059457589ed0be62bb20b2c1650e56126c425869d223637122f8c3b5074e065c29a82eb0bae05d439583b9075e31a46588db5133e0b4c0b288490d3a212a24ecda1032e127429a83eb07720ed400381ef0be1113e17983b9076a001c0f785d7074e05d4359844f1256337c6378071131517c6396863d089e369224ec5e50bae147c1dc83b5032e001c0f785d7074e05d42f483af07da12dc2f88cb11b6a127416986bf8466067a2f8c3b5074e065c17580c10ed626944318cbb182203540dd898a8aeb1cb41dc83b5074e07cc2ba85f1222e001c0fc903d0c861d541f590c903de14d41758691047231a44d28c728d2334344d28d168cf31cb439485ab14dd17c62ba81f307720e9c128914b207a07e22d5c4390c2a29aa2bac1f3075e0ee403082291b1a17a42f28009000a2ff408d8d7b086231a46d784970872113422883d11ac914d639583b5074e441435a450d967203dc4bf44b38086049222ac4530871113e1f786b314b1101e00481ae87ff0a443f243db80fa185403c4341846633da150c6db136105560238204825f0104238844682371cb408d81550c79046e2f485d709660d04097811b116a03042f7872d0bca0a8421883d1089a0f6c20385ef0bd2179421883d1089a14321edc0610e5a1ca452689a91b022da42ba8b4e85430204030872d07720e9c29a82a1149a26a46c08c6304ae126c3bb42a185420ffc1ef42a188aa113c030872d0e561ca438f83b9075e192424a807d173a2e7c36086bf0cf61bec55982290326283487483db04ba0dfc15085a717be1e1a2bac6f30e7e2e8488e45358a6a360421c849b18c514d65e6850d88720ffe24b8c6e868317bc2f485e507fe10c408d8081068234d46c188b50a1a370c24a82a121d114360408d350e5218a433c81fb0f2629246e543ff868204bc08d8ad107fe360a203c649092a2d3a1ffc72d0872123c24a863d1b8504be08d88b5068203042f780610e5a17a42f285df090610b40978d6b08a22d1c32489791b8504be2f485df00c2120c2f285ef085a020409784511a421ca4362854f03f60c4c3a586ef0b5504be030872d0e561ca41dc83af168e2d2c5a4867b0be604bc54e434180c2368c3bf811b01021cb41d783a70cd219ac3368347068218f431f848f046610f40fe874b1b590d062ef85d70ade17bc03085e909661d8c1a08649092a1e346d643418bae179428d89df0eb6371a150c06107720ebc1198841045104be3c789fc8237030408d848f025e36640308d910e5a18f46ca86490bf201f435c870f1b2e19ac6ce412f8236123c04080611b22030439685df0bae0ebc1d3866f0ce218f46ce83470ade36545e1850c823703041ef8d7481831cb42f485d70182232c060808107720e9c09785e90bae12cc150825702350a8606083f50bde1d1c6ca8d6907a2113421c825392da31ba08bc00907e103060608dad07ea1cb42f285d704a618fc33782a1222e045a150c2530cde19cc45a812f07ea0ed41d3904505ca0a842f780610e5a1cac39485e90bbe0ee41da8b051602218c30a81e915c6083c24442539b4a04bc1fa85e90bae12dc12942f38bde11843d242cb85a21aa2097c0c100c21c4417983ff0be201f437a85a30bee03041fa85ef0e3e0ee41da82cb06822fb468d853503de3054097857b080d14d66ce80070d222b641f743418a9e1ca4377866f0bde41ac39685e90bae0ed41d3834105ca0a844f884610e6e12da165c6f50a9e0b2c060857505e60ffc37a85ef07ea0ee41da8d9d1a3614d423081ef091e10e4348c44d0e7616aa29acbed0be201f42d180610e3e04bc2bd8407182a001c891820f0e72186a203c5350bee101c3db819b033a1fb41bf87c28aeb1bd417985ef07720ed40f4812f0af60ffc2f8807d0b46030403085e90bbe1d34003883f0aea1cec348886d091115d617985ef07720ed40f485f70be2018439685e90bbe120c2ba8a068e9b17c429a85f70e5a1c7c2f483b9011e20f40bf84c90f6e1fb439685e90772023c41e807d0bca175c1da83a702ea425c4c888ad0702004438d8bfb0cfa2fca39bc72d07720e9c128863e85e71f043a683ff07ea00241f7848f0dea153c060873704661ebc179483f80c21c423d7c729107e1bbc335866f06261ebc0fe8d36907f0fd460a840508722b446b8473787fe00240d883f50e6d1f061ff83f500121f041f747c38d3e1c623a6c3f507fe00243a683ef0f821f0a3e9c04d13551f0e1d783b900c208a23e0c5e90bae411425b474d80c207344fa819487ff0ffc337874c8eef08fc535474d818236b21ffc0c11b5a1cb433587770f5e36641ff90750e9a18f23d7c6b91b511dde67c8d8287ff17a42eb84b30be201f437a85a30a6a030439687290e3e2fac6cc8d851b8a416c1ff8b9f0af618dc3db837f0fda1c6237ac0c100c21bd4388cdc100c2) (ReplayFast.packedGroup 6 0x164c1e9484b8e7e308433248498cce3084877484180121d1c1f9853d086520fe13785750e7e1d1a41ec2fb0d31022613980889077073c3e886530116137430647d7839e1f4432982190c1a137404747d1839a001460287cd832a06bc1c482ff00c11f0e21983f08f731ee43e1849b093e3e8a3e1cfb7092e3ea23d7c2070f5d1f06102820d040e092403647b99cfa39cc24a8e748f67073c18581948f5f08340e781ff03560e0c0ca82ff00d91e962688207042243ba232c59908c91e4e2a4854507a51e3e1c4838302a91e3622786ee8f17011c3bb871e8f1318f4322826f21dd1dfe2d880790a7a14ec1e94341868216dc1e9853b00f11dde1ea844907a2150c2d9858b099e01e23b5c71f149e1da61f783f30dcf16c4373476388a60f123adc1990dfd1d561a181228e9b166c28a474b8b2e14520efc1df03291d2620283c48e8f00241f7474380f6006a39fc4db0cc91ce60e6872a8e6f3e9c1fe8fa08e5b164c03c472b86c60652394c00907e51c7e02384468917133425b448789161774243471187fa0f120d4c00503aa06a237dc0db00391bde1af82048deb076467b46e78a7a0d32360c009035a1b0410246c788da104c03c46c5801205540d686c187061ace18085f88d430e2c34fc5b902e91a461c586798b7605d2327c38702e917ee2dd86448bf309c41af806c8be30c0403645ed89ce0f1a2f4c1cf0c1d179626d84308baf061c0c280050bad177e0c08183067e04722ebc1cd006516ae0c18185190915d6268863b04de19922adc3fb0bf914d61f086a1033914ae35887bc8a4714fc36a451b8a76147a272c30f0f111276053852d01b904ce0268132892311bc223446586d2189438544618a9a03b2227c66b0e190fae2a686d687cf12041e843db8cae18f21dec6570c810ee60348273011d0ed605f80b90612425a1d7c04108ea111a1d3c1d705ba06ba030c06119310cce0308332828301840a0434f80c22d7a1a6c0610c9d0d06030849085ef018427241e780c243820c5c0610f65020603090fc80f301842f6406d80c20ef2035c34d073e0d3a030c079075e01ac04082f70e5a1ca46a380610c7e08cc0fe8313063e1bbc2b68cd480c301e40f38d770bae1794040866f0a3619ac6d480611b4636ac0c58da10d721cb439583b5074e369403685fb0bf22f040d983f508060f644d28c0321d20d0417241e780f20ebc3358da900c2368c17b866f1b56062c6d086b903ce369403685f907ea1ee4874823f18cd062e395872d0c1606cc03c866b1b5202043378dab1a8e062c6768bfd1a161da40ce43af81020ee41da83af074e0f6c8368c9487b701e4501806a85ef239c040c67300f301ac03c82f701010c6634e83e285ef01e43968b1b0c7d02063a1877e80fb1134247844680f301e46d6806101021cb439483b9075e0e9c6978da31b4a0bdc33486711b520d1c6a386f306422cf4316825714a101e603c8dad00c202041dc83af00fa34bc6d186f31b5219b46a3832104522ff481e81f680fb368403e806d80c201b46d1408180d61cb439585df0bae0ee41da83a70102011c0f383190e9219c412c8a230ae6293c00190df000e18240f78da105ee156a18cc06b008e428404042f786323692179c50d13a9094e07c895683cf1d0c0354165891e0f7a035c06b195d04c62d78381220104260658ae08183259c4de80f7162901ae04d806b20d236b2036c6491b4901ae035806d0212358c6c6806b0e5a1cac30483f50f1622d2048ca470fa101ae06080911a5e01ac0b040c19b1a030403083b9076a0ebc1d38da320ae30e2060c0610bd2177c2448d8d0e5a1ca41dc83b5075e0e9c6d08da31872115c09886db1706192421c80c11b49024604886d90bbe175c2b782f700c205941ed8da282cb05946d08d8d00c2079c18983210f9a352c33686710ded079e0f386e682cb363403583b9076a0ebc1d38457187207ec1dc83b5075e0e9c19291191929046e19281fc81831cb4247863c80db01b40408d8d0bd2175c25a911b0182046c0b28a4d08ca315a0b2c081032e0ee41d3825100c21cb4394903d20ee29bc2d58d7c8237363450a8252818302042f485d7096a046c6c6886507cd01b62f485d7096a046c0368d0d02ca030417943e79b6201846d78d3107720e9c6348257047e19e2179c061023636bc6c68af71ac90306030808107720ebc060822882cb046c6bd8d8d092e31a2060c08107720e9c0b280c10c95059608d8d7b1b1a17a42f2843107a211346138c688183446c12b406d80da34040308d11074e0ee40408d8d04a231548a58497140219e2036c081075e0ee403080c080d701841dc83b5075e0e9c2ba806b00da020408d8cf51a6203065fe822880db01ac396872b001201b429a83eb07d2182468680c12236113a036c06b001231542f483b9000e023c2eb83a702ea1cb439583b505d6345c03683eb07d218242308d0d01820bcc2ad88630d3e216a036c06b0012345c1da83a705d631546c6872d0e5601b4305869107ce267c24d911b1a2501b603580091a2e0ed41d382eb18aa001c6c6872d077207bc3aa899f2282126c3218d1280d73634030872d0e5617a42ef819700da182c304849d02120f9c1f488fd2282120c29a864300d631cc6de8dc522c6090424d8a5e80d70ed41d381970a6a0bac39686430bae05d44cf86c70a46)) (q (ReplayFast.packedGroup 6 0x41c007812901fa04a400781810306040c484401595a6037a007c183001e255409481810201003e09480f500fe00544fc800e802b060409480f501ee020c3938723002a18844ea407f830e060409480f501ee20cc13380150106188c4de804d0c4227b416c835313d2184c1d983ad0dde03ec2718c470fbe085c11186f91a7204e4502831f014226741bb8d54801f060409480f501ee0d4c4f4817703060eb42f0800f0b82171c29985390a6e271c13189b513f6124c45789f10db226bc3498708801f060409480f501ee27a40418613030601fc17882fd05ea269c131899d0926030416c89ed0dde26bc27187df0faa430c09585a713961ac40078715002904ae0c38181025203d407b883302ee1edc2658719002a1a6c00740c18bce0eb42f085310d2a19bc384407f830e060409480f501ee20cc1a989e90106184c2f38177030617ac3a288af073a291c3f0885f122a26d4227807f025a1e1c4f685870256160c06080e1138e187c00683cb002a10cc2f78168825b04a407a80f7030226d41a980830c2616fc0968651002a12fc3108082825b060409480f501ee17640c185eb0c5212844e184b907ca272c2d3849280ff05dc07a8353089e22bc3f087451592061c0c0812901ee20cc0418613030604b403f85bf009a030431284bf85b203ec380444f830e060409480f501ee20cc0418183098a132c0608623002904b63a28787159204b403f43818b121c0a07ac129030203d44d642f98f4213ba0b4c267099605a2179c4c5009a1e0c3ca8462802b06040c1897b01ee2742007c181030604a424985e707661b544f48083030e061432b86030c0200ec17c82f3001e005442c42f98302060c49280f7131d0bce6098c0f0e1e3022131c12904c62cda16cc1290302060c17942a181ee24ea131c181030625f2129c0410891058e32b863e82bf032417882d882bb1c3c355415b808211dc224415982b21b7c36d885282b321443708870826315ec36f855e825306040c181210251020e0c081830242020c094c3a5075a0ecc1db8c9481f703ec36f86dd13ad03ee15089ac810703ec083808281f7020c0c0818301f603f448440fb8206020e0c0818301f626b41c0818301f625540c089ad0bd60edc0948b350cc604c4286835b0b1218a40c288d101062cdc29c82fd04c6061c427825302ee124c2d7871b0fda1fbc3db88af097e097c58e863b1495055e3e586c882630eb42f081308253061407d88d101062cdc131818312aa061c4278181135a05dc1d685e102521434098c44f0e1504a6133853905fa0d6c094815f02ba05641ce892d10be274a094c35b0b12132c133853905fa1e1c2e7815b02ae2c0c47b812902c5020e13180fb030a23440c18955030e213c0c089ad04a6179c1d98177075a17844fa808305f20bd44fb8a9b13ce2cd424984cb0b5e1a5c38686d309ca143434d8b0d0b1214dc0984697830a23440c18955030226b40bb86770d2e1a54593850d0b0614cc3ad426381f606044d6825303060eb42f0872317de113c286408381f628044fa8263030a23440c18955030e213c0c089ad04a6179c1d98177075a0edc1ce90eb0f9224b442f891522861d9c58689ff13ee003c3978b2713fa1b5c2f78601038e2cd40c484cb0106012c11849ff81f628044fa8263030e213c12989e713fe132c59a4a01830226b40c183818702124a4fac18301f625540c089ad075a17841ab835b153627d428649ff830a23440c18955030e213c0c089ad0bce05dc1ce90eb10be450c48a8b0d09ca27f459385830a6602a43c3815901b9245642f892d0a6e24524fec6770d2614342c486fe84c7061c427826304ce27dc4f38b3493f7179c0c082f905ea263c4ce869709c927c62f383b303021fbc3f087190d361b4c33b869313e127e60c0818306ea124a4fac6950e191c560c0818301ee124c0c3883309960d4c2f383b302ee14c436a87bd13da275437785ef0cee373437f87dd0fbe291c3db87150a4927c637f89d4922b004426480e10252020a07dc0fb0302060c080c101122927be3c285138f4e144a4e9c8f7025203724bec97d01ee274a4f6c0f70b1227524f4c1810306061444f80f7110d279e2f583b70c0643ba129c1810306124c2f083ad0db21c2c4d78253030226b40c180f512a926be0c081830dc21b7417942538302060c36d8253135d2786454807893bf09a411847c3934a1f0a485c17b02fe05e4404802d121527761fd83e081e30c24059854701e1272608685918b22053a4d8c0670e9926ae2a384fe935311bc22449a587e2133c1f9499f86d226461348226931b1124266844a931716342444409882e10222f8c33f00860abc1478a23032a09a41c4820d0be1262627080be8d670e0c35981949307104c1e9497f892216cc2244979882a18324b6c1cf0c190ac6158819492af001c1f9492b8de61872493c303035d23fe18382ff035d23f6157819491f304742c8851491cf107c00383ee9197182c306854906161a343698671058908be019803909ba1bf2115c22b075608ba45ac2ff032922b601c80330a7a137403c452584ce132c2d645218a4a174c29048a98a8614ec1f8486f8ba2177425b486d8b2215ca432c221043601b2431c219043e01b242dc46f07a20f54313841308221654347822100f21c2425586eb088921561f2834107a2) (q (ReplayFast.packedGroup 6 0xf040ca8c8919c60a543368d3c8baf05ec0bf8179007e175c5a188088baf0c0c1048081007e0c0c3368669040a2c1c1c482e4858319b418182c10bae19a41744b6996d205ec0bf8179003e0ddc4044b6982c21aec5afc17b02fe05e440480030b362d7a5b2c3d307aa0fd4013890b0b36000c02f8b5f8086052a5a4c36700da09c45a44b5784e2335a5a7c5970a052d261398032968f05f40bc8c2511252d0e00f8002968305f40bd888711161b6c446492585fe249259ec1cf03292ce600e83c701b2138405e4859816e02f42cb814e90a7214c42c41d3848e074c0d54b37816603b259ace671d16156474b4a6d849a29b2593cf1d1fca15647ec4b1d84ea18fa4f0c9e109712c56023833504920812588c0470f812c367b28f110ab23d5a31dc4d10c763342582c62318b11de652387789607010c1b3811c96033d3c57dcead09ce3d82578d0ed0ae52bb61398063046109ee13d808c95d70e24137806c95c712c431e4ae180d2134c1dc4ad38cae2b463138ac986d22b0e2ca87089567162c29d8aa38b6201e254ec45308752a6e26d862695170d1c1c3811e951316dc25b472d87a60f4429d872c950b16d40914a7b9e8a026c76e4a7988e20f4253bc239047e3d7a53ac269135929ce11c82411ed9284e15f81948a63169c2984539807a14e22ebc0050bad267629d899c8c97001432540ef8bc603ba1bcc72306f127ee0228a12936b01144fd49ad824a0e3412c4539936a15a44d6441d8a9614e21a6c41d069929c609d811c936b26b42b189b494df15b456747a58f4a18fa536c24500d929ae25683ee94d310140e0874294cb12b41f94a63883e183a52fc4db18b129764738507083e07642db8bb50c1d22d60ec88b4877b123c1de4a57a12e176c0a74a419482290a4e2c6570c1103de592896f01ee2712521c3df1486066a4fcc3fb13f1175e39c85d7039a081c52b4a5ba1220caa52cc6a90c9b0fd461e44c7839e06ba1cbc4c7081a0e5c3264a4d89ae293252bc4cb00d929463078a4d84f2198a525d1430e05292635c8680948b195c3064a43836632fa520c6470c6d28f6106909f00d903ae050800d01b603aa2c7c58f0c4d28ee11f81fc8d270e942f083ad06921a4a168c2cd05a23d8a51cc0e1146f1d443f7414786c6051c39780ba8c97175c3254a3584961432519c2bf032a187437886990cd2181c64d464b8e72192c0e681af032a09a41c488ff00d91f3660281cf0f9928c626a8840945f23fc0304a2d848201da165c6b9059528a62738eae944f0d8c47f82c094471d743d142bd857a1a6250fc49b1fdd285e24d843c942b12c41f94a138ada112242fc24310bd0bce2c382f290bf092442f49ad889626b42244a1187120942373c44b088e10fe21f87470dce1ca2506c41d0a2e0fc2505c1ff0c7d281e19d8204940b117402a4a0386ce0522500c27521dd1f863a887e093ff44943e349fd88ba276a4fdc56d089527e61ef807d13b527de166879e93eb06c418081ac93e30ff41ef45ed87fa17b24f6c4e7204127464e8803293d30ff470949e7836e07046f649d784da01b24eac2db0361274e12581b093a303a4076854b006d272e2858728938f0fd4247874693870fd42858116937b04ec05c49b5808211d403c84a5088d26c62ee8593077126be22584470b6216342b949ad895611d24d3c3630451267600085410a7a02e402b8034932b026c72e4993848e06aa4c7c1d7035525fe1fe878092fb394c4bdc0931cbd255612781b0925b120c1dc4925870601b223ac46b08e90a861fe83e0820b0e0c49240f981f2041448380ff1339041608282a081f324c454d80f9132924961c28cc6922b17744378840921311445e648f78ab210ea468c3850361217e03682dd10bd22d600281ae915f001442fc1d5035d216654a8993019622da429c8531336032445f485381aa033444940eb81d622f2428c1ab109f0e340ba483b8952196432047d7846606aa34bc6970fa3396c04c8e648f97026c04b8e4e8f6b092c37b4787844a0874036477d813639da3bbce770edb026c72f4767849606b23adc4ad08961da42234745847639ba39ac26904b11cbe2c5859308911c9e0db904a81df12a43b684190cb6239c07790970622184238ac54101791be602084a708d6111a363c48f11cd1b16164819c8a0f001c20f83f08a0b141c2ed85048d8308cc1e146ab864207ea34bc09d1ccd1a56119864488eb11d403c46938ae6003a328ce670bbf026472f45c79ca6139c74945c1998a13fa2dfd097213214e62a083ec8a6b09bc12842f382fe0bca298c7210ef9050601e81408a5720ec0c387d68a371044363450d8d82331a275c777088d0de61ad84ea820f1334083415f86f2057a272c3011169138e237897e8267161c099449d85ea1272265c249035912fe3628cc683db1c8c39a40c1861e03020f5c1ed076207aa259c30301d912862d8851a88c3092c322444f867e12ca077c18501dd0fae2c484e2873b0c3c3da437786ce26c21a9c5d70fa10bf602185de85b31524272426786220faa131c53f0a550986188846082d314d42ff4139880a0f1a096c4d3011904ae02384488253195c3054107899e0f42081c3a307620b8a080c50f07c103f61d483ab206503ee2c7870881eb09a412840c18a8a1ed2041c2610b5901fe135838903420942007c129001e) (ReplayFast.packedGroup 6 0x73466b87cf0c4a2094098882c838f089c115827504e2184c31288351046099441685f50f8a0f043c8840e82e70e6c1cc85f504ca27fc0e34157828604b409e813b005e07cc0a441518712275a0a4c2730292089a0a1c173005605440ca817302ae04b401781f302860d9c28a4143828609cc113415182ae0c0c0a880ec82230444001417382e6055c096817902fe03cc2e483950b8a043c4148003008a04441b3837710661454416859d10721b7c61a8d8b0aba115c3d487d50e0105ce0bc817f02ae0c0c013826101da176c2a381510a2a20bc1b583d30d32175a0abc17f02f2055c0138025003e09844158823106e17dc3078d9e82af4464096414d968619c40d682ea829300ac0578194828b2c1c12841318782316c11c8cfa825b055c181802f02fe05e41b38a53025a20b4098805d029205342ed814501d905360bf8179105220b40a680b1000620bc013882b079e0f04664831f064a34f43398d6e829300bc0ab8367025a05fc0bc8a53105a04c402e830302ee0e0c0408787160e09a413a82eb104a20d40a4861510721674334870c8293343c11c8c6a826307cc2e48399072a05fc0bc81490b22053c05080af016220cc2ce8827105e20e433f813110520e0c1a583450db209f46a886fe826319fc2e585c907320e542e286df0dfe1f543ed87a921621e8415184ef063e0f0460e87630261055e0be817f02f21fcc096c36700c602442ee814e8123018c37e402f9a5204b40488043007e055c0b9802e8403134c37e402f82f205f40bf87f3000200bc66e85dd06ce053a017c17902fa05fc3f9802f045d05ce0ab8d29012200fc0218047000204b40be817f071605cc2e885d50b6a16ec66d814f19b20eac1b5808d100a1bbc01a88010ff61fdc36f8a7d1b3610dc3fc41579a52024401f8043008e04b40be817b02fe05e443987f1071605cc13d888d0ba217542da85bb1112023466e8887110218ac136864318da364c24b84371afe21fc20b84848123055c0968201040602441c58d290d4205d40be817b0ba216d42dd81231102293c1a183310e162d0463a8d9b092e255c6c3415782ae0242100c32b0122018c1c58200865702441c5812d1a5205f40bb817f06ce18b4104806d060a05b4401810d06562002316c36701220e2c09681771392137c002817d02fe20041c5832b10060c1416044df80660c045a4432b87160e541c885c502fa05fc350816d0ffe03cc08588070fee1b8434e832b06c318b438c420381220e2c0968d29072a0e442e2817d02ee05fc1018217040a09a410a806d05fe0c041b089c904021fdc40084df0066001442c825901e618a440386e106561c6c316c77b0fdd137e28a85d102e90d861c5817d02f605fc10087f0840734a4048812d02fa05ec0bb817f042a085c105892506c2080c3f843618216280c66c80bc840702441c58d29042e080637e85d502e9055e1c5816c812304b40be817f02f21fcc048820104e6055c0be812d02f605e4439836102fe1fcc69481770102249418283011146223c0ff84df02fa05e445188930c26172c2e48399040622945a38725228a1b22101c61302fa05ec0bc88730b9a172c1cd83990b3a18840a788a1064e195438487bf0cee30ea0abc17d025a055a100c12d012205e40be817b10e60d840bf87f302ee09cc5768081124a077a0abc17b02f221cc0bf80630fe502460bf812d02f205f43f981771a5205ec439814b040a09b444a85cd0b960e6c1cc88a70402184c10b891106ce0c1417f83011146224c447820302ae16743108709114219dc2f9865501221b220abc17902fa0c04447830511460bfc0bf87f30b9617241cc8395114a2d1c36e815709bf17dc1cbc5a9112d080e0be817b02f221cc1b38613112a17241ca83910db2080c45286ef0e4a16443ea80f314b5080e0be817b02f221cc1b386130b9a0e6c1ca83910b3a18840a788a101e617cc32a8779065508060be8179025a05dc694817b10e605fc3f9814b12220d9c576815985fe077a0a5c38907060812096cd290296241c100839f07461e3c1c48383040a172c0bd8179001a010c01f8159005609ec096808d0c86177426c814f1216240c48b890f121a241448d85f50c5a364c61f8c6d08ae125c1cb41598142172c2e4839502f605fc0bc8809015e02c4540814f104e20bc419859b0b3a056441688390dde366c33f8c4508a613bc89686fe840305dc6948907060605ec0bf817909be0004021803f16ca2024100820306ce294c4148a8100da053c416883304e209d4105859d168620d441c86730c2a1b7c6df4b6580020c0c0158b6504022d0a5b2c02b0606000433882eb040206b25afc3c1164d2d0e0d682e292230814136836700d9241e1c5816d0086137e58383030581052e0a5838b0966174c0ba42c1a1b60b8a0a5c30318e2052a13dc4df04f50a561e08d5c829705fc0bc8295058220bc00f802d120e000c021814a920f05e4160817f105e007c0b042c1852a0b0401f85d707a6009c00142c1852a175c1e983d5005a009c5af414b82f605fc0bc82c10bba052c404891109b20f3c2eb42c185820f4c2ebcd5d1916139c6d342c182f605fc0bc882f122202341d58148852b2d945b482c10bae0d8c14a45d786ce0b065b48b6506060b042eb82950a2a176c076429582f605fc0bc88091216244448689070056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x472195c5d90d250ca622b892a81970ca456a80cb13410ca606680c913650c7e11f8a8c8567073c0d5415982b205dc137ccab04d7026c6a242618bb20eb42f083a5068e15bc007415984c20edc1d68227030e060c0abc069007a17642f081570ae20562132cccb0132328a130c16d076e0eb411382290902357a101c5d90302060c2f0811f023a0d0c2b741c5838a060c0c2820282db11340c1818502da080e05c84e1079107160e28c79013231ea100c0470006065c00541c7813232aa0e2c093012a32720bbc5ab02d905ce0048a6a82db32ac0498c8c82b3179c2ec8181075a17ac1d2800f02820d120abc5e70bb206041d685eb0bc20e94339856f001e05041a5415182922d444c18078829313cc27c8078828b039c05e413184e207ba096c70f0c6504562c985028217072c1538194820716dc28f40d780ae06c41c6806c815f076c139803a810f17e40ca40858a921ef2040c1b1000a07c202bc1af04d606c2017c547166d00b67f38ff50ab23c7a015c0af00ae00bc0bd817f02f20034042802d1012242c015827b1206245c0408201121d02060bc817b123617d40bc85cd0b960e6c1cc817d059218ac2d687c50f8e1e44892840d038a0f6406b8b93189900b604280af00ae00bc0f9839b07320e442e2817b02fe00341c5817502da17542da85bb005a020437e8811102a208440d8031004e000c4058115101e1b840858103010e09bc12b8a110c52065c38d81c5224a1fba081c5cd07360e442e2862b0b5a1fac38d4081871605d42ea80850dfa0fd4016838b02ea1a842dd895700ae00bc0f9817b02fe206440a83d918c235e40408037025a001407a880c8103318402b802f03e605ec0bf807f03b2040c406402d815e0e2c0ba86a10b76255c2da85d502da015c01781f302f605fc2f7802d004a00ac018807f10322054410881b1022203400183d90c6201146bf8d730c8610dc13c88130c4643ba016c5ef015e0e2c0b681750ba612cc35085bb12ae03cc2da85d5010a015c2e585c9072217140bd817f010200b437e8811102a208440d8027085a000c08a880f0dc2042c098808704de1994314871b0fce1eac2ae4131877e17bc05085f30c56207c38d82670fce19dc27e90cd09de205a085c303029900b6405802d123d0206350838b02ea16ec4ab85d5010a015c017817b02fe02044058923124202341ec826d18c204b448e408187ea17bc057838b02da05d42e984b30d4216ec4ab85b50baa0c0c042805702f605dc0bf85f50bee021c13d8819102a00dc40f83d9000200140408267024633fc15986b3036e3392043c6fd10390216042869102f6015c0bc80af02fe202400f817b02f205fc5c38808810b02bc02b817b02fe05e40a28149003e042c016890b07de0514098817b02f2015c057817f0292007c085890f122615040158903010a021c181802f03e60e6c1cc83910b8a00340ac8151032e33dc0e2838902ae095a0acc5ef0bee2464358852282af18a43b290c31236423c34d852082a305e40bd9119122607cc508890502a2314404c8c4c82a305dc24b82391a0601041d78aa3089504c60bd8057015e05e40bf8149003e04c20a4c8090d4220620a2c0af00ae00bc0f9817b02fe05e42858957028a00140138025003e2024408881507160f6407a8c61025a20320a2c50b12ae02bc02b817b02f2042c485890f07b204c6652911901323332096c233047233dc67f410b871644640b640af82fa015c0bd817910e60e2c0b6802f0d4222140ba85d50b7602bc01e817f0fe2021444081f30216051443a410b82fa05ec0bf87f100062c1c003802310fa0f646308103847233fa057c17b02fa05fc37e87f081030014171405782ee00bc0f980810716015c1b380af05820d9c0368269000a2bf2057c3b102b2089a02bc081071605d404080570716174c259813b02d9015e0818057015e000a081c0af01020e2c0bb84de815f02041c58395072217140be817f000a05d40b685d30b6a03cc085813b096602bc1d8808502060bac40087f7100e09f434d86e106c20ca2057c081071605b409d81750ba612cc08580f30b7616d4002802f03e617241c885c502fa05fc508806310021fec3fb88070fea1b84318871b0fce019c3d587f9086e157a040c17d02fe05e405787f300c605fc0bc817d015e1fcc01781f3026206241b3850104e6184c0a4817d02f202bc098802f09ca05fc3f9827302ee0d9c4538081112a0544448812d00420734088889f0dc2055c3398d19047231d20abc2e90cde32f404d8d52826300bc0f98131028505261cb817902fa223c0bf87f3001a05cc13d88a082870d9c113413182fe05e40be80af04e61fca057c02f025a050c05781f3027604f40a440af828602bc0ab8195072a17240a180af02f205fc4138131107202c4417867f073202840ab8189054a42c43ed87030c2604b409d802f03e6076c66b4157828602bc0bc817f104e04c441c80b1105e19fc096813d0276028401781f302ae09c4113415782f205fc4118303005e07cc2e48399072a089c11583a304d209d430988350e061f6c3ee90b1148e0a8c132827d1056009c5a14131828602bc096813d02760c0c01781f3026200c40138195133e089c1d1814c826305fc0bc8157028602c441780af025a04f409d802f03e617342e5800d1056071c1e9819504e2) (ReplayFast.packedGroup 6 0x1f1c31e8efe90170c340f7480981360a0c77a8c271cbd1f063e0809b0506276c77a47c1850a025c04d8ea3100a3b6c1418ef50fe6202477b91290f823c14005851b0d563b9a28dd09f041a146a404c45308a238a41118efc850b026c72f809701363a8c4028edb05063bd43f98809091e125c77b8045136a2c1c78284471dc611341428ee704223bf449589db1e023bcc27e8a330edd202604b809b1d46201476d82831dea1fcc1ef83f507f63bcc1e8876f089a202477384391dee011404d8b0717023b8a404cf01089a08341088efd14ce10e477b892b0c863c12402c7f301361eb477385291dc61e9c5978de48f4f010c58346a788de3bca141c09b05063b8c35385291db51a9e04d86a71dce1fcc02189e51bca084477e8e5f041e38a403d80531de62cec226845704ca3bda029c45d00a51a9e04d82831dc62e0472f4529836e0a06140819c8a23397c7828285864241ea141c09b0a22331c11985291dce0a0c14281fc8a53002489187f28a23026c00487f305920a0c8918ee68507026c00485111dfe07ec04d87f3223238a414181911db6192c8948de51dee397c03d849b047e01d2288c09b07ae18a40fd828306420c5c782866f1e0619ac78086b9136e1a1435385290b4e1c6c28887a70fd1200e03682bb027a426a400c09b1dad1fee1e883d3099a05223fbc11707ea00721cbc747022e13341cb47f5892e0f7a3f9c09b0fdf027476b42818502063a3f5c45d07911f7608f864f02451f3e01e813b159e193c08f47cd87560ec416147c7892a0f7a3e2c45d07891f064da848f19d101f61ef807d07891d56022856d0ea91efe1fd84051c151ebe201801b07bd1eae04d8ef68f53336c05c479184962cc23c5c5410171006e037801a8f0f04ec5704785a12a3a023c1c09701363a8a0c1c183051d1dfe13c830100d9008e26e8023011d103e002840e826f16241ad81368a6f0044178853701bd1dee2f1853f022e12e23bcc26d01191dae1b487068ed3267c313476587060bda3adc04d014e37423a9c30f00d91cde1af806d067608b21c0c35b07010fae0bd858903320faa302c2790c0a1cfa396c52f0782433a392c601150d1c6621283d28e1b0f0475d457d8afa1c344b1857712cd1c362bc857f12e115f62c185870afa2dd2064c0c905e2037a385c11d024201142b746ff8b3e27ba013c02721311b9e2c984d500f11b7e13a8623045a1cac11546c98a9a0c4436942f9858e02ac2c0867f05f21f6a2ecc2f50bb11ace30382d90d4319a436a469d9cd629dc7a3469586ba0e140364693832a0a3c46882f68d2300240d68407032a19ee1c4800e88eb010c23a4655892226a40c283608c8715b41a186ee8a37081c03683390a3518d60008447030a1122319c471038918c624f824100e918b634a81fc8c571524267807887e714641f946159bee0fec6fc45f98bf237dc6fc83fb1bfd17e639b85f7880610147ce45f581521cc22f9c5350c7917c60a483d2895312a403c45eb89020f522f3cd61214917865148f708bb302ac070431b862e0c6c18e8f1a8b9b167c29489cf0f0914b629687828b970c2407445c98e5226942d980788b8b0cfc03081548b5b0cc458141d58c9218d20e8c1d103aa01b22d5c4cd0b3b10841e84591800e078c5c38571883e001c01b455f87520c1c42c400f801e28ba2aec00f14d914e6007872c8293003c0a4452b801e2baa0a8c00f02a1146e0078b108a1b003c5594501801e2492043c00f010d13ae00789e081af003c06b434d801e0d3226fc00f0a7112fe0078a3c8967003c3e64475801e28d221fc00f087d10de00786e6881f003c42f440d801e11d21ecc00f0eb50eee0078786876f003c3b443b3801e17c21d7c00f10c50eb600787c0874b003c432439b801e22b21ccc00f0d650e5e0078854869f003c2954341801e1eba17ec00f10b50bde00785f884df003c3bf426b801e0d02132c00f0f150986007851a8407003c3b541e7801e12fa0e3c00f0a19071600784ea80c3003c030418b801e0d3a0c3c00f05ed061600781e68307003c0c54079801e01e2036c00f00d905de00781810d7a421400081768303104423383d082ef2acc225416d88de000424890df07a1056623783d481870f44311860c801f05b40ac80c31a8a060c0c3800f0ee205da061c0c304fa09820b6c0c319560bf413541598302030a0abc001006900fe24a89e2801f003c0b68d5e801f357c007803f13f6030a01fc1c702ae060460f803f02b10606101815882af056410181c7199e114c0e2400f838e003c1cc800f04ca0e6c137815705fa307c01fc03f072d055e0c3818302ae30a2007c00f0187071c669400f84de0e6c1d782fd1a4a0994229800f0a9e0e6c1d7826f05fa012c0c0400f85fa32ac1d98183075a0edc1d28185001e024c06183bb19050ebe1cd826f075e0bf469543af873617642f081c7198615cc095426584de0e6c68f82fd04c90e6e1cd804b03e609bc0bbc3ad076e05dc113439b83e605641ccc399186d060668f8c29153a3492061ccab030206141cd89a30186231a1cdccab0302061406780c511310e660c381830ea50e5e0c38183072d09860c08183008a098408f439782da01a21c8c67b11dd0dae0da818e84c315b4130436188de0f42101c04304050cae20a83d284c30cac0c08183075a0e941308347008a)) (q (ReplayFast.packedGroup 6 0x132438685a7093a423c3f4908d03de13044a2887f019224320f7c87d0a6624ca07bc0bb01ee175c264870d05ae1c7449a84c1126503de0f7888312c625bc4ba895b02fa22b2065c0bb04f243bc33286230bb6174c00880dd079a032c1b683bb05ee023407b81ef83de0dbc1ba8af283df2cac1bd8acc81ef0db417b83a503d200140ab8123036208cc03682150bc20c6c0fa40cb84f243bc31185db0ba6004433280dd0196008601080f70df903e645d88b9115a231207bc223077625540f440cb8176188c13c80dd001a0f342e9862903de032c01a80f302f615f400680050bb205bc108806b01f2124c07b825f0b4e0bd40538a39211d07be311827901ba055c22481b3006a001c0028b010b8a1914119819a81bb07bc0f88117074a093c32281b10b8a0004224401184f243bc31183cd0cca18a430985730ade03cc21a8045088e15d400885d903de088c11083a5001a1bf41b680bd0a2a042406585d70a620bc40b382f30bea037422f45f58b0e0d5c056875112010bce39085a7093a0bcc26085f50b0e21720b3c16702bd17d6260845e85e31d5c55f8a95117e0d6c17885f48eaf161c1ab80ad11ea1d4617a87308a631324298870d927225944bb888505f22572298c5a7093a423c3f391430a62057c16389348a6313042628810899325ac4468961127e261c17cc3c105f1032e08480cb0992258c4b7897510621272264c1090a622ea455b88e906b61322298c0cb11a20d5c12f84c985ea029c398425f91e21ff446984c90939032e0bf817b102d004630981970362001405e81f1011e088c11083a50a2a0db4008817f02f6175c40b4011821203cc065811904be0044386853117511c3616a870d05ae25da386c357015a04d475987590f2e1624587827f15b51626260879885ab24f455280dd157d004600882d50b12117c26080dd093a24fa22fcaa71086131424e40dd8782130422f849d0f36231454b875101b916265608a99127222fc55086dd01521c3216ac531156d00462c482d511d225bc433801116a90b5616387d50ee6161c4a4895305de0b522c3c67f0b0d1626298867f05ae161e05681ec8a6320c424e875b16b512762d3889884bf04240af849d16262de45b9886115be2aa4530835504bd12760b3893505ae25920b3c35b02ce239446f88c711661fe445d825f84be14c20b3c35b015207b409a867f0eae2aac44f8a9082bf2abc4718b7b12d22b94066849c821304240af85810b0625a20afc10912c616245bb41098afe16142c389728197032c39080d5211e1f9c3f487ed22861dd43b087b70fa6215c08484c1098a211c0af882a821304244df82c7132d04260af810902cd215e41889b902be2b7a418c4c1098a215a3e9c83102ce214c42282c706b223743fe87d31105211647184c111b120c64528893058e226a29bc17902fa175c44d40d58b4e16bc44e899b137620c448980111365032e06a80cb0eb6130429b475b92ea23c44358abb002300443ad40cb91b62d844b08aa70196127229bc7990f3614dc3a88b091792261c06e890081ab23945be8ae7156227044b580d509391e661e0845e8a6f1e6c3cc87510fbe0b1c4628853152e14dc422489784ea225a44cc72122051cb625787888bb309e40f445338a6617622a6c4c10afe1cb2188c54d06221b52344cef701363ec22f0c5e11f191886344866f0d1219a4310889891430f0475b42d785ae240c4b5887f128a02ac45042d792c2250c4a782d710f9240e2bf84c107821c74446894d12b202ac13f8eb08e3b1c842d3910306ea0dec4a042d785de1c741bd80cd04fe1fa43ba82d681bb02a406e48d1917a2aa449b8a9315762a7c0be858706f622b639085a70982440a453ca370e39228638e8a3701b91c761bd871c913f423406e4899a1de0eac38342d584fe0b52344c8990d121b4244cc3b1112f188487745e789820f0405585e6912b17542f1851c8d2b119c03c405780ae06c447f8694912304ec05b43e3893e0f8a447c3f107de16ac40e410387e2040c1f748898b76213a440c4d70a7121d6233814890e71e1c223486583660652319c0410c6512a625884a890c7073c50945978b2e13fa42fc1af032a19ee33d81ac90b70e0c1c5811c90ab1a541c6811c9073072c16e81aa906f1144613483587460b7c0f7483385ce0e7c162482f81323bca416c095105302647514827854e0182412c497104733ac1ea45c58bc6432a01bc1d9006d0aa615485c481bb0bc406680dc8a5b0e1417b450182fa14b21aec35d0a011f4e26287d2893b029c1ab849d15de04d2410c5b3099a01e240fc5490da520762db85388ef3141c5d2873b11ce14ec2c985b70b5601e201bccf7000a10a4863803709b22c1c02d877884a30e7c1d582509037117430e481994aa1af420a88158b6e1fea388c45d0e21204e0ad829f0b6611dc1b0810707aa150c8768078901b12b4101480989361152402c335051d1f06106819504e201b200dc01b033519ee0d3867a850b0b3c50c42838fe6025c04d8ea305063bd44028edb050a379420187c11de6202477b880d089a11bc2338efd10263c140b289b4902701141ef848f089615a40a483d31466203e4958f00901b1fcc04d88091dee01143e081c51de520262f7809701363a8c14182850f823bcc77a8de50806202422683d107aa13cc21884cf09b6) (q (ReplayFast.packedGroup 6 0xc3c3b2852d0102084403580f303120bdc1b683870cd21b542ed85230cee18a401580cb00c602ac08481f5004223c446988e9115a2372031cab91552266454f8abb0b0a16bc260889880570c3c3b2852d0cee1a6c36a85230bb61514055866b021219b40408189042201ac079802b00c6008455b8abb0d462a4a031c8f111d21a8c464402b928e25bc351897480430bd41ab80a701810056008867704f243bc31186650c52184c18781b30c42191c27083cd0cd619a433683110daa148c2ed85d3002a02ac05d810900c60bdc29683870eca19140408189042201ac07990e7005605ec08f856f095a00840b380a901920d5c05682f5018342cc09a40a990a603040548e9f1d3a156c75240c1917e231435188b6810302040f440ab86ce043402e80f880c7138413c80bb0212018c05580df01822334471858701e603fc2b988e0818302ac27080bb0212037c056835705ea030406a8b1701ba03cc07f857316fd03765a5873102be10141fe80dd1d7d037e06480c1015a0d5c4508b0f09da3b3c75987a306461d7409a40d5815a3ada064c0ad0192228446c40c9815a05ec391858707020de407987db0ae61e8427783c108b223542e688d68157138408480ab1176230c45c838107821f6c3d084e88157138408480a9019202ac56540c9815205ec27081090e4203245578aa5157e169c2a640c9815202ae616838080c7138408482790e1a132439085a700c624d449e893310ee24c4260835514961402031c72100c605f405580c112d215344af40c181560bd4163835901be1f6c00690b103e2062415240638e421384084887f10fa222c43d84c107820b1c36e8d6f033100ae386802b0d461322015c945128621e44a582f9125d005618780110c4209e487784e10cd21b542e985db0a460c443358623079a00541b683a500da0bdc0f481f106ce001401581b1004215d40ab80910ade048c0b780c08057138413c836d00da0d9c05d90ef074a07a408b82f70c460f3430981b30c8e03f407b802b015a02a4458837f118900ae264837506fe24a200ac30f002209e487786690daa174c2ed8523062219b433586230cca0054031857301ba00ac1b3814f04a604ca015c62104f243bc00884e10cd219b41878523002a19ac36a85d30bb60c4403185730eca188c1e686650c52184c0d9864701aa00ac036838b01830304064402b89c202ec309822103e200ac76640fd8a56088407e41338b8a1914295821500fd037608b82e881ab138405d82ef0c5210d4222844904a63374256815701ee05bc06a40638eca09e487784e10cca018c2b7804502660e9406e82e4826715bc022876509c20e7c1c5870b01f2043605e851481f3088c5a640dd960e07c206ac0dd0992035484787e722861e5407c80ab058e222a07cc9350b1224ca06ec17b01f100ae2708109001a00ac06e80f9815a02a407c88be81bb138408484c90e1a169c24e908f0fd242340f784c1126a02ac43f406380c60e2c1d2806d06ce03f432290e70245018e09080bd06ce1454111806303d207c40d28034802b0c3c00886210cd21b5429183110cd60052064c4e101763b3406480ab110e21fc5af887c819324d449d8b5f1265030627081270176048476680ad015222ec4608b5f117102462228447008a15ca00ac5d30bb609e4877862309c20f3433286290c2606cc32380150ae615bc0798435008a111c2ba84ad012202ec01080f7021203040bd816701ba02a406440f79d723b042ad8ed081bb05ec2bf84c5009a118c3cd875d026e04cc05682d4819305ec2bf880705e61ffa060c53102fe05f43f8402184f2199487780210ca502461b38113021a0e3c03640158c52184c06e800d05de024400a80c104be05e406440c181820a542d182c70fc6423a060c0c901be030455340c991b603061e08fe2802b0bbc0488015018223ec56282f916cd030614a82c70faa1f6c861908d211e14cc16b401585de097c5ea401184f243bc31186650c52184c187862104ce1b4436b80c10d3619c42ed85d30a7e0f3433786af0022037400680c906ce01b41b6801501ee0bbe2bb85810afe2dfa07bc09101ee097c14a82c70faa1f6c861908d0e2e423c29986db05af169c479429585ae22fc45c829501f10b5e0be82d70b8613048478aa1151e1fa4066851285af1c8424e91030b462af212fc25f211e1fa484682d702fa14cc44c84c115490b5e47a884511b20a5424e425f8b46169c5de40f781ee2f54480817995962dbc5e4817d0bcd03de39180f7118a2b145608aa7152e05f426080cd0dfd03de163867f0fb6423429988db07823f82048c0911562239406f8b88812302445578b7b11c62b9445385328123024455688e101bf14cc3f082c68123168c36d908f0fce1fa48a1908d0e020b1c1c98aab11762a4406680de802b0d9c036836d0c52184c00a8b7516f22ddc554857b0b461b6c84783590fc61c0200ac36700da0db400686290c2603dc00a80911061005600a8ba9174e2eac47487230b4605f4881401582f22ebc5db88f115e62aec2cf872302fa0bbc066801482f3169c24e908f02fa0e543f388eb11de450c36d870081ef15e42c28bac819705e40be889a819309e487786650c46176c2e9801101ba00341e686290c2615f405d80cb01ee0bdc1c3836d0a6e03240fac96312de25d4456895a8193) (ReplayFast.packedGroup 6 0x2442568447089a145a2bbc0991e2103be2568447089a024407785178b620f663af83ec81df12b421b80ef04c32fa477140ef81de02440bd83d9000e379425684470b1a0efc39e84d7091a102c1078eda8373135c31e40ef895a11cc223834d0b1a05ec3be84ad07da142c2f78447089a0f64003809101363f046fe83c901de3f1c16981b881df024422683bf0cd2145c7e2840d00f20a5471a80ef017201ec13041b987b2001c6fe84ad088e113439e8fc70c8e412c35480930c2e06e43dd447382f612b423984468ab7024c7624473895a1cf426b8788888711341e2443f971e2bfc2c04261824e01420bdc4ad088e188c39e41738de6206a048c4ad02f611142d18447000229942d880910b1605cc1ea8ef282f705ec0b984ad087e3bca0bdc6a702e712b413085770b8611bc7ed81730e5229947a780071c1206ec0ce82d3059a110c7f1417384c2170c23784ad08d205cc0bd844b008a167a0b9c2610b8611bc25685771fb614f428b817307de3f8c7a7800705a6286470443b788e611a403c4261895a170c1db844b000201141f785990ab6037413043b7895a0edc21fc1810ab61e221dbc5c3087e3a047a783b71ee217245cb8fe28b93026c221c6711f3d0ede2e183b70b910dde2c68443095a0cfc08e863d06ee04ec26b848c876f12b41db80071c1215a422185cd067e175e04d8f9e8b9b3a042268155049a05d408e837702762cec72045c98b8616342d1857301ba156c2cc45c3895a111c0228599095a11142d18447000229942d8804515e116fe04c8f248b5f20b475341678126059a2d4c6b915b9169e76389ed1fb9168e25689b50b11167e779859981323c722c4c7f30ce606622c3c09b1dc51616773809b1ed10de61bc8ee6833306647764581837617f22bfcedf01323c3a2bec3090b7d15ee7b58def171e3d122bbc4ad07b5156e20a855b07a515d631a83d08ac343ec11682750c81156e25681768a9b07240e5806c8a7f3f2429dc09b1e0914de79680991e0914ce03d863084c7098c182881f07e114c664889c3136d04561e9811507a114b613887528a4f1cbc2a1807883ab1c3c0ea42ef80120bba289c0d100ed1406063801c89df02d43a544eb841601b2136c0bd016e22a42cb4039800200e4019826d0b5113a6022856d02491376093909a899f019435d44c986d218944ef44c583a233da260c03d14e112fe2028742893b0264786449380120fbc40a83f0892313f405e44878ce61216799847f81363b6a231c49f141d117e16d806c88b32634224847300f110be0dd873281d30f3c07443eb895e01e21e7c30d124d0e7623f83ce873711c44fd4395848243a2078c0f10b960ad484c83d28727183c5268608870b06ec33e438194a218221bfc3b1075208c21bdc0931d5d0de604c8f1286eb145c1f64169880606ec0b4436f890e1224877859317490bbe2c588a905dd0db60e7840686b700241abc409082e0d5440e83ee86ab041c4264351807a04ec3e7811f0baa16ec1dc83ed210a42a21a2c3a310a90c8e2a4877a86370bfc4194311807a1e1a183c5f70c290be60008ae085eb0e8441a42ef801217220a2c2b5028907a618381e8802b005417740118c060042179c24316390bc6180876485df163441042e58a861b9a16cc207097d075e0eb86cf0c150b5e41f80ca85ab225428641eb83e207ac1808cc6858f16dc32242778a761e2a01ac27700690a9629d87148547145c03c427780f2150413b42959d66139c7cf4277811a022c13b839a84df06d4399426b9dc63d8c2878f5284cf3c0c1678eec84bf027476a41f5870a09441a241ef8ad601e20f6ce4f012a3962030c38500c107a613890e482db05b404d819981323c5a0bfc5db0bc612120bec2750cc905ee2c685b100f105e604c8f2682df026c7d2416d9d46059e04a8ed682bf026479541578b6615842528078816710a45d28c4903c602cc01d413d884e0f4c2a38034826f0994233846d04de09ac5274133827a0cbc08e410d85c20b74036410988de43d41b040ff88de124427180f681fb135c58240f98f1219146248269056a0aec2ae822c81ef0f541e884cf029103ce023816d030226a4271849102b220342c584ea81c300ec017c309005d037e2a2871881bb175439640d589ba0f42065c009035903260f1842901850306167819c817710543048545065502b6169905c815713542a4842e815312ac25281490ff609841ea40a78dde16645904081882a223a031c6e10c71013602a83c9024e2622015c38d0d3d00867808ea309ce3bca00ac5d30bb61d02008c30f002a004429386a10739005618787250cd20b62008c27921de188c3098665061e18840088677002a1a2c33586690daa148c2ed83110156008405d810900562ae455488bd153e2adc49b872306b61c0c0be84c10fbe1edc2d38aba805709e487786230c2600ac47888ef11a6220c47488dd119e1c8436e85a709820faa015c27921de188c08483cd0cca18a4309802b06a2018c5bb8b59176e25cc5d484c10e42169c05387d900960134046886880c70d4417a87030faa1f6c861908d2162018c5d5896f16aa1b740538ed31d761014070406380c625d41ba86dd0b4e1c6a031c35105ea029c0f682a306463b3a015c10912a22cac5898b2516522c2c1ab87210b4e1c0c26091430a010086345866b0cda)))) (q (q (ReplayFast.packedGroup 6 0x16243a0834d0fb21d7c73b87df1ed20c9c10a824d0f4214b23efc4970cae08e4521475f8ce639dc2c48741069a1e5433987d90cae19bc7d2866b01763e7c5c08f69064e085c10a824d1c6a14b4229875e8fb31f6473b47db80860d0c53a83268fb33f0c611819709363da40218343064e10f4134854f135901fe03f80848f2b16243ca47d58cde39fa3e9c49b08711f3e04c8e4e8f8f1de4214876f1fe11eee3bc8c968f6f06dc64847a38aba281c03647a187ea1fd23cdc49f048229023ccc2d31dd91e5e1208b8a894f065c0da84a68b2f02dc2cb80bc8a5b291429689c48f2b19cc7d84791813637923c5cc231fdd1a7e6118e168b1316243a0869f0eda1d042c4878b0d3e2e043aa87608f171fcc34fcc2b17021a7c33987551ed11e1e7b4877b970239da2c4c589099219cc3bac5850eca1dce5c0876c8ecb19cc2c28eed1cee08e43378b951f8d1d8604d8ee68eab27ec03387548ea73c540488f188c87026c76c44c993f60c9c26486428e8b1d4c0ab4581880616020abc74502ad1d6e1fe807c82af11cc0ab417782ee0caa1cac49f07291d66712845d1d1d1d5e50d8e8c8ea7178c04880f301bd05de05481768ea30fd464847458956159c52747418ce60dda39ec00717cd1cc604c8de48e5b026477f472581323bd2391c9951ce51c8624a843c8e3b06d4825471b88061f1a38bc24115191c560498e508da31d1c08185b70bc612da330c24903a1192600480808a03100c0e0850116d90d36368834c892713f4411434d869a3cac2498f211e3e3b5c28789eb1ccd124e795866106ae3c34324866d1e52124c38a8de71d4e3c8c0e081a28e2b3c8400484150d7a123c38a8ceb07991c5600484151152040a249c0091032124c6f38f2307ea17fe35c81c10bfd107e0ec86f5083e239c31d860c8e070ab414746618da2192479086611e563c347918f1d0e2a3c7c1fd87028e2b002478e870d1e262c6422981611c551c360048af48e07040476b4063847e28ec50b849b00c51b6e00487908d9f0b244db46619e4219847958f1d1e3e1b3c78f86db1e4e3b5c507848f07b51aee1fe81008cc319843248f2100123c7435d85a51e491c0659687668dff00242d246bb8dfe399c31c8f270936115435d46ff9e260d347968f2b0cda3b5c52e8de70dce0b2437f81b30342058c793815d0a16031c3fb46ff9e5614e40428f268dcf002458f46e18626063c148828e8dbb076453146db982e3b5a36acad307a9192632486d18ce20d3235dc2171c55192678886491e551a9e189828e8d470f4c4e28a4509e62f72332c44d218d192678686490cc21a9c1a68f211e5a1a8c3368f291e3e199479286f30816379c2148ba5218e138422686810c2e1adc32386088d471de46f381b50d4502ee4bc906301762f721abc00706ad1a7e3398f168c93192478e466788a62c62324c6491e5507f611d81fd00c610f2324cf110d76199c7908f0d0c923c7c34f86cf9e4a11446138e668d3f3c7c332ced705a6305c34f46498d9e3c943328ed705a619244f28de68d9f3b5c16986491bce085c473848f08aa38aa35dcf0d0d4f3c8c0db86a3a0963b5a350c45313b51a7e34a8f268ccf199c7884695833e1a2e11981628ccf3c4c5c08e668ccb00042d246618ce60d3232ec1b31489194e0da80c08c9306d40ce46398496058a0f5c24b06b6032c17981ea872f0e5c1e84591857e13f441e457183b2107c52245398196101c11982c9151a057424789ca810b2914042812887e30afc3b7803109210d5649586f3089a329a13dc417000e0fc41aa85190a71096e0f1859104b609ec2b846118752426a215c42b0cb61842318c2b503bd106e00380790952106c1f7459b89362bda21fc48f087d108e213842289a31344008405f8b36017c0a74621892a115230acf4901363b82300c5b700f110b6300842d08de199a301cbcf07a1129e6f68e13036e37a21f5c445094e0faa2fbc4db06c1179e31485e68beb0d8433045e78d3a09043a245d98ba2174c28145cd9f7a1bcc7da45c986c608b22e1c6711fe5037e06f84a08b470e8c11845999ff23fec3248ff68afb09c45744561962a01b229ec47b07a11436324812c895b17742f1850308220f4a151c5190545128620a83808847108c03c447388da1a520abc71f02ae04aa1f2c15908de0604286844507ca0d8221bc47908460f4209aca230269107624f83de81df01142b1844a817302fc2be80b8812312b4077844b00020fbc1fa8445089a0f1404840ef895a03bc00083ef14ca16c429e851f01de011433883d9869a0dde04e837581323bb21a6c8011e2d06e6395856082f73f0404e8f2481df02441df84ad088e11342c680ef198a13fc33484a107b103be2d18091095a111c22680ef135e0f62077c0910b4612b421b817b01de0ddc22383bf0b1a11cc0dc873d09ae123433a856909be0d34366860f03660dd420e8ee71e8e145e8258f8e883b098411c8e5f20963a521f6cefd01363f021bac19b04c106e625684470b1a0efc1f68375037212321f6c4ad086e168c4d783ed0c8a18f432e860114221ad21bac4ad0ad2137c1a6837486ef168c048817b01de12b4223858d089a10dc1df866d0e7a135c24685170ae601e420e89bd077e0f242e38afb17021782077c17b012203bc28b84ad088e16341df85a30ae628fc42783768a2f) (ReplayFast.packedGroup 6 0x448c0f848f9801244d2474c82d1e2d22de4748f310c8622dc1f247318e62379a47aca1f1d1107c62af81f091e715b44da811f0b761f72474c76101363bd433588b7106a23a206cc4e1017e02f409380d900a20f0400c48f1894a1ac2477c453009923ae323860c91d32e4480348e59fb220d47cf48e38ce23c0a470c7251e3d237e77e80931d8d237604d8f0091b7408c81489091fc5236624a8ab482fb05f483048d79f223e3c287810113ba05741fe8f87059222d46f848d589022822316c66d1f19135626a862c91a720d43d543e587ca3cca468cfd71c122db47ed48cf965a14e2466c8bb1d451aee7068fd90d764022464cfdf1dfe385c35d90288e5b1cb479347159dfe026c7e146cd8a1e296408044f18e2a1832246c2830fed03be077848d088d0f3627883cc8d971b2c36648c79f7e3e7c7e089fd1c69231604b87f08d97178c36584250701140e2ee85e30a05230e7df89db1f3d22ee049809b1d65175e2eb8ef288bf00240f38b150406090c0078889224e16b422f42d7800a2f9a13cc00905ae09e442543e5906a3ce2083c12f020e12e2177c3e513520bbc0ac45a3916622ea1a4c5a306910c7e18f8f3c918308cc51f431f890a0c7c3398f431db6026478686711e8228fc1198a8d093e39a245fc9df147d029e33580a69177277c118815507460d2245cc5db0ba615ba45bc4c90fe522ce023839f0756096437b44c98eaa1322366c6cd0ce922c638f8a4f0ad211ca456c045160d229e1fe841c914b301c1a6431f88fe0c7a366c5e3084a1b341c0431f863e3cca450c6f30c3121a64348f32863f19c418f489f855a426a18fc6731e623cf47a18f41063e39a244ec337051d0c7e24f831e8e2f127c38b472f88e20c440974573947e09344ef82a907520bac89344e388de26a427185730e5e0f5200dc4030376006c1ef489b9e663cbc44d8c0c887f100c21f83de9137226c5fa8f30913719c451f8f4104662e5476d4899889a24aa423cea901263b6a41ac2d108fd205600080808a3312a48428519108e18f2168c835086a09f4168809b102a379241ac283106a19242c348358eda20d42c3488f8936278a41ac893086a20d444787fa9127224c23f489588f60522449c893112a026c40a8ee2912b10d413e82d10f21224e3868760911f11d4447809b1dfe2024714488f80120582358c6b1111e3ec2207c40f14b9223e44786b106ee001c0018f1700861e1a447c88f0d620d6c7a5488f8d623d2c7cf86b106ee3c5c003885510fb446471a46dd95ea3da2358c7ab05a30b443bc8282806b105c0038409006a0fba1f9c2bf10f90b461f987fb05a21ac436e80070ccd1b765c08e248d63001c88c87f287e71fcc1f9876085a30b442c340358b6e040c2f18034881f141c45a86b10db90b463fd864b000e0ddc1a6911905a2215471642d18ff6192c1bb834d000e2bd4003911905a20fce02189e485a3215471841c7800e010c0e3840f0b5a213c44483f2806b15042ed803484cf0b441338ee2911b0264771488b87ea0b4c8258c430d51221e0d98bb2910b139c3f540fb8c4e088407d43cf879e425a441c09d1e41097e04d825e894b011c4f24419894a10643a3488183ce080c119848f151921fe04d8f0a8e9f08fc3a7475399721d4a38ac81f0c150b36166905c8a7b104429e44d981321c52098c1310329016e00384170e762b1c00184d900b6337243ec879017d21ee32b80ba90cb0a44432487996ae065243bc2b5032921ae24d8a2c906720cc77748698136025c74c4023843a008a345c68b1729219e35b86a890c3010c411485d867e010c1d9844f041a23e2262c06d048e131242bc4e505d521562298439138e0f12429c009036206b416481b30a61213632b862704421c2226ac48f13c50dce22988f6862f0c5c1b98076885b1354216436f89ae0dba349c10b0d250a561df8294894f062425346a38ede1a8a06fc5e301bd1cfe2378ad0868b0e841a2455f861a157a359c46707a917d639f85f48647174c19143f187e2284a277c36509dd070e0c481c2861f0c3c3594843813211d41a6483f908620fa423c41511022612422cf6f01363ba2374c559064a1ba2421c09b012e3a6a2b8c49b063d107e2b8841e907f3b7c0498eaa907b175449644878386121a193c233064e1fca15cc2b9004d20d604e834c9067024c75a483181263aca415c66f1f8d208e04c834c9043102c706481d812e3af214ac2951f89205e04d80971d4120560da828090233b240498efe901b114c71c4807812e3782400cde1012637923fdc09b1de50ffe27083fe8ff31e0c3fbceb30fe3024c77647ed9d86025c7d847e78fce389a35fc6bf1d5d1fa60498ef48fcf024c71447e19d6e024c77947418a9e260409146bf81263b9a2c4c3e7090216220e1c1c30fc1162621083b883872e040e1428381360a0c77d41c3838616243a0834d0d7e19bc3f1c09b1e051afe16787610d7e0c9a3f0c76d03851f7e04d8efa8fab125c57b8efc8f7723e4092479586860c9c56784c10ad6213a0e1c67303861d7e50d8fbe838716243a0834d0f2a19cc3af81c3064e08cc3dd87d50cde39fc5ca8e5a8fab125c7e0840b1bfa2bdc21c86651f3d1eee19382331f823e945c58dfd0f76001c2d28f9e83871d7c33987950fb239b473d81c30fa91f6633987a197023da23afc6730f2a)) (q (ReplayFast.packedGroup 6 0x3fbc7f380631ee5131619181d504a603ac7fa8fef1fce3fcc24d8a17151a1066460802c8647075419183e59fde0f3e11b8f728647011c5838feb062f2cbc70541d581d619c40ea832304a60c5c1e6c0090d7a10545d183e50b6e122c1e6851e864703ac33881d504a60c8c1e790091f1e40bc0319028879f0f3c3868f8a879f03ac1e7849b083215c45468f870466214c3164419846e3e421e7c2371efd0c8e0ea800904a603ac1e783232012408c81487d308ae058472643cf801e0d3404c8ef707033bfc4478f04801f002410a8a3f04160924007806d05b6449a191c3231dee3bec77e8eff1e0a126c286432380120264891834c83ab094c0ea82ef060a3f947ef8fe3095608dc7b842ef8832002407588150d7a105433882ef02060c8c1c041d584a6075418283179fca3f7c4678fe2860b19c407542e7846e09e680b8b2f1c2d075600480eb0ce209e42ba8be7045609e42ba845f03ce08cc17380991dfe3bec7828f0303aa3bf2173cf271e463cb479281d51e55094e33980ea82fb41842fb817c83330f3c0b140f78cb210c2075c48501d639dc3b680eb84a603dc00280eb03320bc436e419984a60662075c25301d60f5c17387b90d1e03dc7cf8fc319d23efc1ef81d90dea0fd431b42e784a603dc58380471f8608dc7b4425381d603dc129872101360b9c77b84970506076445a86f50cae04a41c48305098a1f5438286c285cf03ac07b82530e4202741a687ab092e026c3a782e719d20c5c45a86f5071209a412b43179f0e0c5c80b42e7812e026c002821504160a0c0ec88b50cc2132c75182e708aa038c47f88911c511d3e34787fa862f1d3c18b43bb83b222d437a8a4502520c14119838907ea0eec3b181f91c6119860868005035e19840d847d583b222d445b86af02511f360238b068ed3125c55a441d800a2bd2129c7690d1e03dc07582530f9a3e7c20e8fc08f9b3e7c7e08f6905ae38d422e88c30f4f2c6c37a42538d1e1da407b80eb1f3e3f04129841d906e3ec2129c00504a63f0c24f841d19d20fd47df81d90dea18de11988eb0c6d1da6390868f01d6026c77987d51ded1c8607b88ad0fe51a3e3478e770e421a3c07b800501d61da43d38bff15ea3d9a3b4c0f7115a1c860cc868f81ee00dc14141d789021b52042c18d03f206cc1198085035503de0eb8e7701d6075c07b868f1bfa3e7c24b89f08d1f03dc0eb83d901d637f47cf868f1f610bc602182f081ef03dc33480eb03ae03dc390876f07ea3f1c0808eec8e43075c3fb465b848e058a07bc0eb17fe075c1ec80f71f621326022865481ef075c7e084c903ae0f647e28fb11f920114379861d089a3bb42248447117615a407b41f183e2187231cc1fb031a24ac4508315063a06fc0de845b211117fe4c7806c8af30fd444c83d08993075c1ec8dfd1f6227ec2268471167638d20fbc18d03ee06cc3eb44939bb21d6c74041d783ae1db218bc23f092e10e43908a3b0af20c5a0ebc7ad01363b9c04b809b0bfe0f6407580430992125c249824b0f6a081419c866905063a8c5df806d0c72075c21c82310cb6113409d83b88927026c2498de51dfe026c3e64493812e026c24b84931d4513261ec8043013617fc07583d709921da412587b51bca081419c866905063bdc5df863904621d6c0838ef28ed3010c04d87691bca1f34802875b1fbd1f364538ef28ed3025c04d8769093e3bfa3b4c3df07ea1dbc75144c989923bda39ecbff1ded1b2e23b829c8d1f01143ad46118d5640922ffcb9111b9051e0a38b3a8a77100c2ff4349869208121d3c49713c50be639e86b081d7121407582f91f490ae627e876f0fca0ae44de42f981d62e12178c24b0ece274c1788204853b0104439429582aa2b3c2608569109d094e12589d30ece0bc40aa41c78452269c30841a387621f3484d4107808211c40978b0717ce068c12982f90b66044c083824b02a9068e0208471025e2c1c5f3825305f216cc4364147889a0992079c0470ca903ae07583a703e6002436e40eb81d60e9c73b40eb81d6071c1d3800912020e9c7d880091c6a192433388e481d7071c29d83a70012068c048840f1ed237f47e180f31f3e22047e38a0d028e19a47768eb3144e3f1414a8505053a03aa079c419012210545d1868f01e61ab41c041c78a760e9c0e386b1074e37f45978fbe838f00240488f691f8622047e38be70012080c24781e7046638d43658dfd1dda02640e38f168d9701ec03a453b874e068c7e443a7874e1db21e7c6570ed10e9e46983a703460f3c3a7853a8d1f02440048815082a0bbc36581028957002444043a7906a0e9c3d543cf8122314a1d3c8f90ec1051e00482030956079c1218249008e106450683a7079e01e40a3806c8aeb11bc0ac90610d1e2b420d1c1a3090907c622685748347068c0f88fa483471c340d149019dda446441148fb808a279245bc1d9010a22d22c4c03d07ce12042c4842507aa04ec5a741f183e22e12449c46f13f51d4622e8b3a83e3068c0f988930f5607c43f9470183661d421f2c00910322e8c35e84ad1511068e45b8fa5116e068c7b48e7711f600241f28fb112021c047e149019f3e126c2cd8fc108aa085c71a48fb899206620d1c8b703463da20f8c0092251068e79988f90d6219ac7e2864910563efc6fe81c1001214c40d1885305923acc121840702c2) (q (ReplayFast.packedGroup 6 0xdc00480c515ea39ba062ce91008e031474486730ce2397c74a850f077e3a5c0ae849313ba0b2445a8e8c818b00240f382030ce219cc119848f1d2a2a3474b401781d6005c062811111c619cc0a6c23f1dfd04460a68017022105360628017006e03ac3398eff093e3c147738a8d008e1d6c67482331bca1bd477d40c5802e0314088c8e301d5031600b8eff046e005c77f80eb002e19cc7738f0509563bd200bc03701d6005c062811107ca0532088c0c50ce604440ea414d8ce240a2088c671008a3e3c031833f147e15a42b1884f0eb61c2c70d8005022103161df869b018a0f9420e88c8818b031434d83bf08c63e2c58a8063147e15a4121884f0b5a01b416d88af119103162318178802f03ac1298017018a19c411b9028818b170c3388f8f08be057a00bc017046e1c347f74017802e3fbc7c5845f02f1005e00b8f73162a026478f8063147e15a4121884f0b5a053200bc00903d6117c7c88539036622b45f38df11c6201ec00b80c5018e05720f5c4cb0012026478988811e590756338815e8333130c844414d80da064416d80858522449a031ca3f089e2224527403781d6018c01b80851d0219c47798fe316663f620a1c24b147d021601b806301d63a043388fe3010a3f7c77981431ee20f5c287810101320fd478e88ad05e223420a1c24b147e167a042cfe307c6143c779403780c600dc042412f82e2399a083c10102bd00fe5ff8f7e806f00fc01b841d1cdd00fe0758671006e03ac01f873d000a07c458f82df05b606340fc81b30466053201fc037000a44a420e8378806f03ac0029123006e094c0838e911d2e399c01f91351d15041e129800522461f34173834c810b03ac33880eb00c6041c0f58673025e19b40a18dd91cde2cbc0428e8c828707ac07581431e0619b477380851bca3c0429d8efa82870f5c0f5819901d619b40ea8e1b01322cbc1a6901b0cb6075c0498ecd0286089c271832283ab143c5998e0d141e2db424783db20010666075866d033207520fbc4310bee2b42097c0eb00c6041c0f5812f1bb239bc74a818d036607040c88e8d0522397c36682c90d4e07da097c063020e03ac339812f0e7a07ac77380eb0cda18a477e8ca91bca3c147808b2f0c6618e4714412f80c6041c0758673025e19b407582e7069a07ac31481f10456386c8119009165e2cfc80d80931c9a0a1c766422b8a1e27ac8058d8b1c1a400c80381f902022cbc0fd818d114208f411a8401062a06fc84441f19f1e2ccc7bf412f80c603ac08381eb0ce619b40979023205e40b437980991e5601140f8412f941e123c097822a83d70f5c075824b0ce607ac51f834d0bbe19cc173c0991dee0e9c782423f847e127c5468f0483a31c6c746410780c6094c0838dd91d223a5c0758b2f1d1a074413cc6711d2907460c681b31cbe143c080864d0d49041e031810701d60744338827905ce3e2c81483178202143c18b42e7846e0b9a1f2c23f093e144c1f142e788c63e3a13cc2e7093e09e2173c2e71be230c47c341d19dce08dc77f410780c603ac083867101e6074474583e51d21074607981d0820f018c075810703a23a44745867107cb306c74a43cd8bbe0d320e8c0eb0ce21cf40a38bff2011051e287846313d64012083c06307ae03ac339810703a219c40a3865083a3011c075833f147e277c1b185ad06ce449c5428b44828f0f5c08381d11c52051c6f241d181323c9c2318f2a806f00dc00289d30ece092c16f81d1042a2cc218bc3f505e10ae615c911883e307c400142f183f606340c8831303660a44147860f0592219a177c44708ce1e220ccc6330331075623783d507a204242f2873e80c7018c0ea8e8883d7011c1f241d580c60754740864903d61c3473741d580c63a04075867103aa0bbc1e641d580c603ac33881d51bb22cbc74641d5801200d420b840917ce1b42031c0eb04a6018c0ea8fd70ce23fd40758317006e0bc4000841f1dea17fc336865b01323c7c2c480931d7a050c113835f06c6138c14745ff81d63bd404c8f1f0bfe18b63368ff08bff03ac000841f1fda3bd401b8e0b0de6024c75e81f11fce2cfc72182878276147c16f82db21360a1c2608acf0aeb16d40ba451f81d6074c114850d86be0d8c14744e385b60a2484d42f19dea0bc47b984e31fda19b403fc16300fe2c7a271cef5006e382c04c8f1f2232390c59f91291fcd0c5e7f584e3000a0c5a271cef505e2135657a8f7285e30bc4265c0991e3d06662378198898b050c11383a9113d107e12587b5040a0cd414681d30bfd0f96075824b0f6a28fc08384e305e608c20eac0eb0ce203ac03183e50c92107c70481d501223f640048ef301320d3433684c522323902262cf71167e2c7c7ee843d80fe058a1f2c1d507ca1c347b843e58e1a0f9220cc32509a90f960758f871f1e00247738379223238c401a8df10cda070403d8f8d002e03142984323865e1c0a0eac06301220024075824b05e21d9c4e989d5069a0b7c31f877f06c60d9c10a86db083e426c416406384a6075403183231fea3fbc7f38f730ae20c147f9432383aa018c12980eb1fea3fbc7f388f50b86022654684190879018e075867103aa0f9403181d504a603ac023866d1fea3f5c7f78ff31fe200dc083870f1c1619547218fed0ed601ec379808910e1018e07586710646075412984c51fea) (ReplayFast.packedGroup 6 0x381c132820f089a2cec71f42a18ce214fa059d0c7099e02ca146c55d050f12a4322426789fa1dbc5098a09057e181c232869884a73ef40bcc09b1df102a619584f9030202a40bc4243882a1dbc33a423f84fa099a11ec549085908ae0fe8086844f06241684225857e1242101c0171e5d07f60f0887683e30d3c00b400f8312003a0f5c40906a1079e2a4830e83b33df413d8df483ab174441e41d3893607f20e0c091141213f44c1866d002e011c45980a901fe11c445889df0691008e88c83e7090204ec01e802300d105e6151908482bf11f427c83d482bb261419580bb097a135c0a4415981220564237873f130a17d40be83ab1585050e0a183da829b174c25788b0828f099443a83d281df11fc0774143895e195c0948a450a9218ac1db858f08b10446233846d020f052438c807881df005c44d40eb802e15ca067c2c9051d031623786d4806f143c4458100802f03ac00b8671006d02262878b6c802f003c76d800f093a003c182801701123cdc0488f391e6a002488c86671c5902260078f35001e3b6c007831f01d6022479881430939022600783051e82143c4ee8f3b02020ff43d38de8806f003c734800f006e3d040448edb001e3cdc5998f388113003c7a080371db6003c79b80991e1a01145838de90126283c754848f0e5e111c7168041889a2cea01bc017001e03ac004864906b63d046f48f3b006e4464716807b1db619b479f8853046601cc06780d1136d00de00780911149005e0078e69001e0c7c79b80eb006e005c0208089001e19cc79e8f431e8215c479c4089801e3cc2020c009224500de0049129002f003c7868c07001f003c72f8017001e3a2c01b80eb008209e42878101173227741fe80991d223a346ec8e670dea050c11981f91cdd01060758671001e3a2400b8e8b1d2a01047488111018901060078e890012005c7458253006e199c71291191d163a5c1a68b350dd2276473782171d1d003e0758671001e0104781400f81d619c407580170082022401b800f00fe125c04c834d106e408c0a18ce913e2406c1dd8e1a8113094c020800f002e00dc07580890ce240a407783e511ad03be81480ef042e188472640ef877e236a044c07f01d501060078017006e010404482531dee125c0778af719d227c477e8efb07763792077c0eb02863c144f1834c8113003c28789eb001e1a6c00b8037077e02247bf841d0d750226020801702ba03aa020c00f0082094c044814d1dcd02260078037002e010477b8eff0c42166c71482171df901060078017028d003e07580410b86010400b80eb001e238c338800910860222007c0eb0ce20104781804101d6003c338800901132bd47c7400f81d600dc00b804100fe19c40759029093602641a6800f15ee408a03fc671201101060208ef501d619b4044801700823bdc07780370d363b9c780807f1df62c6c429407f9dce1bfc77e800900fd03be004801701d611d4125876713a63c041a689f503660b2416f8531012a0bcc77d8ea300da103c1b384e28113005c12980411dee02247738f050ae23bfa044c00901d600dc00b80411dee169477e800f04a6005c0208ef707020d32020c0eb0cda01040758037002e094c083808902ba3dcc04c8f1f09aa00140778feb1c16000434d80931d7a057c7f6843d02f204ec0e0811d07b622240b141c1844a0a2c19b87e50a5a2a0c569415f967e411c0c883ff1c8505760a1882281133fd47f788f50ae202247b94041820e005c0208099069a04463868475001200dc88c86671c610106004810704a62bd40048017006e03ac04c834d022201047c541118012003c2d2901f119e4092083c253002e3f9c08381110e1a3dfa088c8431fcd041e80588cf2009031600b88228083126c22a8e3122320de200bc03701d6005c020827901223a240888e6f018a10746ec40c587fa040472f404181d6010447180eb008203143388099115a3caa062c0eb002e03140ae804103e6041c0af86710cb6024c76680991e561b2c262415f8ce2386c280901a820f03ac3388017006e05740208e1b20460ff40498ecd01321c447958e4d008a04ec37c844307710106062841d02be03ac00b80c50ce61a6c0f98629008217bc3368107087a28740cccb5d051d041e6548f051bca3c040838efc8083057c01b804102b9057e062841d006e03140ae80eb062e143c08089dd13d101066f28efb0eb629a40208e2882bb005c04880eb0b86005c0488ef5002e02440ae8099115a3c7a0aec017012203ac01b80c501de3fac0498ebd02ba057c04c8f1f0d9605e60e981f30a1a089a0afc017018a07cc28f415d812219cc7fa80ef1fd619b47f880931d7a1a6c0f982db087a3fb437980991e3e206c721813b143a426a083c1fb031a22844958315063a06fc0de819881df382c3df81c1192218b2062c0eb002e031408886711f1d0316075801702223b9c0758037002e031408880ef0a1e041c7c388b5054237c2083c50f0d360fec5b68107115a37c2077c50f077e0b2404c8f13008a05743ad89dd0d5237c47c386b7141e0b5c0ec842b091e03ba0aec50f0d3619b421e89dd1f0d04461258111165a06aa088c24b051a0552062c0911ee6050c4704017802e03ac13c80171cbe005c0628e891d2203ac01b850f0ce63a5c080815d13ba0ff41648e8d116a3762062c01701d6))))) (q (q (q (ReplayFast.packedGroup 6 0xbc600384170e76279422083ee85cf2e043ab40358ce200d20f3c1e713c90b468258ee68543308c7484243894e06320f3c417000e2dac1f78409096226740a4839d083500a633882af032a06cc12182af005103260e280c908de0d8406283d515a2181447e858517021dda064c0c90542079c34487150547125456b42a197f2032606481fd0446057c15788fd213606cc11083a5029e0cdc191428d97023a22014c195036600a20f5c4790b39079e32b83db091e058c1198a42838b1dbc50981e70b2102a608883d107aa10840a4406b80d602a42378a0902b102a60cb806b02ee07147c482830151071633681c502b20a82035c06b03d60a341418f68851b0a0c3bd41eb86ae0abc0ca81b30ce207ac121c5171dcd07ae1578195032e04c4180819880d7065c19584f309f207140358285130a11340f5876d01363bdc04d87d31dfd07ae73b8fc30fa63ec2035c1c5065613e44c2824300d612242d584d7210a1ab4831406b83fa0cac27c853d02a20a8c1d79085096216cc2dd84a104aa07ac03586af071d0a1632b84a90c79071620a876f130a19c40e28623017509ee5c08dd71cfa10bc73c42539f12076e5c08e8e81532e0473d401b803602a4077416987660abc06ec169032902a60cb817901ba02a4132844d03b33a5c4958e9281bb065c0bc80a91d2e3a4c737836701b905e61f8826704e105a62af813081531ddc0548e971d260ecc1578b3505ce065202fc20d055e081c1d98195041e157c0368335051e0e2410280011032017a054c613015205e40b4858482f3065c33882af02f206540ed81d91cde04bc74b41d9a232009444840a98152161405481698a7e03763be86ab1dd902a60fe86130ce20abc62588fd213606cc43c813b0152037477b904b201103760b4904b205a037479541699e023b5c06ec55905b502a6782904b205d00a60ce828d03f5006e07780a901ba0764014834900360fc433a401b86922e040cb827104a610d4132844d04f624ac0b4901900360a1470c401b9c3e006c7fe41699f563f2c7ea81691c0909ee168901d04f60a1470e427b9c42006c7ff425386922e04129819704e20bc47f3900104f605a4706427b80363842129c27b04a50d261d982af032a083c0d9855f0f820cd4191c6c5051d00a606e80a903b203bc5c085850c26065c1578179032a0c8c0ed8a7900522f9a0edc1db055e15f4116828f073e215a191cb81069e3dfa0ecc0dd015203bc0cb81d9059a23c40cb82cd04e219d2166c3b3055e0654107855f06ae04c2150c35702f107661ab81d884e3284c1128271101507660cb861301de02a40bc8b8101ba3e1c7b48f8f050a37c20bcc2af032a04c41388301061a0e841d4822d051e22441a540dd815203bc0ec8179059a19a406e82a106920994226892b204e317c80c42a1841a184c1c082a120023f9c21f8e0c81bb05e43348b8101ba0f9419183951f150c8e7bc83231eed0f967ca83231f250d560cb8a730af503763098b81059a0d547bf80dd076f0eac1e883d509f2108a1d5c46d08ce0dbe21185f086ab2e047c38f73087e37c20bcc2cd0c260d541b781790756099422683b687771e4c36b43b7a03a184c30d8599072a21fa1d5cfe9201e0e54809417982f20e061068265008e0374233814708e6149c500854b017a0ad42ae863e86df19c43098fcd1f7a3ebc1ca82651fa61134236846708e2037403c8e3f028e109c59d8e0686ab19c45c08844859b2e04166827a854318c415042cd8cd20bc2150c207041e157431f836f0c0509ee5ff8ff483b303bc05482a103b20d5433482cd070219c4334827b0756026c1db8265089a3c1c62f8f08876f403480883851c1d0eae7028fcb070a3f421c0c091200d0b3616686710d110d5613d867117020a0c16841d984f619a45c081d906aa3e0c7ca8df301220e147cc435586463dfc1a8c0911f1507661eb8f8503b23e5c04881bb0cfa3e6a150c0ef0cd219c4054835105420d5446e8fc486ab083c3388283065238d21a8c67117021612054c0ef0c26065c13380a9038a0d541a8826717023dfc7c88f8d0cea0d9e30982af11fa06cc0ce892b0592113414783d10afa18d45f3435b90f2426a0e2c26703fa0cac4c281c509e6119c04886d309410d463098267032e10d40e2835106ab19d402fc20d016607f41d982af041e002c84d88590006017c84c83d086a3184c21a81c517020d3e5ff8f7285cf06cc16dc19d13e60a3616486a6838b02cc13381fd0656261405d84f909ae122412182af00ce426a054c0ef04ce2e0415082e701520a340e282db06920994226892b1fe21e6c8134349a00a0c8c80342db841a07f416d831711050c7e0238569067204920e2cb8104ce0a8417380a9051a3dfc7c6809d1e260114495844d03890a36338828d06920c7c16d8fb086930c8c3cd8faa864719f40d9819505220d5218fcfb71fa20b3644c8264851b19c47b440a985ce099c33881fd1702105419589850152138427984f9063e0c8c106828d1dee0b34802432381523dfa18fc1fd0c263d9c7dc85cd041a0a341c986b70d010b9e15082670ce22e0417343178aba010c187c205060b081c179c33900d90b9e17382f197fe3dcc7f8820f0652390a173c2e701362614226880e85cf2614226892b1f890b6e0fe820d0aba099408882d7895e1912168cf6f1f7a) (ReplayFast.packedGroup 6 0xe7c15d836904561bba02fc01b038603bc05981fd041a017c3358107084201ac1ea84f9029208440e180ef040e01b4337881f08420cec3c681850b6a03c4331860b036603aa035c01b0cd61094210820d07ae2a0c03541078036070c07781fd0cd619bc02f83d307a213cc27c86d30422122426b860881e3157432240eb833a066c1648233071d01ae035815f029e0ed2035c20d03fa081c036833b1316299c377405f841a07f4132846f08da041c10385670e6e1e32016c9bd01e21f9200dc197005a05e40168189003601ac0cb80eb00be08448018e8f17fe3fb416683ec829b0b1c35a405f80d600b4108802d032e01ac02f818900360fb209bc19707ae002a075c02d0312006c03581970422099423880eb026e05a47478fc11c2a40540dd87f30cfa407c0a2c26508ce08340a6831708e605240a2413784ca081c09b820d0c620eac03685d30f1e051c157880481d701ac0168207042208340c4801b032e07f402f80a900da05ec03fc16b063d00b6035802d008e03fc03f8a0908ca11b427e86b30cda1dbc07781c102a203ac25384310a921a64148818e81d703bc016806b008e03fc03f84fd20ca1dbc3368a0908da07040a8834907ea065c0838719030603aa0a8c3f520ca011c0cb8ba5084e108c0bb815101d7168c0b288b080ff01fc01680ef01d6075c0bb82f1048507667258e471c920e5471241d79436405c77d8e8d01a70f8c069905c82ef286c7f540eb80d600b4023807f01fe03bc0bb81d70ce203aa0bbca1b05d902c62df8efc80ff00b40358177040201ac0168265020e174c2e88633008e03fc0cb8429016219c403f88b3117e053c1c986c90da60c2c05b40b180d600b402381070c6603fc0cb81d90162168a0ecc265089a05343f981d39f8a3f244958fc08307011c07f8a0908ca13f4832876f095e0dfc322863d048a157411e82bc82a312bc17741478dae044635a86748163011c21490c7174a041c23384f30ad21bf445885bb063e049408f80b10076079417b410782220992075c33f052a03aa03fc429218e19c4319814708ce12bc37e8645049a01fc0f282eb0aba0cb40c1407f8c1e1b2401d402d80fe00b40779005081638347458241078640043bc825080ff00b407781d3020e1ac40a8807e820f1c54083809b1cee1e5c6fe41d381de00b40e9806b03b2094c13f82d100fe305c5ff827880ff23d403f8439036e11348638fea85a33bd45ff8e5e84ff2794021834d18fe23da129c02d03a601ac77f81db07ca3fba0edc86113c907668158e97093619f421c81b7089a431c80e41d380d603bc016819703a6002c891872d1046041a0e9c3ff03a6129c33e8af883a72614226840b0fa63762083cde50f2e397a03fcfef0cfa3a22016c1070d1200b4083900101de3bdc393807e820f00b4077810703ad05be19c889101c601b2083c16f005a01ac07781d3020e0d345ff85de83a72ffc74641b58016448a0b7c16f036a1ac45fc41b582de00b407783571fd606dc0ce86711dea0b4c7f9416f81de00b412141078d8228fa016c02d0ede0fd427e8ba5065619b433480ef020e2e940b78e1b020237920b7c40b01dd041e7058ff30ca63e92016c02d020e1de47f38ef7006e402404d86711f61041e0778821005b00b4083815197fe1dda083c67117fe397c01b8e94819307ac083402d805a10a486387790f8e11347fa8ef502de076c4958fec805b00b433a81d317f100b603580ef0ce206d40648ff1005a382a064c6710656261405d80c909e613e422684d70952054484285b10b72113c47b834c836b3c14817871d1c3900b60da8ff5171608cc0c78a3f05220d3401682db13c60ef47f641d3865613cc27c8518819321ec0ae406b84a616140ec81d30c2601ac06482830ef6094e01481d384fe161407782e703a607642378a0904a5074e13f80ef03a6075e3af85290fbd074e0eb827f01de074c34442518f363f9a0e9c1d304a1089e6118fc283a7074c113832107ce410c7f741d39f86074c73b4251984640aa0ebc1d9032e075c46a825083af075c128c16304a2264213fc67104fe0d3c0778f871f1e06dc168434f84fe0b9c07742859d261edc74a427f83b219b413f846f1026056406290c7050a3dcc7c58e311cde14cc6f8428583b209fc237866d04a7431c062825301dd09fe13f834f04fe03bc1428f731f161de473787971be10a160ec827f03d6057c08385d3050a3dca13fc1d904fe0e741f343ff8816385a1f3cc2307cb40145ff8e90873b076c1fa816507b509fe0ec827f08521de40ed878a84ff0764077827f0693102c705427f83d6057c08385d3050a094e12981b50d3d094e3998b811d21076e33886a283b307640c4801b04a507660ec8f8903b2076c1a481d903b603bc7b4840b1be2064421482970ede3e320edc1db03b20f920edc1d90cda03bc7c88f8d081624ac3328df083b3076c0ec80ef17023a345c0879f20be07ec13f8e7683b703bc1ce81d983b2076c3088fc083b3076c07781d9081637f41c0c6ab1c39076e07781db17ca10a4863844d0c360e0432381b30c190d261a480ee87cb03bc50d8f86873b2e041c081b71d190e060ce81fb05921b821b3ce6d17fe3d9a0ecc4290ede431c22681d886970d2c70a434f9efe2ffc737434b9ba6386470e83291c1907665c081d886933b9c7c389f71ed1)) (q (ReplayFast.packedGroup 6 0x572066c17b04ca1134066819d032e04c40ca8301224e06cc01481bb03ae024407841d79fea3fb44958ff083770f5c100419d82f6081c132844d041a0a9c036833502aa08cc5c78e4716763a32066ce191c2a24ac70e401d80521f840bd801d019a083c01481e3033903360bd820f02f600a40cb80cd032a04c40d98c870602449c11e80f0833b3f9c7f68ff11c860ca47fa4165867e075a066c16500520aac0cd82a7033a06d40bd8207069601b419a80cd03ae06ec078c82d01e1075e021812282cb05ec15382ab062e00a40eb401d803a07840bd823f032a0774106816500d908fe155802902f6007411f8197040e29fc4658bc714be0f420ebc1d70fcd08fe00e81e102f600a4107820d062e0f5c03fc82d00fd08f6505828e803b05ec107823f0039033611e8e46803b090c00e90011c8e405c46c9014803b100c0dd8b8f143216045b683df003a18bc0668efe848738346e98e1711b2385211fc17b041e0d2c11f843f047b400411e9018847f39145ff8e24847b4074194901484770cd4103806c82fb11bc0be8ac907a904f6160828e815f0f4487b83d4811b001c0c084171736045409e8547015e023211ccb811bb108ae0498f00844f0a9c0ef41f789ce0f1c3df81f51c25078615381e1032907d67f585ed1fb505ee014817b0d7d078e25684150656261408a85d90b261e4c6628489138a122a0ecc55b1df505ee014817b170225ea0b3c1670b5d075e0eb882d1e41075e4168f2d1e520ca479241d38afa06520e0c87906ca066a0dad0ed0add06762ec84bd07a9066e3a5874d07a9063e7c18f851f021bcc34341839d063a143418e8681c3078c6248429218e2e9426780e082f72e04729410988de0424062836103ee0f520a2c47d09ee0f52075c0290f0501465e28bc70e3d00a60a2802901d60144157817a828b00a40bb80518036175c028814500520abc075817b832a059619a81b306450516014817700a103c6733867d1e4d014602883d880ff399c7158f251e3e1da479040518052083c0288029041a084407888f10c620c5c0bd809b028a3ec2028c02901e2010c106821101d618c419c807f02ca213c119811d024e01440cd81b31426060c04d8fc11c6a11740e941839c52281477e40f18052083c014821101e105ee72f8e291dfe202477b40f181e23f046fe8e350ea239da0bcc1d91c8500c600382af0766083c338820d032a21640728031020505de157820f076608340b480a7814e21620b4c2b50abe06520b2c30502a905760058002829f2e0474040298052053a0abc3511ee5054609d803d15162b3a0a7c7870ec2014404d8510814f295c84d40518ce6014400d80a71f3e053c7d281511ed2083c02382111c6a3f0473b845d13ca2cec6fe4151814e01440a78fa50122089a0a7c0510036029c3ba820f041a011c108814f1f86081c3d181fd118d053e053866f1f8e39dc0568eec80a3029c7d8801b1f3e1dd41078e35029e1ac46fe8e7700f608442298fc115ee1fac24784e100a2049c05c414f9f62083c71a8453041a3ec47d28bcd1f8639dc24b8ce915ee3efc7e081fd0aba058a0a2c7b908722bdc406413791f61ac2083ca45103e04a2078c09b01e23bf2053c0a70cde065c11f8327033d03c604d8e5f1c521d446f240eb841a081c318806c818302746f340a78ee61d8201fc7fb003700fc243801a807f0304053801b0ce600fc08380dd01220d5c0ab80ea8183006c01f81070ce61ac433780a71f7e37f47e381bb0f32067201fc0f10036029c3358673007e19bc0608fa4820f029c00d8673007e3e92078c0a70eca006a075c27b06aa39b206ec4f31305030610780bb130a1d14311815c814f0a0c053841503fa006c33580eb065613cc369860f036603043f140a7807e2e12035c23b17b1017e0a4802c807f006c0e180ef00be19cc035820f073600fc3bd8366807f006c02f806b0736070c077820f007e1db2035c1970036070c077805f0ce601ac06e83430086084405380f11c4639ec73a905708ae1d02078c1970036070c077805f01ba029c035867317fe3ec206ec01b00d619cc73b801b00d61f62053c56d028a1f6a035c28300be006c0e180ef07ae065c05981b50036070c077805f07ae065c075806b007e029c7458e9505460b3c34a8e90814f070c0778e6f054238947458e8f1d2a115c1678439033a123c0d981b880d702cc0059128807f2e0401f405f803619cc3f98e770036070c07786730fe6017c10787a080bf006c0e180ef00d603c41328211040e017c31883b70e6e159c053405f80d6006c0e180ef01e208443f9805f0ce6065c06e8e771f7e041c1c28fc2820f380c1ca8e0081e31fcc00d806b038603bc339810701e2089c7b441078fe6006c02f86731ed239dc7df8239171e37f207cc21b00d903c61db85670ba617542e884af07d611bc07c40dd840e011c10687a3056a0372035c7f3003619cc7d88bff0fa1017e02f806b0092006c0e180ef016604dc00140eb8cde006a035c05f0036070c07781970152159c03583f501d611bc0b2844481d7006c0e180ef00be02a42b385d10cd603ac0ca8b210afa1bba075c01b038603bc02f866b03fa19bc05485d30da60aec07583a3045901ae33581fd0cde02a42e986d30ace19cc1b083d100d6159c2e8878d03ea0b5c1c940eb80da077413a860a80d7) (q (ReplayFast.packedGroup 6 0x178c36985e88307376474680891d2905f600b867102fa042c325866d1d26094414882af0556094c0a6812f03063a520a6c009039e0db40a68c0483073a3474986850b8e169c379818284a7005c1578009072e1a4404083f50366094c12f8c911bb61bec72a425f9bbe1bec72b4251802e094434881b3072e0fd43368e930ce2097c6488e9484bf002412880811d19094e7318c911cc1094600b866d02fa042c12882df075e3a04749812f1d1e1d644954251802e002434942478f862d8c08141d18a462a1c08b417d8ce63a5a089c9150012210425b85d30c021f0a078c01701e23a4c0e78112825f1ddc078825e82270ac450987f881e304bc33b801104de03c40be8e8b0022044c078820103a103c600b8777021604bc11181cf096623f40ca872b00020e940cd82df05660d1407841d19d2207446ec412f802e192c00b8223025e3a020a6c52b09e104be089826f002e376474b8e2507fa1d8c74582110eb639bc022812e8227005c7448677029a002442f81cb074a044c7448009002e217c0c986931d1200440848017039e08440c3c187080d06c60b58120829b004433b866f029a19cc0844187802e032c1c4821b04ad05360048017039e08441b68c0504c60e24128401184f23a2413f80170022073c0d9864b1bb23a3420185fd0c8e28841ef40f98cda1fe2008c14d002e088c00880f9035608441238195030e094a07cc017029a1cac27280f8829b005c1118011073e093c0d581ad05be0e2c1c180010f761a5a008c0170512005c137824f002206ac509811385c20b7c33a4011849e004431f4109850639da008c017039e09e40c9814d0212192c111824f04de196444b801102260bd432281b10e460a0c15041b1895e19d434c84f509f601e2089c017049e0e7c0c9909f0446192c053909b0362188c32c81cf04f204241088645022611242e284b5212e17ec2cb838f0cda0c4c14a42a19cf239c473a86a11c450a560fd82831cd9044e1cf89c902260e3a0a6c24f05c2191431f84d1029a1ad4152851c8213005c144824f02120f44311863e8513427c1d24109802e09e4325826f038a04240af839f0e120a2414a847915350a2612781c5032a06ac14482e10ce90a561278017039e10c42e2864484f3005c0048295072e1a445b58413039609e40af83a5095201e412782c70e5109e600b82950d2206cc0a28e93072e0fd413d825304f232445154295802e09ec0048b5304de09fc0658cc713ea20ec31f864b1082002411083a50326225c08682df09a219d434c88a9050f10cc081428594621d1a13fc24f002e0e9484f810b04a509ee00484b284e30e5c380869084df19cc3bb426582761f94448854709fe17442b187dc84bf19b474942538f9639da066c10b039a001485f82af0199094612b865f0c15092e053824585be227211fc017001208fa121c3970826005c34881cb02be0e941278286847f12cc141423d832a08842a641b1800206540d881cb03e908ee02380fe8473213c102422f86120c340ca4215840e0834085856083cb011c0f241638216058a0f2c017049608141a087a508c1058e0e582b71072427c0d5831b0329050e0238163042a07940a14215849a08542754227996a3d32066c9d1045e033437e41078cde041a100c64b002d041e0e7866b02521ecc0834145828a0adc1cb800916d6104c03c8a15058e07d612783a483db073c0ca80c302521ecc346881e83c7007479840df84fa00dc7c840bb8176128433183b101be1b4a0f0cecf00363f920efc4af008a15a422541dd85d20e3a0ebc3f104e106ee0bc8eac833b0074243417b911a3c420bcc0931dc505ce294803682bb097c2bf414f906a3d5a07ece6b08c63b8a075c0910d6237f2035c8231de500de01b806b17020244150406b81da03ac01b814f02ba2e0403581c31d2203f4137803d13ca37620aecb81029e070c00e8e971d1610641a6803d13ca2be20a7c40b0472001c5c08e250cce3a2a09ac6671c1900de01b828c823704d42764037806e1dea08acb951bc903f6733811b1d2d03c626c81ec806f03ac076866d0ce203c45c08e951d1a00dc72f40f197020fec14240ed803a03ba075c0ed01d63e7a076c14f1702006c00e80ef0cda03b40c6840b03662f5c2148ba5022a151430740ed803628ac00e8a1b01dd03ae5c0801b12f9038688a8e9280530d3400ec0eb00521fdc339801c812b025470940cf83ba09d42784095a03207d4762401d8cda007202dc05b109e28fa02dc5d10b6a14540b2401d82f6084400e817b0052083c02d808d019e02547658e271d9e05cc76340cf9c563a9c79288851e51023642e8a3f071a209c8938b450ad2018a02dc02902f6083c00e805b02f6083c067405b80b602547618e2706e63b3a02dc0b11e423a9c24c8f28803b00740bd805b041e03c4046859e819b178c076408d82f6089c1068029041e03c4066855d04660234070867104ca1134107802902f201fc824882880ff3cac5ca8ed680b705ec107801d02f603c402d8b271c823f6482b8fdc80b705ec01480f1044e01fc5cd8c7100b503c6103885d041a28fc1c6882703be01b2066c20d0476055200ec17b041e05ec00e8029019a3adc04a8f1d019f0cfc42e8a3f04660e340cf8827019d03360bd8047041a065c1328207019a0784338806d066a05542ae80fd0176) (ReplayFast.packedGroup 6 0x3d5c0118e2f02823c4447b821704bd008e2298c271cd5007e771801f028215da00fc0471dc602644fc807d1e223d6c1fa83b30ce2018c51f82031ec615a4427826901fa063409982310cba3d7a00ac1f902e2027c0c1400b804e0504016839f00162b3c19e81508017002c0778a1d004e002c01d854f002a1134016839f074608a424087e509c210ec1e48fd8802b00542da84c1062617540058027007a04ec0a080690046224400f83b880470a4401181fb0322078a011c01703f629ea00ac13b007a00542ed858b0b1a26f40348297003f007c88c40158076002c013802d073e0e8c1148015004619ac1d0839f0016050416182a28077002c013802d073e0e8c11483a1028204ec01e8be702b611dc14f85630ad201a418884d3003e01e44de889109ea42b2016c027028204ec01e811d06be0d1c479803b00ca11340058017028204ec01e811d06be009c1a3819d1cd603d47ab843b0a9e047c3ee85bb005a008c15c82a1034609d417c864104f210e2016c13b007a0504013800b002e04741af8347033a00ec2268f570876153c3ee85d30ba200b4241821d0cd613fc199403b805a002c09d803d01de01a41dc9119003e2874448402d828204ec01e811d06be009c1a385d50dda1f7200ac027028215bc0a8400b804e050409d803d005a02cc02f80690446087c0a8858d002a120c0058be70ad2448420682a301ca064c01d89bc802b16342ea846b0add002e01e813b00be01a40168223004e0504059821f02a21634241801517ce002c0b283a110b6426c0c981bc802b00f409d805f00d2009c0a080b3043e05442b4840d002a331405c405f899e08ec062808f0baa178c02f40c5804e0504059821f02a200b409d803d05f244645839121003e06044de811909fe151416a8110816704ec01e80b3018a01a2059c03d027602cc2e8858d0fb902ce22682190166446409d9121003a00f4583802d05460ad40c58acf14de153c21d8f56818b02cc01e8141160e060488c813b2242007473582f9005a133c00f89fb137a3d5c08c84ff0a8a09dc35a826b13d63d4a059c02d027600f406280b30bb6178c1dc87dd0ada088c24140b3818a017e016813b007a0ed43ee858b09fe0afc5098891061a426a016c02d0166017c062c5d30ad62b3c19e80c511220ad41d7405f807a04ec02f847b01aa01a2059c631075e0cf456785650ad6108c1e9889507a100b610f802702820544016872f0ad20eda016c0270282087c0a8803d223204ec0f788b9036a0d1c2d883a110b600b40599121028d00b60168141043e009c88c81ef068e04ec01e8151036a17541dc844d07420c4c2a7822309c213f484d829103f610ec0c74027841e00f409d81bf023e039c071802709f213041a1856f0b6605ba0dfc20f01ce44643ca81ef0c9e16ec0b7c5d501de038c00d801701ce3d5c735814122321e540f78331027600f410481ff0c8a089c24d8a1d02de33ac1dc402781c644644de87e50612009c1e940e381c622441488141041e064424241198ba2162c3ee40e381ce046488c80e30f2a084c0df81ee8233039c09d803d042e1e540ea87dd0ade22e44d883b481cf04ec01e80e7159e047c52783870cf1039e01e856901ce046411c40e789820ce42d685630eaa2f9c1078209002e01b40e3800b053a1cbc26f801501ce26f427a85c0838f13042d68209041e03bc50e816e8077133c172803a8347068c0e341bf84120bca0dec345035505961a3811c828304ec0a0833f02ca06fc26085b5109e05520a0c27f028204ec01e8891037a11dc5f38069003e0a720dec1bd04e609747ab4141837a050414a839f07520ab4197813c828309940a042a38fca26ac4484265807a09fc336826484ff06f4148827f04fa064444d429584e606f413f801b1eae11c414a4273886a19cc88c81ef062606f413981bf03f63d1a150c03d216e01a214bc13b07690a5611d822884e710d412e423b827600f411d425d8036050211dc27300d10506339866d223207bc14583370fca22442a384ff0ba217742c58175028107be09d803d159e13042da856f0bb6162c2c689bd00d2007c1da41bf827600f4339833f02ca13042da856f0b1626f43f28309055a08240368345147d06f613f8016830304ec01e885b05c60c0c17f889081e743b40f740c5845e425a05dcbff1cd5003605d800d0cee341c7b28e2f04063d4c6f6853b1eb606047af80c51eba1bcc495818d01e6064430c845b037a06fc389829b211106067b2870f01e63d740c091151d59060611d8f4702b308dc73540f38d3619dc379892b031a064430c86e5089a06cc14882970c8e0c4c1e883d51e960a3c2a187bd0c1502ee006869b0cee02440c08159040637b405d8b2f1eb500367b28203001a3d1c0798f5d12561134771871f0e76123c5078f52801b3424683800d0d362e440fd818d1e960c4c192831d062a06440fc8f1105220a6412e88fb051e1e0413586ce84cf19ac133427f807a04ec157819511220c341d7833710b60a3a08ec1230aea047212fc25f1ead09e613c8f5109363d5213cc49f092e3d6212fc4511eb9094e00e89e51bd9060e1b8825d0f9105f604886b0802705f47448e5f002e004c3388201167a060a009c0170402397c15785cb02fa3a2433885211bb2394c74a818301b6143c0f881cf0ffe22ac00983e084a3)))) (q (q (ReplayFast.packedGroup 6 0x9c717802d001605ea016c0510375009e028802d00c603f4756804b00d23d2c0138f53012222cc45f817a80c7023402880fd1d5a012c106806302b90236028808d00d23d2a01dc1771e96027401d8f1081fb01440bc402d80a205ec0288211040600b47a9809100d23d2c51f820b03220964148878f224d01a60288586805b0144130821104060144013802c80a3005c0288017042a01a428d848c807b072c01e406980d2005a07bc39f07520d8c09e40f581e23c42079c49708a903c6717800b1d59039e0ef80a881cb083418740d581aa425a071c145002d0236107808c811f0e8404740dd803a3d5a02dc05b10b9035e79b801d1ea5035684c8541022d03260c9867b035d03161d880b9875208b2059c5bb0b721ca204fc397110e1a42039c8351e95014610380470422079402881cf0c160d043d983ac80d308541ec4065803a3d3a031c2af226a216488f8176808328744774011833a018c339809f042200440348073039e041c0c38fa4802301941eb809f033a018c00886731e963e7c083822300823f0c71a86211f6101961eb809f00c6004403281070446010404d8ef31dee3bfc3108e28815740b47f18e1b0bda3b32020c06306a600444fd86230081027e0ce80170b0e19cc00b819d1e9501ce0ce867300d23d2a031c19d00c619cc7a5806300cb06742c3406380e615b44da89fb08d2005c031821b00ca427c144818b09d216ec25c86ef0c3e324a039c66b013e005c3258072813f19cc00b82210cde086c008864b001208fc055806d048e178c04f8112815f178c12340ab83961a42039c673032e005c111807300220a0c0554073802219cc0348072815738d47cf8fb10d423efa04fc24f10563efc42980b880e73e9c7198f9d1f460c1c3b14069970a08fc2c34063802e19bc335800900c6073c1b682630c46182a031c0110cde002488c8201050a13340048003008a05fc1434041839e25b4055860a80230104008801b038619cc43440418ce6004400b8260802300740088069015e0104031809f00e63d6c00e80b316da19bc13540b3803a37b204fc15f086e0dba039c011003a01047a9406380d2004410880730c62018c12a867304360e940c5816b071e19bc1744063803a004403480730c620844339866f05d2018c7a3821b074a062c58d838e80e701040578011003a224c7ab867300e6027c30a4073802202bc2ea85d3008210c41e8844d0ad600744498f57042219bc290806315b216f2031c16b0b7617cc2fd4041815e004400e806902be002c44982110ce61ac406e80631c5e01e406280b302a601042fd853515c50106735804100f61a7403940b3818a0e94059801d002201a4735815f00c6037403c80f30016224c0578e2f0ce61ac415a822f016e043c06483d1089a2cec02040c9a1920fa42de40b3803a00440348e6b00c6037407986730cd619bc44986b1015e3d8400581250002032443b81b3016619bc08140c9818a0e92059c3f501660102062c06902be018c06e807901e6224c33986b1015e002c00883a1067a06c409886ef09de0bea057c06902be07f4064856b015e0e940b58125102a0074008806903fa057c064866f0cd6174c3698673018a0f6c4e2848f07ea09ac1ee8614818b19cc008866f00d207f405783a502be03240b5821104aa0772057c33d0749027e7ad8f5f0e3637b2034c011003a19cc41f4041850637aa008c0410cd601a40088009072e090c348841316d62d4c87b81cb01e6062c2ca86ee802301a4020864b0cde07b4008828909e6035c64980f707a1004603484e1008219cc337866b03da224c28185d9096a320411e8291002220747d58fad0d0a3e9a008c6730082224c0088bff0fd901a61ea847d08f20f4c020864b0cde07b403481cb0392062c04f843101e601e4571861f0ddd027e02088930ce6260c33781ed0b8a19141278289091901a61ea84790bd60f4c325866f03da084444986910dbe10c42e2863c808319bc111866b008212cc0e781eb0002086c110819501861094079806907aa188c465909f09e101a61e584ef0232048c057909f03150106034812f1126192c06a83d70446038c02083d507a203141fa8543013e10c40d985d5168a2142020c8930446038c7228069025e192c02080d481af0a2419e80d681c701a45ff812e818b0314000806907ae192c33583d10a8610c428184db0512189c19e86eb02490316339848d10be072406281cb031606cc034812f1126192c06a822301ae0f4c41283f5013d035e23c81490ad6189437740c590be06cc034866f0446224c09786730cd6192c06a83d107ea031206ac12f17fe3832034c64b0ce601a406a84b300122e146fc40d580d2192c33982831bf901a633582230cde19cc0348009072e1a4404083f5036609bc062c0b301730a0c7e240b38e860a0c71e8c911c6d027e3a18e44811f0e7c1c580d680d3224c7f382111fde01a41e780f080d308443378fef0c9619ac13787d3089a0f541e884e10a8610c426d86270de208dc7bc8f7514923dea032c6730919018e208847907a1017e28782ca807b1ecc305403b9dc605e475683b317d100b675691150045007e7a78f570016010c3398e2f1eca007c7a989e51bda114c3338b3b1831009e3398f65111a3c4400583b30ce219b47b18f61001a007e00f8f4e804719b47b0401f803e) (ReplayFast.packedGroup 6 0x2c4034053800600747998057000603ac06b81c31bfa3ec47e4804713f23efc0a18fc100a638d422e892b0fd6064430e83c506ee02942978359021e2812029ceed0132014c78b405781d6035c001801d086a39dc0798e3506ea3bb41a68053801620c2019c00f00e600be0768002801f16143368ee7005e0efc0078f31006600747a380d7022e0284004867102163e342f0850500a63e1c12d814d06da37c406a82ab04c6036c45e88ed06d20e42029c00f1e6200747a386711f1e3e3401783bf0066045c05085e10d0a04e414890bf1be100ce773802f00663e1c1fd867102023e3a019c00f1e6200747a381cf11fa1afa017c585006600bc7c34033801e3cc400e8f470ce23e3c7b884b3039e005406180091dce0fd408080d6805f003c798801d1e8e19c47c78f710cda3e340178df104e2035c0448ee6805f014c0078f31003a3d1c7b890bf160e0734002915500b20f54017803280a7003c798801d1e8e03342c24041828e046a01ec24b047900d634881cb03920024082803d00ae021a016c0090166023c0ba4023855e002c0e980f7193d005600b81cf0e56042c338866d0266033c116400f8b0a19c47378ee70312005c00a800f0046062400b800d1dce3e3c1698a1b1f0e38c47b880ad02ae3e2c0cf8a0f0d1601bc0298f888047062400b8ee7002a3b9c049809b01b23da200ac0930231003e1bc8ee700160dea006c261001a003c7ab80031e8e02440ac8f5e801b19cc3368f611eca19c40018f4701ae00347a78e6b1ec6341c684818d032207ec0fc801505320a6c18e82350202143c4ee897e801b008c007800d1ead003e3388f63006a3d3c02080d7005a3d7c0018f470ce63d942b8800e805b00b47ae86710cda0d5c43d8bda808300d47a78bff001d00560018f471a0e342413e818d222a07ec0c88299053619cc00a8f64806b062421a8035008205e407840418cda3d8488a80411d5900d6446834c805b00b407a8f4e805b00b40a280d7026e000c0c48f4b029e02447af85e703f100b609b81f9005a000c34e402d828a035c0168f5b02f23ab45978ded03ce00d2016c02d028a020406b402d828a035c3368f6102b62614226802c82b7051406b800717b505160a28f6107ae0984338867304d63d942bc83e0801b0624771815b0ce219cc0068f6282b74454756800b0aed0516336826081eb3b8c0a28099012603d20a2c261011a008a06bc0d7028a005c7a9415180b227420a4c10b075d051e1128a090ede0fc42a5847b086104ce0e7872b044619b40858671007604cc1d740d78fd23af406b8e0b0e4a3c7c0058e43003a3d4c744807b17f2013c08582af09b9035e06b814702923dcc7f58037003a05cc321414984023d4a0a3c145027e3d4a0a2c0d7051a3dca06bcb851f4a000c0cb80d7010a23820a0c1711ec904fe1a98016827b09ec00b413b802e073c06587470c7625b209bc0031e8d04ce16f8131802e0444159412580160f62088c24f0221048e09b83d8823f005c15790be803f002400b810b0cda0abc00f4063802e0024259824700c6176c45491290f5102e60cb80030171031600b801b0006065415780c48237006c00184fd038a0fca03cc079029204fc1da40dfa0ca02d43b840c9a142002484f864b0192017484d40d986f23dc47bf8eaf001638c422980d91e8e005c15790bf167a37c43a48f8681b33dc47bf8379003a3cc40e180df1d5e046c0058e3108a634b4694845508760f241e285a10aa212ec29787b10f3a03647b984971cdd036600e8f3108aa114c1e284bb087616841e483d70cce128c0038df106d601ec14880d88237002c71888091cdd0466757801b1e8d045e7b98eaf1e8e19b4157810b001242fc00f41139cb6375c73f80891cf1044600b854d132601b2007c00f1cd5020e24f8ce880eb020c2928074821f160c08d4107a13e0eba062c0c5032a1cac2e490fb07462eea081cb1b056503f6294800281cb025c4194085947e08cc0cf82c9010a0642057c04700060d8c19686f7051e08cc51240a794f211c431a816080d301a433888cc80d33b34001801d108e070c7678ec900d23b140398de11ca6090438b8a8d0d8e3af2046c45d0fd6064433f861c80e7102c00140698006007450d8846807b0d741cc40319c1a374c709876310aa1efa001c0030f06000c3fb8003007a083c0b3803d041a00c2031c0af0225016e7758dfb1f663eec0448fa2800700f41078002803f03541364003803e000c16c803c8007000c000801f007a00141cf83a10492016c07280a680b700f40c980030002007c1248205070606aa001c003008600f400f885f02d208343258193014d00f600b801e807700ec0e784f114be094462c403b807a1ecc52f85e880630ecc02d402b871a1eea013c26703ad007e00f8f4f0056009c05d8f56803f06ec13083bf003d00b6339892b1ec900ae0168f53004e3d5c1018073006200ac226803b0ce23d8c39d808107a23d6c1fa89e71922008a01dc02b089a00c40168f530406001c4c28bda805700c40138f57005a3d4c03982030076001c60c8ee301323c4421c87d30876123c7af854f0ce2113c3368a3f1ec600ac7b0863d210a191c7ad89e71981014659d80f0807722348918f10806300b40138f531eae01cc0dd801f804e007c0bd402d9ea6009c0bc8ead007600c4358402780a2)) (q (ReplayFast.packedGroup 6 0x2402e82371c2d01760488134806300fc019861300c20fd409d805d009611740318e1318be385c048803080c710140ec405d807e002401980610c260fd409d805d1ba610147234061807e1f14004816722321f9a02ed11902cd015e16f8148809b12fc591403b81de006c00f804d00ba00ea026c0030076073c0d9803f0066004c373800301ae076440087af03f1011e0018193033100ee02b80470e56014c08586710cda04c401d4047808e01340d5872b02210136019803f009a101c24680d7002601841fd809480c3035c1ef849f1d9207dc8134057807e015c085848d00b3001c0e583b107421ecc159812904ad015e01f80590cda0194111840700d2018c26382b3167a000411083a500c20e3402b406381ae018c097406983ea06aa031c8110106018a032c1cf00b20136336804c80c70394762405d839e013202cc059039e00fc2468033007e0174015816680bb073c0f44059807e088c0ca872b058a0a2c1d2802902cd015e3dd816c80a700fc3fc404d807e1232023c03f02161232019c03f00660d4c246404380661ce416290be807308bc01c81a8807f192c001803f007a0a2402380110086073c509867505c2040a021c283007e00f4023800b009a010c02986908087010c7d8404da252011400480d70bf201f2023c03f07b200f6144839f213e047c1578223007900fe0038003007e042c08f82af06b60ebc16f8198808717e43b18e34807f011c06b8123008e035c092804d2142035401f8003008e035c0048125009a0354021826d0576015c0e48b1b0359015e02680d500da015c0868053080d015e031824f0196014e0d98283021237f47df84bf1c6901361d880b8808f010c1ec82830016231a021c4b30012035c09f80431dfa379477687110fe6002c71440438132026c78b8dfd1f82002c3888e34803f006c077801f0fc100fe00382bf016e01741ad401f8bae19c408f82af1fc6382459e8ef31fb6022400f4033821600140e680cd02a22c1a00fc01f01ad00be08583a48057091411e402990be06ac000802a8037006c03280ee803703bc00d801d1eca009600e8bf0803703bc01780dd003a06ec00e8261000600a400e801b055e028400e80f12252138405e801d032a06cc012804d1bda0f0459c40298142007401480f1008a1fac1e48f5d089a11242238563091e098436c801d055e19b433881951ec203ec7b181b30c8e33047ad884d025a3d7a017c02f003a3ab400e8178805f00746848d07014200a40788453153a1d8c1e484390aa2155429784bb0b9e1d74017837d00a900be0fd80028053000c00e801b82e23c42007cbf50005001e0f98003800e00a40078003005e006c7cf800f0006001c01f802f8f061fdc014c00f00060074077802f000e00a40398e08805300bc0078003003a00a4019800701222794021806a8067003c014802f000600740038f351fbe19cc7f28e810cfa102c0db8e091fb6129447385071fb221bc2db886b111e15bc0a9844f069900be00780290006006c00e83570cda03bc039802f1bc100a6336800f01ae19cc0038033008e10d47f287851d020e9c83c80290a9e113c0a988c100ed011e00780030066011c003801d01de44547f04047808e001c0198fd8808f003c0038033008e014c417805880a7000c00e80ef00a6287402b4059800e3c72029c003147e08cc12682a9144a449a023c0071d6d00ce0078003003600cc029806900b2059c05780470006006c19f81df147e029c42787ba80b3000c00d8ec280a7000c00e80ef222a08aa019c435001e000c00d801d01de035c339803300a602141a64053800e003c00187cf074e0782019c003003a03bc5ff80e0805f445470c4029801e00a40014007801e00cc0178003003a03bc037805900a6035c001801d000e076c77b4007800e05840018673003a2794021834d01323c141b98e2880a701bc02980030ce600741a680990a6e397c1d38ef680df19b402c806f008e000c25280d713f201f403880991e02397c03a8eff0e2e238a03ac0991cbe32b46548efb094a035c1fb83f90006007407780530c52050c05886f30ce23c0c03f854f0aa6155c527812b0f62123c2268a4700ea185a03fc6f312561b8c22683c10e3e1a04247831880e30164001801d01de129406b8053008e01bc4fc8f231e52399c76b80711c5602340698f2502863c9a038ced71cce3ca406b80af000619cc10b87071e4a1bcc338852100fe3cac1198a0f0a1e05540389093139901be001801d01de19cc029853680b31cc40018671147e386c119811480af010c0018197224e052c39a8a3e80a70214001402f8066003c0298dfd005e000c47880d71f8639dc0698eec80a7003c0198003003a03bc01787910006026c4788e5f1dfe035c50d849f0482290477d402f80a6015c02c802f0006025c0c88b9101360a4c00e883501ae027471484530ec601541e483f9021d016602b8053005e000c04b80fd00b2007441a80d7086a02743fa8837069a0a041fa800b03663b145228ec680b310d4001801d1ca6002c1e6405780a600bc02b8059012e026c751800b0fdd01660be80d701fa1eac023809b00fa0fd477d818d0366050c30686471c52016477e405780a6015c7068003005e024402380d701fa01f41fa8e131ba60a040d9860d148a191c70a805988ba186a02bc0530182) (q (ReplayFast.packedGroup 5 0xabc0094011802e0044100800b0ff204cc009800303d21f5c0fc40138016005c02381948023002c00b8011160e073401c80428023002c00b801101ae002401687f90d2619cc155819b0029004600180110016005c04d87f7020619c400f40118022004c00b801903d20a0c0b3802b0fed006600b82210026002c00b828302ce1fdc01783370051004e001800b002e073c02c872b025e04c411b88108023001c00580170022073c65982b280230a0c0058011198e035c3fb8019002500460038017001614243fb828f055643ea005c007002e002c325801105be05240178031005a07043398015802a059a008c0170016002425982830021005600b90a1006a011409081b50b6216cc39440119cee004411b80028023004400580170012032488c88e88023004401980110016005400b864b00423f3c7018b3f1f6d0086003800b0012005c2598691039221248508015009206841cb8411082600d432580208023001c00b800b2142005402486910396072400484b3002200ec42580e30cea0b841d2403b8016005c34881a10c7e3f0a019c0070016002400b84b30d22072442490a1002a01240d083970822104c01a864b1c7600863208185096201e40e0802d0241005685083d70122011400a80170d220e5c048860505fa00242598e7b1cf2027c73e4015800608dc3a9400b8402001c06b8017001619c416f8013029200bc01880150032007e0ec88010126100c0808ecc80333bec6f28ea31c52100c03d80190146013a005c0d70042005c00584b3039e07c400081a702c6007c3958195058a39dc0018007032a2ffc11b8fb11f8603fc06f80a9095e06e2005c0070006008400582e105ba005c3fb83d9051200cc401835b039209a45a1800103f60c4c08e8127016a0f5422680551c69007e00f87f88017008406b811317fe1fdc1ec805b0016132489481a5018900ce08380168063001c00b909f055e0b7c01e814906b5008600180d7013602743c182831cbe3b5c11b8eff01ce1cf200fc01710c6010200dc0ef0036007c018805301ae00fc01986710cda20041fe83c70042040405540318036002407784b301de006c00f803b006200fc02580570fcd012e077801b003e00ec018803f00960a0c759404b8012059c04b887c806300c401f88df007e018402580f91d95012e030803f0066017400482c9027a3b14025810b0ce20744766802d01d23a8c4db86b901a2031c451404b800e04bc0258eb310aa013440b81b30122061a030c03f00660174097807b0096018433b84e70a0a025c09e87f1001219c407482470bc6022c3fe80db02723bea030c8c50cda08aa02ecdd90006) (ReplayFast.packedGroup 4 0x500021eb40014005800a00dc0014005800a00340004005802e0624000c001003603bc00e80051dc500060008671003603bc00e800517d100060038001001d001e1018001800e035c00d8005003a00040048003003a00140ac400981223d7a000c01b003a0014000866d004e20fa000c01b000a001c06b801d1ec200041e883d5130a0fd4270801d000a3d8c7ad868510ca3242000c01b000e00042268009000a0092004c0d7003a001473580dd04a63b8c21d809300a22c32000c44d0036001406e8ad90036001c06b844d001200041f783f5102a00740028f611ec616a47ad4009803a0014735800501ba10e400e849b1ebd001e00d80ef003a00140dd801d000a02840138f61001203c40058f5d002219cc0038f6506520372008c01d000a0982005c0050012132406e801d01750026001801d000a057478886730281001e00382af032a00142648022800b001433687f9000a005c50484fd057e046c03380be800b0014001800b163d001600a809b0006005400280170022004c00480d7213e002c08183bb1f7e2db4044850b0d6a3f1a00ac01100263bb400180170016040c14140058006005c0088013000a002c08180150506378a00ac003002e00440098009000a002c08180d71bfa384c70c805f1c3619bc1c04013802e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36474 : (runProg 6 (evenMask 217) (s36474,get4 s36474 0) p36474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 60] [15] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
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
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h9 h41 h50 h51 h53 h66 h71 h75 h86 h105 h121 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u22 := (R u86 Z1095 86)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u57 := (R u121 Z2893 121)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u139 := (R Z3424 u196 196)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s36474 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z4746,(R (R Z7797 u41 41) u105 105),(R u65 Z24 65)⟩,⟨(R u86 Z1071 86),Z5376,(R u86 Z1071 86),(R u86 Z1071 86)⟩,⟨Z1825,Z6000,Z1825,Z1825⟩,⟨Z2671,Z6834,Z2671,Z2671⟩⟩,⟨⟨Z378,Z4913,Z378,Z378⟩,⟨(R u9 Z1257 9),Z5577,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z1969,Z6184,Z1969,Z1969⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z7130 u41 41) u71 71) u105 105),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u9 Z630 9),(R Z5056 u127 127),(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1444 96),Z5702,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2184 u105 105),Z6416,(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨Z3182,(R (R (R Z7380 u41 41) u75 75) u105 105),Z3182,Z3182⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5186 u127 127),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1582 32),(R Z5810 u127 127),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2360 48),Z6588,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3616,Z7662,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z173,(R Z4767 u127 127),(R (R Z7824 u41 41) u105 105),Z173⟩,⟨(R u86 Z1139 86),(R Z5411 u127 127),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1856,Z6044,Z1856,Z1856⟩,⟨(R u86 Z2775 86),Z6883,(R u86 Z2775 86),(R u86 Z2775 86)⟩⟩,⟨⟨Z459,Z4933,Z459,Z459⟩,⟨Z1329,Z5611,Z1329,Z1329⟩,⟨Z1997,(R Z6248 u75 75),Z1997,Z1997⟩,⟨Z3009,(R Z7180 u75 75),Z3009,Z3009⟩⟩,⟨⟨(R Z667 u73 73),Z5080,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1484,Z5730,Z1484,Z1484⟩,⟨(R (R Z2239 u75 75) u105 105),Z6456,(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7461 u41 41) u105 105),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z967,Z5248,Z967,Z967⟩,⟨(R u96 Z1644 96),(R Z5834 u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2403 48),(R (R Z6632 u41 41) u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3710,Z7691,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4818,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1167,Z5528,Z1167,Z1167⟩,⟨Z1901,Z6088,Z1901,Z1901⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R Z6994 u41 41) u105 105),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨(R Z511 u66 66),Z4986,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1354,(R Z5642 u127 127),Z1354,Z1354⟩,⟨(R u48 Z2041 48),Z6300,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3067,Z7263,Z3067,Z3067⟩⟩,⟨⟨Z706,Z5127,Z706,Z706⟩,⟨Z1511,Z5750,Z1511,Z1511⟩,⟨(R u112 Z2275 112),Z6500,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3397,(R (R Z7550 u41 41) u105 105),Z3397,Z3397⟩⟩,⟨⟨Z1005,(R Z5284 u127 127),Z1005,Z1005⟩,⟨Z1723,Z5857,Z1723,Z1723⟩,⟨(R u48 Z2457 48),Z6688,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3829,(R (R Z7713 u41 41) u105 105),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u86 Z283 86),Z4869,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u32 Z1210 32),Z5552,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1946,(R Z6133 u71 71),Z1946,Z1946⟩,⟨Z2888,(R (R Z7062 u71 71) u75 75),Z2888,Z2888⟩⟩,⟨⟨Z591,Z5024,Z591,Z591⟩,⟨Z1404,Z5674,Z1404,Z1404⟩,⟨Z2136,Z6348,Z2136,Z2136⟩,⟨Z3121,(R Z7323 u75 75),Z3121,Z3121⟩⟩,⟨⟨Z741,(R Z5156 u127 127),Z741,Z741⟩,⟨(R u96 Z1548 96),(R Z5778 u127 127),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2329,(R (R Z6543 u41 41) u105 105),Z2329,Z2329⟩,⟨Z3465,(R (R Z7615 u41 41) u105 105),Z3465,Z3465⟩⟩,⟨⟨Z1030,Z5332,Z1030,Z1030⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),Z5914,(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2480 112),(R (R Z6757 u41 41) u105 105),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3879,(R (R Z7751 u41 41) u105 105),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4751,(R (R Z7801 u41 41) u105 105),(R u65 Z130 65)⟩,⟨(R u86 Z1124 86),(R Z5389 u127 127),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1839,Z6014,Z1839,Z1839⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z6841 u41 41) u105 105),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩⟩,⟨⟨(R Z400 u71 71),Z4917,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨(R u121 Z1284 121),Z5584,(R u121 Z1284 121),(R u121 Z1284 121)⟩,⟨Z1974,Z6193,Z1974,Z1974⟩,⟨(R u121 Z2973 121),(R (R (R Z7138 u41 41) u71 71) u105 105),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z646,Z5062,Z646,Z646⟩,⟨(R u96 Z1451 96),(R Z5707 u127 127),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2188,(R (R Z6423 u41 41) u105 105),Z2188,Z2188⟩,⟨Z3207,(R Z7392 u75 75),Z3207,Z3207⟩⟩,⟨⟨Z883,Z5196,Z883,Z883⟩,⟨(R u96 Z1603 96),(R Z5816 u127 127),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2364 48),Z6600,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3620,(R (R Z7668 u41 41) u105 105),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z177,Z4773,(R (R Z7828 u41 41) u105 105),Z177⟩,⟨(R u86 Z1143 86),(R Z5416 u127 127),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1860,Z6054,Z1860,Z1860⟩,⟨Z2787,(R (R (R Z6925 u41 41) u75 75) u105 105),Z2787,Z2787⟩⟩,⟨⟨Z472,Z4940,Z472,Z472⟩,⟨Z1336,Z5618,Z1336,Z1336⟩,⟨Z2009,(R (R (R Z6265 u41 41) u75 75) u105 105),Z2009,Z2009⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R Z7208 u41 41) u105 105),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z676,Z5104,Z676,Z676⟩,⟨Z1489,Z5736,Z1489,Z1489⟩,⟨(R u48 Z2243 48),(R (R Z6465 u41 41) u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7471 u41 41) u105 105),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z983 u81 81),Z5255,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u96 Z1648 96),Z5841,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2408 48),(R (R Z6644 u41 41) u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3733,Z7701,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4843,(R Z244 u71 71),(R Z244 u71 71)⟩,⟨Z1185,Z5534,Z1185,Z1185⟩,⟨(R (R Z1922 u97 97) u117 117),Z6100,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2841,(R (R Z7017 u41 41) u105 105),Z2841,Z2841⟩⟩,⟨⟨Z518,Z4995,Z518,Z518⟩,⟨Z1360,(R Z5651 u127 127),Z1360,Z1360⟩,⟨(R u48 Z2048 48),Z6309,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3078,(R (R Z7274 u41 41) u105 105),Z3078,Z3078⟩⟩,⟨⟨Z718,Z5132,Z718,Z718⟩,⟨Z1515,Z5758,Z1515,Z1515⟩,⟨(R u112 Z2285 112),Z6512,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3433,Z7579,Z3433,Z3433⟩⟩,⟨⟨Z1016,(R Z5297 u127 127),Z1016,Z1016⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z5862 u127 127),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2464 48),Z6704,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3858,(R (R Z7717 u41 41) u105 105),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4887,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u96 (R u86 Z1229 86) 96),Z5561,(R u96 (R u86 Z1229 86) 96),(R u96 (R u86 Z1229 86) 96)⟩,⟨Z1953,(R Z6148 u71 71),Z1953,Z1953⟩,⟨(R u121 (R u113 Z2921 113) 121),(R (R (R Z7088 u41 41) u71 71) u105 105),(R u121 (R u113 Z2921 113) 121),(R u121 (R u113 Z2921 113) 121)⟩⟩,⟨⟨(R Z612 u75 75),Z5036,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R Z1410 u75 75),Z5681,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨(R Z2157 u41 41),(R (R Z6373 u41 41) u105 105),(R Z2157 u41 41),(R Z2157 u41 41)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),(R Z7342 u75 75),(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z748,Z5163,Z748,Z748⟩,⟨(R u96 (R u86 Z1560 86) 96),Z5784,(R u96 (R u86 Z1560 86) 96),(R u96 (R u86 Z1560 86) 96)⟩,⟨Z2336,Z6556,Z2336,Z2336⟩,⟨Z3512,(R (R Z7636 u41 41) u105 105),Z3512,Z3512⟩⟩,⟨⟨Z1037,Z5349,Z1037,Z1037⟩,⟨Z1800,Z5942,Z1800,Z1800⟩,⟨(R u112 Z2484 112),(R (R Z6799 u41 41) u105 105),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3883,Z7775,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4758,Z7812,Z159⟩,⟨(R u86 Z1128 86),(R Z5396 u127 127),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1845,Z6024,Z1845,Z1845⟩,⟨(R Z2680 u114 114),Z6861,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z405,Z4923,Z405,Z405⟩,⟨Z1307,Z5589,Z1307,Z1307⟩,⟨Z1978,Z6212,Z1978,Z1978⟩,⟨(R u121 Z2982 121),(R (R (R Z7154 u41 41) u71 71) u105 105),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z653,Z5066,Z653,Z653⟩,⟨(R u96 Z1458 96),(R Z5716 u127 127),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2211 u41 41),Z6432,(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨Z3223,(R (R Z7416 u41 41) u105 105),Z3223,Z3223⟩⟩,⟨⟨(R (R (R (R (R Z908 u2 2) u17 17) u22 22) u50 50) u146 146),Z5204,(R (R (R (R (R Z908 u2 2) u17 17) u22 22) u50 50) u146 146),(R (R (R (R (R Z908 u2 2) u17 17) u22 22) u50 50) u146 146)⟩,⟨(R u32 Z1630 32),Z5826,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2378 112),Z6612,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3658,(R (R Z7672 u41 41) u105 105),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z187,Z4778,Z187,Z187⟩,⟨(R u86 Z1147 86),Z5518,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z1869,Z6068,Z1869,Z1869⟩,⟨Z2807,(R (R Z6975 u41 41) u105 105),Z2807,Z2807⟩⟩,⟨⟨Z498,Z4966,Z498,Z498⟩,⟨Z1342,(R Z5624 u127 127),Z1342,Z1342⟩,⟨Z2020,(R Z6270 u75 75),Z2020,Z2020⟩,⟨Z3035,Z7238,Z3035,Z3035⟩⟩,⟨⟨Z692,Z5116,Z692,Z692⟩,⟨Z1500,Z5741,Z1500,Z1500⟩,⟨(R u48 Z2254 48),Z6472,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3333,(R (R Z7505 u41 41) u105 105),Z3333,Z3333⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),(R Z5267 u127 127),(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨(R u96 Z1652 96),Z5847,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2428 112),Z6660,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3759,(R (R Z7705 u41 41) u105 105),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z4857,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨(R Z1195 u71 71),Z5540,(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨Z1930,(R Z6109 u71 71),Z1930,Z1930⟩,⟨Z2864,(R Z7038 u71 71),Z2864,Z2864⟩⟩,⟨⟨(R u9 Z525 9),Z5007,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨Z1376,Z5661,Z1376,Z1376⟩,⟨(R u112 Z2064 112),Z6320,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3100,Z7281,Z3100,Z3100⟩⟩,⟨⟨Z723,Z5141,Z723,Z723⟩,⟨(R u32 Z1520 32),Z5765,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2303,Z6528,Z2303,Z2303⟩,⟨Z3439,Z7597,Z3439,Z3439⟩⟩,⟨⟨Z1021,Z5303,Z1021,Z1021⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5866,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2472 112),Z6714,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3862,Z7727,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z320,(R Z4903 u127 127),Z320,Z320⟩,⟨(R u96 (R u86 Z1238 86) 96),(R Z5565 u127 127),(R u96 (R u86 Z1238 86) 96),(R u96 (R u86 Z1238 86) 96)⟩,⟨Z1957,(R Z6160 u71 71),Z1957,Z1957⟩,⟨(R u121 (R u113 Z2934 113) 121),(R Z7118 u71 71),(R u121 (R u113 Z2934 113) 121),(R u121 (R u113 Z2934 113) 121)⟩⟩,⟨⟨Z617,(R Z5041 u127 127),Z617,Z617⟩,⟨(R u32 Z1419 32),Z5689,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2176,Z6388,Z2176,Z2176⟩,⟨Z3158,(R Z7349 u75 75),Z3158,Z3158⟩⟩,⟨⟨(R Z773 u75 75),Z5173,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1574 32),(R Z5795 u127 127),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2343 u105 105),Z6568,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3566,(R (R Z7645 u41 41) u105 105),Z3566,Z3566⟩⟩,⟨⟨Z1041,Z5359,Z1041,Z1041⟩,⟨(R (R Z1815 u97 97) u115 115),Z5956,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨Z2645,(R (R Z6822 u41 41) u105 105),Z2645,Z2645⟩,⟨Z4733,(R (R Z7779 u41 41) u105 105),Z4733,Z4733⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z4762,(R (R Z7820 u41 41) u105 105),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨(R u86 Z1133 86),Z5405,(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨Z1850,Z6036,Z1850,Z1850⟩,⟨(R (R (R (R Z2756 u22 22) u50 50) u53 53) u182 182),(R (R Z6866 u41 41) u105 105),(R (R (R (R Z2756 u22 22) u50 50) u53 53) u182 182),(R (R (R (R Z2756 u22 22) u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4928,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨Z1322,Z5602,Z1322,Z1322⟩,⟨Z1991,Z6228,Z1991,Z1991⟩,⟨(R Z2998 u114 114),(R Z7174 u75 75),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z660,Z5070,Z660,Z660⟩,⟨Z1479,(R Z5724 u127 127),Z1479,Z1479⟩,⟨Z2232,Z6445,Z2232,Z2232⟩,⟨Z3234,Z7440,Z3234,Z3234⟩⟩,⟨⟨Z941,Z5240,Z941,Z941⟩,⟨(R u32 Z1637 32),Z5830,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2388 112),Z6624,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3677,Z7682,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4782,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1160,Z5522,Z1160,Z1160⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z6076 u41 41) u105 105),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z6987,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4981,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1349,Z5636,Z1349,Z1349⟩,⟨(R Z2028 u71 71),(R Z6284 u75 75),(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨Z3054,Z7255,Z3054,Z3054⟩⟩,⟨⟨Z697,Z5121,Z697,Z697⟩,⟨Z1506,Z5745,Z1506,Z1506⟩,⟨(R u48 Z2261 48),Z6490,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3341,(R (R Z7539 u41 41) u105 105),Z3341,Z3341⟩⟩,⟨⟨Z997,Z5278,Z997,Z997⟩,⟨(R u96 Z1656 96),Z5853,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2434 112),Z6676,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3763,Z7709,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u86 Z276 86),Z4863,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1199 u71 71),Z5547,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z1937,(R Z6128 u71 71),Z1937,Z1937⟩,⟨Z2869,(R (R Z7053 u71 71) u75 75),Z2869,Z2869⟩⟩,⟨⟨Z565,Z5019,Z565,Z565⟩,⟨Z1385,Z5669,Z1385,Z1385⟩,⟨(R u112 Z2071 112),Z6332,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3105,(R Z7311 u75 75),Z3105,Z3105⟩⟩,⟨⟨Z737,(R Z5147 u127 127),Z737,Z737⟩,⟨(R u32 Z1532 32),Z5772,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2315,Z6536,Z2315,Z2315⟩,⟨Z3455,Z7608,Z3455,Z3455⟩⟩,⟨⟨Z1025,(R Z5309 u127 127),Z1025,Z1025⟩,⟨Z1770,(R Z5870 u127 127),Z1770,Z1770⟩,⟨(R u112 Z2476 112),(R (R (R Z6741 u41 41) u71 71) u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3875,(R (R Z7741 u41 41) u105 105),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z353,Z4909,Z353,Z353⟩,⟨(R u96 Z1245 96),Z5570,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1962,(R Z6170 u75 75),Z1962,Z1962⟩,⟨Z2958,(R Z7122 u71 71),Z2958,Z2958⟩⟩,⟨⟨Z622,Z5047,Z622,Z622⟩,⟨(R u32 Z1430 32),(R Z5697 u127 127),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2180,Z6408,Z2180,Z2180⟩,⟨Z3175,(R Z7376 u75 75),Z3175,Z3175⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5182 u127 127),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1578 32),(R Z5801 u127 127),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),Z6577,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3594,Z7657,Z3594,Z3594⟩⟩,⟨⟨(R (R (R (R (R Z1065 u5 5) u17 17) u22 22) u53 53) u149 149),Z5371,(R (R (R (R (R Z1065 u5 5) u17 17) u22 22) u53 53) u149 149),(R (R (R (R (R Z1065 u5 5) u17 17) u22 22) u53 53) u149 149)⟩,⟨Z1820,Z5972,Z1820,Z1820⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),Z6830,(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z4742,Z7790,Z4742,Z4742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z4748,(R (R Z7798 u41 41) u105 105),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,⟨(R u86 Z1076 86),Z5377,(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1828,(R (R Z6004 u41 41) u105 105),Z1828,Z1828⟩,⟨Z2672,Z6835,Z2672,Z2672⟩⟩,⟨⟨Z379,Z4914,Z379,Z379⟩,⟨(R u9 Z1260 9),(R Z5580 u127 127),(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z1971,Z6186,Z1971,Z1971⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7131 u71 71),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u9 Z631 9),Z5057,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1445 96),(R Z5704 u127 127),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2185 u105 105),Z6417,(R Z2185 u105 105),(R Z2185 u105 105)⟩,⟨Z3184,(R (R (R Z7381 u41 41) u75 75) u105 105),Z3184,Z3184⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z5189 u127 127),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1599 96),Z5812,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),Z6592,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3617,Z7664,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z174,Z4768,(R (R Z7825 u41 41) u105 105),Z174⟩,⟨(R u86 Z1140 86),Z5413,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1857,Z6046,Z1857,Z1857⟩,⟨(R u86 Z2776 86),(R Z6890 u71 71),(R u86 Z2776 86),(R u86 Z2776 86)⟩⟩,⟨⟨(R u9 Z460 9),Z4934,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨Z1330,Z5614,Z1330,Z1330⟩,⟨Z2002,(R Z6254 u75 75),Z2002,Z2002⟩,⟨Z3018,(R (R (R Z7181 u41 41) u75 75) u105 105),Z3018,Z3018⟩⟩,⟨⟨(R Z669 u73 73),Z5082,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1485,(R Z5731 u127 127),Z1485,Z1485⟩,⟨(R Z2240 u75 75),Z6460,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7468 u41 41) u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z968,Z5249,Z968,Z968⟩,⟨(R u96 Z1645 96),(R Z5836 u127 127),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2404 48),(R (R Z6636 u41 41) u105 105),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3715,Z7697,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4828,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1175,Z5529,Z1175,Z1175⟩,⟨Z1906,Z6092,Z1906,Z1906⟩,⟨(R (R Z2838 u115 115) u127 127),(R (R Z7002 u41 41) u105 105),(R (R Z2838 u115 115) u127 127),(R (R Z2838 u115 115) u127 127)⟩⟩,⟨⟨(R u9 Z513 9),Z4989,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨Z1355,Z5643,Z1355,Z1355⟩,⟨(R u48 Z2044 48),Z6302,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3074,(R (R Z7265 u41 41) u105 105),Z3074,Z3074⟩⟩,⟨⟨Z707,Z5128,Z707,Z707⟩,⟨Z1512,(R Z5751 u127 127),Z1512,Z1512⟩,⟨(R u112 Z2279 112),Z6504,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3399,(R (R Z7551 u41 41) u105 105),Z3399,Z3399⟩⟩,⟨⟨Z1009,Z5287,Z1009,Z1009⟩,⟨(R (R (R Z1734 u2 2) u33 33) u162 162),(R Z5859 u127 127),(R (R (R Z1734 u2 2) u33 33) u162 162),(R (R (R Z1734 u2 2) u33 33) u162 162)⟩,⟨(R u48 Z2458 48),Z6692,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3830,(R (R Z7714 u41 41) u105 105),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u86 Z287 86),(R Z4875 u127 127),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u32 Z1218 32),(R Z5558 u127 127),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1948,(R Z6136 u71 71),Z1948,Z1948⟩,⟨Z2890,(R (R Z7066 u71 71) u75 75),Z2890,Z2890⟩⟩,⟨⟨Z605,Z5027,Z605,Z605⟩,⟨(R Z1407 u75 75),Z5677,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨Z2154,Z6361,Z2154,Z2154⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z7325 u41 41) u75 75) u105 105),(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z742,Z5158,Z742,Z742⟩,⟨(R u96 (R u86 Z1556 86) 96),Z5779,(R u96 (R u86 Z1556 86) 96),(R u96 (R u86 Z1556 86) 96)⟩,⟨Z2330,(R (R Z6544 u41 41) u105 105),Z2330,Z2330⟩,⟨Z3467,(R (R Z7616 u41 41) u105 105),Z3467,Z3467⟩⟩,⟨⟨Z1031,Z5336,Z1031,Z1031⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z5922,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2481 112),(R Z6768 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3880,(R (R Z7752 u41 41) u105 105),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z139 u71 71) u75 75),Z4752,(R (R Z7802 u41 41) u105 105),(R (R Z139 u71 71) u75 75)⟩,⟨(R u86 Z1125 86),Z5391,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1840,Z6016,Z1840,Z1840⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R Z6849 u41 41) u105 105),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩⟩,⟨⟨(R Z401 u71 71),Z4919,(R Z401 u71 71),(R Z401 u71 71)⟩,⟨(R u121 Z1287 121),(R Z5585 u127 127),(R u121 Z1287 121),(R u121 Z1287 121)⟩,⟨Z1975,(R (R Z6205 u41 41) u105 105),Z1975,Z1975⟩,⟨(R u121 Z2975 121),(R (R (R Z7145 u41 41) u71 71) u105 105),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z647,Z5063,Z647,Z647⟩,⟨(R u96 Z1452 96),Z5710,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2189,(R (R Z6424 u41 41) u105 105),Z2189,Z2189⟩,⟨Z3208,(R Z7394 u75 75),Z3208,Z3208⟩⟩,⟨⟨(R (R (R (R Z905 u17 17) u22 22) u50 50) u146 146),Z5198,(R (R (R (R Z905 u17 17) u22 22) u50 50) u146 146),(R (R (R (R Z905 u17 17) u22 22) u50 50) u146 146)⟩,⟨(R u96 Z1604 96),Z5823,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2375 112),(R (R Z6601 u41 41) u105 105),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3653,(R (R Z7669 u41 41) u105 105),Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z184,Z4774,(R (R Z7829 u41 41) u105 105),Z184⟩,⟨(R u86 Z1144 86),(R Z5417 u127 127),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1863,Z6056,Z1863,Z1863⟩,⟨Z2795,(R (R Z6939 u41 41) u105 105),Z2795,Z2795⟩⟩,⟨⟨Z475,Z4946,Z475,Z475⟩,⟨Z1338,Z5619,Z1338,Z1338⟩,⟨Z2014,(R (R (R Z6266 u41 41) u75 75) u105 105),Z2014,Z2014⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7216,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z678,Z5111,Z678,Z678⟩,⟨Z1490,(R Z5737 u127 127),Z1490,Z1490⟩,⟨(R u48 Z2248 48),(R (R Z6466 u41 41) u105 105),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7472 u41 41) u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z5257 u127 127),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1649 96),(R Z5842 u127 127),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2409 48),(R (R Z6648 u41 41) u105 105),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3735,Z7702,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z247,Z4846,Z247,Z247⟩,⟨Z1187,Z5537,Z1187,Z1187⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6104 u71 71),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2847,(R (R Z7018 u41 41) u105 105),Z2847,Z2847⟩⟩,⟨⟨Z519,(R Z5001 u127 127),Z519,Z519⟩,⟨Z1371,(R Z5652 u127 127),Z1371,Z1371⟩,⟨(R u48 Z2050 48),Z6310,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3086,(R (R Z7275 u41 41) u105 105),Z3086,Z3086⟩⟩,⟨⟨Z719,Z5136,Z719,Z719⟩,⟨Z1516,Z5759,Z1516,Z1516⟩,⟨(R u112 Z2286 112),Z6516,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3434,(R (R Z7581 u41 41) u105 105),Z3434,Z3434⟩⟩,⟨⟨Z1017,Z5298,Z1017,Z1017⟩,⟨Z1749,Z5863,Z1749,Z1749⟩,⟨(R u48 Z2467 48),Z6708,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3859,Z7720,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z308,(R Z4888 u127 127),Z308,Z308⟩,⟨(R u96 Z1232 96),Z5562,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1954,(R Z6149 u71 71),Z1954,Z1954⟩,⟨(R u121 (R u113 Z2924 113) 121),(R (R (R Z7100 u41 41) u71 71) u105 105),(R u121 (R u113 Z2924 113) 121),(R u121 (R u113 Z2924 113) 121)⟩⟩,⟨⟨(R Z613 u75 75),Z5037,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R Z1411 u75 75),Z5683,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2158 u41 41),(R (R Z6375 u41 41) u105 105),(R Z2158 u41 41),(R Z2158 u41 41)⟩,⟨(R u121 Z3137 121),(R Z7345 u75 75),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z766,(R Z5164 u127 127),Z766,Z766⟩,⟨(R u96 Z1561 96),(R Z5785 u127 127),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2337,Z6560,Z2337,Z2337⟩,⟨Z3514,Z7637,Z3514,Z3514⟩⟩,⟨⟨Z1038,Z5353,Z1038,Z1038⟩,⟨Z1809,Z5946,Z1809,Z1809⟩,⟨(R u112 Z2485 112),Z6807,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3884,(R (R Z7776 u41 41) u105 105),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4759,Z7814,Z160⟩,⟨(R u86 Z1129 86),Z5399,(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1846,Z6026,Z1846,Z1846⟩,⟨Z2734,(R (R Z6863 u41 41) u105 105),Z2734,Z2734⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4924,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨Z1312,Z5591,Z1312,Z1312⟩,⟨Z1988,Z6216,Z1988,Z1988⟩,⟨Z2984,(R (R (R Z7155 u41 41) u71 71) u105 105),Z2984,Z2984⟩⟩,⟨⟨Z654,Z5067,Z654,Z654⟩,⟨Z1466,Z5718,Z1466,Z1466⟩,⟨(R Z2212 u41 41),Z6436,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3224,(R (R Z7427 u41 41) u105 105),Z3224,Z3224⟩⟩,⟨⟨(R u86 Z920 86),Z5235,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u32 Z1632 32),(R Z5827 u127 127),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2385 112),Z6613,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3660,Z7674,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4779,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1148,Z5519,Z1148,Z1148⟩,⟨Z1870,Z6072,Z1870,Z1870⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),Z6983,(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z501,Z4970,Z501,Z501⟩,⟨Z1343,Z5628,Z1343,Z1343⟩,⟨Z2024,(R Z6272 u75 75),Z2024,Z2024⟩,⟨(R u121 Z3041 121),(R (R Z7241 u41 41) u105 105),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z693,Z5117,Z693,Z693⟩,⟨Z1502,(R Z5742 u127 127),Z1502,Z1502⟩,⟨(R u48 Z2255 48),Z6480,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3335,(R (R Z7515 u41 41) u105 105),Z3335,Z3335⟩⟩,⟨⟨Z989,Z5271,Z989,Z989⟩,⟨(R u96 Z1653 96),(R Z5849 u127 127),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2429 112),Z6664,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3760,Z7706,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u22 22) u134 134),(R Z4858 u127 127),(R (R (R (R Z270 u2 2) u5 5) u22 22) u134 134),(R (R (R (R Z270 u2 2) u5 5) u22 22) u134 134)⟩,⟨Z1196,(R Z5541 u127 127),Z1196,Z1196⟩,⟨Z1931,(R Z6112 u71 71),Z1931,Z1931⟩,⟨Z2865,(R (R (R Z7046 u41 41) u71 71) u105 105),Z2865,Z2865⟩⟩,⟨⟨(R u9 Z528 9),Z5014,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨Z1380,(R Z5662 u127 127),Z1380,Z1380⟩,⟨(R u112 Z2065 112),(R (R Z6322 u41 41) u105 105),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3101,Z7282,Z3101,Z3101⟩⟩,⟨⟨Z724,Z5142,Z724,Z724⟩,⟨(R u32 Z1522 32),(R Z5767 u127 127),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2305,Z6529,Z2305,Z2305⟩,⟨Z3451,(R (R Z7598 u41 41) u105 105),Z3451,Z3451⟩⟩,⟨⟨Z1022,Z5304,Z1022,Z1022⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z5867 u127 127),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2473 112),(R (R Z6724 u41 41) u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3863,Z7729,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z4904,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨(R u96 (R u86 Z1241 86) 96),Z5567,(R u96 (R u86 Z1241 86) 96),(R u96 (R u86 Z1241 86) 96)⟩,⟨Z1958,(R Z6164 u71 71),Z1958,Z1958⟩,⟨(R u121 (R u113 Z2937 113) 121),(R Z7119 u71 71),(R u121 (R u113 Z2937 113) 121),(R u121 (R u113 Z2937 113) 121)⟩⟩,⟨⟨Z618,Z5042,Z618,Z618⟩,⟨(R u32 Z1420 32),(R Z5692 u127 127),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2177,Z6392,Z2177,Z2177⟩,⟨Z3163,(R (R (R Z7355 u41 41) u75 75) u105 105),Z3163,Z3163⟩⟩,⟨⟨(R Z774 u71 71),Z5176,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u32 Z1575 32),Z5796,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2344 u105 105),Z6569,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3572,(R (R Z7653 u41 41) u105 105),Z3572,Z3572⟩⟩,⟨⟨Z1042,Z5360,Z1042,Z1042⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z5960 u71 71),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨Z2646,Z6826,Z2646,Z2646⟩,⟨Z4734,(R (R Z7780 u41 41) u105 105),Z4734,Z4734⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z4763,(R (R Z7821 u41 41) u105 105),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨(R u86 Z1134 86),Z5408,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1851,(R Z6040 u75 75),Z1851,Z1851⟩,⟨(R (R (R (R Z2757 u22 22) u50 50) u53 53) u182 182),(R (R Z6867 u41 41) u105 105),(R (R (R (R Z2757 u22 22) u50 50) u53 53) u182 182),(R (R (R (R Z2757 u22 22) u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z4930,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨Z1325,Z5603,Z1325,Z1325⟩,⟨Z1993,Z6232,Z1993,Z1993⟩,⟨Z2999,(R Z7175 u75 75),Z2999,Z2999⟩⟩,⟨⟨Z664,(R Z5072 u127 127),Z664,Z664⟩,⟨Z1480,Z5726,Z1480,Z1480⟩,⟨(R Z2236 u105 105),Z6448,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3235,Z7443,Z3235,Z3235⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),Z5241,(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1639 32),(R Z5831 u127 127),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2389 112),Z6625,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3679,Z7684,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4793,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1161,Z5524,Z1161,Z1161⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),Z6080,(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2823,Z6988,Z2823,Z2823⟩⟩,⟨⟨(R Z508 u73 73),Z4982,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1350,(R Z5637 u127 127),Z1350,Z1350⟩,⟨(R u48 Z2035 48),(R Z6288 u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3060,Z7256,Z3060,Z3060⟩⟩,⟨⟨Z702,Z5122,Z702,Z702⟩,⟨Z1507,(R Z5746 u127 127),Z1507,Z1507⟩,⟨(R u112 Z2269 112),Z6492,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3393,(R (R Z7546 u41 41) u105 105),Z3393,Z3393⟩⟩,⟨⟨Z999,Z5279,Z999,Z999⟩,⟨(R u96 Z1657 96),Z5854,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2436 112),Z6680,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3764,Z7710,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z277,Z4865,Z277,Z277⟩,⟨(R Z1200 u71 71),Z5548,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z1940,(R Z6129 u71 71),Z1940,Z1940⟩,⟨Z2872,(R (R Z7057 u71 71) u75 75),Z2872,Z2872⟩⟩,⟨⟨Z567,(R Z5020 u127 127),Z567,Z567⟩,⟨Z1388,Z5670,Z1388,Z1388⟩,⟨(R u112 Z2073 112),Z6336,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3108,(R (R (R Z7313 u41 41) u75 75) u105 105),Z3108,Z3108⟩⟩,⟨⟨Z738,Z5150,Z738,Z738⟩,⟨(R u32 Z1535 32),(R Z5773 u127 127),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2317 u41 41),Z6540,(R Z2317 u41 41),(R Z2317 u41 41)⟩,⟨Z3456,(R (R Z7612 u41 41) u105 105),Z3456,Z3456⟩⟩,⟨⟨Z1027,(R Z5311 u127 127),Z1027,Z1027⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z5871 u127 127),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2477 112),(R Z6742 u71 71),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3876,(R (R Z7748 u41 41) u105 105),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z354,Z4910,Z354,Z354⟩,⟨(R u96 Z1247 96),(R Z5571 u127 127),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1963,Z6174,Z1963,Z1963⟩,⟨Z2959,(R Z7123 u71 71),Z2959,Z2959⟩⟩,⟨⟨(R u9 Z624 9),(R Z5050 u127 127),(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u32 Z1431 32),Z5698,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2181,Z6409,Z2181,Z2181⟩,⟨Z3176,(R (R (R Z7377 u41 41) u75 75) u105 105),Z3176,Z3176⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5183,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1579 32),Z5805,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2351 48),Z6580,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3596,Z7658,Z3596,Z3596⟩⟩,⟨⟨(R (R (R (R (R Z1067 u5 5) u17 17) u22 22) u53 53) u149 149),(R Z5372 u127 127),(R (R (R (R (R Z1067 u5 5) u17 17) u22 22) u53 53) u149 149),(R (R (R (R (R Z1067 u5 5) u17 17) u22 22) u53 53) u149 149)⟩,⟨Z1821,Z5980,Z1821,Z1821⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),Z6831,(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z4743,Z7793,Z4743,Z4743⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z117 65),Z4749,(R (R Z7799 u41 41) u105 105),(R u65 Z117 65)⟩,⟨(R (R Z1094 u81 81) u117 117),(R Z5381 u127 127),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1834,Z6008,Z1834,Z1834⟩,⟨Z2673,Z6836,Z2673,Z2673⟩⟩,⟨⟨Z391,Z4915,Z391,Z391⟩,⟨(R u9 Z1266 9),Z5581,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z1972,Z6188,Z1972,Z1972⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7134 u71 71),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩⟩,⟨⟨Z634,Z5059,Z634,Z634⟩,⟨(R u96 Z1446 96),Z5705,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2186 u105 105),Z6420,(R Z2186 u105 105),(R Z2186 u105 105)⟩,⟨Z3202,(R (R (R Z7382 u41 41) u75 75) u105 105),Z3202,Z3202⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5191 u127 127),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1600 96),(R Z5813 u127 127),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),Z6596,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3618,Z7666,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z175,Z4770,(R (R Z7826 u41 41) u105 105),Z175⟩,⟨(R u86 Z1141 86),(R Z5414 u127 127),(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1858,Z6048,Z1858,Z1858⟩,⟨(R u86 Z2780 86),(R (R (R Z6894 u41 41) u71 71) u105 105),(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨(R u9 Z469 9),Z4935,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨Z1333,Z5615,Z1333,Z1333⟩,⟨Z2004,(R Z6257 u75 75),Z2004,Z2004⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7182 u75 75),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩⟩,⟨⟨(R Z670 u73 73),Z5083,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨Z1486,Z5732,Z1486,Z1486⟩,⟨(R (R Z2241 u75 75) u105 105),Z6462,(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7469 u41 41) u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z970,Z5252,Z970,Z970⟩,⟨(R u96 Z1646 96),(R Z5837 u127 127),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2405 48),(R (R Z6640 u41 41) u105 105),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3716,(R (R Z7698 u41 41) u105 105),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4837 u127 127),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1178,Z5530,Z1178,Z1178⟩,⟨(R (R Z1918 u97 97) u117 117),Z6097,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R (R Z2839 u115 115) u117 117) u127 127),(R (R Z7009 u41 41) u105 105),(R (R (R Z2839 u115 115) u117 117) u127 127),(R (R (R Z2839 u115 115) u117 117) u127 127)⟩⟩,⟨⟨(R u9 Z515 9),(R Z4990 u127 127),(R u9 Z515 9),(R u9 Z515 9)⟩,⟨Z1356,(R Z5646 u127 127),Z1356,Z1356⟩,⟨(R u48 Z2045 48),Z6304,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3075,(R (R Z7272 u41 41) u105 105),Z3075,Z3075⟩⟩,⟨⟨Z715,Z5129,Z715,Z715⟩,⟨Z1513,(R Z5752 u127 127),Z1513,Z1513⟩,⟨(R u112 Z2280 112),(R (R Z6506 u41 41) u105 105),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3405,Z7567,Z3405,Z3405⟩⟩,⟨⟨Z1014,Z5292,Z1014,Z1014⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),Z5860,(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2460 48),Z6696,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3831,(R (R Z7715 u41 41) u105 105),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u86 Z289 86),(R Z4882 u127 127),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u32 Z1219 32),Z5559,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1950,(R Z6140 u71 71),Z1950,Z1950⟩,⟨Z2891,(R Z7071 u71 71),Z2891,Z2891⟩⟩,⟨⟨Z606,(R Z5028 u127 127),Z606,Z606⟩,⟨Z1408,Z5678,Z1408,Z1408⟩,⟨Z2155,Z6365,Z2155,Z2155⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z7328 u75 75),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z743,Z5159,Z743,Z743⟩,⟨(R u96 Z1557 96),Z5781,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2331,Z6548,Z2331,Z2331⟩,⟨Z3508,(R (R Z7617 u41 41) u105 105),Z3508,Z3508⟩⟩,⟨⟨Z1035,Z5337,Z1035,Z1035⟩,⟨Z1796,Z5930,Z1796,Z1796⟩,⟨(R u112 Z2482 112),(R (R (R Z6772 u41 41) u75 75) u105 105),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3881,(R (R Z7753 u41 41) u105 105),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4754,Z7805,Z141⟩,⟨(R u86 Z1126 86),Z5393,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1843,Z6020,Z1843,Z1843⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R Z6856 u41 41) u105 105),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩⟩,⟨⟨(R Z403 u71 71),(R Z4920 u127 127),(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u121 Z1293 121),(R Z5586 u127 127),(R u121 Z1293 121),(R u121 Z1293 121)⟩,⟨Z1976,(R (R Z6206 u41 41) u105 105),Z1976,Z1976⟩,⟨(R u121 Z2976 121),(R (R (R Z7152 u41 41) u71 71) u105 105),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z648,Z5064,Z648,Z648⟩,⟨(R u96 Z1456 96),Z5712,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2208,Z6428,Z2208,Z2208⟩,⟨Z3210,(R (R Z7404 u41 41) u105 105),Z3210,Z3210⟩⟩,⟨⟨(R (R (R (R (R Z906 u2 2) u17 17) u22 22) u50 50) u146 146),Z5202,(R (R (R (R (R Z906 u2 2) u17 17) u22 22) u50 50) u146 146),(R (R (R (R (R Z906 u2 2) u17 17) u22 22) u50 50) u146 146)⟩,⟨(R u96 Z1606 96),Z5824,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),(R (R Z6604 u41 41) u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3654,(R (R Z7670 u41 41) u105 105),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z185,Z4775,(R (R Z7830 u41 41) u105 105),Z185⟩,⟨(R u86 Z1145 86),Z5513,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1865,Z6060,Z1865,Z1865⟩,⟨Z2796,(R (R Z6952 u41 41) u105 105),Z2796,Z2796⟩⟩,⟨⟨Z478,Z4948,Z478,Z478⟩,⟨Z1339,Z5620,Z1339,Z1339⟩,⟨Z2015,(R (R (R Z6267 u41 41) u75 75) u105 105),Z2015,Z2015⟩,⟨(R u121 Z3028 121),(R (R Z7220 u41 41) u105 105),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z680,(R Z5114 u127 127),Z680,Z680⟩,⟨Z1497,Z5738,Z1497,Z1497⟩,⟨(R u48 Z2249 48),(R (R Z6467 u41 41) u105 105),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7473 u41 41) u105 105),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5263,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨(R u96 Z1650 96),Z5845,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2410 48),(R (R Z6652 u41 41) u105 105),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3741,Z7703,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z262,(R Z4848 u127 127),Z262,Z262⟩,⟨Z1189,Z5538,Z1189,Z1189⟩,⟨Z1924,(R (R Z6105 u71 71) u75 75),Z1924,Z1924⟩,⟨Z2861,(R (R Z7020 u41 41) u105 105),Z2861,Z2861⟩⟩,⟨⟨Z522,Z5003,Z522,Z522⟩,⟨Z1374,Z5656,Z1374,Z1374⟩,⟨(R u112 Z2058 112),Z6313,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3092,(R (R Z7276 u41 41) u105 105),Z3092,Z3092⟩⟩,⟨⟨Z720,(R Z5137 u127 127),Z720,Z720⟩,⟨Z1517,(R Z5760 u127 127),Z1517,Z1517⟩,⟨(R u112 Z2287 112),Z6520,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3436,Z7584,Z3436,Z3436⟩⟩,⟨⟨Z1018,Z5301,Z1018,Z1018⟩,⟨(R (R Z1759 u97 97) u114 114),Z5864,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2469 48),Z6710,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3860,Z7722,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z309,(R Z4900 u127 127),Z309,Z309⟩,⟨(R u96 Z1235 96),Z5563,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1955,(R Z6153 u71 71),Z1955,Z1955⟩,⟨(R u121 (R u113 Z2928 113) 121),(R Z7107 u71 71),(R u121 (R u113 Z2928 113) 121),(R u121 (R u113 Z2928 113) 121)⟩⟩,⟨⟨(R Z614 u75 75),Z5039,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R Z1412 u75 75),Z5684,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R Z2159 u41 41),(R (R Z6376 u41 41) u105 105),(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨(R u121 Z3150 121),(R (R (R Z7346 u41 41) u75 75) u105 105),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R Z771 u71 71) u75 75),(R Z5171 u127 127),(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨Z1572,(R Z5787 u127 127),Z1572,Z1572⟩,⟨Z2341,Z6564,Z2341,Z2341⟩,⟨Z3515,Z7639,Z3515,Z3515⟩⟩,⟨⟨Z1039,Z5355,Z1039,Z1039⟩,⟨(R (R Z1812 u97 97) u115 115),Z5950,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2487 112),(R (R Z6811 u41 41) u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3885,(R (R Z7777 u41 41) u105 105),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4760,(R (R Z7818 u41 41) u105 105),Z161⟩,⟨(R u86 Z1130 86),(R Z5402 u127 127),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1847,Z6028,Z1847,Z1847⟩,⟨Z2748,(R (R Z6864 u41 41) u105 105),Z2748,Z2748⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4926,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1315,Z5592,Z1315,Z1315⟩,⟨Z1989,Z6220,Z1989,Z1989⟩,⟨Z2985,(R (R (R Z7156 u41 41) u71 71) u105 105),Z2985,Z2985⟩⟩,⟨⟨Z658,Z5068,Z658,Z658⟩,⟨Z1475,Z5720,Z1475,Z1475⟩,⟨Z2214,Z6440,Z2214,Z2214⟩,⟨Z3228,Z7435,Z3228,Z3228⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5236,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u32 Z1634 32),Z5828,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2386 112),Z6616,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3672,Z7675,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4780,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1151,(R Z5520 u127 127),Z1151,Z1151⟩,⟨Z1871,(R (R Z6073 u41 41) u105 105),Z1871,Z1871⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R Z6985 u41 41) u105 105),(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩⟩,⟨⟨Z504,Z4971,Z504,Z504⟩,⟨Z1347,(R Z5631 u127 127),Z1347,Z1347⟩,⟨(R Z2025 u71 71),(R Z6276 u75 75),(R Z2025 u71 71),(R Z2025 u71 71)⟩,⟨(R (R Z3050 u115 115) u127 127),Z7242,(R (R Z3050 u115 115) u127 127),(R (R Z3050 u115 115) u127 127)⟩⟩,⟨⟨Z694,Z5118,Z694,Z694⟩,⟨Z1503,Z5743,Z1503,Z1503⟩,⟨(R u48 Z2259 48),Z6484,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3337,(R (R Z7524 u41 41) u105 105),Z3337,Z3337⟩⟩,⟨⟨Z992,Z5272,Z992,Z992⟩,⟨(R u96 Z1654 96),(R Z5851 u127 127),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2431 112),Z6668,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3761,Z7707,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u134 134),Z4860,(R (R (R (R Z272 u2 2) u5 5) u22 22) u134 134),(R (R (R (R Z272 u2 2) u5 5) u22 22) u134 134)⟩,⟨(R Z1197 u71 71),Z5543,(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨Z1932,(R Z6120 u71 71),Z1932,Z1932⟩,⟨Z2866,(R Z7047 u71 71),Z2866,Z2866⟩⟩,⟨⟨Z531,Z5015,Z531,Z531⟩,⟨Z1382,Z5666,Z1382,Z1382⟩,⟨(R u112 Z2067 112),(R (R Z6324 u41 41) u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3103,(R Z7294 u75 75),Z3103,Z3103⟩⟩,⟨⟨Z735,Z5143,Z735,Z735⟩,⟨(R u32 Z1523 32),Z5768,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2309,Z6530,Z2309,Z2309⟩,⟨Z3452,Z7601,Z3452,Z3452⟩⟩,⟨⟨Z1023,Z5305,Z1023,Z1023⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z5868 u127 127),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2474 112),(R Z6731 u71 71),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3873,Z7730,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z4907,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨(R u96 (R u86 Z1242 86) 96),Z5568,(R u96 (R u86 Z1242 86) 96),(R u96 (R u86 Z1242 86) 96)⟩,⟨Z1959,(R Z6165 u71 71),Z1959,Z1959⟩,⟨(R u121 (R Z2942 u105 105) 121),(R Z7120 u71 71),(R u121 (R Z2942 u105 105) 121),(R u121 (R Z2942 u105 105) 121)⟩⟩,⟨⟨(R u9 Z619 9),Z5045,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1425 32),Z5694,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2178,Z6402,Z2178,Z2178⟩,⟨Z3166,(R (R (R Z7363 u41 41) u75 75) u105 105),Z3166,Z3166⟩⟩,⟨⟨(R (R Z775 u71 71) u75 75),(R Z5177 u127 127),(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R u32 Z1576 32),Z5797,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2345,Z6572,Z2345,Z2345⟩,⟨Z3575,Z7654,Z3575,Z3575⟩⟩,⟨⟨(R (R (R (R Z1063 u5 5) u17 17) u22 22) u149 149),(R Z5362 u127 127),(R (R (R (R Z1063 u5 5) u17 17) u22 22) u149 149),(R (R (R (R Z1063 u5 5) u17 17) u22 22) u149 149)⟩,⟨Z1818,Z5964,Z1818,Z1818⟩,⟨Z2647,Z6828,Z2647,Z2647⟩,⟨Z4737,(R (R Z7781 u41 41) u105 105),Z4737,Z4737⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z4764,(R (R Z7822 u41 41) u105 105),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨(R u86 Z1137 86),Z5409,(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1852,Z6041,Z1852,Z1852⟩,⟨(R (R (R (R Z2759 u22 22) u50 50) u53 53) u182 182),(R (R Z6868 u41 41) u105 105),(R (R (R (R Z2759 u22 22) u50 50) u53 53) u182 182),(R (R (R (R Z2759 u22 22) u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4931,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1327,Z5608,Z1327,Z1327⟩,⟨Z1994,(R Z6234 u75 75),Z1994,Z1994⟩,⟨Z3005,(R Z7178 u75 75),Z3005,Z3005⟩⟩,⟨⟨(R Z665 u73 73),Z5074,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1481,Z5727,Z1481,Z1481⟩,⟨(R (R Z2237 u75 75) u105 105),Z6452,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3236,(R (R Z7446 u41 41) u105 105),Z3236,Z3236⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),Z5242,(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u32 Z1642 32),Z5832,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2390 112),Z6628,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3684,Z7688,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4795,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1162,Z5525,Z1162,Z1162⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),Z6084,(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2834 u115 115) u117 117) u127 127),Z6990,(R (R (R Z2834 u115 115) u117 117) u127 127),(R (R (R Z2834 u115 115) u117 117) u127 127)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4984,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨Z1352,Z5638,Z1352,Z1352⟩,⟨(R u48 Z2038 48),(R Z6289 u75 75),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3061,(R (R Z7258 u41 41) u105 105),Z3061,Z3061⟩⟩,⟨⟨Z703,Z5125,Z703,Z703⟩,⟨Z1508,Z5748,Z1508,Z1508⟩,⟨(R u112 Z2273 112),Z6493,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3394,(R (R Z7548 u41 41) u105 105),Z3394,Z3394⟩⟩,⟨⟨Z1001,Z5280,Z1001,Z1001⟩,⟨(R u96 Z1658 96),Z5855,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R Z2453 u127 127),Z6684,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3827,Z7711,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u86 Z281 86),Z4866,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u32 Z1206 32),(R Z5550 u127 127),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1943,(R Z6130 u71 71),Z1943,Z1943⟩,⟨Z2873,(R (R Z7059 u71 71) u75 75),Z2873,Z2873⟩⟩,⟨⟨Z588,Z5022,Z588,Z588⟩,⟨Z1395,(R Z5671 u127 127),Z1395,Z1395⟩,⟨(R u112 Z2074 112),Z6340,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3109,(R Z7320 u75 75),Z3109,Z3109⟩⟩,⟨⟨Z739,Z5151,Z739,Z739⟩,⟨(R u96 Z1546 96),Z5775,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2318 u41 41),(R (R Z6541 u41 41) u105 105),(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3458,(R (R Z7613 u41 41) u105 105),Z3458,Z3458⟩⟩,⟨⟨Z1028,(R Z5312 u127 127),Z1028,Z1028⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R Z5872 u127 127),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨(R u112 Z2478 112),(R Z6745 u71 71),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3877,(R (R Z7749 u41 41) u105 105),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z366,Z4911,Z366,Z366⟩,⟨Z1254,Z5574,Z1254,Z1254⟩,⟨Z1967,Z6180,Z1967,Z1967⟩,⟨Z2962,(R Z7124 u71 71),Z2962,Z2962⟩⟩,⟨⟨(R u9 Z625 9),(R Z5053 u127 127),(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u32 Z1432 32),Z5700,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2182,Z6412,Z2182,Z2182⟩,⟨Z3180,(R (R (R Z7378 u41 41) u75 75) u105 105),Z3180,Z3180⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5184,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1580 32),(R Z5806 u127 127),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2352 48),Z6584,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3614,Z7659,Z3614,Z3614⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5373,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1822,Z5992,Z1822,Z1822⟩,⟨(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R Z6832 u41 41) u105 105),(R (R (R Z2651 u50 50) u51 51) u180 180),(R (R (R Z2651 u50 50) u51 51) u180 180)⟩,⟨Z4744,Z7794,Z4744,Z4744⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z118 65),(R Z4750 u127 127),(R (R Z7800 u41 41) u105 105),(R u65 Z118 65)⟩,⟨(R u86 Z1122 86),Z5386,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1837,Z6012,Z1837,Z1837⟩,⟨Z2674,Z6838,Z2674,Z2674⟩⟩,⟨⟨Z392,Z4916,Z392,Z392⟩,⟨Z1281,(R Z5583 u127 127),Z1281,Z1281⟩,⟨Z1973,Z6192,Z1973,Z1973⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R Z7135 u71 71),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩⟩,⟨⟨(R u9 Z637 9),Z5060,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1450 96),(R Z5706 u127 127),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2187 u105 105),(R (R Z6421 u41 41) u105 105),(R Z2187 u105 105),(R Z2187 u105 105)⟩,⟨Z3206,(R Z7385 u75 75),Z3206,Z3206⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5192 u127 127),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1601 96),(R Z5815 u127 127),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2363 48),Z6597,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3619,(R (R Z7667 u41 41) u105 105),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z176,Z4771,(R (R Z7827 u41 41) u105 105),Z176⟩,⟨(R u86 Z1142 86),Z5415,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1859,Z6052,Z1859,Z1859⟩,⟨(R (R Z2781 u114 114) u117 117),(R (R Z6910 u41 41) u105 105),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z471,(R Z4936 u127 127),Z471,Z471⟩,⟨Z1335,(R Z5616 u127 127),Z1335,Z1335⟩,⟨Z2006,(R Z6260 u75 75),Z2006,Z2006⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R Z7195 u41 41) u105 105),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩⟩,⟨⟨Z671,(R Z5087 u127 127),Z671,Z671⟩,⟨Z1487,Z5733,Z1487,Z1487⟩,⟨Z2242,Z6464,Z2242,Z2242⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7470 u41 41) u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z979,Z5253,Z979,Z979⟩,⟨(R u96 Z1647 96),Z5838,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),(R (R Z6641 u41 41) u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3719,Z7699,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4839,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1181,(R Z5531 u127 127),Z1181,Z1181⟩,⟨(R (R Z1920 u97 97) u117 117),Z6098,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2840,(R (R Z7016 u41 41) u105 105),Z2840,Z2840⟩⟩,⟨⟨(R u9 Z516 9),Z4993,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨Z1359,(R Z5649 u127 127),Z1359,Z1359⟩,⟨(R u48 Z2047 48),Z6308,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3077,(R (R Z7273 u41 41) u105 105),Z3077,Z3077⟩⟩,⟨⟨Z716,Z5131,Z716,Z716⟩,⟨Z1514,Z5757,Z1514,Z1514⟩,⟨(R u112 Z2281 112),(R (R Z6508 u41 41) u105 105),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3432,(R (R Z7571 u41 41) u105 105),Z3432,Z3432⟩⟩,⟨⟨Z1015,Z5293,Z1015,Z1015⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R Z5861 u127 127),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨(R u48 Z2461 48),Z6700,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3832,(R (R Z7716 u41 41) u105 105),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u86 Z293 86),Z4883,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u32 Z1221 32),Z5560,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1951,(R (R (R Z6144 u41 41) u71 71) u105 105),Z1951,Z1951⟩,⟨Z2892,(R (R (R Z7075 u41 41) u71 71) u105 105),Z2892,Z2892⟩⟩,⟨⟨Z607,(R Z5035 u127 127),Z607,Z607⟩,⟨(R Z1409 u75 75),(R Z5679 u127 127),(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2156,Z6372,Z2156,Z2156⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z7336 u41 41) u75 75) u105 105),(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩⟩,⟨⟨Z747,Z5160,Z747,Z747⟩,⟨(R u96 (R u86 Z1559 86) 96),(R Z5782 u127 127),(R u96 (R u86 Z1559 86) 96),(R u96 (R u86 Z1559 86) 96)⟩,⟨Z2335,Z6552,Z2335,Z2335⟩,⟨Z3510,Z7635,Z3510,Z3510⟩⟩,⟨⟨Z1036,(R Z5339 u127 127),Z1036,Z1036⟩,⟨Z1798,Z5934,Z1798,Z1798⟩,⟨(R u112 Z2483 112),(R (R Z6786 u41 41) u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3882,(R (R Z7769 u41 41) u105 105),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4757,Z7807,Z158⟩,⟨(R u86 Z1127 86),Z5394,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1844,Z6022,Z1844,Z1844⟩,⟨(R (R Z2678 u114 114) u115 115),Z6860,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩⟩,⟨⟨(R Z404 u71 71),Z4921,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5588,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨Z1977,(R (R Z6208 u41 41) u105 105),Z1977,Z1977⟩,⟨(R u121 Z2978 121),(R (R (R Z7153 u41 41) u71 71) u105 105),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z652,Z5065,Z652,Z652⟩,⟨(R u96 Z1457 96),Z5715,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2209,Z6429,Z2209,Z2209⟩,⟨Z3222,Z7412,Z3222,Z3222⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5203,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R Z1624 u127 127),Z5825,(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u112 Z2377 112),Z6608,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3656,(R (R Z7671 u41 41) u105 105),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z186,Z4777,(R (R Z7832 u41 41) u105 105),Z186⟩,⟨(R u86 Z1146 86),Z5514,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1866,Z6064,Z1866,Z1866⟩,⟨Z2797,(R (R Z6964 u41 41) u105 105),Z2797,Z2797⟩⟩,⟨⟨Z497,(R Z4951 u127 127),Z497,Z497⟩,⟨Z1341,Z5623,Z1341,Z1341⟩,⟨Z2017,(R (R (R Z6268 u41 41) u75 75) u105 105),Z2017,Z2017⟩,⟨(R u121 Z3029 121),(R (R Z7231 u41 41) u105 105),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z690,Z5115,Z690,Z690⟩,⟨Z1498,Z5740,Z1498,Z1498⟩,⟨(R u48 Z2253 48),(R (R Z6468 u41 41) u105 105),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3331,(R (R Z7494 u41 41) u105 105),Z3331,Z3331⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5266,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨(R u96 Z1651 96),(R Z5846 u127 127),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2411 48),Z6656,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3758,Z7704,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R (R (R (R Z268 u2 2) u5 5) u22 22) u134 134),Z4854,(R (R (R (R Z268 u2 2) u5 5) u22 22) u134 134),(R (R (R (R Z268 u2 2) u5 5) u22 22) u134 134)⟩,⟨Z1192,Z5539,Z1192,Z1192⟩,⟨Z1927,(R (R Z6108 u71 71) u75 75),Z1927,Z1927⟩,⟨Z2862,(R (R Z7037 u71 71) u75 75),Z2862,Z2862⟩⟩,⟨⟨(R u9 Z524 9),Z5005,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨Z1375,Z5658,Z1375,Z1375⟩,⟨(R u112 Z2061 112),Z6318,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3093,(R (R Z7277 u41 41) u105 105),Z3093,Z3093⟩⟩,⟨⟨Z721,Z5138,Z721,Z721⟩,⟨Z1518,Z5764,Z1518,Z1518⟩,⟨Z2295,Z6524,Z2295,Z2295⟩,⟨Z3437,(R (R Z7590 u41 41) u105 105),Z3437,Z3437⟩⟩,⟨⟨Z1019,(R Z5302 u127 127),Z1019,Z1019⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z5865 u127 127),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2471 48),Z6712,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3861,Z7723,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z310,(R Z4902 u127 127),Z310,Z310⟩,⟨(R u96 Z1236 96),Z5564,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z1956,(R Z6156 u71 71),Z1956,Z1956⟩,⟨(R u121 (R u113 Z2930 113) 121),(R (R (R Z7111 u41 41) u71 71) u105 105),(R u121 (R u113 Z2930 113) 121),(R u121 (R u113 Z2930 113) 121)⟩⟩,⟨⟨(R Z616 u75 75),Z5040,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1414 32),(R Z5686 u127 127),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2162,Z6380,Z2162,Z2162⟩,⟨(R (R Z3155 u117 117) u127 127),(R Z7347 u75 75),(R (R Z3155 u117 117) u127 127),(R (R Z3155 u117 117) u127 127)⟩⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z5172,(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,⟨(R u32 Z1573 32),(R Z5788 u127 127),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2342 u105 105),Z6565,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3564,Z7642,Z3564,Z3564⟩⟩,⟨⟨Z1040,Z5357,Z1040,Z1040⟩,⟨(R (R Z1814 u97 97) u115 115),Z5951,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨Z2628,Z6818,Z2628,Z2628⟩,⟨Z3886,(R (R Z7778 u41 41) u105 105),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z4761,(R (R Z7819 u41 41) u105 105),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨(R u86 Z1131 86),Z5404,(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1848,(R Z6032 u71 71),Z1848,Z1848⟩,⟨(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R Z6865 u41 41) u105 105),(R (R (R Z2755 u50 50) u53 53) u182 182),(R (R (R Z2755 u50 50) u53 53) u182 182)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4927,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1316,(R Z5597 u127 127),Z1316,Z1316⟩,⟨Z1990,Z6224,Z1990,Z1990⟩,⟨Z2988,(R (R (R Z7157 u41 41) u71 71) u105 105),Z2988,Z2988⟩⟩,⟨⟨Z659,Z5069,Z659,Z659⟩,⟨Z1477,Z5723,Z1477,Z1477⟩,⟨Z2223,Z6444,Z2223,Z2223⟩,⟨Z3233,(R (R Z7437 u41 41) u105 105),Z3233,Z3233⟩⟩,⟨⟨Z936,Z5238,Z936,Z936⟩,⟨(R u32 Z1636 32),Z5829,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2387 112),Z6620,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3675,Z7677,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4781,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1152,Z5521,Z1152,Z1152⟩,⟨Z1873,(R (R Z6074 u41 41) u105 105),Z1873,Z1873⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),Z6986,(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4979,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨Z1348,Z5632,Z1348,Z1348⟩,⟨(R Z2027 u71 71),(R Z6280 u75 75),(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨Z3052,(R (R Z7250 u41 41) u105 105),Z3052,Z3052⟩⟩,⟨⟨Z695,Z5120,Z695,Z695⟩,⟨Z1504,Z5744,Z1504,Z1504⟩,⟨(R u48 Z2260 48),Z6488,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3339,(R (R Z7532 u41 41) u105 105),Z3339,Z3339⟩⟩,⟨⟨Z993,Z5274,Z993,Z993⟩,⟨(R u96 Z1655 96),(R Z5852 u127 127),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2432 112),Z6672,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3762,Z7708,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z275,Z4861,Z275,Z275⟩,⟨(R Z1198 u71 71),Z5544,(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨Z1934,(R Z6124 u71 71),Z1934,Z1934⟩,⟨Z2867,(R Z7051 u71 71),Z2867,Z2867⟩⟩,⟨⟨(R (R Z537 u3 3) u139 139),Z5016,(R (R Z537 u3 3) u139 139),(R (R Z537 u3 3) u139 139)⟩,⟨Z1383,Z5668,Z1383,Z1383⟩,⟨(R u112 Z2070 112),Z6328,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3104,(R (R (R Z7300 u41 41) u75 75) u105 105),Z3104,Z3104⟩⟩,⟨⟨Z736,Z5146,Z736,Z736⟩,⟨(R u32 Z1531 32),Z5770,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2311,Z6532,Z2311,Z2311⟩,⟨Z3454,(R (R Z7605 u41 41) u105 105),Z3454,Z3454⟩⟩,⟨⟨Z1024,(R Z5306 u127 127),Z1024,Z1024⟩,⟨Z1765,Z5869,Z1765,Z1765⟩,⟨(R u112 Z2475 112),(R Z6737 u71 71),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3874,(R (R Z7734 u41 41) u105 105),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z4908,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨(R u96 Z1244 96),Z5569,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1960,(R Z6168 u71 71),Z1960,Z1960⟩,⟨Z2946,(R (R (R Z7121 u41 41) u71 71) u105 105),Z2946,Z2946⟩⟩,⟨⟨Z621,(R Z5046 u127 127),Z621,Z621⟩,⟨(R u32 Z1426 32),Z5695,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2179,Z6404,Z2179,Z2179⟩,⟨Z3167,(R (R (R Z7370 u41 41) u75 75) u105 105),Z3167,Z3167⟩⟩,⟨⟨Z777,Z5181,Z777,Z777⟩,⟨(R u32 Z1577 32),Z5800,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2349 48),(R (R Z6576 u41 41) u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3589,Z7656,Z3589,Z3589⟩⟩,⟨⟨(R (R (R (R Z1064 u17 17) u22 22) u53 53) u149 149),Z5368,(R (R (R (R Z1064 u17 17) u22 22) u53 53) u149 149),(R (R (R (R Z1064 u17 17) u22 22) u53 53) u149 149)⟩,⟨Z1819,(R Z5968 u75 75),Z1819,Z1819⟩,⟨Z2648,Z6829,Z2648,Z2648⟩,⟨Z4740,Z7786,Z4740,Z4740⟩⟩⟩⟩,⟨⟨⟨⟨Z172,Z4765,(R (R Z7823 u41 41) u105 105),Z172⟩,⟨(R u86 Z1138 86),Z5410,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1854,Z6042,Z1854,Z1854⟩,⟨Z2774,Z6881,Z2774,Z2774⟩⟩,⟨⟨(R (R u9 Z429 9) u41 41),Z4932,(R (R u9 Z429 9) u41 41),(R (R u9 Z429 9) u41 41)⟩,⟨Z1328,Z5610,Z1328,Z1328⟩,⟨Z1996,(R Z6244 u75 75),Z1996,Z1996⟩,⟨Z3006,(R Z7179 u75 75),Z3006,Z3006⟩⟩,⟨⟨(R Z666 u73 73),Z5078,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨Z1483,Z5728,Z1483,Z1483⟩,⟨(R (R Z2238 u75 75) u105 105),Z6454,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3264,(R (R Z7454 u41 41) u105 105),Z3264,Z3264⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R Z5246 u127 127),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u96 Z1643 96),Z5833,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2402 48),(R (R Z6629 u41 41) u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3708,(R (R Z7690 u41 41) u105 105),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4798 u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1164,Z5526,Z1164,Z1164⟩,⟨Z1899,Z6085,Z1899,Z1899⟩,⟨(R (R (R Z2835 u115 115) u117 117) u127 127),Z6991,(R (R (R Z2835 u115 115) u117 117) u127 127),(R (R (R Z2835 u115 115) u117 117) u127 127)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4985,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨Z1353,Z5641,Z1353,Z1353⟩,⟨(R u48 Z2039 48),(R Z6292 u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3066,Z7259,Z3066,Z3066⟩⟩,⟨⟨Z704,(R Z5126 u127 127),Z704,Z704⟩,⟨Z1509,(R Z5749 u127 127),Z1509,Z1509⟩,⟨(R u112 Z2274 112),Z6496,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3395,(R (R Z7549 u41 41) u105 105),Z3395,Z3395⟩⟩,⟨⟨Z1003,Z5283,Z1003,Z1003⟩,⟨Z1712,(R Z5856 u127 127),Z1712,Z1712⟩,⟨(R u48 Z2456 48),Z6685,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3828,(R (R Z7712 u41 41) u105 105),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z282,(R Z4867 u127 127),Z282,Z282⟩,⟨(R u32 Z1209 32),Z5551,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1945,(R Z6132 u71 71),Z1945,Z1945⟩,⟨Z2879,(R (R (R (R Z7061 u41 41) u71 71) u75 75) u105 105),Z2879,Z2879⟩⟩,⟨⟨Z590,Z5023,Z590,Z590⟩,⟨Z1397,Z5673,Z1397,Z1397⟩,⟨(R u112 Z2076 112),Z6344,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3115,(R Z7321 u75 75),Z3115,Z3115⟩⟩,⟨⟨Z740,Z5155,Z740,Z740⟩,⟨(R u96 (R u86 Z1547 86) 96),Z5776,(R u96 (R u86 Z1547 86) 96),(R u96 (R u86 Z1547 86) 96)⟩,⟨Z2319,(R (R Z6542 u41 41) u105 105),Z2319,Z2319⟩,⟨Z3460,(R (R Z7614 u41 41) u105 105),Z3460,Z3460⟩⟩,⟨⟨Z1029,Z5330,Z1029,Z1029⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),Z5906,(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u112 Z2479 112),(R Z6746 u71 71),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3878,(R (R Z7750 u41 41) u105 105),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z377,Z4912,Z377,Z377⟩,⟨Z1255,(R Z5576 u127 127),Z1255,Z1255⟩,⟨Z1968,Z6182,Z1968,Z1968⟩,⟨Z2965,(R Z7126 u71 71),Z2965,Z2965⟩⟩,⟨⟨Z628,(R Z5055 u127 127),Z628,Z628⟩,⟨(R u96 Z1440 96),(R Z5701 u127 127),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2183 u105 105),Z6413,(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3181,(R (R (R Z7379 u41 41) u75 75) u105 105),Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5185,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1581 32),Z5809,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2359 48),Z6585,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3615,(R (R Z7660 u41 41) u105 105),Z3615,Z3615⟩⟩,⟨⟨(R u86 Z1070 86),Z5374,(R u86 Z1070 86),(R u86 Z1070 86)⟩,⟨Z1824,Z5996,Z1824,Z1824⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),Z6833,(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z4745,Z7796,Z4745,Z4745⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36474 ok36474)
