import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s17557 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 115459526115398) (lf 1171593) (lf 1171593)) (node (lf 9002857884217955877012) (lf 882803388197666866) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 138003542139035) (lf 3293509)) (node (node (lf 114908697043081) (lf 738667309400621068) (lf 114908697043081) (lf 114908697043081)) (lf 4228309023) (lf 16443613413) (lf 3359103)) (node (node (lf 52228882915351) (lf 945833994053369870) (lf 52228882915351) (lf 52228882915351)) (lf 59928551710789) (lf 136905641074869) (lf 918844280247222300)) (node (node (lf 15906218125) (lf 8707610884998695272474) (lf 15906218125) (lf 15906218125)) (lf 134704738771155) (lf 17114783935) (lf 747686058225090572))) (node (node (node (lf 110512261177481) (lf 639585920856735752) (lf 110512261177481) (lf 110512261177481)) (node (lf 9076653869361651925142) (lf 1062947375842918450) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8389369947) (lf 3293523)) (node (node (lf 1237015) (lf 882782499758440460) (lf 1237015) (lf 1237015)) (lf 1056831) (lf 66527500509225) (lf 7527172381168909221904)) (node (node (lf 1351717) (lf 747678908983590932) (lf 1351717) (lf 1351717)) (lf 130306155323533) (lf 140204310192311) (lf 8043600158137004769310)) (node (node (lf 1433743) (lf 1107970178648178714) (lf 1433743) (lf 1433743)) (lf 9003002018649834406036) (lf 3178761) (lf 1157532865903755278))) (node (node (node (lf 112711552868493) (lf 7748434226463977652232) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711622825) (lf 9002920942854914785348) (lf 16711622825) (lf 16711622825)) (lf 6376054815) (lf 3309933)) (node (node (lf 84628054252200188107194376) (lf 9002677718788222386190) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 178126521466949) (lf 17114734767) (lf 756691601501437980)) (node (node (lf 100067236446375) (lf 1107966880113295380) (lf 100067236446375) (lf 100067236446375)) (lf 5436465169) (lf 69827377979451) (lf 9371927861033094037534)) (node (node (lf 1466419) (lf 909817291662245924) (lf 1466419) (lf 1466419)) (lf 1108007568621101206) (lf 3490077) (lf 909815645481811990))) (node (node (node (lf 96217938927759) (lf 6124958620587021942796) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094124085) (lf 137447141605446) (lf 4094124085) (lf 4094124085)) (lf 761937) (lf 3506553)) (node (node (lf 6107160603) (lf 747675610448707598) (lf 6107160603) (lf 6107160603)) (lf 57729259970569) (lf 16577880275) (lf 900812289282998300)) (node (node (lf 12483674284) (lf 9002893895968383074326) (lf 12483674284) (lf 12483674284)) (lf 185823237144659) (lf 68727732084845) (lf 8043744296414825070664)) (node (node (lf 93091568025198314593222676) (lf 945847186716409894) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 14564368537) (lf 3277107) (lf 91270270205990)))) (node (node (node (node (lf 1368207) (lf 134149076582470) (lf 1368207) (lf 1368207)) (node (lf 65424633258007) (lf 945853783786176562) (lf 65424633258007) (lf 65424633258007)) (lf 122610245001371) (lf 3342663)) (node (node (lf 1220629) (lf 747674508655378444) (lf 1220629) (lf 1220629)) (lf 12819325103) (lf 16443547813) (lf 3539327)) (node (node (lf 105014032031895) (lf 1107963581578412046) (lf 105014032031895) (lf 105014032031895)) (lf 100344827939109294114947084) (lf 9298276040563618382004) (lf 1080983764853276700)) (node (node (lf 130304812884133) (lf 882790194058133530) (lf 130304812884133) (lf 130304812884133)) (lf 121510330785941) (lf 1056889) (lf 909815644810723340))) (node (node (node (lf 221197) (lf 666607516339306504) (lf 221197) (lf 221197)) (node (lf 3825639449) (lf 9003074055346641010738) (lf 3825639449) (lf 3825639449)) (lf 6241755165) (lf 3539287)) (node (node (lf 1252047977422454807) (lf 1062926485121712140) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 1564849) (lf 132507057823917) (lf 819738698689249304)) (node (node (lf 99517413531813) (lf 9076599806370551054356) (lf 99517413531813) (lf 99517413531813)) (lf 8117504253868195217548) (lf 1144050661371592886) (lf 8855274911780210950174)) (node (node (lf 3288670225) (lf 747687705076613156) (lf 3288670225) (lf 3288670225)) (lf 1761367) (lf 3490065) (lf 88520216346638))) (node (node (node (lf 13691617421) (lf 9224173752363426136072) (lf 13691617421) (lf 13691617421)) (node (lf 67624193450011) (lf 1107993268392362052) (lf 67624193450011) (lf 67624193450011)) (lf 17114587355) (lf 3506545)) (node (node (lf 101715094446217) (lf 9002686725987477143566) (lf 101715094446217) (lf 101715094446217)) (lf 125908377247941) (lf 17047617710) (lf 819741997224149020)) (node (node (lf 57727112241161) (lf 738672809240461334) (lf 57727112241161) (lf 57727112241161)) (lf 7583965201) (lf 1702429936633724986) (lf 7527172396562072010796)) (node (node (lf 168229171806259) (lf 1107975676206317604) (lf 168229171806259) (lf 168229171806259)) (lf 5973401673) (lf 3309861) (lf 738678859909857306))) (node (node (node (lf 13892968591) (lf 9002650696090946486284) (lf 13892968591) (lf 13892968591)) (node (lf 4094074909) (lf 1126035154961088582) (lf 4094074909) (lf 4094074909)) (lf 1827025) (lf 3219847)) (node (node (lf 12483543195) (lf 882783599270068238) (lf 12483543195) (lf 12483543195)) (lf 118761216090248) (lf 16309182643) (lf 837765192095219740)) (node (node (lf 1417261) (lf 1098960780235685910) (lf 1417261) (lf 1417261)) (lf 133605361361107) (lf 114852675792889672121417788) (lf 725157614459142152)) (node (node (lf 103915996995749) (lf 1107976775717666854) (lf 103915996995749) (lf 103915996995749)) (lf 1794139) (lf 3350935) (lf 91270270484518)))) (node (node (node (node (lf 22541666230281) (lf 137449758998632) (lf 22541666230281) (lf 22541666230281)) (node (lf 135802102669491) (lf 1107983372787433522) (lf 135802102669491) (lf 135802102669491)) (lf 138003407855771) (lf 3293515)) (node (node (lf 1243039680132481045) (lf 9076545758776975998988) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 12819292319) (lf 860231) (lf 900799095143366672)) (node (node (lf 8191210140627843072142) (lf 6124994653782087483412) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 114912724082829) (lf 8523817079) (lf 7379454321087469649950)) (node (node (lf 11879702695) (lf 84669375234074) (lf 11879702695) (lf 11879702695)) (lf 134704738771141) (lf 2105593) (lf 1098966829160628236))) (node (node (node (lf 614427) (lf 9002686722688942260232) (lf 614427) (lf 614427)) (node (lf 12416639157) (lf 9224480020227832070194) (lf 12416639157) (lf 12416639157)) (lf 16980353243) (lf 3408225)) (node (node (lf 12282175639) (lf 9002920912068589207564) (lf 12282175639) (lf 12282175639)) (lf 1548449) (lf 139104127590605) (lf 6862900447727854010392)) (node (node (lf 125355869667493) (lf 81370840350740) (lf 125355869667493) (lf 125355869667493)) (lf 12322848423588720623630) (lf 113643749955257345633878072) (lf 8043681222930297585694)) (node (node (lf 11879702673) (lf 801730898323456036) (lf 11879702673) (lf 11879702673)) (lf 103367511432038939215151126) (lf 3326229) (lf 747686058761961492))) (node (node (node (lf 3154255887) (lf 909801898499457032) (lf 3154255887) (lf 3154255887)) (node (lf 16845873339) (lf 1126010965704917062) (lf 16845873339) (lf 16845873339)) (lf 14967038111) (lf 3277173)) (node (node (lf 1269787) (lf 693632412638461966) (lf 1269787) (lf 1269787)) (lf 125358554316997) (lf 13577380161132188794928) (lf 954849988058529820)) (node (node (lf 101716168335525) (lf 7453286328980669349910) (lf 101716168335525) (lf 101716168335525)) (lf 14027448465) (lf 140204578857179) (lf 8043618185729653817398)) (node (node (lf 133053122248883) (lf 9076599816266155704358) (lf 133053122248883) (lf 133053122248883)) (lf 5973286937) (lf 3457321) (lf 909815645750247450))) (node (node (node (lf 82208726765350394861289480) (lf 6567716507153875517452) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 12685107373) (lf 1098989367538286666) (lf 12685107373) (lf 12685107373)) (lf 1810641) (lf 3342715)) (node (node (lf 119859250970779) (lf 945833992576876558) (lf 119859250970779) (lf 119859250970779)) (lf 6107537483) (lf 68727329169461) (lf 981884780365135900)) (node (node (lf 11879686309) (lf 1062931982680129558) (lf 11879686309) (lf 11879686309)) (lf 133055538446547) (lf 9445872510601273245884) (lf 88519813414920)) (node (node (lf 101716973625493) (lf 8707809049979369701414) (lf 101716973625493) (lf 101716973625493)) (lf 67626072694859) (lf 3473729) (lf 1125991177113255974)))) (node (node (node (node (lf 11342585993) (lf 9002641686692668473352) (lf 11342585993) (lf 11342585993)) (node (lf 135801968418983) (lf 8707773027779420438578) (lf 135801968418983) (lf 135801968418983)) (lf 9224371956933029675162) (lf 3162451)) (node (node (lf 14228324501) (lf 8707664920497642422284) (lf 14228324501) (lf 14228324501)) (lf 17114325151) (lf 581671) (lf 8043492064049366286352)) (node (node (lf 270353) (lf 693635711173345300) (lf 270353) (lf 270353)) (lf 130306960629963) (lf 140204444672243) (lf 7895990176750040891422)) (node (node (lf 12819226791) (lf 909811794104107034) (lf 12819226791) (lf 12819226791)) (lf 121510330671253) (lf 3449251) (lf 738678859104550926))) (node (node (node (lf 24740957921293) (lf 747672311913824264) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416622761) (lf 1062957271447289924) (lf 12416622761) (lf 12416622761)) (lf 6376087639) (lf 3514795)) (node (node (lf 1253401) (lf 1098955282677825548) (lf 1253401) (lf 1253401)) (lf 9445588753034933305504) (lf 1080994217999302828) (lf 8043618169236979400728)) (node (node (lf 3691323431) (lf 9002920916466635718676) (lf 3691323431) (lf 3691323431)) (lf 122609439694991) (lf 1153058410315055288) (lf 8043744273325080887326)) (node (node (lf 16174686381) (lf 90166933372964) (lf 16174686381) (lf 16174686381)) (lf 122609976631447) (lf 3424537) (lf 747686058896179222))) (node (node (node (lf 5301985295) (lf 1062924286098735112) (lf 5301985295) (lf 5301985295)) (node (lf 16845856947) (lf 1126015363751493702) (lf 16845856947) (lf 16845856947)) (lf 778333) (lf 3408249)) (node (node (lf 3959660571) (lf 9076536752677232869390) (lf 3959660571) (lf 3959660571)) (lf 1646665) (lf 16846332147) (lf 1116979577059786780)) (node (node (lf 828759099802173604) (lf 9002812831175090257942) (lf 828759099802173604) (lf 828759099802173604)) (lf 16174948553) (lf 1144052860663316666) (lf 8855419042361449857082)) (node (node (lf 29140480991253) (lf 8707745999584586399782) (lf 29140480991253) (lf 29140480991253)) (lf 16711885015) (lf 3506477) (lf 90170758578212))) (node (node (node (lf 79724190736521) (lf 6125012663782550487052) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228341815) (lf 1108000964973756498) (lf 4228341815) (lf 4228341815)) (lf 1712289) (lf 3441021)) (node (node (lf 85837127663781805736280076) (lf 1107963581578133518) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 13826097355) (lf 139104664576181) (lf 1080966172666970140)) (node (node (lf 11611185293) (lf 9076536759274302636058) (lf 11611185293) (lf 11611185293)) (lf 46734814781461) (lf 14093889002893577273406) (lf 725160913262510092)) (node (node (lf 134702322458773) (lf 1098969576328986662) (lf 134702322458773) (lf 134702322458773)) (lf 104576584825608357357895706) (lf 3178821) (lf 945863684692525124))))) (node (node (node (node (node (lf 1237129) (lf 10805379142) (lf 1237129) (lf 1237129)) (node (lf 9002857885867424645268) (lf 882803390479368242) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 122610245066955) (lf 3342661)) (node (node (lf 7674638256168252850316) (lf 738667311682322444) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228243487) (lf 15906676933) (lf 3383707)) (node (node (lf 34636696870927) (lf 9002956941965119864846) (lf 34636696870927) (lf 34636696870927)) (lf 42336231399437) (lf 139104664461525) (lf 981896874993221660)) (node (node (lf 97318390243469) (lf 9076545766473557393434) (lf 97318390243469) (lf 97318390243469)) (lf 119311307530389) (lf 9445881521099733975230) (lf 801729253753634828))) (node (node (node (lf 110512261243017) (lf 9002650693891923230728) (lf 110512261243017) (lf 110512261243017)) (node (lf 9076653869361651826838) (lf 1098976173398753330) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 8389369941) (lf 3342675)) (node (node (lf 30238650343447) (lf 9002893890470824935436) (lf 30238650343447) (lf 30238650343447)) (lf 96718788214909369626001440) (lf 1941613) (lf 8043744265628499492880)) (node (node (lf 160531650773029) (lf 9076545763175022510100) (lf 160531650773029) (lf 160531650773029)) (lf 130305886822541) (lf 1144050661371822294) (lf 7600896314765679738910)) (node (node (lf 3288719377) (lf 6567788577942053109796) (lf 3288719377) (lf 3288719377)) (lf 9002984002601856041108) (lf 3293449) (lf 88520216068110))) (node (node (node (lf 11543904397) (lf 8707664918298619166728) (lf 11543904397) (lf 11543904397)) (node (lf 16711622809) (lf 9002956971651933814852) (lf 16711622809) (lf 16711622809)) (lf 8523603999) (lf 3285391)) (node (node (lf 84122774184073) (lf 675618014128947214) (lf 84122774184073) (lf 84122774184073)) (lf 117111747322053) (lf 16174932143) (lf 774706000279355420)) (node (node (lf 1384489) (lf 693636810684973078) (lf 1384489) (lf 1384489)) (lf 5436448841) (lf 68727731871803) (lf 7822230227550390878248)) (node (node (lf 1378133375436881971) (lf 945846088681275428) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 1108007568553951382) (lf 3178789) (lf 1062938032812687382))) (node (node (node (lf 113810124972175) (lf 639588117598289932) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094124077) (lf 1108015258624950342) (lf 4094124077) (lf 4094124077)) (lf 106390194915959185433296928) (lf 3539321)) (node (node (lf 50031738740763) (lf 801718803695550478) (lf 50031738740763) (lf 50031738740763)) (lf 99135754527527676485877768) (lf 16577880243) (lf 981877083783626780)) (node (node (lf 1425580) (lf 909809593067552790) (lf 1425580) (lf 1425580)) (lf 185823505580115) (lf 68727732084797) (lf 88520082333708)) (node (node (lf 101716973740197) (lf 91266445000742) (lf 101716973740197) (lf 101716973740197)) (lf 14564270233) (lf 3309875) (lf 141298384814118)))) (node (node (node (node (lf 1368215) (lf 115459526295634) (lf 1368215) (lf 1368215)) (node (lf 65424633159703) (lf 97863514767410) (lf 65424633159703) (lf 65424633159703)) (lf 138003676356763) (lf 3424585)) (node (node (lf 29139004497941) (lf 7748380185467472363532) (lf 29139004497941) (lf 29139004497941)) (lf 12819325087) (lf 15369543845) (lf 7895891089861657165840)) (node (node (lf 122606218076311) (lf 1125977980356329486) (lf 122606218076311) (lf 122606218076311)) (lf 100344827939109294114897932) (lf 9150688575524852891828) (lf 1117012562409111580)) (node (node (lf 130303739076749) (lf 9076680874462378754074) (lf 130303739076749) (lf 130303739076749)) (lf 134704470319301) (lf 1056881) (lf 945844441829752844))) (node (node (node (lf 614413) (lf 666607518621007880) (lf 614413) (lf 614413)) (node (lf 8120639541) (lf 9076861031641613434930) (lf 8120639541) (lf 8120639541)) (lf 8389369885) (lf 3391835)) (node (node (lf 1252047979033067543) (lf 1098955282677547020) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 1564833) (lf 139104396091597) (lf 837753097467166744)) (node (node (lf 125905692598437) (lf 882786895523250196) (lf 125905692598437) (lf 125905692598437)) (lf 8707854109071898083468) (lf 1144050111280234678) (lf 9150422816960100646942)) (node (node (lf 7583703057) (lf 8707610890496253411364) (lf 7583703057) (lf 7583703057)) (lf 52232641470487) (lf 3522833) (lf 1107963581577830414))) (node (node (node (lf 112161729937549) (lf 9002893888271801679880) (lf 112161729937549) (lf 112161729937549)) (node (lf 67623924949019) (lf 945866977925742662) (lf 67623924949019) (lf 67623924949019)) (lf 14967070879) (lf 3539313)) (node (node (lf 119307280490633) (lf 9076473702282449567758) (lf 119307280490633) (lf 119307280490633)) (lf 116561924391109) (lf 16107815086) (lf 837756396002066460)) (node (node (lf 57727112224777) (lf 747680006213517334) (lf 57727112224777) (lf 57727112224777)) (lf 14027448525) (lf 140204713140467) (lf 8043618181331607306286)) (node (node (lf 102816619602099) (lf 7231925408891845099558) (lf 102816619602099) (lf 102816619602099)) (lf 5973401625) (lf 3326245) (lf 747686059164614682))) (node (node (node (lf 927837191354318991) (lf 9076437672385918910476) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094009373) (lf 945866979402203210) (lf 4094009373) (lf 4094009373)) (lf 2105567) (lf 3244411)) (node (node (lf 14631026843) (lf 9002893891570336563214) (lf 14631026843) (lf 14631026843)) (lf 972891882211803272) (lf 9224480056519836713138) (lf 981883680853491740)) (node (node (lf 59926403915789) (lf 909809595080851478) (lf 59926403915789) (lf 59926403915789)) (lf 119861130461395) (lf 9445872513900345131196) (lf 725164211529007112)) (node (node (lf 134702859460787) (lf 1125991174495584294) (lf 134702859460787) (lf 134702859460787)) (lf 67626206978131) (lf 3375425) (lf 141298385092646)))) (node (node (node (node (lf 40133852274697) (lf 1126029660020228204) (lf 40133852274697) (lf 40133852274697)) (node (lf 135802102669479) (lf 1125997771565350962) (lf 135802102669479) (lf 135802102669479)) (lf 138003407790235) (lf 3457357)) (node (node (lf 1243039680132513813) (lf 801717704183922700) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 17114325175) (lf 860199) (lf 981863889643995152)) (node (node (lf 1318945) (lf 6567716511551922028564) (lf 1318945) (lf 1318945)) (lf 121509793849541) (lf 8121147447) (lf 8043537107742221467678)) (node (node (lf 11879702671) (lf 1098962979258941466) (lf 11879702671) (lf 11879702671)) (lf 119311307415701) (lf 2105585) (lf 1125988426924900364))) (node (node (node (lf 1155085) (lf 693629114103578632) (lf 1155085) (lf 1155085)) (node (lf 12416639145) (lf 909834881834991684) (lf 12416639145) (lf 12416639145)) (lf 14832804045) (lf 3440993)) (node (node (lf 14429659287) (lf 945832894541742092) (lf 14429659287) (lf 14429659287)) (lf 1515697) (lf 139104127590573) (lf 8043492068447412797464)) (node (node (lf 125356406538405) (lf 1098959680724058132) (lf 125356406538405) (lf 125356406538405)) (lf 14027448523) (lf 136905775554745) (lf 8043699237328807100446)) (node (node (lf 16174686383) (lf 882795693897973796) (lf 16174686383) (lf 16174686383)) (lf 135804250415315) (lf 3211543) (lf 1157516373631746068))) (node (node (node (lf 5301739535) (lf 9002920909869565952008) (lf 5301739535) (lf 5301739535)) (node (lf 12819325107) (lf 115455700910150) (lf 12819325107) (lf 12819325107)) (lf 17114587343) (lf 3309941)) (node (node (lf 2080612379) (lf 693632414920163342) (lf 2080612379) (lf 2080612379)) (lf 5302198343) (lf 13577380161131920359472) (lf 963857187447488540)) (node (node (lf 97318121808009) (lf 7748434234160559046678) (lf 97318121808009) (lf 97318121808009)) (lf 14027432137) (lf 140204578857147) (lf 8043699252721969889338)) (node (node (lf 133053390684339) (lf 882796791127900198) (lf 133053390684339) (lf 133053390684339)) (lf 8120901657) (lf 3506473) (lf 945844442769276954))) (node (node (node (lf 82209907429036952849072140) (lf 675616916899020812) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091067) (lf 1107996566927245386) (lf 16980091067) (lf 16980091067)) (lf 1810593) (lf 3375485)) (node (node (lf 15944730714125) (lf 78072305467406) (lf 15944730714125) (lf 15944730714125)) (lf 1486237360290627659) (lf 1675405039931916340) (lf 927843783054671900)) (node (node (lf 11879686285) (lf 1098960780235964438) (lf 11879686285) (lf 11879686285)) (lf 1744981) (lf 2089087) (lf 945844441561317384)) (node (node (lf 134702591025317) (lf 9076743931454231822374) (lf 134702591025317) (lf 134702591025317)) (lf 50033349713947) (lf 3506497) (lf 945853789087875122)))) (node (node (node (node (lf 13490069641) (lf 5534662808028219293704) (lf 13490069641) (lf 13490069641)) (node (lf 135801968418967) (lf 9002920932959310135346) (lf 135801968418967) (lf 135801968418967)) (lf 9224371956933029609626) (lf 3195219)) (node (node (lf 116560313385109) (lf 9002812825677532119052) (lf 116560313385109) (lf 116560313385109)) (lf 516157) (lf 8121098345) (lf 7379472327789397770256)) (node (node (lf 1319071) (lf 693635713455046676) (lf 1319071) (lf 1319071)) (lf 121509793849485) (lf 140204444672215) (lf 8043564129339985739806)) (node (node (lf 1433767) (lf 945840591123136538) (lf 1433767) (lf 1433767)) (lf 134704470204565) (lf 3482023) (lf 747686058359308302))) (node (node (node (lf 42333143965709) (lf 7231925392399170682888) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416622745) (lf 1098986069003124804) (lf 12416622745) (lf 12416622745)) (lf 6376087631) (lf 3539297)) (node (node (lf 13745439023113) (lf 1107962482066784268) (lf 13745439023113) (lf 13745439023113)) (lf 1613893) (lf 1135039063399170220) (lf 8043744270026546003992)) (node (node (lf 1324087980348211239) (lf 9076707892761608142868) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 13893197967) (lf 1153058410180837560) (lf 8855419026968287068190)) (node (node (lf 11879653521) (lf 1062939679261245476) (lf 11879653521) (lf 11879653521)) (lf 135804116164759) (lf 3490073) (lf 801729254424723478))) (node (node (node (lf 10671497359) (lf 1098953083654569992) (lf 10671497359) (lf 10671497359)) (node (lf 138001260109979) (lf 129749620686918) (lf 138001260109979) (lf 138001260109979)) (lf 778329) (lf 3424633)) (node (node (lf 6107144219) (lf 7231871352502177021966) (lf 6107144219) (lf 6107144219)) (lf 57729259987013) (lf 16443662547) (lf 1134993975837704220)) (node (node (lf 828759099802173576) (lf 9076599807470062682134) (lf 828759099802173576) (lf 828759099802173576)) (lf 14027399313) (lf 1135045111048782010) (lf 9150566947541339553850)) (node (node (lf 64324987412517) (lf 9076680881059448520742) (lf 64324987412517) (lf 64324987412517)) (lf 14564384921) (lf 3522861) (lf 945846092506480676))) (node (node (node (lf 97316511015053) (lf 693631313126834188) (lf 97316511015053) (lf 97316511015053)) (node (lf 4228341807) (lf 1099008059235991656) (lf 4228341807) (lf 4228341807)) (lf 9445732885817342951584) (lf 3473789)) (node (node (lf 85837127663781805736230924) (lf 1125977980356050958) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 14631403723) (lf 139104933028053) (lf 1116994970222805020)) (node (node (lf 15906218149) (lf 7231871359099246788634) (lf 15906218149) (lf 15906218149)) (lf 64327135158293) (lf 14093889002893308837950) (lf 725162012774154252)) (node (node (lf 9002857885867424759972) (lf 1107976775717945382) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 121510733439179) (lf 3195205) (lf 111055641034785))))) (node (node (node (node (node (lf 1368201) (lf 17247830086) (lf 1368201) (lf 1368201)) (node (lf 1499191) (lf 9076680887656518287410) (lf 1499191) (lf 1499191)) (lf 122610245066907) (lf 3211591)) (node (node (lf 7674638256168252850312) (lf 6567788564747913576460) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8523341855) (lf 15906676901) (lf 3408255)) (node (node (lf 52228882915343) (lf 1062927584633618446) (lf 52228882915343) (lf 52228882915343)) (lf 59928551710733) (lf 139104664461493) (lf 981901273039798300)) (node (node (lf 130304007577765) (lf 801725400765317146) (lf 130304007577765) (lf 130304007577765)) (lf 121510330785989) (lf 1056895) (lf 882794047046451212))) (node (node (node (lf 900812294652559497) (lf 9076437670186895654920) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1515577) (lf 1107983372787712050) (lf 1515577) (lf 1515577)) (lf 6241820701) (lf 3359063)) (node (node (lf 47832447000599) (lf 945832893065248780) (lf 47832447000599) (lf 47832447000599)) (lf 1564861) (lf 68727060930605) (lf 9298122862643030704144)) (node (node (lf 160532187643941) (lf 801722102230433812) (lf 160532187643941) (lf 160532187643941)) (lf 130306960629901) (lf 1144050661371822262) (lf 7896044219945569435678)) (node (node (lf 3288703017) (lf 7231871364596804927524) (lf 3288703017) (lf 3288703017)) (lf 9003002017000365523092) (lf 3440913) (lf 909815644944941070))) (node (node (node (lf 13691388045) (lf 9002812823478508863496) (lf 13691388045) (lf 13691388045)) (node (lf 1531963) (lf 1062957271447568452) (lf 1531963) (lf 1531963)) (lf 14967070935) (lf 3457393)) (node (node (lf 101715094462613) (lf 675618016410648590) (lf 101715094462613) (lf 101715094462613)) (lf 125907840344261) (lf 17114456239) (lf 783713199668314140)) (node (node (lf 22542605918217) (lf 693636812966674454) (lf 22542605918217) (lf 22542605918217)) (lf 5436448785) (lf 69827243499579) (lf 8043618178033072422952)) (node (node (lf 168228903354419) (lf 1062939679261524004) (lf 168228903354419) (lf 168228903354419)) (lf 1777753) (lf 3227941) (lf 1098966829831716886))) (node (node (node (lf 11745353871) (lf 7453124193896525578252) (lf 11745353871) (lf 11745353871)) (node (lf 4094124061) (lf 1108019656671526982) (lf 4094124061) (lf 4094124061)) (lf 1827037) (lf 3162491)) (node (node (lf 6107389979) (lf 801718805977251854) (lf 6107389979) (lf 6107389979)) (lf 118761216090308) (lf 16846315731) (lf 1134999473395925020)) (node (node (lf 1523884) (lf 945838390623387670) (lf 1523884) (lf 1523884)) (lf 185823505596499) (lf 68727732019261) (lf 88520619204628)) (node (node (lf 101716973740181) (lf 1062940778772873254) (lf 101716973740181) (lf 101716973740181)) (lf 16711884953) (lf 3326259) (lf 909818394999078950)))) (node (node (node (node (lf 91269532598408) (lf 129753177489512) (lf 91269532598408) (lf 91269532598408)) (node (lf 101717107957927) (lf 1062947375842639922) (lf 101717107957927) (lf 101717107957927)) (lf 138003407855819) (lf 3457353)) (node (node (lf 46731190542357) (lf 747674510937079820) (lf 46731190542357) (lf 46731190542357)) (lf 17114325179) (lf 1099008066820014244) (lf 711647907975233552)) (node (node (lf 122606218076303) (lf 9076897040647423164430) (lf 122606218076303) (lf 122606218076303)) (lf 114912724082885) (lf 9298276040562678857908) (lf 1135026961187029020)) (node (node (lf 8707709976289488437388) (lf 909811792090808346) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 117112149942421) (lf 2105599) (lf 1157540562351046668))) (node (node (node (lf 221199) (lf 9002677715489687502856) (lf 221199) (lf 221199)) (node (lf 3825541145) (lf 9076897060438632464434) (lf 3825541145) (lf 3825541145)) (lf 14832853205) (lf 3318163)) (node (node (lf 1252047979033116695) (lf 1107962482066505740) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 1548473) (lf 139104396091565) (lf 963853888912588824)) (node (node (lf 125906229502117) (lf 909808493555925012) (lf 125906229502117) (lf 125906229502117)) (lf 1695823) (lf 113643749955258445950812216) (lf 9297996769550045495326)) (node (node (lf 11879702701) (lf 9002758795676143108132) (lf 11879702701) (lf 11879702701)) (lf 47834326425623) (lf 3277077) (lf 1107974028549603342))) (node (node (node (lf 1171471) (lf 74773770584072) (lf 1171471) (lf 1171471)) (node (lf 12685107379) (lf 111057654333510) (lf 12685107379) (lf 12685107379)) (lf 14967038159) (lf 3178869)) (node (node (lf 119309428007061) (lf 6051225688587089690638) (lf 119309428007061) (lf 119309428007061)) (lf 125358017413317) (lf 139654084542638) (lf 918821190502694940)) (node (node (lf 89464347826477860678582280) (lf 747680008495218710) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14027448521) (lf 140204713140411) (lf 8043618184630142189620)) (node (node (lf 102266796671155) (lf 801731997835083814) (lf 102266796671155) (lf 102266796671155)) (lf 5973385241) (lf 3162407) (lf 882794047985975322))) (node (node (node (lf 9346855575561) (lf 666609715362562060) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107741) (lf 9002956974950468698186) (lf 8389107741) (lf 8389107741)) (lf 1826977) (lf 3277179)) (node (node (lf 119859250970779) (lf 9076680867865308987406) (lf 119859250970779) (lf 119859250970779)) (lf 1663051) (lf 2007157) (lf 1135006070465789980)) (node (node (lf 11068532865974057410572) (lf 9002920917566147346454) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 133055269994707) (lf 9445872513900345000124) (lf 747686057956655112)) (node (node (lf 99517816152213) (lf 909818391173873702) (lf 99517816152213) (lf 99517816152213)) (lf 67626206978075) (lf 3408193) (lf 1062940782329954342)))) (node (node (node (node (lf 1188989886728962057) (lf 6567671468958578475016) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 105015642841255) (lf 7748542335944778924082) (lf 105015642841255) (lf 105015642841255)) (lf 9224371956933029675210) (lf 3490125)) (node (node (lf 117110136316053) (lf 7748434228663000907788) (lf 117110136316053) (lf 117110136316053)) (lf 12819226783) (lf 974919) (lf 6862900443329807499280)) (node (node (lf 270365) (lf 675621312663830548) (lf 270365) (lf 270365)) (lf 130305886871749) (lf 8523800663) (lf 6862963501421172195358)) (node (node (lf 1450159) (lf 1107970178647900186) (lf 1450159) (lf 1450159)) (lf 134704738771093) (lf 3318163) (lf 725162012908371982))) (node (node (node (lf 1946296333) (lf 693629116385280008) (lf 1946296333) (lf 1946296333)) (node (lf 12416639129) (lf 945863679390826564) (lf 12416639129) (lf 12416639129)) (lf 16980353237) (lf 3473761)) (node (node (lf 14429708439) (lf 9002956940865608237068) (lf 14429708439) (lf 14429708439)) (lf 1515681) (lf 130307497500845) (lf 6641584554839210524696)) (node (node (lf 125356406571173) (lf 1107966880113016852) (lf 125356406571173) (lf 125356406571173)) (lf 114912858300559) (lf 136905775325369) (lf 8043708244528061857822)) (node (node (lf 11879686313) (lf 909817289648947236) (lf 11879686313) (lf 11879686313)) (lf 119311441748119) (lf 3293463) (lf 945844442366623764))) (node (node (node (lf 43432789811215) (lf 945830695518486536) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819325083) (lf 1062964968028782662) (lf 12819325083) (lf 12819325083)) (lf 14966972575) (lf 3342709)) (node (node (lf 32437673631771) (lf 738668408912248846) (lf 32437673631771) (lf 32437673631771)) (lf 5839069255) (lf 1153054011597390000) (lf 981871586225405980)) (node (node (lf 101716168319113) (lf 801723204023762966) (lf 101716168319113) (lf 101716168319113)) (lf 16174948557) (lf 140204578660539) (lf 8043735281518988918842)) (node (node (lf 133053390700723) (lf 7748515307749944885286) (lf 133053390700723) (lf 133053390700723)) (lf 14564384981) (lf 3391789) (lf 88521021653018))) (node (node (node (lf 82209907429036952849072136) (lf 9002686724887965515788) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058221) (lf 1062964968028962898) (lf 12685058221) (lf 12685058221)) (lf 1777873) (lf 3391869)) (node (node (lf 51129237069845) (lf 1062927584633339918) (lf 51129237069845) (lf 51129237069845)) (lf 120410416455883) (lf 1675407238955171892) (lf 963872580610506780)) (node (node (lf 15906250925) (lf 6125057707475405668378) (lf 15906250925) (lf 15906250925)) (lf 48933972369477) (lf 14093889002893577470014) (lf 88519813693448)) (node (node (lf 134702591025301) (lf 9224317884044176670758) (lf 134702591025301) (lf 134702591025301)) (lf 67626072694811) (lf 3522881) (lf 107762944622660)))) (node (node (node (node (lf 11342651529) (lf 639585918575034376) (lf 11342651529) (lf 11342651529)) (node (lf 135802505322663) (lf 9076707909254282559538) (lf 135802505322663) (lf 135802505322663)) (lf 6241869909) (lf 3227987)) (node (node (lf 14228553877) (lf 9076599801972504543244) (lf 14228553877) (lf 14228553877)) (lf 516153) (lf 8121032745) (lf 7379481334988652527632)) (node (node (lf 1319065) (lf 738671707447132180) (lf 1319065) (lf 1319065)) (lf 130305886871693) (lf 140204444672183) (lf 8043591150937750011934)) (node (node (lf 12819226767) (lf 1062934181703385114) (lf 12819226767) (lf 12819226767)) (lf 9003002018649834406084) (lf 3514795) (lf 801729253887852558))) (node (node (node (lf 42334217707533) (lf 801715505160667144) (lf 42334217707533) (lf 42334217707533)) (node (lf 16711622837) (lf 1107993268392083524) (lf 16711622837) (lf 16711622837)) (lf 8523604059) (lf 3244397)) (node (node (lf 84628054252200188107210772) (lf 666610814874189838) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 178125984563269) (lf 1135037413527748780) (lf 9150548914451132366872)) (node (node (lf 100617059377319) (lf 1062930883168501780) (lf 100617059377319) (lf 100617059377319)) (lf 999913480378728590) (lf 2056315) (lf 9150566932148176764958)) (node (node (lf 16174686377) (lf 1098968476817080356) (lf 16174686377) (lf 16174686377)) (lf 999917878962176150) (lf 3522841) (lf 882794047717539862))) (node (node (node (lf 11745239183) (lf 5682236762817187397644) (lf 11745239183) (lf 11745239183)) (node (lf 16845856923) (lf 134148204068934) (lf 16845856923) (lf 16845856923)) (lf 778321) (lf 3449251)) (node (node (lf 50031738724379) (lf 747675608167006222) (lf 50031738724379) (lf 50031738724379)) (lf 40136939708425) (lf 16443662515) (lf 1144001175226662940)) (node (node (lf 828759099802157192) (lf 9224173760060007530518) (lf 828759099802157192) (lf 828759099802157192)) (lf 16174948497) (lf 1144052310303523002) (lf 9298140900131284402234)) (node (node (lf 64324987412501) (lf 9224254833649393369126) (lf 64324987412501) (lf 64324987412501)) (lf 14564368585) (lf 3162419) (lf 90170758856740))) (node (node (node (lf 114908697059469) (lf 693631315408535564) (lf 114908697059469) (lf 114908697059469)) (lf 4228341791) (lf 1990885) (lf 3506557)) (node (node (lf 17044242358287) (lf 909805197034340366) (lf 17044242358287) (lf 17044242358287)) (lf 14631420107) (lf 139104933028021) (lf 1135009369000722460)) (node (node (lf 12684992653) (lf 747682205236772890) (lf 12684992653) (lf 12684992653)) (lf 64327135043605) (lf 17114816759) (lf 725164211797442572)) (node (node (lf 9002857885867424759956) (lf 1125991174495862822) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 121510733439131) (lf 3227973) (lf 111061479538758))))) (node (node (node (node (node (lf 1237135) (lf 134148203790369) (lf 1237135) (lf 1237135)) (node (lf 30239992635415) (lf 909824986230341682) (lf 30239992635415) (lf 30239992635415)) (lf 138003676356811) (lf 3293511)) (node (node (lf 7674638256168252833928) (lf 7231871351402665394188) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819325111) (lf 16443547845) (lf 3506559)) (node (node (lf 52231030431771) (lf 1098956382189453326) (lf 52231030431771) (lf 52231030431771)) (lf 59928551661581) (lf 9298276040563618513076) (lf 981902372551442460)) (node (node (lf 103915460010125) (lf 801725403047018522) (lf 103915460010125) (lf 103915460010125)) (lf 134705007206611) (lf 1056893) (lf 88520081850380))) (node (node (node (lf 122893) (lf 9224011622776840503304) (lf 122893) (lf 122893)) (node (lf 3825655833) (lf 1125997771565629490) (lf 3825655833) (lf 3825655833)) (lf 8389369933) (lf 3424599)) (node (node (lf 47832447049751) (lf 76972793839628) (lf 47832447049751) (lf 47832447049751)) (lf 1564857) (lf 1639378441399271468) (lf 711652306021744664)) (node (node (lf 160532187676709) (lf 9002812830075578630164) (lf 160532187676709) (lf 160532187676709)) (lf 8707854109071898132676) (lf 1117028513516011702) (lf 8043618172535514284062)) (node (node (lf 3288702993) (lf 747687702794911780) (lf 3288702993) (lf 3288702993)) (lf 9003002018649834291348) (lf 3457297) (lf 945844441963970574))) (node (node (node (lf 112161729937549) (lf 9076599799773481287688) (lf 112161729937549) (lf 112161729937549)) (node (lf 67624059232283) (lf 1098986069003403332) (lf 67624059232283) (lf 67624059232283)) (lf 14967070927) (lf 3482023)) (node (node (lf 119307280507029) (lf 8707538820807587446798) (lf 119307280507029) (lf 119307280507029)) (lf 125908377215173) (lf 17047617742) (lf 810734797835190300)) (node (node (lf 57727112241189) (lf 6125057705276382412822) (lf 57727112241189) (lf 57727112241189)) (lf 5436416017) (lf 1702428837122097210) (lf 8043681228427855724584)) (node (node (lf 168229171789875) (lf 1098968476817358884) (lf 168229171789875) (lf 168229171789875)) (lf 5973401685) (lf 3260709) (lf 1125988427595989014))) (node (node (node (lf 13892837519) (lf 639588119879991308) (lf 13892837519) (lf 13892837519)) (node (lf 8389107771) (lf 1126034055449444422) (lf 8389107771) (lf 8389107771)) (lf 1827033) (lf 3187075)) (node (node (lf 120409073901723) (lf 882783596988366862) (lf 120409073901723) (lf 120409073901723)) (lf 972891882211803272) (lf 16846315699) (lf 900814488306286620)) (node (node (lf 1523886) (lf 82470351978518) (lf 1523886) (lf 1523886)) (lf 120410953392339) (lf 114852675792889672658288700) (lf 725156514947497992)) (node (node (lf 134702591025331) (lf 1098969576328708134) (lf 134702591025331) (lf 134702591025331)) (lf 9150562459341049888920) (lf 3424565) (lf 945847192018108454)))) (node (node (node (node (lf 1122313) (lf 134151224066152) (lf 1122313) (lf 1122313)) (node (lf 101717107957911) (lf 1098976173398474802) (lf 101717107957911) (lf 101717107957911)) (lf 120410684874907) (lf 3539273)) (node (node (lf 46732801155093) (lf 8707610877302113878028) (lf 46732801155093) (lf 46732801155093)) (lf 12819292335) (lf 974953) (lf 837748699420655632)) (node (node (lf 8191210140627843104918) (lf 9224470993237368012814) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 130306155323595) (lf 2023543) (lf 1144034160575987740)) (node (node (lf 1433647) (lf 945840589646643226) (lf 1433647) (lf 1433647)) (lf 134704470319253) (lf 2105597) (lf 88520082128908))) (node (node (node (lf 614415) (lf 675614717875765256) (lf 614415) (lf 614415)) (node (lf 8120639513) (lf 9224471013028577312818) (lf 8120639513) (lf 8120639513)) (lf 14832853197) (lf 3375457)) (node (node (lf 10671562903) (lf 1125976880844423180) (lf 10671562903) (lf 10671562903)) (lf 1548465) (lf 132507057627309) (lf 981868287690506264)) (node (node (lf 98967590600869) (lf 945837291111759892) (lf 98967590600869) (lf 98967590600869)) (lf 52232104534031) (lf 113643749955258445145505848) (lf 9371783745845017919518)) (node (node (lf 11879702697) (lf 9076545771971115532324) (lf 11879702697) (lf 11879702697)) (lf 65426781003799) (lf 3293461) (lf 1107963582316724238))) (node (node (node (lf 2080514063) (lf 1125974681821167624) (lf 2080514063) (lf 2080514063)) (node (lf 12685107355) (lf 1098989367538040902) (lf 12685107355) (lf 12685107355)) (lf 17114587351) (lf 3228021)) (node (node (lf 7969822190145161576584) (lf 6125012664882062114830) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 125358554284229) (lf 17047339182) (lf 927828389891653660)) (node (node (lf 97318121824421) (lf 7231925400095752077334) (lf 97318121824421) (lf 97318121824421)) (lf 16174948559) (lf 139105067032763) (lf 9298113875234985246772)) (node (node (lf 1089973376620331187) (lf 801732000116785190) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 8120901705) (lf 3211559) (lf 88521021374490))) (node (node (node (lf 44533509398537) (lf 6124994649384040972300) (lf 44533509398537) (lf 44533509398537)) (node (lf 12685107381) (lf 1062960569982451786) (lf 12685107381) (lf 12685107381)) (lf 1810649) (lf 3309947)) (node (node (lf 14631256219) (lf 909805195021041678) (lf 14631256219) (lf 14631256219)) (lf 50033081294923) (lf 68727597867061) (lf 837769590141796380)) (node (node (lf 90673421238059478307602444) (lf 9076707893861119770646) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 133055538430163) (lf 9445872513899808129212) (lf 882794046778015752)) (node (node (lf 134702322573477) (lf 945847188192903206) (lf 134702322573477) (lf 134702322573477)) (lf 67626341195803) (lf 3440961) (lf 1098969579348983846)))) (node (node (node (node (lf 10268844169) (lf 630578719320277000) (lf 10268844169) (lf 10268844169)) (node (lf 105015642841239) (lf 909824988243640370) (lf 105015642841239) (lf 105015642841239)) (lf 8191345281055680184474) (lf 3457359)) (node (node (lf 12080840853) (lf 801717706465624076) (lf 12080840853) (lf 12080840853)) (lf 17114325167) (lf 974887) (lf 7895918111459421437968)) (node (node (lf 270361) (lf 6125012668180596998164) (lf 270361) (lf 270361)) (lf 112713566560397) (lf 7986667575) (lf 8043555122140730982430)) (node (node (lf 11879702695) (lf 1125984577425817626) (lf 11879702695) (lf 11879702695)) (lf 134705007206597) (lf 3350935) (lf 725164211931660302))) (node (node (node (lf 3020136461) (lf 738665112659066888) (lf 3020136461) (lf 3020136461)) (node (lf 16711622839) (lf 107759119417412) (lf 16711622839) (lf 16711622839)) (lf 16980353229) (lf 3490145)) (node (node (lf 963870386419859607) (lf 1062926485121990668) (lf 963870386419859607) (lf 963870386419859607)) (lf 1450145) (lf 139104127393965) (lf 9297969744653746339864)) (node (node (lf 1368103) (lf 909808495569223700) (lf 1368103) (lf 1368103)) (lf 14966972619) (lf 9445854497302812229816) (lf 8043735266125826129950)) (node (node (lf 11879686289) (lf 945846087204782116) (lf 11879686289) (lf 11879686289)) (lf 135804653068499) (lf 3326231) (lf 88520618999828))) (node (node (node (lf 43433863553039) (lf 9002956938666584981512) (lf 43433863553039) (lf 43433863553039)) (node (lf 12550824091) (lf 1098993765584617542) (lf 12550824091) (lf 12550824091)) (lf 17114587295) (lf 3252619)) (node (node (lf 50029859676187) (lf 738668411193950222) (lf 50029859676187) (lf 50029859676187)) (lf 1468220762757857351) (lf 16577896691) (lf 1080950779503951900)) (node (node (lf 6789194545579406164104) (lf 8707664925995200561174) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14027432081) (lf 1144052860663513306) (lf 8043744288718243676218)) (node (node (lf 1482805) (lf 882796793409601574) (lf 1482805) (lf 1482805)) (lf 14564384969) (lf 3457325) (lf 747687708901818404))) (node (node (node (lf 82209907429036952849055752) (lf 6051225687487578062860) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091053) (lf 1098993765584797778) (lf 16980091053) (lf 16980091053)) (lf 1777825) (lf 3416479)) (node (node (lf 51129237069837) (lf 1098956382189174798) (lf 51129237069837) (lf 51129237069837)) (lf 119860593524939) (lf 139104664576213) (lf 981886979388424220)) (node (node (lf 12684992677) (lf 738675005982015514) (lf 12684992677) (lf 12684992677)) (lf 64327135158341) (lf 115457138711704186634616894) (lf 725157614727577612)) (node (node (lf 103915996881045) (lf 1062940778773151782) (lf 103915996881045) (lf 103915996881045)) (lf 67626072629275) (lf 3547567) (lf 909834887673495620)))) (node (node (node (node (lf 13490135177) (lf 7748272096877392019464) (lf 13490135177) (lf 13490135177)) (node (lf 7010591510958326464662) (lf 945853785262669874) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6241869901) (lf 3277139)) (node (node (lf 116560313385109) (lf 882782497476739084) (lf 116560313385109) (lf 116560313385109)) (lf 516145) (lf 66528037642281) (lf 8043618164838932889616)) (node (node (lf 1319057) (lf 747678906701889556) (lf 1319057) (lf 1319057)) (lf 114912724033677) (lf 136905775308983) (lf 6863008537417445982238)) (node (node (lf 1564847) (lf 1098962979259219994) (lf 1564847) (lf 1564847)) (lf 8117540287063797563540) (lf 3547567) (lf 882794047180668942))) (node (node (node (lf 42334217805837) (lf 7453286321284087955464) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416524441) (lf 909834883848290372) (lf 12416524441) (lf 12416524441)) (lf 8523604055) (lf 3260781)) (node (node (lf 84628054252200188107210760) (lf 666610817155891214) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 178126521434181) (lf 17114734799) (lf 9298275989428408090648)) (node (node (lf 11745435815) (lf 1098959680724336660) (lf 11745435815) (lf 11745435815)) (lf 5436465229) (lf 69827377979483) (lf 9298140884738121613342)) (node (node (lf 16174686353) (lf 1125990074983956516) (lf 16174686353) (lf 16174686353)) (lf 1108004270019068054) (lf 3391773) (lf 88520752939030))) (node (node (node (lf 13892722831) (lf 6051171644292049518604) (lf 13892722831) (lf 13892722831)) (node (lf 9224227824150620029082) (lf 135247849914438) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 761945) (lf 3473785)) (node (node (lf 3959676955) (lf 7453232281387094294542) (lf 3959676955) (lf 3959676955)) (lf 57729259986953) (lf 16846348531) (lf 810740295393411100)) (node (node (lf 12550791341) (lf 882787995034877974) (lf 12550791341) (lf 12550791341)) (lf 1728595) (lf 2072701) (lf 9371927876426256826426)) (node (node (lf 64324987297813) (lf 909818389160575014) (lf 64324987297813) (lf 64324987297813)) (lf 16711885013) (lf 3195187) (lf 882796797234806822))) (node (node (node (lf 97316510998665) (lf 6125057699778824273932) (lf 97316510998665) (lf 97316510998665)) (lf 8523341883) (lf 1982692) (lf 3539325)) (node (node (lf 34636696870935) (lf 9076707889463073259534) (lf 34636696870935) (lf 34636696870935)) (lf 1679437) (lf 136905641205941) (lf 1144016568389681180)) (node (node (lf 15906349229) (lf 747682207518474266) (lf 15906349229) (lf 15906349229)) (lf 119311307530437) (lf 17114783967) (lf 738678858970333196)) (node (node (lf 9002839869819446395028) (lf 9076861025044543668262) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 121510733373595) (lf 3260741) (lf 111059332055110))))))
set_option maxRecDepth 524288 in
private def p17557 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d3e17f87e28ddb2d3439f46b78e9e1adc04686ec8dfb035c37e4b578582194e300865296ab2a343294753824e199e33383628b5716ac15f471789d20dc2356c6d301461ab2381c7030e6603543a94715882203aa361c6c30e2e037438a4b5386f61d3a5a8c25d02c92d3e27481d2838b081c0e24b4d8eba035438646118c2217225a5c1d701391c7e392871f014a1ac2397c53f0e5d2d2618b82f8968f0cac17d4b4582f204c25a1c1df02492d060c08328967f135c59d4b3d84ba1faa59dc48108fd2ce60c08162966f121423f4b358cea18ba599c3f106c92cc612e8166965f0bd420a4b2d84ae059a595c31d05f12ca6216841a964f139c59247a18f3e1e8423d4b2583da074a591c37306d92c862088afc963f0d3c26a478d84ea06b415c478b8f1a1e2c15c4b1d86ee13d258dc35509a92c661828301110d20d616e883484170ebc10546818d0215d258bc1ef03a12c561b983e906c5020e1ab808296270df45864b118012269a587c495091e26e2586c3010581172e2e581c6961715742ab82730ae12c2610481c8960f0e241b74b05892a123c4f14b038b862bca57ec4e506e101ee03d80428417082c0564af3828a048a561c5b30159185e30b863295770b844194ab786ae021253ec1f702691ece2a5847e8dff18d42ee468786020af233bc14b0245199e54685c88cbb09dc2b8465783b20714328ca85024d193626c86fe8c8f030c04c46438b3a1a1a316c3610bef2a4416045e989a2183431944f787a213da2d3c1170b4d140e1e68502819f08fc06745798b0e2bf2298c2390f6514be2c48530822b162429740f9822a03e22bbc5850aed15d62c28578823316142ba4071823201c2296c5890a5901de08c807680e7046403940c1822e030205ec117017902fe08b80be8acf161c2b345698b0e15a2268c58b09a1176e2fb85da8bcb17a42f245b78bd216da2d8c5e90b6116d631685b48b5f18b42d745a38c5a168a30bc6470c2d184e32386128baf191c2eb46278cba189a305c65d0c1518ae33b862a8c7b190c32845ad8c8616b231dc6570c7918d6333864c88c718ec23146338c6a118a318c63308c518be31884628be718bc23142a38be60a8a2f8c5f1054501d608c80748c6f111c5614083823e020a2c8c11915e5163e2c78ab68b1b08e455d4087823e021a042c11f0109044608d8110821f046c08745718b1e15c229dc5910a7514e62c885388a6f164429b45838b1a160a2b7c58f0add15b62c7856c8ad7163c2b541bf823e06fa2fac2a308c618dc2fa45eb8bd60a8a402c2a30bee17d203cc079008d1fae0c081648fc70fa417d466d94fa19b43f184910fd519b624c84931009183e20782fc8b7b190c33640578a9218741b2405580aa015c38d4503822a023411680c089ef0304171860f0b790d7627b850308fd020e0db8082819f007406741bf86ba06fc0424ac386962b0a580c353085e11ea269c58b09a52bfe2c7823d09fa14da57ec26d0ad12bee24182cc95f30f5c226834d08f503ee08a826b007203ea57bc1db03be249257ac4db071e0dba2d3c22f07a6118c2d380bc8c8b191415f4639862e0112307c5f70c1d16a631c85a895e706ac1a4807295e3103c17d4a9787360b3a3afc489152d170631c85c08e1f135c23f46ff890e11fa36ec75f0e1e1bfc07186dc8ebf2bc439780d70ebd2bc606e80d50e812bbe24582d095db122c16745d18c8e17422dcc65d0b7117be2f782a28b4b16e432e85a48b7718e42dd45a78b721974319459b8b36169a575c06909912ba600f80af15592b9e24182d095af2b5c15f4ae5891204ca571c5ab05792b8616085ab95ae04922cfc59f0b552b7e001821e95bb0574002815895b70af4322cad7024518362cd86448a1b197c323860c8a13143423e85088ceb19dc33a4ad98582180c2cb812695af1724300c62d0c012b5626d847e95a7167c2de4ad1800e2ab2567c5bf0cb12b3627481d484b7139c12d81d48b43199c2d04acb83be049a564c3f106c52b1e1cd809a8d07122c0994593869a111c562868308f60bd41ee82d088d711ac23682b889ab164c26a4ac5885a10bc1684ac385ea0cf22f6c5ed05452b061d682d68d070d3419e46818d020a8a111c21f0446196e27181d28c6f167c31d45998b32196a2eac6770ba916762ce863708c5185631c86148d0317ac334c6830d0116ce33485b2957f122c09a45e78cba179a55ec4df08fd2aee0948ab984ea07ea3d9c275036a0ae2175c2c305d51ec63d887b305712ade21b8570956b07c40a881329563025c558809c8bf30d942fc85b2956708fc558c3e115592abe08e83e3019d2ab608e80ce9557139c23f4aa984b2059a553c48b08fd2a962be852a954715f4263457b8b0a15ea2dfc6770b7d2a862c584d30546191432385f0953f0e341b7461d8c3a19ae32b866a953b0bfc0224a9b82f2010a54cc4e308fd189627181d08c431a0c312459586c6188427a85950ca52a5e0fc81348c0f18b43034a9589ca11fa2fcc6690c35172e2fc86670bb9165e2cb85ca95270c5c1684a9194fe1862547c1c715120d8a546c62d0c41187e321861e95170d940e48a898c4218b42f14a8781e6024a542c5dd0b87199c2e14a8383b6071a540c38d0139178632185e08c2318b43084a7f8cce17e2302c6690c09173e33485ce94fb164c2c6819b0991) (ReplayFast.packedGroup 6 0x190a5e7c479056e1352396c11b0a8a1504376453f823614fc37ec6fd0e592f2e08f82b1056e01140c644ff89fe11fa5bfc24d03a506de11e85010a75021e0db8086872f0f841ce439187220e5c15c4b75862a0bea5b5c1a102cd2d9e26f855c95fb0bec1a582fc9017095c0f681cd03a611f45968165026606b4147817716e9200612b816488af115c2c147f3833a064c10047e783a608c40ea42f7862e0bda3e9c1d90f4f049c0e3877382d209140b24719890a2e5a356c287026a2dfc572461d8696139457c84e515fa2d9c1b7461186f20d8a2d6c383076a0daa269c5ad0b8d105e1f882f386c618742a340518d36111c17d404f83422cc201ac2f306be11cc2368035082a105c08d825d01d100d63d382f50ffa00d419d87a6806b1dcc17983e90fb62dc4308835f08ee11b408f811b023a03a412280350eee1f4c1de877b075a1ab454584d30f02013c028819b0e311f4e0058bce806b1f6c08d80e9048a2dc43088027006a002c3e94035804e0d7c23b846d077a1e541d6803515151dce3d382f50ffa0cec3b947db8fb6009c016877c8fb71ddc01487968f4f1e9c3d4c009179a200c24987e08f4f11e415b87a70f52009c3c78b2b09aa1e643f4849910051e9e24884930fc211e415b8b6b05f21e640cd84af02c51e7612281c68f33066c265478b875e2a2a027c11f0236047402780a709a51e1e1bc8b6e8f0715842ca4035823e046c08e80348ee71e1c01387a28d5b0eb41038a8a8c231e0c013879c806b1ab401a84d285e71dcc179802d005218443bb42f38ee60bcc3c587a7004e1e6400487db081e2f523edc2f30ee61e2c0138799001212643f347a797b22002308c0090c211e663d3840f0f2d1dce1798bcb0ee61e64207800517b62f543b98bcb17b6001401687d389321e6a172c477023e11e408e82e50f6b2b740124799823e010c0b48bcb1536046c3d387db005a1f4c5b887f30f321f9412280e88f3304740eb81d9012e1ed23b9c7730f311e862b0837d03be13d23cccbcb05e6047c31c847708da11e423987a10ff200b420787cc8ee72f2c5ed811f15361e643ed877305ba011402182ff02d22b6c0a5880a8f332f2c5ed82f3023e2a6c5e9802d0f321da416e804500860bfc0b48adb02961ea25e9c40f023e1f245e9876b008a010c17f816915b6052c3ea4bdb85e61e8c400802d17b3103c3e74bcb85e606845e546b78ac2077c35b4bd7828a2b6a5eac4990f951e2e15a82b1056e0aac3c5840f0ef92f4e5e9840f10020b743b94bd38f9e0b743b54bd1823e010a3fec11f00891f9632881c685e70bcc2368479067a2f4c3d287fd004e1e243f28479056e2f425e9c479056e00ac01787770f4612643cd8bd196b62dae0cd84d509950bce08f82f3001201145b5802b0c212f3e24c878096d700245b547d983b2071a179c00905e62dac01887718f9612643e7469789c211fa179c00905e618440158b6a8c231a5c3c042f38012046c0748001023e010c0b482ff07d22a6c0af806b065a2f343fe87d90fc21dc4579861105e52f3624c84910fd12f2e08f811b00d60bd40224add856a0adc56e4bc98b7217ba2d5c4dd03a1022e046808b0b551a5e24c87868d170b8416d87708b4b0fd41b244d38d2e028c34543c383560d242694075845e0f4c05f85a500e90efe1e18467077d2f1e11981af027a056a0c4c4570221061e0c481850401060e0c1818704012f161b08a9195220afa5e1c33b05f12f061d68360977f0d6c0424bbd82f205925ddc4310add2ece0bc8bb297730d3c261816302e205ec26a4bb782f6121425c4bb589121c3a5d9c16302ca2c045ca4bb188aa03aa5d7c37716dd2eb60bc817b06552eae14b828d02cd2ea6147828702cd2e9e2ac855d09b215c25d2c48b172d2e8e139816497430a342c14aef95de0be2263c4c70367133c0d984d495df122c57782fb059a0f74223842d069a0ae21ebc44507ad2e560bc8b45171e2e5409a4b9f8ac213d259acb350acd2e760c78162972f05940b18131026a2e4c1378b96972b09bc5ca4b9b84ba03ba5ccc16502c62e5e1448b95835e08025c9c135047204c25c8c15502652e3e0bc8b45047204d25c6c3d507812e2e292852b07b214ea5c4c2dd05792e1e0b3827102c52e160c881b902c52e0e0cd816287af0f5c3f14b8183362cc2128c25102c92dfe1198b7696fb059c5bb816296f711440884b7983362de45b4828b001604425bcc45508ae133a5bbc1b504e208025bac23304012dce1be82be8b630d8c2d8862296e3046c12b80e896df0b04581ca9106c5173658185cc96db13a41b64b6b8ffa1f9624c87e496d3066c0b34b6787aa2d9622682b896c715f4291410f8516112c073810e8bab0f6429c43bb877613841b64521848214ea277c5d502d908ae11584ef0a590a4e22782930a42160a373c16702c609c40db818c8d370c5417c469184ee12dc2b7403f8d2200ec01f869a8d231b9c01e869096c30f941ed852896bf12a426a474387ca14ea36fc6b50e86023436f44f989f211fa5aec40d05f52d6e0cd8b3896b30c8c1664b0182c60a240b24af9885e10cc1b74953809201140db8084929f027404c823b15591e364a98377129d19b6336878c8fc719b458045938cda2be2298c66d0b2511ee3368530857319b423d42018cda0ae20ffc201055a07fa0bac17502c5)) (q (ReplayFast.packedGroup 6 0x44c1588473056e03f4287857d0ade204c36d842104ce129431786310b3a1b0c33a85990ace13b429d86d9045e127c11582a30d821b1c13c81290b1a1b2410c815881fb046c23b82b50a72126c36c40f78236047435383cb07a61b4c0db86d8817b01d404680dd01c6046c1588473017a099c13086db0d8e15c428284f8817b023403a80e301ba046c21e86dd08761b3c26286c504f6047435384390da606dc36c822f023e1a345e786d7069206ac089849b1541023603a811b011a036c365408f856211cc5d3408d81c201d60478479056e190c08e808f0d7202343ad83d3045e0a1437b811f0d3e046c3938113056211cc0d58349020a2d342b7857109b201d405e826902321d3203ac11d0d72047c34f811b0e4e040c07f8283050201d43a58751001e00445e38744817b04041a481ab0bea0a8c07a80f70b5216ec2c880fd017904060d58100820b06ac1e9822f04da08b4080c107020a040415185a90b761aca116c26d08560d240d583d3045e17d4231810301fe167c2c880f30b4d0236142808f023a1ae408f869f02361c9c0378477048e0234116822704521d143a8874d179e073c3ac86dd0692110c290811d0d721bdc08d8727022613b428084fd0eaa2d3421283cd16690a160478479056e162c321408d811e0a141238341023a1ae437b811f0d3e046c393806f08ee0ad408982a30bda16ec33a808d0e8a00442818755068e14ea046c08f050a091c1a0811f0d3e01bc5e7808d06921d62142c11b0e4e0a1414086dd039e1d42123c08f0dee046c39382b108e609a4136874d048e2d32046c11d0d721bdc08d872708ee044c15185ed0b7619d429083470eaa10941e6808d0bea040405e40bf8b7616a41e880be868f13b427d8b4d0856159a1a0c11f0d3e06ac5e7875884fb11dc08d822d04521c4c38e85010a41036623b82b502361a2433f85770a1e14dc27684fb01b106de23b82b50a3614e20d4c11b04f209fc39081cf0db9028e11681a900220a8c0db85a90145091e27e857083c311dc15a8538839f11dc15a851d0a7103662b3873e817f004c1a380c1014703cc03b408f81b20f1c15a811f0236044c1588473056e047436a869304fa028c386857109da02fc27e84fb0dd6027c38282610452023c1e68765036e1b8c5e78709035617bc2dc85e701820784007812102b906de00881a91792030205fc4730562028c386856f0ae2136408d86d504fa0f1c23c82b70e16135438480bf04c21bac08cc50508fd02fe08f869303560f4c117858909da044c4028663093614ba053c4d90ab9029628885768147046c36a827d078e099c051870b045e047c349811308f20adc26a870903560d2455082b708f2135424d87088147099c2c3811b0daa09f408f8693078e01bc23b82b5022611e415b80a30dba135429c853b0e12143c27681ab02321a143448675100a159c11484230dd6140438240a38abe11dc23682b50556028c2c1853709b2156a051c11b0daa0f1c037811d0a3a146c37880b7014615f43e3406f88da046c15884730556047429e856f036e160c12385190a3a146c05b806f017e092c1e380a501aa2d3438386f1014e073a052c11b023a02dc23982b10a7a15bc39f87210e7202940e7c7c30f7615840e784ff0f8902fe08d811d08e60ac429e856f023e044c23c82b70e4e1a7c3ae86f70d721d5c3a88587085609b41e58441044e0a0426a875903560d242fa406f8a7a11b415585830a1e11cc158856f0236044c08e83ed07ea0fbc15085850d62161c03780d70d561c7c39283cb0c62189c1d8406f8b0e046c08e80b7023e044c365868f0dde1bd4051822705020f2c1d887c30c5218842b28ad30bd617cc03780be8543046c1a04247836e11cc158853d0ade046c12382a10683038c06e85430db50a8629e846d0556160c287811f0dd20a8429686ab01ae1a3c1a483410df212fc379452d8b0a0f4c1178473056214f42b786b10b0e0fbc1f6811f022611e415b859d0cc2135429685630bea1a5406b868f03561be234ac11f02361a540d58728854311cc158853d0ade1ac42c2846d0556160c28786af05411ba608d872b01ae1bea358c11b0df91abe08f86ab01ae0a0c34786e90692130437c46ab823e046c34a834906821ca425f87228b0b046c08e86ab01ae1ac2150c29f053a0a841f783ed0236044c23c82b707a61674330864909aa14b42b084d10e52035c37c42478a7a11b415581b70b06143c23982b10ade047c08d811308f20adc08e84d50d5e091c393869f0eba1ae43ad87590b0e09b411783d303560d242c2859f15a6201408180ff0d67164407980bc848f047c08d8113048e09241e380d50e7a1cfc34c86b30e751abe08f8113023a1bdc386870b0d261abc384824704921ace2c3822f07a606ac1a488050b0b198c325852d0ac213422bdc70b01aa1cf229fc0d508561cfa1e3c11b023a1acc06a86ae836f11cc158853d0ade047c08d8479056e1b74396853f0d3e06dc0d58642836f1bdc23982b10a7a15bc3ae842b04da046c3938443050a16140898479056e06dc40286890af6143c1e3864389aa1d621e3c113023a1ae408f869f08ee0ad41a485f507a614e43ad41b782361c9c2218285023a1ae408f869f0b0a11dc15a8113044e08bc11487510eb61d345e78759069214e40db850f0a3e1d542bd8757078e) (ReplayFast.packedGroup 6 0x45c27b40f789121ab207ac289172901be1a5806e80a30c54028403b87a600ea076c487152d038e0bd871881bb137c55240db89be2d8a06cc35916bd03560cd84ce81a713a459240cf892e2c1205fc11d019d012e242804a817b0a6422b40a585320622051c2430e85022e2418b5880ef10dc348407589ba2c5a039c277086a15ba038c49111ad01be2388475069a0b34165848707410156271821b03a1012e0c58130807b0ac4239854d0add00ee11781148023046c03784a301da004402580dd01c601c436e80550076116422e843b0d9e00f436d82670ad219ec306811f02361a3425f80f70dad00f608d80ed00e21b74037803d0a9611fc2598164807b0ac4239803c80ab0ac4239853d054200f6083856c8077046c07680710dba00ec008804b01ba047407186a707a6047c346858900de128c0898073053609ec3628075007a1b6c2b4867d0b3a0d2426086d6807b01bc01d858901da004402580dd01c6046c08e86a707a601cc14d80710dba01d404585db053e047c34684a302260154319860d01461b3401e80770d8500f601e816c81470154251811b014501d608d82b108e6108420f841d0db61b34368810106ba15b2039c11b01da00ec008804b01ba047407186a707a6047c346858900de128c039864b00ea1b0c13181a701161184210841f0db61b34051c4ab09a21b5a045c67f0946046c08984630ad2015436d4075823e046c346811300ea118c1a283490d9a12bc36b40758236022a039c03b01da004402580dd0236047407186a7045e047c346858900de044c03a86c300e6022e210841f0db612dc366407381da046c008804b01c6044c01d858901ba047c346811d0d4e08bc03a86c307a601bc25180730db601de25680bd0dad01d613181a7100901ce01d80ed0022012c06e811b023a038c353822f07a6047c346858900de128c08982670ad2201433e81ab034e167436b86c3068a12bc3664071807603b4008804b01ba046c08e80e30d4e08bc1e9811f0d1a162403784a30226151421e827f00e21b6c21082670ad219f433f859d100a0d141a481a70d9a1b5c25786c280e3012c13f8011087a151401d80ed01ba046c08e80e30d4e08bc08f868d0b1201bc0898071083e1b3425584b70dae1b0c0d582630d0101c603780ed0022012c06e80e300aa09fc21e85450076046c08e86a707a6162408985f30cd2029202ac11f02361a341a283490d9a12ac36b404b802203b406d80ed00aa004201dc01101da11dc15a811b0096035c06e872b0a76012c076801101ba035c08d872b00de120423b82b50075012e07680110096015608d80e10d95012e00880e501d900ee38785388023004437b80ed0236037c36a401181da01bc251811f0236034c1e380d50d3201d40258055053a09240d4810307a600ec082853f0af219e433d85b90b36004406080f3005a01c2008c0ed01a6035408d811f0d320f1c03a804b00aa09ec38d827900221c8201dc0ed01a60f1c06a8075009601540d4810307a6046c13f86dd04f61c6c13c8721023e1a64132806f0946044c2608119069201dc36184b70e6600ec214808b0c9216a430a859d00e60c2419784c50e69022e08f811b0d320d2407b4077869200e40b685d90b5201dc008c00f00222f1c389404b823e046c07680d301aa1a64037858b0b0e046439f84ab095a1ccc025803b0ec501d608f811b01da034c06a8699034606ac38d81190982047c08d80ed01a6035434c81ab023201bc0d386c3095e1ccc01d84ad020a156403a87eb0f25015608d80ed01a6035413283c702260ac4239805508b6117c1e583cd07a61ce439b8103036e09f436e880501b214f439684fb0ad9015608d80ed01a603541e3806f09460154113822f04521c84081871d039e1b7404581050a7e1cb42bc86730cd2028c21f87390a3e0782051c5770a1e0782045c477056211cc57f84fd16ce15b202ac11f023603b406980d50d3209941e38477022611e42f888050bda0a8c2eb86130c1a19fc2df85bb017e1cc409480a3045601542fa842901ea109438180c10e6e003c175405581da034c06a811b023e1a64132806f094611642688119011604142b48075097e130402a87348117047c08d80ed01a6035434c8265078e01bc25184ad09561b0c399803902de03ec045830a8457044c06982650bda04a42f8860d0b36047c08d80ed01aa1a6403784a300e600e401d86c30e0612bc07b81188253047c08d80ed01a6035434c826500de128c1a283490e06046425786c3007213ba069c0ed0236034c393411982361c2406a873a820f11b41558b3f0b05040e07681030eb50416076811b0dd9040e08d857a820312c43d940ff898a1562076c11b01da023604687d481fb0cec17e40f78356134205ec1ab069217a2047c31d05f5023624887ce80df059c08d80ed00de066c3b8407580ea150c2a0874080eb1cbc393406f88ee0ad408f811b02260ac4239811d00de01d404680e301ba1a9c3468bcf0dae162c1a480bd01ee1b74047827f0ade15d436d86850cd2108413386750be6159c1e984ed0a761b6207bc0bd00ea0234071811f023603743468bcf0dae0d242c58113056211cc07b80fd078619242ce8421083a1b6c368835d0ae103f603a808d01c6037407b80bd023e046c3468bcf0dae0d240d5858b023a1a9c0378477056a))) (q (q (ReplayFast.packedGroup 6 0x126405689fb0c4227e459f802d0bd6238233ec4cf0a232ee42644195832a0802116c49314e5037e016851101be08b22cfc1a116722222288c0df0a2200c42cf45118062293206fc02d0a22037c00482a08cd309a42af451181be0024288802d0052235443185a982f22e0a288c0df001203440e08621005a00a447b8863167e066c16a822f020a059c26a84c91756144206fc0df0b52186e4f1848f13d1037e2d480df0bf3124c52f45a98b52186c33489a7090a17e2334c61b0b52124c4dc8485005a17ac08c461b8b52186c01486688c3716a4249880313722ecc2efc029114d16a62d4850f0b6f00b408c45a98b6e16a424085df0bf300b446e85eb83420cec0b184cb05f206e458d45df840e124c530824b005a072408c82070416124c2e7c001109916de38785a98c4216a2123c24516d102a62db85e5038e02a40eb82468b33186c30c860514fe0b5c2f582bc845b00c400488ee81bf0ebc2cc85e31612037c07285f8841705142ef85dd0b9e170c09d822d15e507161bb81c481bf037c105462186ee188233dc169078519e601688ee8ca70cdc17e462183b618842cdc6230c06166a0e2c653038919d601488888ce700b446a455f8c46180c31345018abe05a425e40ad875a082405680e501c2140458440ad875a02b41b24669934e1f845d988888cc70f54293464b87e2192a330c9f7060e2232329c59d0bc5192e5818b0c8c930cec2fb464584121e2a321c3f514a118ee24b8499126906ee0dd80848b330ebc2da8a8d0b3118460c0831d097117de1bc82f905fa0bfc1f485f70c210c0e181888e8c6705ec5c1416f855611cc158825f02dd05b60ee816c8c53077c3c1462786f2166a310c5970bca1e9a2ccc599041518760bb8a7c8c2b00ac43c43b1875e0ec45844613805e00ac430460d935e135c4d645f5848a059a2f9c1790ebd17c60bc81348a0f142c039c0730a0d17be0ee8b9e8bdb2ecc0bc8bd08bd70cb417f82f88bd326e42448a5c8bcf07744de450d84de07f2192c1150a1a0b8a190c3210649024605d80908bb7241424089068bb3296c2408a5c8baf124c52945b988260bea2d9c49314b516a64f3849314b9169e01488648b3f124c4ef459d8c022a342cdc2c10e9e0d8a2ccc0e106c916461228b088b1f0dec1b14237846e14ea2c5c491142d16260dc8b1e8b0f12444e0458589222662282c505090e120c53d457b88ce04420d3cb6b034d15d62ba84850902271a2bcc971090225ca2bbc9f7090227e22bac9c5091229ea2b6ca75090229da2b4c93d090224fa2b3ca6f090229c22b2c49113d91296215826d094a03e22b1c24516d50a761be829c8abb28842408a228ab7120445c45579142121c45c4555933e12044ce454f8922261a2a6c3131615151601388cc8a830ddc5e044ab8912121423e841316a2097417d8177095514fe0dc84d48a6f2a140e3426186f20982297c491143d14b624889208a43056c097451f893212444fc451d88260bf228dc1d90249146624889c28a2315f412f42698b2e09a2287c33b16d6068417e8555099d141652384811489140e24c849113ad09ae13580f88a032b0c2ef44ff82aa07c409744fd865a0b5a27dc561163913e624889ce89ef0b840a58ada815b186c54585b301be02b2277c4911405134e1bb864489a3077404844c18176077c1bd814b0122134c5a144bf85ba2dca13fc2dd06ee09fa25bc2dd06f209fe13f82be896709640b244b189222522256c499092226a2255c58f0ab506ce2be81b315451296567803a8943124c588449f892223a224dc1df0dbd0e7e1ea839e88d711f45bf446388ca11bc1de446182e6059222fc20108d611dc1de4325864a0ae222ec4471651105e2b0841688b711c4219895288b311f412981d508af0a3c0b34443849a09d40b2444180862adc02441cf839e046221fc23d0a7510f611d83db1559108613a8311084110a632987a0884b08340a04423866e160a210c2af04ea0214021441d85f60be42238418839f2d6c0e743ef843205021f6c3f10f050f4e13a826f02c90f460cd8140879b2f0416e8a9087970d5c19343c78ac2151a1e1c127094e18ec2e243b195120d821d2c28f0cd90e8e24888c486b311d41a4c32712a50c46024835700850626188818884e7153c139856c868f0bf457e8b64868b15f42ab4341852a0442197c11d012d0c2e0d88084861307240a1820502810bc61d982b885d7124447242d583362e1a151c33d088e113438b42a1854223e424788f2854312542488908853f1eb424a87a2853b170c53f8635024a0afc25084f2853723c414cc49112010a1637f84f4850709fc160428188fa149c29283db089e0ef213fc5ff0c3e2f0213ec491117d09ee47b82798922241a134c5e50fa5099e1d688c684cb09241ce426384320742130c6230c060d8416a82be84a30b7415f4249885a10cc17d42478172026a117c33306220be2116c169173908ae2068b5d0c3a0bf2114c5c30bba2a0a113c601151a0b041788362838b076c0e2421b84ae074a0f0c3a508de0e8a0e7c2bb091906de31e85c6835705940d4cb0104bd069e24c8100834705f4128418986360ae20b7c419002105b612583f5151d04a60d880428233040c08bc499092623ca089c4670831041e17c82fd05fe0fa45b7410582e606540b1410391ba040624888e081f7) (ReplayFast.packedGroup 6 0x864006401188da11cc20d80110026122c2418487006a0ad408f82b10d561a0410182c9058e04ec0228bcb023602ec079803909260512008c46d08e6106c008801309162b7423b82b5090e14ec241803509c6055c15882b705561a9c004800108be149c0a481cb074200fc0c787dc807f0ac42398571056a0adc155811d007e124c3f687ef0fe21adc3d8403f823a203c3ba87b7007e126a079c013056a122c15b8159056211cc24184870ae2203c40688110faa1dd43db8561007e03cc37240bb80260ad424582b702b2121c15882030d3204743bc878f0f021dfc3c8876703be051c05d86b4806b00d40b740db877a036a0b7c2b108e6004c0b78483090e15c41558011068a097a0b7c69702dd05260ab82b50556087c0e5832e8237047c08e87b48027046c172801281af1204363401381ae00d400980fd0fb500f61f88786802700f400940d781ae004c2398479007a0ca2009c01307d2046c110802d0291088607587cc8027004c0a4c1490f3d004e36580130ff21b0c35741498fea00240a44013823600d400980eb0d41004e01a835f0d32055c23b846d023e11e408e87f5077a0eb435186bb00021dbc17380130ec1035e06b82210d5a16e436646ad81ae1fdc3fe802b0f09035e36486cf0d5a1b4c06b82208d5b1b3c35640d782361c5406b46ad806a00ac35687d08b1b163401246cf8f52034401e87da84431b3c36882210daa00f401887888dab1b543688221005a2f0c3bb46d5807a1b3a110c22116e21b4436786d3807a1df2368c6d10da600ac01487d08da72dc411046d182360b945e186d08d6311b423986b08da300cc3ed46cf84422dc4366c7fd0f0a00a43e642218d820882365c02f0fed1b2601a82fa84430aac158825f04411ac620c82fa8d33055c358877b004e1a643ca46b182ae1ac43e0811f0c721ef401ec03d0ff91ac617686b102ae1a62363c4dd08fd1a663df81570d3100f601e8bd08d8b15841e146c3881e1ab2360c11b05c91ae60b487e48d67047c15882b7090618e40c646b182ae1e5401787c08d5f00b43e646a18f9a00b43cf4699801212643dc468b89ce09640ea414989321f7a01fc03f0d321fa20a2c7e10d161db201fc14502921f7201cc11f007e1c0435080390e911ab608d80ea8d5704741c680988d4f1a9c017802d0fa11a9e3cb80310f491a7e18a8afa8d170b7c3f4462f848a0f1a0b7cabd02dd055e0ab800b17990b9601a80ea82af046c00387a3006a00b40ab4221806a00420b7c46d02dd055e07587ce81af11b408d847301d603a412e8414807b0aec23c8473175a00f415d82e4807b035c01a803c81af0aec23c847316820c9a01ec11b002203ac0af82bb08f211cc5d6816902ae060407e803d0ed200b43b5403d85fe046c0758011056a11e415b82ab09aa057406b800b0992050401e862f04b20d14110462f88da0ac4155825f07de160a1a2c4df068912be24c87cf005a1e8a0abc01102be0aec23c8473175a0ac415b818d096a12bc34540d7856e0ad40ab8479057611dc173811b0c5e1a7c34c8adb0e221b843a380d70f911a7e3ee8bd70fd11a660a581490fad1a2e008811b01d61a2c23f86990aa6132234cc46d0556160c264468b85620aac55e8a9904bd190e3008b888c5f1a2c3ba82dd10050e56063839501310e4e1c98399057118ae1208609836a056a2eac15103c604cc23e81d08a7314e42ea83df06d915be0a0800502b90e1e2b58bbb070e15ba21fc3db07c20db21fbc4e30a4a18241ec843e87e70fcc4c6864314950fce1f98a5907ee263a1f9c3f307e2265a1fcc62f0c560fe234ac00515bd1a4e24581308d23000c088468f84ae03ba2d8c17902c112ce0b8815302610e1e1c380dc88d70dec2d88a86874b08c425983a5155105b61bd816c8887110c235468d842207940e845a38b46180400a82bf0d1302e40cfc373013506560cf81948d0b2e14264419984a606640b3468189d20dba1a3c249068d19fe0f1821106a1182627182190a55044e2168113074117ce0bb816486a313a40e841ef82e206440b140f789ba07bc0e880f703a508de26d836d090e173206ec4db06dd017e022835100be254a06dc0db046e03721a3c3d5068d173e21683d5088a0ae22e6c5cd059d0f5e1eb83130b260bf22e6c2d107ae0dba2cec3170599081e014802d10cd07160fc8ae48143124c24c84970142081c09b81c506ee16742f181c9048a2ef45b584a18232098e01388a6841722f4013886c838b028409085e914ba1c3c52f40a1826e1264050418f8922128209dc4e104c502864dc80a1040e051410581c9048a059c0b2818f02d2173409d40a193c626e40e280a90142173c0068991100629744798027114e0414334893101ca093c12a820103ea1666064809681cb059c07780e9033e102408840e1847607ea06fc497115902b61b9809c8153037c24880ad015200c4004802d11f902b606f8499015200c44f640a981be12442f98009000a037c05680a9005a2424410827f176a241a054c5f30012037c054837917821864311802d0b8617943e988d6815317cc0048005005a037c1d68821117e0b745e2859906e60d9407080e507d202a417e860909f917ce06f849101be126433f85f31072000401688e08be7037c24c84b704fe00a449089f90be6223233fc0df0922037c24c89a901be)) (q (ReplayFast.packedGroup 6 0x156c0b1804900860c740d88a750882028400185788aeb06442bb85970aea14140b48af3005a155422e825b0aba009c2ad818114ea02842bc800310b106460c88569805a15520c8c5750a0a165c0c88169024e075c22e825b0aba07642b48027000a156c0c0809d001629d41b985790bb20f3442c4191809a058c0c880270ab60014220455b8ab622da365c4990aed1b262ed86c7801215dc24c85d884b711f422c825a810705f40b240418082020a361c23b023d08a6119823906a103f607e8bc306762dac0d0810f007f058c01f806a824b08a409246c189122b5226acb8509a91aee4dc848514b51ade1c6838f09191ad6129868d011906e60b18b87095206e429f822f03191ace23e8b0a8d630ce405d4537919e00c446f451b83b214dc28d46ad8322110221ec43d0139137e1fd80ba824b076c0924129835a04a2203c1d3080e1892092c14b024911ce26f847281e3104407846ab89c2149a2e7c1770b9d0fde10c83f68b430dec2d046858d5a10c2308c40f040117ce0c88684889f09342f94431885e18421a3c3dd068d09ce2188272889b00245bc40d9837203621adc19102e900861ad80210375080e355820287b7113422784ce87ab0f541ed443b869e133a15cc43b0571179e2f38a0f15ee26c230bc49113d10ae615c841f0c2d1abe4f4849113f5179e2f381d903b624ca2f3c5e712391a9e24a8982850b0a140e340f7871a13a407b46518ca22a0a34dc4050175199e22283c108de106a12dc257165a096c0b2421d843a084c046443d887a0db20f5c1e703d6023232ec483062a1a6c028865c8a031a9c28085a08cbb0b44166834d053d16863338aca830702340c1815382a604ba07ac4850fd603d459c4559929a12444a544c789c6117e12b854c833f11a426340b9855a05f422f40158b42170c53f80150172067a21bc1650ab210dc32e40f184ba2cc40788065052a2dea356c46708de2cba263c337098d1aae2348475077918ae18680ba83672d242ce8a93069a06ca285c1f90ebe0714315850a813f0d9c04f46a786f6077c2ca462986f618a2351c79d01dd1a86228838a8d3f11f41b64699861a0a7a349c05f05f119b621980ba8cc710840fd461f81460a02148c287052203a22eac4911041065e0a88213028104fe0bc8163008601740d88440827b04f414b820f032e02341388289027e04ba09ec297041e065c04681e903a60a5c1078197011a07a423e85d5027a07322eac20f032e02340f48132841f08342ea41e5841e07940e64611888e0d2c05d45cf82e22eac0464407850e04d4099823302ad0b0e1ef8662836706cc161840705f51736248888c8b7b12444be454d83a615340ea4593967218442618b2a8ae313841b7836d07f60ecc05d4201871a2a7c23e82fb04020b3a2b5c4550c1d0806161820106d501be0478b2b088e0c7434f848300de2b9c1ee8ac501751536118816702ca2ea408f4217842e094c0e645478c3a04cc09a81b50119151611f815a8a772e4c0ca816285b714ec16d88348a772aec4c8453181d60e2c07744f1813a001421e44af816a03c222fc16502c60954127845e89370abc15981fa88f70b840a58ae288f3104c5cd4477936e076c52b4473882616e42be854c88bb11f4207845d06e111b603e804488bf064404643fd87fa2c1a21ec43d0131117623e840f046e0dba1edc3db01310cf6223863705960b441a6847d067a0db41fd811a88571c5c11b8680810f0bec2708af9010d096e0e987e7023d086e273825b0442086a1f2c1b1177d0f5e2be84c8876f0d6c00d808484db001c1c840f9885609b407c43a58ad609dc5d14385870a0b441c2847d06dd0e8626d838f06d90e4e00180a48723090c1f28aac87170a2c0884353803e2aba1a3c43306a602ea01fc357007d0cc627083b706e10a26137828901190cbe2f0861f0b7a071c1b184f10a8d067e09282bf03ae067a194c69b09062dd4079869e86430be407982fa85e30dfc1f1843f08fa0b3a115c38b04550bbe014854485cf24ac4978915124a02a448c42e587d203ba163cad7024d0b1649c81d914350ae619f82ef06610ade1c680f6856b095c0ea42b1849e03a2155c36d08ba0dc2151c239012d03de151836c8023004407b42a3802217320cac01103290a7e0088392846f00441a3422b802208da110c0110749080e00885ce840300441eb41cb80220c820dec011045506260088188836700441c8418f8022202a0c1c0110305061e008818681c70044071418580221fca0b7c01116f905660088b9882af00445bb414980222e5a07ac01101e9051e0088ba4828b0044577411f802219b208ec0110fc5046e008859281e7004429840db802211ea05dc011057102360088200810f004427082fd15fa0dc419b82f0807f01040434039830a06f43494035892227f2009c4870e1d004636080110f520a7c016808c802300d40088039007e004c23c8abd090606ca01fc013007e11e415b82a3157a15f424184d515d500fe206868105f6004c1648aaa80730044009815708ee11b432680da802300d454c803500260ad408f82b1090e122c008863900721aac101813b007e000425787cb005a1e6a01fc0bb01e6124c01487ca8073004c24580110d66121c01a84e302ae11b415a82b108e6047420c86b105fa0b14164816302360264034820303a2) (ReplayFast.packedGroup 6 0x1b1a2eec7050e0619e226cc92d005e22f2173c00b05cd005626c8015000a177443183e511e6123c1a788f88bbb002c2ee865d08f200b4383c991091e0d3c4ca45dd88221b8a26cc02b02d7009c01484d911dd0056383816b000a1c3400a88e7001610442c8c02d1311005638880a90e1611e4419887b16b6264400a85dd03360d3c0b3859113291c4638884790016230c01689428e23002c4b1802f11851c36478800b08221b56016898e82d71c1c015816a89b311e4468416b8daa009c47888ef0c4223dc00284d91676207447988f505c2052c0b5470b9702176a384c00b11851c1e3818705037a19e2382c0f1037a176a381c02f006203c44684701892a12444e446ff892a124453c46fd892a1244512419d833a257a37dc851147e0f344b546f9892a227237ac10d082901462418050836f06dc56544d186f6134225dc38d09762a02368c40f010d0cf61c68201067a100c37a42ef8da20bbc43b443789ba117a053c0a7086d0f96191808b03022ce41f280468def11bc23384148b5b1a045c68716846f08dc1b845ab881e16b4075856b03122bc20f5c1eb0b55198e10183c108a203aa2f7c04300b603a225dc0990476198a037c65d00dd106624384db056d0c561bd85ee861f0c5c02f8b4884e709cc3f54175832a05d2168c30f0aed014618a8b7500a2106412482d084e72cac18e8b39011e060413984ba8ddf084437746f585f202641788568870308bc043838106311bce18c86f187060fea0f3c21103ce0d42181c379044d085658c830283d3083c10a81e88ddf079c0e8453989b60e3c29c85088ddb009c43c46eb83e20232374c40f085506de0db87a0802b052c17080148c1304cc30481348d6b125c24989c88513158414441e983de02340f4824d169d14de016897e864b0bb419243cf8056037a19fc8db005a25ea192c02f0a6d08a6245822885730cfc15c4277879e0c9203bc07704ed0b3619082cc853b093435a41df83be0a72203c4e3080d0a8e11f82a28bf30c3416844a9881e03aa1cfc4990bf10e16216839e8047008c0e2431386260e121b3c02b0951080e1b382028dcb0f8c574468d89c61a32280c37b0a01142e244850a8dc700b42ed434988d20d22361c49912610d4e0fa835287f31b0c1fc850f03422cc421c46e18056229a361c50f07911a8624a88468ca30dcc5a544398062176a20fc1db0ca10fe61fc8116882309743708b3087f3143c01783c989261b8a1b1c41116421c5407780b50d410d8607780e907f20fa414a83630d860dcc04c42bf8c022a3416082bf06c20f241b143f9813a2c5407743c98872107c1e4834307f103c612e841101e22c82371c49914991b8607786e101d1102e12e8b3101de03a420582950d211b862058340895f126450540f1895e03c236fc3a916460942291c3df0a4510ee2be843b07ad1b762498497144908b624b822c8db7125450e407f80fe010a0b5c16b060e2b6a235c1df08d5169e018802d0b4d1b6600080fc8daf12642eb450f88f2143a16cc2bd05820b641b983e681e703cc2ce450f8a1e139a07ec00701f91b5601388e68da70de40ec8ad88da300a4016885e8d9f1254502450f8932143a366c493114d143e28784930d9700b447945f9892e17e2364c02711c51b1e2e485e30fa51ae62498a368d631034215462b8342058a2edc5db0c551a7e0b48b828d172e14229434f8afa066c06a83d7069e13522edc0090bb6161203cc32300f1193e24888d28bb7193c24885da8cdb125424789908c9f00bc4684647820a0232130c26904c118ae27385bd8b7a139c4bf462586462b9a2f5c4e1071a0eec21e45db805e234a2ecc3790c951656082844308b20232273c49309322642238cb6b0342091435c816283a7074c34543b9875a2cca1dac4e9071a2a7c5b68667076a0ee420d847115f20b2c32382e8844319ac32741d389ce096411081d2804707e40768023158d085e0f682170a8d16162c2898c8af312242f6457183e22e4219dc33b0bd50e061c083fa89870d2c336439f86ce0e7a16fc2df05c2227a1a6c34d032509de13b8bbb05f512ee26184ba87f713842b8840306dd046e1fd838d02360b2a19ac3350d610fee1c6869f05a10e161fd83848aef0be417d8333063115d62458b448adb10bc219836a86af13a42a6430b86ae0c2a286c37f063108a655f8b930a19055e27481570a99056605d82490ae1055e114824d04a6055c0ac41b3890e06ca2b4c3130c55159e26d8b3a8abb0dec0ee85948ab7138415b4555860e0af20eac1d504de074211cc2390a11137e013889487bb009c44543198806137a187c319061e02ea0a8c0271169053e0a7815101190a2618084a6833b25a41bb8964832709241ee80ba823f064c0ce811f05120592282c02d10c112a6018802f10b9114e26484cb08a6160a06fc4a90932037a254c891092a22220a9c17102a505d60ba808c86770cec254416f9532066c23e821907de18940ea823904a605ba254c1a102c612a426541918322159c363802f0bb506460c88555005a1b220c8c50508ba096c2b6855d032200140018568832306442ad80270d91064636681910c06141434982ff057a0b742ec45698aee02842bc41918bb21b2c0c880090bb506462b481910aba15d440046cd90b6120442c41918aea06442bb804d0a0a00b42aa802708ba)))) (q (q (q (ReplayFast.packedGroup 6 0x2b4128426584ca124442a42658336059c1228b8302d2002c24087e5024a075c5468491105e052c415424391760c0c524420b970202aa023c04704ca005205cc345086a1aca023c02f0416011a048c429097d011e12180b9002a214c0cd81251706059c3008169048a009c3f288b103ae0b1404e804706e60242121c0ab0486005405c820b020e240c0cd812516622a34005890f07722322121c20b0016005405c802f14da25b409282d509022a3449c8bc103ff0dcc07040b981560b7c05c415185ba0af417f8af08173090c00a80b90416208c48188eb0cd2066c460812502c6059c3008169048a07fc12840b98416090c055801502a202e413c827d148509e600a80ab0486054405c80150156090c13c801504fb0494082822f0c02021454e8b8884f30494546827906ca0fa41744279875a0a0205cc857109602e4334882d0d26038400582ff06e60a0c418415182a209e413e82ff05f20cb414c82dd004e0494303800b05ae0eb443a4299804e228a140c00b12c109f601388a30c86049213cc0271031090e00a824304cb082c13c42438416090a123c4090ca5090e00a80270606124445c423f8de6021a104c00b12a102ae05582090a9e0052104c02d0156073e175801483672d6c40a415d804e2262055c01502ba193c0ae8015015600c4083c49111f902ae0d9815d0156005419e81bd020e082c4758029092a21a448681cf0d2d06ce0ae80ab002a2e0c0b4819b02ce091400581250fca2a340eb829902960e8a0aec02d03661c140cd82d502ce097c15382a9175205740a041b3802a00b4055800b0336059c1228b8302d204943f28a8d03ae06cc24889448367052c248899a829702b45e0410789b6066c16a847f02ce097c0dc8bab099102ae0558015090209f2055c015005a1204248891a812309445204015800a02ac46a81b3015600544db82df0156024446a40158156005446a835f0ce625dc013888102961a4c1f28173089a03ac3428b1b0f31038604c80e1013902ae05582e7000a02ac471883d020e280401388930d260f9417f816909ee282a083c8e30606009c44940e5881e11da055c0050156041c00580e5071e13c41d040e581ca005447d80ab041223bc083800b11ee076c01588630296011c47a826511ce0c042b0867b0881041e07281068413001405580e5103a041c104840f0c222bc406e88e705fe23dc0ed847b11e5082607280150156041c47d88d1049608245ad823f045e066c16a8b830632059c5dd81690706097c20f87e507f60a9c47b81d70a7108fe06e88f70d3e107a104c24311a102ae002801501ca02ac08388ef11e223ec0cd8b83024a059c0b48a8d048a2b240ffc6510fc903b61cd80ed013a0d4c04c4107890222f2055c01501ca23c424088bd11f608fc055810703fd02ae40e886303362e0c092800b02ce05a42da8601118609143f2841f03ae23dc05588f9167e004c47a88e711e60b842aa40ab875e08241d88689015508fe11f82438052218a11fc8f10606239c0548708846f136c1c7843c808f08ac25d40218042011a072c005005e0394240892d03362e0c0b38169001609143f281d7012e02745588ab30485052e1ad8181088104962f185c903362e0c0b38169048a0c2409140e58296049411f80e481bb136c11b80dc847f0b7c01683810cda2652072c005002a052c0928303005a120424d8107131e02e400583e502d205cc072824504aa057c3f2808d03ae025c11f8243846a0502083c3030486002c12383e506c2075c04b809d1562033408342478016066c5c182d502ce05a4122825f0fca0a9c0eb8ab08487262451a800b07ca257c1b081d7012e02745588243046a0dcc1408a3d048e0ec2140c2810e1d126e4958829045e04145c1808502d2011417f84f7126112060ec819b170605a42fa87e4820f0dcc083805f09861a145d8447781d615ac29843e1862e2bc21e1c31d00be2caa132c2b309362ac2092c125005a0b7c4c9820b83362e0c0b381690415049600a814b024a00b400281ff96b607fc52b847714aa15841f2816907860bfc34941ff802a0c0c5ad83a504ca076c3108989147215840ff836107c907fe0ff81e116a624aa132c993147619a449983e506c2075c04b809d07c209921b0c1690fca049c12285c902ce2a341b043e58d5a058a181c3171692001402f412594ce2984002884f048e0492174c44d01d50b7e22684a88417091420f414b84160014181819b1706059c0b482450fca075c0ec8027113e229c16f886d029619dc2d185c8841700141818027114e066c0a58b8302ce05a412287e5083e146c10581d71156121c1cd80ed0bf2026c1f182e88607009c40b42bf8b2612041394015802a0afc173c8e3005e281a15fc01511c611e4016898482d7009c016887a802b00540b541b3805e26d20b5c8d503362cc4048c02d12ed005600a82bf012206f400282e711e222f440e816b10c606cc00588f711e6130446142e788f205ac016800510f60f94383416b85da05aa048c2bf002a00142ee82e711e222f440e81d90016230c36385af012219341bd88f685cf00b438542bf802a0afc23c82e70b22239a173c1bd08f20b9c33486d511e10b9e0de847905cd0afe15f88e7005e28ca15fc0150a7a13642ee830314961fec3ff88ef06f200b415f86c68607136401788f10606) (ReplayFast.packedGroup 6 0x38209ac3c9020f124c24c86e0812300ac4544071893216ca026c4970932298a011c137009a024401181070db2045a011c02300e1041e36b848b0c3a041c08b81cf092612645058a5d149a17b45b5853b0ac20fc4453824502d20c14197863f094d041e245861d03da04d40b8868305460234129845703990246249849913710136026839e80e31d7c0e28107036a1512026c04d00a2128c0f5849309322934245861d028a051c038830d012215a40c9853f07c6026c0f881950b9e13220f5c48b092612642f686e0839f12642498a60837300ac45c41b3804e22aa0cfc1950a76059c0ccc17102df0954046415d8bda055e015889282a3122c2f6414b892e12645344143892612ba0a0c2bb04290496271829c8247135c377410783f22b1a06cc009002902e6215835707d218ba056c4650691014600a80ad00a2269a02cc0ab098e03841b9839905e60914077805901d102b62498051137102ae127808281230b3434c82ce80e315fc0cf4053864606040244051802a12b2023c4e108fe011c1fd8475061a15da023c37f059215da00ac01502de011c02888d9092a2352028c01500a6011c028802d12f101465878047802a05bc00a8053008e0144038801480a300540488051008d024600a86b1008d01c60e9800b09d2066c038866716da0aac594844901a901c638b83db0b5901460ab807107a1011e023829b002a011c028816f0dfd01c60cd82d503320834345808c80a3014c36a4047808e014400a8495092205bc4844051808e0054016849102de014c24a89a0808f011c02888fb002a06640cd800b02de014c5c182d5118623e44688169075e169430c80290b86218c091810502861094046405180a2005401681990336014c5c182d5000a05a40b58105011a08340a081eb0286264c16d84d280a7066c596405180a2014c24f801502de0144029801503362cb424a802d1315014600a816f00a600540cd81d300a22cb42ed8495005a00c447f4053802a014c0b782a080db112c0884053802a05bc023801500a6066c596859080b3112c20a4053802a066c59686e300a300540cd816704a62e0c16a8b2d060601440c68b850be6108c3cc404783a6005600a804700e201b40cd805900a6059c16a82df0122097a02cc015008e0164029819b05aa002c0b3809104be1c0428c84b10336024400282d5089a009c2488837110609fc1e68b5b020a03ac4e38373043a02345dd81410a6608e2048c2a705522ea42b74059802a011c02c8491136502162be84e501720dba029c06d002a011c0428b5b00a502161a7870080b30164181806d802a011c017858680b3005402380270922220a029c04708f20bba023c005008e073c017806d002a011c05580530b16103c368808f00b1014e029806d167e005402386fc80a70054023805300da02142778091142a02b450d409180da0f0c00a804709be009c44d827f001621c2042c027036501b60178047002a162c03680ab03360054248844d008e009c37e870f0372225c3cc80eb0c6e1a4a036c053008e02ac00a806d010a024424a8a1d091a1a5a048c1bd081e021c3078af1065a0cdc36782dd02a217ec30282d7092a0ea45168a3114560dac04884c3070624a2042c0150156011c029806d17020212056c27f041102162778b8303360b540b4800b0922287c04280ad145209fc4ab40ad85ba125405680d912b21e342698091058e050c48981d70282084c55840d984fe12dc1e681ff124d02b6516827f12b50216517827f12b901b641f806d0da21a82036c843108a20ec420837708f221242b0844d033603ac0b383e9048a0bca029c02f00a6121c3878015008e009c36d83030df1016624a805880a700bc02380530156005416f858a80a700bc023801500a60ca42c54053808e014c50c830302b9014e02380530a5e0052029c08500a6011c00a8b8305aa0e94005858b0336005418186e7031a06d42f98141052612445118a2712aa225c2b083ad00da1a92042c047107e0c0c013881480a7011c0558015092212540294059804e2272029ca1708e62892023c08500a6011c055801500b202b42ea849f05ba12442b381250c021a1c48240ad970202b424888e91202125401580d916b62cfc43540d989220b74092800b0c022a34485868704ce2cca056c81f104e04940058a8d0772206a042c047010a02ac0298015015a041a042c05900a6011c00a849111fa12444808491010a1c3c47488210336049400582dd0372181c4628799075a13f2042c49511da20943d787ab0016049416e88cb0c0e180454683ad079a0af41b282d706ea0ae202cc053008e005424a849100262422029c02f008e021426d801502960b4c196819b17061e6423f81bf01b20164029869c829700540558047010a124411580ad09b604944288a3f05ba181c30086df05ad02b626d845d08fd02160178015008e082c04280ad092229aa056c19b02ce09145c18169001612043f2812503ae2a340a58013092224dc05686fa829712544b7814b127502160558015004e12441218b83089a22cc0828b5b045e03ac29f808504f21e62121c015008e02ac09286010c0e066c0b38245170605a43f281d709020994248802700161134276849504861c3c0dc8799065a0ccc128810501d6021413cc685008909462ab887305ba2b02121c2431282)) (q (ReplayFast.packedGroup 6 0x84610782470421083e06c819b17060b5406a81671756173c107825e83c707643f2417f83c605940b3817f0329035606c819b0a220352114c63301b1084606c8b83033619f45d585cf032e160a0a3c42b0632051c29a82110d55085e207853081ff154c2a8854b01fd07ce0ed847083d7273c24889cc83cf053c0c38a7c83c70934129817483c30fe453040ff82ce03fc17e41d193c206e624889ee835f27f4490819f862a09a432a415d804e22420acc88902af009c46e4155923e14044f3402980521bb44674029805214120a3c3b302b104fe34b81e70b2904be22f843881cb16ac07241298002001c11b407d80b601f434d80ea820f015435a40838912135c315808303e614cc28340838c5605dc0cf405580aa12240f5401982f2059400c810680ab020c02a8124820f0ab41e9815c8107020c0838179028e058c02a812906be078409f8003003206540aa812f046208f411d815b06be05e40b181a1020a022c2fb8337098a14941df8a9b00920edc1f381888253041c04185ed02f22ef4094815700321b5c0d4c45d037a06a200cc17907a604bc00c8a9a82af04fc083413596ae01ca083c0830926126409b88a70db20672053c5b90a3a104c12e8b31098a029a048c4030ca5020e1e484990926041c04181210bd217b2041c107010612642498129012204842f686bb04a2282c1808182812304d436b408381220154094815b02f2122c55f8229171e020c0fe40918122124c0dc409181c602440ad813709162af41e74133826e0f3a048c1570266126404881dd06f612641f6802b115d055e24c8156826704d424c8132830707741be82c1175e180c1f485e50d4504d60948121092e124c24c8a0b030607741e4813502a2056c2f686bb177a2c4c12285ca830729942f4869682c3122c2f88b8f015607f2045c47d0bd901e62458a36809715840ee837d050900e6549837f06260c5c19a82f708da1432010c0390096062c1918021011500e60c580790071055e0ab81298932124c1cf84c7023e177c273411f82f2113c2f6845902c602a4094811e825b125c24c8a3c824b124c361411f83c60232069c25b04ae113c5c782b50b6204b4147808c810b0e1429183a680e70df427a405580e602140f680d3073e19fc02a811f0249057615782710a41021624c849302c201cc042815d035e05e427f81830142082c52641af892612640b08137114e00040cec02702310286050827c830711740d581f702ee04bc00e809682e308bc11f41618932124c0b0813f114e03f401583c882c304dc2498499023204fc131415d81e201ca0a9c697142103c634b839e816b0d5426640a3816a03aa039c073031e12642498153014603c4128833b0791054e03981ed02a60e7c092865a81e3124c0398499031e03c447940738932124c00f8a5300e628da099c8a50056292a051c1ed0146085c558412d82e204c40d78160823f054c55840a98be205e4221847d025e2c040b181d10466060c5e3407380e60e7a051c1f1054604ca050c177049e0592039c0850242124c24c80a300e61aec2f48007039e282c1bb864b014101ce000861d01c61264042813700e604b40d580a90266025c1518547030a173c0b3828704b102a6042801f03ae07c408f816701fa09141f980070152057450340a9951e0ddc0ce80a9132504b624c8493048217c40038a0b114e00ac05040a38932124c042801f026e04b408c8027114e05e408280a30881055e0ab8a06825b126424981370bda1282051c27f000604b42cc848908fa099c11c80a2825b07dc09681aa84ff09fc1408599091211f41418239852e08e2141c48908fa028e34a80a285032e1c2cc819884ff07c40fb827d832a066213cc5a706ce1612133cb8702ce097c143861f012d09665b08ad08333059c0cc8162848307c40fb819e804706542c080230b1213220adc493093228da078c499092600b44c8407383f207143af848909ae1824285824100e502160ad80f1081a2bd420684e5152a2cdc042839e81e3056c07883c9041700c4273415b82b60964593415b828612642eb849902b6082c0bc8b510926094601889908417124c4538027006223cc027899082b71264105825102b5082e105817916a2001c24986cb1321082e24988a7000e082a132c61d096615c40464251892602864b380a1149908e61478b8a84270f5c21d853e82b7007c35c40a3813a025c161839d0146030c2318526803f0fe400f403989160c8c0c5804b172612e401c815a841b037c01388f883270c7c23640f7821203a2011c195099d007e011801f0916156c1cf401f80460e340c984e9003e001c11c401f80460e340c9868116da111407b825b067a0ed420d85eb085e007a0c9c39f00460e3427083bb0472008c20c838d042612641768493006208340c985da8427008c1c684e10776084c11cc0010879084e011833d079101c622484ce80b30f042b6402380b2048401180e300e1016602c86d900b208e4109831716920bec12180810c71090e223829f003f0b2c00f8098847301641878212842b009c01488d08427126409b849309410836453820b804e23ca02cc3c909320162104c255012e0324046405980b207fe24381eb8e1e0e7a02cc5d7073e016402984930dc101660e7843909260fc452d8a5d0ac200ac02c88a6836b131c21c41938156) (ReplayFast.packedGroup 6 0x13c00a80eb001e1bdc1cc894e802b0014011800d009e005c127800701da064c0f2810d00b60a7c54d80e0801f003c011804f000a0104075400f800a008c0278067002d00360028023001a003c04c8097002a104459881a3167a09740c280ef01d207d42008061073a011423a8326802b003c04c801500ba00942378433085a012401f80ea804b0014007809900ba009412a824f012e008c031804300920c4403d8327011a2ce40fa8061073a1bdc0754063800a003c04c805d004a09541278097004605cc0c0808d03ea0e7423a86f7064e03ac02d804480bb00540078099001a0014011845b00ba0604056821e80bb008c0078097002a026422d8005001a08cc1ce81f5018500560078097013200340028023000202ac00b8255002a08cc1ce81f5011a05cc03f401588ca10b4298400f800a008c0078001032a032420580ab0166005a007c00d000a008c0078181002a10440568531082a1bdc22d894e802b003c0be8173000a008c027805d019a005202ec04f001a003c0028023129e00940af803f01d610b4020c415088e01c201fc005001a253c012815f030205cc086803f0996130c0318044807f14fc58d846c804b008c07780e9085a1bd200ac6f7011a0954077400f801a001402180490622003c1938b3900ba0c2a007c46f0866253a006c00f001a000c00280230132025c00a817302fa060404681f5000e116c1ac839c802b02640018005008601241888433064e2ce4003830a801f0034062800f049e191a007c0af01d1003612a80f6800b008c0f28479007e001404780ef01d60bec17e8afd048a0a2c12782ff062e0c6c22a80bb0d2204441ca80c70016091c04c81d706e60414220810902d2014456c81270b8e178400784990019003e0e38a00800b00fc23c8409000a039c3f5816502ce11845de816902fa0d0414a808d00a2005408580030132025c349830f06e6075c0fa82ff15b2056c006c23503a9001620483ff00460794158800500061a4c1878189072a0f540638247016e08c405081fa800b00fc002816302f2005400680e904aa0ac4002816302e60234112803f02f20054028847916722eec0b4824508120ffc1f4802303ca022400782090192075c06d823d03ea02641b98203004a0be40228081048602ec1e2804103aa049c2e2866b0ea627c41e389f4808301b456c8127058e0d0c2e3863d0932125c249827705c603ec27986bf0c161af452b8807101225a421383ab0c6100960208347004900160748255048a0ac420483e9007e11e401181e500660344044815f008601240d882ff062e0c740c4830b011a0f5400780050196082411281f509fe087404c81d7047a01441b9806500d601b624c8131146901ae16c8ae10c0617fc24c81390bca18f40e18a09141a284c27d8a0e80cb0f140ea806505b22b6457085ff034a18f427a84f3093a05342e985d10b76170432f80c101f2045428986a880cb275454789ca807f11e40118001000e1a4c032868500ea03a401f806780ba057c02140238046103c072806581d6019c17e402380460e241c1806d00fa0114035810d01760d54032823880eb043c5b5406b80460e241c1806d00fa011402180e901d610c40af806a80db008c1c1838906c601d40368095008a020405d8405066203bc07580bd08aa02d60af84ce812b01b403a800300460e241c6804102de02541c98181064e0d2c05a4095871e0e0c0f280e901d609c4202811d02e6082404a858c82df05bc0af80e882df0d042348181064d01b603a800300da008c1c18389062202ec20283310cc60dc423e80f1025101d6036807500aa04a60f7812a821302bc08486eb012d01d6011838d00da01d40568075071e0e34246812901e204f628189d282530e3c03a838d091a0e0c1c480bb06220034085809703ae01440b4837315b20bfc022805f08fe06fc1b480ef02be132a085c0c5015e03a413880b382e605ba03ac00d0706060402481cb080a042c075406d802a0014036807503160aa4220406d800a0054011838307120e3405680bb02f20c42011c1e5027a04a40368099074202cc11b8af509b610fc04e823b088a0f040ca818102e602ac011808c827b02740bc8a9b0ebe07dc04580f5009204f41fe83ca83cb095c34780e9089620040b3817302fa01941a0829503ca0232126c01f0cba04aa123c09d072e025a120c0af0086065402d8441155a0aa42bd423980ce132a11acad913b21b144ee423388de119c10fc4150a61005e07780e908961054237842d085e026402280af002e253a094c09d013208ec09480e1157209bc2f74195802e010a061c16302ca093c0ca40b181620732036c0e1013a0264152826f0842030c036421d8522087c11a8231012d0866018861483fb05e431541ef805e040a0f6c031025507a6017812a83cf00b436c8102815307b405441d58a3e279a0c3c18709061a5c2478616830f120c34b80cf13f500e624180390651053e013810280db03bc03680e882632a3c500412b8aca277a08bc2a1170600540f7812b02ee08741e84075890a2ad40c381e70261004627481170206005403a81e906a22b340ea82a100220fdc146814e83d3045c0818219054101d600a81e900e904f6245808b171e17c415b80d303f904ee5658050802304ec1f78011027a0fda117c9e1175e279a0f3c48503cd))) (q (q (ReplayFast.packedGroup 6 0x3ba022c0050032010e0238098807f0064002803f03aa0374207809912fa0e0433a403f8032000c002891f001a27940de8035078e0df433786650c0218d416087a1008600fa014c2210f41007600c8005037a00d400686e901722602001c019008a000c07e8005003a103c014401d800603f4022801900520bec0028045012a003457e832b0ada024423780a30039000e00c8045000a000400680030051007611f80590175000e0018001012a007410b4045808a006404c404582e2001201cc1d3086e121c0404005800a00640e8401d88ca11a42048b46801b001400c801d13c2001400c801d001a001400c801d167e1b64081827307b900762b3801d003206f401a8187007211f422e809901220b4404383b308de11d4378843f07d20db416183df010a2ea42b9804505f213140b38b8704be051c0ba404585fe12d416c81650bfa091433585488073006423f84e10131007600c8187027900160028019803211e4108401980d20362002c0050072095c00c801d0576026454c86d9008a128c24681230b2a00a2022c6d90206001404c81d3006a00e412b801900ea01144be89e507ea01c406b817f11120754346846b123d01162488536807300142a684e301310076002806b00320d7c00e81e70072095c2de403985da09340e9854d02ca059c23e81ad00720634005808080730a941568275012e07340588222803b0074031801d0db2040c24a80391532057201cc25b005100760e9835f16920c5c17d86d901e6121c00dc25b061e0114089801b0595006600280991532131c032400583d600e40718005003200e400e848b0bda018a00ec005003200e409e89e5003a01944be85ed0ce9001601c82ff05f2051409e8bb9176e017c00285ec80bf1984248803f91120c1c4f2400585f600e417c803f0009006601c801900ce04f200cc6d90206017c01c85ed0af2023403281d50032060c29640678db2040c24585ed00bf1244013888c8073017c36c8103004e00e400585cd02b100e60e08075013601d409e86d90206009c01c405f8db2040c04e849100cd001615f808d0af2122c0bc8065006a00640ea813d000a023c248854113ee01f4490403f85ea000c02f4039807e00e409080d90b9900e609080d90db2040c01c8317059a121c0ea802d092227dc4bf8479001606ba01fc6d90242036401f888908f2002c01c8317006a247c4f282cd033e121c0ea403f8242036401f409d805a25f204dc09d0136247a04ec49104c2248204dc3790b3609a44e64099819e1aba024c049111102561898201071a100c04c82f10ad2046c17c4083809e020a00cc00b0031023e02a85588117022c069408d89560192037c5a901b100e601c806e81032a4c18b8249083900d601a89ea80ff076c23881ee80fb2d5418a4037806e09aa03dc6970d4d01de4db805513c101d636c805080e3035c139406d83ce07b2035c6d900d6276c263833e80d712544e94069841e019423f80ff01a9019603280690012045c032802d004e16a443e4069892201a4032800902d6045a034c5a900cb0154032806783ce25fa032c055092200fe01f897c803300640bc80a90355018e36c8158809300ac4ef86d902ad008e011805b13cd008e01089d305da012448f837903da25f401189eb1592186403180f5134d018e0ef89e280c3002c02ec03112f9016e59f861a8093002c02d897c8043120c1918021134e01744f0806f009204aa02ec4830d2e186a024c05d009225f4005802302aa0fc44f5405d8646120c312835d030212f202dc033005a167c46e404986be01bc0f64041808204ac274803108be25f2020c0410087269c00c8179177a047c0d485ec8083010c020897c8087002c2078af1037a0f8448f808f01ba0bfc4f589d313ca07541be8b570f41010601889df007f00b436c88dc80472cf40278158803b008c444830709460d7c05389eb007e247c0c789cd000a01dc02082fb07d208bc5b781f9038a0dcc04d850902b2007413640418576128c05389eb007e247c0c789cd000a05dc0208afd01de2eb40af8249033207c404e40418576008c251803f123e2224183835f07d20ffc1178b6f065607e40e2837308ea026c0ac8007017d00fe0118889060e0de401f82e516dd008e005891f0af2008c17f8179009100160b28163048a038c4f28149091207541bb856105e60a141f481dd05fa247c002888900d2053a01fc3790582180c2f28245004602243168257139a071c0e4800f0a2e269c5da89e880470d7c0ea822f03060fa434789cc802f008c4e6801703dd008e01e821b13d5005e00a81fd134e1b4c01e816916a227aa00ac02b1111003e48f81d91399003624a89f28017008c002800d001e00541cc800b01d203ac12e8255082a11a401f800d001e007c00280d90251002e006800f003e001400b800b025100960178118802f003c00680050046104400b8255071611a4012803f9536122c2ba826503750096007800500460034208801707161154228824f014a00541cd81e501b20874012803f03f6090404b403f802a003402482c9001e0e6c0118005002e093c0f282b30882082411e852909d611fa012c00f0046001420880b5002d005600681e50132027411d8015015e1b9412080ed15da05f407040158132027411d80e9049e0954323400f801a00140118001000e) (ReplayFast.packedGroup 6 0x5a407783e90b4206cc13d400b80020e7c00580050872002400084c70285002e00080090a1e1b64009800b0296284c26389968017002c00782bf0002015403a84970012003400b86dd132a18ec5318437100229940b481b6802f000400481430002124c2638990802704dc2db400f801e1b34000400f801e000400486d90d92125c09b8215098e0832006c0091402000400682ed036a04b2006ca01000228cc006812c8013004c00080150016002424989308013000400a849303c200240ec84710022002400b80150002124c24b82690d8e188c32a85af0032083400e8021149a157c0ce855680430084013870f04f5008638788aa803b004400481d90002124c24b837b02da163c268809309e613d41f5803b0a86196420f85bf006d006600481d900221b1c2d782690caa180c31180170002124c24b8033004200641bd816d09a2024c27984a509e9006624980150032064400e822c8043002400882690c06188c00b8001092600540cf8019149900763878a4e8033124c00a862702b607fc52e401780160004004812503b211c40124009802a00042498107002e002438780070002015400a81070016124c00b8009157a26fc03b8019136a0fc448e8051038226f42f3837b0ac62a3a00cc00100aa01d200bc0070002015400a800b123a014403b80170c9226d200bc007002a01dc000805500162474028802b11020fe431589bf030217644dd401589320002005c00b002704dc000400b80261b64000849309320464013802d0015004e00084930932293401580310017229c00584e68023001c36b8000801f00ac002400d8db2239c2638590801301e44dc40078002126400380090022003c00686d90009004600888e2801f00240008499092e11f42748152801b0bb40008009092612640978a0a8013001c00084930932015409b89b9023203c419d862b16d60f240b48245006200ac3f285db114e07640058124800f00bc0168005000203c40008493093211744c8400587920002001c59d062e2d24549832106720d32000c001000601bc00482d501aa03640cd822904f209f45988167054e065c2298ba108d21352000c003025607bc00e80170032004c00684ed001e0004001812b000a268c0278b6b034200d4003824507e2251c1d6864500ae2a2c4d7860d0ae60814295852507b60f641de4005802e0064009800f000604ac003804f16d618ac01a824502d213e4002802b002e078c00a400581a20eb459986230bca1f640158004803b00342448017000604ac015802f020617b4315817b0106037a00cc00d09ba117c00bc003003100360068013801e00040dc400d801a004c001812b002e08640fe8324802f01b44ba400d800604ac015801303aa003c001812b002e003443f8021110e0074245888f092a22440118abd0069008e1bd83f10ac20fb42ae81d7080e2212010c37b000604ac30982270c8218ac027816902f600d4144888e801b005c00980030256008400681790c5607ba006c003025601444d2862b009e003401e80348043075400b837b0112004c001812b003a008402889ab16d6013c1228417006900860458160803b038c029887e802f034400780058922001449040159222002c4374013800604ac007802f0206075401885db092207cc5b58257139d003e000800302562784007801d123e005c4e98487004200d4036897d002610dc4f489cd0046269c2f6801480470fc413486230ce22ccc28b85150cae1dcc2a44021802e274c326800e802f007448f800f00022784001812b002e016c4f24017860200c400b897c803b000c095805d00160122007c0030256005400089e1000604ac00789d303da25f4005891f002e0c0401189e4801f00044f081d5000604ac01089e502a2269c00789cd03a600d41f8862900c2247a007c1d502a200744d34001800604ac0f780010052269c001812b005600c4444897d0082002c4e6800f08e100a63158001000604ac0bc8014801b000c0958301001a21fc0bd8140801b05e40c089aa800b2234005897e800300142488003025602644e784e108fe00340ea85670d8212b40178103034e18ac0d0847104e2084c0eb81d9070e248435b8001000e0e8457a85090722027a006c491000a273c001812b0052040c31581f3095a05e40064029800607a200ec00300fe04aa002c4e9000a1244001812b013211fc22f897f0056223408f813f091a0604315802d02010016001800509d2117c00cc06d0bb50036015888c800b124404c8005139e08ac0ea8003025601fc256400589c22a9a001c019000a010c00c803f0a0600fc248800500320114207804b00b20014022840f008e13a423f80650db201440018019037a00d40068981122e00a400e40598032079a023c03f092200644e78005008a103c01f84910032011c025c1d509b611fc04c897f06760e041034047807e124400180191242001401f8491003206f401a800d008e15844fb404783ba0df40028045081e00fc00c81bd006a0a140398245049619540b28b6b00f6165c0b480650275011601f84950006006400281bd006a003421582fb01ba021c17f81d513fe2744491856106fa077409a403f8006006400281bd006a00344f2891f008a274c023803f07d210ac06e89cd00960752023c019000a06f401a824506ae2734125897d081e)) (q (ReplayFast.packedGroup 2 0x82a007c00d0002124c008800b009a07fc3148a5c801b00040e981ce800f002c02984830006001454c81330001000e005800d0db2000c12d82cc8007000436c81370232002c006816b000e0bec000801f03a600e400d8002801b000436c813702320034005831702d5003600583170db2004412b84371002) (ReplayFast.packedGroup 1 0x5400480010286000402a800300a201d44da8b6b04ae10e2001c0010016007c092800d000e000c0088001000a0fc400784e308be)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17557 : (runProg 6 (evenMask 217) (s17557,get4 s17557 0) p17557).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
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
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6161 := (m.poolC false [6, 58] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [15] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h67 h78 h85 h99 h116 h119
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s17557 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R Z6574 u99 99),(R u67 (R u65 Z115 65) 67),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1358,(R Z7688 u99 99),Z1358,Z1358⟩,Z2331,Z3639⟩,⟨⟨Z392,(R Z6950 u99 99),Z392,Z392⟩,(R u32 Z1578 32),(R u113 Z2553 113),Z3880⟩,⟨⟨Z737,(R Z7152 u116 116),Z737,Z737⟩,Z1930,Z2988,(R Z5148 u78 78)⟩,⟨⟨(R u85 Z1131 85),Z7418,(R u85 Z1131 85),(R u85 Z1131 85)⟩,Z2165,(R u119 Z3255 119),Z6050⟩⟩,⟨⟨⟨Z186,(R Z6742 u116 116),Z186,Z186⟩,⟨Z1409,(R Z7718 u116 116),Z1409,Z1409⟩,(R u48 Z2351 48),Z3704⟩,⟨⟨Z512,(R Z6995 u116 116),Z512,Z512⟩,(R u32 Z1631 32),Z2648,Z4859⟩,⟨⟨Z883,(R Z7221 u116 116),Z883,Z883⟩,Z1966,Z3044,Z5253⟩,⟨⟨(R u119 (R u85 Z1190 85) 119),(R Z7477 u116 116),(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,Z2185,Z3351,Z6132⟩⟩,⟨⟨⟨Z289,Z6832,Z289,Z289⟩,⟨(R u96 Z1457 96),Z7745,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2408 48),Z3816⟩,⟨⟨Z591,Z7050,Z591,Z591⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R u119 Z2822 119),(R Z5057 u78 78)⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z7281 u116 116),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R u48 Z2039 48),Z3109,Z5306⟩,⟨⟨Z1254,(R Z7540 u116 116),Z1254,Z1254⟩,(R Z2240 u99 99),Z3456,Z6262⟩⟩,⟨⟨⟨Z334,Z6888,Z334,Z334⟩,⟨(R u32 Z1520 32),(R (R Z7786 u99 99) u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2462 48),Z3863⟩,⟨⟨(R u5 Z633 5),(R Z7101 u116 116),(R u5 Z633 5),(R u5 Z633 5)⟩,Z1834,(R u113 Z2933 113),(R Z5078 u78 78)⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z7359,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3163,Z5774⟩,⟨⟨Z1333,(R Z7598 u99 99),Z1333,Z1333⟩,(R u112 Z2281 112),Z3559,(R Z6414 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R Z6591 u99 99),(R u67 (R u65 Z126 65) 67),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1376,(R Z7698 u99 99),Z1376,Z1376⟩,Z2336,Z3651⟩,⟨⟨Z459,(R Z6962 u99 99),Z459,Z459⟩,(R u96 Z1600 96),(R u113 Z2557 113),Z3886⟩,⟨⟨Z762,(R Z7161 u116 116),Z762,Z762⟩,Z1948,Z2995,(R Z5183 u78 78)⟩,⟨⟨Z1139,(R Z7444 u99 99),Z1139,Z1139⟩,Z2169,(R u48 (R u32 Z3283 32) 48),Z6070⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),(R Z6755 u99 99),(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R u32 Z1425 32),Z7724,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2363 48),Z3724⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R Z7004 u99 99),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,(R u96 Z1645 96),Z2773,(R Z4909 u78 78)⟩,⟨⟨Z920,Z7246,Z920,Z920⟩,Z1972,(R Z3050 u115 115),Z5264⟩,⟨⟨(R u32 Z1218 32),(R Z7495 u116 116),(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2189,Z3397,(R Z6146 u116 116)⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z6838,(R (R (R Z298 u66 66) u69 69) u78 78),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,⟨Z1482,(R Z7757 u116 116),Z1482,Z1482⟩,(R u112 Z2430 112),Z3831⟩,⟨⟨Z605,Z7065,Z605,Z605⟩,Z1755,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z5061 u78 78)⟩,⟨⟨Z999,(R Z7314 u116 116),Z999,Z999⟩,(R u48 Z2050 48),(R (R Z3131 u53 53) u57 57),Z5464⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7555 u116 116),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u48 Z2247 48),Z3495,Z6294⟩⟩,⟨⟨⟨(R u67 Z345 67),Z6898,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨(R u32 Z1531 32),(R Z7796 u99 99),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2474 112),Z3868⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u78 78),(R Z7131 u116 116),(R (R (R Z665 u69 69) u73 73) u78 78),(R (R (R Z665 u69 69) u73 73) u78 78)⟩,(R (R Z1869 u99 99) u116 116),(R u113 Z2939 113),(R Z5104 u78 78)⟩,⟨⟨Z1095,(R Z7367 u99 99),Z1095,Z1095⟩,Z2115,Z3182,Z5958⟩,⟨⟨Z1338,(R Z7603 u99 99),Z1338,Z1338⟩,Z2295,Z3613,(R Z6426 u116 116)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6670 u116 116),Z158,Z158⟩,⟨Z1390,(R Z7703 u99 99),Z1390,Z1390⟩,Z2340,Z3668⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z6969,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,(R u96 Z1604 96),(R u51 (R u49 Z2578 49) 51),(R Z4758 u78 78)⟩,⟨⟨Z775,Z7175,Z775,Z775⟩,Z1954,(R u51 Z3004 51),Z5198⟩,⟨⟨(R u85 Z1175 85),(R (R Z7455 u99 99) u116 116),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2176,(R u112 (R u96 Z3309 96) 112),Z6090⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z6776,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u96 Z1440 96),Z7732,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2377 112),Z3759⟩,⟨⟨(R u67 Z546 67),Z7013,(R u67 Z546 67),(R u67 Z546 67)⟩,(R u96 Z1650 96),Z2777,Z4926⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R (R Z7259 u99 99) u116 116),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,(R Z2001 u55 55),Z3078,Z5272⟩,⟨⟨(R u96 Z1235 96),(R Z7513 u99 99),(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2212,Z3420,Z6182⟩⟩,⟨⟨⟨(R u5 Z303 5),(R Z6857 u116 116),(R u5 Z303 5),(R u5 Z303 5)⟩,⟨(R u85 Z1501 85),(R Z7775 u99 99),(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u112 Z2434 112),Z3847⟩,⟨⟨Z618,(R Z7073 u99 99),Z618,Z618⟩,(R (R Z1763 u66 66) u97 97),(R Z2864 u55 55),(R Z5066 u78 78)⟩,⟨⟨Z1017,Z7345,Z1017,Z1017⟩,(R u112 Z2065 112),Z3143,Z5658⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z7586,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,(R u48 Z2260 48),Z3512,Z6318⟩⟩,⟨⟨⟨Z374,Z6921,Z374,Z374⟩,⟨(R u96 Z1547 96),(R Z7805 u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2478 112),Z3872⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R Z7138 u99 99),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,(R u5 Z1880 5),Z2965,(R Z5133 u78 78)⟩,⟨⟨(R u85 Z1122 85),(R Z7383 u116 116),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R (R Z2135 u73 73) u97 97),Z3210,(R Z5994 u99 99)⟩,⟨⟨Z1347,Z7613,Z1347,Z1347⟩,Z2312,Z3617,Z6446⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z6728,(R u67 Z173 67),(R u67 Z173 67)⟩,⟨Z1401,Z7707,Z1401,Z1401⟩,Z2344,Z3697⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u78 78),Z6987,(R (R (R Z507 u66 66) u73 73) u78 78),(R (R (R Z507 u66 66) u73 73) u78 78)⟩,(R u96 Z1608 96),(R u51 (R u49 Z2591 49) 51),Z4779⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7193 u99 99),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1958,Z3026,Z5229⟩,⟨⟨(R u85 Z1185 85),(R Z7462 u116 116),(R u85 Z1185 85),(R u85 Z1185 85)⟩,Z2180,Z3333,Z6114⟩⟩,⟨⟨⟨Z261,(R Z6812 u116 116),Z261,Z261⟩,⟨(R u96 Z1450 96),(R Z7736 u99 99),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2402 48),Z3763⟩,⟨⟨Z565,(R Z7024 u116 116),Z565,Z565⟩,(R u96 Z1658 96),(R Z2783 u117 117),Z5007⟩,⟨⟨(R u51 Z945 51),Z7269,(R u51 Z945 51),(R u51 Z945 51)⟩,Z2018,(R Z3103 u116 116),Z5298⟩,⟨⟨(R u96 Z1242 96),(R (R Z7533 u99 99) u116 116),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2228,Z3434,Z6242⟩⟩,⟨⟨⟨(R u5 Z316 5),(R Z6869 u116 116),(R u5 Z316 5),(R u5 Z316 5)⟩,⟨(R u85 Z1510 85),(R Z7781 u99 99),(R u85 Z1510 85),(R u85 Z1510 85)⟩,(R u48 Z2456 48),Z3859⟩,⟨⟨(R u5 Z626 5),Z7093,(R u5 Z626 5),(R u5 Z626 5)⟩,Z1818,(R u113 Z2924 113),(R Z5070 u78 78)⟩,⟨⟨(R Z1037 u116 116),Z7350,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R u112 Z2073 112),(R Z3155 u117 117),Z5743⟩,⟨⟨Z1315,Z7592,Z1315,Z1315⟩,(R u112 Z2274 112),Z3533,(R Z6366 u99 99)⟩⟩,⟨⟨⟨Z380,Z6933,Z380,Z380⟩,⟨(R u32 Z1573 32),(R Z7821 u116 116),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u112 Z2485 112),Z3876⟩,⟨⟨Z695,(R Z7143 u99 99),Z695,Z695⟩,(R (R (R Z1920 u69 69) u97 97) u117 117),Z2979,(R Z5144 u78 78)⟩,⟨⟨(R u85 Z1127 85),Z7409,(R u85 Z1127 85),(R u85 Z1127 85)⟩,Z2145,(R Z3235 u55 55),Z6034⟩,⟨⟨Z1353,(R Z7620 u116 116),Z1353,Z1353⟩,Z2319,Z3632,Z6542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R (R Z6578 u99 99) u116 116),(R u67 (R u65 Z116 65) 67),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1359,(R Z7691 u116 116),Z1359,Z1359⟩,Z2332,Z3641⟩,⟨⟨Z403,(R Z6953 u116 116),Z403,Z403⟩,(R u32 Z1580 32),(R u113 Z2554 113),Z3881⟩,⟨⟨Z738,Z7155,Z738,Z738⟩,Z1931,Z2989,(R Z5160 u78 78)⟩,⟨⟨Z1133,Z7421,Z1133,Z1133⟩,Z2166,Z3260,Z6058⟩⟩,⟨⟨⟨Z187,Z6745,Z187,Z187⟩,⟨Z1411,(R Z7720 u116 116),Z1411,Z1411⟩,(R u48 Z2360 48),Z3706⟩,⟨⟨Z518,Z6998,Z518,Z518⟩,(R u32 Z1642 32),Z2734,Z4889⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z7225,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z1969,(R Z3046 u115 115),Z5260⟩,⟨⟨(R u32 Z1209 32),Z7490,(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2186,Z3357,(R Z6134 u99 99)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u78 78),Z6834,(R (R (R Z294 u66 66) u69 69) u78 78),(R (R (R Z294 u66 66) u69 69) u78 78)⟩,⟨(R u96 Z1458 96),Z7751,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2411 48),Z3823⟩,⟨⟨Z593,(R Z7059 u99 99),Z593,Z593⟩,Z1749,(R u119 Z2823 119),(R Z5058 u78 78)⟩,⟨⟨Z989,(R Z7298 u99 99),Z989,Z989⟩,(R u48 Z2041 48),Z3115,Z5345⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R Z7546 u116 116),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R Z2241 u99 99),Z3488,Z6274⟩⟩,⟨⟨⟨Z335,(R Z6892 u99 99),Z335,Z335⟩,⟨(R u32 Z1521 32),(R Z7789 u99 99),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2471 48),Z3864⟩,⟨⟨Z634,(R Z7119 u99 99),Z634,Z634⟩,Z1843,(R u113 Z2934 113),(R Z5083 u78 78)⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R Z7362 u99 99),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3165,Z5879⟩,⟨⟨Z1335,(R (R Z7599 u99 99) u116 116),Z1335,Z1335⟩,(R u112 Z2286 112),Z3560,(R Z6416 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R Z6630 u116 116),(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1380,(R (R Z7699 u99 99) u116 116),Z1380,Z1380⟩,Z2337,Z3654⟩,⟨⟨Z471,Z6964,Z471,Z471⟩,(R u96 Z1601 96),(R u113 Z2558 113),Z4745⟩,⟨⟨Z763,(R Z7162 u116 116),Z763,Z763⟩,Z1950,Z2996,(R Z5184 u78 78)⟩,⟨⟨Z1140,Z7451,Z1140,Z1140⟩,Z2170,(R u48 (R u32 Z3284 32) 48),Z6074⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),(R Z6758 u116 116),(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u32 Z1426 32),Z7725,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2364 48),Z3735⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R Z7006 u99 99),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R u96 Z1646 96),Z2774,(R Z4910 u78 78)⟩,⟨⟨Z922,(R Z7248 u99 99),Z922,Z922⟩,Z1976,(R Z3051 u115 115),Z5265⟩,⟨⟨(R u32 Z1221 32),Z7496,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2202,Z3399,Z6161⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u78 78),Z6845,(R (R Z299 u66 66) u78 78),(R (R Z299 u66 66) u78 78)⟩,⟨Z1485,(R Z7769 u99 99),Z1485,Z1485⟩,(R u112 Z2431 112),Z3832⟩,⟨⟨Z606,Z7066,Z606,Z606⟩,(R (R Z1760 u66 66) u97 97),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z5062 u78 78)⟩,⟨⟨Z1005,(R Z7323 u99 99),Z1005,Z1005⟩,(R u112 Z2058 112),Z3132,Z5537⟩,⟨⟨Z1281,Z7578,Z1281,Z1281⟩,(R u48 Z2249 48),Z3496,Z6298⟩⟩,⟨⟨⟨(R Z350 u69 69),Z6899,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1533 32),(R Z7797 u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2475 112),Z3869⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u78 78),Z7134,(R (R (R Z666 u69 69) u73 73) u78 78),(R (R (R Z666 u69 69) u73 73) u78 78)⟩,(R Z1870 u116 116),Z2942,(R Z5122 u78 78)⟩,⟨⟨Z1114,(R Z7371 u116 116),Z1114,Z1114⟩,(R (R Z2131 u73 73) u97 97),Z3206,Z5970⟩,⟨⟨Z1340,(R Z7604 u99 99),Z1340,Z1340⟩,Z2301,Z3614,(R Z6428 u116 116)⟩⟩⟩,⟨⟨⟨⟨Z159,Z6686,Z159,Z159⟩,⟨Z1395,(R Z7704 u99 99),Z1395,Z1395⟩,Z2341,Z3675⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z6983 u99 99),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,(R u96 Z1605 96),(R u51 (R u49 Z2579 49) 51),(R Z4763 u78 78)⟩,⟨⟨Z777,Z7177,Z777,Z777⟩,Z1955,(R u51 Z3008 51),Z5203⟩,⟨⟨(R u85 Z1177 85),(R Z7458 u99 99),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2177,(R u112 (R u96 Z3310 96) 112),Z6098⟩⟩,⟨⟨⟨Z247,(R Z6784 u99 99),Z247,Z247⟩,⟨(R u96 Z1444 96),(R Z7733 u99 99),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2385 112),Z3760⟩,⟨⟨(R u67 Z547 67),(R Z7016 u116 116),(R u67 Z547 67),(R u67 Z547 67)⟩,(R u96 Z1652 96),Z2778,Z4932⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z7262 u99 99),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,(R u119 Z2006 119),Z3082,Z5280⟩,⟨⟨(R u96 Z1236 96),(R Z7525 u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2218,Z3424,Z6184⟩⟩,⟨⟨⟨(R u5 Z304 5),Z6860,(R u5 Z304 5),(R u5 Z304 5)⟩,⟨(R u85 Z1503 85),(R (R Z7776 u99 99) u116 116),(R u85 Z1503 85),(R u85 Z1503 85)⟩,(R u112 Z2435 112),Z3848⟩,⟨⟨(R u5 Z620 5),(R Z7076 u116 116),(R u5 Z620 5),(R u5 Z620 5)⟩,(R u51 Z1771 51),(R Z2865 u55 55),(R Z5067 u78 78)⟩,⟨⟨Z1027,Z7346,Z1027,Z1027⟩,(R u112 Z2067 112),Z3144,Z5720⟩,⟨⟨(R (R Z1305 u73 73) u81 81),(R Z7588 u99 99),(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,(R u48 Z2261 48),Z3514,Z6322⟩⟩,⟨⟨⟨Z377,(R Z6926 u116 116),Z377,Z377⟩,⟨(R u96 Z1549 96),(R Z7806 u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2480 112),Z3873⟩,⟨⟨Z676,(R (R Z7139 u99 99) u116 116),Z676,Z676⟩,(R (R Z1892 u33 33) u53 53),(R (R Z2970 u50 50) u57 57),(R Z5140 u78 78)⟩,⟨⟨(R u85 Z1124 85),(R Z7385 u116 116),(R u85 Z1124 85),(R u85 Z1124 85)⟩,Z2136,Z3211,Z6002⟩,⟨⟨Z1348,Z7616,Z1348,Z1348⟩,Z2313,Z3618,Z6506⟩⟩⟩,⟨⟨⟨⟨(R u67 Z174 67),Z6732,(R u67 Z174 67),(R u67 Z174 67)⟩,⟨Z1402,Z7709,Z1402,Z1402⟩,Z2345,Z3699⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z6989,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,(R u32 Z1627 32),(R u51 Z2633 51),Z4803⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7196 u116 116),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1959,Z3031,Z5230⟩,⟨⟨(R u119 (R u85 Z1187 85) 119),(R Z7468 u116 116),(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,Z2182,Z3335,Z6118⟩⟩,⟨⟨⟨Z262,Z6829,Z262,Z262⟩,⟨(R u96 Z1451 96),(R Z7738 u99 99),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2403 48),Z3764⟩,⟨⟨Z567,(R Z7025 u116 116),Z567,Z567⟩,Z1712,(R Z2784 u117 117),Z5042⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z7270,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,(R u119 Z2019 119),(R Z3104 u116 116),Z5303⟩,⟨⟨(R u96 Z1244 96),(R Z7534 u99 99),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2231,Z3437,Z6250⟩⟩,⟨⟨⟨(R u67 Z331 67),(R Z6871 u116 116),(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1511,(R (R Z7782 u99 99) u116 116),Z1511,Z1511⟩,(R u48 Z2457 48),Z3860⟩,⟨⟨(R u5 Z627 5),Z7097,(R u5 Z627 5),(R u5 Z627 5)⟩,Z1821,(R u113 Z2927 113),(R Z5071 u78 78)⟩,⟨⟨(R Z1040 u116 116),Z7351,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u112 Z2074 112),(R Z3156 u117 117),Z5744⟩,⟨⟨Z1316,Z7595,Z1316,Z1316⟩,(R u112 Z2275 112),Z3534,Z6374⟩⟩,⟨⟨⟨Z382,(R Z6937 u99 99),Z382,Z382⟩,⟨(R u32 Z1574 32),(R Z7834 u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2487 112),Z3877⟩,⟨⟨Z697,(R Z7144 u99 99),Z697,Z697⟩,(R (R (R Z1922 u69 69) u97 97) u117 117),Z2984,(R Z5145 u78 78)⟩,⟨⟨(R u85 Z1128 85),Z7413,(R u85 Z1128 85),(R u85 Z1128 85)⟩,Z2146,(R Z3236 u55 55),Z6038⟩,⟨⟨Z1355,(R Z7621 u116 116),Z1355,Z1355⟩,Z2326,Z3633,(R Z6569 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R (R Z6580 u99 99) u116 116),(R u67 (R u65 Z117 65) 67),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1360,Z7695,Z1360,Z1360⟩,Z2334,Z3644⟩,⟨⟨Z404,Z6960,Z404,Z404⟩,(R u32 Z1582 32),(R u113 Z2555 113),Z3882⟩,⟨⟨Z739,(R Z7158 u116 116),Z739,Z739⟩,Z1934,Z2990,(R Z5173 u78 78)⟩,⟨⟨Z1134,(R Z7435 u99 99),Z1134,Z1134⟩,Z2167,(R u48 (R u32 Z3274 32) 48),Z6062⟩⟩,⟨⟨⟨(R Z193 u66 66),Z6746,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1413,(R Z7721 u116 116),Z1413,Z1413⟩,(R u48 Z2361 48),Z3716⟩,⟨⟨Z522,(R Z7002 u99 99),Z522,Z522⟩,(R u96 Z1643 96),Z2749,Z4892⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z7239 u99 99),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z1970,(R Z3047 u115 115),Z5262⟩,⟨⟨(R u32 Z1212 32),Z7491,(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2187,Z3394,Z6138⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z6836,(R (R (R Z295 u66 66) u69 69) u78 78),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,⟨Z1466,(R Z7754 u116 116),Z1466,Z1466⟩,(R u112 Z2428 112),Z3829⟩,⟨⟨Z594,(R Z7062 u116 116),Z594,Z594⟩,Z1750,(R u119 Z2833 119),(R Z5059 u78 78)⟩,⟨⟨Z992,(R Z7301 u116 116),Z992,Z992⟩,(R u48 Z2045 48),Z3121,Z5368⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z7552 u116 116),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2242,Z3491,Z6282⟩⟩,⟨⟨⟨(R u67 Z343 67),Z6893,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨(R u32 Z1522 32),(R Z7794 u99 99),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2472 112),Z3865⟩,⟨⟨(R u5 Z638 5),(R Z7122 u116 116),(R u5 Z638 5),(R u5 Z638 5)⟩,(R (R Z1865 u99 99) u116 116),(R u113 Z2936 113),(R Z5086 u78 78)⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R Z7363 u99 99),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3167,Z5887⟩,⟨⟨Z1336,(R Z7600 u99 99),Z1336,Z1336⟩,(R u112 Z2287 112),Z3561,Z6418⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u99 99),(R Z6654 u116 116),(R (R u67 Z139 67) u99 99),(R (R u67 Z139 67) u99 99)⟩,⟨Z1388,(R Z7700 u99 99),Z1388,Z1388⟩,Z2338,Z3656⟩,⟨⟨Z472,(R Z6965 u116 116),Z472,Z472⟩,(R u96 Z1602 96),(R Z2574 u116 116),(R Z4751 u78 78)⟩,⟨⟨Z765,Z7170,Z765,Z765⟩,Z1951,Z2998,(R Z5185 u78 78)⟩,⟨⟨Z1147,(R Z7453 u99 99),Z1147,Z1147⟩,Z2171,(R u112 (R u96 Z3300 96) 112),Z6076⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z6761,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u32 Z1430 32),Z7730,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2375 112),Z3756⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z7007 u99 99),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R u96 Z1648 96),Z2775,(R Z4915 u78 78)⟩,⟨⟨Z927,(R Z7257 u99 99),Z927,Z927⟩,Z1977,Z3075,Z5266⟩,⟨⟨(R u96 Z1229 96),Z7498,(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2204,Z3417,Z6162⟩⟩,⟨⟨⟨Z300,(R (R Z6850 u99 99) u116 116),Z300,Z300⟩,⟨(R u85 Z1497 85),(R (R Z7770 u99 99) u116 116),(R u85 Z1497 85),(R u85 Z1497 85)⟩,(R u112 Z2432 112),Z3842⟩,⟨⟨Z607,Z7068,Z607,Z607⟩,(R (R Z1761 u66 66) u97 97),(R u119 (R Z2838 u115 115) 119),(R Z5064 u78 78)⟩,⟨⟨Z1014,(R Z7326 u116 116),Z1014,Z1014⟩,(R u112 Z2061 112),Z3135,Z5603⟩,⟨⟨(R (R Z1301 u73 73) u81 81),(R Z7579 u99 99),(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,(R u48 Z2255 48),Z3498,Z6310⟩⟩,⟨⟨⟨Z354,(R Z6908 u99 99),Z354,Z354⟩,⟨(R u32 Z1535 32),Z7800,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2476 112),Z3870⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z7135,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,Z1871,Z2946,(R Z5125 u78 78)⟩,⟨⟨(R Z1119 u21 21),Z7374,(R Z1119 u21 21),(R Z1119 u21 21)⟩,(R (R Z2133 u73 73) u97 97),Z3207,Z5978⟩,⟨⟨Z1341,(R Z7606 u116 116),Z1341,Z1341⟩,Z2305,Z3615,Z6430⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z6720,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1397,Z7705,Z1397,Z1397⟩,Z2342,Z3677⟩,⟨⟨Z501,Z6985,Z501,Z501⟩,(R u96 Z1606 96),(R u51 (R u49 Z2589 49) 51),Z4773⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7179 u99 99),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1956,(R u51 Z3016 51),Z5211⟩,⟨⟨(R u119 (R u85 Z1178 85) 119),(R Z7459 u99 99),(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,Z2178,Z3326,Z6106⟩⟩,⟨⟨⟨(R u5 Z249 5),(R Z6787 u116 116),(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u96 Z1445 96),(R Z7734 u99 99),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2386 112),Z3761⟩,⟨⟨(R u67 Z556 67),Z7019,(R u67 Z556 67),(R u67 Z556 67)⟩,(R u96 Z1653 96),Z2779,Z4939⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z7263 u99 99),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,Z2007,Z3088,Z5287⟩,⟨⟨(R u96 Z1238 96),(R Z7531 u99 99),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2219,Z3428,Z6206⟩⟩,⟨⟨⟨Z309,(R Z6863 u116 116),Z309,Z309⟩,⟨(R u85 Z1506 85),(R Z7777 u99 99),(R u85 Z1506 85),(R u85 Z1506 85)⟩,(R u112 Z2436 112),Z3849⟩,⟨⟨Z621,(R Z7086 u99 99),Z621,Z621⟩,(R u51 Z1773 51),(R Z2892 u116 116),(R Z5068 u78 78)⟩,⟨⟨Z1029,(R Z7347 u116 116),Z1029,Z1029⟩,(R u112 Z2070 112),Z3147,Z5733⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z7590,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,(R u112 Z2269 112),Z3528,(R Z6326 u116 116)⟩⟩,⟨⟨⟨Z378,Z6929,Z378,Z378⟩,⟨(R u96 Z1556 96),(R Z7818 u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2481 112),Z3874⟩,⟨⟨Z678,(R Z7140 u99 99),Z678,Z678⟩,Z1899,(R (R Z2971 u50 50) u57 57),(R Z5142 u78 78)⟩,⟨⟨(R u85 Z1125 85),Z7398,(R u85 Z1125 85),(R u85 Z1125 85)⟩,Z2138,(R Z3233 u55 55),(R Z6006 u116 116)⟩,⟨⟨Z1349,Z7617,Z1349,Z1349⟩,Z2314,Z3619,(R Z6534 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u67 Z175 67),(R Z6739 u99 99),(R u67 Z175 67),(R u67 Z175 67)⟩,⟨Z1404,Z7710,Z1404,Z1404⟩,(R u48 Z2349 48),Z3701⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),Z6990,(R (R (R Z510 u66 66) u73 73) u78 78),(R (R (R Z510 u66 66) u73 73) u78 78)⟩,(R u32 Z1628 32),(R u51 Z2637 51),Z4816⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7206 u99 99),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1960,Z3032,Z5242⟩,⟨⟨(R u85 Z1188 85),(R Z7474 u116 116),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2183,Z3337,Z6126⟩⟩,⟨⟨⟨Z263,(R Z6830 u99 99),Z263,Z263⟩,⟨(R u96 Z1452 96),(R Z7739 u99 99),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2404 48),Z3813⟩,⟨⟨Z588,(R Z7044 u99 99),Z588,Z588⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z2785 u117 117),Z5044⟩,⟨⟨Z967,(R Z7278 u116 116),Z967,Z967⟩,(R Z2025 u99 99),Z3105,Z5304⟩,⟨⟨(R u96 Z1245 96),(R Z7536 u99 99),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R Z2237 u99 99),Z3439,Z6254⟩⟩,⟨⟨⟨(R u67 Z332 67),Z6886,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨(R u85 Z1512 85),(R (R Z7784 u99 99) u116 116),(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R u48 Z2458 48),Z3861⟩,⟨⟨Z628,(R Z7098 u99 99),Z628,Z628⟩,Z1822,(R u113 Z2928 113),(R Z5072 u78 78)⟩,⟨⟨(R Z1041 u116 116),Z7352,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u112 Z2076 112),(R Z3157 u117 117),Z5745⟩,⟨⟨Z1317,Z7596,Z1317,Z1317⟩,(R u112 Z2279 112),Z3553,(R Z6378 u116 116)⟩⟩,⟨⟨⟨Z383,(R Z6940 u116 116),Z383,Z383⟩,(R u32 Z1575 32),(R u113 Z2508 113),Z3878⟩,⟨⟨Z735,(R Z7146 u116 116),Z735,Z735⟩,(R (R (R Z1923 u69 69) u97 97) u117 117),Z2985,(R Z5146 u78 78)⟩,⟨⟨(R u85 Z1129 85),(R Z7414 u99 99),(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2156,(R u119 Z3248 119),Z6042⟩,⟨⟨Z1356,(R Z7622 u116 116),Z1356,Z1356⟩,Z2328,Z3635,(R Z6570 u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z6589 u99 99),(R u67 (R u65 Z125 65) 67),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1374,(R Z7697 u99 99),Z1374,Z1374⟩,Z2335,Z3649⟩,⟨⟨Z405,Z6961,Z405,Z405⟩,(R u96 Z1599 96),(R u113 Z2556 113),Z3885⟩,⟨⟨Z740,(R Z7160 u116 116),Z740,Z740⟩,Z1943,Z2994,(R Z5178 u78 78)⟩,⟨⟨Z1138,(R Z7438 u116 116),Z1138,Z1138⟩,Z2168,(R u48 (R u32 Z3280 32) 48),(R Z6066 u99 99)⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z6747,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R u32 Z1419 32),(R Z7722 u116 116),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2362 48),Z3719⟩,⟨⟨Z531,(R (R Z7003 u99 99) u116 116),Z531,Z531⟩,(R u96 Z1644 96),(R (R Z2759 u50 50) u53 53),(R Z4904 u78 78)⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z7245,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z1971,(R Z3049 u115 115),Z5263⟩,⟨⟨(R u32 Z1215 32),(R Z7492 u99 99),(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2188,Z3395,Z6142⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z6837,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1476,(R Z7756 u116 116),Z1476,Z1476⟩,(R u112 Z2429 112),Z3830⟩,⟨⟨Z595,Z7063,Z595,Z595⟩,Z1752,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z5060 u78 78)⟩,⟨⟨Z993,Z7307,Z993,Z993⟩,(R u48 Z2048 48),(R (R Z3130 u53 53) u57 57),Z5377⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7554 u116 116),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u48 Z2243 48),Z3493,Z6290⟩⟩,⟨⟨⟨(R u67 Z344 67),(R Z6895 u116 116),(R u67 Z344 67),(R u67 Z344 67)⟩,⟨(R u32 Z1523 32),(R Z7795 u99 99),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2473 112),Z3866⟩,⟨⟨Z660,(R Z7128 u99 99),Z660,Z660⟩,(R Z1866 u99 99),(R u113 Z2937 113),(R Z5092 u78 78)⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R Z7364 u99 99) u116 116),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,Z2110,Z3181,Z5954⟩,⟨⟨Z1337,(R Z7602 u99 99),Z1337,Z1337⟩,Z2292,Z3566,Z6422⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z6662 u116 116),Z141,Z141⟩,⟨Z1389,(R Z7702 u99 99),Z1389,Z1389⟩,Z2339,Z3660⟩,⟨⟨Z475,Z6966,Z475,Z475⟩,(R u96 Z1603 96),(R u51 (R u49 Z2577 49) 51),(R Z4757 u78 78)⟩,⟨⟨Z773,Z7171,Z773,Z773⟩,Z1953,Z2999,(R Z5186 u78 78)⟩,⟨⟨Z1148,(R Z7454 u99 99),Z1148,Z1148⟩,Z2172,(R u112 (R u96 Z3306 96) 112),(R Z6078 u116 116)⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),(R Z6773 u116 116),(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u32 Z1432 32),Z7731,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2376 112),Z3758⟩,⟨⟨(R u67 Z543 67),(R Z7008 u99 99),(R u67 Z543 67),(R u67 Z543 67)⟩,(R u96 Z1649 96),Z2776,(R Z4916 u78 78)⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z7258 u99 99),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,Z1992,Z3077,Z5267⟩,⟨⟨(R u96 Z1232 96),Z7499,(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2205,Z3418,Z6163⟩⟩,⟨⟨⟨(R u5 Z302 5),(R Z6855 u99 99),(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R u85 Z1500 85),(R Z7773 u99 99),(R u85 Z1500 85),(R u85 Z1500 85)⟩,(R u112 Z2433 112),Z3845⟩,⟨⟨Z616,Z7069,Z616,Z616⟩,(R (R Z1762 u66 66) u97 97),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z5065 u78 78)⟩,⟨⟨Z1016,Z7343,Z1016,Z1016⟩,(R u112 Z2064 112),Z3141,Z5636⟩,⟨⟨(R Z1302 u81 81),(R Z7582 u116 116),(R Z1302 u81 81),(R Z1302 u81 81)⟩,(R u48 Z2259 48),Z3500,(R Z6314 u99 99)⟩⟩,⟨⟨⟨Z372,Z6919,Z372,Z372⟩,⟨(R u96 Z1546 96),(R Z7803 u116 116),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2477 112),Z3871⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u78 78),(R Z7137 u99 99),(R (R (R Z669 u69 69) u73 73) u78 78),(R (R (R Z669 u69 69) u73 73) u78 78)⟩,Z1873,Z2959,(R Z5127 u78 78)⟩,⟨⟨Z1121,Z7375,Z1121,Z1121⟩,(R (R Z2134 u73 73) u97 97),Z3208,Z5990⟩,⟨⟨Z1342,(R Z7612 u116 116),Z1342,Z1342⟩,Z2311,Z3616,Z6438⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),(R Z6722 u99 99),(R u67 Z172 67),(R u67 Z172 67)⟩,⟨Z1398,(R Z7706 u116 116),Z1398,Z1398⟩,Z2343,Z3684⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u78 78),(R Z6986 u116 116),(R (R (R Z506 u66 66) u73 73) u78 78),(R (R (R Z506 u66 66) u73 73) u78 78)⟩,(R u96 Z1607 96),(R u51 (R u49 Z2590 49) 51),Z4778⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z7189,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1957,(R u51 Z3019 51),Z5217⟩,⟨⟨(R u119 Z1181 119),(R Z7460 u99 99),(R u119 Z1181 119),(R u119 Z1181 119)⟩,Z2179,Z3328,Z6110⟩⟩,⟨⟨⟨(R u5 Z255 5),(R Z6800 u116 116),(R u5 Z255 5),(R u5 Z255 5)⟩,⟨(R u96 Z1446 96),(R (R Z7735 u99 99) u116 116),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2388 112),Z3762⟩,⟨⟨(R Z561 u73 73),(R Z7022 u116 116),(R Z561 u73 73),(R Z561 u73 73)⟩,(R u96 Z1655 96),Z2780,Z4989⟩,⟨⟨Z936,(R Z7266 u116 116),Z936,Z936⟩,(R u119 Z2017 119),Z3101,Z5293⟩,⟨⟨(R u96 Z1241 96),(R Z7532 u99 99),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2227,Z3430,(R Z6210 u116 116)⟩⟩,⟨⟨⟨Z310,Z6866,Z310,Z310⟩,⟨(R u85 Z1509 85),(R Z7779 u99 99),(R u85 Z1509 85),(R u85 Z1509 85)⟩,(R u112 Z2437 112),Z3854⟩,⟨⟨Z622,(R Z7089 u116 116),Z622,Z622⟩,(R (R Z1787 u3 3) u33 33),(R u113 Z2921 113),(R Z5069 u78 78)⟩,⟨⟨Z1036,Z7348,Z1036,Z1036⟩,(R u112 Z2071 112),(R Z3152 u117 117),Z5738⟩,⟨⟨Z1307,(R Z7591 u116 116),Z1307,Z1307⟩,(R u112 Z2273 112),Z3531,Z6350⟩⟩,⟨⟨⟨Z379,Z6932,Z379,Z379⟩,⟨(R u96 Z1560 96),(R Z7820 u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2483 112),Z3875⟩,⟨⟨Z680,(R Z7142 u99 99),Z680,Z680⟩,(R (R Z1919 u69 69) u97 97),Z2978,(R Z5143 u78 78)⟩,⟨⟨(R u85 Z1126 85),(R Z7402 u99 99),(R u85 Z1126 85),(R u85 Z1126 85)⟩,Z2144,Z3234,Z6030⟩,⟨⟨Z1350,(R Z7618 u116 116),Z1350,Z1350⟩,Z2315,Z3620,Z6538⟩⟩⟩,⟨⟨⟨⟨(R u67 Z176 67),Z6741,(R u67 Z176 67),(R u67 Z176 67)⟩,⟨Z1407,(R Z7712 u116 116),Z1407,Z1407⟩,(R u48 Z2350 48),Z3703⟩,⟨⟨(R (R Z511 u66 66) u78 78),(R Z6992 u99 99),(R (R Z511 u66 66) u78 78),(R (R Z511 u66 66) u78 78)⟩,(R u32 Z1629 32),Z2646,Z4854⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7218 u99 99),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1963,Z3035,Z5247⟩,⟨⟨(R u119 (R u85 Z1189 85) 119),(R Z7476 u116 116),(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,Z2184,Z3339,Z6130⟩⟩,⟨⟨⟨Z267,Z6831,Z267,Z267⟩,⟨(R u96 Z1456 96),(R Z7742 u116 116),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2407 48),Z3814⟩,⟨⟨Z590,(R Z7047 u116 116),Z590,Z590⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u119 Z2821 119),Z5054⟩,⟨⟨(R u67 Z968 67),(R Z7280 u116 116),(R u67 Z968 67),(R u67 Z968 67)⟩,(R u48 Z2032 48),Z3108,Z5305⟩,⟨⟨(R u96 Z1247 96),(R Z7538 u99 99),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R Z2239 u99 99),Z3452,(R Z6258 u99 99)⟩⟩,⟨⟨⟨(R u67 Z333 67),Z6887,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1515,(R (R Z7785 u99 99) u116 116),Z1515,Z1515⟩,(R u48 Z2461 48),Z3862⟩,⟨⟨(R u5 Z632 5),Z7099,(R u5 Z632 5),(R u5 Z632 5)⟩,Z1828,(R u113 Z2930 113),(R Z5075 u78 78)⟩,⟨⟨(R u85 Z1070 85),(R Z7353 u99 99),(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2083,Z3158,Z5746⟩,⟨⟨Z1327,(R Z7597 u99 99),Z1327,Z1327⟩,(R u112 Z2280 112),Z3555,Z6410⟩⟩,⟨⟨⟨Z391,Z6946,Z391,Z391⟩,(R u32 Z1576 32),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z3879⟩,⟨⟨Z736,Z7150,Z736,Z736⟩,Z1924,Z2987,(R Z5147 u78 78)⟩,⟨⟨(R u85 Z1130 85),(R Z7417 u116 116),(R u85 Z1130 85),(R u85 Z1130 85)⟩,Z2164,(R u119 Z3254 119),Z6046⟩,⟨⟨Z1357,Z7625,Z1357,Z1357⟩,Z2330,Z3637,(R Z6571 u99 99)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17557 ok17557)
