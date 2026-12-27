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
private def s37404 : Store4 := (node (node (node (node (node (node (lf 1171593) (lf 3285391) (lf 1157559258746617938) (lf 1171593)) (node (lf 130304007577741) (lf 9298140877041540218896) (lf 9224317874148572020756) (lf 130304007577741)) (node (lf 119310502109321) (lf 9372080983420424912926) (lf 119310502109321) (lf 119310502109321)) (node (lf 1056863) (lf 8043744298613848326220) (lf 1056863) (lf 1056863))) (node (node (lf 927837191354318991) (lf 3326259) (lf 1107960283043250184) (lf 927837191354318991)) (node (lf 101716973740197) (lf 7379535382582227583000) (lf 747687702794911780) (lf 101716973740197)) (node (lf 5436465229) (lf 9371729710346070769708) (lf 5436465229) (lf 5436465229)) (node (lf 139104396091627) (lf 666609719321985036) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 119307280507029) (lf 3309933) (lf 1107962482066505740) (lf 119307280507029)) (node (lf 16711622825) (lf 963864884028997660) (lf 9002956955159259398182) (lf 16711622825)) (node (lf 9003002017000365523092) (lf 8043618181331607306286) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576181) (lf 1157515274254319638) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 270361) (lf 981863889643995152) (lf 1107963581578133518) (lf 270361)) (node (lf 12819226783) (lf 6420241643651337650206) (lf 1126007667170000964) (lf 12819226783)) (node (lf 104575551798932480008470554) (lf 9298077847537477845046) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 140204713140467) (lf 1098969579348983846) (lf 140204713140467) (lf 140204713140467)))) (node (node (node (lf 13490069641) (lf 3457297) (lf 5239505895649074839560) (lf 13490069641)) (node (lf 11879702671) (lf 963853888912588824) (lf 909809593067323414) (lf 11879702671)) (node (lf 128656686547147) (lf 7527082322370501181480) (lf 128656686547147) (lf 128656686547147)) (node (lf 1810641) (lf 9371909876321398472788) (lf 1810641) (lf 1810641))) (node (node (lf 97316511015053) (lf 3506497) (lf 7453151215494289850380) (lf 97316511015053)) (node (lf 9002857885867424759972) (lf 9298077831044803428376) (lf 909817289648947236) (lf 9002857885867424759972)) (node (lf 14027432081) (lf 7822239236948668891180) (lf 14027432081) (lf 14027432081)) (node (lf 8855504637150434525356) (lf 88520082128908) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3959676955) (lf 3252619) (lf 9002677718788222386190) (lf 3959676955)) (node (lf 103916399648923) (lf 837769590141796380) (lf 107759119401002) (lf 103916399648923)) (node (lf 103367511432038939215151126) (lf 7379535397975390371892) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298276040562678857908) (lf 747686059164614682) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1026919682631073957) (lf 9371657637358869921808) (lf 7231799298206673846292) (lf 1026919682631073957)) (node (lf 96718788214909369626001440) (lf 7600869293167915466782) (lf 1108000964973576262) (lf 96718788214909369626001440)) (node (lf 138003407790235) (lf 8043681238323460374586) (lf 138003407790235) (lf 138003407790235)) (node (lf 9372081034554964132026) (lf 134151224066090) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 352283) (lf 3473693) (lf 6051198663690790535176) (lf 352283)) (node (lf 11879702701) (lf 6715371531134182948888) (lf 747682205236772890) (lf 11879702701)) (node (lf 121509793849541) (lf 9371783751342576058408) (lf 121509793849541) (lf 121509793849541)) (node (lf 16443547845) (lf 9372063014101892137072) (lf 16443547845) (lf 16443547845))) (node (node (lf 117110136316053) (lf 3539273) (lf 738667309400621068) (lf 117110136316053)) (node (lf 105015642841255) (lf 783713199668314140) (lf 91264163069990) (lf 105015642841255)) (node (lf 133055538430163) (lf 8855337969871575646252) (lf 133055538430163) (lf 133055538430163)) (node (lf 139653681889454) (lf 882794047180668942) (lf 139653681889454) (lf 139653681889454))) (node (node (lf 85837127537679366701088780) (lf 3473789) (lf 9076491716680959082510) (lf 85837127537679366701088780)) (node (lf 4094124061) (lf 1135009369000722460) (lf 1107996566926999594) (lf 4094124061)) (node (lf 5973401673) (lf 9371864822732938641460) (lf 5973401673) (lf 5973401673)) (node (lf 140204310421687) (lf 1157554856941944858) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 57727112241189) (lf 9297933711458680799248) (lf 7231871355800711905300) (lf 57727112241189)) (node (lf 9445588753034933305504) (lf 7896044219945569435678) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241755165) (lf 9371900854828492554298) (lf 6241755165) (lf 6241755165)) (node (lf 139104664527037) (lf 945863679390810145) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1171471) (lf 3457321) (lf 8707610875103090622472) (lf 1171471)) (node (lf 133602945179827) (lf 7600842268271616311320) (lf 882790196339834906) (lf 133602945179827)) (node (lf 8707854109071898132620) (lf 8043735271623384268840) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129453998121) (lf 1157522969896304648) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14429659287) (lf 3424599) (lf 76972793610252) (lf 14429659287)) (node (lf 3825655833) (lf 810740295393411100) (lf 9002893904764476096550) (lf 3825655833)) (node (lf 121510330785989) (lf 8855401020266358947884) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880243) (lf 725164212334313492) (lf 16577880243) (lf 16577880243))) (node (node (lf 86441664369572614550798350) (lf 7822104113566684741648) (lf 1098956382188945422) (lf 86441664369572614550798350)) (node (lf 4228341807) (lf 963886874261880860) (lf 882803390479368242) (lf 4228341807)) (node (lf 16711885001) (lf 7379535399074901999670) (lf 16711885001) (lf 16711885001)) (node (lf 113643749955257345633878072) (lf 1062939679260966945) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 32438747504683) (lf 8043618164838932889616) (lf 9076599806370551054356) (lf 32438747504683)) (node (lf 125358554316997) (lf 8855364983772758523934) (lf 125358554316997) (lf 125358554316997)) (node (lf 8523604047) (lf 9298113886230101524552) (lf 8523604047) (lf 8523604047)) (node (lf 17114816703) (lf 6979895329) (lf 17114816703) (lf 17114816703))))) (node (node (node (node (lf 1368207) (lf 3449251) (lf 134151224066152) (lf 1368207)) (node (lf 130304812884109) (lf 9372080975723843518480) (lf 9224480003735157653524) (lf 130304812884109)) (node (lf 118760746287240) (lf 7527046293573482151976) (lf 118760746287240) (lf 118760746287240)) (node (lf 1056861) (lf 9298140910026889052236) (lf 1056861) (lf 1056861))) (node (node (lf 44531361898509) (lf 3359031) (lf 6051171644292049518604) (lf 44531361898509)) (node (lf 103915996995733) (lf 8043618169236979400728) (lf 9076545771971115532324) (lf 103915996995733)) (node (lf 5436448841) (lf 7527082324569524437036) (lf 5436448841) (lf 5436448841)) (node (lf 139104396091621) (lf 725164211797442572) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 6789122479188201341064) (lf 3408241) (lf 8707773006888699510796) (lf 6789122479188201341064)) (node (lf 67624059232283) (lf 918829986595848220) (lf 1098969576328986662) (lf 67624059232283)) (node (lf 65426915254355) (lf 8043699246124900122670) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104933028021) (lf 882794047717539862) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1319057) (lf 1143993478645252112) (lf 9002920913168100835342) (lf 1319057)) (node (lf 516157) (lf 8043555122140730982430) (lf 945863680867319876) (lf 516157)) (node (lf 138003542139091) (lf 9298113876334496874550) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067229371) (lf 141299189956650) (lf 139105067229371) (lf 139105067229371)))) (node (node (node (lf 92919001391241) (lf 3293461) (lf 630578719320277000) (lf 92919001391241)) (node (lf 855780697969049742) (lf 6420178589958019465240) (lf 801723201742061590) (lf 855780697969049742)) (node (lf 59928551710789) (lf 9371756729744811786280) (lf 59928551710789) (lf 59928551710789)) (node (lf 2105561) (lf 9298276022413756923988) (lf 2105561) (lf 2105561))) (node (node (lf 114910844559501) (lf 3195205) (lf 675616912738271244) (lf 114910844559501)) (node (lf 9002857885867424645268) (lf 9298113859841822457880) (lf 1098968476817080356) (lf 9002857885867424645268)) (node (lf 1728595) (lf 7379535393577343860780) (lf 1728595) (lf 1728595)) (node (lf 17114734827) (lf 1157554856002420748) (lf 17114734827) (lf 17114734827))) (node (node (lf 120409073901723) (lf 3449251) (lf 7231799294908138962958) (lf 120409073901723)) (node (lf 138001528610995) (lf 963870381587218460) (lf 1126007667169984554) (lf 138001528610995)) (node (lf 135804250415255) (lf 8043618184630142189620) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827109511223) (lf 1157522971104264218) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1368103) (lf 8043537100045640073232) (lf 9076473705580984451092) (lf 1368103)) (node (lf 1564833) (lf 8855247890182446678046) (lf 135247849914438) (lf 1564833)) (node (lf 9224371956933029609626) (lf 7600977394952135344186) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084845) (lf 141304022384682) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1946296333) (lf 3408159) (lf 675614713715015688) (lf 1946296333)) (node (lf 11879686313) (lf 7895963151853741735960) (lf 8707610884998695272474) (lf 11879686313)) (node (lf 121509793849485) (lf 8043681228427855724584) (lf 121509793849485) (lf 121509793849485)) (node (lf 974953) (lf 88520619204628) (lf 974953) (lf 974953))) (node (node (lf 14228553877) (lf 3539277) (lf 747674506776330252) (lf 14228553877)) (node (lf 135801968418967) (lf 900806791724777500) (lf 1062940778772643878) (lf 135801968418967)) (node (lf 46734814781461) (lf 7822338316140471222316) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577380161131920359472) (lf 141296774201358) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 1302559) (lf 3383707) (lf 8707601871202370748430) (lf 1302559)) (node (lf 8389107765) (lf 963880277192015900) (lf 1098993765584617514) (lf 8389107765)) (node (lf 8120901717) (lf 9371873829932193398836) (lf 8120901717) (lf 8120901717)) (node (lf 1144050661371822262) (lf 1125988427864424474) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 89464347826477860678582280) (lf 7527082309176361648144) (lf 9002758786880050085908) (lf 89464347826477860678582280)) (node (lf 1459212463857270853) (lf 9297996769550045495326) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16980353243) (lf 8855419042361449857082) (lf 16980353243) (lf 16980353243)) (node (lf 9445872513900345131196) (lf 141300398358596) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 43433863553039) (lf 3244331) (lf 909801896485928968) (lf 43433863553039)) (node (lf 133053122248883) (lf 7527082313574408159256) (lf 84669375234074) (lf 133053122248883)) (node (lf 43435743043599) (lf 9371909852132142661672) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726091) (lf 909815644542287880) (lf 15906726091) (lf 15906726091))) (node (node (lf 118209782210711) (lf 3490139) (lf 1125976880844193804) (lf 118209782210711)) (node (lf 8120639541) (lf 954855485616750620) (lf 945847186716409894) (lf 8120639541)) (node (lf 134704470319253) (lf 9298140892434703007788) (lf 134704470319253) (lf 134704470319253)) (node (lf 9224480056519836713138) (lf 1157516373631746068) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 122606218076311) (lf 711647907975233552) (lf 9002812826777043746830) (lf 122606218076311)) (node (lf 4228309023) (lf 981902372551442460) (lf 1107983372787433522) (lf 4228309023)) (node (lf 1794139) (lf 8043618185729653817398) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284664) (lf 91270269976614) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1417261) (lf 7600959357463881646096) (lf 9076680871163843870740) (lf 1417261)) (node (lf 1646665) (lf 9298113863140357341214) (lf 1646665) (lf 1646665)) (node (lf 14967070927) (lf 9371909869724328706120) (lf 14967070927) (lf 14967070927)) (node (lf 17114587327) (lf 141303619682374) (lf 17114587327) (lf 17114587327))))) (node (node (node (node (lf 22541666230281) (lf 3383707) (lf 141304022384744) (lf 22541666230281)) (node (lf 1062952877965025420) (lf 783709901133414424) (lf 693636812966674454) (lf 1062952877965025420)) (node (lf 50033081294923) (lf 8043555127638289121320) (lf 50033081294923) (lf 50033081294923)) (node (lf 663585) (lf 9372081008709192351820) (lf 663585) (lf 663585))) (node (node (lf 44531361882121) (lf 3391803) (lf 7453124193896525578252) (lf 44531361882121)) (node (lf 134702322573461) (lf 7896107267041817853976) (lf 90166933143588) (lf 134702322573461)) (node (lf 5436416017) (lf 8043591158634331406380) (lf 5436416017) (lf 5436416017)) (node (lf 139104396091565) (lf 747686058225090572) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7969822190145161560200) (lf 3506545) (lf 1062926485121990668) (lf 7969822190145161560200)) (node (lf 67624193450027) (lf 900818886352863260) (lf 97861232902186) (lf 67624193450027)) (node (lf 65426781003847) (lf 9372062977818008420398) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461493) (lf 1157540563022135318) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 160531650773029) (lf 6862900443329807499280) (lf 1062927584633618446) (lf 160531650773029)) (node (lf 1056831) (lf 7600842271570151194654) (lf 1126007667170279492) (lf 1056831)) (node (lf 122610245066955) (lf 9371909859828724056118) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578857147) (lf 17247551530) (lf 140204578857147) (lf 140204578857147)))) (node (node (node (lf 900812294652559497) (lf 3408153) (lf 639585918575034376) (lf 900812294652559497)) (node (lf 3288719377) (lf 7822131139562495524888) (lf 945838390623387670) (lf 3288719377)) (node (lf 59928551661581) (lf 7822239234749645635624) (lf 59928551661581) (lf 59928551661581)) (node (lf 9445732885817342951584) (lf 9371927891819419615318) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 7674638256168252833928) (lf 3342661) (lf 693631311247785996) (lf 7674638256168252833928)) (node (lf 65424633258007) (lf 9371909843336049639448) (lf 9224281854147646013476) (lf 65424633258007)) (node (lf 185823505580115) (lf 7896044227642150830124) (lf 185823505580115) (lf 185823505580115)) (node (lf 16174932143) (lf 1125988426924900364) (lf 16174932143) (lf 16174932143))) (node (node (lf 14631256219) (lf 3187075) (lf 8707538820807587446798) (lf 14631256219)) (node (lf 1126004373065261234) (lf 900822184887795740) (lf 129749620408362) (lf 1126004373065261234)) (node (lf 1108007568621101266) (lf 8043681235024925491252) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69826975031351) (lf 84671052955674) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1324087980348211239) (lf 7379472327789397770256) (lf 6125057704176870785044) (lf 1324087980348211239)) (node (lf 1548449) (lf 7527091324072197799966) (lf 1126035154961088582) (lf 1548449)) (node (lf 6241869909) (lf 9298077849736501100602) (lf 6241869909) (lf 6241869909)) (node (lf 68727329235005) (lf 1157554858552557618) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 42334217707533) (lf 3522847) (lf 693629116385280008) (lf 42334217707533)) (node (lf 16174686377) (lf 7379472332187444281368) (lf 84667093303322) (lf 16174686377)) (node (lf 130306155323533) (lf 7896125290236420390952) (lf 130306155323533) (lf 130306155323533)) (node (lf 974887) (lf 1157502079175065608) (lf 974887) (lf 974887))) (node (node (lf 47830836387863) (lf 3227987) (lf 747674510937079820) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 963857187447488540) (lf 801731997835083814) (lf 9076653869361651925158)) (node (lf 64327135043605) (lf 7822347323339725979692) (lf 64327135043605) (lf 64327135043605)) (node (lf 16174948529) (lf 88520216346638) (lf 16174948529) (lf 16174948529))) (node (node (lf 34636696870927) (lf 3506559) (lf 747675610448707598) (lf 34636696870927)) (node (lf 12685107381) (lf 927853678659469340) (lf 135247849914410) (lf 12685107381)) (node (lf 8120901657) (lf 9371900851529957670964) (lf 8120901657) (lf 8120901657)) (node (lf 2039929) (lf 801730896981164065) (lf 2039929) (lf 2039929))) (node (node (lf 92919941079177) (lf 7379517363785671557136) (lf 909808493555695636) (lf 92919941079177)) (node (lf 117111747322053) (lf 8043681222930297585694) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826911) (lf 9372026955618059157562) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 1107993268392067105) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13892722831) (lf 3506477) (lf 1098953083654062088) (lf 13892722831)) (node (lf 29140480991253) (lf 9297969744653746339864) (lf 1125984577425817626) (lf 29140480991253)) (node (lf 14027448523) (lf 9298275998224501112872) (lf 14027448523) (lf 14027448523)) (node (lf 1941613) (lf 1157554855733985288) (lf 1941613) (lf 1941613))) (node (node (lf 48929945329673) (lf 3408225) (lf 882782497476739084) (lf 48929945329673)) (node (lf 12416639157) (lf 1144006672784883740) (lf 1107976775717666854) (lf 12416639157)) (node (lf 134705007206597) (lf 9298276000423524368428) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528305913909) (lf 945837291111456788) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7010483411371519295630) (lf 810727101253779472) (lf 9002893891570336563214) (lf 7010483411371519295630)) (node (lf 8523341855) (lf 1117012562409111580) (lf 1098976173398753330) (lf 8523341855)) (node (lf 67626341195859) (lf 7896107283534492270646) (lf 67626341195859) (lf 67626341195859)) (node (lf 2056315) (lf 91270270205990) (lf 2056315) (lf 2056315))) (node (node (lf 59926403964941) (lf 7822338300747308433424) (lf 81370840350740) (lf 59926403964941)) (node (lf 40136939708425) (lf 9150566932148176764958) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114587351) (lf 9372026963314640552008) (lf 17114587351) (lf 17114587351)) (node (lf 1056893) (lf 945866981079924810) (lf 1056893) (lf 1056893))))) (node (node (node (node (lf 1188989885655154697) (lf 3326217) (lf 1108019656671526945) (lf 1188989885655154697)) (node (lf 26941189349391) (lf 900803493189877784) (lf 7748380190965030502422) (lf 26941189349391)) (node (lf 129207314784459) (lf 8043564134837543878696) (lf 129207314784459) (lf 129207314784459)) (node (lf 1827025) (lf 9372026966613175435342) (lf 1827025) (lf 1827025))) (node (node (lf 82209907429036952849072140) (lf 3375425) (lf 9076437672385918910476) (lf 82209907429036952849072140)) (node (lf 103915996881045) (lf 7600977376260437671960) (lf 9002812838871671652388) (lf 103915996881045)) (node (lf 16174948559) (lf 6863008545114027376684) (lf 16174948559) (lf 16174948559)) (node (lf 130307497500845) (lf 882782501436162060) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 50029859676187) (lf 3228021) (lf 6567707501054132387854) (lf 50029859676187)) (node (lf 67623924949019) (lf 963869282075574300) (lf 1098976173398310954) (lf 67623924949019)) (node (lf 65427317907479) (lf 7527091336166825705524) (lf 65427317907479) (lf 65427317907479)) (node (lf 9298276040563618513076) (lf 1157559254720086038) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 125905692598437) (lf 8043492064049366286352) (lf 9003074035555431710734) (lf 125905692598437)) (node (lf 466977) (lf 9371729702649489375262) (lf 1126010965704917062) (lf 466977)) (node (lf 138003676356763) (lf 9372080996614564446262) (lf 138003676356763) (lf 138003676356763)) (node (lf 138004481663163) (lf 6979665953) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 614413) (lf 3522841) (lf 8707502788712033533960) (lf 614413)) (node (lf 7583703085) (lf 9297870665461944008728) (lf 738675005982015514) (lf 7583703085)) (node (lf 100344827939109294114897932) (lf 7527109343968265453608) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16242262244) (lf 9372026973210245202010) (lf 16242262244) (lf 16242262244))) (node (node (lf 46732801155093) (lf 3408201) (lf 8707556834106585333772) (lf 46732801155093)) (node (lf 93696104730989123407757334) (lf 9372062965723380514840) (lf 1107975676206317604) (lf 93696104730989123407757334)) (node (lf 133605361361107) (lf 7527172396562072010796) (lf 133605361361107) (lf 133605361361107)) (node (lf 139654084772046) (lf 1157509776159227918) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 51129237069845) (lf 3375485) (lf 693632410759413774) (lf 51129237069845)) (node (lf 1126004372998078618) (lf 963872580610506780) (lf 945866977925742634) (lf 1126004372998078618)) (node (lf 1108007568621101206) (lf 7822338320538517733428) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 140204444672215) (lf 1157540563290570778) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12282355879) (lf 7895981161854204739600) (lf 738671709728833556) (lf 12282355879)) (node (lf 2105529) (lf 9297978755151535980574) (lf 2105529) (lf 2105529)) (node (lf 6241820749) (lf 8043708259921224646714) (lf 6241820749) (lf 6241820749)) (node (lf 139105067245805) (lf 1157562555134066738) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13691388045) (lf 3309861) (lf 747672307753074696) (lf 13691388045)) (node (lf 168228903354419) (lf 8043555118842196099096) (lf 9224173762259030786074) (lf 168228903354419)) (node (lf 130306960629901) (lf 7896134297435675148328) (lf 130306960629901) (lf 130306960629901)) (node (lf 8121032777) (lf 747686057956655112) (lf 8121032777) (lf 8121032777))) (node (node (lf 10671562903) (lf 3391829) (lf 882782497342308364) (lf 10671562903)) (node (lf 9076653868811560468630) (lf 1134993975837704220) (lf 882796791127900198) (lf 9076653868811560468630)) (node (lf 102762974726248130400518164) (lf 7896161321232462676012) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16443662547) (lf 1157559254183215118) (lf 16443662547) (lf 16443662547))) (node (node (lf 52228882882575) (lf 6346364587667236257808) (lf 909805195020812302) (lf 52228882882575)) (node (lf 16980091061) (lf 1135019264605519900) (lf 1108019656671526954) (lf 16980091061)) (node (lf 14564384921) (lf 9371927873127721943092) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955258445950943320) (lf 909817295487451172) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 828759099802173604) (lf 7379535378184181071888) (lf 801722102230433812) (lf 828759099802173604)) (node (lf 1026937276964864197) (lf 8043699237328807100446) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 6376087583) (lf 9371864833728054919240) (lf 6376087583) (lf 6376087583)) (node (lf 115457138711704186634616894) (lf 111061479538758) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11745353871) (lf 3162419) (lf 909801896486158344) (lf 11745353871)) (node (lf 93089501971846011145191444) (lf 7822239225953552613400) (lf 1107970178648178714) (lf 93089501971846011145191444)) (node (lf 13893197967) (lf 6862972516317008347180) (lf 13893197967) (lf 13893197967)) (node (lf 68726792233005) (lf 639588115115261964) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84628054252200188107210760) (lf 3514795) (lf 945832893065248780) (lf 84628054252200188107210760)) (node (lf 12416622761) (lf 900814488306286620) (lf 8707773021182350671910) (lf 12416622761)) (node (lf 9003002018649834406084) (lf 8043591159733843034158) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1675407238955171892) (lf 141297177133076) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 8191210140627843072142) (lf 918813493921284112) (lf 945833992576876558) (lf 8191210140627843072142)) (node (lf 17114325179) (lf 1144050653250650140) (lf 107759119417412) (lf 17114325179)) (node (lf 67626072694859) (lf 7600977392753112088630) (lf 67626072694859) (lf 67626072694859)) (node (lf 69827243499579) (lf 91270270484518) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 90673421238059478307651596) (lf 7896161305839299887120) (lf 1125981278890934292) (lf 90673421238059478307651596)) (node (lf 99135164195684672269221896) (lf 9298239963929923944478) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17114587295) (lf 7896161338824648720460) (lf 17114587295) (lf 17114587295)) (node (lf 2105597) (lf 1157559258209747018) (lf 2105597) (lf 2105597)))))) (node (node (node (node (node (lf 1237129) (lf 3318163) (lf 1157560358258262098) (lf 1237129)) (node (lf 103915460010125) (lf 9371927853336512643088) (lf 1098959680724336660) (lf 103915460010125)) (node (lf 118761216090308) (lf 6641602578033813061672) (lf 118761216090308) (lf 118761216090308)) (node (lf 778273) (lf 8855401037858544992332) (lf 778273) (lf 778273))) (node (node (lf 1187857) (lf 3391797) (lf 909801898499457032) (lf 1187857)) (node (lf 101716973740181) (lf 7527109335172172431384) (lf 7453232293481722200100) (lf 101716973740181)) (node (lf 5436465225) (lf 6715425585324827770924) (lf 5436465225) (lf 5436465225)) (node (lf 132507057873069) (lf 1157506477490077708) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 101715094446217) (lf 3342701) (lf 1125976880844423180) (lf 101715094446217)) (node (lf 16711622809) (lf 981879282806915100) (lf 9076743931454231822374) (lf 16711622809)) (node (lf 9003002018649834291348) (lf 7600959373956556062766) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 134706483601589) (lf 747686058896179222) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 270353) (lf 1080943082922541072) (lf 1125977980356050958) (lf 270353)) (node (lf 17114325167) (lf 6641602572536254922782) (lf 7748542345840383574084) (lf 17114325167)) (node (lf 104576584825608357357961242) (lf 9371864823832450269238) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204713140459) (lf 1157559255793827878) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 11342651529) (lf 3490065) (lf 5460866824533992112136) (lf 11342651529)) (node (lf 12819226791) (lf 981868287690506264) (lf 82470351749142) (lf 12819226791)) (node (lf 128657491853515) (lf 7822230227550390878248) (lf 128657491853515) (lf 128657491853515)) (node (lf 2105565) (lf 9371927890719907987540) (lf 2105565) (lf 2105565))) (node (node (lf 114908697059469) (lf 3522881) (lf 7748299120674179547148) (lf 114908697059469)) (node (lf 9002857885867424759956) (lf 9371864807339775852568) (lf 945846087204782116) (lf 9002857885867424759956)) (node (lf 16174948553) (lf 7896026213243641315372) (lf 16174948553) (lf 16174948553)) (node (lf 9298240007368015970476) (lf 76974471839756) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 6107160603) (lf 3375481) (lf 9076464695083194810382) (lf 6107160603)) (node (lf 138001394393267) (lf 900819985864507420) (lf 1062957271447273514) (lf 138001394393267)) (node (lf 103367511432038939215052822) (lf 7527109350565335220276) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023543) (lf 88521021145114) (lf 2023543) (lf 2023543))) (node (node (lf 125355869667493) (lf 6420223621556246741008) (lf 675621312663830548) (lf 125355869667493)) (node (lf 1564861) (lf 7822230222052832739358) (lf 1126015363751493702) (lf 1564861)) (node (lf 9224371956933029675210) (lf 8855337977568157040698) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 135250735710250) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 614427) (lf 3490077) (lf 6124985639985762959368) (lf 614427)) (node (lf 11879702697) (lf 7527028270378879615000) (lf 7453232287984164061210) (lf 11879702697)) (node (lf 130305886871749) (lf 7600959370658021179432) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443547813) (lf 9372081028500401651824) (lf 16443547813) (lf 16443547813))) (node (node (lf 12080840853) (lf 3391821) (lf 7453223273088327909388) (lf 12080840853)) (node (lf 105015642841239) (lf 810734797835190300) (lf 909818389160345638) (lf 105015642841239)) (node (lf 133055538446547) (lf 9150485875051465343020) (lf 133055538446547) (lf 133055538446547)) (node (lf 1974385) (lf 1157532865903755278) (lf 1974385) (lf 1974385))) (node (node (lf 85837127663781805736280084) (lf 3506557) (lf 738668407033200654) (lf 85837127663781805736280084)) (node (lf 8389107771) (lf 1144016568389681180) (lf 1126010965704917034) (lf 8389107771)) (node (lf 8120901719) (lf 7822347327737772490804) (lf 8120901719) (lf 8120901719)) (node (lf 135805995245751) (lf 1098966830100152346) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 57727112241161) (lf 9371720687753653223440) (lf 747678906701889556) (lf 57727112241161)) (node (lf 1613893) (lf 8043618172535514284062) (lf 1613893) (lf 1613893)) (node (lf 8389369885) (lf 8043744288718243676218) (lf 8389369885) (lf 8389369885)) (node (lf 139104664395965) (lf 945863684692525124) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 5301739535) (lf 3506473) (lf 801715503818424328) (lf 5301739535)) (node (lf 133603213615283) (lf 6715425574329711493144) (lf 9224254827052323602458) (lf 133603213615283)) (node (lf 8707854107422429315212) (lf 9298113868637915480104) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66527500509225) (lf 882794046778015752) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 118209782161559) (lf 3539287) (lf 1062926485121482764) (lf 118209782161559)) (node (lf 8120639543) (lf 900812289282998300) (lf 9076680881059448520742) (lf 8120639543)) (node (lf 121510330785941) (lf 9298122878036193493036) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846315731) (lf 693635715132768276) (lf 16846315731) (lf 16846315731))) (node (node (lf 86441664369572614550765582) (lf 7895891089861657165840) (lf 1107963581577904142) (lf 86441664369572614550765582)) (node (lf 4228341791) (lf 981901273039798300) (lf 909824986230341682) (lf 4228341791)) (node (lf 14564270233) (lf 7527109351664846848054) (lf 14564270233) (lf 14564270233)) (node (lf 136905775554777) (lf 1107975676205760545) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3154485291) (lf 9297996761853464100880) (lf 882786895523250196) (lf 3154485291)) (node (lf 47834058006599) (lf 9150512888952648220702) (lf 47834058006599) (lf 47834058006599)) (node (lf 6375989279) (lf 9371900862525073948744) (lf 6375989279) (lf 6375989279)) (node (lf 17114783967) (lf 10805379142) (lf 17114783967) (lf 17114783967))))) (node (node (node (node (lf 1368215) (lf 3482023) (lf 141303619682408) (lf 1368215)) (node (lf 846773498580074636) (lf 711652306021744664) (lf 6125012669280108625942) (lf 846773498580074636)) (node (lf 118761216090248) (lf 7600833269868454576168) (lf 118761216090248) (lf 118761216090248)) (node (lf 761889) (lf 9371927886321861476428) (lf 761889) (lf 761889))) (node (node (lf 26939175854089) (lf 3424567) (lf 639588115719241740) (lf 26939175854089)) (node (lf 134702859460787) (lf 9371783742546483036184) (lf 801730896981213220) (lf 134702859460787)) (node (lf 7583965261) (lf 7600869300864496861228) (lf 7583965261) (lf 7583965261)) (node (lf 132507057823949) (lf 1157509776025010188) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7969714099905612644488) (lf 3441009) (lf 9076707888363561631756) (lf 7969714099905612644488)) (node (lf 34638576115755) (lf 1144009971319816220) (lf 1107976775717945382) (lf 34638576115755)) (node (lf 48934106587159) (lf 9371864819434403758126) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905641205941) (lf 88520752939030) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1351717) (lf 6198817656675055681552) (lf 9076707889463073259534) (lf 1351717)) (node (lf 516153) (lf 6641611579735509680158) (lf 9076743947946906239044) (lf 516153)) (node (lf 121510733439131) (lf 9371900852629469298742) (lf 121510733439131) (lf 121510733439131)) (node (lf 139105067163867) (lf 107762944606250) (lf 139105067163867) (lf 139105067163867)))) (node (node (node (lf 110511187435657) (lf 3326229) (lf 630578721601978376) (lf 110511187435657)) (node (lf 1450033) (lf 6641539518842936737816) (lf 882787995034877974) (lf 1450033)) (node (lf 42336231399437) (lf 6863008542915004121128) (lf 42336231399437) (lf 42336231399437)) (node (lf 1777825) (lf 9372062998708729348180) (lf 1777825) (lf 1777825))) (node (node (lf 7674566190327676371080) (lf 3227973) (lf 675616914617319436) (lf 7674566190327676371080)) (node (lf 1499191) (lf 9371900836136794882072) (lf 1125990074983956516) (lf 1499191)) (node (lf 50033618231379) (lf 7527109346167288709164) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175161551) (lf 1098966829160628236) (lf 16175161551) (lf 16175161551))) (node (node (lf 12483543195) (lf 3473785) (lf 675618014128947214) (lf 12483543195)) (node (lf 138001528610971) (lf 981884780365135900) (lf 111055641034794) (lf 138001528610971)) (node (lf 135804653068499) (lf 9371783757939645825076) (lf 135804653068499) (lf 135804653068499)) (node (lf 8121147479) (lf 882794047985975322) (lf 8121147479) (lf 8121147479))) (node (node (lf 30239724216359) (lf 9371702673355143708688) (lf 6125012668180596998164) (lf 30239724216359)) (node (lf 2105535) (lf 9297969747952281223198) (lf 137447141605446) (lf 2105535)) (node (lf 9224362949183415074970) (lf 7822338323837052616762) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 68727732084797) (lf 141299190120498) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 3020136461) (lf 3440927) (lf 6125012661583527231496) (lf 3020136461)) (node (lf 11879686289) (lf 9371702677753190219800) (lf 9076545766473557393434) (lf 11879686289)) (node (lf 130305886871693) (lf 9371846801737359360040) (lf 130305886871693) (lf 130305886871693)) (node (lf 860231) (lf 88521021857818) (lf 860231) (lf 860231))) (node (node (lf 116560313385109) (lf 3359055) (lf 6567788564747913576460) (lf 116560313385109)) (node (lf 135802505322663) (lf 918821190502694940) (lf 1107976775717437478) (lf 135802505322663)) (node (lf 64327135158293) (lf 7896125292435443646508) (lf 64327135158293) (lf 64327135158293)) (node (lf 111225898279994892218925104) (lf 909815644944941070) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 17044242358287) (lf 3408255) (lf 747675606287958030) (lf 17044242358287)) (node (lf 4094009373) (lf 981894675969933340) (lf 1108000964973576234) (lf 4094009373)) (node (lf 5973385241) (lf 7896161325630509187124) (lf 5973385241) (lf 5973385241)) (node (lf 1117028513516011702) (lf 1157562553523453978) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 89464347826477860678565896) (lf 7600869285471334072336) (lf 801722100888190996) (lf 89464347826477860678565896)) (node (lf 178125984563269) (lf 9371783745845017919518) (lf 178125984563269) (lf 178125984563269)) (node (lf 14832804045) (lf 9150566947541339553850) (lf 14832804045) (lf 14832804045)) (node (lf 9445872513900345000124) (lf 1157554859760517188) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 43433863667727) (lf 3260715) (lf 945830694041763848) (lf 43433863667727)) (node (lf 133053390684339) (lf 7822230218754297856024) (lf 1062934181703106586) (lf 133053390684339)) (node (lf 52232104534031) (lf 9371927866530652176424) (lf 52232104534031) (lf 52232104534031)) (node (lf 2056427) (lf 1157540562082611208) (lf 2056427) (lf 2056427))) (node (node (lf 963870386419859607) (lf 3539291) (lf 801717704183922700) (lf 963870386419859607)) (node (lf 3825541145) (lf 963862685005709340) (lf 91266445000742) (lf 3825541145)) (node (lf 134704738771141) (lf 9371927868729675431980) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007157) (lf 882786895388745748) (lf 2007157) (lf 2007157))) (node (node (lf 105014032031887) (lf 756683904920027152) (lf 882783596988366862) (lf 105014032031887)) (node (lf 8523341879) (lf 1135024762163740700) (lf 1125997771565350962) (lf 8523341879)) (node (lf 51133398278219) (lf 9371783759039157452854) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812229816) (lf 141298384584742) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 59926672416811) (lf 7822320286348798918672) (lf 9224254823753788719124) (lf 59926672416811)) (node (lf 44535120453701) (lf 9371900839435329765406) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114587355) (lf 9298140907827865796680) (lf 17114587355) (lf 17114587355)) (node (lf 9445881521099733975230) (lf 135250735710278) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 40133852274697) (lf 3178761) (lf 1157559260491448428) (lf 40133852274697)) (node (lf 1062952877763625100) (lf 810731499300290584) (lf 738672806958759958) (lf 1062952877763625100)) (node (lf 6107537483) (lf 9371720700947792756776) (lf 6107537483) (lf 6107537483)) (node (lf 106390194915959185433296928) (lf 8043735292514105196622) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 44533509398537) (lf 3506491) (lf 639588119879991308) (lf 44533509398537)) (node (lf 101716973625493) (lf 8043681219631762702360) (lf 7231925407792333471780) (lf 101716973625493)) (node (lf 7583965201) (lf 8855247897879028072492) (lf 7583965201) (lf 7583965201)) (node (lf 132507057627309) (lf 1157516373094875148) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1269787) (lf 3539313) (lf 1098955282677825548) (lf 1269787)) (node (lf 67624193450011) (lf 918833285130780700) (lf 909824986230177834) (lf 67624193450011)) (node (lf 47834326425623) (lf 9372080992216517935150) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664330421) (lf 141297311350806) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 160532187643941) (lf 7379409277394614468624) (lf 1098956382189453326) (lf 160532187643941)) (node (lf 499769) (lf 8043564129339985739806) (lf 945866977925742662) (lf 499769)) (node (lf 122610245066907) (lf 9371927874227233570870) (lf 122610245066907) (lf 122610245066907)) (node (lf 140204578791611) (lf 111061479538730) (lf 140204578791611) (lf 140204578791611)))) (node (node (node (lf 122893) (lf 3424537) (lf 7453124191697502322696) (lf 122893)) (node (lf 7583703087) (lf 7895918115857467949080) (lf 82470351978518) (lf 7583703087)) (node (lf 100344827939109294114947140) (lf 7896026211044618059816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1925349) (lf 9372026971011221946454) (lf 1925349) (lf 1925349))) (node (node (lf 1220629) (lf 3162439) (lf 6567734521552385032204) (lf 1220629)) (node (lf 65424633159703) (lf 9298140881439586730008) (lf 9002956954059747770404) (lf 65424633159703)) (node (lf 185823505596499) (lf 8043618180232095678508) (lf 185823505596499) (lf 185823505596499)) (node (lf 17114685647) (lf 725162012908371982) (lf 17114685647) (lf 17114685647))) (node (node (lf 119859250970779) (lf 3219847) (lf 9002686725987477143566) (lf 119859250970779)) (node (lf 9224227824150620029082) (lf 918836583665713180) (lf 134148203790378) (lf 9224227824150620029082)) (node (lf 999917878962176150) (lf 9298059832039456702516) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 140204444672243) (lf 909815645750247450) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 100617059377319) (lf 7527046280379342618640) (lf 7231862348601457147924) (lf 100617059377319)) (node (lf 2105533) (lf 7822239229252087496734) (lf 1062960569982451786) (lf 2105533)) (node (lf 6241869901) (lf 9371864826031473524794) (lf 6241869901) (lf 6241869901)) (node (lf 114852675792889672658288700) (lf 1157559256599134258) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 42334217805837) (lf 3178789) (lf 6125057697579801018376) (lf 42334217805837)) (node (lf 16174686353) (lf 7527046284777389129752) (lf 84669375004698) (lf 16174686353)) (node (lf 130306960629957) (lf 8043699242826365239336) (lf 130306960629957) (lf 130306960629957)) (node (lf 581671) (lf 666607520298729480) (lf 581671) (lf 581671))) (node (node (lf 47832447000599) (lf 3277139) (lf 8707610877302113878028) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 981871586225405980) (lf 801732000116785190) (lf 9076653869361651925142)) (node (lf 102762974726248130400632900) (lf 7896134299634698403884) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153054011597390000) (lf 141296774479886) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 52228882915343) (lf 3539327) (lf 801718802353307662) (lf 52228882915343)) (node (lf 12685107373) (lf 954875276826345500) (lf 137447141605418) (lf 12685107373)) (node (lf 14564384981) (lf 8043744285419708792884) (lf 14564384981) (lf 14564384981)) (node (lf 66528440393833) (lf 801730902282879012) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 97318121808009) (lf 7527091316375616405520) (lf 81370840121364) (lf 97318121808009)) (node (lf 125907840344261) (lf 9371846796239801221150) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376087639) (lf 9298276008120105762874) (lf 6376087639) (lf 6376087639)) (node (lf 69827243728991) (lf 1107993271278157892) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 96217938927759) (lf 3522861) (lf 1107960283043020808) (lf 96217938927759)) (node (lf 64324987412517) (lf 9371756720948718764056) (lf 909811794104107034) (lf 64324987412517)) (node (lf 114912858300559) (lf 9372062974519473537064) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930637) (lf 1157559253780561928) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 48932092846101) (lf 3440993) (lf 882782499758440460) (lf 48932092846101)) (node (lf 12416639145) (lf 810742494416699420) (lf 1125991174495584294) (lf 12416639145)) (node (lf 121510330671253) (lf 9372062976718496792620) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329169461) (lf 945837294265974804) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8191075032088930599054) (lf 819734300642738192) (lf 9076680867865308987406) (lf 8191075032088930599054)) (node (lf 12819325111) (lf 1135026961187029020) (lf 1107983372787712050) (lf 12819325111)) (node (lf 67626341195851) (lf 8043681236124437119030) (lf 67626341195851) (lf 67626341195851)) (node (lf 69827377979483) (lf 141298384814118) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 26941055082509) (lf 8043699229632225706000) (lf 1062930883168223252) (lf 26941055082509)) (node (lf 57729259986953) (lf 9298140884738121613342) (lf 57729259986953) (lf 57729259986953)) (node (lf 14967038111) (lf 9372062992111659581512) (lf 14967038111) (lf 14967038111)) (node (lf 1056889) (lf 1157540566511796298) (lf 1056889) (lf 1056889))))) (node (node (node (node (lf 1188989886728962057) (lf 3375377) (lf 1157560360539963508) (lf 1188989886728962057)) (node (lf 25841409253391) (lf 918817891967795224) (lf 747680008495218710) (lf 25841409253391)) (node (lf 129207314800843) (lf 9371729708147047514152) (lf 129207314800843) (lf 129207314800843)) (node (lf 2105567) (lf 9372062995410194464846) (lf 2105567) (lf 2105567))) (node (node (lf 82209907429036952849072136) (lf 3408193) (lf 5682263784414951669772) (lf 82209907429036952849072136)) (node (lf 134702859460773) (lf 7822338305145354944536) (lf 882795691616272420) (lf 134702859460773)) (node (lf 14027448465) (lf 7379517379178834346028) (lf 14027448465) (lf 14027448465)) (node (lf 139104127393965) (lf 141296639983628) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3959660571) (lf 3277173) (lf 666610814874189838) (lf 3959660571)) (node (lf 67623924883483) (lf 981883680853491740) (lf 107756837699626) (lf 67623924883483)) (node (lf 65426780905495) (lf 7822239241346715402292) (lf 65426780905495) (lf 65426780905495)) (node (lf 9298276040563618382004) (lf 1107974029086474262) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 125906229469349) (lf 8855148803294062952464) (lf 9076861011850404134926) (lf 125906229469349)) (node (lf 1056825) (lf 6715425577628246376478) (lf 115455700910150) (lf 1056825)) (node (lf 138003407855819) (lf 7527172404258653405242) (lf 138003407855819) (lf 138003407855819)) (node (lf 9372081034555501134042) (lf 10805379114) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 221199) (lf 3375389) (lf 9002650693891923230728) (lf 221199)) (node (lf 3288670225) (lf 6346436649659320827928) (lf 747682203357724698) (lf 3288670225)) (node (lf 114912724082885) (lf 7600896320263237877800) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443613413) (lf 9372063002007264231514) (lf 16443613413) (lf 16443613413))) (node (node (lf 46732801187861) (lf 3424585) (lf 9224065668171392303116) (lf 46732801187861)) (node (lf 101717107957927) (lf 9372080980121890029592) (lf 9224434976534976888868) (lf 101717107957927)) (node (lf 1089990970954121427) (lf 7822320301741961707564) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139654084772014) (lf 747686058359308302) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 33537051025421) (lf 3391869) (lf 6567734522651896659982) (lf 33537051025421)) (node (lf 1548349) (lf 981886979388424220) (lf 111057654333482) (lf 1548349)) (node (lf 1108007568553951382) (lf 7896125296833490157620) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204444672183) (lf 88521021653018) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 100067236446375) (lf 8043555114444149587984) (lf 9002749779680795328532) (lf 100067236446375)) (node (lf 1450145) (lf 9371765731446508404766) (lf 1450145) (lf 1450145)) (node (lf 8389369941) (lf 7896161328929044070458) (lf 8389369941) (lf 8389369941)) (node (lf 139105067245757) (lf 107762944622660) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 112161729937549) (lf 3326245) (lf 7231871349203642138632) (lf 112161729937549)) (node (lf 168229171789875) (lf 9371720692151699734552) (lf 882790194058133530) (lf 168229171789875)) (node (lf 8707854109071898132676) (lf 8043708250025619996712) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121032745) (lf 1157516372826439688) (lf 8121032745) (lf 8121032745))) (node (node (lf 100615985504407) (lf 3424597) (lf 76970511908876) (lf 100615985504407)) (node (lf 1515577) (lf 1144001175226662940) (lf 7748515307749944885286) (lf 1515577)) (node (lf 119311307530437) (lf 8043735273822407524396) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662515) (lf 1107974028549603342) (lf 16443662515) (lf 16443662515))) (node (node (lf 52231030431767) (lf 6420151563962208682000) (lf 945833992576647182) (lf 52231030431767)) (node (lf 16980091053) (lf 1144026463994478620) (lf 1126034055449444394) (lf 16980091053)) (node (lf 14564368585) (lf 9372026952319524274228) (lf 14564368585) (lf 14564368585)) (node (lf 113643749955258445950943288) (lf 945846087204503585) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 828755251310133384) (lf 7527109330774125920272) (lf 7748434233061047418900) (lf 828755251310133384)) (node (lf 116561924391109) (lf 9298077834343338311710) (lf 116561924391109) (lf 116561924391109)) (node (lf 6376054863) (lf 7896161336625625464904) (lf 6376054863) (lf 6376054863)) (node (lf 14093889002893577273406) (lf 141300800766022) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 13892837519) (lf 3195187) (lf 74773770584072) (lf 13892837519)) (node (lf 93091568025198314593337380) (lf 7896026202248525037592) (lf 747687700915863588) (lf 93091568025198314593337380)) (node (lf 14966972559) (lf 7527055302971760164908) (lf 14966972559) (lf 14966972559)) (node (lf 1639378441600868396) (lf 725157614727577612) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 84628054252200188107194376) (lf 3539297) (lf 76972793839628) (lf 84628054252200188107194376)) (node (lf 12416622745) (lf 918828887084204060) (lf 9224281855247157641254) (lf 12416622745)) (node (lf 8117540287063797563540) (lf 9371756733043346669614) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104933028083) (lf 1098959680723755028) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1318945) (lf 927820693310242832) (lf 78072305467406) (lf 1318945)) (node (lf 12819292335) (lf 1144052852273938460) (lf 1062957271447289924) (lf 12819292335)) (node (lf 50033349713947) (lf 7822338321638029361206) (lf 50033349713947) (lf 50033349713947)) (node (lf 1702429936701104218) (lf 141298385092646) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 90673421238059478307602444) (lf 9298113855443775946768) (lf 7748542319452104507412) (lf 90673421238059478307602444)) (node (lf 99135754527527676485877768) (lf 9372026940224896368670) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 778333) (lf 8043735291414593568844) (lf 778333) (lf 778333)) (node (lf 2105593) (lf 141301337882706) (lf 2105593) (lf 2105593)))))) (node (node (node (node (node (lf 1368201) (lf 3350935) (lf 129753177489512) (lf 1368201)) (node (lf 130304812884133) (lf 9372026932528314974224) (lf 1107966880113295380) (lf 130304812884133)) (node (lf 972891882211803272) (lf 6715389554328785485864) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 761945) (lf 9298122895628379537484) (lf 761945) (lf 761945))) (node (node (lf 9346855575561) (lf 3424565) (lf 5534662810227242549260) (lf 9346855575561)) (node (lf 134702591025331) (lf 7822257240352062128152) (lf 747687705076613156) (lf 134702591025331)) (node (lf 7583965263) (lf 6862999537914772619308) (lf 7583965263) (lf 7583965263)) (node (lf 139104127639757) (lf 725162012774154252) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 119307280490633) (lf 3285391) (lf 7748542315054057996300) (lf 119307280490633)) (node (lf 1531963) (lf 1144008871808172060) (lf 9224317884044176670758) (lf 1531963)) (node (lf 1761367) (lf 9371846805035894243374) (lf 1761367) (lf 1761367)) (node (lf 139104933028069) (lf 88520752709654) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1319071) (lf 1116971880478375952) (lf 7748542316153569624078) (lf 1319071)) (node (lf 17114325151) (lf 6862963501421172195358) (lf 909834883848290372) (lf 17114325151)) (node (lf 104576584825608357357895706) (lf 9371873831031705026614) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204713140443) (lf 1125991177113255974) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 13490135177) (lf 3522833) (lf 6124949611188743929864) (lf 13490135177)) (node (lf 11745419407) (lf 1134990677302804504) (lf 1098960780235456534) (lf 11745419407)) (node (lf 128657491869899) (lf 7896017203845363302440) (lf 128657491869899) (lf 128657491869899)) (node (lf 1810593) (lf 9298239993616737894484) (lf 1810593) (lf 1810593))) (node (node (lf 97316510998665) (lf 3547567) (lf 8707529812508821061644) (lf 97316510998665)) (node (lf 9002839869819446395028) (lf 7896161310237346398232) (lf 90166933372964) (lf 9002839869819446395028)) (node (lf 14027399313) (lf 8043600165833586163756) (lf 14027399313) (lf 14027399313)) (node (lf 9298226494919463764140) (lf 141296640262156) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 50031738740763) (lf 3408249) (lf 5682272792713718054926) (lf 50031738740763)) (node (lf 138001394393243) (lf 918834384642424860) (lf 1098986069003108394) (lf 138001394393243)) (node (lf 135804250415315) (lf 7600896326860307644468) (lf 135804250415315) (lf 135804250415315)) (node (lf 8523817079) (lf 141297579278362) (lf 8523817079) (lf 8523817079))) (node (node (lf 125356406538405) (lf 7527028265980833103888) (lf 7748308132271480815636) (lf 125356406538405)) (node (lf 1564857) (lf 7896017198347805163550) (lf 129749620686918) (lf 1564857)) (node (lf 8191345281055680184474) (lf 9298059835337991585850) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9372076526007534436538) (lf 141303753916458) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 614443) (lf 3522845) (lf 6567707497755597504520) (lf 614443)) (node (lf 11879702673) (lf 7600815246673852039192) (lf 7748380193164053757978) (lf 11879702673)) (node (lf 112713566560397) (lf 7822320299542938452008) (lf 112713566560397) (lf 112713566560397)) (node (lf 15369543845) (lf 9372081032898448162936) (lf 15369543845) (lf 15369543845))) (node (node (lf 14228324501) (lf 3457357) (lf 738667311682322444) (lf 14228324501)) (node (lf 135802505322675) (lf 819741997224149020) (lf 945847186716180518) (lf 135802505322675)) (node (lf 1744981) (lf 9371846803936382615596) (lf 1744981) (lf 1744981)) (node (lf 13577380161132188991568) (lf 78070023462926) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 85837127663781805736280076) (lf 3539325) (lf 738668408912248846) (lf 85837127663781805736280076)) (node (lf 4094074925) (lf 918844280247222300) (lf 115455700910122) (lf 4094074925)) (node (lf 5973401625) (lf 7896134304032744914996) (lf 5973401625) (lf 5973401625)) (node (lf 140204310192311) (lf 1157559254988521498) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 57727649128485) (lf 7379481334988652527632) (lf 7748380189865518874644) (lf 57727649128485)) (node (lf 46734412161093) (lf 8855274911780210950174) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853205) (lf 9298122885732774887482) (lf 14832853205) (lf 14832853205)) (node (lf 139104127525053) (lf 945863682545041476) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 25840603766799) (lf 3522857) (lf 882780298319052808) (lf 25840603766799)) (node (lf 102266796671155) (lf 6862999526919656341528) (lf 909811792090808346) (lf 102266796671155)) (node (lf 8707854109071898083468) (lf 9371900844932887904296) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941739) (lf 1157532865501102088) (lf 1941739) (lf 1941739))) (node (node (lf 12282224791) (lf 3359067) (lf 1098955282677317644) (lf 12282224791)) (node (lf 3825639465) (lf 918826688060915740) (lf 9224254833649393369126) (lf 3825639465)) (node (lf 134704470319301) (lf 9371909854331165917228) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846315699) (lf 1157509776561881108) (lf 16846315699) (lf 16846315699))) (node (node (lf 87421577519247) (lf 9297843639466133225488) (lf 801718803695550478) (lf 87421577519247)) (node (lf 8523341883) (lf 1135023662652096540) (lf 945853783786176562) (lf 8523341883)) (node (lf 16711884953) (lf 7822257256844736544822) (lf 16711884953) (lf 16711884953)) (node (lf 136905775554745) (lf 1157560355171254308) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3959791659) (lf 9371783738148436525072) (lf 7748515297854340235284) (lf 3959791659)) (node (lf 5839069255) (lf 7896161313535881281566) (lf 5839069255) (lf 5839069255)) (node (lf 8523603999) (lf 8043744296414825070664) (lf 8523603999) (lf 8523603999)) (node (lf 17114783935) (lf 17247830086) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 91269532598408) (lf 3514795) (lf 141303753916520) (lf 91269532598408)) (node (lf 1062952877965025444) (lf 756688302966538264) (lf 693636808805924886) (lf 1062952877965025444)) (node (lf 972891882211803272) (lf 7822194198753371848744) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 729169) (lf 9372026965513663807564) (lf 729169) (lf 729169))) (node (node (lf 44531361898505) (lf 3522871) (lf 7231763265011608305676) (lf 44531361898505)) (node (lf 99517816152213) (lf 7527172385566955733016) (lf 90164651442212) (lf 99517816152213)) (node (lf 5436448785) (lf 7822230229749414133804) (lf 5436448785) (lf 5436448785)) (node (lf 132507057823917) (lf 738667307118895116) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7969822190145161576596) (lf 3457393) (lf 945832894541742092) (lf 7969822190145161576596)) (node (lf 67624193450035) (lf 819754091852234780) (lf 1125991174495862822) (lf 67624193450035)) (node (lf 65427317907539) (lf 9371900848231422787630) (lf 65427317907539) (lf 65427317907539)) (node (lf 136905641074869) (lf 141297311072278) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 29140078370853) (lf 6420178585559972954128) (lf 945833994053369870) (lf 29140078370853)) (node (lf 516145) (lf 6862972508620426952734) (lf 9224317900536851087428) (lf 516145)) (node (lf 121510733373595) (lf 8043744286519220420662) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067032763) (lf 4697964577) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 110512261177481) (lf 3211543) (lf 8707493781512778776584) (lf 110512261177481)) (node (lf 3288719405) (lf 6862900447727854010392) (lf 882787997316579350) (lf 3288719405)) (node (lf 59928551710733) (lf 7379517376979811090472) (lf 59928551710733) (lf 59928551710733)) (node (lf 2105553) (lf 9372081013107238862932) (lf 2105553) (lf 2105553))) (node (node (lf 7674638256168252850316) (lf 3260741) (lf 675616916899020812) (lf 7674638256168252850316)) (node (lf 30239992635415) (lf 8043744270026546003992) (lf 7748542328248197529636) (lf 30239992635415)) (node (lf 1522266157846528083) (lf 7600896322462261133356) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 17114734799) (lf 1157559254048997388) (lf 17114734799) (lf 17114734799))) (node (node (lf 14631026843) (lf 3506553) (lf 7453160223793056235534) (lf 14631026843)) (node (lf 138001260109979) (lf 1135007169977434140) (lf 115454224416810) (lf 138001260109979)) (node (lf 122609976631447) (lf 7822320306140008218676) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147447) (lf 1157532866709061658) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154452519) (lf 6641602564839673528336) (lf 693635711173345300) (lf 3154452519)) (node (lf 1548473) (lf 6863008537417445982238) (lf 1108015258624950342) (lf 1548473)) (node (lf 9224371956382669815962) (lf 7896125300132025040954) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732019261) (lf 909824992068845618) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 24740957921293) (lf 3473695) (lf 7231817306008113594376) (lf 24740957921293)) (node (lf 16174686381) (lf 6641602569237720039448) (lf 9224119719063502241818) (lf 16174686381)) (node (lf 130306155323589) (lf 7600977385056530694184) (lf 130306155323589) (lf 130306155323589)) (node (lf 860199) (lf 17247830049) (lf 860199) (lf 860199))) (node (node (lf 1237015) (lf 3162451) (lf 747674508655378444) (lf 1237015)) (node (lf 135801968320663) (lf 927828389891653660) (lf 1125991174495354918) (lf 135801968320663)) (node (lf 51132995510293) (lf 8043699245025388494892) (lf 51132995510293) (lf 51132995510293)) (node (lf 16175177937) (lf 945844441963970574) (lf 16175177937) (lf 16175177937))) (node (node (lf 34636696870935) (lf 3441023) (lf 7231871352502177021966) (lf 34636696870935)) (node (lf 8389107757) (lf 1135017065582231580) (lf 129749620686890) (lf 8389107757)) (node (lf 8120901705) (lf 8043735278220454035508) (lf 8120901705) (lf 8120901705)) (node (lf 1144050661371592886) (lf 747687708901818404) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 97318121824421) (lf 8043591143241168617488) (lf 882786895388819476) (lf 97318121824421)) (node (lf 178126521434181) (lf 7600959365160463040542) (lf 178126521434181) (lf 178126521434181)) (node (lf 16980353237) (lf 9298140900131284402234) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513899808129212) (lf 1098986069003108385) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10671497359) (lf 3391789) (lf 74773770354696) (lf 10671497359)) (node (lf 133053390700723) (lf 7896017195049270280216) (lf 1098962979258941466) (lf 133053390700723)) (node (lf 100948774286038799349235726) (lf 9298239969427482083368) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1925323) (lf 88519813693448) (lf 1925323) (lf 1925323))) (node (node (lf 1253401) (lf 3318163) (lf 801717706465624076) (lf 1253401)) (node (lf 8120639529) (lf 981877083783626780) (lf 1062940778772873254) (lf 8120639529)) (node (lf 119311307415701) (lf 9150666019036560490540) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727597867093) (lf 882786899482673172) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 122606218076303) (lf 774698303697944592) (lf 882783599270068238) (lf 122606218076303)) (node (lf 4228243487) (lf 1144031961552699420) (lf 909824988243640370) (lf 4228243487)) (node (lf 67626206978131) (lf 7527172402059630149686) (lf 67626206978131) (lf 67626206978131)) (node (lf 1153058410315055288) (lf 882796797234806822) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 24741897609229) (lf 9298059812248247402512) (lf 909808493555925012) (lf 24741897609229)) (node (lf 48933166964805) (lf 8043744273325080887326) (lf 48933166964805) (lf 48933166964805)) (node (lf 14967070879) (lf 9371927884122838220872) (lf 14967070879) (lf 14967070879)) (node (lf 2105473) (lf 141303753916486) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 40134926016521) (lf 3211529) (lf 1157560360003092588) (lf 40134926016521)) (node (lf 8707709976289488437388) (lf 819738698689249304) (lf 747680004334469142) (lf 8707709976289488437388)) (node (lf 120410416455883) (lf 7379481348182792060968) (lf 120410416455883) (lf 120410416455883)) (node (lf 1827037) (lf 9371900865823608832078) (lf 1827037) (lf 1827037))) (node (node (lf 82208726765350394861289480) (lf 3522875) (lf 8707502790911056789516) (lf 82208726765350394861289480)) (node (lf 134702591025317) (lf 9298059816646293913624) (lf 801730898323456036) (lf 134702591025317)) (node (lf 14027448525) (lf 9150395803058917769260) (lf 14027448525) (lf 14027448525)) (node (lf 139104127590605) (lf 88520081621004) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 2080612379) (lf 3178869) (lf 1107962482066784268) (lf 2080612379)) (node (lf 32439015923739) (lf 927840484519739420) (lf 97863514603562) (lf 32439015923739)) (node (lf 65426781003799) (lf 6863008549512073887796) (lf 65426781003799) (lf 65426781003799)) (node (lf 134705544077493) (lf 1062938032812687382) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 160532187676709) (lf 7600770206279531741200) (lf 1107963581578412046) (lf 160532187676709)) (node (lf 499761) (lf 8855220868584682405918) (lf 111057654333510) (lf 499761)) (node (lf 138003676356811) (lf 9372026953419035902006) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578660539) (lf 115459526115370) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 221197) (lf 3473689) (lf 7748272096877392019464) (lf 221197)) (node (lf 3288703017) (lf 8043492068447412797464) (lf 1098960780235685910) (lf 3288703017)) (node (lf 100344237589254090412032012) (lf 9371765736944066543656) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1990885) (lf 9372062999808240975958) (lf 1990885) (lf 1990885))) (node (node (lf 29139004497941) (lf 3211591) (lf 693631313126834188) (lf 29139004497941)) (node (lf 93696104730989123407855654) (lf 9371927857734559154200) (lf 9076743930354720194596) (lf 93696104730989123407855654)) (node (lf 120410953392339) (lf 8855274919476792344620) (lf 120410953392339) (lf 120410953392339)) (node (lf 17114685615) (lf 1157507577135939598) (lf 17114685615) (lf 17114685615))) (node (node (lf 15944730714125) (lf 3244411) (lf 9076473702282449567758) (lf 15944730714125)) (node (lf 1126004373065261210) (lf 927843783054671900) (lf 135247849635882) (lf 1126004373065261210)) (node (lf 9076798002144061571222) (lf 9371846808334429126708) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775538391) (lf 909811795781828634) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 11745435815) (lf 7600833256674315042832) (lf 738671707447132180) (lf 11745435815)) (node (lf 1515697) (lf 8043600158137004769310) (lf 1107996566927245386) (lf 1515697)) (node (lf 8389369947) (lf 7822347331036307374138) (lf 8389369947) (lf 8389369947)) (node (lf 114852675792889672121417788) (lf 1107983372787269665) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 112711552868493) (lf 3227941) (lf 6567779555349635563528) (lf 112711552868493)) (node (lf 1466419) (lf 7822194189957278826520) (lf 1107970178647670810) (lf 1466419)) (node (lf 121509793800333) (lf 9371864816135868874792) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121098345) (lf 1157506477221642248) (lf 8121098345) (lf 8121098345))) (node (node (lf 47832447049751) (lf 3293523) (lf 9076545758776975998988) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 1080950779503951900) (lf 8707664934791293583398) (lf 9076626847213796245654)) (node (lf 102762089264516544363790356) (lf 8043708252224643252268) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577896691) (lf 1157554856136638478) (lf 16577896691) (lf 16577896691))) (node (node (lf 52231030431771) (lf 684626310076760080) (lf 882783596853936142) (lf 52231030431771)) (node (lf 16980091067) (lf 963882476215304220) (lf 1099008059235991594) (lf 16980091067)) (node (lf 14564384969) (lf 9298122882434240004148) (lf 14564384969) (lf 14564384969)) (node (lf 66528440393817) (lf 90164651393057) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 101716168319113) (lf 7896026197850478526480) (lf 1098959680723828756) (lf 101716168319113)) (node (lf 125908377215173) (lf 7822338308443889827870) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376087631) (lf 9372062984415078187066) (lf 6376087631) (lf 6376087631)) (node (lf 14093889002893577470046) (lf 1157560357318737988) (lf 14093889002893577470046) (lf 14093889002893577470046)))) (node (node (node (lf 113810124972175) (lf 3359023) (lf 1125974681820938248) (lf 113810124972175)) (node (lf 64324987412501) (lf 6863008534118911098904) (lf 945840591123136538) (lf 64324987412501)) (node (lf 14966972619) (lf 9372080988917983051816) (lf 14966972619) (lf 14966972619)) (node (lf 68727060930605) (lf 1107974028146950152) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 84628054144109948558278664) (lf 3473761) (lf 8707745985290935238668) (lf 84628054144109948558278664)) (node (lf 12416639129) (lf 819749693805658140) (lf 7748542329347709157414) (lf 12416639129)) (node (lf 134705007206549) (lf 9372080991117006307372) (lf 134705007206549) (lf 134705007206549)) (node (lf 1675407239156768852) (lf 1157540562887917588) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 8191210140627843104918) (lf 837748699420655632) (lf 9224254820455253835790) (lf 8191210140627843104918)) (node (lf 12819325103) (lf 1144034160575987740) (lf 909834881834991684) (lf 12819325103)) (node (lf 52232909840411) (lf 9298059833138968330294) (lf 52232909840411) (lf 52232909840411)) (node (lf 69827377979451) (lf 909818394999078950) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 59926403915789) (lf 9371864802941729341456) (lf 1098959680724058132) (lf 59926403915789)) (node (lf 57729259970569) (lf 9371927861033094037534) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114587343) (lf 9372081006510169096264) (lf 17114587343) (lf 17114587343)) (node (lf 1056881) (lf 111061479784522) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 10268844169) (lf 3408145) (lf 1157562559563251828) (lf 10268844169)) (node (lf 11142112670088899641358) (lf 927825091356753944) (lf 9076545764274534137878) (lf 11142112670088899641358)) (node (lf 1053962173398221003) (lf 6715425583125804515368) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1826977) (lf 9372081009808703979598) (lf 1826977) (lf 1826977))) (node (node (lf 82209907429036952849055752) (lf 3440961) (lf 7231790286609372577804) (lf 82209907429036952849055752)) (node (lf 134702322458773) (lf 7896125281440327368728) (lf 7748515306650433257508) (lf 134702322458773)) (node (lf 14027432137) (lf 7527091331768779194412) (lf 14027432137) (lf 14027432137)) (node (lf 9298240007368016167116) (lf 1157540562351046668) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 6107144219) (lf 3309941) (lf 7453151216593801478158) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 1135006070465789980) (lf 909834881834975274) (lf 94905178124558541550665754)) (node (lf 103367511432038939215151174) (lf 7896026217641687826484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9150688575524852891828) (lf 1157560354231730198) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 125906229502117) (lf 9150296708473952649232) (lf 9076897040647423164430) (lf 125906229502117)) (node (lf 401441) (lf 6862999530218191224862) (lf 1062964968028782662) (lf 401441)) (node (lf 120410684874907) (lf 7822320309438543102010) (lf 120410684874907) (lf 120410684874907)) (node (lf 9372081034555501134010) (lf 17247830058) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 352271) (lf 3391773) (lf 9076437670186895654920) (lf 352271)) (node (lf 7583703081) (lf 6420223625954293252120) (lf 6567788572444494970906) (lf 7583703081)) (node (lf 130306155323595) (lf 7896044225443127574568) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906676933) (lf 9372081016405773746266) (lf 15906676933) (lf 15906676933))) (node (node (lf 1243039680132481045) (lf 3457353) (lf 6125057699778824273932) (lf 1243039680132481045)) (node (lf 135802102669491) (lf 756691601501437980) (lf 801731996492840998) (lf 135802102669491)) (node (lf 119861130461395) (lf 7896107278036934131756) (lf 119861130461395) (lf 119861130461395)) (node (lf 131957100495022) (lf 88520215838734) (lf 131957100495022) (lf 131957100495022))) (node (node (lf 51129237069837) (lf 3416479) (lf 693632412638461966) (lf 51129237069837)) (node (lf 4094124085) (lf 1080966172666970140) (lf 1062960569982205994) (lf 4094124085)) (node (lf 1777753) (lf 8043699249423435006004) (lf 1777753) (lf 1777753)) (node (lf 136905775308983) (lf 141297579786266) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1384489) (lf 8855211853688846254096) (lf 9224110708565712601108) (lf 1384489)) (node (lf 2105521) (lf 7600896314765679738910) (lf 2105521) (lf 2105521)) (node (lf 6241820701) (lf 8043735281518988918842) (lf 6241820701) (lf 6241820701)) (node (lf 139105067180221) (lf 141300398080068) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13691617421) (lf 3211559) (lf 747672309632122888) (lf 13691617421)) (node (lf 168229171806259) (lf 7379481339386699038744) (lf 7453367395972985421850) (lf 168229171806259)) (node (lf 8117504253868195217548) (lf 9371873823335123632168) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528037642313) (lf 74775448076296) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 118208171548823) (lf 3539285) (lf 909804095509184524) (lf 118208171548823)) (node (lf 3825655861) (lf 774711497837576220) (lf 882796793409601574) (lf 3825655861)) (node (lf 134704738771155) (lf 9371900847131911159852) (lf 134704738771155) (lf 134704738771155)) (node (lf 16846348531) (lf 1157560353694859278) (lf 16846348531) (lf 16846348531))) (node (node (lf 86441664234464075638292494) (lf 7526956208386795044880) (lf 78072305238030) (lf 86441664234464075638292494)) (node (lf 1564735) (lf 981897974504865820) (lf 882803388197666866) (lf 1564735)) (node (lf 16711885013) (lf 9372062981116543303732) (lf 16711885013) (lf 16711885013)) (node (lf 113643749955258445950812216) (lf 90170758856740) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 828759099802173576) (lf 7600896307069098344464) (lf 801722104512135188) (lf 828759099802173576)) (node (lf 125358017413317) (lf 9371864810638310735902) (lf 125358017413317) (lf 125358017413317)) (node (lf 8523604055) (lf 8855392028460266979400) (lf 8523604055) (lf 8523604055)) (node (lf 14093889002893308837950) (lf 115459526115398) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 13892968591) (lf 3277107) (lf 1062924286098456584) (lf 13892968591)) (node (lf 93091568025198314593337364) (lf 8043600154838469885976) (lf 6567788577942053109796) (lf 93091568025198314593337364)) (node (lf 999913480378728590) (lf 7600842279266732589100) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1639371844329504812) (lf 1157503178955145228) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 84122774184073) (lf 3178861) (lf 1062926485121712140) (lf 84122774184073)) (node (lf 16711622837) (lf 927836086473162780) (lf 945847188192903206) (lf 16711622837)) (node (lf 9003002018649834406036) (lf 9371765740242601426990) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641320661) (lf 1157559254585868308) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 270367) (lf 954842291477118992) (lf 1062927584633339918) (lf 270367)) (node (lf 12819292319) (lf 8043537107742221467678) (lf 1098986069003124804) (lf 12819292319)) (node (lf 67626072694811) (lf 7896125297933001785398) (lf 67626072694811) (lf 67626072694811)) (node (lf 1702428837122097210) (lf 1062940782329954342) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 97318390243469) (lf 9371900831738748370960) (lf 945837292588253204) (lf 97318390243469)) (node (lf 99135754527527676485861384) (lf 9298275992726942973982) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 778329) (lf 9298113888429124780108) (lf 778329) (lf 778329)) (node (lf 2105585) (lf 1157554860700041298) (lf 2105585) (lf 2105585)))))) (node (node (node (node (node (lf 1237135) (lf 3416479) (lf 141303082745960) (lf 1237135)) (node (lf 130303739076749) (lf 9372062961325334003728) (lf 1125981278891212820) (lf 130303739076749)) (node (lf 114362699776136) (lf 6862963506918730334248) (lf 114362699776136) (lf 114362699776136)) (node (lf 761937) (lf 9371909871923351961676) (lf 761937) (lf 761937))) (node (node (lf 26939175854093) (lf 3506485) (lf 5682236762817187397644) (lf 26939175854093)) (node (lf 103915996995749) (lf 7896044216647034552344) (lf 8707610890496253411364) (lf 103915996995749)) (node (lf 5436465169) (lf 7379508371979579588652) (lf 5436465169) (lf 5436465169)) (node (lf 130307900154029) (lf 1157507577001721868) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 119309428007061) (lf 3375473) (lf 909804097522712588) (lf 119309428007061)) (node (lf 33539064487979) (lf 837765192095219740) (lf 1062940778773151782) (lf 33539064487979)) (node (lf 48934106587207) (lf 7822338317239982850094) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028053) (lf 141297310842902) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1319065) (lf 1134986279256293392) (lf 909805197034340366) (lf 1319065)) (node (lf 9371806279240076607646) (lf 7600833264370896437278) (lf 9224281871739832057924) (lf 9371806279240076607646)) (node (lf 121510733439179) (lf 7896161326730020814902) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067229403) (lf 97867339808810) (lf 139105067229403) (lf 139105067229403)))) (node (node (node (lf 13490266249) (lf 3178773) (lf 630578717441228808) (lf 13490266249)) (node (lf 12819226767) (lf 1143997876691763224) (lf 1107967979624415254) (lf 12819226767)) (node (lf 1679437) (lf 8043591156435308150824) (lf 1679437) (lf 1679437)) (node (lf 1777873) (lf 9372026969911710318676) (lf 1777873) (lf 1777873))) (node (node (lf 114908697043081) (lf 3178821) (lf 9224038646573628030988) (lf 114908697043081)) (node (lf 9002857884217955877012) (lf 8043735262827291246616) (lf 1062939679261245476) (lf 9002857884217955877012)) (node (lf 16174948497) (lf 9371765739143089799212) (lf 16174948497) (lf 16174948497)) (node (lf 9298240007367613317292) (lf 1062926485121409036) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 6107389979) (lf 3424633) (lf 675618012249899022) (lf 6107389979)) (node (lf 105015911276699) (lf 954863182198259740) (lf 1107993268392067114) (lf 105015911276699)) (node (lf 119311441748119) (lf 7896044232040197341236) (lf 119311441748119) (lf 119311441748119)) (node (lf 69827109511255) (lf 801729254693158938) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 125356406571173) (lf 7600815242275805528080) (lf 675621314945531924) (lf 125356406571173)) (node (lf 1564849) (lf 8043591150937750011934) (lf 134148204068934) (lf 1564849)) (node (lf 9224371956933029675162) (lf 9371846811632964010042) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 137449758998570) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1155085) (lf 3359007) (lf 9002677715489687502856) (lf 1155085)) (node (lf 16174686383) (lf 7822176175558769311768) (lf 747682207518474266) (lf 16174686383)) (node (lf 130306960629963) (lf 7896107275837910876200) (lf 130306960629963) (lf 130306960629963)) (node (lf 1099008066820014244) (lf 88520082333708) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 116560313385109) (lf 3490125) (lf 8707601870102859120652) (lf 116560313385109)) (node (lf 135801968418983) (lf 837756396002066460) (lf 91266444771366) (lf 135801968418983)) (node (lf 64327135158341) (lf 7600977387255553949740) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577380161132188794928) (lf 88520216068110) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 85837127663781805736230924) (lf 3359103) (lf 738668411193950222) (lf 85837127663781805736230924)) (node (lf 4094074909) (lf 954873077803057180) (lf 1062964968028782634) (lf 4094074909)) (node (lf 5973385289) (lf 8043708256622689763380) (lf 5973385289) (lf 5973385289)) (node (lf 1144050661371822294) (lf 1107974029354909722) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 57727112224777) (lf 7379508356586416799760) (lf 747678908983590932) (lf 57727112224777)) (node (lf 1459212463857270853) (lf 9150422816960100646942) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832853197) (lf 9371909862027747311674) (lf 14832853197) (lf 14832853197)) (node (lf 9445872513900345131228) (lf 1157540566109143108) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 43432789811215) (lf 3162411) (lf 74771488653320) (lf 43432789811215)) (node (lf 1089973376620331187) (lf 7379508360984463310872) (lf 945840589646643226) (lf 1089973376620331187)) (node (lf 1695823) (lf 8043744278822639026216) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 141296371548168) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429708439) (lf 3391835) (lf 1107962482066276364) (lf 14429708439)) (node (lf 3825639449) (lf 927833887449874460) (lf 909818389160575014) (lf 3825639449)) (node (lf 117112149942421) (lf 8855419034664868462636) (lf 117112149942421) (lf 117112149942421)) (node (lf 16309182643) (lf 747686058761961492) (lf 16309182643) (lf 16309182643))) (node (node (lf 105014032031895) (lf 9371630615761105649680) (lf 801718805977251854) (lf 105014032031895)) (node (lf 4228309039) (lf 1144030862041055260) (lf 97863514767410) (lf 4228309039)) (node (lf 9150562459341049888920) (lf 7896044233139708969014) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1153058410315284696) (lf 91262283989025) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1342104577880981547) (lf 7527172381168909221904) (lf 9002893894868871446548) (lf 1342104577880981547)) (node (lf 1468220762757857351) (lf 8043735266125826129950) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967070935) (lf 9298122893429356281928) (lf 14967070935) (lf 14967070935)) (node (lf 140204310257855) (lf 141303082745926) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 1122313) (lf 3547567) (lf 137449758998632) (lf 1122313)) (node (lf 1062946280693858444) (lf 774702701744455704) (lf 693636810684973078) (lf 1062946280693858444)) (node (lf 1663051) (lf 7895981175048344272936) (lf 1663051) (lf 1663051)) (node (lf 729121) (lf 9372062994310682837068) (lf 729121) (lf 729121))) (node (node (lf 26939175837705) (lf 3359035) (lf 639588117598289932) (lf 26939175837705)) (node (lf 134702322573477) (lf 7822320290746845429784) (lf 909817289648717860) (lf 134702322573477)) (node (lf 7583965257) (lf 7896017206044386557996) (lf 7583965257) (lf 7583965257)) (node (lf 139104396091597) (lf 738678858970333196) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7969822190145161576584) (lf 3482023) (lf 8707809035685718540300) (lf 7969822190145161576584)) (node (lf 34638576050203) (lf 837768490630152220) (lf 882803388063301674) (lf 34638576050203)) (node (lf 52232641470487) (lf 9372026949020989390894) (lf 52232641470487) (lf 52232641470487)) (node (lf 139104664461525) (lf 909815645481811990) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1315079681447624741) (lf 6641539514444890226704) (lf 9002956941965119864846) (lf 1315079681447624741)) (node (lf 516129) (lf 7379481342685233922078) (lf 1107993268392362052) (lf 516129)) (node (lf 138003542139035) (lf 9150548930943806783542) (lf 138003542139035) (lf 138003542139035)) (node (lf 140204578857179) (lf 10805100586) (lf 140204578857179) (lf 140204578857179)))) (node (node (node (lf 110512261243017) (lf 3375385) (lf 639585916695986184) (lf 110512261243017)) (node (lf 3288719401) (lf 7600770210677578252312) (lf 909809593067552790) (lf 3288719401)) (node (lf 44535388872717) (lf 7527091329569755938856) (lf 44535388872717) (lf 44535388872717)) (node (lf 1712289) (lf 9298140915524447191126) (lf 1712289) (lf 1712289))) (node (node (lf 7674638256168252850312) (lf 3293509) (lf 6125012663782550487052) (lf 7674638256168252850312)) (node (lf 65424633258023) (lf 9298122867041077215256) (lf 909817291662245924) (lf 65424633258023)) (node (lf 185823237144659) (lf 7822257251347178405932) (lf 185823237144659) (lf 185823237144659)) (node (lf 17114734767) (lf 1157560353560641548) (lf 17114734767) (lf 17114734767))) (node (node (lf 119859250970779) (lf 3539321) (lf 675618016410648590) (lf 119859250970779)) (node (lf 855787295844221082) (lf 1144014369366392860) (lf 6979895338) (lf 855787295844221082)) (node (lf 135804116164759) (lf 7896107282434980642868) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440148023) (lf 88521021374490) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 3691323431) (lf 6862963493724590800912) (lf 9076491719979493965844) (lf 3691323431)) (node (lf 1548465) (lf 7379517371482252951582) (lf 1108019656671526982) (lf 1548465)) (node (lf 1810525) (lf 8043699252721969889338) (lf 1810525) (lf 1810525)) (node (lf 68727329366077) (lf 141299190399026) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 42333143965709) (lf 3490079) (lf 693629114103578632) (lf 42333143965709)) (node (lf 11879653521) (lf 6715389545532692463640) (lf 801725399423074330) (lf 11879653521)) (node (lf 114912724033677) (lf 7822338313941447966760) (lf 114912724033677) (lf 114912724033677)) (node (lf 974919) (lf 725156514947497992) (lf 974919) (lf 974919))) (node (node (lf 30238650343447) (lf 3195219) (lf 7453232280287582666764) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 954849988058529820) (lf 7231925408891845099558) (lf 7010591510958326464662)) (node (lf 64327672045589) (lf 9371864818334892130348) (lf 64327672045589) (lf 64327672045589)) (node (lf 16175177905) (lf 1157540562485264398) (lf 16175177905) (lf 16175177905))) (node (node (lf 52228882915351) (lf 3473791) (lf 747675608167006222) (lf 52228882915351)) (node (lf 8389107741) (lf 1144024264971190300) (lf 134148204068906) (lf 8389107741)) (node (lf 5973286937) (lf 9298113875234985246772) (lf 5973286937) (lf 5973286937)) (node (lf 1144050111280234678) (lf 90162772344865) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 101716168335525) (lf 9371756716550672252944) (lf 81368558419988) (lf 101716168335525)) (node (lf 178126521466949) (lf 7896107270340352737310) (lf 178126521466949) (lf 178126521466949)) (node (lf 16980353229) (lf 9371927876426256826426) (lf 16980353229) (lf 16980353229)) (node (lf 9445872510601273245884) (lf 1157559257807093828) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 11745239183) (lf 3457325) (lf 1062924286098227208) (lf 11745239183)) (node (lf 1482805) (lf 8043591147639215128600) (lf 1107970178647900186) (lf 1482805)) (node (lf 12322848423588720623630) (lf 9372026945722454507560) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16846250187) (lf 141296371826696) (lf 16846250187) (lf 16846250187))) (node (node (lf 13745439023113) (lf 3375457) (lf 9224173754562449391628) (lf 13745439023113)) (node (lf 8120639513) (lf 1134999473395925020) (lf 1098969576328708134) (lf 8120639513)) (node (lf 134704738771093) (lf 9372026947921477763116) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727597867061) (lf 141297176854548) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 122608365592731) (lf 783705503086903312) (lf 8707745986390446866446) (lf 122608365592731)) (node (lf 8523341871) (lf 1080983764853276700) (lf 9076743938051301589042) (lf 8523341871)) (node (lf 67626206978075) (lf 7822320307239519846454) (lf 67626206978075) (lf 67626206978075)) (node (lf 1153058410180837560) (lf 91264163037217) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 59926403964965) (lf 9371846788543219826704) (lf 945837291111759892) (lf 59926403964965)) (node (lf 57729259987013) (lf 8855419026968287068190) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967038159) (lf 9298239987019668127816) (lf 14967038159) (lf 14967038159)) (node (lf 1056895) (lf 141304022384710) (lf 1056895) (lf 1056895))))) (node (node (node (node (lf 40134926082057) (lf 3293449) (lf 1126029660020228204) (lf 40134926082057)) (node (lf 1433647) (lf 837753097467166744) (lf 747680006213517334) (lf 1433647)) (node (lf 129206509478091) (lf 7527055300772736909352) (lf 129206509478091) (lf 129206509478091)) (node (lf 1827033) (lf 9371927887421373104206) (lf 1827033) (lf 1827033))) (node (node (lf 82209907356971112272592904) (lf 3350935) (lf 9002650696090946486284) (lf 82209907356971112272592904)) (node (lf 134702591025301) (lf 9371846792941266337816) (lf 7748434241857140441124) (lf 134702591025301)) (node (lf 14027448521) (lf 9371756731943835041836) (lf 14027448521) (lf 14027448521)) (node (lf 139104127590573) (lf 882794047046451212) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 32437673631771) (lf 3195253) (lf 9224434963340837355532) (lf 32437673631771)) (node (lf 67623924949035) (lf 954862082686615580) (lf 1062947375842476074) (lf 67623924949035)) (node (lf 65427317907527) (lf 7379517383576880857140) (lf 65427317907527) (lf 65427317907527)) (node (lf 9298276040563618513108) (lf 1157554856673509398) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 99517413531813) (lf 7895918111459421437968) (lf 1125977980356329486) (lf 99517413531813)) (node (lf 466993) (lf 9150368773764572102686) (lf 1107996566926999622) (lf 466993)) (node (lf 122610245001371) (lf 9372062982216054931510) (lf 122610245001371) (lf 122610245001371)) (node (lf 138005018534075) (lf 141301337702442) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 352269) (lf 3490073) (lf 639585920856735752) (lf 352269)) (node (lf 3288702993) (lf 8855148807692109463576) (lf 1107967979624644630) (lf 3288702993)) (node (lf 100344827939109294114947084) (lf 7379535391378320605224) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1990891) (lf 9372081014206750490710) (lf 1990891) (lf 1990891))) (node (node (lf 46731190542357) (lf 3375433) (lf 693631315408535564) (lf 46731190542357)) (node (lf 93696104730989123407855638) (lf 9372026936926361485336) (lf 9224317882944665042980) (lf 93696104730989123407855638)) (node (lf 133605092925651) (lf 9371783753541599313964) (lf 133605092925651) (lf 133605092925651)) (node (lf 17114456239) (lf 725164211931660302) (lf 17114456239) (lf 17114456239))) (node (node (lf 33537051025429) (lf 3277179) (lf 9224047654872394416142) (lf 33537051025429)) (node (lf 1126003273486450842) (lf 954865381221548060) (lf 137447141326890) (lf 1126003273486450842)) (node (lf 1108004270019068054) (lf 7600977391653600460852) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905775538359) (lf 945844442769276954) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 12282306727) (lf 7822194185559232315408) (lf 7748371182666264117268) (lf 12282306727)) (node (lf 1515681) (lf 8855256897381701435422) (lf 1515681) (lf 1515681)) (node (lf 6241869853) (lf 7896134307331279798330) (lf 6241869853) (lf 6241869853)) (node (lf 114852675792886373586534460) (lf 1125997774183022642) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11543904397) (lf 3260709) (lf 9002749773083725561864) (lf 11543904397)) (node (lf 32439284441139) (lf 7895981166252251250712) (lf 801725400765317146) (lf 32439284441139)) (node (lf 130305886822541) (lf 7822347321140702724136) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584161865) (lf 725164211529007112) (lf 7584161865) (lf 7584161865))) (node (node (lf 1252047979033067543) (lf 3342675) (lf 801717702841679884) (lf 1252047979033067543)) (node (lf 9076653869361651826838) (lf 1116979577059786780) (lf 9076599816266155704358) (lf 9076653869361651826838)) (node (lf 102762974726248130400632852) (lf 9371873825534146887724) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16846332147) (lf 1098966829294845966) (lf 16846332147) (lf 16846332147))) (node (node (lf 34636696838159) (lf 5829855753602429288464) (lf 78070023536654) (lf 34636696838159)) (node (lf 12685058221) (lf 981896874993221660) (lf 1108015258624950314) (lf 12685058221)) (node (lf 16711885015) (lf 9371909858729212428340) (lf 16711885015) (lf 16711885015)) (node (lf 66528440393785) (lf 141298250596388) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 6789194545579406164104) (lf 9371765723749927010320) (lf 7231925398996240449556) (lf 6789194545579406164104)) (node (lf 125908377247941) (lf 7896125284738862252062) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523604059) (lf 9298077857433082495048) (lf 8523604059) (lf 8523604059)) (node (lf 14093889002893577470014) (lf 1126007667169984545) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 113811198713999) (lf 3522863) (lf 9002812823478508863496) (lf 113811198713999)) (node (lf 64324987297813) (lf 7527091320773662916632) (lf 1098962979259219994) (lf 64324987297813)) (node (lf 122609439694991) (lf 6641611587432091074604) (lf 122609439694991) (lf 122609439694991)) (node (lf 62129722466349) (lf 1157560353292206088) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 84628054252200188107210772) (lf 3490145) (lf 909804095509413900) (lf 84628054252200188107210772)) (node (lf 16711622839) (lf 837764092583575580) (lf 909818391173873702) (lf 16711622839)) (node (lf 134704470204565) (lf 7527082325669036064814) (lf 134704470204565) (lf 134704470204565)) (node (lf 1675405039931916340) (lf 88520618999828) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 8191210140627843104910) (lf 900799095143366672) (lf 909805195021041678) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 1144046255204073500) (lf 945863679390826564) (lf 12819325087)) (node (lf 67626341195803) (lf 9371846809433940754486) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727731871803) (lf 945847192018108454) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 90671650296583557193433100) (lf 8043708236831480463376) (lf 1107966880113016852) (lf 90671650296583557193433100)) (node (lf 99135754527527676485877828) (lf 9150666011339979096094) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 14966972575) (lf 9371873843126332932172) (lf 14966972575) (lf 14966972575)) (node (lf 2105599) (lf 141300801011786) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 11342585993) (lf 3440913) (lf 1157562559697469558) (lf 11342585993)) (node (lf 11879702695) (lf 954846689523630104) (lf 82468070047766) (lf 11879702695)) (node (lf 119860593524939) (lf 7379508369780556333096) (lf 119860593524939) (lf 119860593524939)) (node (lf 1810649) (lf 9298122900026426048596) (lf 1810649) (lf 1810649))) (node (node (lf 79724190736521) (lf 3473729) (lf 666609715362562060) (lf 79724190736521)) (node (lf 6936804533563976614036) (lf 8043699234030272217112) (lf 9002893903664964468772) (lf 6936804533563976614036)) (node (lf 16174948557) (lf 7600878308063751618604) (lf 16174948557) (lf 16174948557)) (node (lf 9298240007368016167084) (lf 76972793536524) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 50031738724379) (lf 3342709) (lf 666610817155891214) (lf 50031738724379)) (node (lf 94905178124558541550600218) (lf 1144013269854748700) (lf 945863679390810154) (lf 94905178124558541550600218)) (node (lf 103366625961301253300994070) (lf 9371765743541136310324) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9298262528114529304756) (lf 1125988427595989014) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 98967590600869) (lf 9297870661063897497616) (lf 9224470993237368012814) (lf 98967590600869)) (node (lf 1056817) (lf 7527082316872943042590) (lf 1098993765584617542) (lf 1056817)) (node (lf 138003407855771) (lf 7896107285733515526202) (lf 138003407855771) (lf 138003407855771)) (node (lf 9372081034555501002938) (lf 141303082745898) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 614415) (lf 3440925) (lf 9224011622776840503304) (lf 614415)) (node (lf 7583703057) (lf 6641584554839210524696) (lf 7231871359099246788634) (lf 7583703057)) (node (lf 114912724082829) (lf 8043618178033072422952) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676901) (lf 9298276037806919712880) (lf 15906676901) (lf 15906676901))) (node (node (lf 1243039680132513813) (lf 3490121) (lf 7231862344203410636812) (lf 1243039680132513813)) (node (lf 135802102669479) (lf 774706000279355420) (lf 882796790993469478) (lf 135802102669479)) (node (lf 133055269994707) (lf 8043681230626878980140) (lf 133055269994707) (lf 133055269994707)) (node (lf 139654084542638) (lf 141296773971982) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 85835946946058649289785356) (lf 3441021) (lf 693632414920163342) (lf 85835946946058649289785356)) (node (lf 4094124077) (lf 1116994970222805020) (lf 1098989367538040874) (lf 4094124077)) (node (lf 5973401685) (lf 9298077846437966217268) (lf 5973401685) (lf 5973401685)) (node (lf 140204310421719) (lf 1062938033081122842) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 22542605918217) (lf 9150359758868735950864) (lf 747678904822841364) (lf 22542605918217)) (node (lf 2105505) (lf 7822257243650597011486) (lf 2105505) (lf 2105505)) (node (lf 8389369933) (lf 9298113878533520130106) (lf 8389369933) (lf 8389369933)) (node (lf 139105067049149) (lf 909834887673495620) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 112161729937549) (lf 3424553) (lf 747672311913824264) (lf 112161729937549)) (node (lf 102816619602099) (lf 7527055291976643887128) (lf 7748515301152875118618) (lf 102816619602099)) (node (lf 8707800064226900869260) (lf 7896161319033439420456) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66528037642281) (lf 141296371318792) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12282175639) (lf 3359063) (lf 945832893065019404) (lf 12282175639)) (node (lf 3825655849) (lf 783718697226534940) (lf 8707745999584586399782) (lf 3825655849)) (node (lf 119311307530389) (lf 8043744281021662281772) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577880275) (lf 1157562552718147598) (lf 16577880275) (lf 16577880275))) (node (node (lf 86441664369572614550798358) (lf 7600743184681767469072) (lf 1062927584633110542) (lf 86441664369572614550798358)) (node (lf 4228341815) (lf 1144027563506122780) (lf 7748515314347014651954) (lf 4228341815)) (node (lf 14564368537) (lf 9372080995515052818484) (lf 14564368537) (lf 14564368537)) (node (lf 113643749955258445145505848) (lf 141298250874916) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 828759099802157192) (lf 7896044212248988041232) (lf 9002812830075578630164) (lf 828759099802157192)) (node (lf 125358554284229) (lf 8043708244528061857822) (lf 125358554284229) (lf 125358554284229)) (node (lf 6376054815) (lf 9150539933640156676168) (lf 6376054815) (lf 6376054815)) (node (lf 17114816759) (lf 141301337702470) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 113811198828687) (lf 3309875) (lf 1098953083654291464) (lf 113811198828687)) (node (lf 93091568025198314593222676) (lf 9371765728147973521432) (lf 7231871364596804927524) (lf 93091568025198314593222676)) (node (lf 1712209) (lf 7822203208151649861676) (lf 1712209) (lf 1712209)) (node (lf 1639378441399271468) (lf 725160913262510092) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 101715094462613) (lf 3244397) (lf 1098955282677547020) (lf 101715094462613)) (node (lf 12416524441) (lf 954857684640038940) (lf 8707809049979369701414) (lf 12416524441)) (node (lf 9002984002601856041108) (lf 7822257252446690033710) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664576213) (lf 725164212468531222) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 270365) (lf 963849490866077712) (lf 1098956382189174798) (lf 270365)) (node (lf 17114325175) (lf 9371702681051725103134) (lf 1107993268392083524) (lf 17114325175)) (node (lf 67626072629275) (lf 8043699250522946633782) (lf 67626072629275) (lf 67626072629275)) (node (lf 1702429936633724986) (lf 1157554857747251238) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 130304007577765) (lf 8043744265628499492880) (lf 9002956945263654748180) (lf 130304007577765)) (node (lf 114912455598217) (lf 9372062969021915398174) (lf 114912455598217) (lf 114912455598217)) (node (lf 778321) (lf 9371900864724097204300) (lf 778321) (lf 778321)) (node (lf 3187075) (lf 1098993765584617505) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p37404 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12dc3fb94db165e534433887f70ff6365c3fe8d950ff236643f68629077e0ee42e1834f0f6e518c49d839705da0bbc4038c3514fe242408886cb005e123c6bb54db8fee1fec6cb87f91b3218a431186eb0dda13f46c55463869e170c3b087b710b72494402c93d127512de3fe87f929a219c43fb87fb1b2e36546cc87ed100a30d4176823d10b612dc3b08925124e201c404893b12161b2c30387b7069e2cba25bc4b701661fdc3fd8d970aa2531c53f485b896e02cc33287f90fee1fec6cb8d9907720ecc37586ef1a3e216c15144b78fee1fec6cb8805186a0bb425487fd0ff2199434e869f29a236643f68629077e0ee4a318d8b29b6537c25b87610dde347ca708e6f29ba275c0088a7f01820442a6ec62d077e0ef4a6e54e18fee1ff46ca823d0ff6365c17694d10ce21fb400781cb10be2184404880b121620d43658611091e124c07d8d7713ae00ac53f44b78fda1fe43fb8d990ff6365ca6884a9100a30d417694631b1619942a18d91096e18e2a6fc7f70ffa365411e87fb1b2e0bb43fc86650d3a1a7ca6886710fda18b41df83bd124e24ac404880b1216218436581cb0926003c4eb94dd80aa02c2a31c6ed0a9216ec3b084d728c62492a6dc7fd0ff2199434e84270d3e07a4a6887f70ff6365c6cc8d8b1df213a4273900b1f921bbca6bc3cf11624f840ca48058cca5354a6b418f9ebe3f24402818ea9b32164457c8ed115d535e3fb87fd0ff2199434f83b929ae347ca19885b8dce18e2402c85b100a0f3aa6bc7f70ff6365c3fc94d11b321bbc80554d58db218e2a69c80f107153463fb87fb1b2e1ff432a8d94a99f001ca0854cd881a077c6bb80171869532e332869ea9931b9c13654c78c520efc1dc94c5821a000c08854c38dca0cb413654c18c6a09b29dfc6430db64efaa5fc7fd0ff2199434e54bd865a04aa409c931102552ee1de83ab0016001c11454b984ee0652a5bc579096152d63fe87f70c661ae2a59c7f70bea18c2a58c5b70ba6517aa57c249032e075aa56c7f30a86174c30954ab8a861fcc17183670e5e52a61d0875f28da2272a53c49d2859517ea35814683b707740ed824928bd51e630d87f728f152961d5861b02ed528e370826ca8cb184ca3284d8a93f1fbc2d887790c26527c3ec54a18c265004a4fd45511dd5276441827e928f20444a39400a937515ca015499928e252449c549789ee031aa2dc37b28b52f365e685a4a92b19140d2549387a20322a48c06900ce28a2681c4970bd252146818631082a523e2ad83e08da71ff425186d2a91b186c30e83c0a9171b74169548987a2172c22e54878ffa1b4aa42c5c50b8e0f82a41c41508f92986517806514c1520644d83a0a8ff080c0d34d03892e11f25e6c4bd097e1b8c2d44b8f979a01a40338b8e979b2f340328d02a8af515c1d0547d832e077aa3dc515056229eaa3cc47d0cda1aeaa3bc2cf05ae51d6370826aa8b7516c13586e1036e0b5aa39d455107551c62a1946aa8df203c47d545b83660b3a9e6c36b28b520b69e6882ca8db2024493546b8c2620f449e88f0a8cf16c4a334ee99dd204faa34c93d10d9519e2e99466a89f0d7ca2754678a7e12ac30984d528cb23c4a31c93d11b123de40688f70c25518630b847ca8bf190c0d3545d8b7e19e40fd843910e2231e47c88c6a8b70b74398945987425004a2bc89928ab25244a35453926620b295bd2b70af64ac2a27c33d05ba095c1d0944f04f1514649e8882a89f220c49e889aa89b15843b6544b8cce1a92a24c4f70541511e19482c10dca09b2a22c6670d41510e32281a6a8830d4c135543f830e504431483c0a87b115c106543b828e50e613f883f286f24a444254358dba18e2a19c19728630d5c15054178cce505aa17c63f0c8a116a084c187021105c60c28170a85b0f442064ee990860e8440688a08fc3088c3f086c09dcf3b9c77483c0a857173c3e754298fc21aea7b5cf691ed60f02a13c7e10f3950963378638a8470bd4061542186e60cbaa0fc293039e0692a0dc0c328360322a0ec2ff2837157ca085419851a030aa0bc63d0c7150563728638a827061c2b1810ea823061c08747dd869e4ffa287c7ef0bba1f72285c50f0a16184aa07c6e52815223e4a4888ea81b19b4212540b8cd618e2a04c7df0e9d10d62088434a80f1f7c33586b8a80b23144878840a8071fbc2f087dca8031fbc3ee53ff8fe2170c1d0814711364ff649e883ca7f71fd436493f987422434487889ea7ef139c26053f58dbe130a9f9c93d121123464688935924224d29f8c1e900ad4fbe3218638a7db1b8431c53eb8dc209a246fc94911bd23564a488ca900712c446a86f91006247247ec93111f94fa6322828d034d4f9e14e81a68c13220c44288071012226c41f83a10c12051a9f2c1a90ffa1fdc1de83ab0cd61ae435d807d0451201640288b0a7c71b8c31c53e1900a216a9eac7fd0ff24f529efc44507c14f769de88cc904f24c441353db84b64f4425853d991da23529ebc90511a54f56221869ca7a712cc12e93d191aa23b443f53cfa036131c7ea53cd926621ea9e5c135017d4f2643c88539262214a9e3c27304b54f163fd87f909d21c5a9e1c90510f94f0601080aea77f1fec3fc828f0e314ef649888a6916b24cc45a4869924221a29ddc747059214ca42ec93310b94ee6247823d0cc21b229dbc1b303b1) (ReplayFast.packedGroup 6 0x29fc1e98d770c5a0efc1de800f002602c44eb415b8fee1ff46ca83d31aee123c3fd8d970cba1fe46cc84b7194e19d43f682390d96243440588f5113e242c40488331212201c436883d031e0fdc80986ef1a3e0d343aa8a7f05de06042a683b9076607ec0c582a9016603dc0ad8b2e896f1fdc3fe8d950ff6365c1e98d770cba0fdc3fc8d99096e1d5a430c3c30166140a25bc7f70ff6365c3aa8a7f05de06041e98d770a9a1ff46ca848f293a21840238055165e275c11f84b7103a207c41088071012202c41e8833113e23d40ad80f890c352743fb87fb1b2e1fe46cc88610dde347c3aa8a7f05de1ff46ca83d31aee19742a6848f07ee18b431183bd0766119410a83c30316065c1fe8c35118208f40e58865901e2192430c7f70ff6365c3aa8a7f05de063c3fe8d9507a635dc32e854d091e0fdc3fc8d990fda18b431190130ec219cc4958d83101622f4a4e83fd10c20f0c232549d8fee1d5453f83d31aee003c00994dd13ad1d565dd87f70ffa36543fd8d9707a635dc32e854d07ee1fe46cc87ed077a0ecca7394eb298e02cc0608d1f165e0d2417487610eaa249410a880703165272a75cbbb0fee1fec6cb87f91b321bbc68f94e98182531aa73c7f70ffa36543fd8d9707a635dc32e83f70ff2366465394c58cea401a430c7f70ff6365c1778b2f0eab011c3fb87fd1b2a1fec6cb83d31aee19742a687f91b321fb4a3187550ce6275c02a8d82831f1bac5dd84c50fee1ff46ca87fb1b2e0f4c6bb865d0a9a0fdc3fc8d990c5a188c80386750ce6329c6c1886108ca011c02a89d7165e1d5417682e9186a347c0cb818e90c31fdc3fe8d950ff236641fb87fb1b2e0f4c6bb865d200e19cc6c18675194e1bac5dd854d0c520efc1dc84f710c2011c02a89d7165e1d5417794c490c31fdc3fe8d950ff6365c1e98d770cba3be43fc8d9907ee401c33a8ca70c520efc1de83b9076608545978861298b531453f486183161fdc3fe8d950ff6365c1e98d770cba15343f682ef016a1d8468f892b032e202c61a8861047a005c0e54bbb8fee1ff46ca87fb1b2e0f4c6bb865d0ff236646c586ed17760f7c320900a97771fdc6c586230c5a0fdc3fb87f91b321ff46ca83d31aee53946c18465008e1fec6cb865d077a0ee48038675194e01544eb8b2f17760bb417782e9186a29fc68f81970046077aa72c673078a3f2aa71c64107c10f4e1e9800f29b718b4314840aa9a318b41df83bd015e533603780710d7d39c60cb82a88eab1fe43fb8d99069e170c3fe8d95092608fc0c187fb1b2e1fb41df875497771fe43fb8d99069e170c3fe8d95092608fc0c187fb1b2e1fb41df86ed0a921d563b08925124e201c404883d103e23cc0a280990c26044c0a98061294a2eea1e9c3f70fee1fec6cb87fd1b2a1fe46cc862d0c520ef41dc83d30cbe30d43aa8e71081a077c33a86730c8a329c6c1819707a2347c39086ef1ce51d563fb87fd1b2a1fec6cb83d30cbe009c61a415b819a1fe43fb8d990fda186c1df83ab0b860d3c30981450742056c089817517750f4e1fb87f70ff6365c3fe8d950ff2366431686290c460efc1dc94e30cea19cc6538d8329b60f4ca668465008e01544eb8b2f030608fc2e1834f096e2074403883d028a051c05987550aa229fca6894e180060432a6dc7f70ffa36543fc8d990cea329c3fd8d970c520ee417682ef05d2538461a8a7f1a3e52bc005941087a739bc3fb87fb1b2e362c2a487f91b321bb43f687611256202c43089271012207c3fe8d9529c619cc6c18675194e0fdc3168623077a0ecca6d84b708ca08541e9818b2016072c3908197186912de023805513ae060c25b54e387ee401aa70c2ed05de30d40178a7ea9b708f411f8c35005a275aa68c62d0c521012a66c3f70fee1ff46ca87f91b320f443abcd830ce6401a3aac3f70fee1fec6cb87fd1b2a1fe46cc87ed0c5a18a431180b30a061bac597876128c604d449386750ce620246538d83103e119402a89d7047e12de249809c87ef1fdc316862907ee18f425b84031aed12de3fc87f71b3219c41fb863d0c5218ec31187fb1b2e534480586ed1b16140c3778d1f165e170c1a787ed0c6a1d2480687550eae393405980c114fe12dc07d8831100e24ec3da883d028620d440588bd1066202447984f90ffa365424783fb0c26145c2bb8d91096a364a25bc7f70ff236643fd8d9707ee534431d900b0dda362c3778d1f0c7a18a43118503018229fc31f862d077a0ee400794cc87ef534433286710fee1fec6cb87fd1b2a1fe46cc87ed0c52188c30d869f0d3a12dc1fb86050c1a150c2a4854d0aa236446c58d7714fe0f4427c84fb0dd603045978719069e1b543db8535127603f440394dd1212275c11f86ca87ef12dc3fe87f90cca1a74a6886710fee1fec6cb8d990fda18a4311861b29b602cca7086eb0dda1bbc6c58d1f09f203041e1844307a229fc5978d770302170c1a783f7100e20f449d81430f6a044c2d28d931fe715f42bf8ff287ef1fdc3fe8d95091e1fec6cb82ef03021fb4314861b106222e449280f707ee1d7c066851b0e4614d46c854e1a9b602cca6886710fee1fec6cb87fd1b2a1fe46cc87ed0c5a0efc1de8b2f02fe170c1a794630f6e0e5c17682ef1276250c61a8a7f100e203448488430d96051c2478493008e35dc4eb802f0161537e1a487b6a9b7)) (q (ReplayFast.packedGroup 6 0xc7bf82cf1e2e2dfe156815a91a702c4353c00101590c2e4078824847308e4353830b07660ef4106487d80060b3a400c0111cdd1ebe0ef834d800a0762185c6a70fee1fec70787f91c221ff47068ccf0cea401c32e865f1bb22fac62a42398d4e1fdc3fd8e0f0ff238443fe8e0d0472315432f830b298a333a185c7fb0fee383c3fe8e0d0472315432f830b277e0d347d78f9d0fee0ecc1d5901106620c5c6d9434d8ff61fdc70787fd1c1a08e462a865f06160d345cc819d28150c2e1a6819d11a607a413787fb0fee383c3fe8e0d0472315432f823d05da011c35387f91c220ee41d98b7f0dda3e748038e4d0f521ebc8088d5d0cd618e437286dd0dc60a8c7d7900d1ff602cc43e8b5b10024ffc435830b03cd357633582171a271fdc3fe86ba96ff1fec3fb8e0f0ffa383411c8b7e869b1fec3fb8e0f0ffa383411c8c550cbe1fe47088d41034a1bbc321900a8473234c023818b0fee1fec70787f91c221ff470687ed17d637642a6848f0cba08e46678197033235041ee86ef06920ba43b08925100e220c13f80b320161fec3fc86290c461c6438d86d909f508e611c8675069a07ec36593f310d9344600380ae99e705fca1d48d38d4e0ef41d9821111a52fae31686291777009c20548d38fee1fec70787fd1c1a234c32e8dd90cbe31545dd89f50d4e1fe47088ccf0cea3aa40268b5a977718b41df83bd005a02c2469c3b30d4e0ef43fb87fd1c1a1fe470890070cea0844667487d90fa234c12c872f095d2e6636c8ffb0fee0a7477c870329c637fc2648fc896ff315432f900a8d4f1a9c4d5863f297d275e04280091db126ae3fc87fd0d460ef41d9820a93430f2ca6c819092131ff43fd87f90c761c6431b869c8d4f1a9c31d94be8d4f011c3fc87fd0d46081c353800f12121fdc3fd8e0f1c1a402c32e865f1bb2009c62a49098ff61fdc70787f91c220ee41d986eb0dde1bb46a08dff055202cc0608b5b154605fc2e1834f028e154417780fb0f6320f449e88308d4f1fec3fb8e0f0ff238443fe8e0d12121bbc6a086a70f62197c62a49098ff21ff435182070fee0ef41dc81df18aa1fe43fe86710ff61fdc7078e111c1a1fb4176823d0cbe2d6c2e1834f28c61edc30689410d962186405890c8f631fe43fe86a3040e011c33887f70ff6383c7088e0d0fda18b41df83bd07720ecc37586ed055237fc05980c116b62a8c0bf85c3069e051c2a882ef107a201c418890901f61a9c62a823d00221b2c4fa8485015e01c46fb46a78ff20ee43fe86a30c5a0efc1de94af00b2002405746a38d4e18cc35143f78aa2518a159c7fd0ff61fe43fb8e451c8233cc33980551c1d063e0ad80cf05c21ff43fd87f90fee1fb40c786eb056630045fd8bff0cba518c56d42b3831e1bac066815b019e12dc06980b305c218a430d83bf075605e40ba82b307ee1c0c430826d025226843d88539098526863fd87f70e9122de7338e6507de39ba430c15b0ff61fdc3a480010012398472d82af1ced1ec63fe87fb0fee1fb431486230c3613ec29a83c31c6638d432e87578ec20ff44958721921e22f21fbc0cd02b61ff43fd87f90fee18a430d83f70e321b5436c86db0a6a38cc71a865d1f5e0ac480643f78ff61fdc31a863b0e92405415882691f610ace375815b01a6033405982e10ff61fe41fb82b30e371c8431a871a87ef1ff43fd87f90fee1fb405b8e271c5a38ac32e946285671ff43fd87f90fee0ee41d982b3053e1b6c38b863b200e2ddc32e8b7885671fec3fc87f70c52186c32187170daa1b6429a8b6c831f03340ad80cf096e034c059861b077e0eac0c783f7056605e21fbc7fd0ff61fe43fb8c0117f62ffc5f5865d0dda402a159c15b01661fec3fb83b907660fdc15180010012396c1598e770eab1b843a443f782b602cc06680cf01a612dc0c7875505c21fec3fb83f71c5602e46ae43f7819a02cc3fb87ed0c52186c32e900b07ee1b2c48588091176249c1fe875f09a21c8c29c8e208eab1ff43fd87f90fee390c7208e270dda000473944b78ffa1fdc30d83bf0756123c248848317f6281470c807502f1063e31486230a0613f417087fd0fee18b430d83bf077a0eac0c784b702f22fec11e823f16fe268400f80ae896f1ff43fb84b717f608cc11f8b9900de268225bc6290c46140c1e187fd0ff61fdc1e983fd117a202c49584b71c8208cc11f8d1100e6281a25bc6290c361ff43fb87ed0ec21d7c39183f70a7238ca1fbc7f90fee08cc11c823d047e0fdc3778a0900e6344a1fbc7f707720ecc1fb8073139e270c73889aa87ef1fdc1dc83b319f632047388c1a831f0f0c30d83bf07560fdc0c7817887ef1ff43fd87f70fda2fec5ff865d07fa1b2c45d89291215063e03084a907860b840c087fd0ff61fe43fb87ed0c360efc1d5817502260f4c1fe88b7117622f440888091016239440f890b1256026c3658a051c863904719818f00ea1d8425a87ab0f62386471c85d50b050f4e3fe87f707a61974331836718dd0f4e3fe87fb0fee39043308c7306cf00241de83b9000207720c7c06105c206043fe87f70fda207c44e809b074228141b380731a1d056e3fe87fb0ff21fdc3f686290c4636646ca8d9707a635dc247854d0cba2eec0c7875514fe060417784b7194e08e433a86cb1216202441988bb02b603ec43083fc82b7056c02387f70eaa) (q (ReplayFast.packedGroup 6 0x1c5c31b869e9c3718b41de83bf18e602bc55c8629080a05242a486ed098a1fdc3f683b91c360fdca0880df02b60b8c0ee8e351fca3f24737946307e22d3a71ac7fd0fee38d432e93f29c6b1ff43fb8fb11be1386e06386290c5a10143fb8e611baa396c7bf89ef1002312a6eac3bd077251f2400c65f100131ce26283bd07720ecc1d58007000250fc0624149898a05240624bff908e23ba5bcc833125223ca0a4d4e50ff61fdc55c94af0b7602cc5bc834f02923752405c80b104105263fd87f716f21ff472087ed0c5a18a41de83b907660eac7968bff18e61014a1f8df301c2151c2478e350bbe517c02381491c7531ce3fb87fb1e5a2ffc5bc862d0c3600046398e1b08fa1054225812d1c753cb6314861b077e0ee41d580d92822281e0008178829318b4311845d0ff61fdc0a48a07025a105470d4e3b8c5a188c22e840f0ff61fdca738bff140e386c20a8e3b023217647968143098e21142c094eb901e23aa503c7fb0fee18b431483bf077a0ee41d983ab18e61014058943f1be6281c070800700ce38d41f18ec898e71fdc3fd87fd1c82007400080250046281c6f98c7300ce198476954e78c360efc1d580d902e937563fd87f715722de41a794e50b76131405987f90fda188c30d83b307561edc4a1880d1086050c08994e70c7650ec38b86d70db20ccc2d38dd5023e38eaa73cfe91f9e18b431494e7004a1012a73c7fb0fee37cc1f7900aa9cb1fec3fb817f16f12ae6a5784c50ff61fdc31683bf077a18f422b83df29ca539c0c081831572281c01580b0a9cf1fec3fb94e5098a18f41ef86290772539c2a58ab929d60094a0854eb8c5a18a407e840a908f252442354e78ff61fdca7287fd1c8252bc22183c30b761fb4316861b29ce53aca7994ef0c2553cea57844329ca131431e83df0ff61fdc3fe862d0c3653cc5ff85e31c3611f433294f580fa1aeaa79c62907720314a78c02501b25042a77c4850926386c503847d00ee53b633286baa9d716ec05987fb0fee1fb4311861b11e2201c41e88d9127613543da84a90ee2168c71d857d02862de2a73c7fb0fee0d3c5bc54e5878616ec05987ed0dda152426c88d911b6201c4048925127e1edc1c994d18ec219243ae54af898a5314a6881d7047252bc37694e39fd2192c80554af8c5a18a420187fb0fee52bc6f986571f9153460eb8239098a1ff43fd87f70c5a18a472086ed298a3f3c1e284031be1531631e83e0a95f1fec3fb862d0c520f0c1e284031be5527607d87b1028d512625793d104b13ff63fd87f9053a190c38c4e65916e0fd47324df79fce3ff428890148cef1ff43fc87f71bee19dc721543b8ff61fe436d82910e314ffe0588a04a7e7198c63753bf8c8606927d8c65f189539863168629081a1ff43fd87f7156e2ae47bf8a969c5700547374e0f8ff21fdc3fd8e450ffa390c3168629080a3dfc6fa4e0d8ff61fe43fb86290c360ee41d5829104d21c6c16b84e919eb14cc3a34b998e5e38ca0edc7fb0ff21fdc722872f1c6d075e6ec86eb04721ff43fd87f90fee075c7218e4516f6122c0bf85c103b6000c0008b9918ea0bb432f83ed8ff21fdc30d83ab077e05e460087fb1c8a1fb4316862908063b4c7e48fe51e2637d40ac83ed0c261d84a3688f28cef19dc67a4b9983b6242400283bd07720762484c29d0c86030c01181a483b7075c1de83b903b60a74321941b034a0ace00581dc83b708e415980591356076a159c7f70ffa53420edc7f90fee1ff4721862d077e0ef41d980b1042a282467a80510cee3aa20ebcdd90dd608e43fe87fb0fee18b431483bf077a0ee41d983ab03b6031406483f7053a0a44159943f03ae001c07080df080a02bc0ad80591c1e26ac7208df329ca38aa159c239077a0ecc00e805913562e6410a8df683b7376411c87fb0fee18a430d83bd07720ecc1d584e90566242406183f703b6000c011801d0a66016470686350c8608546fb874717320b5c1344df78ffa1fdc6fb4e0d8ffa1fec3fc87f7077a0ecc38c81a50db638320edc3f70c5a0efc1de83b907660eaca1f800701c2037c057815b0c5218b420286eb0ff61fdc1dc81db1c1e37cc6398a07002a22da707c6290c5a10143fe87f705c6383c45b8f7f18de00545024e0f8ffa1fdc3f68df118962d3c6f486730cbe150ca3143f7877a0ee41d983ab000a002ca1f42b389d2376437582390ff61fdc314861b077a0ee41d5829d0e2a0a4406087030566383c00585330e8e0b4c0ad81df0c5218b420287f70fda396c3398e6105c63dfc6258b4f07ee2a5a7bfc65d116e3f24732c3f11fc939863fd86290c5a10143fb8df3157231cc00b88b69c1f18b4314840d07720ef40eb87fb0fee396c3398e611be62ae463986611c1d39861dc83bd03ae396c3fb87ed1cc2312c5a78a9705da0fde32f83f69cc30ee41de81d70fee1fb42a6865d1ebe3dec73781bf15e2292c17794629cb71ff43fd87f71c822adc6378df10cc6383e00b8e6e856737641de83b9000a383c0ec800500060ee41d582cf02b618a430d853300020efc0bc82390c5a0ef401880ad00ba07a415994bf17310ace3fe87f70ce60acc7198bfb18de37c406a86631e25383e3168629080538365cc82151bef19cc33c8cee9bb313dca714d979aba0f2a14fc3b90766512414f4d95879e3576a6c819297333ec41dc83ab000a) (ReplayFast.packedGroup 6 0x62c0cb8cef009a103411b83c307a208e4246945c811b0ef41dc81de81131fdc3fe808b1ab624943fd8e410c520efc1de83b907660eac044810d287e37cc0608f191c4e0a4414e8549011a0bb40118c6e811b0efc1dc8629021a37cc78c81d702ae3a1c1de83ab076650fc3fb87fb0ffa39043f687610eba0fdc3918a0505a601340ad8cef1732085436c86992789022649281570fee1fec3fe8e410fda18b41df83bd01c238cc2a18089140a02c41fb80fd005231bc1768ea51df21d7c09a815c81131fdc3fd87fd1c820384719854311e221243fc8e430b8605fc0ab87ed05660e2c171815b298e036c07e8bfb0bbe184c0b1808d01123942159c9250fee1ff43fd8e4101c238cc2a187ed298e37cc3ae872f01be056a045c89b109220c43fc87f70ffa390c1a7817f02ae1fec72087ed0c5a0efc1de82e927e62adc15985fd0a8615347198df128d603740718bfb02b60da41d0816300c202b45029463011551ae1de83b907660eac012943ea8c71ff43fb862907720e3411d808718de058c0178bfb01ba5042045c7f70ffa1fec72082b30a9a37c42a18e330bfa20c49f98ab705d2226c42487f91c860d3c0bf81570fda3a1c06e80e317f6056c1b483a102c608ec0458c6f005e3942159c7f70ffa1fec720883127e62adc15980b3298d0fde014802b1c69057647888490ff21fdc3fe8e430b8605fc0ab87fb1c821fb431683bf077a1cbc0ad80db17f6177c309815d00c202240568a0485671fdc3fd87fd1c820ba43fc8e430dde1fb4492875d0e461d8441893f3156e531ca3187f90fee1ff472187fb1c821bbc13781570c5a188c1dc83ab05663c6438d81d709ee13a42328b990c76056ca1d83f7059d0ace3fb87fb0ffa390413781570c5a0efc1de83b901fa02c4502804f047251ac1598e34a8d718b431494930819518e3fb87fb0ffa390417487f91c861bbc1a785c302ae0ef41dc8e831d0e33cc07e818b1ca2077c0e38c6ea7e70ba40bf8551016a03da7fec1810b8602d445b47558ff61fdc16387549f8f0604a4e4b998fee1fec3fe8e410c52186c78e853517313ec63fd87f909ca1b6438b4f7f874203e444e8e77925220ca732c89d0741343e3fe87f7077a0eac030821b0452343a0abc7f70ffa055ca6687f70ff61ff4720862d077e0ef41d580af000a008400f8e351da63dec1148f9d0436343a0abc157000a0ef41d5800104520d9e3fe87f70c5a51e435f415782ae1ff431683bd07720d9c0ee81b528f2055c3fb87fd0d7e0ef41d581b50451055e0ab8e6529b6396a732c7f70ffa2814637823b02ae2adc00887fb1c820bbc2a88181008e1fe472187ed0c5a18a40008003000a00c4732809d103e2024419892701f23934391875d0dda100c71383d100b139963fb87fd0c5a18a430d848d090e08e470c847d088a100a5f5cbeb18dd39860c080fb013a397e4198929103d39363fe87f70c52186c1dc83ab0a720b5c71980d302b538ee316862303ae4f1431d864108b538ae336842282af011c3fc87f70ffa390c3fd8e410fda18b41df83bd02ae531c796800301be038400380b317f6056c3a68e33015e2ddc0be82e306d2150c2ef872f140a170c1a787dd28be024c73b4df38ff21fdc3fe8e430ff6390437686ef1c4e03046ad488d925e0ae4407888c911325244444157877a0ee41d983ab287e011c3fe87f70ff2390c3fd8e410c520efc1dc810d0166008c0128f2d003a00046378e3517f628141768e4d1e263b4c11d81570fba2dda682c5a70ee21eca639d46b02892f4e338846493df3fa478c87fd0fee18a430d90010a66275e2898e32900323e441b43c987de3f542888fc6829318a43168c73080a0f240a480b30ffa1fec3fb83bf077a1ffc6f88df31bc6275c726900b0dde34d40608b4f1cc20bbc7158c4b047a20044f780b1015e011c3ee806d00de2f4c1b68d049c5731cc3ff86290c5a10143fb87fb1be60f244eb900b0dde34d43fe87f9077a0ee40ef8dd50c7e532a4ebc62318e60f2431487f7029218b420287ff1bc613e43fd8df30ffa1fe41de83b91c6a077c0ee863f1c56199434e869f29ba375410389ef1a6a1bbc4eb8eac9c5718fc3fd87f71be638d43fe87f907660eac73986ef0ea634d473b8197051a1b7c662869f0e92199c0d98e5f066234140f08da69c3719847154c738c7a18b4314840b07ba110c30d8b7f08fa19943fe87f729e92dfe3fe87f71573199435c48b7869e051a453c6ef29bd0f2631686290c760f2427b840b07bd0f263fd87f70c5a18a420287ff079237ca3ffce65116e3ef41f98fc8879318a431684050c7650ec0eb86eb029202cc3fe87f70fda0ef41dc83b3075637c41e481df03ba062c14e8ffd034e34d436b94dd05d20d2413f833113de220c6d38183047e201ca27889b02b60e840d983611a090f263fb86290c5a10146f184e903ae109c37587ed1c6a312c7e48ffb05da0f2445387ff119a12bc2a19463169d05260a486ed157213146398005000618b431483b90756100c70d8e3520163c4c7bd863b28762dfc7d74e1b800a000c1de83b90756008c0ec80c7053a0a3478c8f831f662dfe1678b7e98e731cc0a486ed157213143fe87f70c5a18a430d83bf077a0ee41d58405015e386c71d8e7320163b647e783f51c6a27bc0ee81b5001651e40bc8b8e9c771ff43fd87f90c76)))) (q (q (ReplayFast.packedGroup 6 0x1fdc3fd87fd1c820bbc2a887f91c860d3c2e1817f02ae1fb431683bf077a050c41e8807106223c407d8613001e02449ff40fd8fee1ff41d5861b011203341df817517f6176408c87f91c860d3c2e1817f02ae1fb431686290c460ee41d9810d016637cc0a18f451076210c0eb8811101a23944a185850f6e1dc43bb86711ba2119419986412875023604480cd0ff21fdc3fe8e43069e170c0bf81570fda18b43148623077e0ee407e8149156e04340598df302863d1442181d7101a250c3db808d17a5052607e87f70ffa0eac30d8089019a0efc0ba8bfb0ff2390c3fd8e410c52188c06880cf1c66056c0a488331c4e12d42d385350cde1d0c3ce483385de15441a785c302fe1fec3fc87ed07720eac26286ed016e3d140a18ee50e360a4441e883305a5052604487f70ffa0eac30d80cd077e05d45fd80cf01a21fec720855101fa15a43fc8e43069e170c0bf830502920a7c71386ed016e3d140a18ee50e360a4441f8f2910124f4c46d84d6853f1fdc3fe83ab0c36022406683bf02ea2fec3fc8e430ff639043f686290c46154417780d1019e38cc0ad84b50a6a169c39187430ee218e442d86eb0dde13e46ad864504be0a7a42dc34f0b861ecc42d875c9067201c39189250eb907de31d846482930ecc1d5866f066903f63fb87fd0756186c04480cd077e05d408a8bfa811b0d3c2e187ed0c46186c37586411f623412044c7f90fee1ff4721834f0b8605fc3fd8e410fda18a431183b907660224403883d127603f4469808d0ce2229c3db87b51ab61bac37682a91c4e02cc6f98143156e154417780f71066202447981f719de1a1c34c88d927aa13e44d58415096a386471985db0c26121c2418a051be200840a449ab91a61fe43fb87fd1c860d3c04488071276170c3f6808d0ce21ed41dc80fd0ff639044538d5b07661edc37582a90dda389c0bf883d0166050c46c811303ee33bc34383bf1c72109408c8bfb00f6529246cc1130ee2055c3fe87f70c5a188c30d845d0b52139c7f98e3883ef1fe43fb87fd1c86170c0bf8089100e20f41dc80fd0fda1fec720893b011a19c44538d5b07660d3c3db86eb055202cc45b81570c5a0efc1de804d03ed02364698089100e20f40ab87fd0fee18b4311846511b23a1c001808b011a389c1e88df091b326ac3fb87fd02ae0ecc1de80fd042a33bc31683bf009a07d450288d91e0126ae3fb87fd02ae0ecc1de80fd042a33bc31683bf1e2e3aa40268a0511b3000c05848d381fa055c3fe87f7077a0ecc11c88d3042a33bc33b80531d51234e07e8157135507de4698a0481fb236431f94bf0ffa1fdc3fc8e430ff639041a78089100e24ec2e187ed11b219c43db86ed1c4e1ed43b886eb114e356c0fb80fd107a05fc314862307660eac1e8850301660a3419881431ba2000c18d8f0691b307dc07e8089100e23643fc87f70ffa390c2e181570ff6390431686290c460efc1dc8b9908ca0f0c1e88e270dda152426c80b3016e538455b4b9981fa07dc11c81571136000c743489b8ffa1fdc0278021140921b632283e083ef0224403893b0ff21fdc3fe8e43069e170c0ab87fb1c821fb431686231be207dc71386ed0f6e19c4441846504720f1433b8fcf0e36065c43648838c8a0f7a353c4610cee08e20fbc7f70ffa1a9c059886d03ee356c05a94c7156d21b607e87fd0fee1fec7208e3500063c4a0fbc0fd03160224403886d0fee1ff40cb81d119de00043fc87f70ffa390c1a781570c5a0efc1de80ad140a013411b8e9303ee343c73e46a781fa062c0448807110620f43fc87f70ffa390c1a785c302fe055c3fd8e410c5a0efc1de88b70566356c0aec15d07ef1a9c502415d8ffa1fdc041804d02ba33ba159c6ef05d209fa0aec19729d200c207ec089100e20f43fc87f70ffa390c2e1817f02ae1fec720862d077e0ef40588a050116389c0ae86eb0dde356c15988b7009a33bc0cb83f71be2396c06080fc87ef055c3fb87fd0c5a0ef41df80b1140a1fe472185c302fe0224403883d02ba1bac3fd8e410dde356c15988b7009e08e40458e270c5250b2159c7fd0fee022c713862d077a0efc0ab80b1140a230c41e87f91c86170c3148623077202cc15981110a062adc1e183d10472013c24683f7087105763fe87f70112201c0458e270c5a0ef41df81570162281449d883d0ff2390c1a785c30fda18a41dc87b30f6e19c40ae80b302222adc05a8d5b056610341e88239009e0fde33b8e51032e004463742b38fee1ff41df83b90c5202cc0888ab7016a356c31683bd02ae02c45028df11cb602340cb804d19dd05763b887f70ffa18b41de83bf02ae02c450287f91c860d3c2e1817f0c46186c45b8143009e044c11c846507a237c407e84f709ce169c800857d1c7103f63fb87fd0c5a0ef41df81570162281431483b9022239540098ab681171fdc3fe862d077a0efc0ab80b1140a24ec46c883d0ff2390c1a785c302fe1fec72087ed0c461bb42a487b70ce2022c45b84d9009e0f0c232823881171ff43fb8629077e0ee405980b7011502363fb87fd0c5a0ef41df8157016228143fc8e43069e170c0bf86290772051c72880b30026022e0888ab681131fe43fb87fd1c860d3c0bf81570ff639043168629077e0ef4418808b1ab6022455b855105de03e407b800f016e02c47138a050022004c6378df1011a) (ReplayFast.packedGroup 6 0x14c4e1408b809e014458240898fee1ff45bb81570ff21fdc3fe8e430ff6390431683bf077a0ee41d983ab0112033404680b1287e281455b808b0472013c72880ef00223a0c63781d71d5a1bbc6ad8dd50d4619dc754408b8fee1fec3fe8e41077a0eac1d983b901120334046943f156e0bbc2a8862d077e055c0588a0501161fe4721834f0b8605240ae86ed0dde389c6ad80fd291237c472d80131ca20a7c02680b31ce233ba0aec1490c5a055c04587f70ffa0ef41d583b307720224066808d287e2adc1df80b1140a39cc75680ef002600440268efd1be231bc67794891baa032a0a4c62d02ae022c311845d08c218f433887f70ff61ff472083bd07560ecc1dc8089019a0234a1f8ab705de15441df80b1140a1fe4721834f0b8605fc3f686290c361bac7d887b71276201c47889250eba1c8c29a8e330a2a146474e8e6b0122184a046c08b011203343fc87f70ffa390c1a785c302ae1fec72087ed0c5a188c1dc83ab001e023471380fd02922adc2a882ef053e057437582b3047252242308df10ce2063c3db893b100e24943ae8723000a0b5a159c17f0ff21fdc3fe8e430b860d3c007808d1c4e03f4159814502ae18b41df83bd009e0fda0aec17f0ff21fdc3fe8e430b860d3c007808d1c4e03f4159814502922adc3fd8e410aa20bbc14f80b51ab602cc314862307720ecc28182a90c8a057411c889b07b905763fc87f70ffa390c2e1834f001e023471380fd02922adc3fd8e410aa20bbc14f80b30c52188c05a8d5b07720ecc28182a902fe0acc0a281570c5a0efc1de83d102b90ace3fb87fd001e02347138149156e1fe472185c3069e03f43fd8e410aa20bbc14f80b51ab602cc0458089019a055c3f6862d0c52188c30d83bf07720ecc1d5883d1086201c40688b912860acc37584fd0a060a8c1e1842b04720f442308df10ce2063c3da825f1ba21ddc71c84b51c6603445fd84b702f20f4c1fe442b8ff21fdc3fe8e430b860d3c007808d1c4e03f40a48ab70ff639042a882ef053e02cc314862305661bac05a8d5b07720ecc15485030c8a055c21383dd0856226c21394bf1d5110ae1d98157077a19c41088676856720f440389250fee1ff4007808d1c4e052455b87fb1c82154417787ed29a10a7e0bf8810829303f40458089019a1fe43fb87fd1c860d3c2e1817f02ae1fec72087ed0c5a18a431183bf077a0ee41d9810d1be603040598d5b028620fc4218809101a22144a182b30f6e062c33882150d4d03f60458089019a055c3fe87f70c5a18a4311861b077e0ee41d5811302ea2fec08b81191ba238e42d485a50f321e5c14f8ab7021a37cc71d84e71d5a3f3c7fc845d085608e2046c08b011203343fc87f70ffa390c1a785c30ff639043f686290c46186c1df83b907561bb42a4808d022605d45fd81191c7216a42d2877109521ecc49f880911b6135c05980b701f902363fb87fb0ffa39042a487f91c861bb40458089019a0d3c2e1817f02ae1fb431686290c460efc1dc8831156e04340598143107e210c404880d11b6250c26c87b70786117411c81d708623ab2045c089019a1fe43fb87fd1c860d3c2e187fb1c8218a41df83b9011a044c045800f0292389c4188ab70e860432418c54902fe0bbc05b881181f61ec40a147438fee1fec3fe8e410292389c2a487f91c861bb4045808d02260d3c2e1817f0fda02cc0a180c5107a008c012880718de38d449282ed0ec10526045808d0ffa1fdc0a48e390b3a044c04487f91c860d3c2e1817f02ae1fb431686290c461d0c27d84f901661bac0eb814308ca210c338880d12861eda3a1c0cd0ffa1fdc314861b077e0ee41d5800102f214cc5fd8e3301a22adc0868df309ee27ba045c7fd0fee023404481491c7216743a187fd0fee0234089808b1c4e20443fe87f7077a0eac1d983b901120334a1f8ab70c5a0efc0ab80b1140a00445f5408b8fee1fec3fe8e41077a0eac1d983b901120334a1f8ab705de154431683bf02ae02c450287f91c860d3c2e1817f0c521bb405b808b0286201c41f8831101203ec46d801309b237c41e1840c90231fdc3fe862d077a0efc0ab80b1140a18a4728804f294e08e23a1c7f70ffa0ef41d583b307720334a1f8ab70c5a0efc0ab80b1140a18a430d8df1002639ac29989d71ccd052604480cd0fee1ff430d83bf075605242ea85d91c3220cc5fd41498ad20234098808d0226022406687fd0fee18a41df83b90e86216c408810d02922adc05a8d5b04be098c0ad80d31c661fec3fb86290c361d2429c48118ad202340968113081e02243fc87f70ffa390c1a785c302fe02cc0a1883b102223942c084a9114e18dc30d80cd07560efc0bc87fd0ff61fdc3148f2d00122adc29987471c99229e30d8089019a0eac1df808d025a05e403d842490b70ecc1d58330906701ec0bc4149811203340ab87fd0fee18a41df83b9021a3a0c0a48ab68e8715a40468113081e022406687f90fee1ff4721834f0b8605fc314861b077e0ee41d58771065a19bc2c2879b11ca1b74371881105a614d441d815b1c66050c06980b301fb043455b408d881e022406681570ffa1fe43fb861b077e0ee41d5817517f6023471c81190bb23a2c07e8ab7019e056c0a480b51ab61d0c7a5866f0f421e6c12f948a8e871fe43fb87fd1c860ecc1d587710eee374412f83328293)) (q (ReplayFast.packedGroup 6 0xd3c3da48338c7a0f72412c6150c321182411c5550bde125c31848218cca1b0240fc3c5091210e240dc17d090201ac0b1c61317fe058a408c1250eee095c92c480f82fe0d0408f8142901b189430a8377140d20260af858329d62142403c69b29891fb62a280d101ed1d6e0c1804f0b82051a3abc17f069601340a347438fe216ec37987b68e2b1b6427484c08a330bbc2a8850b8c262de407b446f8ab204321dfc6dd0f39009e3fc87f70ff63914044862d0c5211bc01387f90fee0efc3168629077a0ee40008009000e39bc20581dd021e37d463a80171575133e000840a88df197432f8df5177631d21fbced91da61d4c76e43ed888a01620adc8a51181056617681c8810b02dc2de8fc6804f056c3fc87f70ff6391404487ed077e18a430d83ab004e37d4247865d0a9a0214007800302f230048058ed31fca3c4c0ac83f7157600740118a0918ea08fc17686c9121a243c49583ed0ebd0fde0be87f90fee1fec722854d01121974247815b0fda18a4311861b05de034471b85390e461d7c493892b125a24a448788f911e622f441b861307fa03ec26783c30166140c71643ed8e46146c1f6408581121fe43fb87fb1c8a009c6fa865d0c5a186c7698fe5010a3fdc23e84691c3902163fb87f90c5a0ef41df80af141202243fd8e45004e37d432e8ed31cde201c3ff80850c8a0f742228ea4804f536c04487f70ff211bc5048493047e060c3fd8e450fda0efc314861b0756003c0018027004a05e463a8abb1802197c17685510d922434487892b106a1d7c07c872307ed133647c882288df0efc31683bd278110d611f849301310fde06883ed8a7238da0edc5b30869056e23787f90fee1fec722815b298e2aec1778b7b0dd602243f683bf0c360eac0078003000205e460083ed1bea19741fb8ef91e263b4c1e180b701a2052c0ed8e2d1c6e3cf4245c4b502590fb6316862907da100a237c7f70ff218b4314846f081637d2237c7f70ff2056ca638abb1c1e0f0c3fd8e4505de1bac04487ed077e18b41de865d07ee3be400980ef1412344478941db8ff21fdc314862309f6076c71643ed8ff21fdc3fd8e4507da0bb41778c75005e2aea1f6c00f0e86056c37587f90fee1fec72280890fda18a430d83ed15761544245865f18ea00b4504823f092613343ae87230a6238dc2858e1107a238b405b8ef508de3bba285c17f0b82013c04e88251042229448788fb106a184c28c80f8899b0224249823f0ff21fdc3fd8e450aa205fc493892d125223e440f8837013a03ec02780b71c220f44716448b8ff21fdc3fd8e4507da2aec2a8800f0e8605fc0ad86eb01121fb4314861b1df23fec3b080b7124e24b4716892911f20f4447988371c2203e424585c1019a142c2998e3687db003c3a1817f07da1bac3fc87f70ff6391404487ed005600bc5048c75047e124c32f8ffb1fca11bc806875b0daa249c38b892907a2207c708804f013911be3fc87f70c52186c39185110a6238da1fbc48f0cba15343ab43ed82b61fe43fb864107da1c546af8b7b0ff21fdc3fd8e45011218b431494c7157602d41fb8ef8881b167421143ed8ff21fdc71687f90fee1fec722815b298e2aec17781810c821bac044862d0c52100c6fa87ff091e197400180011df23f2426683ec87ef197432f8df518ea009c20641db9df23f242648ffa83af13dc1ef415b83b6075c3fc87f70e5e0fdc3fd8e45011218b431483b90756056c32084031bea1ffc32e80051e263dec7068faf059e0ab46cc415b83b6075c3fb872f07ee1fec314861b28764f1467a815a83b7075c3fc87f70e5e0efc31683bd03b50fde3fc87f7077e18b41de86d90db61b540ad81db800e000c057880882b7186c31485310ff21fdc1dc83ab02b5075e3fd87f908de0fdca1d81d70e361c5c14e86d90daa1fe43fb86290c360ee41d58531101a056e0ad82d31802366479681da901b1fe43fb83bf0c5a0ef40038003015a20264038a0883af11bc1fb81d70c5a188c27b84650d0e18e436a84f709d211bc1fb943b0ff21fdc3168629101230040ad8003080a1ffc6fa4809877e186c1d58e0f0006281a237c1d71012112c3fb87f900aa28245bd804701660ef41d9880d081e022424981830ff21fdc3fd8e450c52186c7968c0108de387420a8e3d0b6e176408c8141107621144a488a511ca23ec2c094ad095238dc070853288df0224249823f0306019c2f1809910362524465846e901b030c14e820c90131fdc3fc81d700aa282440487f90fee1fec7228089077e18b430d83bd07720eac4038005000600040ec847d02f231d470e8c010cbe019c76948098ff61fe43168623040e0a7422d84f70e35201e04487f90fee18b431483bd0772077c2058c751c3637d23ccc1ef1ebd1cbe32193e682b71fe43fb87fb1c8a18a430d83b9075614d41698e3702b61cbc06a8f1c8d4f170c45b86a70f6d1d0e3208fb08ddb170c1a787b702861a9e4a1867791f2210a25bc6d50c71076e0ed8e371576034c78e442b8c8218e20a4c14916ea2d0c0928ada829305245e581191b9d0fde1de83b30c8618ec10a41f78c8207da159c2b307ee0c6418d8f8887ef3ea418a8fb887a7203c42842b39e4a3d2c18b8f28831f1ff43fc815d8c761a7a0abc65f05da4fe43654149823e045c5fa40fd86324f4a046c7fd0fee1ae2045c08b1312) (q (ReplayFast.packedGroup 6 0x3dcc7ab87490eaa0aac6878faa9d371fec3fb8fe51ebe193c329900d1ef61d243aa82ab1a1e3eba55bca0508962adc01b8ea4956f192c01b8e9a940b3e443258f9c93df07443ff420b8dc62ada0c7c18f29c619a404686690ff21ff431d869d082a1dc41d983ab1f521b6c19886d50db23c74314861b0a6227bca5d8a04831f19a43fe87f91f0618ec0c7869d0896082c7d486d5203e193c7f74fa98cd23e2631d863884170ef41d9891b04153e0e33487fb0ff21fdc80e8f8920361b743a483bf0f362adc3a382ab060a4f942b490010a0a4f4c7c182c71f653e263278fe89ed718fc31c4f4b900a23ba7a2c4150b453cf67fd84c720153ce63298f6a9e5b21844a74f298cd2112c2104f1d8ffa1fdca764f198cd2108278bc2f70ed93c4e0c188f311e2202c73b809b072e03ea788c5c50b513bf63728efc9e1b00bc17f81109d873b0476186309e0f1b8c2cf84c09e0314542574efd851a09aa449c31d0b0622fc44943c78cba0f1a77cc59f1c893bd61ab824107813bbe79c8f3707813ba6335822328511c4e36b87130f453b9626386f89da71914369825107ba3ad624f94869d5b131c8e44e1b8dca0a1c70d4ea98abe043274ec3f120a13a4ea2b87da9d0f0a3c13446d38c8a1b4c128824d03453a0e25088ca9ce700249404e7188520f3a737c7a50f360d543e74e6b86b21f3a733c2f70ed50b66158825c85ab0b641d282d49cb7138c2604e558c924a12728c64f0c924baa726c64107b9391637184c29c87028402b4cf3826204b406280c9064a0cac0c28cf29c830cb40984e3b8cd610aa3d0c2ef11451e7e3d086370f3d38e60df81909c6b01b406c8178896715a42594e3384e60962718c1ef0329389e49987da9c3b0fd48274e1b864609aa706c3251c190a5614a81cf277d386613a82589c1f12840574e0d86560f026f9c565018d37c614c81a69bdf1e0431c4dd591ea21e26e8c45507c136de1be81789ab70d6c3e74d11899224a2687c2731a0b096467ad3c9032933ce17d83c094c323ec33f442b8dae10aa4a4c66b123524f61a9821090370db440d493391ee2542498c6e5065a09aa494c4af12434f741e7491b8dae4fba416c259105a035a404c6c710c223ca0adc54f02b508f60be880882af08f40ab484386ae210a48ac17f28bd243e0bf8ee8920b05fca5848f986ca527a46cc49111b114660c085188d4f05fc35348ed868e33ca474c2f328b518260bf8608810b152c04248318b7a20c2376c17f0dd92296a488a608fbb05fc3ee48398a9620e2442c7f51109043e17f810e8fdb06043f6481f8b72207a41bc7f1106d1d863f987608ebf1fcc3af47598fe61d620a2c17f0289050e0bf8142827f05fc09f414182fe05020a3c17f028d1f663f787d88fb71fbc3ed47d58fde1f523ebc7ef0fad02560c18094812f060c04b475d8fe61d7204ec183013902660c180988d8b1fd436246cb8fea1b2a07dc18101f503d60c080f481ef060407b40f9830203e23d9c7f10f651ede3f887b68f6b1fc43da46c78fea1b1a44ac8a5112921de452887690e722944394845914a211245fc8f911d1225e47c88be909f23e44274881912e2202415c8971055206644b8818905323b4414481791da205a462c90f118921be487886e91c324a447048db9252236a45dc9291175222e494888a91cf24f447348c3927a230a448c93d112123964a488e491ff241448d48fb924223fa40ac933102923d649889148c2723ec30948f391ea184a478c8f30c2523be4788612914323bc30943a191420e8244fc89f0741057e0be815e82c305f40b0409b8306026a5ccc66f1731229e2f988a6917b17a445e485b8ff2216a677c7fb2899232e0c488ca9137062444d446f830e11ba3a1c3490e8510d60c18434901f16dc4074ce98ab6529a63ac7f9285531be17c94328163062405840ab831202aa057c189015d02b60c480ac82f306140bc4175830a05d2636c7f5277104460c381108217061c085410d830e04323e7c7f90f9d1dbe3fd876e8edb1fec3b6476b8ff61daa3b4c7fb0ed11d9e3fd876682e706140b94177830a05da3f5c7f70fd51f363fc87cc8f971fe43e547c98ff21f223e3c7f90f8d10260c48408913b07241d0889d10bf24a442f48a38742184ca3788a2913322641d04bff87422294451409f813e016a43ac94910e92fee3a482cd19e92de63fd87f70c52186c5bc4beb8c9e407a5e9cedd0a363ad24efcbc11b6e019c4ef43bf8ff21fdc1df4bbb8ad2108a5ccc7f90fee168436e879a96f31b849dd874896ef16742124ab78ff21fdc2cd879a926f241449b4a079fca40342888ffa93df1fe43fb89ef1356371c3b98dc493df1fe43fb89ef1b8528165028ab71fd928165038a04956f3f7c28a8f0c940f144428d8f1093af1ff43fd87f913ad281680185131e391dfe3bf88d1096527be71787751c61275e71f8c6d0cc637ba4d5c7790eee009a49dccab15ee013c4d7492799661dd4674490d80ce01a45c9483982fe02dc17580fa82b703ec1fd815b107123660098237009a3982469c6ff0e1e18e2465c24b0159043e011810e8813129c12980ae880f101c3138408917b1254a4148b7893a171c31846c98fea1b22453c18701ba05e244dc4a50159221611986c690b71c4c2e687ca90a31fe417e87090ed5210e1e08281041520f637084c2906f) (ReplayFast.packedGroup 6 0x63e01383c0811b0cdc1d1833881130a9c1d682a4804f0d9c013866f0ee20efa013ca05004e27bc18b808916fe3eba044cce10dc22e640f5402799c218dc1b3808d08f2063c0138f9f007a3b52013ca0519c218dc3fe87f70d76085c4f78367004e079c433886b11fa24dc044867f0efa0eae2138bba81130fa41de83b3031e009c493821106ce338431b87fd0fee1aec55b89ef0c5a18a41d587a91a260cc43ff80890ee61fe42018bd31b4619cc6cd47ff86ce338431b87fd0fee1aec55b808d08f227bc3168629117a111420180050ffe26ac6d0402787d207a401343e9831e0ef41d9820d124e07bc1f4864b1ead249e67086370ffa1fdc35d821706ce023423c89ef07660eac0f3886710d623f449b8927084e22f433f87a91a260cc465b87731965344e6898ce0924f338431b836713de1ff41d983ab084615a43be87a9124e0cc4689c6db0dc22e6480549279f6232d2013c36719c218dc3fe87f70d762adc01381b503451fe61b38ce10c6e1ff43fb86bb156e009c31686290ff20f74002840a8ff30d9c6708637011a11e44f78027031e1fe41de83b3075622f42228211124e069c131833099e301f45f94ce39a9e29c405b8b1c968304645a04ce186ce009c639c66d0c71318e1e78bfb915e24725f5d3d912392f4e00287fe940f35741e649ef9fde192c80849898dce130a494c4c7125124eea2a87da8ff703446be479996ae2f6408b8dae8eab167c0964679957e2e2408f8b848c472c1402a89888c3705141fbc4350473202c4204089811208e21f5c2ef0aa21d7c36483c990c224aa1dcc6e704d50d9e1b38c731f390d9e0228c731fed082e36e940a80fb373408b8b72804f18cc3fe87f70d761ae403e80270c5a18cc3fe87f70d72186c23e41d1a8da23c20ccc4c7079905669e18258804f18cc1df8367004e0ecc1de818f041a191432181990c4618a410584f902b207420f5d00d0c9e3f920e8c18f0c5a18a47e59013200e131c2018fe707de377a0acc623004e0ecc1de818f041a1914314820b0c8613e40cc83670c661ff43fb862d02b21aec2018fbd1fd23f9455b84c70f520ee46ef41598c661ff43fb86bb0c66082c31a8ab707ee192c327900c804f082c31a86330ffa1fdc01386bb1f222adc1fb864f1f49009e0138635041618cc3fe87f70d762adc1fb8b991fc9009e31987fd0fee1aec0138367041618d4319818f0ffa18b43148623156e0fdc0e881591bee14440f786751eca1914321840309f24f3c50383c91bb9056631a820b0c662adc1fb818f02b2074430d8629041618d43198ab707ee14c401383670ffa18b431181f103de19d433c8e030c9e3abc7b284450c86100c7ea84f9279e40341f78dda83a3186c314820b0c6a18cc55b83f70a62009c1b387fd0fee1ae423c81eb0a2207420f5c7f70c661ff435c86350ff2338467281eb0ce6332c20a879b19be1dcc5f541eb831e05663279014804f18cc3fe87f70d761fe43fe81590ff633c4013820b0c6a18cc3fb86290c362adc1fb853119c61c9c35c847903a300f476e4159841618cc0c787fd0ff61fe43fb862d0c52188c32583e90c8a190c7e4840309f2401c79e8de10d7607ac7148e2507d60fc43ff8ab70d9207440d4891318c621940ac43f78ff61fdc314861b17f50fa60c78799200d0ee64f783e886cf082c31987f70ffa1ae423c8ecf007a3e5a07ec57d01f90ace13780c8811302243398026841718cc3fe87f70d760d9ca5a86331f72063c1de83b3156e3c74105820d08f21d52105d4b508f2190c319820b07563ee420683b3066a0ee40c787fb0ff23b5476f82b31db20fdc3d48dd287730d9c3198fb9081a082c31a818f0ff61fdc3168629077a0ecc1d58061066a0ee455b8755041a19140ce840304d606e400287490ffe3ea23aac62d077a016c00280ae877318cc68942b3860a52d43198fb9081a3e0c10587fd0c5a0ee41d582b30eaa530416b81b928f10d9e3198fb9081a082c1d983ab17a6018419a8367156e24ec15981b9298124ee1de83b3031e08443168061015a00ec7a08e8b1e4a07c449d4bd38c663ee420694b51f06082c0c786290c360ef41d983ab066a08447bd84791d723afc7648ed51dbe39f429c831b17a607c46584f7b8c661ff43fb8f7b0fee18cc3fe86bb1e3b1fec3fb86351e393ee6a5a84790c5a18d4a5a841509863e0c31987fd0ff61fdc314861b0a7251e43a481b9156d1d563fe87f705661d547bd4bad97822eb40698a2c9f671dcc5e54f838c663e0c0464fb18ce632aa7d5c44508413ea615983b307560cc40c787fd0ff2368c6d28d9b0ce62e648034f838c661ff43168f8300162adca3c4f838c661ff43fb80091ef72adc35d4c738c963e44022864b1fb531c60278c7293af057c1e9861287d30fa43fd87f913ae198432e8c709ee707440d14f5f84ee064a6efc7fd0ff6377c622865f1bb93c760dc874896ff192c7d5418f831e3c74316861b16fe01f423e4ea58cca3a6e36a8f889a1f199431c49ab93561fe43fb8da70ee636925ccc6490c963fb25bcd3bd07992ade3fe87f7077a0eac11484790d710efe1d983ab156e3f94808864f041640345bc83bf17320cba55bc3b307561924326864b1fda3dcc7f783bf17321d54197418f831e19a43fe87fb0ff21fdc55b86a30d3a07a431a863f1d361924326864b1fda))))) (q (q (q (ReplayFast.packedGroup 6 0x1d7a9e2c62507621dc43e68189030a18bc1dd8149279e4f144f093d5047e4f929eacb3b0c4a0ec43b887cd1b9a170c1a78185178617941b887ef02f618bc1dd93d517fe254ca00872327ba4f96a438dc8a7bb05ec0c38a890312278431583b70926228c2a8876d1b954f560c28bc30bca0dc40c38a89031227843f7862b076e05ec17082ef05ce35a46e58d2927a63724249876d23921c8c39e8dbd2802370c29f8932a7a718bc1dd9486a79f06143bc877519e14f160c2877316832d045e4421583120ec41dd8059042910b67998e89085a3cfa9e1c2c70dc209a437082c70cd61f7c3a4940905fa155c31c870b0edd4a7e9e091bb09924a7a9e0c4c7099646ca9ddc32104d52b260bf818302fa25a40158ac89f6b0bec060855f02213d8e7da82731ec54ee607485f302e949662a085db0c25472617e870d0edd407e12580b089e3157c27c44eb89d613c40f5501d8886108a808c1ef200d400636e86670f4922ce45983e69fd7108c24a84249fc7199c36b87b90f453f4e453855901ba0e94086485b840e18fc7ea84570d42216c3524fad8bf21faa7cacb770b3a3e3e31b84c29f0f09ac178826c9eeb111420f4f698cde39ba714c373034e38a49df4d03892a1b8c1f486e31c8a340c2604f1b899212c2293c4df0a4e12f2194c329058a09b2468c4b111a21df2766c8670bd2108a73ac5690c4a187476684a91cea16942d18f1b030a52f47ba80451f0e001c782818502560c140048f691f2a3e3a7bacfad1f2609540038f0f030a04ac1828f750a263f627d1c62f0c4a116c8054f1ba02239d673a841520163c6c23c8e749f373e6c0198fa180763a227cdce7b006a3ada73ace751f1700247ee8fe30c9a3dc2761c30504b539d63368421084e3b340c483b1077615a478d83ed1e523b0c02b820d0c863e2c01e8e751f353e2e2b48ecd0cda108421381891e360fb476183b107763ca402b820d0c863b4473ac6490c721b5473a4f1ba0023a5401e8e7a9a2314546884e759cea3b6c01e8fa29daf3b5c00582d09daf14c40754e759fa612a4315861d076e061431783a9030e000429884051fd639d400480071dae0fc416b8f1b1ae22f3c0678a909daf14442898f1a9d873b0c7ab8fa1007a3b5a761c62b0c3a18bc3128ec3007a3e2a80dc7a91005400601b80331d793e5628982ad27a53dde23c80809e733fbc0184f378f52134413b86f899c71ea413b8ce29d9b366c7ca8ecd1e72010400490011eee3cda800c0410b3a400280acf2f07e2395a79ccf951e723b32809c18900ad3ce60048f389f2b366c01d803d1e4616747ca4ecd9b363b3475e859d00823ada6cdcd9b20234044022803f1d7940467c9900d807a3b2a805c18900b1401e67a825aa00709c412d50019e42194c7974ffb9ff63e4c0208f329ff7010c7fcc0451e453fde36f86389b3700246cd8f389fbb194c3258f789e730edc1d883bb07523ce47c74d9b808a366a7bbc03d0b3a3b340048f770ca63f727bac03d008a3b2c7d6800727a63c3c15680091ee93fce0a1815f108e20ea7f7c3b707761eba7f6cf2f0c9e3d1a7f4ce771cc93f9e3fc81468473051411c80989fcb07a40ca4fdf8db609a25bcc361074122ce5bc88b29fb702dc05a8a0686471b94191879c9ecb126c7b24fd5840e069a109c1650255083e10783af0425397e11f84930d9114ee177855101f2397c04d45378a76185c29b4fcf85e6090c0d981dc9f9717e40bc4fc98afa12c27dec20503fe063a7dcc1fd0406063a7d8c4af1f5f4f741e64fa98f721e727d2c66f2869201e403871a9f3f19b423c84209f3b144c2574f97817a20ac4584f918896081c02d4f838b921f327bdc643096d3d96122807701593d5e2638dd29e8317ac3ca87ea9e7b15842ae88829e4b1e7c3d286d70f9d3c761bf87ea9e330de43f5486d90da108235cc6b91e2f1b04123948690db1914436842307ba156c2f485c5092e07aa745c5e71d153bd67a587b285f3069c17c81a29dbf07540d24edd800e39142608ed98aa614e276ac5cb03d53b3e14c80c288c7068c1ab81a488bf118c310845e9d931d243a785570edd206640c88b09d7f0fc41e54eb98602077a757c0ef00353a2e2aa83389cfb0bdc78b876f0e6e3e22733c5c708b938a61798e029c4b0df40748e0d8be605e2701c24906a6063a6fbc4d10799377e0c394189ba7374c1e74ddd89f21cbc27d4dd3a7ba12c26d1c6e7097d366e7ec86531ee9216e1ac868f10b621b26aec69f0d420d642e787ca9a2717cc0b94d038aa633ce2f781ea99c31f7c3a34bd3851e099a5ccc6b900ee1aea5bfc66f08452ade39e8e66940b155c3b649ef8aa612d429a49ab8a5e1b7c25f493786021dba493c0b50a8a03da47ec5c3100a4ff4a3487b5028a0c6c0fc48b781b60432174c2e90dde1d720a0c04f028121ae2f8837f0e8a1faa433c4431e31210e1ad869b0f99208e411804f00a626c2411caf900a225da3ffc25301611ff62b2810c8ff31ec407b47f78aca1dba380ca3f184602dc57046738e020d6431c866b0f9918c62cd84228c5b115c1ee46298c42187c30a80090a7214cc36f83c107d3171c2e584c08783017402c824b015d0efe30f84e3077b032406282fb2821009e0138ef48767009c6794367804e383219cc027116d0cde0138822854f009c42142a5804e340a0f5c0270c61) (ReplayFast.packedGroup 6 0x4f4c56a87f5092604f40a7814902760d943e687db15b2252ca2a85b50686201445087b30aa21bac3b78ad6829f04f403e811b024a06240c2811f12d24f4c56a84930fea05ec1d88625029e054472f891111ee16d42d88ad9159e1f343e7878311a5054603e811b024a047c0a7813d031206144b493d315aa124c11f87f5030e282c049862b076e05ec1d886250776054439187df0f9a405c56c85b5068619d447788f111ee19e4402946d0f661bac3b78ad705de197c17483a1157a2b0c1af819718de2b1416381d882a3061431583b70eda195456b414f830a061c50585450aa22b4459e8ad6827b01f408d811f024a06141d88625027a0d0c19e8ad915861f3c0a6c7110ce504f608d807d024a047c0c285d70292175456686b715820d840c38a0b0ba62b4459e8ad705de06244b493d315aa124c11f817b0caa4fea09bc7df0c5618741d886250a621b8c3d181370981046e03e818502360474563413b876218943358f24826f234c3e7411b824601f608d862f07764f940c3811b151201f46e5855105de2d0459d818913c206145e1817b07620eec11f8493029a04f41a3834b026e04ec6948cb31cc2004461f8197041905360c38a89031227840c28bc302a205341b683690a7634046b4800f00223f3c61f413d829e124c11f88a3074204e409e84cd100210d40a580f6829f08fc0aa8153029e0e84266880117e101f65a0811b030e2a240c489e1030a2f0c049862b160e0dc417582e105ce30fc6b48d2927a620f46e481490926179449b818715122cec0c28bc302f61bac38687091b7a01f42de854b1de92d0608d862f07761fd49f2437182360dc45838b41030e2a2459d818913c206145e180930c560edc0bd83a1290220044028b71187e004441c8dbd16d21dba5b8c11b06e22c1c5a0818913c2024c9e98b71092637221b8c18517860dc41b48149107a35a2583c11b167606145e183b10c4a0d1c1a78d29160e01f25b8c18715122cec0c28bc30c5605ec1d094811002201449b8b691b7a16f42a580b71146053c07b4761900213342a7876096d31bac383807d0b861eca5a0c18913c208fc9e98dc8967f18ac0c282eb05ce2df45d3870d126d1eb631583b7030a254c4a287d90e461dac37587070f592cf631583b70e721db2595c18506be0d945da883d029115be175823b00220e843d584cd0add2c1e38487ce925f18ac1db876c91c7218472f483d8c560edc39d876c8faf18741db83a90fd60b4437287a28f5b1ecc5f947618026124407d856f826a027208dc11b146a0edc0c4818502f60ec431283bb030e2b4c4c083630ade2dcc3e786eb0ec21c243838b1b01962d8c19e82e70172152c72487ab15da4f4c5b7823f1cca39dca1b80fb04fe003c0c581de8f57004411d8fe901f51d8631283b10ade2dcc3e687cf0dae06145698363146a18bc1dd8b71290e2dbc3d587830ec20cf458d87110c711d860c48981047e154417787f30dd605ec5ff892f0caa1d823d5c56f16e618941d887cd0f9e1b5c33587a48e4b1c943ec456f830a2b4c1b18a35068615bc5b882ef031226040bd862f0776521c5b7823f09264fec1dd862f290e19545b7457784da1d1441e456f86861fc40c28ad306c606244c08a35012618ac1db817b0c5e0eec2b78149290e1db43b78b6f0e461bac11f87d71296254c4028bff0f660b9c2dd8b1b0e1a2d8a2b7c7a70c5618741db83a90ade1fac3b5866b0dae1e8a2b7c18515a628d404981870e761ce459580eb019e1f7c78f430991120ada049c61d030a0ea40c38771278a1fac184873b0e7203ac049856f063628d42bb811716d22cac06a8f048aef06140c380eb176a2fb40698f048adf06140c3862507621dc43e6818902f618bc1dd8bc313c2373459d8a891b8635a43f885c3069e15142ef82e106d2521c6e4823f0926228a049c7710c3a0ea43f587230c4a0ec43e6818502f6061c2b7857d0aee0e449f38b410fe2024c08c93ef175a2f042a288f10ebb238429040938fe206140c380eb031205ec563897516422ce406782e106d215142908f1511c6237c3d694d31132228404980f8872306143ae4309a78a18941d887710f9a061418483910ebb049408f877715b10e463b8861d07521fac3918189167e0e443ae93ef023225d42498487167a1ab459a475da7ce1544177862507621dc43e68b410fe215dc2b7818902f618bc1dd88f7125a521c3ae87ab11462c1c08c8975047e2cf2583c189030a264411f8bc4872318941d887710f9a2d049f3861d07521fac3918b0707212cfe0c28bc702322cfa5a0c18516812c1e0c493ef02320db44ba8b0709261abc59e53ef831206144c88493090e2f143568bbca7cf06140c38a17023228b21c8c38d07160e442bb856f030a05ec31783bb0aa223dc4968911290e1d743d486c7178a046459e43098ee218741d493c50fd61c8c31283b10f9a06240c2817b0c5e0eec0c3948727e60c245e189e11b9a2a246e58dc90fe20d3c1778551047e124c9f3830b29a62ffc0a8814d17e310d409a80f6861306240c2817b06120c4c51a811717e22fcc4cc93ef17dd4fce0c4817b030e2cec5b98b711302288c5b7830906264fbe3f882ef0aa208fc2498bff27cf24bc489875d0f521b1a9eecb71022e2fc29eac1170b862fca51ac185030e28d408b8a2283a31fcc177855103a2)) (q (ReplayFast.packedGroup 6 0x614097807d01263c8c31581890c5e3fec01e83ed1d6e3cac0009015080a276211ec0cf1fe5024e04985d90ee2079c023814d00fa0614097862b0c3a0edc0c483a9030e0d8c11e89550b6e0d040a2883b108e223c472815f063a160c0668255095204ec3ef8f470a6a0b4ca3d423d812617643b8815503ce0ec41dd820d008e053403e8185025e3c8c0c48625047a3ccc33783ed1e4a109479586ad05d216dc1a081450b0a239441d42e986c617643b883b703120ea41748983060e1614475889507a60c740af8255019a0344067897f12e61d1416943079e7e06241d886250b6a16c44c3867f12fa1f3c4808707115e26141e38f3a847b0ec41dd8155041a053403e8185025e3c8c1db81890c5e18941d4840f08b60c44174823d0b6a16c42b5898712fa3bbc27287ce85d306241d88625060e0d0c19e8f27130e25c414787ce847b0c4404983630bb21dc40f3814d00fa0edc0c483a905d208f42c18893019a034406788bf04aa25fc4b9895105a61c8c3a287d50c450ba604983630ee201f425482e91092224418e8255029a0614097807d012618ac30e83b70752061c09d87df06e23b5c77f43718c5618740c480cd01a214d44bf42e9829a01f4049862b0c3a06240af80cd01a20ba44bf431181260d8c2ec877103ce011c0a6807d0c5618741db8189075216dc1a081451076211c44788e502be0c742c180cd01a2033c12a84a902761f7c29a82d313a905560f38047029a01f40c2812f012618ac30e8189030e25644d789bb12da0d8c2ec81550b6e0d040a287711076211c472815f0b06033406884a913720ba609d87df0a69079e0a6807d030a04bc7918f3f03120ec4317862507763a2410881f103ce118421689b283cf0614097807d029a0eec1d882111e7e3c8c74481f1031226bc4dd81550ee225b41a085b7012617641b1818712b20edc207866f0b0a23ac44a8845063a050c12a80b3016a02dc4d689b70e260a8a0aac189076218943e68f490eee27020a6c07d030a04bc0a6815503ce3cca10bc64b1e5d079e2138e2a82ab109c0c4840f00b210b20a6c185025e01f479f8f230312053403e8185025e05547fc8f3282ab0614097807d1e7e3c8c049818907620eec1748211008e0fb479583111cae0dc42ec8219081e018410b8f2f1d7e22ac43488fb03ce19fc33e8155086a0c2c475437180fa061409783111cae3cfc0c483bb07620ba410883ed1e56011c791862b0c5e00f47979015080a3afc5a588ab11f619fc33e85c30c360d046d04311830a04bc03e8f2300020862174c185025e01f47919013006e3a22112c0131951086601e8eb6842f06240c282171eed05562da87770b09054e17587aa829f109c805414d83d207c402b8e88827b0bbc2a894a8812704f40498185025e01f43ef8fec827b04ec049411b82361ddc3ba8bf482373ecc5e14093830a04bc03e8f491e7e024c3d48f43023619d430e83b107760ea409e814f17862e145c68773029a2f2a0a7c61d030a0ec41dd83a90eee1dd45c48b9317ea05363f586b5029904f60c2812f00fa3d2479f80930f523d0c08d86750c3a06241d883bb0752054c3bb877513322e245fa813d0fd6053c5ef4153830a04bc03e8f491e7e024c3d48f43023619d430e818907620eec1d48bc313222e143b9813d17962ef43f5814f8d66053636a86390c860832049c185025e01f47a4862507621f3408d80931c962fcc5e485b70ef20d04600814d029e0c44791414f830a06244cf8493047e061c51c862b02f64fec1d08677028602dc05a8be91756472432a8bfc829b061c0c28a3905c20bbc5dc883d17f904f610b8189030a119c09e411b877618bc0c286250762046c3e6807d025e3d24a438bc517de1ddc5fc411b830a046c09d814d0d5e1adc5f0414d8276046c0c2814d17221ab45ca414d8276046c049807d030a04bc1d88625030e19ac0a793d3146e2fe40a687ce829f19ac3ef8185025e392c31583b7031205ec1d881870f4e170c1a787a30dca1b5c3b58f4302a61ab45de8a2f132a2f8c1b0823105de1bbc1d0814f1741054e1a785c3076e06240c2817b0762061c51b8bc513362fdc1b0823105de1bbc1d08ba9029f19dc0a9411b812601f40c2812f023604ec31783bb290e06145fc8783029d04f6040813c829f18941d8818517f21f3c0c38a37029b05344698ba9019602d4770411b8f4e1e7c233877100fa0614097862b076e06243ef866b1e8e1e8c37286d71e4e1dac08d8eb701021abc1128f210fae0abc5db411b830a04bc03e8f430126392c0c4814f023626445e280690d5e2e320a7c189030a26645f786af1219046e1a785c3076e06140bd83b1030e175408d814f090e08643578a29172e154437788ef02aa2e2a10cc34f0b860edc0c2817b0762061c51b8bf70aa21bbc4778ba902ab4ff40a9c2a302a302cc0a1414f831206144c686af1335046e1a783b7031206140bd83b1030e0d84034899d12ae0bbc377898f054602cc407883b0cee223c1d08219063d024e0c2807d025e024c08d8ad8827b01a475b411b8c4a0ec43e6866b0f9e06140c38a0b029a234c5618acf019602e47704093830a2b4c563812f00fa18ac1db87a70eee3d243cf87df0cd61e8c7a386d70ed63d0c56b87531e7501f631583b7031206140bd83b10c4a061c049807d0236049408f8a0b12d2) (q (ReplayFast.packedGroup 6 0x18940a64237876218943b88391029b14ec3e54123830a0ba41898149024e025408e811f030e04945058551031225a43f9807d0ce205ec11b838906c22b0421c812315b21ed44a188f709261abc56a412380fa049c3f982e9012a047408f8125030a061c5058551046e0e24189814908721334439830f071a06244b4867102f6048c479886109762b2c29a814d0cf114d602881f88977048c33881850a6910e60c283b10c4a16d42d985b115b22b2c56786850622234c3e54237830a0ba40938095023a047c0c38125141615440c489690fe601f43388439122612ec33c833f046e133430385b50b662b6456585358d1e1b1c56a44cd928a19c40c2817b0c261ed40918ad8897706240c2896902f612ec309848d09262b2c3498ad48977061425d4439824e0ba404a811d023e06140c3812514160bbc0c489690fe601f40bd846b0cf210e425dc5b50b662b6434d8aca88730ba40c28095023a04940bd81270fe6047c0c48969030e282c177846b0cf2154403e867108722b640a6c691029a2b52235c33f046e2ffa21cc12705d2025408e811f030a061c0928a0b05de15440c489690fe601f4338817b06861ed45ff8943047e08dc47b8ad50cf212343498aca8627049c1748095023a047c0c28187024a282c1778551031225a43f9807d0ce205ec3bc85d706ca0c4c56c85b506861ed44a1894511ee2ffc2468493046e2b2c56a86930cf10c4e08e8365012a175c3bc812705d2047c0c28187024a282c177818912d21fcc03e817b062616cc565868f0d362b5433c823f067e3a4a189c07d05d2025408e811f024a048c1b285d70ef2049c0c28187141615443f9817b114251543924123831206144b4848d09262b2c3478ad4823b0254174811d05d2048c04a4127812a0ba431583b7030a049c08c811f178e0c4c3b743c78e461db2189c12705d2025408f8119030a2f1c03e863b0c560edc09041398ef212ea093c2e9012a049c091c18502462b1a093c095024e0ba2090c56b0ed9046e2a882ef1efd04563448638812b025459d82e9030a0484569409585d201f43388189030a045451a81171332046c21c813907160c4c59583c70aa211ac29a93d5106e24fc4a08e771016133407d813500760252266c2e9022a045c0c28189133228d408d843902720d845c9835f0ade2ed2235c2e9022a28d408b811b087204e459583c70aa206141b2814906c22e4c1af8bb5061e06244cc834100fa19c40bd86af0aee124c33a86790d362f6402785c10d06244426688c711ee026421b846b0d6e2f7a341c189030a2664249814e8ceb124c02681f910e2133404e856f801e00447e78b7c887306240c282e9022a045c4cc807d0fea1fc42bb8bf30d1e1a445ec805f009e391a08dc189030a0ba408a8117133208c411f8b930aee1abc0c4818505d2045408b8999047e15dc03e82370cf21a4c5ec804f0d224f5429a868d0d060d0451a8671076e0ec43cf811b106e3ac44a182070cee3e9c3ad8ffd062a18e40598ba71f6e1b6c1544139830a0ba408a8117068228d40bd83b10c4a04e42fe86050a8a152c2a88bed17ce0f1c59e8b3f02922ffc3d68771279e1c1c3e54139830a0ba408a8117146a01f4338813905c20bbc1738bb5078e2e9c41e8149087214d49ea93cf106e24e4a2a856f0bba2fb439e892e8adf1f64391892e887301f431583b10c4a214438490010f9504e60c4818505d2045408b8999068228d4315817b0c5e227c5ff9481074221bc4628861128a4ff4400876117a219d42b786ef0872228c2e081390b7a1e6407d8be7001e50b221cc2e9022a045c0c2818913320d0403e86710bf61b1c2bb84390a6a1ed408d86ad0d5e24345ef4439831206141748115022e26641a08a3500fa19c4348868f0cf22f6402681fb0eae3f6c21c46ef82f604541a094810cea227c430880b031206141748117133201f43388099009a013c33c87990d26053c2bb4675831206141748115022e26641a0807d0ce2123424987990aee1a3c34985350cf2013447e46738b861eda08ac2e9030a04545e1465591b61362311c48d009e23bc46184368aef06145b7811717dd15ae36a8d0e8a7718741d48ea50fd50f1e17483c71b9514d6174818519e112ee1b287d8885b045c58d43c7830a4f721b8c7df0f490c4633386951bdd0c1e4dd804f16050ba60c2812f042f085c79d42b988f250320f3c0cf05c20ae20aac4790849053e11f86c6829b08fc2498808827715443d041378c76343a049c6690896108a03ec1e703124fc40f3814f03ce402c1d883bb02aa08340a6807d030a04bc0c4862501261f347a4813702760ba43bb877313c90ba64f18779141104ee09b807d030a04bc7a4862507621f340a68f231e7e18741d487eb0276062437086d51e4e3d0c18b87a913c504ee0a6807d030a04bc7918f3f0c560624312818702763d0c3d4898713c6259418b8f271bbe15dc77084fd016e27ea09dc3b7076218bc31283bb0752190c31c866d1e66116c2bc8eef09ca1c5c59e84ba826f01f40c2812f1e9218941d887cd029a3c8c79f818913c2280418b87750f523c9c5018f430db6190c1478bd3107a1c62049c15507620eec1068185025e024c09d8ffb0cde05340c4807d030a04bc1db83b10c4a0eec1d487df1e8e3cbc09b891b13fe1f3c28887a30dc63bba049c1e7029a) (ReplayFast.packedGroup 6 0x13244b24b7d84ea2df2728c64b24a5392e32593449c9307740cf4e478ca6192c9844e318b421092715c271032538a6329864b25b9383e13888c29bdf09c47184ddf869605120eac1d50526067a6eac7a91dc9372632592d29a0703b406b44b389660f9a679c6330d7121561fa81c7134119f642a867c99e313241388d9499c309d405e4c018c9e45ca5fec3f11bed26561f884c713292fee1f884c9132b26541e64bf98c96469a5fbc65317eb192c9424bef838e2fbc2808f5e97e713240e3881981de0fd429d881900352fc631987df1e2e501a5f7c3f3038e3aba5f6c4c7099247d25f3d27700824d3a5f1c64d1ce52f868b58bdf8c9645b25ecc2770e012f4e2a984fa97a3185430f85329797063ca46862b0a65116622c81ea91f3011447c4bc797f61bda5e2c6210b960f025e0c24d04a6016a5dec3790d812ee602b8e0f00b9196e1ab820c8113196c044886e976f0bf43b7486985f61564a084089811221a447e446787ea119a434c0891759119e0e38a06811323ac233863308961034434846711d6024c2c385910c6a18cc514864b1da224340f58525097e1c5c26f874b058e02225dac351299126ce1ab8ac313652e365fd8f3693670ebc1ab80af00ad205e2a9850288cf2e342334501902e2162233c26f08ce2ed48a2917f22f245dc8bd89b3119a28a42588501095e15a42bd8505227a1e249e1813105e20d441504bb588ce2eb632589019202461a5d5c2c7037527062bc901a88cf09bc47580930ad2119c8a2917f22f245ec4e084b088cf002c4758f2908ce2674325912f0a2622cc00289e49753087c0dd4ba7808245025d0cf9d07e23eba3bec7a90ef92e760ca867f10ab23ec42a4b9b884e36525cbd3d1095d2e561f88a069723194c8bc465b8cb613140648b909727192c8974b8d971a2674263898c97232634268898e971b45fc5c5c4c722f12e1622d83c0958701742508056917f0dcc0c7442d887e22fa092cb85024a2b0c08f8ba6824b04942164b85961e34a408c8b9c8f1b1e341aa87ca96fb0c5412d4b73884a3fac6794b718c2a185c2814b6f8c42189c281479b8fbe1e6a5b4cd1d173603445314b4b8bda05ca59fcb3f174a033c5364b4185ea043259fc0d501a628aa563c4bf158e130a314c0050c512cf61c081789657061c0614b07848a02ba4eac9d5224209c48b44ac78b8a140a32dc86f0c6a27644c68a2912e62b1c1398005160e22c445693e1110223fc0ca81930dee196c9e381e522b92c1e4f783cc95b314940f54ad3a2ae193c8b14ac7a2ca2b163259166956f03bc7cb41598326056442b4a378b921f1a51ac12b0b5128be23e85e90bde2622514ca09230219248bd4a098c9e192c8ca4a01841208040c749ef93ca40c429d917a93cb192c1f8903693c73b6c3278ec693b312ec8a249d584e609dc88c49c1919a26ce42993bd11ea064c1e686630ded267e8bc899d8c9646324cdcdd50df1266631a874b0e9215642f88532932b22b49eb8f9c9323001481e48fd91fa45da4c7d11b0c96447a4c6d17f0c96464a4c3c7df10e525ce163826892cb235c45884af07ca0f324acc3f1079925062af80c2925f17142e58422924f1564063490d88e210fc21044b388ce12cc21246318b3618c46818424920301148ae48fd808a455a47cc0432271104e45793d9079e104c2584501a96e460a27fc5010c3e13fa475c3c30c8d236637c88ff10ad10a62148f5691870c5c8084873812621ca3fec6530ff921ce31a863310e6108a45fc44903d522de2d3807c913f0c642be93da9127091402b487388923da2437c843101121a68ab8851808244f2421c6530c9a45ea41ec421084a109c2b48dd2906f131c264912090131ff48a747ff8ad2109c7ab47fd8c964542311c1830c4504ee0c0813a8fef1fbc9e6411b8302046a09ec1810279054e0c1815282b706040ad41578fe6055a3ebc5d711f107460c081d08fab120c92c47b38c8638a2353c54f11b114663f9851888d70d3c3534369892a11aa0f3c36903cd1eb62218ecc828317040a0470985ce249a314c00b0c511bb63f886ec83b712040ed430f8e120c3a0a7c301029d02562a880948f5719a480e41d78c82075a194c6df06511e8617a88b68f33179c4f746318cde18c23c4c6dd28111e0e36e8ce08ec31944728410f830e043a3a9c5c3106d049e31f81268e4b0df49dc47178aba4722388c63f1fa91bbe1c28fac8d8f0e147e5469b8ac224da34bc3030fed1a0e2ab8ab68ceb129c3ff462d8c7a18b22dac3030ff916b61bc8f408b57173c42145778ac63c322bac64507b915be36d8e868a770fd41e64535893602b2266c35b0b9a1f3225dc64b228d11ae3108627092e0f741ed864109f910e62d686150b550e4637082c904d10c4e1d683af276d0c462a6865d0ebd0c3e1ac82fd05d31f2c30f876e848717243e54237848208a20a7c55d0edd05361aa87890f95049e10381a2824708cc364411d84860dec0d98228812b0bbc3af407d830a01f433882e9012a047408f81250626052411b81230bf617fc2ea8acd024e2b641a187b5128221840c4818512d21ab40a78ad4824f061417483130292025408e8125023e01f411b81230aea17fc2fd8127030e282c177818912d21fcc338817b029a199c3c083110c722b2c34b867900be014421b88c91d2a0c3c235414d8762)))) (q (q (ReplayFast.packedGroup 6 0x7047aa43e5803a260a0d6ca1112de06b41be80db0bee05e20d6c96f142205fc0c1817d12d22b2401480a7014a2af40d686610cc62b5456b94870aca1aac73e41ad82fe05f4508818312d200a455e80a515923d1c00781ad02fe05f455e86110c1e0e741cc81c910c6225c1f283fa9e8f28440bf818302fa3d820d6c1a91e8e06b4560496f942205fc0c1817d12de3d8600e89691c4a25fa4b7ca111ece05fc0c1817d000a009400e896912ee25ec02b837d07c608dc762896f143b086c0028f6e942306040bf817d141600041be80031ece389451086c702f218642fb8f61030625540528a1d260a3f345085305830205fc0c18955000a008450c83e31d8a086c7b74f6182fe06040c189551de202b4753c2450d7d21f6002887c9d1b3a347b081ed1d4d4bd60008ef0a56f12ac2c1526386e60b5a7e0c3c51f813a360f781f11d193ffe32281a29f9b00141144efb800605e22bec3c50af93bc625394c69dd73bac7e08ef109a23ffa775cefb1dd6132c7e64efb898e132477d525f83a6068a7ccc64b1f313d9e0028f670ca63e3245fc2f1117d43d626590f4a4bb0af41418268a49b13140634b698db609aa59fcb3f16d149162e285eb03d515f6922924d0af615f49c3524da71a15fc9c15245a4c6497c2bc925ca4874adc2bf857d2559205e40b9300a233446498292450afe4bd288cd1190afa15e49215119a2324932980c6e709812dce4978b72a5c3171c20a85a8a5b70a0415e94cca38b26ac29782c90722000c7da80eaa3831b84163874e9d5b3ab496d92e109964702756d3011d5a4712980c4d109924c02a6dc12b29a30df413654cb867a532aa66c6e704d1532e172889890ef21dc4a954c784a602b2a60c6db051e09a43d9826aa97f1b6425f8641293952ee36c84c086f70dec123818ea96f15843b354b580b2126c03883c08d3b1a8434e835b0b9a1f2aa58c7831e4e1e225b9c55316e51e6e335879aa95f17142a985e703d55276a4e83dea95b37cc38e54a989461a72a53c3770661529632592c6a93f0cc41bb812c9d173a2c2208337084952761f08e8b09813ec62638fb0a9274b1c32592c09dab0f7c1ee85531da9524622283dca91b0a44064548b862e4f6aa44c4c707554ea614e93be83cb1934329866d265e0794263803d107a11e48bd41e583ca062c7fe8651274e12dc9d4548380f604ca83dc4791079079632981e49037178c40d47f78bba1fda20fc497083d2f8e3258be29dbb1b8c76e46318cde18c2235c7f108d538e636f897291f300fc47c4941890a048a3d6c6690f592436336890c83cb0794952425d928203220f2d07b0cda0ab40df815904e209bc99781e50756131406491f083cb4f844408e3903ca0972a3ec03d258151ee01e906ca0f741ec8bd9479807a4cbaa39c103018551be17d82a0a8d719448805463898a0322a2fc5a1026151760049186a7c74f8c325945d001250a601d9428a8bb4f8c32593e30ca60104963545ba18a193485e5457800a40a2a26c6d70cce3e22a25d2cb0c924b1aa1fc64d27694e5e9ca8649272d4fbe02193eea877131c9d75433801228a2a14c04122b94f8e9f18009285150b6975864925e150ae32693a8a8535034a12c0412581452e020803b229541ee000907aa82b19348ae540d80823f52839c64f20e51076336841ca817193c96554098012455a9ffc00520614fe636b9424a7e7194496053f183d22e729f7c04126554f9e01990e4a7cb11d4a0653e380824f7601d91568757235c45883aaa7ab122448a53d38f72512a9e8c5111f612f966dd8b61022e2f929e7c64f26814f3632791158c9644529e4c64f0c964d429e2c649265d3dde3378f769c6319bc71853b98c924d9a9d9c649275d4e66327921ca6db154c3a5534d834a069c0e78fb8a61300e486d52fba506460297cc47923054bde2b48092a5bb19b425b5285900a1eda941c47912414966a399400a3ab15f49cc51c98ca2194c8fb51a7840e1cba8b9c24f015d45a61588515289124862648421084a109c2b48920a2c71ee438f51478cde246a490c9211e3545062d2807ca12300dc8484f699ed24eca890c8df0a4522de1d4862507620ccc45b51198af64bea87ac275113d19f633e8190a18f19ac9f150bf81f62e5ea698952883f188430c849d0b4e107a16cc515172e0b6281ec045007e452a266c4cd0e31407621681eb0b1a107a80dc66f2829405e2e78464a02b011401f915aa00319bc9f14ffda54a190c9d34ffb918a20d27fcc35105453fb632693449fd3186422d4fdb8c924e8222cc45108b13f56326932e9f9703bc05e4eaf87ea3aba7dbd34d0c764d3a7d9d1910c76464a7d7d3a50c764e9a7d6c64d27353e9e2d080929f3b4a0432692a49f2f022484b4f7f874e08327bbc5a108453da632692f88c47170431146598cb21bda7a4c64d27293d1e1bd822887570f3c1d584b09e8719349414f4186324cda79fc4cb09613c9e17b876e9e4b192c9b64f1f8a2624a278bc8c511e53c56325921a9e1b194c90a4f058c96488a77fc64b24e53bd632593069ddf185c0bc4ee5a60e18ec9844ee18012471a76dc1e504b53b5e46d84d69da3192c97b4ecd8c964cea758ceb10c7e191487a4eb1a17e18f48634e958c964442730c4c91cc13a2612694869d0f4f2412d4945a9a62512739c4cb1f39398626391d49caf) (ReplayFast.packedGroup 6 0x1f7c31e948729e906162cd930116fe05541eb901a826b01f40aa8e4d0c56187409a866f08561a1a09ac07d0c3a18942d2815507621894105879b0c8218f43e7407d87620ea4742832f00fa187431282190b5101f61978155076e06241d886410c8a01f41f68eb31d8e0aa471c813500021a64790803b1d7504d64d081350c9a00d4790407d8c3a18942d4807d02aa191431e8641065e0edc0c483b11d8e4c0415483d707aa38e402c8215030a268409a88230c9a2d1203ec61d0c4a16a403e81550c8a3fbc31583b70c821dbc31e832f0dc239341d883bb07523adc004800117961d2c202825f09fa061c5f18f5c830f0ec431287cf076e0eec1d48187038619347be8f811f0a338c77341c3830e40247368ef703862f6209ac155076e19141dd81d90762189431e86410f9e4024802900f1e7639b477b87a9038604d457749a182aa0edc32283bb03b219041d882a9147a061c73f8ea11d223a3c7558e4f04ee07040778a3e865f39d419746878a6652c2197c3b10c4a0554197863d0c821f3c1d4807d0f360cca232c6df18e50cbe19786df0c7219b41058ade880b39341db83a9059e097c59542198cda4fb20c2c189030e3ce20aac1851d7a1a1c4d0862f0c4a39d410c84651f3619a40aa421984321012343c9a1080a1894317821908b910162028569030a27fc01d868693ff04b47954405880a1a1e3438ec0880b3c2c2028fc31d963052343cfbb00121a1a202c1851cea10140968b94880b39d42548a3d1c9a18ac30e81890c5e061c7dd85330a2627fc55680011cc610140098de49343366c4d08e7b1eee3cca73dcd9b1f7e402c01c8e969b3739ec4d08d9b1eee3d5401b8f229eab00d473dc9a11b36086473d8f771f413d3663780309e8f18ec9e94e7b9f3e39ea759c61d076218941d48eb29e67402c74b80351e553cbe3708bb4934339d44d04f0f8cda1082785c03f1f7d3c2633486a49d67169c742c33500f932e63208c72947b393465c8e85006628f47594cb99c9a32e4787818907da3c2410cc219201532e62078cb91c9a28f67858e4d14793cb600b83cc843308648094b9d8f522e72765c59d1d953c0e0c28ebc9cb31b743a54cb99c9a3acc01f8f0e982b00ec7954b959e5600ec7604a3d8012194c78146878ca63db20e1c1c30d0e3de24d1cc151346004c51e4b459ee22e5472c41c3837e070c7ae49b795fe013c4db49e795e6283c05c8afe904706244118b4513ce013465c4ecb830a04b2763c18709ce031275bceb7007e00ec7994eb79d6e010c7654ec5888620ca5cac3f31ef122de2638b94865f22dc7d2832e9c9b39340058fdc9d7b39d40964e4d830a001c7638e750076393245bc61d116d3a9636e8ad6975f3a946b880d1175d3a9606980cf179d39e62d1812c9cd3005c00a895a9c9b04b47974df38dc62b5a56fc61d076218941d48ade976b19947b5432f8c3a0ec431283a9065d2b7e19a85a900f92b6e3728ad78cce3daa197c32f22812b5613784c51b291e6e36e879a8d33194c797803b1d8d1a1e0e381c31e99086610c86250c5e0f0c22e83b1077608443438699030a0ea456d841500fa04b419a901b065d268603e818507620ea456a42199342081c1e18fa315ae2b7c5da8e75030a04b40208218976b061475e8e75007604b47914adf87863e8c23c8adb9cea109256bc18507620ea420c866f15ad28d64e2806b1325268651a842707620eec106844b134128d61e1862f0c4a103c22d86870d3218e42078adb0c3a06141d8862507522b7c5da86e3066228d25dac61d030a18942d285a30f2e04aa56fc18507620ea403e812d065d2b6e30e8185076218941d486e50dce168c56bc07d15ab04b419a49a183d23e4c4d08001201926867ac8e691fb20fc44d081c71fe92b3608084ef01892b2627684f303d52236446875e958f0c04560c24903b92afe1bc8334943b073c1408a1d03492af62ae8df2943b18d41344a118dce0ddca684827904e3f2a4c2c85f0219260ea4a8e03034d25be1638bb51c7125a63e487cf0b12173498049138a722b1a304c1b7033d09e6304827890fb157425f4865800a077a431c005080d217e2ac855f097d183e37087492382180e2ab8bb68af71b844b94535a98a100a1f2c24f01610e7675294868733154c2e681ea871f0d643e5421b8bc21fbc11f945883971d2c3f541c989f6393427e41ad835a49948ea9392835b06b49d1857f24cd06b62bd857924e1038e20885b311de239c2c24023800228447b3817f030605f400781ad004625a456480291de22af456a866101c62b3429a8f6504962b0455f81c910be242c63641c9873a0e640e481cb043607b473c40e38cc205f40bf86110c1e0e741cc838f15b631b41bf82f51222244c44b886507f607241f181a915a2038c3a282d6871f1984308839d07320e3c30186c9120e244ca2a8865280219440e44023942205fc0c1802307c905ee3648f2d0fb5008e508801d0046284406d837d02f238942fb817f030625fc4bd83e31fc1008e5088023142205fc0c1817b07cb0074012897682f7389450880db06fa05e42fb8619035a3d9c0bf818302f625ac5758ae7015a0f8c1228ec5143a2b7a0bdca1101b60df40b881790c2e1e8471285f70bda0bd40d6817f02f6060c330866307ca3bc44bf897b130a0f8c002887d0d2e04c47b782910f66)) (q (ReplayFast.packedGroup 6 0xd8c09f884b11c2150c1d185bd0b6e323464886630c2e157c2ad8a4d190e03441f185230e461c9c64b87850fd5198e1ad835915e616dc64885af168207aa09fc5430fe605fc0b0815f00c2019c06680d1135a293405680af0052011c007802b1806321c331848307c60fec45c872127fa23cc09f85bd01663aa46464ea182fe252c4a893fd109e23dc0a28161090e011c0308ea096830d6c1aa8359190a0d8c579811706760ebc2f385eb191e325c3939403129625449fe884f02c2057c0308067019a035406889ad190629340568b41008e02cc09f48e982be21249fe88470fe605fc7f98145016613ec47488a10a9a15446438a4d07a20444644802b009e26b2474c4830902321c1e88c888ed71c1c3b54899819a0d6c1aa8359190a0d8c0af884927fa0f4c423862708fe1884579817f067617047f981450166013c4d684a7094a126c6498c8719161fd43ea88a1191e15342a78c95149a1c1c73d852f09f905de08b811f170632442f68176810f0cec42493fd028a011c1e9884706b60d6405d84c51d2e02cc1d683af010e04440158c870a8e226430987f525ea324a44cc35b06b20ebc244848f0b6b3224176cc9302131a3c75a40878c4e15942b18559016232546438c8f00521fcc60187d505da322c44c8f65045e31da032cc8506c6045c0be83ad06760ebc0af8161019a018408681090b6a11bc313853d0ac632546478c870fe603546418065135a00a40568c03008e0bb43318145107e19dc422946d07421f543af822f19161c9c63b86b7192d01963f98c8506c6045c0be833b00ca124463b88ef27fa051404388a305da23a46014eab891223bc9fe8145008e013c750c0ad13593a5e7488a4d016e3232748c0bb016a2952747ce8f1d222d4c2d88b569d2316cc2dc8b629d1f16f42e085b71bf5033e06782e101f1058e0be848700ce178c0b14e8b86061594a084e8586ee05e21c6c02528250e2606c86c684730e341c482389cff172c24e81ea838712840e1420f849a1a4c108820f08be0d5ca4a4e7b8aca0c0c3b54e758e621f62736c1810aa223da732c86d0b8a12d424f84210b451ce61f180d30a45195639c8a048a2f1d0c05c85bb0de6195449f44938926145a5bfc2e716fd398e06880f883ef127434d876d0daa07dc38f4e4f8dbe14ac2614e4da62e1b6c9aa4e0386a20dd40c74de5819203140058868879b064c1e6826f24990a96433863d0f560a947624d9b89b607aa676c4970815339e21082a508450eee33684450775338e26d856310be18d41ef498389ca260a661d3e32359330690b921d0a22486265ac0b7053d30561a0834b068e32125f1c18d11d92f6662f85b918a12f2e4f183de972b15a40984b8989563f14a334b87a53e4a7495984d1236d2e065c0827104ee4dc25c0d20304e647725bfc0b901f52de64df90ef062a42ea4dfc31b062e42ca4dec145063e07c40f692ba93630e8433b8142920b174c255853f1dae23c2400c5d50902038a33cc54511dd197e176865f0ebd0e6e057839b00ea01dc5c0439b970e01cc63e422584662de20adc53d0c2e189c0c0850502b602d405b8c91190a32346438c930ba6047c2ae87f50c2623c464a884529a651b445d82ef0cba05141888047136203e428d83fa82b714f4313815b0736003c1128ce7137a1fd405780b1008e24542ef85db171201d466a4225801e14f431381810ba619e44828613008e2114058880f044a26ba33cc0ed0fea32d4676811f0aba032c0988ee2873714f40c086790ba6200430987f5073632d44ddc11f053d200642294d3101e03ec1738c848cf314f430b81811966324465f8ce705ce1fd414f80fb0226045c41a94d30cf2202c3ea817719aa018403a89bb0a2f08fc04d415b8a7a06043f982ef137e03ec4008e77125a23c42e98cbf19ce1974188851702b526fe3f987510a0a14f430b8627001e26c40238915120a177c2ed8b89137a335403a80ae9363060400780b116fe26c44de85b70ba626fc3f988ef27fa2e5405a8c87002626b25cac519019a03440a1811302ea19e24dfccc3002626fa4deccbf002626ea4d8c9bd1982124c4d849bd8026123c4de4b7f997a004c4dc4b73875e0ed41514b4585f60422595c4e714012bbe2cf8e4095bf471429782170252262256cc045006e433a564c5ed0be6262251eca3d20aa415c13a9040947b28f483b8277208928f61398271208d0dc636e866b06e128be06180c504de1314a244a01940212fa03ec07d2981280603e949c93ff01f476a49e380fa2b221ccc07d07310dee03e837a934301f45b9498380fa52fa45fc07d248921b603e94ae904701f445f47b380fa260a34cc07d1d151a1e03e934c88b301f422c463180fa4072317c07d0c6110b603e842c8c5701f450044eb80fa13aa312c07d1f71187603e8fbc880b01f43d943d580fa380a1ddc07d10d9009e03e802686cf01f41b3433980fa0ce219bc07d066d0a9e03e82a6854b01f415243b780fa52ca0f5c07d03d5063e03e818e876349ec1d4c65325190cbe03e86df084a3fac261847515b1085e16494a2842b1fbc1b58e648387015480f418983fe09447ff41878c964c320c2c641096d05563339434826b3e7c2d1407d9e0601f47c589e30076085a03ec07d0cd60cbc03e8135030a0554317820b0c7a2fc20c2c155030a18bc1dd8a2f0416) (q (ReplayFast.packedGroup 6 0x17440bf8eab0c2601841e98571170617b42fc85f71922325c645877901c501261ac835b06aa321457985770c2e174430a802b190e05fc19d8049135a019c5c1836300fe254c04d811b0c26120c64583b70bd2325c2428c9082370d641ad8355190a2bcc2bb86170c2a321c3f78c97076e17ac2f88c8b025e323c1f18f308137185c2e8835b06aa0d6464283ad0a8e15342a08c8d192a323c3b585e70be21c8c6488c970ef21f6203fc33b075e21141e981450ae2011c03080ac80cf15dc0bf85ed0bf217dc2f98c91192e322c64787790fde0d943ea8895108a0c7c01b814480930d641ad8355190a2bcc2bb85d10056321c0bf83ad06761244024807f149a153c0338b830bda17e42fb85f31922325c6458c8f0ef21fbc1b283e311e223dc45d895107f619243ec40678c2e174430a83630136019c64583b70bde325c64787ef01a2275a04dc161109a211c40588a1073e026a03fc33b06b60d645798355190a15dc0158c8700fe050c05983ad009212442e8817f075e08945c1806502ee046c42642258c2e17442f685f90be61e846488c97191e320c3bc87ef06ca15044998e7482ef124430b85d10c2a05fc03380651916211c1db85ef192e323c3f78541114101fe2488c8515e6185c2e8861502fe20ec422817728aa08945c1806719160edc2f78c97191e1fbc2a086128093321457985770c2e17440078013149a504408880cd0166050c41d9455108e08945c1836302bd00ae19d835906b60d546428af3047600ac4d6807f03d615dc11e8049028908f66428af303d615dc2e8883b28aa211c4728177044a2e0c1b1806702be322c19b83b70bd2323c64b8c910ef21f6428a8582844b17442f685f91922325c1b2848482ef20ec472884728aa21146428af30aee17440bf8573191e15c45c185ed0bf217dc6488c9719161fbc1b287790fb2121c2c185090c2501fe1ac835b005626b45798355190a0cec1d783a30c2e14f42b085550ac6148c64a8c8f149a0bbc048806100fe3f1c07d804f106a322408dc80b0926324c084c68f290d02460478143107e39dc07b87ed019a05e45c1408f822605da03fc35906b6158c5268561192a0bbc3f98555191e2bcc291853d0c2e05fc1aa8c85075a0cec1d783a300c20424027808f0122322403f8143101e044c08b8c91170605d406685190bb617746458c970f0a4b8203fc83f0cee4ff473b83a111de1fb41b085db170631dc03f8c8a8213158c52680111806003c2b08c9505de155464785230a7a051c41d883f10ea39dc07b80d319063f3c0ee8c7703520d84118821c80570d6c1ac8af302fe0d54642833b075e0e8c0158a4d047a185c29e85610aaa148c64a8c8f0fe60bbc08d800f016202bc0238147107e19dc4228e770fda2e0c039807518ee322c11285db1926184c240810882370bbc3f9829f1f8e044c08b804702ee2e0c058807302ea00b463b80cd18060d84117811a8aef045c08f8b830bda324211ec3af047a02c4000889a847b008411d81eb0ba20d641ad802b149a2bcc1aa8c85075a0cec1d783a3015e001c004806d00ba51dc5c18ce91906045c1b18e97047915ce2e88c850be6179c5c181250ae30d8c0b0402b875a0ebc0159413000e02ba11dc35b06b22bcc1aa8c85075a0cec1d7861f0b9e1efc2e685c91912324408f85b5107e21049fe8e77101608ec2b8802b0c0915c65798c8d149a15c402e80b08ae3003c0168839180508ee5798c890aee3214648811f191a05fc02f89ad009e123411d80cb149a426c8538e810a9623bc2b8857321464284331c66d081908ee11d86058192044211dc00f005e027411d8c028aef02cc74b81110aee003c0158c03135a013c246823b013916d60a28143009e02cc74b89ad00560442291c55b0ac63a5a043c35b06b2058c0438c8b06aa32141b18af3022e0ebc2d786050b7a16dc6468c910bd221b40f58c8f0abe156c5268c8701a20bbc0af884b1cee398c0078013135a01c4057416386b60d541ac8c8506c62bcc08b86190c4e058c2e085b71912324419c84a1093e125464389ad1926322c32e806702c2238c426416388fe0d6c1aa8359190a2bcc08b87f302fe0eb419d813f02c6212442393fd1142050c2a685430aa202cc6438c8f149a127423788991911058e23f8621190a0d8c08b87f302fe05840b193fd11de15342a18c87191e0cdc2528c8b00ce26b20b1cc8506c6045c0b0833b0066051209fcc85022e1fcc0bf833b191a1524477861327fa0f4c0a180b300ca3a5a043c35b06aa0d64642836315e6045c3f9817f06760ebc09f8c8f02c6021c41d93fd28aa211c0b0806100ce26b4057800f0a4632342a4883111de2934241802b190d148e1ad835506b232141b1886d073232442f88c97090b1de43ed416386b20d6c09f8c8f15e616f433185531919021e1ac835b027e323c1aa8c8506c62bcc08b87f302fe0eb419d8143016612146468e970a9211bc03280cd010e058c4d6448586b20d6c09f8c8f06aa32141b18af3022e1fcc1d6833b0b9a21b42a98399192217c464b84850aa2293423780cd0a5a23a2242c35b06aa0d64642877906c62bcc08b833b075e3a843ed413f86b60d541ac8c8506c62bcc08b87f302fe0eb419d83af0a8604fc42385231142121424085b4821304246444523875e0cec1d6835906b62bcc1aa8c85022e) (ReplayFast.packedGroup 6 0x2bcc01585b7192216f4646886d0b8232242fd85af075e021c5c185ed03d6156c2af8a4d05da0bbc6438c8f0e4e32141b28311128e248a024c35b06b22bcc01585b71922170464485bd191a0ebc45f855b0aba157c6438c95149a0bb417783a306b60d6457985b7192217ac3c287eb0e4616f464686070cba0c441f5892b0466218463b86c50d6a19c44698a3680570d6c1ac8af306aa32141d6833b0056321c02480e30136324c03b81eb0b9a1f0c2e4876f1922325432e83630212322a03bc35b06b201dc64b802b190e026c649848f00922bcc1aa8c85075a0cec1d783a30c3e14f405880f50aae15946478a4d1d2e056c3c287eb0e661cec3b18c830f8e034c1708bb501ee024441a800910c207646368c0281eb0d6c1ac80b1191a14f403b8c970056321c04d8c93091e01240718af302fe0e8c64a865d01ea23dc30988a1125a244442288e50236323c09187eb0e461b241cb875e82470d6c1ac8af306aa32143b887851922047c95b411b86b60d645798355190a0cec1d18559149a3a5c065880f02361e1464840f586b60d640158c870136324c64a865d016201dc64b804901c62bcc1aa8c8506760ebc1d180f5191e15645268e970196046c3c28c910baa0c7a08dc7eb10d6481c391873f012a099c49291dd27fa0c640a140f586b60d646438c950cba14f430f848f15e605fc19d83a30a0a174c2ed85df0ace32446458b830f0a1bbc39186b30d6e31dc0918233121652aca368c830eb21d0406d86eb0c7205e43e384bf0d2a04d2058c35b06b201dc64b802b190e026c649848f00920e8c1cc855d0236157c6478c950f0a293432e87eb0e460fac0e882330bb631dc35b8c8a80ef0d6c1ac809b192601240158c87027a07ac03b855d192a19741db4077809204f40f5853d06b60d640158c870136324c24780e315e60d54642833b075e0e8c0588c950cba01dc33887bd01ea17746478559149a3a5c06592070fa602541e486c481eb19c40bf88f712221b12058c53d02fe155c2b28c8f149a3a5c2ee88f10c26245473b8845008e050c0898117170605d406680f5001e004c05889ac827b038c1ad83590056321c5798355190a0cec1d785cf0b9a17246448c8d1922151c112407786b60d640158c870a9a01240718af306aa321419d83af00ee07ac2e785c919120894648407786b60d641db8c8d06aa32141b2802b190e153404d8c93091e038c579817f06760ebc1d1861f07a6323c2ac8a4d1d2e0f942f085e519162e0c11e8c830e5204f404a823f046624944d68c7727fa01dc047814287cb0bbc0bf88f10276245473b823f008e03ec4d6800f01610f4e2ee872711ee254449687d90eb21dc437587c6876f0d6c1ac802b190e026c649848f009217341cc81eb191e157c2ee872703a229321cdc3650bba1c9ca50436386b60d640158c870136324c247804901c62bcc1aa8c85075a0cec1d781eb0b9e17346448c8d078a151c1128c970d6e31dc09189110cee225c40783fd01663a5c0078110863f323429e8c8515e6324408f8c871926123c0bf8a4d1d2e056c4078c8f10824ff42ab886111de325472f81230bb220c44d68177801e0e6a08dc35b06b200ac643809b1926123c0248af306aa0cec1d783a30732323c2af815b149904266468547091e05fc08f85d511ee184c488884518da397c4078145180626b474b804700520f9204dc04906b60d6401583af0212325c35486ad0136046ca43413f81ba11ba08dc35b06b232346458c8706aa32141d187bd0d1e1a243f58c8907b218e49f683c50e7e323c1f1935d27020c5c98d409b86b60d640158c870212325c02486ad1916120c354809b192a15340718af302fe0ebc1d185cd073207ac647855f149a521c2ed87bd0d1223c43f5863911c21c8c3a08739190504261ad8359075e046c0848c88823701240bb81eb02360d6c1ac809b192a00ac6438af306760ebc213813f0bca17842ee8b831916323c1cc8559191a293474b80cb078a08f4641872923d2019c1ec423d9c4a1c9403a8113135a004c418413f86b60d640158c87091201240bb81eb06aa32141b2809b192a15340718af302fe0cec30988a1108a5154a0087270e52323c64183990ab204fc74b8b830286044c392423b878a47aa112c48902fe047c3bc88010bae3aac645861300c221141e98571028a2e0c0278075135905de1ad835506b232141b2802b190e026c64a854d01c62bcc0bf85cf0b92322464884890ef205862eb8e2682370d6c1ac802b190e026c64a854d00922bcc0bf8355190a1c8c0b081eb0b9e17342e4811a82c3187c391835b06aa0d6464283650056321c04d8c950a9a01240718af302fe0ebc1d194870f7a1a3c3448d0f19121b7c24494a10bca17842eb85dd1706322c6488c8f0b4614a423c81788137038c1ad83590056321c579817f075a0ebc033948701361f043478c970ede1a5c3b48c890a7a15742ab8a4d1d2e343c39b8489191e320c2ee82e101a6142a08dcc89191a324424487d681c70d641ad87f50fde1fcc6498c97192a026e1d78067075a521c33287c10c721ccc3b440678d12521a024c35b06b200ac6438af306aa321419d83af0c2a185c2bb80491912026c03387ef192e17e41db85eb191632440978411083a3cd204dc61706b60d641d685470a9a323464a807f8e0e1dba033c4890aee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcec1d68c8515e601dc64685bd0c4e11fc0bf80b31d2e0434088800f00ca324c2518499093e321c1ed8c8b1912017c1e2809b009e3a64043861280cb3a5c1d6862701660444007810d019a0e8c19d8c8500ee32342de847f02fe1fd404b804f1912127424a8c871916026c45088f3108e237c39080651706037464783e307f2132428f409b8bb6178c64780dd1705025e11f87f5191a16f430c847f0c4205fc043809d0c2620749fe81450226045c08f808f1706324406e8c8f179a176c2398c8a80ef32342de86270bfa151c2a4854b0a7e321c64a8a4d191e12742528655191226b464b836500ee16d43ad8117016604fc5c14077907651541e39400802b00ac1ad835900ee324c2518c87002a15342a78c95149a1c1c34b401586b60d64579802b00ee324c24f8c890b82126464584a7135a128c643861908fe05fc19d809701661d6c42088451016005430987d50bc217546478c9719221e143548e64802b0d6c1ac8af3005601dc649849f1912129c4d6804f0946321c23f87f3073e325404e8707029e0054601409786b60d64579802b00ee324c24f8c890b82129c4d6804f0932322c2518c870c4e11fc3108355190a0eb419d83a30122021c464809711820f0c1fc81db07c6324464784b50391025e1d1833b06b20d6c1aa8c8515e600ac23f80771926129c4d6849f1912013c2e083ad0c4e128c6438091010e1264645862102fe2dbc27d8707192a1fcc30987d50baa323c25a8c90810f21141858145012e01fe030808e80ef00ac313847f06b60d64579817f06aa32141d687f500ee32442db807f0942127424a89ad190e322c2ea8087191e1f542a083e3108a23c440788bb016602441fc83fb078619745b7870719290246007801302222932043c35b06b201dc648802b00fe125464585d5093a321c25089ad15e616dc3fa847f02fe021c64a854d0cba23dc4888e5e810f0d6c1aa8359190a2bcc03b8c91010e203c059802b00fe125464585d5094226b42db87f50c4e11fc310817f075a0cec383876b0caa13f43918735192e14bc1b28985043652840798a4c810f0d6c1ac8077192200ac03f84951916175424e8c8715e616dc3fa862708fe05fc1aa8c85075a20ec9fe945511de153464a876b0caa1c8c09c8c9680ff0d6c1aa8359190a2bcc03b8c91023e16dc015847f06760e8c644807f0ba617542ec8c8f19162e0c24d8497135a321c027823f028a186c42080611016229c04e8013149901fe1ad835919120d546428af300ee324408f85b70fea00ac313847f02fe0eb419d807f192a058c5c18091010e26b4027809b028a51c46474087875a0d641ad8355190a2bcc015847f0c4e1fd403b8c9102c62e0c0488087192e047c2db862102fe129424d8c871916153432e841111ee228448888e51282160463b84a90d6a234c27e409b8fea05fc02781450c364ff403088ef1fa6154452640918b6e05fc059880f27fa23bc2a68551190e53c4526408786b60d541ac8c8515e601dc648811f0b6e00ac3138621075a0d943bc85d7010e3254383876b0e461f644a593fd11ce203c2c180b3095213f2043c5d706b60d541ac8c850ef20d9457985b70fea00ac23f817f075a0cec1d181631706021c05987db12a223dc7368543149a04fc64740878bae1de41b2811f0b6e11fc0bf880f013620ec9fe87d9111e23bc3918729063a15446418255149a036c16940778fea131401586270c420d6c1ac8af306aa32143d3856900fe325403b87710f761e1464b8365012232242e08087191e12d427e80b301621784645849b092e26b402f8c87009e1974889910d0df22fac25640b186b60d541ac8c8506ca00ac579833b02c62e0c04d87d90e461ca43cc80e91905026e2e0847f02fe252c4a893fd11ee1d6c2a689ad094a321a048c47f0942127424a89ad190e322c11f865d0bc205ea03bc35b06b201fc64a802b0c3211fc31083a300ee128424e8495135a321c645823f0a9a197404887c70ce210f436585a3120e12a425a88df191e0f8c2ed851d0e461c9c3f58c9681230d6c01580770942186431087c10122168c272805708bd024603b841911a501de1ad835900fe325401586270c32188457983ad074632242e080770dfe1c3c04884b50b46026c64b80b10bfa15342a88163190e2934a788b82816312d401586270c3214c41ad835506b232141b28af3191217043fa802b08fe05fc39188d30836322c2f094a081374b743f5409186b60d6464a87f50056189c30c847f0c422bcc0bf8355190a0cec1d18c8f0a86021c64b81cb0fd612dc33686b30d6a16a46458c770226176c1b0823302c6184c09d8b83108a29340a887a0810f150c3fa802b08fe0d6c1ac8af302fe0d541cd8c8480ef0d6c1ac8af3191201fc64a87f50d8600ac30c847f0c4205fc1aa8c85075a0cec1d783a30f8e19c404387eb192e0d940ab8c0300ee2bcc2e0862708fe188431f863d03be2dbc27c80b3096a030c64780290a8617744d6804f1229021e3388c890b82325436186270c3211fc31087230cca1a7431a863f0c7a2dbc27c80b3096a323c3a58543010e050c089808f1f3e3c42043c83f108251b4430865f110a300c9db8c7680ff00ac31383ad00fd01de33286a080931254645402b86b20d6c57983ad005616f46468049192a157403f404986b60d541ac8049192e) (ReplayFast.packedGroup 6 0x3ea300cca7192e33ac6728ccf196e331466e825709560f149af45fd993632ec6438cbd1952176465f45fb89121fbc1e285b90bc6293c652818128cd178e2ee87ef06d61cc47e894a08bbf33246668c9d195632242ecc4ab0e62095c9b745d589123bac40f85b91e2d174657a8afb15f2032c5828e8f16022bfc1b584891dd61fbc2ee87312941173e3828067076a1da22dbc7cb0f9a1bec09b45b58b9e1a143e645a58c32189c2994595887607aa1a0c66f1f5652449ef84970681160636b863b22c513ae3d684eb08e6219a2bcc29d0e5e4ea4563871c8aef18d4319868310fa39f22b9c645051a0da413444858f5212122b8cec30261156631986370e3915461d283ad05060cc22a7c6df0e96368c38b82688a9b17cc74245498c6a12fa2a3c59d0571150e2c98e4e8a633e647c64529a96a1082291c4450845147e14883908a3b0a447ef4519851a51d2285c28d072114262bc948a89f71f941658ec889cb40ac26ac64b205112b6148857a894f31bc0dd44a390f628bca298d0289271a5c4cc448f851a15ea242c14b179111fe33587df0f1206e4360446fa85e068a236c44b1e11117e1b9843586fa04aa215ce03070204aa20ec64b206d0ff60e782bf03750fee325906c87ef19941fb43f9a5b618921fbc63f1e52112c1038f9108f2102435043eb85ae07340c741b383660e0c1e8821f031e0d4c70181b5033d06ce1c183d1043e063c143826b07060f4410f818f050e18d41f581b304c90fae1e8821f031e0a1c0d243e58c9e4d2a1e9c64b24f10f4615d8a1c8793189ca3040f785c2034c07b41198232050a1e3c37507a90f0e0c08678876f0d44411439f891a31c21cdc0b5068e1c243d88142872f17a424a81ea86d30dcc0d381a505e60f521b1c55d26d90d86329933086b719bc21543418cde13ac1e8859508450cbe1d183af04510c7e3259240863b1b7c26084bf0b0e14940f5430b89ce4fdc31b863508460c2c1ef43118be617dc7ca430b87a2130425e86370d310bbe0498f290bd2112c762863d06d253142ad948503d50bb63ef866b280e1ae43688eb485a70bfc0ee42bd88863e7a11fc8e1129908f61ee83df092a278a119c23307de3a72119ce1d24d108960968e85026108765e383ce84370ebc1da82a083b70fd40e38d9682af18d42ce8157098507469d5864927610726329864b1dc2447a0bdc0a300b1058e2c58e5a82b721a406241578c6a18cc2ce89a1098105462ac80c4827f26244d09300827b108c36f83e9065d04ee30686071fcd04e63d88146826b036c0bc412386aa0cc437082bd27da09a434482850f91046e1a0811701a23fca088c0b70b7a1fe40a140e38bae1fbc0bf834101c50436128839d126d04263ef866b0d7503d608b81428043129401080ae81e703946db40e98fde0cf4071c7791d250376a008877043902c62e1834f0289027600982e10a9e03e204dc3830fd5025e85889bf2175024627083e109c2023e31a84c0810f0dcc1ea4083809e02d4811407f8db213a425f4077869e19ca039c5e1090623da032c17f0b863d2c3a940498a8e0f14a32402b84a63a9a014c0030d8d00561ad835906aa0eb419d8c8515e605fc015847f0c4e005464685bd00ee01244d684a7094a126c2508c93190e322c64487f5078a01940598e97021a044404d800f005223cc60187210cc20ff2032c35b06b200ac02489ad094a321c00a8c8d094232241e284a719261fd424d833b075a0d546428af300ee16f430c847f0c4205fc032861311e2211446d8143101e13540898c91095216942d3878b084101961ad8359005601244d6849b1916129464384a719262bcc00a8c8d0b7a186423f817f06aa32141d6833b074617842ed85d50bc6325c6478c9117061e1432a886b0fd63254641872305c619741af831127f6249411993fd18ee050c039808e80930054015835906b62bcc1aa8c85075a0cec1d180650092180403f8c87093a125c2518c891916324c027875b0bc2176c2ea823f1082325c6478c9110161e1432a843510d632540308c8305c6023c1af890e80ff0e8c19d835906b60d54642802b002a01945798c8d0b7a11fc03f808f028621044308083192608fc32b86c881070cec1ad835915e6005464685bd06aa00ac03283a3190a01fc04781431082231441f88db075a012403b8499093e322c64485e10baa013c1e28c971922207c26c87850ce21bac51b407f87460cec1d6835906b60d54642802b002a019402486010c3211fc3108af302fe018403f8c8b0bc2176c2ea8c97191e32443c2865510d6325464182e306be020c649849f0d5e32247cf8c77009e16a41188113121d020e11f865d27f501fe24a84991912324c02783f70eb501265798077191a16f430c847f0c4205fc03f80cb0106324c3fa89151142184c02788d5108a32240a1880f093a044c08b808f1922321c5c1806102ea03745e68c8f081e01241f1846c8107020c5798c8d0b7a11fc251849f190e322402f83c5009e24541ed8e9880ff2bcc03b8c8d0b7a189c03f8111149a021c3fa8e531926004c2518c86810f189c23f817f122a184c02788451912050c24e808f190e01840488f1280ff2bcc64685bd08fe05fc007808719261fd4479861310162114249807f0285021e0418c8d15e6128c24f8c8707b6322402f83c5009e4272032c0830746)) (q (ReplayFast.packedGroup 6 0x9a439e80e316122d4c4bc8b5116aa0dbc0c1816081c705fc1a581ab01c62694627804d029906ae3f78cf71a7634e44e48d3706de058629f84872941038e1a5817f0fde0b940c6827b110e514433b948102860dbc05d8d068133026407140dd9d1e2d5c69e8c531bf608e44f9409981ba0262071cd23187236ac599823913b503763f783650ef2500c4a5945527fa224413c8ae503562c4a04ccc4d16a234dc6d482e506ca038a034c05f1d1e068439181e101ba01a4133841102c227746928db5166a026461d41618822175c3f783650ef250044a5945527fa224413c816103562c5213cc33f023e26f2133c26700a601444ba897112d61de40c692b080d309e4034836506de3402034c7ef2806252c03493fd167634a46de89e101761d5a13cc9f716ba351c62d8e130133014413c4069929e202ca2a8481013206ac57689a900d2306204cc4811636273467c806980a601a404c41ab831a532c7468f4e81bb1fbc39180dd160632cc6488c1119aa05fc1b285e1128e532a06ec7230bae0c1c39e80dd05ee0e2a06ec9af195a32646038c7900d20dac0d580dc8717175c1b287792802252c4a688e7111616142088c8b181631f464f82e503560ad612b82b4860f175c3f7830706ca1de417b94011296239c2c285830822334c2558cd0860f32c44d78c8515ee32bc29f848d182a013c05d891485ef175c3bc811f15e62b744b681830bf9078602f8e8f03421c8c19a8331022625cc12a930104d21cf40f082f7060e175c1c58aff16022bf4255841122090e2e3f7817f071631dc6458c8f191a0dbc240853f29410e2e1a38145029a20ec63f945506de5002183cb0319b632441a3814c85ef0e2c183841105ed0e2e57e804f13690bde17b8f69086219ec48193e103220e2c01b92c2871707041f0938485ef3d0c95741e183c2014c028897d12fe26044b8896b12f612ac0c68411255907863f7826728b6078417b8b1b1a9a354c4e6817f069614fc2ee839e85ef1fbc2eb8411162a35146a189cb02fe0d2c29f839e83c30d140c68161029a31842088c5682c32bb42088ae6829b02ec0a2883b107e5154a1b827d07160b94a0094030bba3162045c05f1d1e053439e84bd03c2022c198897302c1078662a8b5b05ee3502045c08b03c2173c64b41e183c2099c2db841116ea388c13c8c6a84cf099c86e41e19a56356467d8d4903c216ca0b0ce8f066a0cc4089825502c2325c6a08d591aa2355c4e78b1f1a9214fc25585d303060d2c2088ff1073d058602f8e8f02c231545ad82f793ea333c6ff823985ca063405d804d11d9058604581610b9e08e460d82e505ed173e4e18b0519d6339466e8cd70306123405d84ab08223fc448242398472099c20885b796be385462e827981760b945f14267a21207bc8614239868a385c5ba8e2318d6280c24080bb05ca0634034823904f10586864864d21c105360dd814d04d20cc20a6c14d00be099c0b08d6b1b06364c6538d8519fa078404585b3882243720b0c05f02c231546098c411836022c12b81e121ad058602f8e8f02c236cc6678d0b04ae07840c6928a82c30b7404582f70356432c85e816104ae063465942f799022c2c686818d017623b20b0d0cf217a10440c68cd6829b017c6148d411ab2347c67d8d49011606ac20890ce81d3173c074876d0ed2187c37d86390d02521c1d7866b0b6d03a62e787a70ea20ed41d682db06060bf418082f7290e1a0434786910c72068437d94b70ece187c29e85570aba1f2c0a683d90ee21e0437186e50f0e174407481610bb234ac6148d351a82356468f8d511aae0cfc1af8235091216cc1e285d309563f1445145d98c0217646bb8d831b26362c53f85e31b21180662a8c6b18ca312c6348a4b0bc712241e280b91711176611a818d0bb2178c6e08da71b9e371c6d984ab078a4a722f1c2571ea64a4c94c944f09a202d45b345d9952e2a8c5458aab04ae0f149494161830229fc5398a4b1516063412b8f5081d3176407481610bc618043988f63203118060c08a4114f229f40c684ab1eb5178e1a285dd0fde178c11a87f70bfa35a46b18d6514ea12241e280b928cd17f63f783651276532a2f1c7ef0bbe1f6c4a8895317fe08b42f185fd0b6616e463045fd98a616c462745e38fde23dc0398489189a1ac460b45df86ca0dac61541618bba1fbc25787db12a2177c0b08c27184216cc24488f68bbf0604305861114c629a453583c50bc5058611a85dd095e1f6c4a987ef17fe0cfc532801702c112be1b2836b1a2905862ee87ef0fb625344a98e7717fe03e419f80d31a2903a63f78161046a03a46a98d3b14da349c2eb85b3091206041b2833f114505863f78c3318a22f645248c6706d612240c0816081d30d1411a818d095e359c6c68a7b06ca175c0c080e8895f1fbc1b584af1b8636b454385d70b6612240c088a2895f095c9499299252e131c2578beb0de917663f785d91ae234bc6ed8a911b3e311c0c080b9046a0634a2745d98fde17742ec8d171a42307c533836b067e08d40c08e928bb3177c61b8c2d188a176462445df868a08d40c685fd0bbe35bc2fd8a8e8bfb35cc54985fb83021fda2efc5dd09564ad47ad87311ac20d9407445d18c023a3c2e885fd1d2e30540bf85df14ae303c66f8cb1002e26ea2efc7ef0bba177c24485fb11e229546068e77002e) (q (ReplayFast.packedGroup 6 0x158406583d9010a04440868073022a02ec05c8a20822b03dc09c82571b3e04546d641399afa04546b840f7a3b6477c26391d680e73bac08c80bb00e603dc08ac3c523ae479c8f28273034e4f0207bc5bd022a331454b8d7700a604e407b41158b7a177408a8c9b1ac2014c1b29259028d04562de813b129625349fe8e77028e054c0298a5080e702ec0c68073151a04546b6418d9546360c6d982e701ee034c1af8257061220ba039c5bd01761fbc2ee8073193a29dc6b182e706ca1a9ca0094a10236274c4a5848317624ff46bc8075028e011c77840738fde16f405d813b0fee252c4a6895127fa39dc039814302a62a640898a5315061ac42d3822d101e342208cc119031a2d6c50d8b250172045208ccb4f16462cc408c8a18831b16e424483c502ee289c5978b430172095c8eb41778fde1774a50836506d62c82086ceeb06aa0cec00a8177021a07146a08a731a3e34d402981531ff6207a0bbcd3b163229b469785b900a602dc40f9405028d04460658111028a352a088c111164e2d845b38a1f166e046616e813b06d6034c12b894d11160ada088c111024602d408c81aa824705fc5478aab15362a1424487ef0bba17041b294a0823302d408c8dff022a35ea08cc0b505ce170402981471f8e20fc0078e7703ba1c2407b87ed001203340bc8bb2822333646fc8aa51bb6361c6dd85c100a60b9c05a82571f8e47741fa91d6810b0f64065833b0f4e0684088808519b2352c62f8b61154a0b940c68122810b0d54042811918a230cc5758c3d188e02ec0bb40858676005469d8c251a3a2c6453680851a5d0446065835506761e9c0888015028a3bac0f0810d963e2c4c58887ef0bba12bc08641e1838a35046148a731a3e34d4042c05305be005c04241c58b7a1fbc2ee84af2802252c4a693fd1cee071405b8153028e014c68c41c594d2299c02985d482a702dc07b414594d634e458b8d1b1aa234b40c085c106d6038e3f785dd01c504460658111028a2c9c5b38ae9143e2cdc09d836b0fde0604a2a8aff046a532a0a2ceeb02322b945788ae30b721fbc2ee85df01c504460658111028a02ec5c385bd023207140a982dd05ce29020e2cc55188230d4625817784ae0f148eb415382fe1fbc2ee85df2802252c4a993fd17fe07cc0a34145828a313c6328a47188a170402987ef0bba02d49ea414582fe08d4172818d02462aac3fb8a78824702d409191bd237246ec8d986f5123a22bc9ec853b09623f242b6829e822305fc06581451d2e04440d58119970e2e040e081c71d5a001451e4111949e296c5298a5514a21fbc2ee836b021b16e4071c4892941037604c80690d221a3c34b830f0e461f2c12185af0c3e173449b876f019606841d282db01ba038c0a2810d141e293452b8a5514b23a5c0e2410d830204346728b01191e336466f8ca30fde0dac1a38e970a96175ca0094a102a6252c4a68953090226e49fe8e7717fe046441c822f02ed04362a28111192e2bcc641813b1d2e0432088c0cb02222bfc58189e7038b12ac09141118a8a0d1c74b8123022206ae650811519b905865cb813a822304442558ca48223151406980f7022220bc0899455066604ec675811f196d05166018c13180a303c56e8a3b181a3a4429f8115827604365cb80f681c701a4347869104861f2c2d7861f0b9a037416d81a101961c8c071811518522b846128c1d18461c0451f87ef0696014c2ee853f01a6043208ac11515da2bac5748a0d095602e4091d1b723fe09cc8ed4115868a19c402981150176051c41d883f1082515473b88c5103e048c5208a49149604ee1b5850e8247152c29a8c4701ee30b208ac17f18c230c462f8c65148e175c1b580d30a8a1fbc05a813b2941038e034868f0d22090c3e585af0b9a037416d81a1019619c411a80e30fde04541a2818d024605fc02981fb10e251a433b9481028e0dac05d80b514f1048e0c68345046a0f845c38b27143e17ec5b041158e46045458d8b19162e284c58685d70a7e12ac1b580d3280208fc29041158fde0b6c1d2872302fe0d2c0298115028a051c0898333095e048c5ff80b712a635342eb9400824729bc08f8a64822b1fbc16d83a50cee0e8409184ae81c7032c0718d591aa2355c58f8a731a3e14fc25585d30696014c05b80d31de6043609d891481c708d40c680e316ea2d9c5b68a27095602e48db40e3868a014c0fd88710cee051c05d80b5155503760d080cb01ba381c62a8b5b1a82333c7058dff031a043206ec2db0342038c21180dc81c7032c6448afb199233346048e91199632740bf834709561fdc8db81c523f9037606580dd01c604545898b5514362c941a285fa822b05fc1a581151a76346469c8a69042a14fc05b814d9cee03da08ac34b02fe1fbc0c681151afa37e4700836b0176490c4d8411582fe1fdc6bf8d7b021b02ec25591b681c731446108c2f15ca0d140bf87f681bb032c1ca823518a230846178c53189e2b9452180d3017614fc255811123f615fc9004099875e0ed4174405f80be01a4045c681022901a6a4383af0f91017e18780e90e461e9c36186eb0ec61c14383839d021a18e41d3822b075e093412382530d0216d40d08f830d524b74355805f01161fbc034809918f6322457d8c09198e0dbc0bf834705ca526a04cc7ef1d1e1c8c06e85d701320cd4198811304aa) (ReplayFast.packedGroup 6 0x286a039c3010106017c12894870d1a131438f86d50eda185c30f8a0500d21b642c0869307b2199403987eb0d5a1bbc1bc84210b4602c409783010eda187c30b85a300d2046626280cb021a045405c8a23143615f450c411596262c6c2be8b1081631314065812f021a02ec05b80b0821b4f8c8d740b194d229bc2be8a6680e7185c30f8251290e1a4c34684c507b2199433880730b4e168c089840f1f3e108435880cb019e046406a810d02fe057c05880b7022904668fb864b240902c60bf85b9091a013c21b88c9108a02c40a080bb035504560bf85b912ce07cc4b1410d8276060c0c08954819f007c20440738ce204540078177019e01cc0a78119021a05820a7c14f02a6175c3a194992801053e0b080f91aae053c69a416195622a5c0a7c4ab078a4e2a039c177019e053c0398ab51ab203dc6f6407382a61d0c49c893f28aa39dca00807302c1053e0bb81191c79020e12894870d1a1994180805f0d2e1da43b7814f0e464fb42ab8d0f0dba1b7c3998737010505de2d885bb0b7238220b0c5dd1559054e0a98a6d14de299c2558fc101d1054e0c081530bfe1224a008d2f1a2e34c44a684ab01a61d720a9c7ef031a52842eb8d5282330464a00894d1cee054c0c08073013212246994153955e04e45598a9509563f040c641198bae1774717410d9abe37d471b81810bc5033e0678d41154603e470840cf819e34fc7028aa11b02058403940cf819e34f454f80f980e625143a140cf8bae1dcca00894b129a201473b87b50e860e4c69d8a691a32034c07c408582fa0604518408384a2521c349861f0c2e020c08a800f0d1a0f643388e8f0196021408c83d506ee0d7408680cf029b2d4c5b08b6701c62d1a067c111028a17740c69401129a39dc0a48489164a286c0678aca829328640398b108233032c0a48eeb0222051408c8177162612245884149828e287c5a98b6116ce2d1c0c080e2810b0944a4386930c3e185c0418115010a0d7430e834c828f051c1af83651b15051e6e0836b1ac9021612894870d26187c30b8083022a007c04240e994d2299c0718a72813b0d1c0a6408581961a4c7478251022a003c34683d90c2e021404e811302fe3a3c0078003000205cc046812502922f9407485dd05ce02d485f9400810b1a4c1288115001e185c33880850226001400180011d5a05cc04681250176194c66141158cca07740ef80090c3a088c4108423079102160f08085068e02ec0fd81430bba4962042c085022a051c534408582fe079c0c68d591abe273c2e987f1069e0e7a041c251290e1a4c34683d90cca19c42d385a30226103c7cf84210d62020c04281dd040e187400788cb06ba031c06a809d1dd604ec0f0815f03e607ec0a981d883f706841a380bb029a2aea0f9c7ef0bba0634311848903ce06844f6415f82be04520f3c48903b107860f08d551a3a29b41a782e1196907860d0834701762abc0a6c2e7053d04ee088813b028b2c645aa8b6b144203dc5a4413b8bba0634a00894b100a04ec08a8743162504ee244848d12ed04465ad8a27169e2c7c5bd80f7878a145a04ec0d5013a03dc5a98b6116ce04ec0c640f781aa044470f8d4b154a0d3c07b4111813a05141a380e901ef0b9c05a829e81d32aac4b08a8f0922063204ec18302fe25f2041c6710352001406381df015e081c30e835d0106060c0bf8eeb12f9020e06a8113013a04a40a6808301d2044470f40e9835603a408c8b6a81d30d1c05d814301ee210446280e91b4a095c6ba40e9891203a20d5cb1d1a66054c6aa4083810606ac0e281d90912054c0c68b1e83b334d44e3848d0319054e1e28489086606344648a731a3e534c0a941c59aae349c58c8a6d1a5e1dd405b823a835704446a54083835607145528b6113f2020c6ed41c58e8624e444481a116522ce416e82b483431bcc0d041ab82221bcc08c81a181761bb2088c13b031a04446f1418d8bba02620a6c0d5022a06346d58dff1bf227c46bd8d391a0e0d0c0a6418d82be2c4c08c8b5482bf0d3c0a38aa3153a29dc52f895d14d2053611887f6828f0d3c05b86ed02861bcc41f8d3b029a346208acd3f154238145ac8d8101a60e6a06ac0d5022a16ec2de8b58822b03545a985c31bf903562dc85bf0b822d9204ec09d0fde0354a00894b129a2544402888b109e23dc08a814702be122424689d103ce264a0afc15f17b61d0c5cf415f83ce1fec0af414782762f540f38d7a8277122424689ea822b04540af8b3f02721d0c1a48a9b12c20e7c50f41399542122454a4115947228ac3a18a30821b05f40c08eeb146103562ee85e514662e945eb899715a2020c5e7409d81aa04340888489013904465b38aab13fa3544041c0130105043654b8de9169e34d45d7839a813b03a4464809d29a6366471b8b7b02a62aea06acaa31c0e360c6a08bdd16b603541cd40e9878a10ca04ec8c9118e534c4a1874314e62cfc68f809d139d03761268691290d02663f794a0811711d435c408584a20762039c54b16fd012624485b9009101a62b283030ed9019e0df81c120d9017e074805f0dba019c1d783b500d21dbc30f808b0f9d01a602f80e90e0a082a033c05f01d2019c105405f81d21c8c3a8830f00be18dc31a86d50dc21b7c39a87330e6e1a5c03486710d1e1a4404c80dd07460cec1d683550f8a1dbc30b853d0aba)))) (q (q (ReplayFast.packedGroup 6 0x15041f1848322422282088cc43134e004c522410d8466413207dc7a30bd61e7207cc375004d03de30f862708b903d61c1802681d322944af895700d6256a071c99b04b5035667a93c681a7164c0f540cf8fbe2afa065c5e70a72187c2d440bb864204aa05cc2cb057e063a05bc15b097d02d6142828b031d02c62cf8f0712620cb43358712815b42240f89148813b110c31e948f1d89026631e844310ce1eb41f083dd092e278a045c127003e3e42043c18f0c4a074c0cf4085a436020e325921680ef1864336808a80eb2ff4a6c8f5e8037204c42993bd003603b41e640738f720572032c6df1a1d01261c08e0c80470944a43802300ca0c043b480730cca094402487371ed60d3475c404986021da47648635009101ce332825106021ccc7b587ae80cb0c040118251290e18ec03240698c2e187c7a2406584a201260d387ae80470944a4383010d1a0124011853d024224da024c30119de15ac34d402384a2521c349868d0ce20c0402f80830dd6008c043871f0b021b5436d86d90eda281430f861700d2012406580d500ca353c69c8a6b1a5a352c58b87f1069e1edc0c08489128623dc2ee85db1aa21ab46a1406584a2521c34986650ce201cc03b807515562aa45478a1f154a2a6c54287ef0eea1774244806480eb0944a43869301aa1a341ec8671010a0cf404c8dfd1bc238b45b28e1f09121fbc1b287310bba02d448a8d890236011c027813b17d227ec41080750159026619e82e70f6e24e449f94551cee50dc04c8e2116c2376c3ba80b5240e47ac1fa80fa813302645b383650eea17743ed4099867a0b9c05a87090dda09f428a83192401021606a8b371b8236ac6dd8dbf1b3a0d1c3f785dd0f6e122440283c280ef035412886ad0d5e1bbc78e84210f5e168c0c5812f00ee02146d58dbb1b7e2efc6da8cff01a21fc440d4085867a021444394370cee24fc3db8be916ca02d407a4085867a0b9c13f827b016a095c59340738d26199403986ad0dde3c7421085a3025e043403b80b5164e2d945678b3710222d8a03bcaa914622a1453c8811154d01ce3498073143e048c55240738d26035434683d90ce2060403980b523d2482490291e100ee02147168dc106321bb2042c0b5030202143ba83191bc20fd404e40859b5636ec0718d9c80ef051c186813b1b820dbc67f407396ce05341b28b368093021c2c0871f0db60c043d7808d0226062c1ea835d06ee0de436a8a050dd601cc042807701aa05340248aab151e2a940718a9a810f1bf468740779a9e34e45d18d2d1aa216fc2f28489013101ce180808707aa0de437587230eda28142ae871f0b02035436d87af03160234089807300ee01246a58d510e62346a03bcaab154a1cc453c4073964e2d843988b6680930b9c1a380b5016d008e04186eb04a2521c349868d0cca19c4180805f098a1c7c1ec85810daa1b6c36c80690eda281430f86170046032c06a804907aa0f1c1bc8377010e1ebc0c5808d022601cc0bf812d0b463e7c067815f016201dc1a380bb05ce02dea1c8142816303ac59f80b1016e2fe48d140b194da29cc3988a6280e70514088873100e5012626282510196035405880490172034c5418aa10342044c08f85a7153d034e02484c50196035405c80f701760d1c17380e901a636c407c8113023e169c70440f99bae0a7c1fa83f123e103de54e80e91c0902e605d834700ee03a405c8dc51bce0f1426c91eb01f2475a05cc0bb068e05fc05c8da501ee135c90091db01f3237418c8845028503de25585151bd60e6c08985a681a702ec26c91e511ba1454a6987088173122405c4077817605fc03b8139152a2abc05cc3c51dda519428691e480ef02ec0bf87f1034201dc2358113127e169c46d84d9078a10bc5488905152501260bf84c501aa01245348a7114ce29b43f8807709120f1449f894311ee236c28684d28093131406a80cb016e012407b80b901a61bb46938113023e169c6a940f79a82348c69f86ef0dda045c5cf40d3898a032c05c80770dda24fc08988db0b4e136426b8125078a12ac3778dec8173357c69986ef1e3a0f140758b3f2341012605b817f098a03543f780b91a7e34cc6aa85dd009102e63f787d1016e131406580770dda11ac49f88050226236c2d384d909ae02e40e2842f0bba0f0a05ccd3d095634ea058c4c501aa09440a280b11e3a04443f785dd01722c4c58e8b1114262c3c2448343250a0f0a05cc7ef01a6060405c80e916b201245a640e981720b9c3a1834901f224fc007943703be062c13f40d38fde131406a8a1b1432289450b8489078a1d0c3ba8fd71e9502c60a284c5019601cc39881110d5a1bbc21080eb0b4604bc08a80b1144628945058811142d02c606980b9234614448d24073964a2c8c50a8b2d01ee2c32011c30104a2521c011835d0c3a1eba011c3010106017c12894870d1a131438f86d50eda185c2c080731e3a017c12894870d1a020c262871f0daa1b6c1808a0500e616043b686170c3e1b6403480e90b4e021c34983d90cca108c08e80610046063c1be80b10231008e26280cb0ce208140ef8023039247da09dc37b040a0c4a08ec6650792047436040e984a2521c074861d10ca0b42074c0870869008e26280d5001e008c09d80bb016e03a4536413b898a035408881450bba0634a00894d1cee05242448b130172) (ReplayFast.packedGroup 6 0xc220a9c1532675042e42f810a87ab2b2478843cd8e8e3c9c3a743c78da615d21afc35f08190c7636f831d0b2213021e2cf8f08190e8624c8866866f0e84273833707b50f0e334869c845f11cc11743a189ce15241f0439f8ab615546d1439d8c2a185c27e439b84ea079a048c58701210e5e3368421084611c40f843958c6e1af21c9c63307b90e2e4c48da30b26366a1c1c4a1160d0e0626d81f086fb47cc8fc87a923e90d8e1b193111e8249421b1c37d06c60c6c9b5437da4ae0c5c938437b96e60d5c108436f8c6e10921b5d44305f23fe21b2c49d08050d8e18c8315266d0d7e31b84c086bb092449e4355866e52421a7c1eb125e0c72102c1eb08160812047c4e1011e0d32102c4e104090d362708dd086970ffc0f54015802a1f3a1a0c64106810d262208594868f1b6409b4345899609d440143438d8e054219ec03b24190cee0199026866700cc8704313a2aa0c3e01990d8861700f489443098e823c72183c03d05ef00dc84642f384da0d4413441f18b2207c2174c447087a07aa04dc6b901361fac35e83a71d690b9e20486bc85b7452c91d413b837e064a056c0ad211604ec8a142bf839a073c0c7429b839a073c32186870536063a15bc443013a1eac1f0948509d613f215ad235098e48c2157c29116d1014e227805a80a31fd43f887f31c7d0136026897d00a22d4a026c04d00a627c2153c24d0d7507e60fc865328d507e686a864f2199046e0fc811b05cd07e631a86331ed6046c15a82be83830aaca66411b856e192c32481f90382046c31a90fd21d6440487c863b0c7a0b1c87f90f104d2131c002826f08ce40a2121c4c727a107e60fc8243222a4402121c649056d07e60fc824321fa18f4878424383f23a5431e864b21e507e60e08005023607e40e08e3912de090c9e1863503820b1c13682f3157e06aa121c1c11c72090c163863506c60024179800b03562edc363848b0e95090e31a81c100120a9c25f82430a0a43f4816909507e200ec45990b908d2055c88442a78382002c31a84c504860ba42688005016e4292121c635097e14ac29284c105e607040c582af05ee0b1c71c896f04da09bc0d5800504860de406781570b1607ac6f286cd05520ed415386a3084e0b6c0ed84d485b70b6c88342f7823607e2157c11b278607e6876864b21d5070615b864d0c96433208dc1c1023607e431e864b21e107060e0811b03f218ec32590fe83830c1c0fc82f7055e07040e3945721990abe15784c506150abe0fc82f7060e0c241398159061e12a415783f528ad0c3e183830b098e43e2185c1f905ee0c1c18482730326215c47f8658861309cc0ac819310b222bc0cc8a07098a0abc87c8009211e00fc01d90f702ae42d2157c2af055a4332157d0f9215626ac86682af22010c1e32581f885ef046c0fc86350c663dac15ac64b2181046e15a811b21a50ad60d482b505ee442418490e2856b0c2c43c885305d20ad47588273032644440e381c1205a001486942b5861621e4429830f221e0ad488482f7007e193484a82bf060e064c0df800120590ad60ab90b90076046c15a430f910221fc1748633098e5224209910886170ba49e382e686130c1418a83172172517c88b42e785ce0afa183c2bf04e609f217bc03f05690bce31d86eb05d309f4173c64b21f90b9614493ba85c7055c10c42db808a438215bd0fb222218f4879827d0ca6434400590ad00120014849902b132a443416d82b7220d07e60fc90e105c6011488342e3a1c2444431e90f304fa22043199489221a055c02090b683f307e487091110c7a43cc9f0827d0c66010402290b7220e055ca44910c83f309f415f8e3304e6096c1af8ea31d3e06540c98235067e0b7ca40946903f200f484981af00124342170d3e111023b6c0ca42dd84e6230a16dc157007642da168c5a102650ade01f8653056d0afe31a863322223dac86242b7a1a2002484942b5a1a6002484a429f8dee0a2e1af82e311190a161f883cb084e14a213fc4c9075509f67d7827d04fe00247d9427f807a3eda13ec6531dc909ee28a892880ab0154741427985f6009a133c01d05ea5042055c4a10155095e2aa853284a3112c7cf4247807a4cb211fc63505ea0bec134423b8c86535211cd2a50c7e4e92119c6350c6639ba0ecc1d90e9108c67f58423088e07aa117c47703d508b60208037216908562228f9e840b11541ed41fb888a3dda0fac2711d0e38aa0f9c6451f6a2d14149941307bd00464d18e69138a004452e40b7816e03220f8c58703d5025e5bc809721ae0c6487441e7862e1ea407141e184d60da49f541df838e064a0ecc70b0c05074e1d3842a839313bca5641c585e60faa0d5c2c70c1d068631d8576831b0c9ca6d41838c8a1eca034c06902ed06062ce830a826b0df409a417f853a10120bbc5c7072d05862ad8e7e82bf17243c6415d8e9617c43a4402d894a00b48b9415b8b4a21b20a9c041008a49ca0a8c74f0e922f442d285f30aae07aa0a7c4a50155053632792e28293000445e41478ca64c6a0a2c6530ca24cd20a1c64b252102b605681ed03de42520a0c5ef0be21b0209dc1ed03ea457a09cc55302a1049624c86c08247154c49341218f721c6208fc64b25e1047623c8e308237194c87e41158bb6045208cd2f10c964c2a08bccc1022e4bc42899302822f145428d92e8822b)) (q (ReplayFast.packedGroup 6 0x23e222859d02ae0f1404783551ee91ace002850f0d661b2e22594b51e51119e233932e8d9300f492846b38682143c01d86b30d521aac35886b786821adc00586c517720f56106865b07a91b161da821b28351ade13986590cae131c35a8305062e4cc48e787a9172a0d1235ac273278e038c43f837d0f5220a445781f51bee02f400b907c8d6700141c946b1a4a20b7493546ab807a4cca354c03d266d143e01e850e8d3700dc87d4483808a42421a0c341095e1a6a1a0c6a90d360d041adc04522ed0d0634d86a9228a1aac8bf917b06b6423c1a0800522d640c49f1913d1eee3e9c213848322f90d6e0f686ab22fe45ec1ad944d22d645f4218885527fd1aae3378273006e423c31791790d5645ac357c2e129111aae2228f7710a11aa601e869a8d4f110c7bb46a1807e0e4c995469d8076494234dd15700164f8c928803f26561a662d08e31025a17dc1124697801644aa34ac62f08e11a4601f91568d1b4ee49b443098cca111c35d83090d791a2636c8f888d0f4f3c995465d8cba4e5a342c58f06ce04c2090c29702411a0e7ed939a8d034f1499a467f83de19fa33dc64f0c964dca15ac2b5245519e632793588cef193c92a46738c9e4c9a330c16d0b45197e198835107a91976327864b276911ce938847324d5196698d938111864dea32bd36527464cb48f78e0f273913f6310862709f912761ac849c8cab132c67046238b3a04f230dc61f0c2e168a309d3011db22622293c9a10985039e2ce8527025a0c44073842d078918463348e9a8c1f168409645f38c2e0892297c52f27e914e60ad85390be604b2306c05700da04aa177c09905dd176627394c487db17641364393888a52d41f683c11f5612941c9460b97ee3e72200c66d121a04f420081f08c0f07c426f831c884319a411782e90841181622a83c08c03113c4f145ffa89a3ab22fec29d0191175e2e885d68be317c49a080450072439a2fdc045007243222facad9258517c6022803722151796019803d2161178e373810a8bc30a4c0c745df8b3a04fa00dc1c707ea006a2eec3750d7d176e1278bb88bb309a417982a9074a0cd2202c989080a368a2ebce55251117560d28ac1034d174e01e93508043080401045d18ca2193495c45cf807200fc022908a8b93071c75744d3808a4852208c63708210dae322836a83c31b840f041d3874a074a15bc63d056d08c6334823087ef194c26943eb8b8a0faa164cadf059100be01793a8878b16741e2409188820242133c0df04cd01ce333807282b712d40ad408b81160fda29ac56329e1039629a80e48b831b8492e45bf831616d20fbc30103ed15e6321857889f70e9427d45bd8c322e122ddc6150b1608922dcc65323e10e3614b838c8b6f0e7c20545b58c9a194c2da8045265d16d6329811d272916ce0c685b18c56390c0c745af8b3205b409642b3898a0aca2d2c32d04251656021847081ab09cc06a4585800241e22c1c04108e1160601990f68aff210c08e803f0afb19342be454d8b3e3be43aa813101ce15322bec653272915de06480c308ae13c22b9c65326cd15ae32993108acb09c40ac455b8aba1d1a092c66b0fbe049408445578fbe1b7433583710f3a17243e745418ca250fa05ac667016914fe05280568a23193499d44d98dba505a08ec4d9023a144229ec6531f59144631785111722144401e8fec8a4300cc86f44d98ca6144426c862f24cd144632985210a2214fc7bb84450a7a14d4003929b252a0794909453d8a4214f494685218ca614fc08e85110a7e3ddc22285410a42151407284bf03ca155601e912a8a43144429f8f77088a4c6c2a0853f01ca14822a0c5110a7e15042a5c1a90a9300f4437454181ca3ddc22284270b4215022a2c03d22d51506001931b20ce4c440df8cf1239e04b406c80c315aa031229fc4d908b914f601e91448a331a543cd45118a32047428845358b4238c419694828a43487c0f293108a33194c11684d924a11446329851081cb1684718866f01ca1462288c5210a22436a290c0370066455a28dc03721d51466372832d0a3217d43d24519a9860cb46db81328a2f00dc288c03d211d143e01990da81cb1684a61832d01ca04ca286c037210d13ae2d686ba816b02d4367807289bb24347948bf080eb418c0df807485db3e7c23c82ec89b3194ca0644d7806a010401d908a89ab193487d44d38ca250aa25fd311095f00f48b244ab800241fa15bc099056d12763dc82a8892f19349bc448383de2152238c483001211c4209409f88ae027a1e9c64f07a51246325913e891b4944243c009091111c6243864b08e1122e327864924d1122601e913c890f00fc89e448388ba0c7e18f845d248d120622b94c488ef113c1ee44739c1e46b2238c03f227d11ae13984c727b511a6138825888bb19343299268859314bc16444478c7a343a21ec935123110de89e8001209d10d6332885a88670a740eb9413292d10be14e872f09ee201a215c8271199095e2d2825713fd00be14e81d7005e525a212c6e10ae614621eac3ad2835090e1f88242859326246d182c9238a1e241ea44139dfe4992208c7490f262afa202cb711e2105660df82ad02b10da6a6683690771100e1498ede8803137418e434b88020d2a1ffc4231fd6405a011c49900450fae25a8bd287c70e9c1d7833087b30d4419843098bea) (q (ReplayFast.packedGroup 6 0x1f441368305278600f40058f050a2600cc325935321c21dfc2228bba86e3282401e93c886bf1b6c65c4333807a0cca187c30f22d6455c1ad9157000a00dc1c9908e867f00dc847433b8bda05e2187c659000a00f401986a121b50b8601b90aa8037011498d40158036005417084ba84671f7c371823309810c36366840a85ef05e409642e18036005401e814285bf193c325938e802b001400a42b3864a0dc2123c03d0076493a00cc0651451005600a80190945071e363812a8033005400d864b007a4c5200ac015008a071a00ac015048e124400c801b053e0c42123c1c700320054248801b0566091c18842dd801644b2123c99d048e107416e86691d3628a216ec66d0c96193c375916d232e0b7496e827d1c1e230c4c7826f0016030ca0d83b5075a0f1216ed19b1c1e230c89185c904de518c5d04247848e16847bb8427083a0b74327864b22da465475f879b11561e9c47d867e85bb192c8c842b38032006c18880150c82006496e8a28854b0e4c84941c7838e006601f803d0036124400a80190c964cec14fc6d9050b055c63942478c764fe200cc03d007e006c76680150036392c019866d07f6193c325824721c20fc414291d3001614a491184270a262e841e584c5115203140768018850b2fec031c00b2445006645a881507ce018c00c4247a64206149a84243849e015a11ac0450a1d08ce3cd85cd0465064e5c68bfc802b006c00a8193062201140c981c78a1e006a0c9c03d007e0054766801a815b00cc86e40158922006c00a80ad0c5e167411a8193048609cc1238093050a071c32b4285a2ea0b748b7424784e60bdc30381c7838e0b8445842438c9e46743368622846b00f40c941c787e216744ac83cb098a109c1af41938326071c11a866d07e216742068427079622c444086b1278d08d6336862320e5071e2ce864f264e14bc7278224832719b43118678815b0054248801b032608d412181a9015a2f7c4ce84c7038e40fc18b93c711022592056d03b231e45c401b9097015a09bc4ea80c9098a002c5d09132815b1b2c0564243846a3ddc213866f048609cc1238285206a0fc417088b107950a1613986ae848f168401b908d0d563002121c5a1006e425c32786ab233908d60d4915b205e45840e39154832700f414282a50036090c0d48e4b098e071c29890751cba259413993e1110206540c993c71c6608d419f830d05be192c44e4243802a4c7c336801b002a0a9414282432652091c3659322848f124400a82730f52091c8e6800b0a52109c36282b284870c3c19d81a90a42071e1f88273116e1404263899504863ec40e388b1115a141c44088ff278e0a7c7194285807a4d249f390710036005499283f10cda0a1445488ad116a4f5c259851300164892152c0150922006c152803d0b420f941ff8fa7268e4c8c83786ab04864d5a1ffcf77084e0c3c01990df1e3e002c85443e59eee109c2d083ff0d5611ac1f286731e3e090c00592268d5719bc4c3943488d741948358f1f001641221ffc6710b4219bc1ff879b0066436486f90270486439a152c491003600f42d0877127ce193c9ac898708d502b68b091991186467a00ac6b30d56006c2488015054a02b4139864b232e230c8c840ad806e0e4c84b40158cde16847bb87ab08821114056864b232609cc06a8037002a0c143d1864f0dba4262359c03d0d57006c2878393003600cc32590e08d53165c9f24657a0720b7481f4607806e4082293c6070279128e562801a8923006c25185270921172600591348a4f006c25180410a1f192c8ae4501898e2562251c01b007600f4728446ba6b63e949ac434180860c463259186860718cc31b8b2a8037006c8a2803d2519041e062946f0191006e25f801b22ae041c1ad800b008244f416cc59d06210ace9f88bb882bb00e48bb4107800a006c8ab835b0682006c8c19157062e45e4280911b001644ac0ae81072302128c15982d8820f002c083415d80360d048ab918322f2214401b908f072645ac18b917f08d64bdc35b41078c221b548be88c304de030ca0d82f50606041c0ae85330e9514068ab8e0f006e45f4847866901260a942b486b322d50e3627b81d701920e34062448b8016487a239c6d909d202da0efc1df0a021722016c02d00b5006e00d8355807e0d0e01e932a848f09c426587a901c6200c1828b9480370d5400d82470d521c542ce803d0d39091e1aa801b068e0d041aa801b0cda091c2ce86d90a4e52ea123c0b3007611ca0edc48b24dd006e00283550a1e0d0435586570d9619643548247001600f40ed803b0c6e494435a921f09464cd400d8305026204ac2cb80f30685006e833825b10f2006c99741dba0ce14a421381db0d6b09bca0d83b5075a08345dc41db83b64cba251c2b10a2a128c12c46a9807a473a32bc6570cd2024c2b486a90cb2091c359c27109923c6c1d593db119a20ac9f08317277a02f47158f2d20cd196601e931a8caf09c405986570d52196426486b31056220405e900300160c5c90f80ef20cd1ace264866d07551aae3208445292219b4673447388e649421e2c4b701721d944cc43558682143c01d86b306aa19a4225840d0d910d56354800506aa1aac13986c90cb216741e280e7062304b41888224878b0f14358c30502610f1613986b509a247cc80891ce86ab0a9404786b124d9) (ReplayFast.packedGroup 6 0x1b640e4810f018d13764868526821301140a240ad8ca6193408480ad03524cbc01b804521f615f418084dd0a17010422e44298966194c214932a89bb167412444cd893e1afa25fc545263512260208488895b4f7492844298ca64c221b9c4ad26550ad6274829d00fe0384063423f86f23b22084c46702120786326865326f10426084853c83bb0a342e0941a8213042422081a908a6148432686510ca6078422981dd1f3e1ffc15c41dd83ba15820f0c07d03163ff40f093ae83bb194c328850b0851042629e81dd0ca604220eec44103ba000432984bf0ca600040f2823f0006133211fc003243d0776329864d08820ad49b381e5015a0dcc39786530ca206a40ee8207047e48dc214c0070a6107761b986530ca206a401e886f000e077491b43738c864b740a242b58ca619349b386530882119c0d481e506e60ad4006866d20f50dce2208467015a114c1708653000e022c01e917f230645f426381e7008209bc214913c85c30794329837305c11336329855486e7194c0038516847f0a749d4872f0c8608fa0eec72f275218440ee4301875e0eb414c82031c9108fe36a85d50af20c042664087851a18d4134826b06e60b9406180df047e021ca0d4497807a461a214c0c90186157c27c85c50b960924101805c8493527c0984211853251fa0eec24904220eb40ee40ad815a11042cd8715079b166c371900115ae08cc1fb4371807a45ea19ec04526c50c4e0c78367061f05ac09541e1851a0782183c307007a0c3a183c33d224d0ace910803d22590496183831281bb18940d140ad87ee114c32980ad0c9a18fc7d28370815b194c05683f70c863f5432692dd06e102b61fb8653015a3f54084848b1f5a0bb43ef866b0c9a15f49d393a50852010c2b4845d0f360acc63a87cf00ba016431080dd173104262338496815b194c0d480ad0fbe082c09283cd121a21cc26e81090bca521a092c48b1fa902b60d4866b024a0f3405645e5917a2f021e6c32f0aae0dd411b8893045104963ef86dd024a1b041e4847d0bde0f320c4c64508ae081c09382f9288a06240ee45cf88ae081c02e45cd800e16bc2e4800113c607ca2e4c44f02f510ee0fe862506ce059c09543378c8a10ea0f9c0c503e60322181c0910606111419b8faa8b7b06a4326865328f221ba2d5c1410e9915ce35d86c1093e11f21edc5e913c60f6c01280c48ac306a40064531807a4602297c03721f907e601b81f88a4300042a4450784324602280c2192101135e10c9100897700048be44b3808a12b601b90f68947011401e9176892309a4931826a8917193434d442f8ca601147a441f7886a0d5427b872f03ae4ea46ec829d085e16ac0fb43c58ca2194c9d640ad878a173c05691588907001c174446788ce1104421864d0ca64cbc10a869a88eb00dc881435d834e52541ae813085a700bc16944418c9a194c9978371808a4e52169c72f27520dc412482d2887710ec2ba83e109e60d2a21dc44108760d2c5e5446b9e7a1dba233c03d08a7194c7ea440d8ca619349d543ff8ca2194c9d843fb8c9a15ca1f3c3ad0d09048636b8120846b0e5c11a43e5a7921a021ebc6210c090f2e2fd85f4878b00f42414397807617921b8c29d292d0d6e004801483ef15840fb43438c2a16f2174c01506860ba494043558c7a0d52010c62d08ae0164010805c86b3199c9f6435588a613cc1f043438c9a0ba495240778fc601da174c01517ed0a96022928c83bf19b436f863903be0c74313843b072d077e26d83d7072d0656022927a828711d41744015828600544ec4143802a00f4067c1432519005600a8195054a033c0ef834307ca033c1ad43438a1e455a152c015032a077c1528ad305ba0dc4327835a85bb1b9c14242a585ba0a940ef83e685bb0a940ef8850854b077c569423589ae44e20efc03d002a065411a80cf078a077a11ac015046a06543738285007e1a1a11ac3cb03bd076601e921e819f0b1ca64896f1c721b9c1428c73019e07648e041df807e00540ca8343007a1b9c142869c832b08d40ca81df202a461213dc93106b252f43638322846b0a9413d81df04690a960ef819505ba09ec0ef82a5032a00541aa918b000a40cc5fd8995223a12b48c443558c9e09ee1aa804504f50d560ef915684f7077c0ca917683bf00fc01e81951d9a0d540cac195133e00f40ca8e4b2659065615281df04f606540058b92832b0054287864f032a1bac4ca80371322001410c80892041065600a850f0c9e192c8ca82c727d60864137827d006e07bc7cb8195095a4f8472b911e84f700f40ef827b00163c1213dc1df0cda0a9413d84c7132a3c7c2138033107a0014a5a902684f7077c15280150066192c002827b0ce2193c9a8821911d60fec2568bfb23a509ee12a827d18e61b6c72686cb21c9077e15281df0d2e00548ab866d07fe45fc263883d006e423c00280890432460413d842729690ffe8bd800520622fcc51484ad2235077e01e82a50916005434082c7000a4fac833826f03be131c23341dfa6664cbc25681df239d0f9e3278ba6879700ec33b430f80824492152c2a5061e2f7c18782a5007a192c99042a5854a0c3c4ce803d1c950a96002830f054a0f2c5d643e5808a0c421e5c03d078b00fc7664371808a462a152c371078a143c01b864b05490f1600a835f0cda1b8416382690356))))) (q (q (q (ReplayFast.packedGroup 6 0x8ca171d3e3247509f6974864b25f90226044914c845f062c1ad422d898e4bbca2692f2829b053496c42218a4a0d3a0f1c0010d21070622981b18ca60e0409dc4750ca60dec217813b036200f40d4866d10de11e4490883d06521314a4641b1807a122c0f1864d0ca216fc0298221036206fc254866d038218e42638089275e09f47cf822f0b8207bc21380410cfa49b436182e50322063a110c6510dc250ec11041b1838206c463941e3891600f45f681e30443194431b8635107a11e428341e397da014c0e0c66d18e620f423c80888363022426384aa827710bc23a865302760dea0c8c47904421af209dc22d0c9a04ec9cd86db0082100424b413b8c9a4e6c32886e7007a01041d081bf092e0bb41718917123e21749f081910276078c13781c10361125e328828524dd0b8e32882e305ba49ba171c49705c644f4128926a892f16fc171927124da3cdc8d643a1886e055c1d0422d8ca200dc87c84d702ae08b223dc4bb20f911d60d4847380a6182a220c66d2505103601e804122750b6607382d8880b0004003847287ff0b940c683ff0506508c13443ffa836063c1378fe51c85026e200809a87d30fec02e8059014a0fa2069c06d0146034c09643fb87f60a0ca39437b86f6152a1fdc2e5031a063c315853e86f70dec0f043e9841a196ca20437b885e08541bd43cd808a4a8204dc66d057211e47cf8251121a164404d43c580a617421e1c5c10dbe167420282e51312393c0c7852501420df6216805885db19b426e42e18cd2177a15bc04124b5093e2e082e50b6108e63268653246508be3368479044e093c360816b06f204aa029c3f70882014c32192dc83f300e402290da83cf1ea45308918815b09d426883cf1eae22c42b488810ae1014e229803703f2014c0f38653088202b404582e121f107e60f38441015a06a40f082b70a91014e3298441015a022c029851a83cf11040568365011606a436f81f8815b11041fd81e7045e0fdc329864d015a062c0d48ffd04720ca4214840d05da1522117c0ad08820fec117865303ce0f0c8e491ef1f4a2fb41be91f9062e23442b482b9047d0f0e220866d07f608bc32981e70ca20f0c7d283e927410f0e1e1866d007a0f14214939f250645fa1e2c66d22fa4a0c9ce43c38cda4e8c490803d25f1079e329864d03ce0d76322937883cf194c22080ad03ce478c1dd8037213d079e117865307f6194422083c30cda0eec9bd937d26ee0d7413a84cb03ce4e021e1c44107f608bc0d483c31f4a07e21e1c653078600dc87f43c38ca614bc1e284cb07850f1613a865303ce11d2117c3fb0ca6193422080ad031608bc1e28ffd04720f34194842908190f161e2846523910f1680084650ca619441e283ff08524eba071c7a904ea1344071422f845e110223bc46503f108be329864d07ee08bc9bc43fb80a60fea1c0c64d26cd08be322846481234f7c26d8091088a08bc7ba817b0701027e04f802d824e081c22b802d0c5906260228496813f081c04f818888bb007c02b442b80ca0512214c27509a2079a208c04521ed0f0e01b90f886d700f41b5405388a611041bd8053015a0ca41dd83c287d300f497d43c38cda06a4326865326f2248401e847910dd0dee32686530d350d963348f6a869b51dc13243298c9a16e2127c66d05723e7c23c82270b8e1b043f485a680a7014c29e423f807a446a10bc4cb085639ca02dd4850b45014e02d82dd0ca6014c214410f850e4eea02dc45d0ca6014c01a84d480a71b9c0d4810f00b61914500834d06d2136c143828100a6142c50883270266164c1a5847703d5014e322836905020a1c3738a0109b60d3410b83c3031e18947ff824f00a5085e577847a80b702b4087837b042e016c0a2421786f6043c10b8adf0289085e1bd82171e5e051210bc37b028a06a4087800d015a4b6c202862507d201742ce858b08b6028c02b4189831210d2087c10f06f6085c11f8144842f0dec08781a9042e0512087c37b021e000432988f92655043e087837b0289043e08781a90592386c96d83290821043e16492db0352043ca6483b9058a1432087c07d25b61b9c0d48501021d08fe96d823f29920ee416282870c4a148211fd2db00fa0d9411f862500ad0d9696d862f00fa007c11f8625066a0a1c0cf423f8dce0b1411f42178c5e01f496d8365021e0ee410b850d850e104628b800c821f0cd4143810e86cb1b9c1d182c50a1a5334136854f0a4a180c21684110a51016e00186e725b6261420286250a4e0ee4143850b031e066c052805b06ca00c2293c3210a4314fc0c744058dce0e7e162839086cb0e7c1b240cb87f2032c20243f9a6022dc430943eb87d6156c28143e9800e01f4373930107162dc41f4861307f201721c5c8171311014e029800d040a14b41c543c3864e0f0c006447b8c8a0da4140828708f6145e0c786251c8511ee21a86450dce280426d83a70b920814a43847a8a1b0b14295854e88f7089c23d87e90d7d142e0c7862524bd140616287e51d910f0e16194c88743141c000850087230c9c136437b87ee10bc171850a86d70104286435da86a4dfa15ac59d06ba0dec1b58130813b110c04e8ec507c2102c1d083c283bb19b411d41c991025222056c0ad051a0fdc1c881a908a614840ee410f875e0d4c72440ad815a00042de40c78c860ad4274829d2752) (ReplayFast.packedGroup 6 0x19c6ca4405881e119c0b1836105ca06341f48283031e03042028e43024a0dac21783bd0c3e185c2d18224885f058c20783e908ce0d84172818d0506063c2028e4306d6015c129824b024a0e0c20e85c700d2168c2f586be883b036409644058182119c1b082e5031a0a0c0c7824b0402036ca61841d0c2a187c2e38404883b119c1b0818d08b6186431385a3080b04b406c83ff87fe05e206dc0c104be04c409585c70bda036c22d8db70c4e0ffe00083bc87d3119c1b0818d05ca09a406182f5031e0fa4125c059049601721f4c46706c209ac0968931019217142d186190186157c27c826905ea09540d8845b07f6504428f814484d709a406182f50192157c135808701b65044000880d07d20fec7f4813486c31b9436d830104c60c9c06480c30abe13e430a85c50b9604b471a8058860304c409585ed0b46187c2e285c7018a016406c801d07790b5623382550362051a0b1c46704aa06c40a38163018a093e0648da301c221a4000830082c7021c12a81b105aa0c0426f86e702c609540d8824f1312164c0f580a300b211441b0424f800e137c373818d04aa06c429c824f06c10ff6043835a8787137c2ce82d901ce26241e1853885ab13141d486e71ce222c49f082d5060300fc28042d58002001c1ff42cf8192031417d8405020e50c4158c3510c19079e12481170601067e0f38dd4824b007402b4117875a0e8c312829908ba067a076c02108ae20cc2e484ce81af117c16782f505e2030a066d2e9051603349788537022e035c968832d0dca530c0c68f8705ad035e066825505620b5451780ed1cf6049406b8d8f28a61bc44678f0087e300dc866439f8082160c920864f05da492a1aac2ed25950cfe25d9410867701140cc42338b3e08ca184c04303310bde01f81988517391c977411f851618f40328649023d0a2e31e80650ec24c2a118c007046103c63d48dcc817b1344325827317fa22c4456882b110223fc7e580bd04b6096437b80f1051509960008261807a2022118c0331011087655b853a834b1b841cf4087851a021c0d280c3034e0bfc312832708be09920fbc4c1101106ce098833b025506ae14980c282671b1c09941999da24b9a0c0c255038105be0d88144828328a44cf80050281057619f9156828300543228be1002a190c4c68645098e13ec0a0917b0016017a0a0c0150c8626340a088ad27ae131c32584b10ad2455c00c84a30082002c03b82f72279050626389ef033104be097857b145104be28680151452048e143828f0dc206ac0c0826c8093424c01b915c804705bc0974019802a18fc00c8015000a05048188023223601248bd8123131a06f41f89179099605748b5800b103244aa0aec02d08ea057484741418246263400a8023000a199431f8a2900ca1074005864b223e4634897821704ea4fb48b341258a2a06ca091c0151452199431f84b680bf40dc8b6918d174244ba024c123002a28a4005863f00be049c1f881a303fe187405c83d107fa0cc40d282fd009204ac11a40498d8e01243a64123802a18fc231405f8446017a011c0150046027631f941f0c3a10bc0d140238446008c02fc1bb059628a2011c0150c7e006400a800b00be065c51482230cca0b2c3f288210d76008c2d5874d024614ca02fc0150c7e002c1f88665034e1cbc6ae86cd1452019416587e500be13ec04e86a480bf017c1c78bd10e9902762138665002a18fc1f8872f034e3574366809d051a26341378223283e002c37482cb0fca208445e81410792022c09285050e9a1d440fb918d22f645b478f912e83ef07dc325916a83ef192c5c5821c824b07dc092864b125245e20fbd18d125245b20a0c6650ede16ac118847c813b005431f941f07e2199422381f70612088c130809d036e0f74441844d09ce278c27681410fd21dbc3a686bb0dd21a4c9f443098c7e507c30e842f1ffd027600a863f000a0fc40fb809d06aa19941d187cb0a0e1134a544261844607dc22394951ffe06ec13082cb06121ba434985d88a0f088c20583c90d821f9451443f194520d0633280150c7e50d215ac0c90186157c27c86150b1a04b406c8224827b192c280811309ba141c0298809068219b40468005056a263428d8671206e28a48cb81df06321ea420383f1027a28dc6d2451b8a022b12283c0150ff91406373884310120054283851b299a53241798a290a0206ac1bc82be8a37210c404850d858e28a2283c3f3101209540d8941487e701f400a43f187e20fcc8b642b580a6202400282b51306137406386d90216101c286916b2306446c8b2917b225644f481883f50a0d143636c84dd018e260c15a84070216192c4c78ac522da44bc8cb913f206e2794283c0ef0632023454042b580a6002c40441b3856220b20c0c1b306f20afc5d5408f8b3a260c0c087ab011e0ad226ec4dd0c5e23f2280ce39175601f40d981aa89bb192c3178900846719ac1198ff686d7014c2bf423586d608d226bd2e91eae4bba26ac0372475130601e903d258510be31f842e89770bec17f81a489570f4424bc28d28350a6e32182950536037208ec05302390e66371839916de13021ccc6e3098239145b88398809b01344db8cc88917109c63144758c7e0272217c2bf0c3a37c21d0cd5b1cd6510a1c0c053254a16fc9d5437ba2a2000482f434f8c9e4b5a194c20b0c86)) (q (ReplayFast.packedGroup 6 0x12d422c8059296a1024060816702560de455c40c1840208240128331031e04ac07f80f301860bf40e58ab8810f017422c859302d204b203fc015000a01fc04e8207074e2ee203fc00b000a00542a6807109d2137c27184e7004a0d0c0f58ac3040600ac1d2845f0446129ca0d40718192031417d8f07004a01fc02b805d024a040c250812b025a0f641bc85930b160e9c0e981eb1772338c038882108b501fe06480c505f60094043807f059e001c3128207016e0ef40b581d30c6e189c0958e8906f21aea03fc0c9018a0bec03f8015032e189422f80bb83a606ea03fc087004a03241ab80c5001a26ac070807f020e014c04cc0a90331021e783802501920d5c124858b0b2603140008003003a041402c81eb117a127c01581d300ce04ac1bc86be80cf0e2435f402b866206ca012c25507fa0094015819903621442015c02b0b3a0f0c980402b804a0ff404382550056019c04c826f05060a2414880bb03320d840d8818d07f64a3c98e9339267e063c83484c7049606fc5cd40bb81320a0c1fe802b04aa3ca4225805900ba01c431581a502de065440440998056030c04c86690896016400e852881330ff401283e90331019e2338099033100ae1fe806700560e8c1d6828901760c8406180d90699019e01283fd010e0954033819906c206c4172818d251e4cf498e93390b7e0fa49a1826f05060a440c7933f04963754263848a80cf019c36d86a90269019e03380c9018603b415a855f0c2a18842248001296a18c2033c0e505060a2403380f900da05ac02b8059031e093415c84190321019e12a806703620304098812b0bda03cc13686e102890306144828304aa019c0d880df064e063c12584270182036e329933281833fb47ab814680cf039406f83fd010e030409580bb025a0c14193859702520ba44048067026a0ad4145826f0506063c125842701b6067c96f8f5725fd067e0f792c5259a4afc3be843d1ba904d614880c9026a13bc1be4129825a16340728001000e03e4061941b01da0bd428e40f982560c9c09680bb0506063c1258e43014201a407c808081db032427880c2818303b406480c30abe030415a84f900da112402c40c18db60abc09a81290182015a076c0e505060a24148819f018a090402b805d00da112427c861701e609140c783270722074c098806901d90916120805700da067c062829100ba112427c861701e6157409c808705d2109c26283fd051609bc07283a7048a094c228824f0262098c0e5874d07ca07bc77a92ec849f04a4034839504d909060cf80c5098a0ff4148828b051209bc072808703d20834125842708a2182a0cfc291010e0a2414180e502060834060824b0482093403484190c8e0e5431c410381b2015c092806d177250441d38eee81bf0ff42b481311c8204b419083270056037c02b805d020611240368067026a0a0c148825f031e02940c0819f018a03642f99410833f202427c8617027215740e5874d032b00f41f241358192030c134855f04cd040e06f805700ba12842b48131064200ac193812d08b6185430f85cb018a10741ff40df8ad204c4190802b025a390401283fd010e09540f4820d0496109c06f819906c206c4135933d26864c7499c826f0522067c99f40df8ad20604060c2b902620c84043820d0496109c0f4802b025a39041fe880900ce030413782910516036e01e92c5259a4b240cf92be8183030c13486a90269019e36d8263056900ae01283fd010e119c0cc844508090096043802b081e03040338361004a24c4180832101b6030c193818f0206037c106805d177201bc03880ed9d6a0e5206fc0250186103c060806706c203242af80ec81b7015ca1e805880cf00ac01280c305ca06340338268818300ac01280c30dce5334172818d00cf0bd40c7402b80560ff403386e101530114a25402b804a09a420783b50186019c1fe80df02c6506a012c40f05060a240ca802b031a063c012824a80571b941318300804b0e9c0ca80a90182103c012861f0c4e185c0808563005605e4721820104f2093422d83df00f618cc35e402b8c2e187ca5e8e78804b02a40608025025a00ac0008165077900ae14180a90182103c012812d005603640968131077a089440683fb1fd100ae22a844f090214d40f583df0bee17e46794025881e065405480c10522019c1fe80db0bda04ac12f802b049e000c01283df008a124ca25424f881e02a406083fd00ce0ef400381f68057103c054819501b617ac30c81770b8e0e9c141845b0c5600ac02b40db8b8e07ac2d18459089e036ca614195815203041274163800207da054c289050603140b186e709be06340c7824b015211645648593025902a6144828302c61b9c0c6818f0496109c06284e309ce2bbc26283fd00ce0a44145826f081e021c22d80a900ae07a40ca8451a9ae4b7c5ce92e482c70314207816305120a0c04384f30b960d8402e824b031a18ac1064163818a0a24141840f02c6115c1b085b308a1115e144828309da17240f585af02da0c0409683270bd2063c0508e4304820202228c29105120a0c1b084f9031a189c0c7842f88b6092a202c05d0496083216ac9c12599058e1fe903d00cf103c04382550362119c0b182d506c20b940c683e904de0a0c148818f0496109c20280c5098a172c27c862708b60fec3158e4305d2) (q (ReplayFast.packedGroup 6 0x18ac17e874d00f500c6000803100e20302018c16d00ce00a4018805507fe07ac2e480a309f2016414b8495093e009c043c66b0d7902162df94d701c101560188055003e0094000802906ae09bc313813900f218aca2682fd020e131427680c103d2007c213878306b601ec2df94d7029901ee1ad85d680f3007c01280a70cb60e34217403182da019c00f802500520d5c12485a300da01ec02c8f290832196c12681908053000400f80250192030c12e802909ea001ca0d8e8b076a0eb4106863b02420cc4095807902da1082014c0070002007c0338025014e082401480710aed00a6064802500b2028c01489e300da16bc198812a80530164064806704ba13e42e2806d0259007e0338025003e00040148131025a05ac0b2865f0b9a00c40fe862507660a4c061825d283a4efc27c806d0b960162018c0290262007c096816b000200940b2865f064a1734033805d1c861cbc038818f052603b2014c031003e000402980670052021430a86170b3202ec02e872f285e069c1378009000e066414583bd010e13142e780a0817702142f6812b0b32185c018801f0002014c0338025040e080c19883a50012001c0cc83bd28361314137829d0516028602292c505aa4b22042c01f0002021430f85c5000e0ef2042c0bb00ba007c04280a1005200c403385a303d609741498367061e189205dc01f010a028401480310002019c2e3942f0386168c10882f9062502160148031003e000402b8059040e171c079845a8053007c00080670c42189c2e480a300b2001c24a83bd005213e4061941d275100c600f80850b2e00c421f817a806302142c6803103d60a6412e4085803e0024012812d03ce015603d8e308063007c2c681eb1f3e007c12e85a100ce0a4c034841900520284037806d031e2ef4095402980ae007c149862502d6074c040401f80ce0094069801f0052015c02c8207040609242e3808508b601542cb8909085a03b4082819700620312042c5c70c3210fc2d1405580520164012801f00ae080c12485c703fa081c069845b0b2e10b409c80550202037c061812b076e03aa02ac02900ae009400f8203001a00ac1d2845f2836065c05d4029810a00a400f8025019a079c2e380550942034c033861b08b6377409380c5024a45ca066c0290942007c0128005015e0e9c1d7800b0055021e0388ddd077902160148025003e015439780d300ce0ad414c8249083201a4042800307060b9a042c029004a007c02a872f01a6019c15a829904921064034808b00560e9c0e98eb50d7900a600f8067004a01741258203049200a405786210c3224342d14029804a007c02e82030492034c0338003000a242400e802b01ae0314061808709f215740ad819d0c3600a43a68379038d00a63748f0f083618e200fc01f010a016200fc0e70006007c30a85c70449007e00f81fd040e039c48480d300ce03b4149862506ce074c098812b28be052401484cd08b5021600f81fd01ce000c012800501ae2424029808501a6019c00e80c50356021c27c855d06ce04e409580290e9a0334052c64b0c9e4c2a00fc0e70006015c02e8ac3024a075400f80a5018a068c1b3808728be50ba073c0d301ce03e430f8627078204a411285a108b6081c09385db00ad04a607c86270782187c029810102522b34767843b00ae45cc0d18127001650bc3e788090b421e6c0ca40f981ce03e4094843b00ba2b0c0f585cb0b8e0314081812c825303fc0d540f981a6019c1de82250b8a13e414e93a901860bfca0d40e781a6019c30a86170b3204b40b485f7077a38c427c91a70685034e322821101a6039c1eb80f30c2e1664098812d065605a419f80c3052618940c7824301b903ce07989e303d6031408081f281e7113c02c84a50ae9039e32282110806142c19581310b1e16641a583df0c020f72069c6450422009412480d30726165c19b40d3804a191410882490b9e019c180805b066218642f485eb074e0dd4a4386be818301b402c40878c2a1714112407980ce04c409585c50cc101c630f85cb077900c602a81610061019e01280670c5e167416c80e7026204b400083770cbd019e012807109c6137c27480670002001c069805700b2021c0b6845900f204c41a98249014e0ca476e407980e2138c26f806701a60164043816d03d6127c22c816b00f2015c0048007000213a42cf84b9096a009406b80a70c4a0a4c06184bb1d1618cc0e586ba814f1b141ea408780e2138c26f806701a601640038001004a04ac3aa812d02ee02041ba865e80cf01c426f84e3004a153404380f300ce016400e80a7018607ac1ab85930491019e0798067010e000c2a6807109be03042a6802501f2045e1a994a681f304c40d9859307460e9c22c820c8183137c012812b025a164c22c80c081e7021c2a6807109be138c01281251586030c0f5859300ff04c41a8824880cf021c03884e300ce0174561845d08dd019e03f8087022e000c2a6807109d2137c271802503ce00ac2c981eb014e01640a48339093e03cc0958b3d00ce3d3406140f386f21772043c07f010e014c0fb40df81b2059c2f080c2810f01c4273807f010e0d0c04384df09c607ac561854d001a037c06189b309d2009410d820c81c338a496c40df804a036409580c186a63dfc1984087801a153426f8025010e082412485930972) (ReplayFast.packedGroup 6 0x19240aa93a080cf109c333835b0c7e049c17c81cd06ce019c03dc6d70f72509c14d4067803a2fb40334073a1f619248808009068101b60fc8057800600741ad8f470cce18fc38886a505f21ef4151404d80da015c940944d009a01c603492c080db015c6f99280803f3c1c77c85530c7e008c001801f040e1c44a2682f916e6140c1f382a280af015c974862f00dd015e01192d90ee201540cc8fa71eee4b04866842703da08b4a6b8273289a0a2a011c05700da1364011835b285901b626c85bf0046174202bc65300460d6c26c80a4804737cc01140318aea220c22689e28047008c02986a700610136029800300ae4ba2011c04d000a01b404e84ed00463ba4186857480db013471d84fd0012199c353839d08fa1f84223800b044a1e5c0d9404d801618f41f0844d07be0014205804d039a073c1b3863d07c2111c35386670c2e00240da85730f1e04ca026c63d07c2113424083df000a111c35380090346083c2058ee90c2e0f240bc8ab90f2204aa011c09d065611344f185990045000e3729417065a09540018efd009a06c42df83a8809b000c1968efd06b6007407283ca800724c4a6182f101ca1b941968667000618ec31f82a906b612741ab832301f6013403986a308b201b4109807080db24c4a6182f105520e8c036835b09fe0b5c13d87450e7600045a284070acd01ce345805c809b24c4a6182f1000618fc24e86670c760aa41918357074601b41ad84ff065a19c408d80730d16013410987df05ad01361b58ef10bfe0132039c667000618fc1ad80731262530c178863b0552127419183570746039435180f702ee1f7c16b85a5065e021a001c6671262530c17880e515b601cc24e800300f60d5ca2682a880f71a9434f849f1ccd000ea618667065a1b9449882f115b612743ce837f06b60d6416b80031262530c178862b000e02d44d982a880f30afc0d140738cce24c4a6182f10dca0cb47f187a30f7a2b6c154406d8dca0cb4058859f07321e8a02bc06d25b2015c2138f7700df01540cc406d8516470c9688275099618fc04f90cd04164bc48b48231242d01a600e83f080cf2e546e9405780aa066425484d70ad20ae4a3e880880ab01149604031813e0f2a014c045257900960cc81b1265500860d892d0803b009401480571586008400e803101860204092812b07c602bc02a83a50141015601880290186049402b808115860094010812b07c602bc003865e8063007401080291586017402b802500aa171c0f585ed025615441ec83a70062049405080ae806300940108029003a017402a8ac30b8e07ac2f6812b003e15441a882a1018a165c27b845b0e0604da00ec0210052017400f8067004a187c30b825d00aa186c2228031003a04ac03480c509de086c03c8efb177101a600e812b005201b412e401d80620084014825d00ae007c012855106a20f6415083a709de2ee400e80c48063097401880558042009403f403184ba019c01280290042017402b80690c361064306806f177a0f62010c031000e007c1ad80291586017401085c70b3207ac2d08139004a035c02a855d06b6396403d85bf0131015600f802500522b0c02e80210b8e16640f585a100aa116ca26803104ba0ac40834055806200842cc80291586007c012800713c618341c68325020d00c600f835b004216840384021825a0204098832b005200c402a8073003e0d6c014805d00420204561802513c613dc2fc85f7043608a475a86be810300a4561805d00ae0324061825d0b9604940f5816d02d202bc1da941080ab04b4014803100aa01ce062806d85f6040a02ac13106560c9409680291586017402b801f004a172c02a818f0542094c277807303d6116c2fb8e3080ab00a402e85cb00ce0ed414b8bb909f2185c77d4031825a00a403680568053009401483a3006204c419582488063007c01483a3074e083402a85ed0bd217ac095837500621a4c35f4031805201542f385eb0c2e1864018801f08be0e9401280590102021406180a1003a0f02050c001299d02161ad94310e1a1d34042810906b602a2042c5410331015602a861f0c4217142e38081818a016400e83bd000e0f0202ac031003e00a41d183a7041a01541958667025605ac1c2802100f21b5c7d44079874a0e8c00f8067004a0a840764031803e00a41d183a7041a0e94012809308963ca42c6859700b252d424d801d03d6031406184ef286100a60128029006206cc1a983310d3200a400f835b004a00c40d98353066201c61b581f6806300a4001803100f226cc0384079806205a4001801f00520ba40f4806706b601e41378081076a03fc14b820d018a00842628bc509f2189c1e084270896021402a4081803e0d6c03c8031005208dc01282a1031e2b34125824d02d210b4001808103d62f1406c80c48103188424a808700ab019c012805480f300c4038c0d9018501562d18248806300a400f835b004a04ac1a9833106d6202409685a105ed00a6003802906ae000400f8025006204ac32f85af00aa17241c689e3020d0156018812d00020094095865f0b1e16bc3ca85a100ce007c1ad80d7005201c40f5807900aa04e431585bf05fa06643a680a880e3000431380a3077a016427c8495052e009c0404055806204b400080250256197c2c785af0f2a168400f835b01ae00a40f580790272)))) (q (q (ReplayFast.packedGroup 6 0x244066800d00f6002412a800500b218bc0458019087e041498d90672662455c99b91cf01de036418283e3015e041c0719332820f001436c829b0476042c1ba8377082e03a2082c03d019a01ec048800d000a002402c862f011645ac8be9183223610a414f898c819b003400480cc820700142c38629178a12f2066c4890959016622285750782129402c4091801a024405ec00909450246081932a810f0d74952407b86b60032011c037001a00cca04400d801a008c7ea801900f600340118087008200f40488037216a151c8474091807a010432680910b3a007404980bd04e247c205ec03d055a056468281ef08f5024608e8437227a0564139809b24d9021e029928d05d20ae42ce80412471008e329800d801a5294011400d801a008c03cc64b006e4342023c63f08ed0036006800100f6008c404803d229648ec0ab8086801b01ec01180cd008e003404880bd05165294082854700f1041631780a50116529432591c708524c1a05ec62f0135011e00680cd00f618bc052804724f646c410a8251013649fc94384290515011e066804700f6008c05e821500f502f6317864f01360ae4145859d017a03fe03c92be817b02f48df80412355033603d8023019a193c1aa40cd803a0e7a023c07b001a011c059801d0199011e023808b20c2024482d862f014a4164821842901360a2a048c6450121033603d862f04aa02340118047011641840068061014a416418b90430606031c1df828b0f8e1ea482d837b080e0fbc6d24047a0b2414c02380412095011e82c862f014a011c2ce80cd0126383c8304023a582008c03d40838bee0dba03dc0830676020c03d801901fe04140208471003a128c000804520f215948f6410580a601ec1e6808281ff020c03d84b2810701ec9608053251a006499580f9266609cc0ac81e320cd01ee07f865300f6058c82c407b81f203fc00c807b0106014ca5240ff808a01ea041c083011f01141d840838ca60a2c02285fb008648ec00e91bf17de4b1a00cc1050106006403d81050032002415940198106046c090808f020e0d6c0928109003244c401b813d210a44940ab801d01fe10a40ee898c824b00f4090408f811e041e08d81070019023e090811b061609541ad811b011e0c1a090cf050105046e00480830cda11e45bb865302424852041d23303b244ac0048082820f0414083922f243e046c0ab8041241d046e0828107245e119491b86510235041e0838053000a3c52083c35b020e194c08281990cda4e6431181218082482a083c10700a6001490a411b800a485a08cc1990c5e0292084c4dd226d04160828045007e00248934105820a014c2694105808a0414083c35b1e190416022921e81ff193c23291a8804b01f412a80f906b603fc012804505924fcc99a40ff8ca603fc07c835b0592502a07fc35b02760cea07cc0ff008a041407c8101820e060496040f981fe041408083b101f2042408392c1243e473c1388159007e23f40009066821315ac95e40f981f2007408280ff2612041e3258653258d04161ad81018202014c07f92c1020700fc00488fc8203014ca5280ff001200fc28740ff81fe3b3499540ff81fe15f40cc40ff86b6040c251803d062103e607c805301fe040407c80ff00a604140048308820b03e402280ff00a6002491d410380a60406004819881ff160c47c86d901c203e43218053033245642099221218e052c00283f3011a031c9a1906902164c4c8e8831901de28b207cc0f901e600542388653061103e69f7847081ef008498840f3801211c4020830900861442076cac902e903ae160826c81cf1864313891281c3344c5a584c2819b033481240dfa38e434400e924681b3167409840d7a2f6464409e913e81a7433421892ec819b007482140c98ec2046202bc0572199023e0ab808e81831f8c2d540bb8c6a0502041c64d010502d6304835a8163014c0cc40a9855e14740bf835a814f002400a857b058e048a052c18725e5028e38885590e36246c3e640a186b64a0204cc4cb0735012e0258dde810f193c23292ca810b4a8c02992e8805f00bc219408180ca4b2a03fced30d7501ee329819880f3010491f406d971e28d44f44057806e4b02026c04d05de01ba026c63d00ca50b201cc06f2582008e020803d2482151c8a7401f89aa42ba00dc05303624a2a001c01b003e008c001804d25a1007e00f801b0006372400f801b00723ddc2d080a50a323e92011c0530b69007e2df84730037007c2d08f7706b618fc036801b283e02741b382d1070a1e7c3478ee88037007c1ad8ea50352002c3178f77084e3e9c00d93c9006e4f3200dc0230006006c9b2922923b24da4688935c803f007c02b4073801600240d9405780e605541ad80570c9e17c2039c00302aa06a400d868c80db07fc033c1cd0345015e31f8003003a081c09387111ee60be40e6836700ae0a8c00489b280af199c03d40398332006c02294a48037013400d835b0072081c02b8f7706e5015e01c869306b6081c00d802300163ba4004801900ae16040a18e3080af002430b80f702f2183a01cc35b0c7e00e42d0806d026100e601c801b06e500e61ad863f218e006c011808b00ae4dd403393928037006c1ad820703f1006e01c801a80db0c941958078803f18fc1ad401b8046006c036807300ce0d6c31f801f2736) (q (ReplayFast.packedGroup 6 0xf1a00bc00d002e02343e48439035a0d8c0e88dcb1b9a370c3d4872b2759007e02183d280331914108941f0122002c0178009005a0b2c11184fb0fca06ec31b807e80270d6c00283d10016125a006c00d002621bc01e845300320094009801f0cda003431182da803f004c00681f68033004c00c401b8082037a00cc00d04c1005618b831b2479003600a84530019005600680c70361003600994930026003400a81990572167400f4015802617ec006c015001a00a400c800d0026066402280248033000415c890d03e2006c00384df002a1b9c05b4015800e00640068014803718bc04d8215001a00040098007003200e407b801b069d00e6003862f01360ae42ce859108f219b400680130dce03642488039050e145c11386c11e3a3c64a6440398dce036400983ed00b20b5a014c13b02890096009944a801b004c36f8025081e0ae47cf81df121a0bb420085690b0e1674213831d098a0fac3e8802900720a2c08c8013000e003400c83cf259d00e6012802908020bb40ef8001018e006a014c6df004a0ae42c3840105da077c486831d07d61f442628f9f084e16742b4840f0302004c1458119001a0f3c07f400d8026003445589350ef61ea496480412491009601c80070032004c05880530052009401c800100264b6c3128517075e0a1c72440258072001c00c80130162014c01481a5008a004c012923a807300ec009800700720664023806b0a861652035c06b00021724102406b8a4a136c6d1403b807603ca00dc1b1002603dc00d9319239601d4987403b801a001c01d823300020074009803903320a2c052805500d649ec96491bf20b2064c95f406b80260cea023c019002600a201cc0190381009618480138012002c00c8013006a002401286df050a002c00c801300720cf40234039804a002c00986df00320a14792800b0032004c01f8ac4806b091c2069152804b004c0058019002b19ec3464013802a0b04009802504be01ca012c0830016004c1ad80150dce06e415d800501c2506400485bb0582043c0c781b705ba00941dc8369016a5254319824d09d60e2a00bd3b3274d004e1ad801300121402009c06107e6004c005801505820aec1dc80350306020c1fc85ad002e023c0c74035800a12aa00bc0130772005416083af043e0cd405a866b054d004e00a82c100160aec04186e7001a0a1c147828d031e002410f8501002618bc639866d0c8a04fc07385911e3a1ae435d841517820e5a009c01505820aec143818f043e020c00581c5001214041478005051a178c006896904be03b43738039281e19ac322819d01f61e8c073886308fa1624a1786bd00ba19d40368035002303a40368011002e004c088806b131500d6086803509c900e637380cb0c8a280406e84e1010200e200ac00b01061b9c00494cd05e60054002856f05020a3403783a7288e022411181bb0336065c6398bb9019600e431080818c3216a4309406f8012005415f8ba9031d01661d183a505860b140674047810601ba01cc6e70c8a2804270800d0b6e11842ba400d868e003200fc041003d003602380d702761b9c0068059010600e407181990cd20204049844b1e52022c06c85910b0e02bc07583ed058a18ac23686a30342126435682210e8d03ae02380590106035c09d80e303320bb401c40e3808a035a01cc04700b2020c06b813b00f200e2070c85f282103661d283ad066a3e1a02cc0590191035e06b8039294a00e40238083279100e601c80d78302011a01cc059007102be023800d071e057c1dc4059808e1b9c02c408f86a602d2044c32701d5020e1638e3902460d6a040c2e1008d01960209240808f011c032808108a64b02040c04700ca020404782608103011c03280f7003200f4326800722f50196032835a80df02bc9884065815e011c041868c808f0204057808100ca011c5fb80b1018e014c81e4047818e0ba4029808b0c7e011c037408180ca006c040834f00ca006c040808324f9020602c86df0cf50196329818b06b60204327864b25a6006403286650d1200dc98590d11fee001c01e80888103062c1ad94a480df193c040406580de019406b80d9258201341f840d98c7a10ac326837081af019403786530c7a202432786651fee00f4965406581ae031c329806f0c7a193c03292d681af01bc047c0c701ed01be117863d00ca023c33d80af00dd023e03780af0c7a19947fb868c80df035c047806f01ee0064029848281af047c22180531f3e0ba2047c653001a023c21a83ca811f023c0cc40cf85521242006c6670dc63dac1ad80d701c2003406c81b1019d038606b848281b32fd494040d780061a5431785bf06b60c22064c3f70191031e0038018815f002c00c4091857e037201dc40101f1006605786df001a006400480910a1e192c06382850076494a063c03f2675024604880af0dbe003400c80090c96031c01e828501ad031e00c864b001a00240c44091801a0244057c0190c9e00340048a290032192c2e9409186b6020e31f806480f700248ae4059976a0d6a011c009046900660068009004600648478023003200f486d4019812201ec006801904aa022c004862f0206016400e80c706c602343e38083091202ba066d16b26f64e0492d848526f902be9989157266e49442429332810703840b98b4b0105016604880cd0cc6) (ReplayFast.packedGroup 6 0x7c251932a803f19b413f81e10a9219b40a2818501b5005e003800127c2005a001c0070002216443f80028037006400382710002193432884cb21ea3cfc32a80bf0dee1be42b680950eee249406a93fd00950066006853d0001005e4408003800638aa00ac04508a60002003c00f0002014c00382a52541001e006800100a6003c1e280110c9a001c043929b04164aac8da82e9010a0af494692dd254e02649544007801a0004029800f002246d41748085000e11049504007801e000402982a4800706bc2344001801a0054007801123864ba496092d90992005c920800100064bb402a81990cde3ddc1d5842727c202b46f7828b228e4a02000c00d001e00448e192e9002a4b6426492c1014a000428480190331000600780a5000e4a0400891c304de09d4000828a8033003400780172482029496083170022470c974801525b2132412a825b27b621fc4408569115e0eac1e78669084e034c098812d022e0172003c00d001e4b0418b801123864ba400a92d9099209c480381ef006e4f6c28492ed219a15a404981988003003c00891c3002a4b6400692c125d213249df81bd007a2024000800720ba485c40c92ea802f003ca124015801a003c00880150516470c97492c104ea132c00b8199003215a400d9241113e2df4052887f0cde20a49e585232199006e00680190ad2005c0cc800f25d20054145801123864b043d592ed013202940fd83f08033003400b8199001e4ba400a828b0022470c265827525823cfc1a293db119a235c3d38305062e0c5447a8881014a490437b8e190cde168439687a30dba4bc200bc00f00a90056a4980c90c824b7419d400f802e0054329864b0022003ca4983e523a6006499d803f00f50066053931506b619b47bd934f04ea085c031400f802e192c3298011008a00dc01e800f238e00640cc90d110120854714400f807a0114325945d001a0d6c01e8017002a003c325864f002219b40048049232a0eec7bd800b22da20dc02f4017801a194c3258017268a00f4004918c802b0054325801b003e002481b401f8c9651ec00dc005002b194c325905f002a4b1a00cc653008a00f40cc84411011005632982648027002401e812e8023005400981130022008a00ac0110026006400480148033004c008864b066600240244015802a0572008c0130016004c00c80110c3e0d6c14d829d09de0e8c55e80a280330074009835b003e3b3c01282bf002202a400481b7036a2524046801b00320f9200dc00d0fca1b540a8838680230074008801b27c61234009401b8036192c013922300824842013c00d27c649d4828899524ed004600880270c9649840209320804f004415b931a804b004c1ad801d003e3b3c00893a9024e030c137828d004a06ec00482ab2842009c014931b26ba4de4915925b0c920c549bf82cb0aae05c43e480cc8053003432582df2712498491693610aae144c07e9390804f009c325800d11f200d45f381532852096433681c924e9009e9f1801522790096009835b003e030c1498ecf0372004c111806e803f003400d801306b6504419f8009052a0bd405d84930329006e0028012802b00f4019801524a1004e009864d0ca600449bc80130c9a194c00f93670026194c229801b27c611c401b801d0821006e009801b08a600f40f28239000e21ba00dc00d0a7a004e009801b21920074171401b804a192c00d401f8302007c012d2c100d2019200fc1810026192c0c08101003702cc00d4015803a436a008c011000a0052009c0372925004600883e50026006601e8a288027002400a4011802a0d6c00980090021004e27b85fc80230054005800d002200541ad8645283e11ac00c82570e9a1f941ad941f002601ba008c01506b61914a0f82cd0022004e14c941a8023003400a835b0596123c322941f00220b34a098019018a278c0098fa50056107a009c00d003200541ad8645283e00441669413018a0b2c15f9495091e02e403384ed19da027427983a102c2009c11582571b6e004c0a780b308fe016c32f802b003e192c4808033001a025c856910d0a26277a00fc00d06c606b46d78bc31b9a30fc6808b3b13c22a241b682eb009e1f72008c00d002a0d6c322941f08d600642ba8883047a00c427984ed13c60e8424f8051003e0b2c1668db70a66506c14c80b900ce009c23f800d002a0d6c322941f0026220c00c941b05320afc2768533067e15d41a480ab047a123c391805b0cbe00ac012864b120200448288043210500960068363035a2f0c6e68da11b8636e459d8a8902fa170c0688114803f003400a835b0aea006444189e3093e13b4322823d283e11ac00f853328361d343a586370d7a0d6c0da80f51ffd007e0058014803300541ad86170c32102c0eb857500323b1403b401986b61914a0f846b0026209404e82cb0fce1d2431b8223018100560098467292601e41f8401380260d6c233801503320074021831e802f003413e4015888a0854486866d1f56108c1ed83c08027191400b820b002e1094233801305a60a2c04f86450422007405287c90776003404681990872446400a804524764b2418c80f0802b003488c8439002a4af200bc0130191005604680151b9a1ea496a4013801a1914108801d0012507c016800b005e11ac04883a7003214dc00983bb0cba007c00b8ee91d6a))) (q (ReplayFast.packedGroup 4 0x42001c003000a01f400840058002000c002807d00110016000800300fa0082001c00d0006014c9748001000e4d92001c003000a00049888009801212ba001c003000b008c00280a700264cd2002c00d0046005c00d800500a6417414580a525e24bac370810f003e470c265836504324bb43e486450f524b6420384ff07ea3782011c7610e4600240ca812e803f014c0384017802e014c92884872481006e00b805301ca490405381da800f029c00340178082005c00cc0532582029c340401780820042001c053000500560d48001030203da002c00508a600040d8401180024c42002c00504ca4b02005c00b0022470a005c00d25d24b04336892108f20982001d2d100030034001800106b6003c0088005002a0064996932f20ce00248ab803f00664cac86d866d0776002c7bd931b243e4ccc73080168033003401b803d008a0054000835b000a000c0078011001245e4818917b211e45dc33683bb00163dec25f912b17da263400bc2750439005600083e5007a50ca003c00d001e1a0a001c001001e0044004823f239d0006000800f0022000c32691f080070004007864d07020004229800300c2005c00c8007002a003c00083171c1e07d40df85850cda3e7c23d827f08860782001c00310524f6400b891f0036006400a800f0002) (q (ReplayFast.packedGroup 2 0x54001835b2582011400a800306b6066400280a500060d6c960800100420394032400580060d6c00a800525b20664001835b00150016006800306b60054960800100424ba40508199009a4bb40f78041248200748e1835f051609dc26587a911b252e2001c0050006014c00380bd0331001e02280058032) (ReplayFast.packedGroup 0 0x1e000c00a835b00ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37404 : (runProg 6 (evenMask 217) (s37404,get4 s37404 0) p37404).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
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
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [63] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h67 h78 h85 h99 h116 h119
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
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
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s37404 := ⟨⟨⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3324,Z6644,(R u67 (R u65 Z115 65) 67)⟩,⟨Z1137,Z4896,Z7277,Z1137⟩,⟨Z1859,Z5312,Z1859,Z1859⟩,⟨(R u48 Z2459 48),Z5802,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R Z350 u69 69),Z3561,(R Z6854 u99 99),(R Z350 u69 69)⟩,⟨Z1335,Z5002,(R Z7492 u99 99),Z1335⟩,⟨(R u48 Z2032 48),Z5430,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2762,Z6035,Z2762,Z2762⟩⟩,⟨⟨Z595,Z3816,(R Z7007 u99 99),Z595⟩,⟨(R u96 Z1457 96),(R Z5096 u78 78),Z7615,(R u96 Z1457 96)⟩,⟨Z2187,Z5537,Z2187,Z2187⟩,⟨Z2979,Z6240,Z2979,Z2979⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z4763 u78 78),(R Z7143 u99 99),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1606 96),Z5208,(R Z7740 u99 99),(R u96 Z1606 96)⟩,⟨Z2317,Z5678,Z2317,Z2317⟩,⟨Z3132,Z6438,Z3132,Z3132⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3395,Z6713,(R u67 Z174 67)⟩,⟨(R u119 Z1184 119),(R Z4915 u78 78),(R Z7335 u85 85),(R u119 Z1184 119)⟩,⟨(R (R Z1920 u69 69) u97 97),Z5343,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u112 Z2478 112),Z5842,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z382,Z3618,Z6909,Z382⟩,⟨Z1355,Z5027,(R Z7531 u99 99),Z1355⟩,⟨(R u112 Z2071 112),Z5447,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2783,(R Z6078 u116 116),Z2783,Z2783⟩⟩,⟨⟨(R u5 Z632 5),Z3854,Z7050,(R u5 Z632 5)⟩,⟨Z1498,(R Z5127 u78 78),(R (R Z7646 u85 85) u116 116),Z1498⟩,⟨Z2212,Z5598,Z2212,Z2212⟩,⟨Z2998,Z6298,Z2998,Z2998⟩⟩,⟨⟨(R Z931 u81 81),Z4783,Z7178,(R Z931 u81 81)⟩,⟨(R u32 Z1642 32),Z5239,(R Z7780 u99 99),(R u32 Z1642 32)⟩,⟨Z2341,Z5712,Z2341,Z2341⟩,⟨Z3155,(R Z6482 u85 85),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z211 1) 5),Z3455,Z6750,(R u5 (R u1 Z211 1) 5)⟩,⟨(R u96 Z1229 96),Z4940,(R Z7414 u99 99),(R u96 Z1229 96)⟩,⟨Z1955,Z5372,Z1955,Z1955⟩,⟨(R u113 Z2556 113),Z5870,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z501,Z3660,(R Z6950 u99 99),Z501⟩,⟨Z1397,(R Z5059 u78 78),(R (R Z7569 u85 85) u99 99),Z1397⟩,⟨(R (R Z2134 u73 73) u97 97),Z5469,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u119 (R Z2839 u115 115) 119),Z6130,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩⟩,⟨⟨Z693,Z3877,Z7080,Z693⟩,⟨(R u32 Z1522 32),(R Z5146 u78 78),(R Z7665 u85 85),(R u32 Z1522 32)⟩,⟨(R u48 Z2247 48),Z5624,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3038,Z6332,Z3038,Z3038⟩⟩,⟨⟨Z993,Z4811,Z7217,Z993⟩,⟨(R u96 Z1658 96),Z5262,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2363 48),Z5737,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3202,Z6541,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z300,Z3512,Z6813,Z300⟩,⟨Z1284,Z4971,(R Z7447 u116 116),Z1284⟩,⟨Z1974,Z5398,Z1974,Z1974⟩,⟨Z2647,Z5988,Z2647,Z2647⟩⟩,⟨⟨(R u67 Z547 67),Z3719,(R (R Z6976 u85 85) u116 116),(R u67 Z547 67)⟩,⟨(R u32 Z1419 32),(R Z5075 u78 78),Z7594,(R u32 Z1419 32)⟩,⟨Z2167,Z5495,Z2167,Z2167⟩,⟨(R u113 Z2934 113),Z6174,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z748,Z4744,(R Z7115 u85 85),Z748⟩,⟨(R u32 Z1574 32),(R Z5172 u78 78),(R Z7691 u116 116),(R u32 Z1574 32)⟩,⟨(R u112 Z2285 112),Z5653,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3078,Z6381,Z3078,Z3078⟩⟩,⟨⟨Z1044,Z4854,Z7246,Z1044⟩,⟨(R (R Z1763 u66 66) u97 97),Z5288,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u48 Z2409 48),Z5772,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u119 Z3252 119),(R (R Z6577 u99 99) u116 116),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3333,(R Z6662 u116 116),(R u67 (R u65 Z126 65) 67)⟩,⟨Z1141,Z4903,Z7292,Z1141⟩,⟨(R (R Z1868 u99 99) u116 116),Z5318,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u48 Z2463 48),Z5809,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z357,Z3572,Z6887,Z357⟩,⟨Z1339,Z5007,Z7499,Z1339⟩,⟨(R u48 Z2041 48),Z5434,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2771,Z6042,Z2771,Z2771⟩⟩,⟨⟨Z612,Z3827,Z7011,Z612⟩,⟨Z1476,(R Z5106 u78 78),(R Z7620 u116 116),Z1476⟩,⟨Z2192,Z5554,Z2192,Z2192⟩,⟨Z2985,Z6254,Z2985,Z2985⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z4767 u78 78),Z7149,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1627 32),Z5217,(R Z7748 u116 116),(R u32 Z1627 32)⟩,⟨Z2327,Z5691,Z2327,Z2327⟩,⟨Z3138,(R Z6452 u85 85),Z3138,Z3138⟩⟩⟩,⟨⟨⟨Z184,Z3418,(R Z6722 u99 99),Z184⟩,⟨(R Z1195 u85 85),Z4923,(R Z7344 u99 99),(R Z1195 u85 85)⟩,⟨Z1930,Z5351,Z1930,Z1930⟩,⟨(R u112 Z2482 112),Z5850,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z395,Z3633,(R Z6920 u85 85),Z395⟩,⟨Z1359,Z5040,(R Z7536 u99 99),Z1359⟩,⟨Z2083,Z5454,Z2083,Z2083⟩,⟨(R u119 Z2815 119),Z6084,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨Z660,Z3861,Z7058,Z660⟩,⟨Z1505,(R Z5132 u78 78),(R Z7651 u85 85),Z1505⟩,⟨Z2225,Z5603,Z2225,Z2225⟩,⟨Z3006,Z6308,Z3006,Z3006⟩⟩,⟨⟨Z936,Z4794,Z7186,Z936⟩,⟨(R u96 Z1646 96),Z5243,(R (R Z7785 u99 99) u116 116),(R u96 Z1646 96)⟩,⟨Z2345,Z5717,Z2345,Z2345⟩,⟨Z3163,(R Z6492 u85 85),Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3462,(R Z6767 u85 85),(R u5 Z249 5)⟩,⟨(R u96 Z1238 96),Z4946,Z7418,(R u96 Z1238 96)⟩,⟨Z1959,Z5377,Z1959,Z1959⟩,⟨(R u51 (R u49 Z2577 49) 51),Z5887,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨(R (R (R Z510 u66 66) u73 73) u78 78),Z3679,(R Z6959 u85 85),(R (R (R Z510 u66 66) u73 73) u78 78)⟩,⟨Z1402,(R Z5063 u78 78),(R Z7573 u85 85),Z1402⟩,⟨Z2145,Z5474,Z2145,Z2145⟩,⟨(R Z2865 u55 55),(R Z6136 u99 99),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z724,Z3881,Z7090,Z724⟩,⟨(R u32 Z1532 32),(R Z5151 u78 78),(R Z7670 u85 85),(R u32 Z1532 32)⟩,⟨(R u48 Z2254 48),Z5631,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3047 u115 115),Z6346,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z1014,Z4829,Z7224,Z1014⟩,⟨(R (R Z1734 u2 2) u33 33),Z5266,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2377 112),Z5743,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3206,(R Z6548 u116 116),Z3206,Z3206⟩⟩⟩,⟨⟨⟨Z310,Z3521,(R Z6821 u85 85),Z310⟩,⟨(R (R Z1304 u73 73) u81 81),Z4982,(R (R Z7455 u99 99) u116 116),(R (R Z1304 u73 73) u81 81)⟩,⟨Z1990,Z5407,Z1990,Z1990⟩,⟨(R u113 Z2713 113),Z5998,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z557,Z3739,(R Z6981 u85 85),Z557⟩,⟨(R u32 Z1426 32),(R Z5081 u78 78),(R Z7598 u99 99),(R u32 Z1426 32)⟩,⟨Z2172,Z5501,Z2172,Z2172⟩,⟨Z2942,Z6184,Z2942,Z2942⟩⟩,⟨⟨Z763,(R Z4751 u78 78),Z7125,Z763⟩,⟨(R u32 Z1578 32),(R Z5178 u78 78),(R Z7703 u99 99),(R u32 Z1578 32)⟩,⟨Z2295,Z5658,Z2295,Z2295⟩,⟨(R Z3100 u116 116),(R Z6402 u85 85),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z1095,Z4860,Z7255,Z1095⟩,⟨Z1818,Z5296,Z1818,Z1818⟩,⟨(R u112 Z2429 112),Z5778,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R u119 Z3257 119),(R Z6592 u99 99),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3341,(R Z6672 u116 116),Z158⟩,⟨(R Z1145 u85 85),(R Z4907 u78 78),(R Z7301 u116 116),(R Z1145 u85 85)⟩,⟨Z1873,Z5322,Z1873,Z1873⟩,⟨(R u48 Z2469 48),Z5816,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z366,Z3591,Z6893,Z366⟩,⟨Z1343,Z5015,(R (R Z7506 u85 85) u116 116),Z1343⟩,⟨(R u48 Z2048 48),Z5438,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2775,Z6050,Z2775,Z2775⟩⟩,⟨⟨Z617,Z3831,(R Z7022 u116 116),Z617⟩,⟨Z1481,(R Z5117 u78 78),(R (R Z7634 u85 85) u99 99),Z1481⟩,⟨Z2203,Z5585,Z2203,Z2203⟩,⟨Z2990,Z6268,Z2990,Z2990⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4773,(R Z7158 u116 116),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1631 32),Z5227,(R Z7758 u116 116),(R u32 Z1631 32)⟩,⟨Z2332,Z5697,Z2332,Z2332⟩,⟨Z3144,(R (R Z6460 u85 85) u99 99),Z3144,Z3144⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3433,(R Z6739 u99 99),(R Z193 u66 66)⟩,⟨(R u32 Z1209 32),Z4930,(R Z7363 u99 99),(R u32 Z1209 32)⟩,⟨Z1943,Z5356,Z1943,Z1943⟩,⟨(R u112 Z2487 112),Z5856,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z405,Z3641,(R Z6934 u85 85),Z405⟩,⟨Z1376,Z5046,Z7545,Z1376⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5458,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2823 119),Z6098,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R (R (R Z669 u69 69) u73 73) u78 78),Z3866,Z7063,(R (R (R Z669 u69 69) u73 73) u78 78)⟩,⟨(R Z1514 u85 85),(R Z5138 u78 78),(R (R Z7655 u85 85) u99 99),(R Z1514 u85 85)⟩,⟨(R Z2236 u99 99),Z5612,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3018,(R Z6315 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4803,Z7202,(R (R Z957 u3 3) u17 17)⟩,⟨(R u96 Z1650 96),Z5249,(R Z7796 u99 99),(R u96 Z1650 96)⟩,⟨(R u48 Z2349 48),Z5723,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3177,Z6516,Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z263,Z3467,(R Z6787 u116 116),Z263⟩,⟨(R u96 Z1245 96),Z4956,(R (R Z7425 u85 85) u99 99),(R u96 Z1245 96)⟩,⟨Z1966,Z5384,Z1966,Z1966⟩,⟨(R u51 (R u49 Z2590 49) 51),Z5956,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z519,Z3701,(R Z6965 u116 116),Z519⟩,⟨Z1408,(R Z5067 u78 78),(R Z7579 u99 99),Z1408⟩,⟨Z2156,Z5481,Z2156,Z2156⟩,⟨(R u119 Z2876 119),(R Z6146 u116 116),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z738,Z3885,(R Z7101 u116 116),Z738⟩,⟨(R u96 Z1546 96),(R Z5157 u78 78),(R (R Z7676 u85 85) u116 116),(R u96 Z1546 96)⟩,⟨(R u48 Z2261 48),Z5637,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3052,Z6357,Z3052,Z3052⟩⟩,⟨⟨Z1018,Z4839,(R Z7230 u85 85),Z1018⟩,⟨Z1749,Z5272,Z1749,Z1749⟩,⟨Z2401,Z5749,Z2401,Z2401⟩,⟨Z3211,Z6561,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3533,(R Z6826 u85 85),(R u67 Z333 67)⟩,⟨Z1315,Z4989,(R Z7460 u99 99),Z1315⟩,⟨(R u119 Z2006 119),Z5415,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2734,Z6012,Z2734,Z2734⟩⟩,⟨⟨Z580,Z3759,(R Z6992 u99 99),Z580⟩,⟨(R u96 Z1440 96),(R Z5087 u78 78),(R Z7603 u99 99),(R u96 Z1440 96)⟩,⟨Z2179,Z5506,Z2179,Z2179⟩,⟨Z2962,Z6205,Z2962,Z2962⟩⟩,⟨⟨Z771,(R Z4755 u78 78),Z7134,Z771⟩,⟨(R u32 Z1582 32),(R Z5184 u78 78),(R Z7720 u116 116),(R u32 Z1582 32)⟩,⟨Z2307,Z5666,Z2307,Z2307⟩,⟨Z3105,(R Z6414 u99 99),Z3105,Z3105⟩⟩,⟨⟨Z1105,Z4869,(R (R Z7259 u99 99) u116 116),Z1105⟩,⟨Z1822,Z5304,Z1822,Z1822⟩,⟨(R u112 Z2433 112),Z5785,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6603,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3359,Z6701,(R (R Z163 u2 2) u3 3)⟩,⟨Z1151,(R Z4911 u78 78),Z7325,Z1151⟩,⟨Z1905,Z5335,Z1905,Z1905⟩,⟨(R u112 Z2474 112),Z5834,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z377,Z3614,Z6899,Z377⟩,⟨Z1350,Z5021,Z7519,Z1350⟩,⟨(R u112 Z2064 112),Z5443,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2779,Z6063,Z2779,Z2779⟩⟩,⟨⟨Z622,Z3845,Z7042,Z622⟩,⟨Z1485,(R Z5121 u78 78),(R Z7640 u85 85),Z1485⟩,⟨Z2208,Z5589,Z2208,Z2208⟩,⟨Z2994,Z6284,Z2994,Z2994⟩⟩,⟨⟨Z922,Z4779,Z7164,Z922⟩,⟨(R u32 Z1637 32),Z5234,(R Z7775 u99 99),(R u32 Z1637 32)⟩,⟨Z2337,Z5707,Z2337,Z2337⟩,⟨Z3151,(R (R Z6469 u85 85) u116 116),Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3439,Z6743,(R u5 (R u1 Z201 1) 5)⟩,⟨(R u32 Z1216 32),Z4935,(R Z7402 u99 99),(R u32 Z1216 32)⟩,⟨Z1950,Z5364,Z1950,Z1950⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z5865,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩⟩,⟨⟨Z475,Z3653,Z6941,Z475⟩,⟨Z1385,Z5055,(R Z7555 u116 116),Z1385⟩,⟨Z2115,Z5464,Z2115,Z2115⟩,⟨(R u119 (R Z2834 u115 115) 119),Z6112,(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩⟩,⟨⟨Z678,Z3873,(R Z7070 u85 85),Z678⟩,⟨(R Z1518 u85 85),(R Z5142 u78 78),(R Z7660 u85 85),(R Z1518 u85 85)⟩,⟨(R Z2240 u99 99),Z5618,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3031,Z6324,Z3031,Z3031⟩⟩,⟨⟨(R u67 Z979 67),Z4807,(R Z7209 u116 116),(R u67 Z979 67)⟩,⟨(R u96 Z1654 96),Z5256,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2359 48),Z5727,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3189,Z6532,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z3495,(R Z6806 u85 85),(R (R (R Z295 u66 66) u69 69) u78 78)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4961,Z7443,(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1970,Z5391,Z1970,Z1970⟩,⟨(R u51 Z2636 51),Z5978,(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨(R u67 Z543 67),Z3708,(R Z6972 u85 85),(R u67 Z543 67)⟩,⟨Z1412,(R Z5071 u78 78),(R Z7588 u99 99),Z1412⟩,⟨Z2162,Z5488,Z2162,Z2162⟩,⟨(R u113 Z2927 113),Z6160,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z742,Z4736,(R Z7110 u85 85),Z742⟩,⟨(R u96 Z1558 96),(R Z5163 u78 78),(R Z7685 u85 85),(R u96 Z1558 96)⟩,⟨(R u112 Z2275 112),Z5646,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3073,Z6370,Z3073,Z3073⟩⟩,⟨⟨(R Z1037 u116 116),Z4849,(R Z7239 u99 99),(R Z1037 u116 116)⟩,⟨(R Z1759 u97 97),Z5280,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2405 48),Z5760,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3234,(R Z6570 u99 99),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z3553,(R Z6848 u99 99),(R u67 Z343 67)⟩,⟨Z1328,Z4995,(R Z7477 u116 116),Z1328⟩,⟨(R u119 Z2019 119),Z5420,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z2754,Z6029,Z2754,Z2754⟩⟩,⟨⟨Z590,Z3763,(R Z7002 u99 99),Z590⟩,⟨(R u96 Z1450 96),(R Z5092 u78 78),Z7607,(R u96 Z1450 96)⟩,⟨Z2183,Z5516,Z2183,Z2183⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6212 u116 116),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z775,(R Z4759 u78 78),(R Z7138 u99 99),Z775⟩,⟨(R u96 Z1602 96),(R Z5191 u78 78),(R (R Z7735 u99 99) u116 116),(R u96 Z1602 96)⟩,⟨Z2312,Z5672,Z2312,Z2312⟩,⟨Z3121,(R Z6426 u116 116),Z3121,Z3121⟩⟩,⟨⟨Z1119,Z4883,(R Z7264 u99 99),Z1119⟩,⟨Z1840,Z5308,Z1840,Z1840⟩,⟨(R u112 Z2437 112),Z5796,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6620,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3326,Z6648,(R u67 (R u65 Z116 65) 67)⟩,⟨Z1138,Z4897,(R Z7280 u116 116),Z1138⟩,⟨(R (R Z1865 u99 99) u116 116),Z5314,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u48 Z2460 48),Z5803,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z353,Z3564,(R Z6857 u116 116),Z353⟩,⟨Z1336,Z5003,Z7493,Z1336⟩,⟨(R u48 Z2035 48),Z5431,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2764,Z6036,Z2764,Z2764⟩⟩,⟨⟨Z605,Z3817,(R Z7008 u99 99),Z605⟩,⟨(R u96 Z1458 96),(R Z5097 u78 78),Z7616,(R u96 Z1458 96)⟩,⟨Z2188,Z5543,Z2188,Z2188⟩,⟨Z2982,Z6242,Z2982,Z2982⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z4764 u78 78),(R Z7144 u99 99),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1607 96),Z5209,Z7741,(R u96 Z1607 96)⟩,⟨Z2318,Z5679,Z2318,Z2318⟩,⟨Z3133,Z6440,Z3133,Z3133⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3397,Z6714,(R u67 Z175 67)⟩,⟨(R u119 Z1192 119),(R Z4916 u78 78),(R (R Z7337 u85 85) u116 116),(R u119 Z1192 119)⟩,⟨(R (R Z1922 u69 69) u97 97),Z5345,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u112 Z2479 112),Z5846,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z383,Z3619,Z6910,Z383⟩,⟨Z1356,Z5028,(R Z7532 u99 99),Z1356⟩,⟨(R u112 Z2073 112),Z5448,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2784,(R Z6079 u116 116),Z2784,Z2784⟩⟩,⟨⟨(R u5 Z633 5),Z3858,Z7051,(R u5 Z633 5)⟩,⟨Z1499,(R Z5128 u78 78),(R Z7647 u85 85),Z1499⟩,⟨Z2214,Z5599,Z2214,Z2214⟩,⟨Z2999,(R Z6302 u85 85),Z2999,Z2999⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4785,(R Z7179 u99 99),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1643 96),Z5240,(R Z7781 u99 99),(R u96 Z1643 96)⟩,⟨Z2342,Z5713,Z2342,Z2342⟩,⟨Z3156,(R Z6486 u85 85),Z3156,Z3156⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3456,Z6751,(R u5 (R u1 Z212 1) 5)⟩,⟨(R u96 Z1232 96),Z4943,Z7415,(R u96 Z1232 96)⟩,⟨Z1956,Z5374,Z1956,Z1956⟩,⟨(R u113 Z2557 113),Z5871,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u78 78),Z3672,Z6951,(R (R (R Z506 u66 66) u73 73) u78 78)⟩,⟨Z1398,(R Z5060 u78 78),(R Z7570 u85 85),Z1398⟩,⟨(R (R Z2135 u73 73) u97 97),Z5470,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2840,Z6132,Z2840,Z2840⟩⟩,⟨⟨Z694,Z3878,(R Z7083 u85 85),Z694⟩,⟨(R u32 Z1523 32),(R Z5147 u78 78),(R Z7666 u85 85),(R u32 Z1523 32)⟩,⟨(R u48 Z2248 48),Z5625,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3041,Z6338,Z3041,Z3041⟩⟩,⟨⟨Z999,Z4812,(R Z7218 u99 99),Z999⟩,⟨Z1712,Z5263,Z1712,Z1712⟩,⟨(R u48 Z2364 48),Z5738,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3203,Z6542,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u5 Z304 5),Z3514,(R Z6818 u85 85),(R u5 Z304 5)⟩,⟨Z1287,Z4979,Z7452,Z1287⟩,⟨Z1975,Z5401,Z1975,Z1975⟩,⟨Z2648,Z5990,Z2648,Z2648⟩⟩,⟨⟨Z548,Z3724,(R Z6977 u85 85),Z548⟩,⟨(R u32 Z1420 32),(R Z5078 u78 78),Z7595,(R u32 Z1420 32)⟩,⟨Z2169,Z5497,Z2169,Z2169⟩,⟨(R u113 Z2936 113),Z6175,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z749,Z4745,(R Z7116 u85 85),Z749⟩,⟨(R u32 Z1575 32),(R Z5173 u78 78),(R Z7697 u99 99),(R u32 Z1575 32)⟩,⟨(R u112 Z2286 112),Z5654,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3081,Z6393,Z3081,Z3081⟩⟩,⟨⟨(R u5 Z1045 5),Z4857,(R Z7248 u99 99),(R u5 Z1045 5)⟩,⟨Z1770,Z5289,Z1770,Z1770⟩,⟨(R u48 Z2410 48),Z5773,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨(R u119 Z3254 119),(R (R Z6578 u99 99) u116 116),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3335,(R Z6664 u116 116),(R u67 (R u65 Z128 65) 67)⟩,⟨(R Z1142 u85 85),(R Z4904 u78 78),Z7294,(R Z1142 u85 85)⟩,⟨(R (R Z1869 u99 99) u116 116),Z5319,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u48 Z2464 48),Z5810,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z359,Z3575,(R Z6889 u85 85),Z359⟩,⟨Z1340,Z5011,(R Z7501 u85 85),Z1340⟩,⟨(R u48 Z2044 48),Z5435,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2772,Z6044,Z2772,Z2772⟩⟩,⟨⟨Z613,Z3828,Z7014,Z613⟩,⟨Z1477,(R Z5114 u78 78),(R Z7621 u116 116),Z1477⟩,⟨Z2193,Z5558,Z2193,Z2193⟩,⟨Z2987,(R Z6258 u99 99),Z2987,Z2987⟩⟩,⟨⟨Z883,Z4768,Z7150,Z883⟩,⟨(R u32 Z1628 32),Z5222,Z7752,(R u32 Z1628 32)⟩,⟨Z2328,Z5692,Z2328,Z2328⟩,⟨Z3139,(R Z6454 u85 85),Z3139,Z3139⟩⟩⟩,⟨⟨⟨Z185,Z3420,(R Z6725 u116 116),Z185⟩,⟨Z1201,Z4924,(R Z7353 u99 99),Z1201⟩,⟨Z1931,Z5352,Z1931,Z1931⟩,⟨(R u112 Z2483 112),Z5851,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z401,Z3635,(R Z6923 u99 99),Z401⟩,⟨Z1360,Z5041,(R Z7538 u99 99),Z1360⟩,⟨Z2084,Z5455,Z2084,Z2084⟩,⟨(R u119 Z2816 119),Z6090,(R u119 Z2816 119),(R u119 Z2816 119)⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u78 78),Z3862,(R Z7059 u99 99),(R (R (R Z665 u69 69) u73 73) u78 78)⟩,⟨Z1508,(R Z5133 u78 78),(R (R Z7652 u85 85) u99 99),Z1508⟩,⟨Z2227,Z5607,Z2227,Z2227⟩,⟨(R u51 Z3007 51),Z6310,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z941,Z4798,Z7189,Z941⟩,⟨(R u96 Z1647 96),Z5245,(R (R Z7786 u99 99) u116 116),(R u96 Z1647 96)⟩,⟨Z2346,Z5718,Z2346,Z2346⟩,⟨Z3165,(R Z6500 u99 99),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u5 Z255 5),Z3463,Z6780,(R u5 Z255 5)⟩,⟨(R u96 Z1241 96),Z4951,Z7421,(R u96 Z1241 96)⟩,⟨Z1960,Z5381,Z1960,Z1960⟩,⟨(R u51 (R u49 Z2578 49) 51),Z5895,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩⟩,⟨⟨(R (R Z511 u66 66) u78 78),Z3680,Z6960,(R (R Z511 u66 66) u78 78)⟩,⟨Z1404,(R Z5064 u78 78),(R Z7576 u85 85),Z1404⟩,⟨Z2146,Z5475,Z2146,Z2146⟩,⟨Z2866,Z6138,Z2866,Z2866⟩⟩,⟨⟨Z735,Z3882,(R Z7095 u85 85),Z735⟩,⟨(R u32 Z1533 32),(R Z5152 u78 78),(R Z7671 u85 85),(R u32 Z1533 32)⟩,⟨(R u48 Z2255 48),Z5632,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3049 u115 115),Z6348,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z1015,Z4830,(R Z7227 u85 85),Z1015⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5267,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2385 112),Z5744,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3207,Z6552,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z320,Z3522,(R Z6822 u85 85),Z320⟩,⟨(R (R Z1305 u73 73) u81 81),Z4984,(R Z7456 u99 99),(R (R Z1305 u73 73) u81 81)⟩,⟨Z1992,Z5411,Z1992,Z1992⟩,⟨(R u119 (R u113 Z2718 113) 119),Z6004,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩⟩,⟨⟨(R Z561 u73 73),Z3741,(R Z6983 u99 99),(R Z561 u73 73)⟩,⟨(R u32 Z1430 32),(R Z5082 u78 78),(R (R Z7599 u99 99) u116 116),(R u32 Z1430 32)⟩,⟨Z2176,Z5502,Z2176,Z2176⟩,⟨Z2946,Z6193,Z2946,Z2946⟩⟩,⟨⟨Z764,(R Z4752 u78 78),(R Z7128 u99 99),Z764⟩,⟨(R u32 Z1579 32),(R Z5181 u78 78),(R Z7704 u99 99),(R u32 Z1579 32)⟩,⟨Z2300,Z5662,Z2300,Z2300⟩,⟨Z3101,(R Z6404 u85 85),Z3101,Z3101⟩⟩,⟨⟨Z1099,Z4861,Z7256,Z1099⟩,⟨Z1819,Z5297,Z1819,Z1819⟩,⟨(R u112 Z2430 112),Z5781,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3260,(R Z6594 u99 99),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3351,Z6680,Z159⟩,⟨(R Z1146 u85 85),(R Z4908 u78 78),(R Z7311 u99 99),(R Z1146 u85 85)⟩,⟨(R u5 Z1880 5),Z5326,(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨(R u48 Z2471 48),Z5818,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z372,Z3595,(R Z6895 u116 116),Z372⟩,⟨Z1347,Z5016,Z7512,Z1347⟩,⟨(R u48 Z2050 48),Z5439,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2776,Z6052,Z2776,Z2776⟩⟩,⟨⟨Z618,Z3832,(R Z7024 u116 116),Z618⟩,⟨Z1482,(R Z5118 u78 78),(R Z7635 u85 85),Z1482⟩,⟨Z2204,Z5586,Z2204,Z2204⟩,⟨Z2991,(R Z6272 u116 116),Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4774,(R Z7160 u116 116),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1632 32),Z5230,(R Z7769 u99 99),(R u32 Z1632 32)⟩,⟨Z2334,Z5701,Z2334,Z2334⟩,⟨Z3146,(R Z6462 u85 85),Z3146,Z3146⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3434,Z6740,(R u5 (R u1 Z195 1) 5)⟩,⟨(R u32 Z1210 32),Z4931,(R (R Z7364 u99 99) u116 116),(R u32 Z1210 32)⟩,⟨Z1945,Z5357,Z1945,Z1945⟩,⟨(R u113 Z2507 113),Z5859,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z459,Z3642,Z6935,Z459⟩,⟨Z1380,Z5049,Z7549,Z1380⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5459,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2827 119),Z6106,(R u119 Z2827 119),(R u119 Z2827 119)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3868,Z7065,(R (R Z670 u69 69) u73 73)⟩,⟨Z1515,(R Z5139 u78 78),(R (R Z7657 u85 85) u99 99),Z1515⟩,⟨(R Z2237 u99 99),Z5615,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3026,Z6318,Z3026,Z3026⟩⟩,⟨⟨Z967,Z4804,Z7205,Z967⟩,⟨(R u96 Z1651 96),Z5251,(R Z7803 u116 116),(R u96 Z1651 96)⟩,⟨(R u48 Z2350 48),Z5724,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3181,Z6524,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z267,Z3488,Z6793,Z267⟩,⟨(R u96 Z1247 96),Z4957,(R (R Z7428 u85 85) u116 116),(R u96 Z1247 96)⟩,⟨Z1967,Z5385,Z1967,Z1967⟩,⟨(R u51 (R u49 Z2591 49) 51),Z5963,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z522,Z3703,Z6966,Z522⟩,⟨Z1409,(R Z5068 u78 78),(R Z7582 u116 116),Z1409⟩,⟨Z2157,Z5482,Z2157,Z2157⟩,⟨(R Z2892 u116 116),(R Z6148 u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z739,Z3886,(R Z7107 u85 85),Z739⟩,⟨(R u96 Z1547 96),(R Z5158 u78 78),(R (R Z7677 u85 85) u116 116),(R u96 Z1547 96)⟩,⟨(R u112 Z2269 112),Z5638,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3054,Z6359,Z3054,Z3054⟩⟩,⟨⟨Z1027,Z4840,(R (R Z7232 u85 85) u116 116),Z1027⟩,⟨Z1750,Z5276,Z1750,Z1750⟩,⟨(R u48 Z2402 48),Z5750,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3223,Z6562,Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z334,Z3534,(R Z6827 u85 85),Z334⟩,⟨Z1316,Z4990,(R Z7462 u116 116),Z1316⟩,⟨Z2007,Z5416,Z2007,Z2007⟩,⟨Z2748,Z6020,Z2748,Z2748⟩⟩,⟨⟨Z581,Z3760,(R Z6995 u116 116),Z581⟩,⟨(R u96 Z1444 96),(R Z5089 u78 78),(R Z7604 u99 99),(R u96 Z1444 96)⟩,⟨Z2180,Z5507,Z2180,Z2180⟩,⟨Z2965,Z6207,Z2965,Z2965⟩⟩,⟨⟨Z772,(R Z4756 u78 78),Z7135,Z772⟩,⟨(R u96 Z1599 96),(R Z5185 u78 78),(R Z7721 u116 116),(R u96 Z1599 96)⟩,⟨Z2309,Z5667,Z2309,Z2309⟩,⟨Z3108,(R Z6416 u99 99),Z3108,Z3108⟩⟩,⟨⟨Z1107,Z4871,(R Z7260 u99 99),Z1107⟩,⟨Z1828,Z5305,Z1828,Z1828⟩,⟨(R u112 Z2434 112),Z5787,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6604,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3392,Z6704,(R (R Z165 u2 2) u3 3)⟩,⟨Z1160,(R Z4912 u78 78),(R Z7326 u116 116),Z1160⟩,⟨Z1911,Z5339,Z1911,Z1911⟩,⟨(R u112 Z2475 112),Z5836,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z378,Z3615,Z6902,Z378⟩,⟨Z1351,Z5022,(R Z7522 u99 99),Z1351⟩,⟨(R u112 Z2065 112),Z5444,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2780,(R Z6068 u99 99),Z2780,Z2780⟩⟩,⟨⟨(R u5 Z626 5),Z3847,(R Z7044 u99 99),(R u5 Z626 5)⟩,⟨Z1486,(R Z5122 u78 78),(R (R Z7643 u85 85) u99 99),Z1486⟩,⟨Z2209,Z5591,Z2209,Z2209⟩,⟨Z2995,Z6286,Z2995,Z2995⟩⟩,⟨⟨Z924,Z4780,Z7165,Z924⟩,⟨(R u32 Z1638 32),Z5235,(R (R Z7776 u99 99) u116 116),(R u32 Z1638 32)⟩,⟨Z2338,Z5708,Z2338,Z2338⟩,⟨Z3152,(R (R Z6470 u85 85) u116 116),Z3152,Z3152⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3451,Z6745,(R u5 (R u1 Z205 1) 5)⟩,⟨(R u32 Z1218 32),Z4937,(R Z7411 u85 85),(R u32 Z1218 32)⟩,⟨Z1951,Z5365,Z1951,Z1951⟩,⟨(R u113 Z2553 113),Z5867,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z478,Z3654,Z6945,Z478⟩,⟨Z1388,Z5056,Z7560,Z1388⟩,⟨(R Z2130 u97 97),Z5466,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u119 (R Z2835 u115 115) 119),Z6118,(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩⟩,⟨⟨Z679,Z3874,Z7071,Z679⟩,⟨Z1519,(R Z5143 u78 78),(R (R Z7661 u85 85) u116 116),Z1519⟩,⟨(R Z2241 u99 99),Z5619,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3032,(R Z6326 u116 116),Z3032,Z3032⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4808,Z7212,(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1655 96),Z5257,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2360 48),Z5732,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3191,(R Z6534 u99 99),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3496,Z6808,(R (R Z296 u66 66) u69 69)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4965,(R Z7444 u99 99),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1971,Z5392,Z1971,Z1971⟩,⟨(R u51 Z2637 51),Z5980,(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨Z544,Z3710,(R (R Z6973 u85 85) u99 99),Z544⟩,⟨Z1413,(R Z5072 u78 78),Z7590,Z1413⟩,⟨Z2164,Z5489,Z2164,Z2164⟩,⟨(R u113 Z2928 113),Z6162,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z743,Z4737,(R Z7111 u85 85),Z743⟩,⟨(R u96 Z1560 96),(R Z5164 u78 78),(R Z7686 u85 85),(R u96 Z1560 96)⟩,⟨(R u112 Z2279 112),Z5649,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3074,Z6373,Z3074,Z3074⟩⟩,⟨⟨(R Z1039 u116 116),Z4850,Z7241,(R Z1039 u116 116)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5283,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2406 48),Z5768,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R Z3235 u55 55),(R Z6572 u99 99),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z3555,(R (R Z6850 u99 99) u116 116),(R u67 Z344 67)⟩,⟨Z1329,Z4996,(R Z7489 u85 85),Z1329⟩,⟨(R u119 Z2023 119),Z5422,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6030,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z591,Z3764,(R (R Z7003 u99 99) u116 116),Z591⟩,⟨(R u96 Z1451 96),(R Z5093 u78 78),Z7611,(R u96 Z1451 96)⟩,⟨Z2184,Z5520,Z2184,Z2184⟩,⟨Z2973,Z6221,Z2973,Z2973⟩⟩,⟨⟨Z777,(R Z4760 u78 78),(R (R Z7139 u99 99) u116 116),Z777⟩,⟨(R u96 Z1603 96),(R Z5192 u78 78),(R Z7736 u99 99),(R u96 Z1603 96)⟩,⟨Z2313,Z5673,Z2313,Z2313⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z6428 u116 116),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z1121,Z4887,Z7265,Z1121⟩,⟨Z1843,Z5309,Z1843,Z1843⟩,⟨(R u48 Z2456 48),Z5797,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6632 u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3328,(R Z6654 u116 116),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1139,Z4900,(R Z7281 u116 116),Z1139⟩,⟨(R Z1866 u99 99),Z5315,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u48 Z2461 48),Z5805,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z354,Z3566,Z6885,Z354⟩,⟨Z1337,Z5005,(R Z7495 u116 116),Z1337⟩,⟨(R u48 Z2038 48),Z5432,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2768,Z6038,Z2768,Z2768⟩⟩,⟨⟨Z606,Z3823,Z7009,Z606⟩,⟨Z1466,(R Z5101 u78 78),Z7617,Z1466⟩,⟨Z2189,Z5550,Z2189,Z2189⟩,⟨Z2983,(R Z6246 u85 85),Z2983,Z2983⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z4765 u78 78),Z7145,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1608 96),Z5211,(R Z7742 u116 116),(R u96 Z1608 96)⟩,⟨Z2319,Z5686,Z2319,Z2319⟩,⟨Z3134,Z6446,Z3134,Z3134⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3399,Z6718,(R u67 Z176 67)⟩,⟨(R u119 Z1193 119),(R Z4919 u78 78),(R Z7340 u85 85),(R u119 Z1193 119)⟩,⟨(R (R Z1923 u69 69) u97 97),Z5346,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u112 Z2480 112),Z5848,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z391,Z3620,Z6912,Z391⟩,⟨Z1357,Z5036,(R (R Z7533 u99 99) u116 116),Z1357⟩,⟨(R u112 Z2074 112),Z5449,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2785,(R Z6080 u116 116),Z2785,Z2785⟩⟩,⟨⟨Z634,Z3859,Z7053,Z634⟩,⟨Z1502,(R Z5129 u78 78),(R Z7649 u85 85),Z1502⟩,⟨Z2218,Z5600,Z2218,Z2218⟩,⟨(R u51 Z3004 51),(R Z6304 u85 85),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4790,Z7181,(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1644 96),Z5241,(R (R Z7782 u99 99) u116 116),(R u96 Z1644 96)⟩,⟨Z2343,Z5715,Z2343,Z2343⟩,⟨Z3157,(R Z6488 u85 85),Z3157,Z3157⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z213 1) 5),Z3458,Z6753,(R u5 (R u1 Z213 1) 5)⟩,⟨(R u96 Z1235 96),Z4944,Z7416,(R u96 Z1235 96)⟩,⟨Z1957,Z5375,Z1957,Z1957⟩,⟨(R u113 Z2558 113),Z5872,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u78 78),Z3675,(R Z6953 u116 116),(R (R (R Z507 u66 66) u73 73) u78 78)⟩,⟨Z1399,(R Z5061 u78 78),(R Z7571 u85 85),Z1399⟩,⟨Z2136,Z5472,Z2136,Z2136⟩,⟨(R Z2861 u55 55),(R Z6133 u99 99),(R Z2861 u55 55),(R Z2861 u55 55)⟩⟩,⟨⟨Z695,Z3879,(R Z7086 u99 99),Z695⟩,⟨(R u32 Z1530 32),(R Z5148 u78 78),(R (R Z7667 u85 85) u116 116),(R u32 Z1530 32)⟩,⟨(R u48 Z2249 48),Z5626,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3044,Z6340,Z3044,Z3044⟩⟩,⟨⟨Z1002,Z4816,Z7220,Z1002⟩,⟨Z1723,Z5264,Z1723,Z1723⟩,⟨(R u112 Z2375 112),Z5741,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3204,Z6543,Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z308,Z3515,(R Z6819 u85 85),Z308⟩,⟨(R (R Z1301 u73 73) u81 81),Z4980,(R Z7453 u99 99),(R (R Z1301 u73 73) u81 81)⟩,⟨Z1976,Z5402,Z1976,Z1976⟩,⟨(R u119 (R u113 Z2708 113) 119),Z5992,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨(R u67 Z555 67),Z3733,(R Z6979 u85 85),(R u67 Z555 67)⟩,⟨(R u32 Z1424 32),(R Z5079 u78 78),Z7596,(R u32 Z1424 32)⟩,⟨Z2170,Z5498,Z2170,Z2170⟩,⟨(R u113 Z2937 113),Z6176,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z761,Z4749,(R Z7119 u99 99),Z761⟩,⟨(R u32 Z1576 32),(R Z5176 u78 78),(R Z7698 u99 99),(R u32 Z1576 32)⟩,⟨(R u112 Z2287 112),Z5656,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3082,Z6396,Z3082,Z3082⟩⟩,⟨⟨(R u5 Z1050 5),Z4858,Z7250,(R u5 Z1050 5)⟩,⟨(R u51 Z1773 51),Z5292,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2411 48),Z5774,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u119 Z3255 119),(R (R Z6580 u99 99) u116 116),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u67 Z139 67) u99 99),Z3337,(R Z6668 u116 116),(R (R u67 Z139 67) u99 99)⟩,⟨(R Z1143 u85 85),(R Z4905 u78 78),(R Z7295 u85 85),(R Z1143 u85 85)⟩,⟨(R Z1870 u116 116),Z5320,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u48 Z2465 48),Z5813,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z360,Z3579,Z6891,Z360⟩,⟨Z1341,Z5012,(R (R Z7503 u85 85) u99 99),Z1341⟩,⟨(R u48 Z2045 48),Z5436,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2773,Z6045,Z2773,Z2773⟩⟩,⟨⟨Z614,Z3829,(R Z7016 u116 116),Z614⟩,⟨Z1479,(R Z5115 u78 78),(R Z7622 u116 116),Z1479⟩,⟨Z2201,Z5571,Z2201,Z2201⟩,⟨Z2988,(R Z6260 u99 99),Z2988,Z2988⟩⟩,⟨⟨Z894,Z4770,(R Z7152 u116 116),Z894⟩,⟨(R u32 Z1629 32),Z5224,Z7753,(R u32 Z1629 32)⟩,⟨Z2330,Z5693,Z2330,Z2330⟩,⟨Z3141,(R (R Z6457 u85 85) u99 99),Z3141,Z3141⟩⟩⟩,⟨⟨⟨Z186,Z3424,Z6726,Z186⟩,⟨(R u32 Z1203 32),Z4926,(R Z7356 u116 116),(R u32 Z1203 32)⟩,⟨Z1934,Z5353,Z1934,Z1934⟩,⟨(R u112 Z2484 112),Z5852,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z403,Z3637,(R Z6926 u116 116),Z403⟩,⟨Z1374,Z5042,Z7539,Z1374⟩,⟨(R (R Z2105 u9 9) u33 33),Z5456,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u119 Z2821 119),Z6092,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u78 78),Z3863,Z7060,(R (R (R Z666 u69 69) u73 73) u78 78)⟩,⟨Z1511,(R Z5136 u78 78),(R (R Z7653 u85 85) u99 99),Z1511⟩,⟨Z2228,Z5610,Z2228,Z2228⟩,⟨(R u51 Z3008 51),Z6312,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R u51 Z943 51),Z4800,(R Z7193 u99 99),(R u51 Z943 51)⟩,⟨(R u96 Z1648 96),Z5247,(R Z7789 u99 99),(R u96 Z1648 96)⟩,⟨Z2347,Z5719,Z2347,Z2347⟩,⟨Z3167,Z6502,Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z261,Z3464,Z6783,Z261⟩,⟨(R u96 Z1242 96),Z4953,Z7422,(R u96 Z1242 96)⟩,⟨Z1962,Z5382,Z1962,Z1962⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z5930 u116 116),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨Z512,Z3697,(R Z6962 u99 99),Z512⟩,⟨Z1406,(R Z5065 u78 78),(R Z7577 u85 85),Z1406⟩,⟨Z2154,Z5476,Z2154,Z2154⟩,⟨(R u119 Z2869 119),Z6142,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z736,Z3883,Z7097,Z736⟩,⟨(R u32 Z1534 32),(R Z5155 u78 78),(R (R Z7673 u85 85) u116 116),(R u32 Z1534 32)⟩,⟨(R u48 Z2259 48),Z5633,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3050 u115 115),Z6350,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z1016,Z4833,(R Z7228 u85 85),Z1016⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5269,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2386 112),Z5745,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3208,Z6557,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3528,(R (R Z6823 u85 85) u116 116),(R u67 Z331 67)⟩,⟨(R (R Z1306 u73 73) u81 81),Z4985,(R Z7458 u99 99),(R (R Z1306 u73 73) u81 81)⟩,⟨Z1999,Z5413,Z1999,Z1999⟩,⟨(R u119 (R u113 Z2719 113) 119),(R Z6006 u116 116),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z565,Z3756,(R Z6986 u116 116),Z565⟩,⟨(R u32 Z1431 32),(R Z5083 u78 78),(R Z7600 u99 99),(R u32 Z1431 32)⟩,⟨Z2177,Z5503,Z2177,Z2177⟩,⟨Z2958,Z6195,Z2958,Z2958⟩⟩,⟨⟨Z765,(R Z4753 u78 78),(R Z7131 u116 116),Z765⟩,⟨(R u32 Z1580 32),(R Z5182 u78 78),(R Z7706 u116 116),(R u32 Z1580 32)⟩,⟨Z2301,Z5663,Z2301,Z2301⟩,⟨(R Z3103 u116 116),Z6410,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z1101,Z4866,(R Z7257 u99 99),Z1101⟩,⟨Z1820,Z5298,Z1820,Z1820⟩,⟨(R u112 Z2431 112),Z5782,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3264,(R Z6596 u99 99),Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3352,Z6684,Z160⟩,⟨Z1147,(R Z4909 u78 78),(R Z7320 u85 85),Z1147⟩,⟨Z1899,Z5330,Z1899,Z1899⟩,⟨(R u112 Z2472 112),Z5822,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z374,Z3596,Z6896,Z374⟩,⟨Z1348,Z5019,(R Z7513 u99 99),Z1348⟩,⟨(R u112 Z2058 112),Z5440,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2777,(R Z6054 u85 85),Z2777,Z2777⟩⟩,⟨⟨(R u5 Z620 5),Z3842,(R Z7025 u116 116),(R u5 Z620 5)⟩,⟨Z1483,(R Z5119 u78 78),(R (R Z7637 u85 85) u116 116),Z1483⟩,⟨Z2205,Z5587,Z2205,Z2205⟩,⟨Z2992,Z6274,Z2992,Z2992⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4776,(R Z7161 u116 116),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u32 Z1633 32),Z5231,(R (R Z7770 u99 99) u116 116),(R u32 Z1633 32)⟩,⟨Z2335,Z5704,Z2335,Z2335⟩,⟨Z3147,(R Z6466 u85 85),Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3436,Z6741,(R u5 (R u1 Z199 1) 5)⟩,⟨(R u32 Z1212 32),Z4932,(R Z7367 u99 99),(R u32 Z1212 32)⟩,⟨Z1946,Z5362,Z1946,Z1946⟩,⟨(R u113 Z2508 113),Z5861,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z471,Z3644,(R Z6937 u99 99),Z471⟩,⟨Z1382,Z5050,Z7550,Z1382⟩,⟨Z2110,Z5460,Z2110,Z2110⟩,⟨(R u119 Z2828 119),Z6108,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨Z676,Z3869,Z7066,Z676⟩,⟨(R Z1516 u85 85),(R Z5140 u78 78),(R (R Z7658 u85 85) u99 99),(R Z1516 u85 85)⟩,⟨Z2238,Z5616,Z2238,Z2238⟩,⟨Z3028,Z6319,Z3028,Z3028⟩⟩,⟨⟨(R u67 Z968 67),Z4805,(R Z7206 u99 99),(R u67 Z968 67)⟩,⟨(R u96 Z1652 96),Z5253,(R Z7806 u116 116),(R u96 Z1652 96)⟩,⟨(R u48 Z2351 48),Z5725,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3182,Z6525,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z289,Z3491,Z6795,Z289⟩,⟨Z1254,Z4959,(R Z7432 u85 85),Z1254⟩,⟨Z1968,Z5389,Z1968,Z1968⟩,⟨(R u51 Z2633 51),Z5964,(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨Z531,Z3704,Z6969,Z531⟩,⟨Z1410,(R Z5069 u78 78),Z7583,Z1410⟩,⟨Z2158,Z5483,Z2158,Z2158⟩,⟨(R u113 Z2921 113),Z6152,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z740,(R Z4733 u78 78),(R Z7108 u85 85),Z740⟩,⟨(R u96 Z1549 96),(R Z5159 u78 78),(R Z7679 u85 85),(R u96 Z1549 96)⟩,⟨(R u112 Z2273 112),Z5641,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3055,(R Z6365 u99 99),Z3055,Z3055⟩⟩,⟨⟨Z1029,Z4843,(R Z7235 u85 85),Z1029⟩,⟨Z1752,Z5278,Z1752,Z1752⟩,⟨(R u48 Z2403 48),Z5751,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R Z3232 u55 55),Z6564,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩⟩,⟨⟨⟨Z335,Z3536,(R Z6828 u85 85),Z335⟩,⟨Z1317,Z4991,(R Z7468 u116 116),Z1317⟩,⟨(R u119 Z2017 119),Z5417,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2749,Z6022,Z2749,Z2749⟩⟩,⟨⟨Z587,Z3761,Z6996,Z587⟩,⟨(R u96 Z1445 96),(R Z5090 u78 78),Z7605,(R u96 Z1445 96)⟩,⟨Z2181,Z5508,Z2181,Z2181⟩,⟨(R (R Z2967 u50 50) u57 57),Z6208,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z773,(R Z4757 u78 78),Z7136,Z773⟩,⟨(R u96 Z1600 96),(R Z5186 u78 78),(R Z7733 u99 99),(R u96 Z1600 96)⟩,⟨Z2310,Z5670,Z2310,Z2310⟩,⟨Z3109,Z6418,Z3109,Z3109⟩⟩,⟨⟨Z1114,Z4875,(R Z7262 u99 99),Z1114⟩,⟨Z1834,Z5306,Z1834,Z1834⟩,⟨(R u112 Z2435 112),Z5788,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6606 u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z172 67),Z3393,Z6708,(R u67 Z172 67)⟩,⟨(R Z1173 u55 55),(R Z4913 u78 78),Z7330,(R Z1173 u55 55)⟩,⟨(R Z1918 u97 97),Z5340,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u112 Z2476 112),Z5837,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z379,Z3616,Z6907,Z379⟩,⟨Z1353,Z5023,Z7524,Z1353⟩,⟨(R u112 Z2067 112),Z5445,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2781,Z6076,Z2781,Z2781⟩⟩,⟨⟨(R u5 Z627 5),Z3848,Z7045,(R u5 Z627 5)⟩,⟨Z1489,(R Z5125 u78 78),(R Z7644 u85 85),Z1489⟩,⟨Z2210,Z5592,Z2210,Z2210⟩,⟨Z2996,Z6288,Z2996,Z2996⟩⟩,⟨⟨Z927,Z4781,Z7170,Z927⟩,⟨(R u32 Z1639 32),Z5236,(R Z7777 u99 99),(R u32 Z1639 32)⟩,⟨Z2339,Z5710,Z2339,Z2339⟩,⟨Z3153,(R (R Z6472 u85 85) u116 116),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z206 1) 5),Z3452,Z6746,(R u5 (R u1 Z206 1) 5)⟩,⟨(R u32 Z1219 32),Z4938,Z7412,(R u32 Z1219 32)⟩,⟨Z1953,Z5367,Z1953,Z1953⟩,⟨(R u113 Z2554 113),Z5868,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3656,Z6946,(R (R Z483 u2 2) u9 9)⟩,⟨Z1390,(R Z5057 u78 78),(R Z7567 u85 85),Z1390⟩,⟨(R (R Z2131 u73 73) u97 97),Z5467,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R Z6122 u85 85),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩⟩,⟨⟨Z680,Z3875,(R Z7073 u99 99),Z680⟩,⟨(R u32 Z1520 32),(R Z5144 u78 78),(R Z7662 u85 85),(R u32 Z1520 32)⟩,⟨Z2242,Z5620,Z2242,Z2242⟩,⟨Z3035,(R Z6328 u116 116),Z3035,Z3035⟩⟩,⟨⟨Z989,Z4809,Z7214,Z989⟩,⟨(R u96 Z1656 96),Z5260,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2361 48),Z5733,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3193,(R Z6536 u99 99),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z3500,(R Z6809 u99 99),(R (R (R Z298 u66 66) u69 69) u78 78)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4969,Z7445,(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z1972,Z5396,Z1972,Z1972⟩,⟨Z2645,(R Z5983 u85 85),Z2645,Z2645⟩⟩,⟨⟨Z545,Z3715,(R Z6974 u85 85),Z545⟩,⟨(R u32 Z1414 32),(R Z5073 u78 78),(R Z7591 u116 116),(R u32 Z1414 32)⟩,⟨Z2165,Z5493,Z2165,Z2165⟩,⟨(R u113 Z2930 113),Z6164,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z746,Z4742,(R (R Z7112 u85 85) u116 116),Z746⟩,⟨Z1572,(R Z5167 u78 78),(R Z7688 u99 99),Z1572⟩,⟨(R u112 Z2280 112),Z5651,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3075,(R Z6378 u116 116),Z3075,Z3075⟩⟩,⟨⟨(R Z1040 u116 116),Z4851,(R Z7242 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5284,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2407 48),Z5770,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R Z3236 u55 55),(R Z6574 u99 99),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z3559,(R Z6851 u99 99),(R u67 Z345 67)⟩,⟨Z1330,Z4997,Z7490,Z1330⟩,⟨(R Z2025 u99 99),Z5423,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6032,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z593,Z3810,(R Z7004 u99 99),Z593⟩,⟨(R u96 Z1452 96),(R Z5094 u78 78),(R Z7612 u116 116),(R u96 Z1452 96)⟩,⟨Z2185,Z5531,Z2185,Z2185⟩,⟨Z2975,Z6224,Z2975,Z2975⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z4761 u78 78),(R Z7140 u99 99),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1604 96),Z5203,(R Z7738 u99 99),(R u96 Z1604 96)⟩,⟨Z2314,Z5674,Z2314,Z2314⟩,⟨(R (R Z3130 u53 53) u57 57),Z6430,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z1133,Z4888,(R Z7272 u116 116),Z1133⟩,⟨Z1844,Z5310,Z1844,Z1844⟩,⟨(R u48 Z2457 48),Z5800,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6636,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3331,(R Z6656 u116 116),(R u67 (R u65 Z125 65) 67)⟩,⟨Z1140,Z4902,(R Z7282 u116 116),Z1140⟩,⟨(R (R Z1867 u99 99) u116 116),Z5316,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u48 Z2462 48),Z5806,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z356,Z3569,Z6886,Z356⟩,⟨Z1338,Z5006,Z7496,Z1338⟩,⟨(R u48 Z2039 48),Z5433,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2770,Z6040,Z2770,Z2770⟩⟩,⟨⟨Z607,Z3826,(R Z7010 u116 116),Z607⟩,⟨Z1471,(R Z5104 u78 78),(R Z7618 u116 116),Z1471⟩,⟨Z2191,Z5552,Z2191,Z2191⟩,⟨Z2984,(R Z6248 u85 85),Z2984,Z2984⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z4766 u78 78),(R Z7146 u116 116),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1624,Z5214,Z7747,Z1624⟩,⟨Z2326,Z5687,Z2326,Z2326⟩,⟨Z3137,(R Z6450 u85 85),Z3137,Z3137⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3412,(R Z6719 u85 85),(R u67 Z177 67)⟩,⟨(R u119 Z1194 119),(R Z4920 u78 78),(R Z7341 u85 85),(R u119 Z1194 119)⟩,⟨Z1924,Z5347,Z1924,Z1924⟩,⟨(R u112 Z2481 112),Z5849,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z392,Z3632,Z6916,Z392⟩,⟨Z1358,Z5037,(R Z7534 u99 99),Z1358⟩,⟨(R u112 Z2076 112),Z5453,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2786,Z6081,Z2786,Z2786⟩⟩,⟨⟨(R u5 Z638 5),Z3860,(R Z7056 u85 85),(R u5 Z638 5)⟩,⟨Z1504,(R Z5131 u78 78),(R Z7650 u85 85),Z1504⟩,⟨Z2219,Z5602,Z2219,Z2219⟩,⟨Z3005,Z6306,Z3005,Z3005⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4791,(R Z7182 u116 116),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1645 96),Z5242,(R (R Z7784 u99 99) u116 116),(R u96 Z1645 96)⟩,⟨Z2344,Z5716,Z2344,Z2344⟩,⟨Z3158,(R Z6490 u85 85),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z247,Z3460,Z6761,Z247⟩,⟨(R u96 Z1236 96),Z4945,(R Z7417 u116 116),(R u96 Z1236 96)⟩,⟨Z1958,Z5376,Z1958,Z1958⟩,⟨(R Z2574 u116 116),Z5879,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z3677,Z6954,(R (R Z509 u66 66) u73 73)⟩,⟨Z1401,(R Z5062 u78 78),(R (R Z7572 u85 85) u116 116),Z1401⟩,⟨Z2144,Z5473,Z2144,Z2144⟩,⟨(R Z2864 u55 55),(R Z6134 u99 99),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z697,Z3880,(R Z7089 u116 116),Z697⟩,⟨(R u32 Z1531 32),(R Z5150 u78 78),(R Z7668 u85 85),(R u32 Z1531 32)⟩,⟨(R u48 Z2253 48),Z5627,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3046 u115 115),Z6342,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z1005,Z4828,(R Z7221 u116 116),Z1005⟩,⟨(R (R Z1733 u33 33) u50 50),Z5265,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2376 112),Z5742,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3205,Z6544,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z309,Z3517,(R (R Z6820 u85 85) u99 99),Z309⟩,⟨(R Z1302 u81 81),Z4981,(R Z7454 u99 99),(R Z1302 u81 81)⟩,⟨Z1977,Z5403,Z1977,Z1977⟩,⟨(R u113 Z2712 113),(R Z5996 u99 99),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u67 Z556 67),Z3735,(R Z6980 u85 85),(R u67 Z556 67)⟩,⟨(R u32 Z1425 32),(R Z5080 u78 78),(R Z7597 u99 99),(R u32 Z1425 32)⟩,⟨Z2171,Z5499,Z2171,Z2171⟩,⟨(R u113 Z2939 113),Z6182,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z762,Z4750,(R Z7122 u116 116),Z762⟩,⟨(R u32 Z1577 32),(R Z5177 u78 78),(R (R Z7699 u99 99) u116 116),(R u32 Z1577 32)⟩,⟨Z2292,Z5657,Z2292,Z2292⟩,⟨(R Z3099 u116 116),(R Z6401 u85 85),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z4859,Z7254,(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5293,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2428 112),Z5777,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3256,(R Z6584 u99 99),Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3339,(R Z6670 u116 116),Z141⟩,⟨(R Z1144 u85 85),(R Z4906 u78 78),(R Z7298 u99 99),(R Z1144 u85 85)⟩,⟨Z1871,Z5321,Z1871,Z1871⟩,⟨(R u48 Z2467 48),Z5815,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z365,Z3589,(R Z6892 u99 99),Z365⟩,⟨Z1342,Z5014,(R Z7504 u85 85),Z1342⟩,⟨(R u48 Z2047 48),Z5437,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2774,Z6046,Z2774,Z2774⟩⟩,⟨⟨Z616,Z3830,Z7017,Z616⟩,⟨Z1480,(R Z5116 u78 78),(R Z7633 u85 85),Z1480⟩,⟨Z2202,Z5583,Z2202,Z2202⟩,⟨Z2989,Z6262,Z2989,Z2989⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4771,Z7155,(R (R Z904 u2 2) u17 17)⟩,⟨(R u32 Z1630 32),Z5225,(R Z7757 u116 116),(R u32 Z1630 32)⟩,⟨Z2331,Z5695,Z2331,Z2331⟩,⟨Z3143,(R (R Z6458 u85 85) u99 99),Z3143,Z3143⟩⟩⟩,⟨⟨⟨Z187,Z3432,(R Z6736 u85 85),Z187⟩,⟨(R u32 Z1206 32),Z4929,(R Z7362 u99 99),(R u32 Z1206 32)⟩,⟨Z1937,Z5354,Z1937,Z1937⟩,⟨(R u112 Z2485 112),Z5855,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z404,Z3639,Z6933,Z404⟩,⟨Z1375,Z5045,(R Z7540 u116 116),Z1375⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5457,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u119 Z2822 119),Z6096,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z3864,(R Z7062 u116 116),(R (R Z668 u69 69) u78 78)⟩,⟨(R Z1513 u85 85),(R Z5137 u78 78),(R (R (R Z7654 u85 85) u99 99) u116 116),(R Z1513 u85 85)⟩,⟨Z2231,Z5611,Z2231,Z2231⟩,⟨Z3009,(R Z6314 u99 99),Z3009,Z3009⟩⟩,⟨⟨(R u51 Z945 51),Z4802,Z7200,(R u51 Z945 51)⟩,⟨(R u96 Z1649 96),Z5248,(R Z7794 u99 99),(R u96 Z1649 96)⟩,⟨Z2348,Z5720,Z2348,Z2348⟩,⟨Z3176,(R Z6512 u116 116),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z262,Z3465,(R Z6784 u99 99),Z262⟩,⟨(R u96 Z1244 96),Z4954,(R Z7423 u85 85),(R u96 Z1244 96)⟩,⟨Z1963,Z5383,Z1963,Z1963⟩,⟨(R u51 (R u49 Z2589 49) 51),Z5954,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z518,Z3699,Z6963,Z518⟩,⟨Z1407,(R Z5066 u78 78),Z7578,Z1407⟩,⟨Z2155,Z5480,Z2155,Z2155⟩,⟨(R u119 Z2870 119),Z6144,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z737,Z3884,(R Z7098 u99 99),Z737⟩,⟨(R u32 Z1535 32),(R Z5156 u78 78),(R (R Z7675 u85 85) u116 116),(R u32 Z1535 32)⟩,⟨(R u48 Z2260 48),Z5636,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3051 u115 115),(R Z6353 u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z1017,Z4837,(R (R Z7229 u85 85) u99 99),Z1017⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5271,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2388 112),Z5746,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3210,Z6560,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3531,(R Z6824 u85 85),(R u67 Z332 67)⟩,⟨Z1307,Z4986,(R Z7459 u99 99),Z1307⟩,⟨(R Z2001 u55 55),Z5414,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u113 Z2724 113),(R Z6008 u116 116),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z567,Z3758,Z6991,Z567⟩,⟨(R u32 Z1432 32),(R Z5086 u78 78),(R Z7602 u99 99),(R u32 Z1432 32)⟩,⟨Z2178,Z5505,Z2178,Z2178⟩,⟨Z2959,(R Z6200 u99 99),Z2959,Z2959⟩⟩,⟨⟨Z766,(R Z4754 u78 78),Z7132,Z766⟩,⟨(R u32 Z1581 32),(R Z5183 u78 78),Z7716,(R u32 Z1581 32)⟩,⟨Z2305,Z5665,Z2305,Z2305⟩,⟨(R Z3104 u116 116),(R Z6413 u99 99),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z1102,Z4867,(R Z7258 u99 99),Z1102⟩,⟨Z1821,Z5303,Z1821,Z1821⟩,⟨(R u112 Z2432 112),Z5784,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6600 u99 99),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3357,Z6686,Z161⟩,⟨Z1148,(R Z4910 u78 78),(R Z7323 u99 99),Z1148⟩,⟨Z1900,Z5331,Z1900,Z1900⟩,⟨(R u112 Z2473 112),Z5831,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z375,Z3613,Z6898,Z375⟩,⟨Z1349,Z5020,Z7515,Z1349⟩,⟨(R u112 Z2061 112),Z5442,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2778,Z6062,Z2778,Z2778⟩⟩,⟨⟨Z621,Z3843,Z7030,Z621⟩,⟨Z1484,(R Z5120 u78 78),(R Z7638 u85 85),Z1484⟩,⟨Z2206,Z5588,Z2206,Z2206⟩,⟨Z2993,Z6276,Z2993,Z2993⟩⟩,⟨⟨Z920,Z4778,(R Z7162 u116 116),Z920⟩,⟨(R u32 Z1636 32),Z5232,(R Z7774 u99 99),(R u32 Z1636 32)⟩,⟨Z2336,Z5706,Z2336,Z2336⟩,⟨Z3150,(R Z6468 u85 85),Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z200 1) 5),Z3437,(R Z6742 u116 116),(R u5 (R u1 Z200 1) 5)⟩,⟨(R u32 Z1215 32),Z4933,(R Z7368 u99 99),(R u32 Z1215 32)⟩,⟨Z1948,Z5363,Z1948,Z1948⟩,⟨(R u113 Z2515 113),Z5862,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z472,Z3652,(R Z6940 u116 116),Z472⟩,⟨Z1383,Z5053,Z7551,Z1383⟩,⟨Z2112,Z5463,Z2112,Z2112⟩,⟨(R u119 Z2833 119),Z6110,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z677,Z3870,Z7067,Z677⟩,⟨(R Z1517 u85 85),(R Z5141 u78 78),(R (R Z7659 u85 85) u99 99),(R Z1517 u85 85)⟩,⟨(R Z2239 u99 99),Z5617,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3029,Z6322,Z3029,Z3029⟩⟩,⟨⟨(R u67 Z970 67),Z4806,Z7208,(R u67 Z970 67)⟩,⟨(R u96 Z1653 96),Z5254,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2352 48),Z5726,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3184,Z6530,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u78 78),Z3493,Z6803,(R (R (R Z294 u66 66) u69 69) u78 78)⟩,⟨Z1255,Z4960,(R Z7435 u99 99),Z1255⟩,⟨Z1969,Z5390,Z1969,Z1969⟩,⟨(R u51 Z2634 51),Z5970,(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3706,(R Z6971 u85 85),(R (R Z536 u3 3) u9 9)⟩,⟨Z1411,(R Z5070 u78 78),Z7586,Z1411⟩,⟨Z2159,Z5487,Z2159,Z2159⟩,⟨(R u113 Z2924 113),Z6158,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z741,Z4734,(R (R Z7109 u85 85) u99 99),Z741⟩,⟨(R u96 Z1556 96),(R Z5160 u78 78),(R Z7680 u85 85),(R u96 Z1556 96)⟩,⟨(R u112 Z2274 112),Z5642,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3056,(R Z6368 u99 99),Z3056,Z3056⟩⟩,⟨⟨Z1036,Z4848,Z7238,Z1036⟩,⟨Z1755,Z5279,Z1755,Z1755⟩,⟨(R u48 Z2404 48),Z5759,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨(R Z3233 u55 55),Z6565,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨Z336,Z3543,Z6836,Z336⟩,⟨Z1327,Z4993,(R Z7476 u116 116),Z1327⟩,⟨Z2018,Z5418,Z2018,Z2018⟩,⟨Z2750,Z6024,Z2750,Z2750⟩⟩,⟨⟨Z588,Z3762,(R Z7001 u99 99),Z588⟩,⟨(R u96 Z1446 96),(R Z5091 u78 78),(R Z7606 u116 116),(R u96 Z1446 96)⟩,⟨Z2182,Z5512,Z2182,Z2182⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6210 u116 116),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z774,(R Z4758 u78 78),(R Z7137 u99 99),Z774⟩,⟨(R u96 Z1601 96),(R Z5189 u78 78),(R Z7734 u99 99),(R u96 Z1601 96)⟩,⟨Z2311,Z5671,Z2311,Z2311⟩,⟨Z3115,Z6422,Z3115,Z3115⟩⟩,⟨⟨Z1116,Z4878,(R Z7263 u99 99),Z1116⟩,⟨Z1839,Z5307,Z1839,Z1839⟩,⟨(R u112 Z2436 112),Z5795,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6608 u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 Z173 67),Z3394,Z6712,(R u67 Z173 67)⟩,⟨(R u119 Z1181 119),(R Z4914 u78 78),(R (R Z7334 u85 85) u99 99),(R u119 Z1181 119)⟩,⟨(R (R Z1919 u69 69) u97 97),Z5342,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u112 Z2477 112),Z5841,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z380,Z3617,(R Z6908 u99 99),Z380⟩,⟨Z1354,Z5024,Z7528,Z1354⟩,⟨(R u112 Z2070 112),Z5446,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2782,(R Z6077 u116 116),Z2782,Z2782⟩⟩,⟨⟨Z628,Z3849,(R Z7047 u116 116),Z628⟩,⟨Z1490,(R Z5126 u78 78),(R Z7645 u85 85),Z1490⟩,⟨Z2211,Z5597,Z2211,Z2211⟩,⟨Z2997,Z6290,Z2997,Z2997⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4782,Z7171,(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1640 32),Z5238,(R Z7779 u99 99),(R u32 Z1640 32)⟩,⟨Z2340,Z5711,Z2340,Z2340⟩,⟨Z3154,(R Z6476 u85 85),Z3154,Z3154⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3454,Z6747,(R u5 (R u1 Z207 1) 5)⟩,⟨(R u32 Z1221 32),Z4939,Z7413,(R u32 Z1221 32)⟩,⟨Z1954,Z5368,Z1954,Z1954⟩,⟨(R u113 Z2555 113),Z5869,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z3658,Z6949,(R (R Z484 u2 2) u9 9)⟩,⟨Z1395,(R Z5058 u78 78),(R Z7568 u85 85),Z1395⟩,⟨(R (R Z2133 u73 73) u97 97),Z5468,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z6124 u85 85),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z692,Z3876,(R Z7076 u116 116),Z692⟩,⟨(R u32 Z1521 32),(R Z5145 u78 78),(R Z7664 u85 85),(R u32 Z1521 32)⟩,⟨(R u48 Z2243 48),Z5623,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3037,Z6330,Z3037,Z3037⟩⟩,⟨⟨Z992,Z4810,(R Z7215 u85 85),Z992⟩,⟨(R u96 Z1657 96),Z5261,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2362 48),Z5736,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3194,Z6538,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u78 78),Z3510,(R Z6812 u116 116),(R (R Z299 u66 66) u78 78)⟩,⟨Z1281,Z4970,Z7446,Z1281⟩,⟨Z1973,Z5397,Z1973,Z1973⟩,⟨Z2646,(R Z5984 u85 85),Z2646,Z2646⟩⟩,⟨⟨(R u67 Z546 67),Z3716,(R Z6975 u85 85),(R u67 Z546 67)⟩,⟨(R u32 Z1418 32),(R Z5074 u78 78),Z7592,(R u32 Z1418 32)⟩,⟨Z2166,Z5494,Z2166,Z2166⟩,⟨(R u113 Z2933 113),Z6168,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z747,Z4743,(R Z7113 u85 85),Z747⟩,⟨(R u32 Z1573 32),(R Z5171 u78 78),Z7690,(R u32 Z1573 32)⟩,⟨(R u112 Z2281 112),Z5652,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3077,(R Z6380 u116 116),Z3077,Z3077⟩⟩,⟨⟨(R Z1041 u116 116),Z4853,Z7245,(R Z1041 u116 116)⟩,⟨(R (R Z1762 u66 66) u97 97),Z5287,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u48 Z2408 48),Z5771,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R u119 Z3248 119),(R Z6576 u99 99),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨Z346,Z3560,(R Z6853 u99 99),Z346⟩,⟨Z1333,Z5001,Z7491,Z1333⟩,⟨Z2030,Z5424,Z2030,Z2030⟩,⟨(R (R Z2759 u50 50) u53 53),Z6034,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z594,Z3813,(R Z7006 u99 99),Z594⟩,⟨(R u96 Z1456 96),(R Z5095 u78 78),Z7613,(R u96 Z1456 96)⟩,⟨Z2186,Z5535,Z2186,Z2186⟩,⟨Z2978,Z6234,Z2978,Z2978⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z4762 u78 78),(R Z7142 u99 99),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1605 96),Z5207,(R Z7739 u99 99),(R u96 Z1605 96)⟩,⟨Z2315,Z5675,Z2315,Z2315⟩,⟨(R (R Z3131 u53 53) u57 57),Z6432,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z1134,Z4889,Z7275,Z1134⟩,⟨Z1857,Z5311,Z1857,Z1857⟩,⟨(R u48 Z2458 48),Z5801,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3318,Z6641,Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37404 ok37404)
