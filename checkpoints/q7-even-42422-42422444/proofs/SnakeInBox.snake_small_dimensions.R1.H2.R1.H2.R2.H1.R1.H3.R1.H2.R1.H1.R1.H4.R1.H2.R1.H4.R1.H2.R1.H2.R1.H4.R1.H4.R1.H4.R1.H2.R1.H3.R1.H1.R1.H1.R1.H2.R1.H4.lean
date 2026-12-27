import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s30143 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3547567) (lf 675618013994729486) (lf 1138823)) (node (lf 97318121824393) (lf 7379454317788934766616) (lf 1071972167417921618) (lf 97318121824393)) (node (lf 130306960629963) (lf 7896161319033439420456) (lf 130306960629963) (lf 130306960629963)) (node (lf 66528037642313) (lf 891801246032773128) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43433863667727) (lf 3441021) (lf 81370840186900) (lf 43433863667727)) (node (lf 16443187381) (lf 7822131141761518780444) (lf 16443187381) (lf 16443187381)) (node (lf 133605361361107) (lf 7822347324439237607470) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153054011597390000) (lf 1125988427461771284) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 117110136348821) (lf 981891933633462330) (lf 9003074039953478221846) (lf 117110136348821)) (node (lf 8389107757) (lf 9298077833243826683932) (lf 8389107757) (lf 8389107757)) (node (lf 5973385241) (lf 9371864823832450269238) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979483) (lf 141303753916466) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8117414157133615890572) (lf 9297915697060171284496) (lf 115454224400434) (lf 8117414157133615890572)) (node (lf 1728707) (lf 9371783745845017919518) (lf 1728707) (lf 1728707)) (node (lf 8523604047) (lf 9371909869724328706120) (lf 8523604047) (lf 8523604047)) (node (lf 3449251) (lf 1126029660020228204) (lf 3449251) (lf 3449251)))) (node (node (node (lf 22541666230281) (lf 3391821) (lf 7748380186566983991310) (lf 22541666230281)) (node (lf 15906218125) (lf 7379517368183718068248) (lf 15906218125) (lf 15906218125)) (node (lf 100949364644900102929432590) (lf 9297942734051098345516) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129722466349) (lf 1157536164304470028) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7600770206283894702214) (lf 918841536031588368) (lf 9224317874148572020756) (lf 7600770206283894702214)) (node (lf 855785096552431766) (lf 7895981168451274506268) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 102762974726248130400518164) (lf 8855419035764380090414) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664576213) (lf 141298384551962) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118208171548823) (lf 1135023667417153620) (lf 134148203626522) (lf 118208171548823)) (node (lf 8523341883) (lf 9150566931048665137180) (lf 8523341883) (lf 8523341883)) (node (lf 52232909840411) (lf 7822320309438543102010) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727732084845) (lf 141303753916484) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86441664369572614550765582) (lf 8043618164838932889616) (lf 134148204068914) (lf 86441664369572614550765582)) (node (lf 118211393151111) (lf 8043744273325080887326) (lf 118211393151111) (lf 118211393151111)) (node (lf 761945) (lf 9371927886321861476428) (lf 761945) (lf 761945)) (node (lf 3408153) (lf 5534689829625983565832) (lf 3408153) (lf 3408153)))) (node (node (node (lf 900803498022609030) (lf 3375457) (lf 8781596013080202592270) (lf 900803498022609030)) (node (lf 1071961176731410598) (lf 7822338305145354944536) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8781650092566125297862) (lf 9372026947921477763116) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574799) (lf 88520216051726) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 82209907429036952849072136) (lf 878288799225069596) (lf 747680006079299606) (lf 82209907429036952849072136)) (node (lf 12416639145) (lf 7896017197248293535772) (lf 12416639145) (lf 12416639145)) (node (lf 65426781003847) (lf 7822320306140008218676) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975031351) (lf 141303216979994) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 101715094462613) (lf 7822104113566684741648) (lf 111057654333466) (lf 101715094462613)) (node (lf 17114325151) (lf 8043555122140730982430) (lf 17114325151) (lf 17114325151)) (node (lf 999920078253867210) (lf 9371873833230728282170) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 9445872510601273245884) (lf 111061479784522) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319069) (lf 9372080975723843518480) (lf 111057654333508) (lf 1319069)) (node (lf 118761216090310) (lf 9150368779262130241576) (lf 118761216090310) (lf 118761216090310)) (node (lf 1810593) (lf 8855401042256591503444) (lf 1810593) (lf 1810593)) (node (lf 3211559) (lf 1062924286098292744) (lf 3211559) (lf 3211559)))) (node (node (node (lf 95118293049483) (lf 3506545) (lf 8781325800401094754324) (lf 95118293049483)) (node (lf 11879702701) (lf 9371909843336049639448) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 7379535394676855488558) (lf 7583965201) (lf 7583965201)) (node (lf 9372026984762366017742) (lf 88520618557460) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 221207) (lf 981891931754414110) (lf 1062931982679834646) (lf 221207)) (node (lf 8254873651) (lf 7896044218846057807900) (lf 8254873651) (lf 8254873651)) (node (lf 135804116164759) (lf 9371909858729212428340) (lf 135804116164759) (lf 135804116164759)) (node (lf 9372063017957968232630) (lf 1098969579348983846) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 33537051025429) (lf 6420178585559972954128) (lf 945847186716246054) (lf 33537051025429)) (node (lf 1564849) (lf 7600878300367170224158) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 9298276008120105762874) (lf 16980353243) (lf 16980353243)) (node (lf 9445881521099197104318) (lf 1157559258746617938) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 100616656707719) (lf 6346391613663047041048) (lf 1099009158747635780) (lf 100616656707719)) (node (lf 120410416439435) (lf 9371783751342576058408) (lf 120410416439435) (lf 120410416439435)) (node (lf 860229) (lf 9298276025712291807322) (lf 860229) (lf 860229)) (node (lf 3457325) (lf 675616913275142156) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 9597689991) (lf 3211591) (lf 8707538820807587446798) (lf 9597689991)) (node (lf 3959808045) (lf 9371702677753190219800) (lf 1099008059235991656) (lf 3959808045)) (node (lf 130306960629901) (lf 9298122875837170237480) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040960235) (lf 1157554855733985288) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365067) (lf 3359103) (lf 1107966880112853012) (lf 87420906365067)) (node (lf 1098981675520925844) (lf 9150296715071022415900) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1089990970819895490) (lf 9150512897748741242926) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 16846348531) (lf 891795194289332246) (lf 16846348531) (lf 16846348531))) (node (node (lf 116560313417877) (lf 1135017070347386952) (lf 909818389160312858) (lf 116560313417877)) (node (lf 12685107357) (lf 8855364982673246896156) (lf 12685107357) (lf 12685107357)) (node (lf 14564384969) (lf 7896161326730020814902) (lf 14564384969) (lf 14564384969)) (node (lf 1702429936633724986) (lf 141300800766020) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 52228882915351) (lf 6862972500923845558288) (lf 134148203774002) (lf 52228882915351)) (node (lf 1459212463857270853) (lf 8043681222930297585694) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070927) (lf 9372026963314640552008) (lf 14967070927) (lf 14967070927)) (node (lf 3383707) (lf 1157562559160598638) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1188989886728962057) (lf 3539279) (lf 945833992576712718) (lf 1188989886728962057)) (node (lf 3154436111) (lf 9297978751853001097240) (lf 3154436111) (lf 3154436111)) (node (lf 131405666967751) (lf 8043618180232095678508) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091627) (lf 1157559254048997388) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7600842271574514024582) (lf 1144021517400522768) (lf 1125981278891212820) (lf 7600842271574514024582)) (node (lf 9076653869361651826838) (lf 6862972507520915324956) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330785941) (lf 9372026949020989390894) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028021) (lf 10805084186) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118209782210711) (lf 1144031966183538774) (lf 111055641018394) (lf 118209782210711)) (node (lf 4228243487) (lf 9372026939125384740892) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694811) (lf 9298059835337991585850) (lf 67626072694811) (lf 67626072694811)) (node (lf 114852675792889672658419804) (lf 909835981346619425) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 122608365592719) (lf 8855337954478412857360) (lf 1108015258624950322) (lf 122608365592719)) (node (lf 8486430125394151096454) (lf 9150566932148176764958) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1056857) (lf 7896161339924160348238) (lf 1056857) (lf 1056857)) (node (lf 3522841) (lf 7305586267904576503816) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9597722763) (lf 3490145) (lf 1071934784022577166) (lf 9597722763)) (node (lf 1071961176664227982) (lf 9371864807339775852568) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092566125265038) (lf 9150395804158429397038) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1648379043718479918) (lf 78072305164302) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 114908697059465) (lf 918841536836894748) (lf 8781397859094644441110) (lf 114908697059465)) (node (lf 12416622745) (lf 6863008536317934354460) (lf 12416622745) (lf 12416622745)) (node (lf 65426780905495) (lf 9371846808334429126708) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672231) (lf 141298384650278) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 6789122479188201341064) (lf 5829873768000938803216) (lf 1108000964973576218) (lf 6789122479188201341064)) (node (lf 516129) (lf 7379481342685233922078) (lf 516129) (lf 516129)) (node (lf 6241869909) (lf 9371900854828492554298) (lf 6241869909) (lf 6241869909)) (node (lf 115457138711704186634616894) (lf 1157555959674814538) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12081004712) (lf 6641530511643681980440) (lf 115455700910148) (lf 12081004712)) (node (lf 972891882211819656) (lf 6863008542915004121128) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2105553) (lf 9371927890719907987540) (lf 2105553) (lf 2105553)) (node (lf 3326247) (lf 945830695518486536) (lf 3326247) (lf 3326247)))) (node (node (node (lf 112710479126669) (lf 3408249) (lf 81368424071188) (lf 112710479126669)) (node (lf 11879686313) (lf 9372026936926361485336) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 7896044228741662457902) (lf 14027448465) (lf 14027448465)) (node (lf 9372026984762097385646) (lf 891794094777704468) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 679963) (lf 927848737299611694) (lf 1125982378402545686) (lf 679963)) (node (lf 137451705696443) (lf 9297996768450533867548) (lf 137451705696443) (lf 137451705696443)) (node (lf 8191327264458147414166) (lf 7822257256844736544822) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440393833) (lf 4563812385) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 51131384569883) (lf 7526983229984559317008) (lf 1125991174495420454) (lf 51131384569883)) (node (lf 1548465) (lf 8855256897381701435422) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 9371864833728054919240) (lf 14832803997) (lf 14832803997)) (node (lf 1056893) (lf 141303082745960) (lf 1056893) (lf 1056893))) (node (node (lf 127005875364007) (lf 7379409281792660979736) (lf 7748542346939895201862) (lf 127005875364007)) (node (lf 8634058123378647646346) (lf 8043681228427855724584) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577847527) (lf 9372063014101892137072) (lf 16577847527) (lf 16577847527)) (node (lf 3424565) (lf 1062926485121548300) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 10134610055) (lf 3424585) (lf 909805195020681230) (lf 10134610055)) (node (lf 19998916654) (lf 6715425574329711493144) (lf 19998916654) (lf 19998916654)) (node (lf 1062970472298815628) (lf 9372026945722454507560) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 16040943819) (lf 1157560353292206088) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124972175) (lf 3473791) (lf 1107966880113000468) (lf 113810124972175)) (node (lf 65424633258007) (lf 7379454319987958022172) (lf 65424633258007) (lf 65424633258007)) (node (lf 46734814781461) (lf 8043735274921919152174) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389599349) (lf 141297311350806) (lf 8389599349) (lf 8389599349))) (node (node (lf 30238650343447) (lf 981896882039767116) (lf 1107976775717404698) (lf 30238650343447)) (node (lf 16980091061) (lf 8043735265026314502172) (lf 16980091061) (lf 16980091061)) (node (lf 16711885013) (lf 8855401025763917086774) (lf 16711885013) (lf 16711885013)) (node (lf 140204578660539) (lf 141301337702468) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 34636696838159) (lf 8855220860888101011472) (lf 108858631045170) (lf 34636696838159)) (node (lf 179226167279687) (lf 9371864810638310735902) (lf 179226167279687) (lf 179226167279687)) (node (lf 17114587351) (lf 8855365009061525962828) (lf 17114587351) (lf 17114587351)) (node (lf 3244303) (lf 5460866824533992112136) (lf 3244303) (lf 3244303)))) (node (node (node (lf 92919001325703) (lf 3490133) (lf 78072305451022) (lf 92919001325703)) (node (lf 91277957943850287122137102) (lf 8043618169236979400728) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 113813078204559) (lf 8855355984270085161004) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104396091565) (lf 675618011645919246) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 44531361898509) (lf 878297595049787416) (lf 82467935698966) (lf 44531361898509)) (node (lf 3825655833) (lf 8855220867485170778140) (lf 3825655833) (lf 3825655833)) (node (lf 1098999269854716114) (lf 7379517383576880857140) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135043461982863540) (lf 141300532297754) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 963870386017198214) (lf 1144052856904466556) (lf 130849266237466) (lf 963870386017198214)) (node (lf 12819325103) (lf 6862945487022662680606) (lf 12819325103) (lf 12819325103)) (node (lf 121510733439179) (lf 8855355991966666555450) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792886373586534460) (lf 141300532576326) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 999903581619609742) (lf 7822347307946563190800) (lf 1108019656671526962) (lf 999903581619609742)) (node (lf 57729259987013) (lf 9372080983420424912926) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827037) (lf 9371909873022863589454) (lf 1827037) (lf 1827037)) (node (lf 3473693) (lf 74771354304520) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1155085) (lf 3244399) (lf 675621309711040532) (lf 1155085)) (node (lf 3288719377) (lf 7896161310237346398232) (lf 3288719377) (lf 3288719377)) (node (lf 5436465225) (lf 7600878309163263246382) (lf 5436465225) (lf 5436465225)) (node (lf 132507192058063) (lf 1071945231530573838) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7674566190327676371080) (lf 1144021518205829148) (lf 1062931982679687190) (lf 7674566190327676371080)) (node (lf 16711622809) (lf 7896026204447548293148) (lf 16711622809) (lf 16711622809)) (node (lf 135804250415315) (lf 9298077846437966217268) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775308983) (lf 909818389160312865) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 32437673631771) (lf 7379400270195359711248) (lf 134148204068890) (lf 32437673631771)) (node (lf 466993) (lf 8855220868584682405918) (lf 466993) (lf 466993)) (node (lf 6241820749) (lf 9371909862027747311674) (lf 6241820749) (lf 6241820749)) (node (lf 140204578889951) (lf 1126010965704917025) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1368103) (lf 7526974227183351070744) (lf 1108000964973576260) (lf 1368103)) (node (lf 181424653697099) (lf 9150404808059149271080) (lf 181424653697099) (lf 181424653697099)) (node (lf 1990887) (lf 9298140915524447191126) (lf 1990887) (lf 1990887)) (node (lf 3506473) (lf 5534662810227242549260) (lf 3506473) (lf 3506473)))) (node (node (node (lf 918820095555379338) (lf 3506553) (lf 1107966880112656404) (lf 918820095555379338)) (node (lf 16174686377) (lf 6346391615862070296604) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 9297996778346138517550) (lf 16174948553) (lf 16174948553)) (node (lf 111225898279995991998988336) (lf 1157540562887917588) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5704491029) (lf 981891933230809140) (lf 9002956946363166375958) (lf 5704491029)) (node (lf 16778772667) (lf 7896107269240841109532) (lf 16778772667) (lf 16778772667)) (node (lf 9076798001593970114710) (lf 9150422830154240180278) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445145505848) (lf 111055640870945) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85837127663781805736230924) (lf 8043492064049366286352) (lf 1098969576328691750) (lf 85837127663781805736230924)) (node (lf 1515681) (lf 7527109338470707314718) (lf 1515681) (lf 1515681)) (node (lf 1826911) (lf 9298086864632337252424) (lf 1826911) (lf 1826911)) (node (lf 2105597) (lf 134151224066152) (lf 2105597) (lf 2105597))) (node (node (lf 1035927981531652230) (lf 7895918115857467949080) (lf 9224317901636362715206) (lf 1035927981531652230)) (node (lf 59928551710789) (lf 9371846801737359360040) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781927) (lf 88520619204628) (lf 16577781927) (lf 16577781927)) (node (lf 3522871) (lf 945832894541742092) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 13355901063) (lf 3195211) (lf 747675606824828942) (lf 13355901063)) (node (lf 15906250925) (lf 7896017195049270280216) (lf 15906250925) (lf 15906250925)) (node (lf 61029271330891) (lf 7527055302971760164908) (lf 61029271330891) (lf 61029271330891)) (node (lf 7584194637) (lf 1157507577001721868) (lf 7584194637) (lf 7584194637))) (node (node (lf 113811198697611) (lf 878287698908119056) (lf 909808495569223700) (lf 113811198697611)) (node (lf 105015642742935) (lf 8043537106642709839900) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135043605) (lf 9371900848231422787630) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566517) (lf 1157559254720086038) (lf 8389566517) (lf 8389566517))) (node (node (lf 5838725143) (lf 1080977173353726030) (lf 115454224252954) (lf 5838725143)) (node (lf 1564735) (lf 8855401011470265925660) (lf 1564735) (lf 1564735)) (node (lf 16711884953) (lf 9150666024534118629430) (lf 16711884953) (lf 16711884953)) (node (lf 9372081034554964132026) (lf 141303216980036) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 86440483642843358226989070) (lf 7822239221555506102288) (lf 1098993765584617522) (lf 86440483642843358226989070)) (node (lf 113812943986823) (lf 9371873817837565493278) (lf 113812943986823) (lf 113812943986823)) (node (lf 17114587295) (lf 9371900864724097204300) (lf 17114587295) (lf 17114587295)) (node (lf 3440913) (lf 639585917232857096) (lf 3440913) (lf 3440913)))) (node (node (node (lf 110511187435657) (lf 3539287) (lf 1107963581578117134) (lf 110511187435657)) (node (lf 131404458746023) (lf 8043681219631762702360) (lf 131404458746023) (lf 131404458746023)) (node (lf 131406606491847) (lf 7896161321232462676012) (lf 131406606491847) (lf 131406606491847)) (node (lf 1135039063399415980) (lf 747686058359308302) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 44533509398537) (lf 963877532842246168) (lf 1071939182068449302) (lf 44533509398537)) (node (lf 3825541145) (lf 6862999529118679597084) (lf 3825541145) (lf 3825541145)) (node (lf 1098999269653364884) (lf 9371765743541136310324) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023543) (lf 10805379098) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252200188107210772) (lf 6420151563962208682000) (lf 909835981346619418) (lf 84628054252200188107210772)) (node (lf 12819292319) (lf 9297915704756752678942) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356819) (lf 8043708259921224646714) (lf 138003676356819) (lf 138003676356819)) (node (lf 139104664527069) (lf 1157562556476244038) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 270365) (lf 9371900831738748370960) (lf 1062958370958917700) (lf 270365)) (node (lf 99135754527527676485877768) (lf 7600842277067709333544) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1826977) (lf 9298239990318203011150) (lf 1826977) (lf 1826977)) (node (lf 3408159) (lf 74771354501128) (lf 3408159) (lf 3408159)))) (node (node (node (lf 42334217805837) (lf 3408241) (lf 7305586274501646270484) (lf 42334217805837)) (node (lf 7583703085) (lf 9371900836136794882072) (lf 7583703085) (lf 7583703085)) (node (lf 7583965261) (lf 8855256906177794457646) (lf 7583965261) (lf 7583965261)) (node (lf 140203773485263) (lf 1157562552718147598) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 188437) (lf 900827138461597726) (lf 1125982378402398230) (lf 188437)) (node (lf 67624059232283) (lf 7379535384781250838556) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804653068499) (lf 9298113875234985246772) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204310323383) (lf 141298385092646) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 50031738740763) (lf 8043483056850111528976) (lf 1099009158747635738) (lf 50031738740763)) (node (lf 1056817) (lf 7896017198347805163550) (lf 1056817) (lf 1056817)) (node (lf 6241755165) (lf 9371927876426256826426) (lf 6241755165) (lf 6241755165)) (node (lf 140204310388959) (lf 1157554860700041298) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 161631833538599) (lf 8043483061248158040088) (lf 134148204068932) (lf 161631833538599)) (node (lf 113813212455051) (lf 7600896320263237877800) (lf 113813212455051) (lf 113813212455051)) (node (lf 1990851) (lf 9372026971011221946454) (lf 1990851) (lf 1990851)) (node (lf 3244331) (lf 666609712409772044) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1171471) (lf 3342715) (lf 9002758786880050085908) (lf 1171471)) (node (lf 11363716799950966136882) (lf 6862900449926877265948) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1728595) (lf 8855337970971087274030) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 1157555956050935828) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801187861) (lf 954870335600754742) (lf 1071939182069088278) (lf 46732801187861)) (node (lf 8389107771) (lf 9371846795140289593372) (lf 8389107771) (lf 8389107771)) (node (lf 8120901719) (lf 8855337975369133785142) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302812229816) (lf 17247830066) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 846764701413179532) (lf 6862945479326081286160) (lf 9076743931454231822374) (lf 846764701413179532)) (node (lf 2105505) (lf 8043618172535514284062) (lf 2105505) (lf 2105505)) (node (lf 6376087583) (lf 9298113886230101524552) (lf 6376087583) (lf 6376087583)) (node (lf 3219847) (lf 141304022384744) (lf 3219847) (lf 3219847))) (node (node (lf 10920940896786848227336) (lf 9371657641756916432920) (lf 1062960569982451786) (lf 10920940896786848227336)) (node (lf 100344827939109294114947140) (lf 8855364989270316662824) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584161865) (lf 1157503178686709768) (lf 7584161865) (lf 7584161865)) (node (lf 3440961) (lf 666610817155891214) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 1597575) (lf 3178821) (lf 7305586271203111387150) (lf 1597575)) (node (lf 11879653513) (lf 7600815246673852039192) (lf 1098993765584797778) (lf 11879653513)) (node (lf 121509793849485) (lf 9298113868637915480104) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528037642281) (lf 1157533965012746248) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1215997190170869775) (lf 3473789) (lf 1062930883168059412) (lf 1215997190170869775)) (node (lf 12685058197) (lf 7895918118056491204636) (lf 12685058197) (lf 12685058197)) (node (lf 8929206034056162730178) (lf 7896134300734210031662) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577896691) (lf 1157516373765963798) (lf 16577896691) (lf 16577896691))) (node (node (lf 98966516727957) (lf 918844288233209928) (lf 9076897045045469675542) (lf 98966516727957)) (node (lf 8389107741) (lf 9371864809538799108124) (lf 8389107741) (lf 8389107741)) (node (lf 8120901705) (lf 7896134305132256542774) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979451) (lf 141304022384690) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1302559) (lf 9371702673355143708688) (lf 6979878962) (lf 1302559)) (node (lf 46734412161093) (lf 7600959365160463040542) (lf 46734412161093) (lf 46734412161093)) (node (lf 6375989279) (lf 9298140907827865796680) (lf 6375989279) (lf 6375989279)) (node (lf 3482023) (lf 1157562559026380908) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40133852274697) (lf 3359055) (lf 747675610448707598) (lf 40133852274697)) (node (lf 130304812884109) (lf 7600878297068635340824) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858300615) (lf 9371729710346070769708) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389501005) (lf 141296640262156) (lf 8389501005) (lf 8389501005))) (node (node (lf 7600842263877932630150) (lf 963877532305375248) (lf 1071938082557460500) (lf 7600842263877932630150)) (node (lf 1107989974287311014) (lf 8043555121041219354652) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134704738771155) (lf 9371927869829187059758) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664576181) (lf 10804936730) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 100615582834823) (lf 1144030866671910996) (lf 135247849472026) (lf 100615582834823)) (node (lf 4228309039) (lf 9298140883638609985564) (lf 4228309039) (lf 4228309039)) (node (lf 67626341195803) (lf 8043681238323460374586) (lf 67626341195803) (lf 67626341195803)) (node (lf 68727732084797) (lf 137447141310497) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 105014031999119) (lf 7600959357463881646096) (lf 137447141605426) (lf 105014031999119)) (node (lf 127008023044231) (lf 9298122870339612098590) (lf 127008023044231) (lf 127008023044231)) (node (lf 761937) (lf 9372026965513663807564) (lf 761937) (lf 761937)) (node (lf 3424537) (lf 7748299118475156291592) (lf 3424537) (lf 3424537)))) (node (node (node (lf 900812294115631238) (lf 3408225) (lf 9076743918260092289038) (lf 900812294115631238)) (node (lf 1071953480082833550) (lf 7896125281440327368728) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8191291231262545068174) (lf 9372080991117006307372) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574767) (lf 141296774184974) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 82209907429036952849055752) (lf 878300893853155356) (lf 7305658333195195957270) (lf 82209907429036952849055752)) (node (lf 12416639129) (lf 8043591149838238384156) (lf 12416639129) (lf 12416639129)) (node (lf 47834326425623) (lf 7896107282434980642868) (lf 47834326425623) (lf 47834326425623)) (node (lf 1684415537855774774) (lf 141303619682330) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 119307280507029) (lf 7895891089861657165840) (lf 115455700910106) (lf 119307280507029)) (node (lf 9371806279240076607646) (lf 9371720695450234617886) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1126021967399051474) (lf 7896161328929044070458) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2089087) (lf 141300801011786) (lf 2089087) (lf 2089087))) (node (node (lf 1319065) (lf 5829873772398985314328) (lf 1062960569982206020) (lf 1319065)) (node (lf 972891882211819656) (lf 9297942731852075089960) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1777873) (lf 9298122900026426048596) (lf 1777873) (lf 1777873)) (node (lf 3227943) (lf 1107960283043086344) (lf 3227943) (lf 3227943)))) (node (node (node (lf 112710479093899) (lf 3539313) (lf 9076473705580984451092) (lf 112710479093899)) (node (lf 11879702697) (lf 9298140881439586730008) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 7527109347266800336942) (lf 14027448525) (lf 14027448525)) (node (lf 9372026984762366017710) (lf 81368424128532) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 417815) (lf 1135014319085289502) (lf 1071939182068793366) (lf 417815)) (node (lf 67623924949019) (lf 8043618171436002656284) (lf 67623924949019) (lf 67623924949019)) (node (lf 122609976533143) (lf 9371927873127721943092) (lf 122609976533143) (lf 122609976533143)) (node (lf 9150697582724241866934) (lf 1157559255793827878) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 51129237069845) (lf 6641539514444890226704) (lf 91266444836902) (lf 51129237069845)) (node (lf 1564833) (lf 7822239229252087496734) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 9372062984415078187066) (lf 14832853149) (lf 14832853149)) (node (lf 9445881518900173848766) (lf 1157560358258262098) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 127005875314855) (lf 6420178589958019465240) (lf 1108016358136594500) (lf 127005875314855)) (node (lf 8634058124478226456770) (lf 7600959370658021179432) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 958573) (lf 9372063002007264231514) (lf 958573) (lf 958573)) (node (lf 3359023) (lf 8781325796003048243212) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 10134560903) (lf 3227975) (lf 8781325797102559870990) (lf 10134560903)) (node (lf 163831125229612) (lf 7895981166252251250712) (lf 1099009158747635816) (lf 163831125229612)) (node (lf 1062970472298815690) (lf 9371909852132142661672) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16846266603) (lf 1157555955245629448) (lf 16846266603) (lf 16846266603))) (node (node (lf 96216999387275) (lf 3383707) (lf 1125981278890770452) (lf 96216999387275)) (node (lf 1499191) (lf 9297870667660967264284) (lf 1499191) (lf 1499191)) (node (lf 1089990970954113218) (lf 9298086850338686091310) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577880275) (lf 1157533965952270358) (lf 16577880275) (lf 16577880275))) (node (node (lf 954862087519273109) (lf 1144024269602144328) (lf 945847186716147738) (lf 954862087519273109)) (node (lf 16980091067) (lf 9298086840443081441308) (lf 16980091067) (lf 16980091067)) (node (lf 16711885015) (lf 8855392018564662329398) (lf 16711885015) (lf 16711885015)) (node (lf 140204713140459) (lf 115454224400417) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 34636696870927) (lf 7379481334988652527632) (lf 135247849619506) (lf 34636696870927)) (node (lf 1630279) (lf 8855337962174994251806) (lf 1630279) (lf 1630279)) (node (lf 17114587355) (lf 9372062992111659581512) (lf 17114587355) (lf 17114587355)) (node (lf 3178761) (lf 1157560360539963508) (lf 3178761) (lf 3178761)))) (node (node (node (lf 84122371432583) (lf 3375445) (lf 78072305303566) (lf 84122371432583)) (node (lf 7449468967) (lf 9371765728147973521432) (lf 7449468967) (lf 7449468967)) (node (lf 114912858267791) (lf 9297996777246626889772) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127639725) (lf 1125988426924900364) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1187857) (lf 878287699444989976) (lf 9224480003735157653524) (lf 1187857)) (node (lf 1107989974220062870) (lf 7600842270470639566876) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 134704470319253) (lf 9298276001523035996206) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905641074869) (lf 17247535130) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 819742003801809030) (lf 1135026965952036954) (lf 115454224400410) (lf 819742003801809030)) (node (lf 8523341871) (lf 9372062967922403770396) (lf 8523341871) (lf 8523341871)) (node (lf 67626072629275) (lf 9371846811632964010042) (lf 67626072629275) (lf 67626072629275)) (node (lf 114852675792889672658419772) (lf 1157536168196784198) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 855771900802154638) (lf 9371846788543219826704) (lf 1126029657402867762) (lf 855771900802154638)) (node (lf 8486466154191170060422) (lf 9298140884738121613342) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 729121) (lf 8855392031758801862734) (lf 729121) (lf 729121)) (node (lf 3375389) (lf 7748308125674411048968) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13624254603) (lf 3514795) (lf 1098956382189453326) (lf 13624254603)) (node (lf 1450033) (lf 7822347312344609701912) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 9371756733043346669614) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1648386740299874350) (lf 88520216346638) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 97316510998665) (lf 963877533110681628) (lf 82467935895574) (lf 97316510998665)) (node (lf 16711622837) (lf 7379517370382741323804) (lf 16711622837) (lf 16711622837)) (node (lf 103367511432038939215151126) (lf 7822338320538517733428) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204444672215) (lf 91264028819489) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7969822190145161576596) (lf 6198808649475800924176) (lf 1126015363751493658) (lf 7969822190145161576596)) (node (lf 1056831) (lf 7600842271570151194654) (lf 1056831) (lf 1056831)) (node (lf 6241869901) (lf 8043744288718243676218) (lf 6241869901) (lf 6241869901)) (node (lf 115457138711704186097745982) (lf 1098989367538040865) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1409192) (lf 6715317487938654404632) (lf 1062964968028782660) (lf 1409192)) (node (lf 118761216090248) (lf 7379517376979811090472) (lf 118761216090248) (lf 118761216090248)) (node (lf 1712289) (lf 9298239993616737894484) (lf 1712289) (lf 1712289)) (node (lf 3375401) (lf 9224317867551502254088) (lf 3375401) (lf 3375401)))) (node (node (node (lf 112711552868493) (lf 3424633) (lf 945837291111399444) (lf 112711552868493)) (node (lf 11879686289) (lf 9372062965723380514840) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 8043618181331607306286) (lf 14027432137) (lf 14027432137)) (node (lf 9372022478413690945710) (lf 909815645347594260) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 679987) (lf 954870335063883822) (lf 891795196571336726) (lf 679987)) (node (lf 137451705696443) (lf 9371783744745506291740) (lf 137451705696443) (lf 137451705696443)) (node (lf 9076798002144061571222) (lf 7896044233139708969014) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077785) (lf 10805084210) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85837127537679366701088780) (lf 7600770206279531741200) (lf 945847186716393510) (lf 85837127537679366701088780)) (node (lf 1548449) (lf 9297978755151535980574) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 7822347338732888768584) (lf 16980353229) (lf 16980353229)) (node (lf 1056889) (lf 130849266532385) (lf 1056889) (lf 1056889))) (node (node (lf 819750800968704134) (lf 7526983234382605828120) (lf 909835983359918150) (lf 819750800968704134)) (node (lf 8634058124478159274122) (lf 8855337967672552390696) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911047) (lf 9372081028500401651824) (lf 16040911047) (lf 16040911047)) (node (lf 3506485) (lf 1107962482066341900) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 11208351879) (lf 3457353) (lf 945833992576516110) (lf 11208351879)) (node (lf 1417261) (lf 7379508360984463310872) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 9372062974519473537064) (lf 1695823) (lf 1695823)) (node (lf 16846250187) (lf 639588115115261964) (lf 16846250187) (lf 16846250187))) (node (node (lf 113811198713999) (lf 3506559) (lf 1125981278890917908) (lf 113811198713999)) (node (lf 65424633159703) (lf 7600815248872875294748) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135158293) (lf 8855392014166615818286) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867093) (lf 1062938032812687382) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 47830836387863) (lf 1135019269370642508) (lf 1125991174495322138) (lf 47830836387863)) (node (lf 12684992669) (lf 8855392004271011168284) (lf 12684992669) (lf 12684992669)) (node (lf 14564368537) (lf 9150548930943806783542) (lf 14564368537) (lf 14564368537)) (node (lf 9372081034555501134042) (lf 10805379140) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 52228882882575) (lf 9371729694952907980816) (lf 1062958370958917682) (lf 52228882882575)) (node (lf 179226167328839) (lf 7822347315643144585246) (lf 179226167328839) (lf 179226167328839)) (node (lf 14967038111) (lf 9298086866831360507980) (lf 14967038111) (lf 14967038111)) (node (lf 3293455) (lf 5534653800828964536328) (lf 3293455) (lf 3293455)))) (node (node (node (lf 110511187370119) (lf 3539285) (lf 1062927584633323534) (lf 110511187370119)) (node (lf 97318524477583) (lf 7600959361861928157208) (lf 97318524477583) (lf 97318524477583)) (node (lf 131406606491851) (lf 9371864818334892130348) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507057627309) (lf 1157507577135939598) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 26939175854089) (lf 878304192119652376) (lf 945838390623027222) (lf 26939175854089)) (node (lf 8120639543) (lf 9297942725255005323292) (lf 8120639543) (lf 8120639543)) (node (lf 990910679573217428) (lf 7527091336166825705524) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1117027414004367540) (lf 111055640731674) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 963870386419851398) (lf 5756068777307456864272) (lf 134148203773978) (lf 963870386419851398)) (node (lf 12819325087) (lf 7822176178857304195102) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139091) (lf 9298077849736501100602) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245805) (lf 1157554859894734918) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8191210140627843072142) (lf 8855364976076177129488) (lf 1126035154961088562) (lf 8191210140627843072142)) (node (lf 40136939708425) (lf 6862972514117985091624) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827033) (lf 9298140911126400680014) (lf 1827033) (lf 1827033)) (node (lf 3490077) (lf 891787497707880456) (lf 3490077) (lf 3490077)))) (node (node (node (lf 24740957921293) (lf 3285391) (lf 6124994653782087483412) (lf 24740957921293)) (node (lf 7583703087) (lf 8043735262827291246616) (lf 7583703087) (lf 7583703087)) (node (lf 7583965263) (lf 7822239238048180518958) (lf 7583965263) (lf 7583965263)) (node (lf 140203907735759) (lf 1157555955648282638) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7674638256168252850316) (lf 878296495940796446) (lf 1071939182068645910) (lf 7674638256168252850316)) (node (lf 1531963) (lf 8043600157037493141532) (lf 1531963) (lf 1531963)) (node (lf 119311441748119) (lf 9371864822732938641460) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310421719) (lf 1157536166049300518) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 50029859676187) (lf 7600761199080276983824) (lf 135247849914394) (lf 50029859676187)) (node (lf 466977) (lf 6715425577628246376478) (lf 466977) (lf 466977)) (node (lf 8389369941) (lf 8855419042361449857082) (lf 8389369941) (lf 8389369941)) (node (lf 140204578889919) (lf 1157562556744679498) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 30239724216359) (lf 7600761203478323494936) (lf 1126015363751493700) (lf 30239724216359)) (node (lf 181425459003467) (lf 9297978760649094119464) (lf 181425459003467) (lf 181425459003467)) (node (lf 1892547) (lf 9371927891819419615318) (lf 1892547) (lf 1892547)) (node (lf 3522857) (lf 7305550241306580729868) (lf 3522857) (lf 3522857)))) (node (node (node (lf 918828891648401546) (lf 3539321) (lf 1125981278890573844) (lf 918828891648401546)) (node (lf 16174686353) (lf 6420178592157042720796) (lf 16174686353) (lf 16174686353)) (node (lf 14027399313) (lf 9371783754641110941742) (lf 14027399313) (lf 14027399313)) (node (lf 111225898279995991730552880) (lf 88520618999828) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 29139004497941) (lf 1135014320561684532) (lf 9076743922658138800150) (lf 29139004497941)) (node (lf 4094124085) (lf 8043681221830785957916) (lf 4094124085) (lf 4094124085)) (node (lf 1777753) (lf 9297996782744185028662) (lf 1777753) (lf 1777753)) (node (lf 113643749955257345633878072) (lf 141300800766002) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 103914386137229) (lf 8855148803294062952464) (lf 7748542329347709157414) (lf 103914386137229)) (node (lf 2105529) (lf 7600896314765679738910) (lf 2105529) (lf 2105529)) (node (lf 6376087639) (lf 9371873840927309676616) (lf 6376087639) (lf 6376087639)) (node (lf 2105593) (lf 141303619682408) (lf 2105593) (lf 2105593))) (node (node (lf 1384489) (lf 8043492068447412797464) (lf 1062958370959196230) (lf 1384489)) (node (lf 42336231399437) (lf 9371864816135868874792) (lf 42336231399437) (lf 42336231399437)) (node (lf 15503777959) (lf 137449759055994) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 5534689832924518449166) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 13356032135) (lf 3244363) (lf 747675608032788494) (lf 13356032135)) (node (lf 130304007577741) (lf 8043591147639215128600) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028197556239) (lf 7600842279266732589100) (lf 61028197556239) (lf 61028197556239)) (node (lf 7584194605) (lf 141296639623180) (lf 7584194605) (lf 7584194605))) (node (node (lf 113810124955783) (lf 878288798419763216) (lf 945837292588253204) (lf 113810124955783)) (node (lf 135802505322663) (lf 9297915703657241051164) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632900) (lf 8855401021365870575662) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329169461) (lf 1157560354231730198) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47832447049751) (lf 1144027568137027662) (lf 6979731482) (lf 47832447049751)) (node (lf 4228341815) (lf 9298122869240100470812) (lf 4228341815) (lf 4228341815)) (node (lf 1794139) (lf 9372026953419035902006) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 134148203773985) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86441664234464075638292494) (lf 7896026197850478526480) (lf 1108000964973576242) (lf 86441664234464075638292494)) (node (lf 127008023060679) (lf 7896161313535881281566) (lf 127008023060679) (lf 127008023060679)) (node (lf 778329) (lf 9298122895628379537484) (lf 778329) (lf 778329)) (node (lf 3457297) (lf 639585918440816648) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110512261177481) (lf 3359067) (lf 891790798524825614) (lf 110512261177481)) (node (lf 131403384938639) (lf 8855337958876459368472) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609439662223) (lf 9298122878036193493036) (lf 122609439662223) (lf 122609439662223)) (node (lf 1135037413930401964) (lf 1157516373229092878) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 82208726765350394861289480) (lf 981891931351760920) (lf 1107967979624284182) (lf 82208726765350394861289480)) (node (lf 8120639529) (lf 7379508363183486566428) (lf 8120639529) (lf 8120639529)) (node (lf 1098999269854716052) (lf 7527109350565335220276) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 69827109511255) (lf 17247830042) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 84628054252200188107210760) (lf 6862873421732043227152) (lf 945864778902454298) (lf 84628054252200188107210760)) (node (lf 17114325175) (lf 6420241643651337650206) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356811) (lf 8855364999165921312826) (lf 138003676356811) (lf 138003676356811)) (node (lf 9445872513900345131196) (lf 945866977925742625) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 270361) (lf 9298122862643030704144) (lf 1071965570347876420) (lf 270361)) (node (lf 99135754527527676485861384) (lf 7822203205952626606120) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1810649) (lf 9372026966613175435342) (lf 1810649) (lf 1810649)) (node (lf 3490079) (lf 891787497708077064) (lf 3490079) (lf 3490079)))) (node (node (node (lf 86321394720907) (lf 3441009) (lf 7453160227091591118868) (lf 86321394720907)) (node (lf 3288670225) (lf 8043744270026546003992) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 9150404811357684154414) (lf 5436448785) (lf 5436448785)) (node (lf 140203773452495) (lf 88520618360852) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 221205) (lf 918841536971112478) (lf 891795194289618966) (lf 221205)) (node (lf 67624193450035) (lf 7527109337371195686940) (lf 67624193450035) (lf 67624193450035)) (node (lf 122609976631447) (lf 9371900851529957670964) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204310192311) (lf 1157554857747251238) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 6107389979) (lf 9371648630159615164432) (lf 1126030756914511898) (lf 6107389979)) (node (lf 96718788214909369626001440) (lf 8043591150937750011934) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 9150666026733141884986) (lf 8389369885) (lf 8389369885)) (node (lf 140204310388927) (lf 1157555960211685458) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 100617059377319) (lf 9297861658262689251352) (lf 135247849914436) (lf 100617059377319)) (node (lf 120410282221707) (lf 8043618178033072422952) (lf 120410282221707) (lf 120410282221707)) (node (lf 133056612319426) (lf 9372081014206750490710) (lf 133056612319426) (lf 133056612319426)) (node (lf 3309867) (lf 7453151215494289850380) (lf 3309867) (lf 3309867)))) (node (node (node (lf 25840603766799) (lf 3375485) (lf 81368424267796) (lf 25840603766799)) (node (lf 93091568025198314593337364) (lf 7379409283991684235292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 50033618231379) (lf 9150485876150976970798) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011731837136) (lf 1098959680723755028) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 99516339658901) (lf 1135014320695902262) (lf 1098960780235964438) (lf 99516339658901)) (node (lf 4094074909) (lf 7822338307344378200092) (lf 4094074909) (lf 4094074909)) (node (lf 5973401625) (lf 9150485880549023481910) (lf 5973401625) (lf 5973401625)) (node (lf 1153058410315055288) (lf 141303082745906) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 990879889489035404) (lf 7379454313390888255504) (lf 9224317884044176670758) (lf 990879889489035404)) (node (lf 9445588753034933305504) (lf 8855274911780210950174) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376054863) (lf 8855401035659521736776) (lf 6376054863) (lf 6376054863)) (node (lf 3318163) (lf 1157555961956515948) (lf 3318163) (lf 3318163))) (node (node (lf 11879653543) (lf 6420223625954293252120) (lf 1071967769371410506) (lf 11879653543)) (node (lf 100344827939109294114947084) (lf 9150512894450206359592) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584161833) (lf 725160912994074632) (lf 7584161833) (lf 7584161833)) (node (lf 3473729) (lf 675618011176157198) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 1597579) (lf 3195205) (lf 7453160223793056235534) (lf 1597579)) (node (lf 12416524425) (lf 7895963151853741735960) (lf 1126015363751673938) (lf 12416524425)) (node (lf 130305886871693) (lf 9371900844932887904296) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129453998121) (lf 88519813693448) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1216014783430656015) (lf 3506557) (lf 1071938082557018132) (lf 1216014783430656015)) (node (lf 16443220149) (lf 8043492070646436053020) (lf 16443220149) (lf 16443220149)) (node (lf 981902380739748034) (lf 8043708253324154880046) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 16846332147) (lf 141297310908438) (lf 16846332147) (lf 16846332147))) (node (node (lf 116558702772373) (lf 954873085252239432) (lf 91262820859930) (lf 116558702772373)) (node (lf 12685107381) (lf 7896134290838605381660) (lf 12685107381) (lf 12685107381)) (node (lf 8120901657) (lf 8855364996966898057270) (lf 8120901657) (lf 8120901657)) (node (lf 68727731871803) (lf 108862456250436) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 17044242358287) (lf 6862963493724590800912) (lf 129749620391986) (lf 17044242358287)) (node (lf 5167980613) (lf 7822320294045380313118) (lf 5167980613) (lf 5167980613)) (node (lf 8523603999) (lf 9371927884122838220872) (lf 8523603999) (lf 8523603999)) (node (lf 3514795) (lf 1157559260625666158) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40134926016521) (lf 3440975) (lf 8781397854696597929998) (lf 40134926016521)) (node (lf 1062952877965025420) (lf 7822239225953552613400) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 131405666967755) (lf 9371765739143089799212) (lf 131405666967755) (lf 131405666967755)) (node (lf 7315497005) (lf 1157554856002420748) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600842271574581174410) (lf 981891930814890000) (lf 1098959680724336660) (lf 7600842271574581174410)) (node (lf 1107989974287310998) (lf 9297933718055750565916) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 119311307530389) (lf 9150666020136072118318) (lf 119311307530389) (lf 119311307530389)) (node (lf 134706483601589) (lf 17247387674) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118207768879239) (lf 981902379597906006) (lf 137447141163034) (lf 118207768879239)) (node (lf 4228309023) (lf 9371927859933582409756) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694859) (lf 8855337977568157040698) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732019261) (lf 137449758998596) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 122606218043535) (lf 7822320286348798918672) (lf 1071986461069115442) (lf 122606218043535)) (node (lf 8486466157489772093634) (lf 9371909846634584522782) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 761889) (lf 9372062994310682837068) (lf 761889) (lf 761889)) (node (lf 3473689) (lf 675614712641273864) (lf 3473689) (lf 3473689)))) (node (node (node (lf 900812294652502150) (lf 3440993) (lf 9224317870850037137422) (lf 900812294652502150)) (node (lf 1071961176731410574) (lf 8043699234030272217112) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8781587041621250719886) (lf 6862999539014284247086) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129856700463) (lf 1157533965415399438) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 79724190736521) (lf 878304192388087836) (lf 7748380190965030502422) (lf 79724190736521)) (node (lf 16711622839) (lf 9297969746852769595420) (lf 16711622839) (lf 16711622839)) (node (lf 65426781003799) (lf 8043681235024925491252) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204444672243) (lf 141303753916442) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 101715094462601) (lf 9297843639466133225488) (lf 1062964968028782618) (lf 101715094462601)) (node (lf 516153) (lf 6715398556030482104350) (lf 516153) (lf 516153)) (node (lf 1126021967399051466) (lf 8043735281518988918842) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 69827243729007) (lf 1062960569982205985) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1319057) (lf 6346382606463792283672) (lf 1098989367538040900) (lf 1319057)) (node (lf 114362699792520) (lf 9371729708147047514152) (lf 114362699792520) (lf 114362699792520)) (node (lf 2105561) (lf 9371909876321398472788) (lf 2105561) (lf 2105561)) (node (lf 3260711) (lf 909801896486141960) (lf 3260711) (lf 3260711)))) (node (node (node (lf 112711552835723) (lf 3252619) (lf 9224047658170929299476) (lf 112711552835723)) (node (lf 11879702673) (lf 9371927857734559154200) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 7600896323561772761134) (lf 14027448521) (lf 14027448521)) (node (lf 8855513644349823500462) (lf 81372518055956) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 679959) (lf 954870334661230632) (lf 1098960780235669526) (lf 679959)) (node (lf 8254873627) (lf 8855274910680699322396) (lf 8254873627) (lf 8254873627)) (node (lf 135804116066455) (lf 9372026952319524274228) (lf 135804116066455) (lf 135804116066455)) (node (lf 9372063017957162926262) (lf 1157560355305472038) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 33537051025421) (lf 6862900443329807499280) (lf 1071947978161668134) (lf 33537051025421)) (node (lf 2105535) (lf 7896026205547059920926) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 9372080998813587701818) (lf 14832804045) (lf 14832804045)) (node (lf 2105473) (lf 1126015363751493665) (lf 2105473) (lf 2105473))) (node (node (lf 127004935774343) (lf 6641539518842936737816) (lf 1108019656671526980) (lf 127004935774343)) (node (lf 8043708269824413548682) (lf 7822320299542938452008) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 892997) (lf 9372081016405773746266) (lf 892997) (lf 892997)) (node (lf 3522863) (lf 76970377560076) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 11208302727) (lf 3293511) (lf 78069889187854) (lf 11208302727)) (node (lf 19998818348) (lf 7379481339386699038744) (lf 1108016358136594536) (lf 19998818348)) (node (lf 990906280989769868) (lf 9371927866530652176424) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15906726091) (lf 1098966828892192776) (lf 15906726091) (lf 15906726091))) (node (node (lf 113809185431691) (lf 3408255) (lf 945837291111743508) (lf 113809185431691)) (node (lf 30239992635415) (lf 9371657643955939688476) (lf 30239992635415) (lf 30239992635415)) (node (lf 1744981) (lf 9371873826633658515502) (lf 1744981) (lf 1744981)) (node (lf 16846315731) (lf 1157540563022135318) (lf 16846315731) (lf 16846315731))) (node (node (lf 1237015) (lf 954875284275494988) (lf 91266444738586) (lf 1237015)) (node (lf 12685058221) (lf 9371873816738053865500) (lf 12685058221) (lf 12685058221)) (node (lf 14564384921) (lf 9298113876334496874550) (lf 14564384921) (lf 14564384921)) (node (lf 140204578857179) (lf 115459526115396) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 52228882915343) (lf 7600842263873569800208) (lf 137447141310514) (lf 52228882915343)) (node (lf 47834058006599) (lf 7896125284738862252062) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070879) (lf 9372081006510169096264) (lf 14967070879) (lf 14967070879)) (node (lf 3211529) (lf 1157562559563251828) (lf 3211529) (lf 3211529)))) (node (node (node (lf 92918464454791) (lf 3391829) (lf 1062927584633176078) (lf 92918464454791)) (node (lf 7449468943) (lf 7527109335172172431384) (lf 7449468943) (lf 7449468943)) (node (lf 122609439695047) (lf 7600977387255553949740) (lf 122609439695047) (lf 122609439695047)) (node (lf 130307900154029) (lf 1157562552583929868) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9346855575561) (lf 878288798956634136) (lf 747680004065935382) (lf 9346855575561)) (node (lf 3825655861) (lf 7895990175650529263644) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771093) (lf 9372062977818008420398) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664330421) (lf 108856349040666) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 963857191877664902) (lf 1144034165206794330) (lf 6979878938) (lf 963857191877664902)) (node (lf 8523341855) (lf 9372080982320913285148) (lf 8523341855) (lf 8523341855)) (node (lf 104575551798932480008470554) (lf 7822338323837052616762) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672658288700) (lf 1157540566243360838) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 999887088878010510) (lf 8043699229632225706000) (lf 1099009158747635762) (lf 999887088878010510)) (node (lf 8486466157489704943750) (lf 9371927861033094037534) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 663585) (lf 8855401038958056620110) (lf 663585) (lf 663585)) (node (lf 3391773) (lf 675614717875765256) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13624270987) (lf 3539297) (lf 1107963581578412046) (lf 13624270987)) (node (lf 3288719405) (lf 7896134288639582126104) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 6863008546213539004462) (lf 1712209) (lf 1712209)) (node (lf 132507192090831) (lf 141296774479886) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 114908697043081) (lf 981891931620196380) (lf 945838390623223830) (lf 114908697043081)) (node (lf 12416524441) (lf 7527091322972686172188) (lf 12416524441) (lf 12416524441)) (node (lf 103367511432038389123694614) (lf 7896125296833490157620) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140204444672183) (lf 141298384797734) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 7969822190145161576584) (lf 6420169578360718196752) (lf 129749620686874) (lf 7969822190145161576584)) (node (lf 499769) (lf 7822203200455068467230) (lf 499769) (lf 499769)) (node (lf 8389369947) (lf 9150548933142830039098) (lf 8389369947) (lf 8389369947)) (node (lf 115457138711701987074490430) (lf 1157559258209747018) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1474728) (lf 6862891440528599253016) (lf 1071972167417741380) (lf 1474728)) (node (lf 1663051) (lf 7896026211044618059816) (lf 1663051) (lf 1663051)) (node (lf 9445732885817342951584) (lf 9372026969911710318676) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3424553) (lf 1071931485487693832) (lf 3424553) (lf 3424553)))) (node (node (node (lf 112711552966797) (lf 3449251) (lf 81370839990292) (lf 112711552966797)) (node (lf 16174686381) (lf 9372080980121890029592) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 8855274920576303972398) (lf 16174948557) (lf 16174948557)) (node (lf 1974385) (lf 945837291111456788) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 900827139937992756) (lf 8707809041183276679190) (lf 1220629)) (node (lf 137451705696443) (lf 7600959364060951412764) (lf 137451705696443) (lf 137451705696443)) (node (lf 9076770979996205891734) (lf 8043618185729653817398) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 66528306077753) (lf 17247535154) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127663781805736280084) (lf 7822131135164449013776) (lf 91266444984358) (lf 85837127663781805736280084)) (node (lf 2105533) (lf 9371765731446508404766) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 8855365006862502707272) (lf 14832738461) (lf 14832738461)) (node (lf 1056881) (lf 130852689133672) (lf 1056881) (lf 1056881))) (node (node (lf 1035923583082487942) (lf 7600770210677578252312) (lf 9224281872839343685702) (lf 1035923583082487942)) (node (lf 1679437) (lf 9150485872852442087464) (lf 1679437) (lf 1679437)) (node (lf 16040911015) (lf 9372081032898448162936) (lf 16040911015) (lf 16040911015)) (node (lf 3359031) (lf 76972793823244) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 13355835527) (lf 3490121) (lf 78072305106958) (lf 13355835527)) (node (lf 7315234829) (lf 7527082313574408159256) (lf 7315234829) (lf 7315234829)) (node (lf 61028197556295) (lf 9372080988917983051816) (lf 61028197556295) (lf 61028197556295)) (node (lf 1941613) (lf 1157503178955145228) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911371) (lf 3539327) (lf 7748524305053594992660) (lf 96217938911371)) (node (lf 93696104730989123407855638) (lf 7822176177757792567324) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995510293) (lf 9150539919346505515054) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867061) (lf 1157554856673509398) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 47832447000599) (lf 1144026468625399884) (lf 4563812378) (lf 47832447000599)) (node (lf 16980091053) (lf 9298113862040845713436) (lf 16980091053) (lf 16980091053)) (node (lf 16711885001) (lf 9371909859828724056118) (lf 16711885001) (lf 16711885001)) (node (lf 9372081034555501134010) (lf 17247830084) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 52231030431767) (lf 7379508356586416799760) (lf 111057654333490) (lf 52231030431767)) (node (lf 118211393167559) (lf 8043708244528061857822) (lf 118211393167559) (lf 118211393167559)) (node (lf 17114587343) (lf 8043735291414593568844) (lf 17114587343) (lf 17114587343)) (node (lf 3375377) (lf 5534662808028219293704) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110512261111943) (lf 3359063) (lf 1071934784022282254) (lf 110512261111943)) (node (lf 131403519221927) (lf 7822320290746845429784) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439694991) (lf 8855364991469339918380) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104127393965) (lf 78067540377614) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361898505) (lf 918841536568459288) (lf 82470351618070) (lf 44531361898505)) (node (lf 3825639449) (lf 9371729701549977747484) (lf 3825639449) (lf 3825639449)) (node (lf 9003002018649834406036) (lf 7822239241346715402292) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513849524) (lf 141300800765978) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1253401) (lf 5829855753602429288464) (lf 135247849619482) (lf 1253401)) (node (lf 17114325179) (lf 7895963155152276619294) (lf 17114325179) (lf 17114325179)) (node (lf 138003542139083) (lf 9371864826031473524794) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245789) (lf 1157555959406379078) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1318945) (lf 8855391997673941401616) (lf 945864778902454340) (lf 1318945)) (node (lf 57729259986953) (lf 7379481348182792060968) (lf 57729259986953) (lf 57729259986953)) (node (lf 1827025) (lf 9371927887421373104206) (lf 1827025) (lf 1827025)) (node (lf 3522845) (lf 945830694041632776) (lf 3522845) (lf 3522845)))) (node (node (node (lf 42333143965709) (lf 3309935) (lf 675621311321653268) (lf 42333143965709)) (node (lf 3288703017) (lf 8855392002071987912728) (lf 3288703017) (lf 3288703017)) (node (lf 5436465169) (lf 7896026214343152943150) (lf 5436465169) (lf 5436465169)) (node (lf 140203907735727) (lf 1157559254183215118) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7674638256168252850312) (lf 878297595452440606) (lf 1098960780235522070) (lf 7674638256168252850312)) (node (lf 33539064487963) (lf 9297978754052024352796) (lf 33539064487963) (lf 33539064487963)) (node (lf 119311441649815) (lf 7822347327737772490804) (lf 119311441649815) (lf 119311441649815)) (node (lf 135805995245751) (lf 1157540564095877158) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 50031738724379) (lf 7822122127965194256400) (lf 1099008059235991578) (lf 50031738724379)) (node (lf 1056825) (lf 6862999530218191224862) (lf 1056825) (lf 1056825)) (node (lf 6241820701) (lf 9150566947541339553850) (lf 6241820701) (lf 6241820701)) (node (lf 140204578824415) (lf 141301337882706) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 161631296618535) (lf 7822122132363240767512) (lf 129749620686916) (lf 161631296618535)) (node (lf 181425459019851) (lf 9371765736944066543656) (lf 181425459019851) (lf 181425459019851)) (node (lf 1990891) (lf 9150666042126304673878) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 7453124193896525578252) (lf 3162411) (lf 3162411)))) (node (node (node (lf 918828892453707914) (lf 3187075) (lf 747678906567671828) (lf 918828892453707914)) (node (lf 32439284441139) (lf 6641539521041959993372) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948497) (lf 7600959373956556062766) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279994892218925104) (lf 141297177133076) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 46731190542357) (lf 1144021519816441908) (lf 9224317875248083648534) (lf 46731190542357)) (node (lf 4094124077) (lf 8855337961075482624028) (lf 4094124077) (lf 4094124077)) (node (lf 5973401685) (lf 9371783759039157452854) (lf 5973401685) (lf 5973401685)) (node (lf 136905775554777) (lf 141301337702450) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 121506572181645) (lf 9297870661063897497616) (lf 9224281855247157641254) (lf 121506572181645)) (node (lf 1450145) (lf 7822257243650597011486) (lf 1450145) (lf 1450145)) (node (lf 6376087631) (lf 7896161336625625464904) (lf 6376087631) (lf 6376087631)) (node (lf 2105585) (lf 141303753916520) (lf 2105585) (lf 2105585))) (node (node (lf 57727112241161) (lf 9150296712871999160344) (lf 1071965570348154950) (lf 57727112241161)) (node (lf 59928551710733) (lf 7822347321140702724136) (lf 59928551710733) (lf 59928551710733)) (node (lf 1108016365720617126) (lf 1157502079175065608) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375425) (lf 666610814739972110) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 7305658333200028598407) (lf 3293515) (lf 7305658328797149446158) (lf 7305658333200028598407)) (node (lf 12684992653) (lf 9297969744653746339864) (lf 12684992653) (lf 12684992653)) (node (lf 61028197523471) (lf 8043564137036567134252) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930637) (lf 1157516373094875148) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113811198828687) (lf 878304191582781456) (lf 8707809040083765051412) (lf 113811198828687)) (node (lf 135802505322647) (lf 9371702679952213475356) (lf 135802505322647) (lf 135802505322647)) (node (lf 102762089264516544363790356) (lf 9150548926545760272430) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104933028083) (lf 1125988427595989014) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 87421443301511) (lf 963886881576763476) (lf 129749620244506) (lf 87421443301511)) (node (lf 4228341807) (lf 9371909845535072895004) (lf 4228341807) (lf 4228341807)) (node (lf 67626206978075) (lf 9372062982216054931510) (lf 67626206978075) (lf 67626206978075)) (node (lf 9372076526007534436538) (lf 134151224066116) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 86441664369572614550798358) (lf 9371765723749927010320) (lf 129749620686898) (lf 86441664369572614550798358)) (node (lf 118210990497927) (lf 8043735266125826129950) (lf 118210990497927) (lf 118210990497927)) (node (lf 778321) (lf 8855419052257054507084) (lf 778321) (lf 778321)) (node (lf 3490065) (lf 639585920856735752) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110512261243017) (lf 3539291) (lf 909805197034340366) (lf 110512261243017)) (node (lf 131404458745999) (lf 9298059816646293913624) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405532684431) (lf 9298140892434703007788) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135039063399170220) (lf 141296774037518) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 82209907356971112272592904) (lf 1135014318682636312) (lf 1125982378402201622) (lf 82209907356971112272592904)) (node (lf 8120639513) (lf 7527082315773431414812) (lf 8120639513) (lf 8120639513)) (node (lf 1761367) (lf 7896044232040197341236) (lf 1761367) (lf 1761367)) (node (lf 69827109511223) (lf 129753177489434) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 84628054252200188107194376) (lf 7379382255796850196496) (lf 108858631045146) (lf 84628054252200188107194376)) (node (lf 12819226783) (lf 6862963501421172195358) (lf 12819226783) (lf 12819226783)) (node (lf 138003407855819) (lf 9150512904345811009594) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345000124) (lf 945866983227408458) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270353) (lf 9298239956233342550032) (lf 1098987168514752580) (lf 270353)) (node (lf 114912455614601) (lf 7895990182247599030312) (lf 114912455614601) (lf 114912455614601)) (node (lf 1810641) (lf 9372081009808703979598) (lf 1810641) (lf 1810641)) (node (lf 3522847) (lf 945830694041829384) (lf 3522847) (lf 3522847)))) (node (node (node (lf 95117487743115) (lf 3457393) (lf 7748308132271480815636) (lf 95117487743115)) (node (lf 7583703081) (lf 8855401009271242670104) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 9297978763947629002798) (lf 7583965257) (lf 7583965257)) (node (lf 140203773452463) (lf 747686058761961492) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 417813) (lf 954870333990141982) (lf 945838390623371286) (lf 417813)) (node (lf 67624193450011) (lf 7600896313666168111132) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804116164807) (lf 8043744285419708792884) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372063017957968363734) (lf 1071947978161569825) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1286173) (lf 6198817656675055681552) (lf 1126034055449444378) (lf 1286173)) (node (lf 1564861) (lf 6863008537417445982238) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 9298239979323086733370) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099734106334) (lf 1098993765584617505) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 96218610196615) (lf 9371648634557661675544) (lf 137447141605444) (lf 96218610196615)) (node (lf 129206375243915) (lf 8855274917277769089064) (lf 129206375243915) (lf 129206375243915)) (node (lf 893033) (lf 9298239996915272777818) (lf 893033) (lf 893033)) (node (lf 3326251) (lf 9224038646573628030988) (lf 3326251) (lf 3326251)))) (node (node (node (lf 43432789811215) (lf 3391869) (lf 891794094777843732) (lf 43432789811215)) (node (lf 11363716799950966136852) (lf 7526983236581629083676) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 120410953392339) (lf 9371846805035894243374) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445818464107209818288) (lf 1157559254585868308) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 117108525703317) (lf 1144021519950659638) (lf 1107967979624923158) (lf 117108525703317)) (node (lf 8389107765) (lf 7896125283639350624284) (lf 8389107765) (lf 8389107765)) (node (lf 5973385289) (lf 9371846809433940754486) (lf 5973385289) (lf 5973385289)) (node (lf 1153058410180837560) (lf 141303216980018) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 990895282853224596) (lf 7600815242275805528080) (lf 108856349327410) (lf 990895282853224596)) (node (lf 1630403) (lf 9150422816960100646942) (lf 1630403) (lf 1630403)) (node (lf 8523604055) (lf 9150548940839411433544) (lf 8523604055) (lf 8523604055)) (node (lf 3350935) (lf 1157559260491448428) (lf 3350935) (lf 3350935))) (node (node (lf 12416524455) (lf 6715371531134182948888) (lf 1098989367538286666) (lf 12416524455)) (node (lf 130306155323595) (lf 9298086847040151207976) (lf 130306155323595) (lf 130306155323595)) (node (lf 8121032777) (lf 88519813398536) (lf 8121032777) (lf 8121032777)) (node (lf 3506497) (lf 6124994650483552600078) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 13020250246) (lf 3227973) (lf 675618016410648590) (lf 13020250246)) (node (lf 828759099802173576) (lf 9297915701458217795608) (lf 9224480037820018114642) (lf 828759099802173576)) (node (lf 130306155323533) (lf 8855401018067335692328) (lf 130306155323533) (lf 130306155323533)) (node (lf 66527500509225) (lf 141296371826696) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1216014783430770703) (lf 3539325) (lf 1098959680723894292) (lf 1216014783430770703)) (node (lf 16443154581) (lf 8855148809891132719132) (lf 16443154581) (lf 16443154581)) (node (lf 1089988771796639938) (lf 8855364992568851546158) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 16443662547) (lf 88520752922646) (lf 16443662547) (lf 16443662547))) (node (node (lf 116560313385109) (lf 963880284506996808) (lf 91264028819482) (lf 116560313385109)) (node (lf 12685107373) (lf 8043708243428550230044) (lf 12685107373) (lf 12685107373)) (node (lf 14564384981) (lf 9371873831031705026614) (lf 14564384981) (lf 14564384981)) (node (lf 69827243499579) (lf 141300532297796) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 34636696870935) (lf 9371720687753653223440) (lf 130849266237490) (lf 34636696870935)) (node (lf 5704884293) (lf 7896107270340352737310) (lf 5704884293) (lf 5704884293)) (node (lf 14967070935) (lf 9298239987019668127816) (lf 14967070935) (lf 14967070935)) (node (lf 3547567) (lf 1157560360137310318) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926082057) (lf 3457359) (lf 78069889384462) (lf 40134926082057)) (node (lf 1433647) (lf 8855256894083166552088) (lf 1433647) (lf 1433647)) (node (lf 114912858300559) (lf 7527109346167288709164) (lf 114912858300559) (lf 114912858300559)) (node (lf 68726792233005) (lf 1157555955514064908) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7600842271574581174406) (lf 1135014318145765392) (lf 1107966880113295380) (lf 7600842271574581174406)) (node (lf 1107986675685179542) (lf 9371720694350722990108) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 134705007206611) (lf 9298239972726016966702) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028053) (lf 4563673114) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118209782161559) (lf 1135024766928781398) (lf 108856349327386) (lf 118209782161559)) (node (lf 8523341879) (lf 9298239962830412316700) (lf 8523341879) (lf 8523341879)) (node (lf 50033349713947) (lf 9150485882748046737466) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329366109) (lf 141304022384708) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122608365592727) (lf 7896107262643771342864) (lf 1099008059235991602) (lf 122608365592727)) (node (lf 7896134315035445444742) (lf 8855419026968287068190) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 729169) (lf 9372081008709192351820) (lf 729169) (lf 729169)) (node (lf 3490073) (lf 675614715459846152) (lf 3490073) (lf 3490073)))) (node (node (node (lf 900812294652559497) (lf 3473761) (lf 1062927584633618446) (lf 900812294652559497)) (node (lf 8781505959783715618958) (lf 9298077831044803428376) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125297806) (lf 8855247898978539700270) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438094895) (lf 1157536164438687758) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 97316511015049) (lf 900827138327379996) (lf 747680008495218710) (lf 97316511015049)) (node (lf 12416622761) (lf 9371756723147742019612) (lf 12416622761) (lf 12416622761)) (node (lf 65427317907479) (lf 9298059832039456702516) (lf 65427317907479) (lf 65427317907479)) (node (lf 136905775538359) (lf 141304022384666) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 101715094446217) (lf 9371630615761105649680) (lf 1098993765584617498) (lf 101715094446217)) (node (lf 516145) (lf 6862972508620426952734) (lf 516145) (lf 516145)) (node (lf 1810525) (lf 9298113878533520130106) (lf 1810525) (lf 1810525)) (node (lf 115457138711704186634747966) (lf 1157554860163170378) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 12148121769) (lf 6420169582758764707864) (lf 1126010965704917060) (lf 12148121769)) (node (lf 118760746303624) (lf 7379508369780556333096) (lf 118760746303624) (lf 118760746303624)) (node (lf 1777825) (lf 9298140914424935563348) (lf 1777825) (lf 1777825)) (node (lf 3309863) (lf 891787499989942280) (lf 3309863) (lf 3309863)))) (node (node (node (lf 95118293082253) (lf 3277175) (lf 81367216111636) (lf 95118293082253)) (node (lf 16174686383) (lf 9298239960631389061144) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 7822257252446690033710) (lf 16174948559) (lf 16174948559)) (node (lf 9372026984762365821102) (lf 141297176838164) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 417819) (lf 918841538044854318) (lf 1107967979624628246) (lf 417819)) (node (lf 12752224443) (lf 9150422815860589019164) (lf 12752224443) (lf 12752224443)) (node (lf 9076798002144061571270) (lf 9372080995515052818484) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372058511608756486326) (lf 1157562554328760358) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 51129237069837) (lf 7379409277394614468624) (lf 1107976775717503014) (lf 51129237069837)) (node (lf 1548473) (lf 8043600158137004769310) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 9298077857433082495048) (lf 16980353237) (lf 16980353237)) (node (lf 1056895) (lf 1157562557281550418) (lf 1056895) (lf 1056895))) (node (node (lf 100617059360903) (lf 6862900447727854010392) (lf 1126034055449444420) (lf 100617059360903)) (node (lf 8634004080183119200394) (lf 7896107275837910876200) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 958533) (lf 9298276037806919712880) (lf 958533) (lf 958533)) (node (lf 3391797) (lf 76972793675788) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 13355786375) (lf 3342663) (lf 891790796242763790) (lf 13355786375)) (node (lf 19998916652) (lf 7600842268271616311320) (lf 1108019656671527016) (lf 19998916652)) (node (lf 8707854109071898132620) (lf 9298239969427482083368) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846282987) (lf 1157559253780561928) (lf 16846282987) (lf 16846282987))) (node (node (lf 96217938927759) (lf 3441023) (lf 81370840334356) (lf 96217938927759)) (node (lf 65424633258023) (lf 6420223628153316507676) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135158341) (lf 7896161322331974303790) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 88520753217558) (lf 2007157) (lf 2007157))) (node (node (lf 2080579607) (lf 963882483530252364) (lf 1071947978161569818) (lf 2080579607)) (node (lf 12685058205) (lf 7896161312436369653788) (lf 12685058205) (lf 12685058205)) (node (lf 14564368585) (lf 9371900852629469298742) (lf 14564368585) (lf 14564368585)) (node (lf 140204578791643) (lf 115457378631748) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 52231030431771) (lf 7822203192758487072784) (lf 945864778902454322) (lf 52231030431771)) (node (lf 179225630408775) (lf 8043699237328807100446) (lf 179225630408775) (lf 179225630408775)) (node (lf 14967038159) (lf 8043708269816829296716) (lf 14967038159) (lf 14967038159)) (node (lf 3211535) (lf 1157562559697469558) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110510650499207) (lf 3424597) (lf 945833992576860174) (lf 110510650499207)) (node (lf 61026049777679) (lf 7822257240352062128152) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717255) (lf 8043699245025388494892) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091597) (lf 725160913396727822) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 26939175854093) (lf 878296495538143256) (lf 82466727739414) (lf 26939175854093)) (node (lf 3825655849) (lf 8043564128240474112028) (lf 3825655849) (lf 3825655849)) (node (lf 134705007206549) (lf 9372080992216517935150) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135043461982863572) (lf 108862456250394) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 963870386419859607) (lf 1144046259834699888) (lf 129749620391962) (lf 963870386419859607)) (node (lf 12819325111) (lf 6715371534432717832222) (lf 12819325111) (lf 12819325111)) (node (lf 104576584825608357357961242) (lf 8043699252721969889338) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672121417788) (lf 108862456528966) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 999903581619609750) (lf 9371864802941729341456) (lf 1108016358136594482) (lf 999903581619609750)) (node (lf 1646665) (lf 9372026940224896368670) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 9150548944137946316878) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440925) (lf 9076473698983914684424) (lf 3440925) (lf 3440925)))) (node (node (node (lf 111060205011083) (lf 3211631) (lf 1125977980356329486) (lf 111060205011083)) (node (lf 3288719401) (lf 8855364980474223640600) (lf 3288719401) (lf 3288719401)) (node (lf 5436465229) (lf 7379517380278345973806) (lf 5436465229) (lf 5436465229)) (node (lf 140203907735783) (lf 1157554856136638478) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 6493974569610265067656) (lf 1135014318951071772) (lf 82470351814678) (lf 6493974569610265067656)) (node (lf 16711622825) (lf 7822239228152575868956) (lf 16711622825) (lf 16711622825)) (node (lf 119311441748167) (lf 8043699249423435006004) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775440087) (lf 1157533967026012198) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 7969822190145161560200) (lf 6862891436130552741904) (lf 130849266532378) (lf 7969822190145161560200)) (node (lf 499745) (lf 8043564129339985739806) (lf 499745) (lf 499745)) (node (lf 6241869853) (lf 9298122885732774887482) (lf 6241869853) (lf 6241869853)) (node (lf 140204578889967) (lf 1157560357721391178) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1474732) (lf 7379400274593406222360) (lf 1098993765584617540) (lf 1474732)) (node (lf 50033081294923) (lf 8855256902879259574312) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925351) (lf 9372081013107238862932) (lf 1925351) (lf 1925351)) (node (lf 3457321) (lf 5460875833932270125068) (lf 3457321) (lf 3457321)))) (node (node (node (lf 774704907479523466) (lf 3473785) (lf 1071938082556821524) (lf 774704907479523466)) (node (lf 11879653521) (lf 6198817663272125448220) (lf 11879653521) (lf 11879653521)) (node (lf 14027432081) (lf 9150422825756193669166) (lf 14027432081) (lf 14027432081)) (node (lf 62129856946281) (lf 945844442366623764) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5704458261) (lf 918841538447507508) (lf 8781596017478249103382) (lf 5704458261)) (node (lf 16778756283) (lf 7822320292945868685340) (lf 16778756283) (lf 16778756283)) (node (lf 9076798002144061472918) (lf 8855274924974350483510) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950812216) (lf 141300532297778) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736280076) (lf 7895918111459421437968) (lf 1071947978161815590) (lf 85837127663781805736280076)) (node (lf 1515697) (lf 7379535385880762466334) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 9150512912042392404040) (lf 16980353181) (lf 16980353181)) (node (lf 2105599) (lf 141303216980072) (lf 2105599) (lf 2105599))) (node (node (lf 1035927981128999046) (lf 7822131139562495524888) (lf 945864780378947654) (lf 1035927981128999046)) (node (lf 51132458688581) (lf 9298059825442386935848) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577781959) (lf 88520216551438) (lf 16577781959) (lf 16577781959)) (node (lf 3424567) (lf 1062926485121695756) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 11208417415) (lf 3539273) (lf 1071934784021938190) (lf 11208417415)) (node (lf 11068532865974057410572) (lf 7822230218754297856024) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 43435743043599) (lf 6862972516317008347180) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389533805) (lf 725160913262510092) (lf 8389533805) (lf 8389533805))) (node (node (lf 113810124955787) (lf 878285499884830736) (lf 891794097059708948) (lf 113810124955787)) (node (lf 101717107859607) (lf 7895963154052764991516) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327672045589) (lf 9298113871936450363438) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528305913909) (lf 1157555956185153558) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3691241495) (lf 981897981551394894) (lf 108856349179930) (lf 3691241495)) (node (lf 16980091037) (lf 9371900838335818137628) (lf 16980091037) (lf 16980091037)) (node (lf 14564270233) (lf 9298140897932261146678) (lf 14564270233) (lf 14564270233)) (node (lf 9372081034555501002938) (lf 141303082745924) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 52231030431759) (lf 9371756716550672252944) (lf 115455700910130) (lf 52231030431759)) (node (lf 127007486189767) (lf 8855364983772758523934) (lf 127007486189767) (lf 127007486189767)) (node (lf 14966972575) (lf 9298113888429124780108) (lf 14966972575) (lf 14966972575)) (node (lf 3408145) (lf 639585915622244360) (lf 3408145) (lf 3408145)))) (node (node (node (lf 92919001391241) (lf 3424599) (lf 1098956382189158414) (lf 92919001391241)) (node (lf 105015105872015) (lf 7896107267041817853976) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405532717199) (lf 9371873825534146887724) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135039063399416012) (lf 141296773840910) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 44531361882121) (lf 927848735823216664) (lf 1062931982679490582) (lf 44531361882121)) (node (lf 8120639541) (lf 6715425576528734748700) (lf 8120639541) (lf 8120639541)) (node (lf 1098997070630109332) (lf 7896026217641687826484) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1135043461982617780) (lf 141301337702426) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 13745439023113) (lf 6346364587667236257808) (lf 137447141310490) (lf 13745439023113)) (node (lf 12819292335) (lf 8043537107742221467678) (lf 12819292335) (lf 12819292335)) (node (lf 122610245066955) (lf 7822347331036307374138) (lf 122610245066955) (lf 122610245066955)) (node (lf 139105067245757) (lf 1157560357452955718) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 270367) (lf 9298113855443775946768) (lf 108858631045188) (lf 270367)) (node (lf 57729259970569) (lf 7527055300772736909352) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105567) (lf 9150666037728258162766) (lf 2105567) (lf 2105567)) (node (lf 3359007) (lf 74773770223624) (lf 3359007) (lf 3359007)))) (node (node (node (lf 42334217707533) (lf 3342703) (lf 675621312529612820) (lf 42334217707533)) (node (lf 3288702993) (lf 9298113859841822457880) (lf 3288702993) (lf 3288702993)) (node (lf 5436448841) (lf 8043600166933097791534) (lf 5436448841) (lf 5436448841)) (node (lf 132507191861423) (lf 1157560353694859278) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7674638256168252833928) (lf 878304192522305566) (lf 1107967979624480790) (lf 7674638256168252833928)) (node (lf 4094124059) (lf 9371765730346996776988) (lf 4094124059) (lf 4094124059)) (node (lf 122609976631495) (lf 7896161325630509187124) (lf 122609976631495) (lf 122609976631495)) (node (lf 140204310323415) (lf 91266444738593) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 6107160603) (lf 7895909104260166680592) (lf 1126029657402867738) (lf 6107160603)) (node (lf 401441) (lf 7527082316872943042590) (lf 401441) (lf 401441)) (node (lf 8389369933) (lf 9298140900131284402234) (lf 8389369933) (lf 8389369933)) (node (lf 140204578824383) (lf 1062964968028782625) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 161631833489447) (lf 7895909108658213191704) (lf 130849266532420) (lf 161631833489447)) (node (lf 120410416455883) (lf 7379535391378320605224) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925315) (lf 9298239994716249522262) (lf 1925315) (lf 1925315)) (node (lf 3195179) (lf 8781289767206029213708) (lf 3195179) (lf 3195179)))) (node (node (node (lf 918828892453732493) (lf 3219847) (lf 7748380189865518874644) (lf 918828892453732493)) (node (lf 1482805) (lf 6715326497336932417564) (lf 1482805) (lf 1482805)) (node (lf 8855378520966094717072) (lf 7822320302841473335342) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507192107185) (lf 1062938032678469652) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46732801155093) (lf 918841538581725238) (lf 1062931982680129558) (lf 46732801155093)) (node (lf 4094124061) (lf 9298059818845317169180) (lf 4094124061) (lf 4094124061)) (node (lf 5973401673) (lf 7896107283534492270646) (lf 5973401673) (lf 5973401673)) (node (lf 1153058410315284664) (lf 10805379122) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121508719730837) (lf 6420223621556246741008) (lf 9002956955159259398182) (lf 121508719730837)) (node (lf 2105521) (lf 7896044219945569435678) (lf 2105521) (lf 2105521)) (node (lf 8523604059) (lf 8855392028460266979400) (lf 8523604059) (lf 8523604059)) (node (lf 3187075) (lf 137449758998632) (lf 3187075) (lf 3187075))) (node (node (lf 89464347826477860678582280) (lf 9297870665461944008728) (lf 1098987168515031110) (lf 89464347826477860678582280)) (node (lf 44535388872717) (lf 7896134297435675148328) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121098345) (lf 725157614459142152) (lf 8121098345) (lf 8121098345)) (node (lf 3408193) (lf 7453151216593801478158) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1122313) (lf 3342667) (lf 7453232281387094294542) (lf 1122313)) (node (lf 15906349229) (lf 9371756720948718764056) (lf 15906349229) (lf 15906349229)) (node (lf 100949364644900102929465358) (lf 8855220876281263800364) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727060930605) (lf 1157533965281181708) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6420178585566483398790) (lf 900827137522073616) (lf 9076743921558627172372) (lf 6420178585566483398790)) (node (lf 135801968320663) (lf 6862963500321660567580) (lf 135801968320663) (lf 135801968320663)) (node (lf 102762974726248130400632852) (lf 9371909855430677545006) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641320661) (lf 1157562553255018518) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 100615985504407) (lf 981901280086278228) (lf 130849266090010) (lf 100615985504407)) (node (lf 4228341791) (lf 8855419025868775440412) (lf 4228341791) (lf 4228341791)) (node (lf 52232909905947) (lf 9372080996614564446262) (lf 52232909905947) (lf 52232909905947)) (node (lf 2072701) (lf 141303619682372) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798350) (lf 7527109330774125920272) (lf 130849266532402) (lf 86441664369572614550798350)) (node (lf 127008023109831) (lf 9298113863140357341214) (lf 127008023109831) (lf 127008023109831)) (node (lf 778273) (lf 9298140910026889052236) (lf 778273) (lf 778273)) (node (lf 3522833) (lf 8781289765007005958152) (lf 3522833) (lf 3522833)))) (node (node (node (lf 756688309946753158) (lf 3318163) (lf 945833994053369870) (lf 756688309946753158)) (node (lf 855780697969049742) (lf 9371846792941266337816) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131406606491791) (lf 9371927868729675431980) (lf 131406606491791) (lf 131406606491791)) (node (lf 1957999) (lf 78069889245198) (lf 1957999) (lf 1957999))) (node (node (lf 82209907429036952849072140) (lf 1144021517937393688) (lf 747680004871340054) (lf 82209907429036952849072140)) (node (lf 12416639157) (lf 7822230220953321111580) (lf 12416639157) (lf 12416639157)) (node (lf 65427317907539) (lf 8043618184630142189620) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440148023) (lf 141303082745882) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 84122774184073) (lf 7600743184681767469072) (lf 1126008766681628698) (lf 84122774184073)) (node (lf 17114325167) (lf 7527046288075924013086) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956933029675210) (lf 9298086856935755857978) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513899808129212) (lf 1157540566511796298) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1319071) (lf 9372026932528314974224) (lf 945866977925742660) (lf 1319071)) (node (lf 119310502125705) (lf 8855220874082240544808) (lf 119310502125705) (lf 119310502125705)) (node (lf 2105565) (lf 8043744303011894837332) (lf 2105565) (lf 2105565)) (node (lf 3162407) (lf 74773770420232) (lf 3162407) (lf 3162407)))) (node (node (node (lf 112709673787531) (lf 3482023) (lf 675621314945531924) (lf 112709673787531)) (node (lf 7583703057) (lf 9298122867041077215256) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 9371765740242601426990) (lf 5436416017) (lf 5436416017)) (node (lf 131407143362735) (lf 1157516373631746068) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 679957) (lf 963877533244899358) (lf 82470351962134) (lf 679957)) (node (lf 3959840795) (lf 7822257242551085383708) (lf 3959840795) (lf 3959840795)) (node (lf 118211661586583) (lf 9298122882434240004148) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372063017957968363702) (lf 1157555957258895398) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 15944730714125) (lf 6346391609265000529936) (lf 91264028917798) (lf 15944730714125)) (node (lf 1564857) (lf 7379517371482252951582) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 9372026955618059157562) (lf 14832853197) (lf 14832853197)) (node (lf 9445881521099733975230) (lf 1098993768604794962) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 127005338443943) (lf 6198817661073102192664) (lf 1099008059235991620) (lf 127005338443943)) (node (lf 129207314800843) (lf 9150422822457658785832) (lf 129207314800843) (lf 129207314800843)) (node (lf 958569) (lf 9372026973210245202010) (lf 958569) (lf 958569)) (node (lf 3391789) (lf 6124994649384040972300) (lf 3391789) (lf 3391789)))) (node (node (node (lf 43433863553039) (lf 3416479) (lf 945837291111596052) (lf 43433863553039)) (node (lf 12416622741) (lf 7600770212876601507868) (lf 12416622741) (lf 12416622741)) (node (lf 133605092925651) (lf 9298077843139431333934) (lf 133605092925651) (lf 133605092925651)) (node (lf 1153054011731607728) (lf 1157560354097512468) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 117110136316053) (lf 918841538850160698) (lf 1125982378402840598) (lf 117110136316053)) (node (lf 4094009373) (lf 8043699236229295472668) (lf 4094009373) (lf 4094009373)) (node (lf 8120901717) (lf 9298077847537477845046) (lf 8120901717) (lf 8120901717)) (node (lf 2056315) (lf 141303619682354) (lf 2056315) (lf 2056315))) (node (node (lf 990895282853224588) (lf 7895963147455695224848) (lf 111055641018418) (lf 990895282853224588)) (node (lf 1663171) (lf 9297996769550045495326) (lf 1663171) (lf 1663171)) (node (lf 6376054815) (lf 9298122893429356281928) (lf 6376054815) (lf 6376054815)) (node (lf 3416479) (lf 1157560360003092588) (lf 3416479) (lf 3416479))) (node (node (lf 11342766217) (lf 6862945483724127797272) (lf 1062964968028962898) (lf 11342766217)) (node (lf 114912724082829) (lf 9371873823335123632168) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121032745) (lf 141296371531784) (lf 8121032745) (lf 8121032745)) (node (lf 3522881) (lf 675618012786769934) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p30143 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2b5c0dd93298ab605c2993cf8d05c23bfa334c0510c2a1dbc3b98d1d0eea346c3b88d1f0eca17142df8221184a096418082170fc212ec3c18d0f11061a4c2a987308ccf19a42e78666a64b1dbc3ba8d1b0b9216dc1bb83650c7e09142238c5f0c8a341a991c76f06da16fc1bc818115ae38a473e815f1d854c862e2837906e6052c005814ea63f16fc1bc836d02fd4c760bf8ad6a6370db41b2877b05d54c663ba87710c1218da989d3131eb14c5e2f48660a62b17ac1d6531381d23afa43acf830ee61dbc1b683651d7e0bb41728ced1ab21af46aa47bf8bc23c5a3c5c7bf10ea1e2a407c7c9101e0e42988c37706ca006c00a823ea61f0ddc1b28017002208fa986c4df07594c2e00c83aca613158c0bf5307866606c2552d30705f20bd45525307953e0c0457453058ed613e42b985ae875b0df41d6530388d60f0a980d2cd02e14bbe97782068dcb16dc3b786e4a5ff0d942db81b0a59316bc96484a0a5f716bc97d8748a5fb16bc94492fba586210297cc10102f94bde3bf87e704f94bd613181db040d2226444888b10f54bce18492f1838205f2977c269039d4bb60e08309065e0dea968c33725a14bae9628540a5d30b240e652e780fe01f44f152e58d0a176a971c26104494b8630a840aa5bf0c14173527d845249f2959c77525654b762b2840c8d031dd43404a0f93da01ec50752db8fee0d6a96cc11b1445087610e81cea58b1214243868d0a892e0e5c1807f00fa2d225c1cb8300f631d294ad2c506b50e7637092950dbe17643458007073a13a20d6c1bf03594b5e1be8399000d1b9622184490c22198a370c6e10ba21b9296ad2c30f554b4e3c3884ca5a3076c15052cf8f0221aa966c5af0f5a21fc421449d8a9215cc24e52cb838215b4036817e893b13d423d85af093a4b26421882d90fe20b2424c785109216ba963c5b308854b163fa92c391162222960c3d70a814afe43f87e6a57b081c00d83c8a57709f41ad87e710fe1fda95cc5150df54ade2dd83caa56b176c34284b0a56711c434052b18c1618ea4fac9f70d2a27d2957c1c3252e17141bd52ad82e209f43d792ab90da1fa2954c6890bb54a9e2f985da8293070c0a441ab837e06aa72fc60b0bb5397672e8e5f06f54a962c68540a54715ac3a052a1865e0b9a94fc27f253b07f40e6529b820604242899296a48f0f44923820ea533070c28b814ca52f070c0a6478f8f1e21dc40c52958ba617c42f7801d000d4a4e2f585daa5230c0c943528f810e1f0c3c8c8650f211d363b3857d0e994a362f485daa5171d3c2f486e6874b0df41d252898ece1d32943c7690ab60d6c0b887f710fe1eb2942c76d0ce64a0e1ad885d10be1fea41ac88b10694a0692383d2a4ff4924106527da4ea492692487d6a4f70a1c0e752798eea1dc43b78dbd0c8636e293bc5c906f20ddc03580d297bf1dd43b98bdf17ae18045ee525fa4be0e3a406c83f101949d61148210a4e7001c00482069bab1dd43b98dd48efb1df43ee52718bbe3d82937c3d5248e0842936c77d0f91499e3e48393101f1df4407525990ee1e3a90bc4df003204ca3bdc3650ef6183c3b8876f06da485c92c525f901a20fc3e35217a4be499c29e9216a4cf0d943bd860f0ee21dbc2df85b706da499c2a0526b87623c8268cc7750ee618143038d189bab18143038dd4a4bf1dec307925ea4cf1a3492e525985ce1c6240dc86510351dee92c877b24bf497c3429266a4d33dcc2f08f1ea4cf3bfc2ef8ef89a0b191c3218d04a4cb17dc68d5263879249860058006a4b3496490b525f8ee21dbc92a525d85ce1c5290bc0eb242d496e11781d8a4b31dec92bc7710ede1a3492ad23b0e29494e1468e9aa4a338941f98f16a48349047bd524f8ee61dc425586aea49b00bc06a524b818a002402480a2a49348840ea523f8d8232b2610c7750ee248fc61052478fb648c641f881c9ddf0054003477b8ee21dbc2ea860b0c2648ec38b923d0b7e16dc2a0851b03a20d941bb82410bae17542e78eef1d7e3dec115924707aa20743bd87db24620b7c77d524783a21dd43b7837306ca104c20d84151c9e3ccc00a9239075a3dfc26f8e9505520a4c62c864118bd491620a83d5072648b440c4eefa47a07441b2837704823bbc920c5e51e3148e63b9876f09ba1b72777c5bf0a36175c2ea85cf0ee61dbc2e4822b24821de43e08809109e491436f9239248e3ac42058f0707e23bbc16f8c62a48f10540ec864b0c920e4c33786c11ee948e62df85b70a82491c3b787730dbe146c3b8924908fa1abc3ba92390bc63b0c7b98e991dfe19bc14982df19dd492611585c90b8a16dc924800f002a111c1e583a4a49349043bc884f0ee217242df83ad08260f54324881d0ef61f6c106923f0c3e102c63f52478b9216dc00c84df075a04cc2238097000d491611592410ef21f04921c28b03b149063eb8819041a0f4c91fc7750ee218843138ca6a47b3d1c2f28f089843308430e8c1ea4770d941b682e6a4733dfc2f18f8aa46f004400352358bae48ce0248009000d48c690e8f7aa45f0124003522d90ee20223ecc8650fb148ae10a83f5185d48a626f848aa44f08ac90e922583b2488e3eb922190ee1f0290fc415072548761158210a4370ec478c521984563dba90bc0e71d6d485607580e31daa0a7c746521388ba09743028672a42317242e283950781) (q (ReplayFast.packedGroup 6 0x1a5465c80ff097539fe3b787751a361dcc68e841919fa180433487711cfe347a263c68f0ede1dd468d87731a3a106467e86010a0619a43b88d1f0b9216fc7b4861f0c3a3094680841100a201ac036899d15ae4d1c2634e7f984a187c7b44b6d8ede343c2df85c90cd21dbc3b88d1f0eea346c20c8cfd1cfe340420880510ee634743008f690c3e3094035806d133a2b5c9a38b6c9cff18741c18f169a2b19147bd44198832007c683c5c917ab17141e544c78ee21dbc68f83030ab61dd468d846104be06f43b98d1d0eca0de42634b6d8ee21dbc68f83030ab61dd468d846104be06f43b98d1d0eca0de434984ff098f1bcc434886b0efe1e043d68799108a05bc05f85af031a01e497f8b6c883317242e283cb0ede1dd468d87731a3a39fc3018bd50cd21dc468f8765267a4d0401e803b145626740dd850508c24cec68085570c3a4c7402880c30f2e1e643cd879d0efe1e043c1878510421e8c423886107f604ec2d786710832341c9088d150dc2131c7bf531d8ede1dd468d87711a3e187433485bf06f20db4712805526394cee3b787751a361dcc68e8e7f0c062f5401d899d007a28ac9a0933d0cd217242df84110ede1dd468d84610ee6347428281bb0b7e0de41b6805101861e643cd87810f061e8c3fd8847027a04ec076819502fa2b5a0cac10d0ee21dbc68f87650b6e0de41b2855b060616bc1ad8195035e2db273fc6690ede1dcc68e87751a361dc468f88fd0b9217142df837906e64d0c30f861d184a34049a4934508161044025805100d601b44ce8ad7037a097c2ad83030d221e5c3bf87ad02de05c40768e7f0a0a28ac99d926102954d263b787751a361dc468f861f184a1dcc68e934785760adc5ea81c719714d16703876f0ee6347468784ff0ee2347c34987650de621bc3c187cf0eea346c9a1861f184a4cf47b981f90d6e071c5ea469180a201ac4ce81bd0d214d0e3348f68a6830aec15e8bd5007a28aa99ec25d04be2f5401d899ca67719a43b787751a361dc468f88fd0b9217142df8373252e0f0c70480190c3e18740038c251a02019420853399a0218747b44e7f8cd21dbc3b98d1d0eea346c3b88d1f0eca17242e285bf06f20db407684bb02fa1a3c56b86f3266a057c435861f0c3a1e046128d010f321044035899d04be1a4623080c28cd339fc33486150ede1dcc68e87751a361dc468f87650b8a16fc2db86390c6e1a4499c85a10b4e13e427f85051a2a343c51584b109661a3c07e80ff15ae1ac418186830e6213ac43e813f0efe4cdc42c899d04be19d299cc6910ee21dbc3b98d1d1a3e17142df93390d1e1a4c2588d0e9e7f14ac79f5339a67203b473f86150ede1dcc68e87751a361dc468f87650b920de41bb933b15ae06e42ad8303266a1cc41a882bb057a21f44428bd514561dfc3c288590f6619d40b8845d08c2014467e899d007a035a99dd33901da1dd43b886690c6e18e473f86150ede1dcc68e8d1b0eca4cec379886910d621c43bf87810f0a21f442d87a7267a28ac0dd813d003e4cdc4ce933f84be118433a533d8ee21dbc68f876501fa03ec6878cb90aa60bf4398533b857a0adc51580fb19714ce634887750ee219a431b86390ede16fc1bc836d26724cec56b806d03014cee73f86150ede1dcc68e87751a361dc468f87650b8a0de41b9855b06061cc499a887d06a20aec15e877f17aa28ac42c814f0cea00f422e8cfca6731dbc3b98d1d0ee2347c2e285bf0d1e1a4c25a8d0ea66b0c0c2ad86f30e624cce434923590fe21f2348c7750ee219a431b86391cfe18543b787731a3a346c68f87650b7e0de41b6933517aa0aec12e933301da1a4499c86f310d221ac3bf878110fa216c33a85a308c21cc44ce830300d648d299cd33301da1dbc3b98d1d0b9217141bc837309f2140c2828d1519fa28ac0a584df07811a463b8876f0ee634743488d1ea66f17241bc837726714cce3b287710ede347c3b98d1d1cfe11e499a8bd505764cdc999533980d6035a99bc69309fe154c379849f105a21a2999c7711cfe1dbc3b98d1d1a3e343c73a84ab26654cd63ba87710cd218e43b993350d0e071c35853358ede1dcc68e87711cfe347c999c6911ee54c964368880a4cb1e1c3d4523583022b5a73fc76f0ee634743ba92648cd31dbc3b98d1d0ee2347c348866899eb39fc3748e748cd319a4305860d0c2a1dbc3ba8d1b0ee2347c3b285c90b8a01441108c252666096418082170fbe1f843bf878310b2220c39885a30ce24c9491a83ca8cd319a467a860d0baa18543b787731a3a1dd468d87711a3e1d942e485bf06f20db40c08ad70ab60c0c398887d0efe216499186af25ba18f468081c708b22f5412e86030ce919a667a85d50ede1dcc68e87711a3e32e435886950cd24c8a67ac6150ede1dcc68e87711a3e1d940768cf51972073c34a82fd056e18b413e8d010fd2155c3c088810e6133d699786690c1618343b787731a3a1dd468d87711a3e17241b6836505d233d499386931a1e4b7431e81c717aa180c99853338ede0d941b682e919ea1dcc68e87751a3633f430093319df20b847bc532f8baa4cb63b98771050e1ac2995c40d0c791ec60aa87051d8d19a633480ed0c16014430a876f0ee634743ba8d1b0ee2347c1b68365044230940e782590602085c3f082e90f0633d43d893270d26343c07f81011456) (ReplayFast.packedGroup 6 0x1c081806102fd07861438d1c820301d43b785c90b8a0ddc1b9925310b24d1c1e58a6b0202078400d820719fa18747b48f171c123b6c0fa83b717e1078614381e082031dd43b886370baa04020f0c00310b2494c5358947268e000403a87750ee61dc42e485c50b6e0de41bb837306ca347435b84ab1ad2081c0f281dd03c24cbc00b80130bb61b940ca84e903661a0c1f38ba51efe3c841f88f4e9ad317242e283cb0ede33f46b4861d1b4a3da474ac60317e1251e2e485c50796251c5044a6b8ee61dc407e80fb0d6d28262e485c507961dd43b9876f14d229ac6d28a3e928f1dcc3b785c90b8a0de41bb8373002a006c00c80d5040e4a5c4a38cfd141229ac51f8603004a381a5d2c7750ede4d245d28dd902223a529a4c7750ee61dbc35f81151bd23a5630e8e94a68f1dc43b785c90b8a0de41bb83732682005400c80d5252e270453693458ee21dbc3b98ded0eea37ac2e485c50796363430093438046381a9a0c7710ede1dcc6f687751bd617242e283c31b4a363242cc00b001e003492980750eea1dcc3b8876f0b8a16dc1b983650202175434186870c6e139c1548859032a30cc998d2f90c3a37a4994c6bf1bb14be63b987710ede37b435f8dda82031dcc3b886b102021aba956c6211885494e956828724a6040a956c37706e60a1c94d81cd002e081a939c2870211494e01881cc97231dd43b78b909f1b0ddc1b9836d06ca003400b92ae9b4b18043488f151b470ecc7984d698ee617142e483c30ede362c5358c13004e1a4267ec7750ee61dbc6f48a691822362430380271c0d30ce78092531dc92fce2e485c507812e4630e8627188126be14f86e090b33bec1b98365001a002c76d82a11d2a0a340ca47e98f0e1e7a3f3c00b054119a60108e06832303b40be40758ee61dbc6d287751b4601d45f9860319fa3e3203ad27300a21dbc3b98da50ee2369c3ba8da30eca01d46b4850308ba18040c88c33038e334c34a82fd056e1bcc434877f0fce09f40768f7304b31dcc3b885c50b7e1ac435b86870965064612c861f10b101d693980510ede1dc46d387751b4601d400f803b135e06f412f846101861e5c3bf87df0322334c0e38c330c3e19a20c8c76f00ea00f4524803b135e1dcc6d287711b4e1a540c84075a4e61dbc3b98da50ee2369c2df837906da1fa434a869319a636640e392f90b920de41bb807700ea012406a47e9a4e601443b9876f1b4a1dc46d385c90b8a0de41bb83730fd226bc06a804917222c0c03a855b0606071c66982b71b4203b407993309b4306e49564b9186f249cc67e876f0ee2369c3ba8da30b7e0db40338c330c3e3df45c881ce8fd349cc67e876f0ee2369c3ba8da30b7e0de41b680ab0fd2071c61980770c3e3df45c8c28702f91fa63ba876f1b46118412f81bd24e601443b98da50ee2369c3b285c506f20dcc66982fd056e0644524814f01da09f43f387e90efe1e043cb87f70f5e02fc1ad8b9126522c0a5c8c0790ee61dc43b7837901fa4bfc35b8b9103163b0a0c8c76f0b7e0de41b6819101da03cc6d041918ee61dbc6d28505056e1dc46d382fd0eea368c230825f037a49cc02887650b6e0de41b2827d0fce1dfc3cb87a10fee02fc09c835b00f204340c881b3172149ce67e837706da0894939533d8a0a04f295ec5c90b8a0ddc1b9803525794cee00d8206a4e74cec3b787731b4a1dd46d192730c0235a43018bf3267226bc67e87711b4e16fc1bc836d1866187c7128f7d00a62c0c93d8180a6771dbc3b98da50eea368c93986011ad2180c5f99339135e33f43b88da70b7e0de41b686950d26334c6cc81c718663094581810103014ce62e4837906ee00ec06b5337851e1dec7c75331829e2922991cedb05464c761478194a4e733f43b787751b463e363b88da70c2e3da273fc7151ef134d627c86f299fb1dcc3b78da50eea368c3b8836d06ca18f467e86370c16071c5f982e90c064cc469a4e038c063dca67ec7710eea1dbc3b98da51b4e334c68e86950c6e182c3068cfd1f1936860be8b029a3b1dd43b987710d62175431b4d1b8f5a21fc3d04d018f06217267ec6ff0ede1dc46d385bf0b6e0db41b282ed0a8a34d43828da0984b0574109861f00a601dc7124b6d80120112348c6911c05204e42f8812933b088431c46919bfe0ec470344c78026001a20cc37706e649ca0cac7750ee61dc43b787650b8a16fc68f8d1b1a3a106467e845d0a0618045b684c71a0228ac0dd82bd032a309412c861f0cea216c3c087a3133a1a4409e499d9cfe01443b78d011456106467e85c906f20ddc00f802301ae267273fc76f0eea346c20c8cfd08ba1dcc68e86010ee2347c0ca8c250c3e1d9412c88598cea21643bf87df0cd30c0410b41958ede1dd468d87731a3a106467e86010cd21dc468f819526711a4607684ba832b1dbc3b98d1d1a0228ac15e81bb083233f428187751a36117473f931d00da01ac56b899d04be1a443cc879b0f021e0c3d187fb108e065409d531d8cd217242df8410a5ef1e1c3e94e7f8ede3404515841919fa007c0119337133934065b6876f0eea346c3b98d1d083233f430085030ee2347c3b2931d1a0203b407f8cb905fa0adc37992f710d134063b787751a361dc468f84c70cd24c747be861d1a0239fc47e9321000e0194991531d898e2db43b787731a3a1dc468f85c50b7e))) (q (q (ReplayFast.packedGroup 6 0x4d3a0b7c229195102ee3b78775137e05bc2db800906ca0de400581b3175e0034007812314d20ddc11f8ca900f602ec71d8e33045629ac2f48e5281771dd43b7816f001a0ddc1b28009017600d46c4823f1952003c74a87750ede1724372866682df02ec3b7877502de1e040cb4dbb802610623c0d2bd017505be1bb8373267502ee3b78775137e00040918a6903760144608802104b64d4467e93550f021e6406180bb08aa01e46dd92d702dd4d56010876f0ee61dd46f482bd0a0a06ec2e485c50f4604ec08683c900021dd43b785b706f20d9496b80151b7637e40d9807d175d4d4609185c90b8a003c1e08046a5c306ec09e80c325231e8c43687989efb005400480130b9217141bb8373040e0f2467e4a6b8eea1dbc2e285b706e60d9427782a91bb204540ca48318f0a20c20cbc6911b1105be3b787750b920ddc1bc80d5137e171422f83c31b11048e02887710ede1dd46f587731bd21d942e4837906ee065c0b79321023a002c0918125002229ac0768baf032a1b846ec80d5165206dc159832509f215fc35f89bf0ab60c0c9489301017238420b7c0510eea1dbc3b88deb125e1d942e485bf000e05bc024804b1efa03b459481b90ab60c0c0b887b30f0a22143f893570e624b8408047f18ee21dbc3ba8deb0ee637a434986951b9a03fc67247b78f0e1fc20b7c197021a01443ba876f125e0de41b68365000e01240258f7d25fe2ca45d7935126b206540938dd90afe4d540b74789845a3b7a0b7c7710ede1dd46f583030ab606e43b2836d06ca05bc3d587b30f121e143db8885033a1cb418f86ff05da357a9acc7710ede1dd46f583030ab606e43b285bf0b6e0c949ac816f0f561ecc3c487850f6e22140ce872d0af21bfc2a28ddea6b31dbc3ba836d06ca4d523f6c88b0fd94d5e3b7877506f24bfc5d7836d06ca3b0c9aac15126a70b9c6af53518ede1dd43b88deb0ee637a41b9836d0d1e1a541448ce494d71dc43b787751bd61dcc6f4932101fa29ac6e6869326a1065e1bb837306da0d940cb92aea6a31dbc3b987751bd2048c09281950dc2376435f8f8a9efb1dc43b787751bd61dcc6f485bf06f20db4031806102fa01d431e8101188203f43138dcd0d263df20cbc7750ede24bc3b98de9032e001c0188033023a00249a7c947175e4d36748934b9c9a4d260c28eba832f0de41b985c5029603b43b8876f0eea37ac3b98de90b6e0d9402481b3175e065c59480fd14d6018c0308dcd00ea18f4620869304ab189c7be4197836e01443b8876f0eea37ac3b98de90eca0db42ad830302e21eb43bf87f7269231040cb8c11057609541ad8325063e06549508d5e832f1dbc3b987751bd200f401b8d89137e095c0cb53498ee21dbc3ba8deb0ab606dc02881710f5a1dfc3cb8049003e0ddc1b2805d00ca26fc03a845b0186094412d8ca9182207fc11f41978eea1dbc3b88deb0ab6117c3b285030372210c2d7857f1bb21fdc3cb83030b8a0dcc06180bf003e008c0cb8a6906b64a5c159812703294d1e3b8876f0eea37ac3b285c90b7e16dc1bc933100a20194031804900be012c6208b2925fe26fc20583010ab62ebc22f93471bbe15143058638a68f06e40a98579259b4b340b753318eea1dbc2e485bf06f20ddc1b6840d07b601341ec8ddf01a605fc97f8dbb137e2ca45d7807d02a638da996c61508214c9642587a69d2b369474a83b12433486476c4e959d9e08ac79a4da59e3208ac76644c7809a131a6c0c7750ede17b411d866294133cc47a184151edd26ae093929682e30c0c0b846919b021a4478383b51e29251e3ba876f135618044a349ab8eea1dbc74a8d888cd317142e483c30ede28240e38cfd1b4a26ac5f886030cd14c8e3ba87710c714c4e78b8840a55b16bc3d1886d1089494e02492fe8f071e0c3cd4f59801206ca41ec787107904762db837906ca04740d74f1791161eda6d1d325105d35a629485251d69216609e8d1b02e1040608087710ee61a9614386b6820301d43ba87710ede12ac08085d7125e24c431b861d26250406996885902021a9443ac1ff03990fc63b9876f1b4507861488194820307842558859020201d43ba87710b7e0de41b68dff032a4cb42ea86830d4a18dc43a8b911ad204fc1f84d698b8a16dc2758d69186538263b9876f0bde1b7a6ffc7730ede0dcc1b282a105461a0c2f78da389ca1b720f0c5c90b8a0f040f04d1d827e04c20f0c4ab10b201d43b987710b8a16dc1b9836503c20a1c0e686b103fe1a0c15184e71a3a21d40ca8d691eea49ac79b4d698eea1dcc3b7933090b301d442c8d691b0207842e285c907861dcc3b882870d6e1ac425586831a39360634883b71b4534762db85c509ce1dbc68e8d811e663d642608f7e9ad321642e285c9078601d46ff8f071e2a0ed468e81e11e2d34763ba87710ede363430e8d8897231dd43b8876f17224ab46f548759df63dfc1b983652645216608080750b9217141e581e110b221d45d2c2870399251e3038c1090eb0ddc1b2836d06e64abc535837d0d1e03b43b987710b7e16dc1038287039e17cc35b86b1075612ac3418685024e065411280510a86251c2ab8ba50c3a3d647bf8f831d7e14a443a4ba58eea1dcc3b78de91652339415983031b41251e3b987710ede37b46738de5165a0acc17d854f1b4121661be85bf06f20db414381cf07e3) (ReplayFast.packedGroup 6 0x4ccc37740bd81c202ba059c5c90b7e1032058c0591c4902be3ba876f0ee237ac3b98de9060602bc3bf887d0ab61d9405886150e621a4c6e6872f0dfe1a3c3d681b90b8a16fc1b68365097603b4174816d05ca357a058c02d0b9216fc20887750ede1dc46f587731bd20dcc1b680b10d1e1a5467280b3016b03b414440b38ede1dd43b88deb015e1dfc03a87ad0ab606e4016837706da05c402c8225188102c63b8876f0eea37ac03a8303015e1dfc43e855b0eca188c39840af8ede1dd40dc802d0ee637a42e485c506f20ddc3d080af14d2141415e813b003e035c4df802307963622057c76f0eea02bc67288690ee637a43b885c506f20dcc1b280b102961fc407f8e991b9a13fc05982b3032a0a9434186ae81670de41b985c502961fc474c83650ede1dcc3ba8de90eca1bbc35c82a5032a1fe4343924e816321a4016876f0ee61dd46f487650b920de41bb80b31bb213e405889bf01ae1b9409f803718220aec7118e750de2057c0cd40b18ede1dcc3ba8de90166376427c80af19ca210c3dc87711bd6156c0dc802d0eca02f40cb834505760acc60881950246047c09f8baf0afe16bc0d080b5016237d20cbc8690ede1dd40578ce50ee637a40598dd909f202f43fb87711bd60c0c0dc876506da0d941ad81970fe21bbc35f8195023e2ebc18f9352832f1fdc0dc87710ede1dd46f583030eca02f41ad884326421dbc3ba892f000e1dbc3b987751bd213e43b88deb0ab606e40168765032e2ebc2bf8d070b5d065e3ba876f0b6e0de408f819506360c8c6af8ca9012a4c1a091c37906e617140a7801f0ede1dcc3ba8de909f2210c3cb87711bd6156c0dc8765007a362422f85af018215fc03c92ff175d02ce3b78775015e33943fb87711bd60c0c0dc802d0ee637a43b285c906f20ddc0908127175e0654159832506b6048c09f80d7016626fa091c76f0eea02bc67287b9037200b43b98de90b9217141bc837706e6053c05e89bf01a61b9403c8e751c46057c0cc40bd8eea1dbc059c25b04ae30440e38c40815f1fdc3dc87a10ee21dbc3ba8deb060606e401687731bd21d942e4837906ee1a5415b802f14d202f42cd84f90a0637646c481230242049c5d78195064a0d6c0d0807901a626fc05780b2824700b43ba876f125e17141bc837706e60db41b2814b255e3a640808033032d02be3ba876f0b8a0dcc1a3825b015e30440d0803d175e048494b40b38ede1dd43b98de9017a140c6c484f91bb2166c3d0802f14d20adc3fb87b90ee237ac18181b9005a1d9470c8121024e2ebc0ca832506b6068412d80b3182200f46fa40bd8ede1dd43b98de90f4200bc53482b70ee237ac34a827710d21e5c0dc892f0eca17141bc83730de6048c076814f2642007c00382550dca26fc6ef80bd0185377e0168d0788b64cc403a40bd803e1dd43b7837706ca096c1288c11195200f46c4845f10ea02f403c823e8dcb00dc01c894684ab0de41b9876f0eea1dcc6f487a1005e29a42e2812301da052c15b87711bd61a543b288690dde1fdc3dc8303037200b42e4837702be066c6ec8121024e2ebc0ca832503320d6c03c80af04a9066e42187b90ee21dbc3ba8deb0ab606e401687731bd21d942e4837906ee1afc0ca811f175e15fc2d7819b00f202c412ac0d3137d048e3b787730eea37a415b87711bd61a543b288690dde1ae437987a1005e29a413b812304b239f2091c1230ee21dbc3ba8deb0ee637a434a8277005a24bc1b9836504aa3a6435b810109564cc43fc8007032a3e3415042558ede1dcc3ba8de9005a24bc2e4837906ee0dcc09f80d7137e015403a8d07128e081c00b8197a662001a091c76f0ee61dd46f482b70ee237ac34a83030ab63682017c2b7037214140798138805b1dc43b787751bd61dcc6f48051024629a40dd8505057a00bc6728255005a065a12ac7710ede1dd46f587731bd200bc67286950dca2ebc0918a69057a1414028876506e60d940868111032a0a9435c86ef10d21dfc3d68255005a2ca212ac1bb0ab603cc0b8402d8ede1dd4016892f0b7e0de41b6817d000e1dc43b787751bd61dcc6f4802f19ca1a540308063188218f403a810104a933d667a8e7c8f9f1e943c0c85f0f9d00be01787810ede1dd40168123125e17242e283cb007e072c02e800690b306ec42c4cfd8d720a923c0c02d0246011467e402f805e07fc0e387808ff31dbc3b987751bd217142db8e9b09d64ca23efc6870d5d1e063b8876f0eea37ac62083010dca2ebc017802d0ee637a40918a69057a14140dd8051125e1d942e485c50796362434885f307521e040ed8ca9065209341ad87f70efe1f7c10b8b9100ea4d1c00347818ee21dbc3ba8deb06021b945d7802f005a1dcc6f4812314d20af428281bb0eca06540f88111064a1e044df825700460d6c09d87f914d721b43d147818b920de41bb809301a91b9605d802d0ede1dd44978006832f2ca42ad80f302e2346c09c416f8ff20d6a05dc37924a500be01687750ede24bc00387750ee21dbc1bc837706ca012405d823f25fe32a45d7807b137e017c02e80750c7a2e440178eda81771dc43b787751bd616fc2db836d06ca01240258e3b0ef60bb42a28e591abe1c146ef402f8eea1dbc1bb836500f208fc0b7402d8176048c7be876f0ee61dd46f485c90b6e0de41bb836501aa002c017802d0366)) (q (ReplayFast.packedGroup 6 0x8c20b5c7710ede1dcc6f681010a0a0af400f8b2d03721a3c49887650de621c442587a7027605ac00383a38ee21dbc05d804926962ec20b5c7710ede2cb4032877e8203007c3b8876f165a06e4032868f0ee637b4016876506f217242e2837314da052c0b583c1007200f405789c1182a014412f84610c060aec06181010f3a137c4258ddb10e234d20b5c0650ede1dc43b98ded005a36343008e7501b63aea080c7710ede17142df84b30202373a08ecf430a823aec2938de4820339d478a84911ea9019693d87730ee21a9408e806502021dc43b787731bda24c41bc85c90b7e0ddc25584110c5a05ac35885db01fe29b41d1852d0022002c06986688a5b1dcc3b8876f0b8a16dc27480bd1a3e1b843fb43a38ee21dbc00d80190bde37fc1d187f71a3d05ae255811d0ee21dbc1bc85b706ca1a0c0b58019002a21f40d98bb082d71a0c255811d0ee21dbc2e485c502d62ec443e800b083f0f0c205c6911b1905ae1bc85b706ca4d040058f58823b019408087710ede24c42e485bf08221034316811d000d04963b8876f1262001a08ec7710ede0de42df85b706da0d9402683db05ce06c40bf8d650e321fc4596406582021dc43b7893100ca001c080840b005a1dbc3b8806b1382118412f806d165a014407687731bda261c1e6802d08c206f43b8876f0ee637b42e285b71f1a04745d8841f1b7a0f5c6f2854f0af2054c0b587ab0f6a222c400883b109a14b498284791bb60e8409284e8883f00b4230825f037a1dc43b7837706ca01f42c180bf0f2a222c411841f0c7e19141208cae930f29b415e850525c2007c9a2440b820217242df8221081521f63b8876f0ee637b42e285b706e60d9427582a51bb6065435f811b1d3505c62ad817110fa1cc24c1c4df025906663ba8771033201d23fbc7710ede4be43fb8dda925f156c181873102da21f644287b390961eca402c6830bb51fde08a8e9a8fab1dd43b885cf0be617ac31c8edf1db219bc76d47798ef22c94575815915191de63bc8b8102a635623bfce231d76057c73a40af815e0f761be800685670df4343922884b31f5417282df1e0502be347876f0b7e0de41bb836d06ca05fc159804d015e0f7411282e70ff2066c3fb877f0dca025412c8b2515d62a340ac87d484b30db41bb822506ca0b9c3fc819b0ede1fc46ac8b8102a63aec12c878c8eff0db41b282e70b7e0de40bf802d0eea1dbc11386670efe21f46a086451c4e2014760487d8b7e0db41bc817f06ca0b9c3bf87750ede089c333802d0faa05546da86451c4e20160af8e788eff1dd43b782270cce00b43b88b2d161a2c9457586450efd1fde1b6836505ce01343fc819b00f21dc43b7809701321b943fb8b2d151a2c94575870510070564763419b8ee21dbc0cd47f98ee21dbc2df85b70a8a1504305868d0e291fde1b6836505ce18543b8876f0fee066c3f847f783721dc43b787651aca35645c0855b06061cc42bc832902a6067e443819f0f0f1e1c3de47f18ede1de43eacec705c23a921eec2b3009a16fc3ba87710b924cac02685c90b7e103c03a8b9124a23d1a159c5bf06da0de40bf87750ee217241bb836501a60acc027827707b60f641ee8785048a1fc431c87d48fe316fc1b6837902fe00b43b8876f0fe22cb430f8aa68fe30de497f85c906ee034c01687710ede1fc430f89c1195e36f4029807f1c291fc6016876f186e308c5a18c3f0c8a054c76047d586ee0d9412285c906f2034c3b78e251c9e3dec1168993156a014c61142778eea1dc403a863d172209da3d8d2830ce91e3601687730ede358c3018be08ef305540a88bac84b317242df840d0202071c12c42b386fa1dd43b885c90b8a0ddc1b68365009e0894306863707b21e1412282b30be60ea40f6877783fe0f2a159c5bf06da0de40bf836506ee0b9c02787750ee20894306863707b61dbc38c83d90f0a09143728dff032a0acc0e98edf045a38ea159c36d06ee0d94173876f044a013c30687750ee218dc1ed871907b21e1412285bf06f205fc37283ed04260df43b982b30d6e09640e686b1091a040c2e883a9007a04d41d78776856717241bb837901a61dbc0e382b313051b963b786e515691dde6d28389100620143bb87790faa1e343d6822b0052382a3d6cee71d420b9410742b386ee0d941b68225009e18343ba87710c6e0f643c282450ede0f6c1738719050e071c1598dff0f2f17cc0f647858eea1dbc27cc5eb0cc10ace0ca802d04be11840de85bf06da0de40bf837706e60d9412281eb056613e437287851d42057c72e47858ee21dbc0e9822b181a30545f0877f8e0a3e22372c7710ede32bc65187b118e5188e0aa8ec689f31dbc70a8e1d1c5a386c114832385ca31ca159c02d0ee61dc43b78b2b165a2bac54e8b0d156a0acc17c831b0c06191494242778ede0ddc1b68e25044a09dc4ad8059130d09de02a8057154d095676c8f75051e3be2057c5c90b7e1034080402d8eea1dbc2df837906da00b4057817f1651066e3058718833318f45c88e24832f3ad41fa8e1a821f06e409e8d1b02d902f61b98365054217c415240af815e04343b8876f0eea37ac181855b037200b43b285c90b8a16fc1bc8373017a043c534814b01da1fc40b68ec30f6604043c28885265a1cc2087c0af0ede1dd41b285b7021a0de40d7810f175d048e181855b0e5a) (ReplayFast.packedGroup 6 0x5ac07680650ee21dbc3b98ded005a1d941bb8365138206f41f78603182a00f40ff8a6d092e3b8c15e8505027a4b8472a87a7092a212c430840b0ce1125e3b7877103221dcc6f6802d07de180c60a803d14da07fc4e081bd032605f400f816b01da1d941bb83650dda1bac09e92e10f4e1e8c425886d10c21e6406084950ce218fc123822d195d125602887710ede17242df8615263e104459680551b4d0fbe3b78771138206f40c8819302fa007c0b580ed0ee637b4016876507de18fc339885d10c6217c40087a50fa6117460a803d14da0af499e445d857607e21f7ce4d02d604043b8876f06f216dc1b283ef03fe00fc09f81b31d224d245d843ef9ede39343b8876f06ee0d941f78ed88323007c09a838b02021dc43b787731bda00b43b2837706ca363422e86010a060ee440a884b10c239340c889c10086097c0ff86731db2102e31f83ef845e102a0c8c7710ede363408083790b920ddc0698191074704d408087710ede24c42e485b70746001c1d383ab009617ac2234191805a1dc43b787731bda180403285c50b7e3c5425881911b9d0e8e09a802d0ee21dbc3b98ded1b1a1804080893109be001c1d18e9083231dc43b789310706369c02f800682d701943b8876f0ee637b401683790b920ddc0b589c101aa06446c68601092e3dca0c8c0650ee21dbc3b98ded005a00ec24b8e03182905ae03287710ede1dcc6f6802d06f217142df836d032205ac0c08b2d0976125c6e78f731cfa38a407c860300a6339c60a81c7188505ae00f802d08c2097c0de813507161dc43b787731bda0144061879f0f36200442f884d102e1e940b58d8d0c02140c1dc416b803e04d408080650ee21dbc3b98ded005a1d941bc85c50b7e16dc1b284bb1b9e13fc1f784971caa3dcc78f8603092a30542d7803d14da05ac15e862d0275125e3b8876f0ee637b403285c50b7e12ec6e7837306da1a5c1448ce687df39f47338cf5091e17bc1dd8e70832304d40c880651cfa1dc43b787731bda17142df837306da33d42f7828919ce1a5c6e784b507771a2c91c41918ee21dbc1bc83730b8a053c53680650b7e064459680f50a5904d62e481350ee21dbc2e2841e83230de42df836d032104d63b8876f0ee637b401685c90b8a04d430083c11b190e760bf8b2c8327007c03287710ede1dcc6f6802d06f217242e285bf06ee169c2d1846108b227046d380d3007600e4035806900a230545368c43165a0aec17f885901ea19a209acbf3026905f601687710ede097412f8c150076270209ac01f00ca1dc43b787731bda00b43b28d8d08ba140c0be813514da04fc7b98e4d1e6239d40c983bb102a212c430839d0ce6484c12f8c15006e27021cec7710ede17242db863f083a11246de419380ca1dc43b785c50b7e126429641358ee21dbc3b98ded0eca0af46c68503003e05f408681bb027600b422e87a9100221341bc85b706ca04d42d7819303622ec20c9ce4d031a3aea09ac02d0ee21dbc6c6845d003e1dcc6f68503021a06ec15e813b0f52200440b83bb026a040449883790b920ddc020800701a6017c0258da707de3d0a0bec7710ede16dc1b2837903664d345d8410180ca1dc43b787731bda00b43b283790b9217142db83650202363422e86010a060e7400f800f001606cc5d88f731c9a3cc47488193092e29b401580311382305412f807d057636f4224863f0ce6217442f886f02fa1bc224bc1b70ee21dbc3b98ded0a0600b4300845d00ca1d942e285bf0b6e0af40898ddb09de1ae4378886b10e221b442588450f4e16bc09e84970cd303b4296c4bb1b9d05f635c84c902f90e7601687710ede1dcc6f681011b1a18041bc85c90b8a0ddc1b980d513820e7400c814d268629b2205c247195d0e763b78771081604062e485c502020e641e481010cd218fc1cc802d0ede1dc41ce89c108c2097c0de87731bda1d941bc85c50b6e0d9400f800b006a00cc0d98c1514da2ec430182bb0a0a19cc42e885f10de1e94378813b0d7214b2080c76f0ee217242e28dbd02021dfc00c83c88eff1dc43b78dbd02020e744e083790b8a16dc1b98365029a06cc5368bb100fa37e401092bd18290406080802d08a61dbc3b8839d1382097c0de87731bda1d941bc85b706ca007c0058035036630545d8860300fa19cc06088610d4b212c3ce439d86f217241bb924c820300043b8876f005a1dcc2e285b706ee0d9431f8645195e091c7c681e7002e003400d8a6d1a3e0e7408046698b9216dc1cc8448817f097c23080be8c5b06cc0c98bb08a5b044c0bec4ef1bb505ae3b7877114da24c41bc85c50b7e0db40be8b2d01ea373c25984df000e02ec096410189de1fda032c06506f216fc1b6817d02d61dc43b787731bda040401683790b6e0d94007800b001206cc5d88bf31b1a18049a6416b8ede1dc40328101264229b43b8876f06f217242e2837707964d146c689c10d22005406a41018ede1dc4032893106f217242e2837706e604040a783cb14da36349a28691138202bc91780d482031dbc3b88b2d03721a3c3b98ded126200b43b285c90b8a0dcc1b2801f02020af4282816b0c02180c6c68c15078200ec05789c100a2097c23080c30f2a1e743cd888b1096217c3f188710f4a1bbc09d86b9021a001c05d8bb1022604446ed8d1f24220aa40ed8dbd03a232bc03e83290c8a)))) (q (q (q (ReplayFast.packedGroup 6 0x15142e4840f0f9e1ef2375c3cd032e0b943d145a7879a173c3ba877106ee0db410982250c6e0fb41e8881d107e1f6c10782d30202096203ac5c90b6e168c22340598b9e1dd43b8805900ea01342d386392479169e02685d10b9e1dc43b7836d06ca084c2d3925d0dd51d962ef8f4c8dd701347a48eb50b7e0db41bc804902fe1dbc2db837706ca0bb42a28f530c5a090404a87648c5b3ad47a982e50b7e16dc2a287710c5a1d147a785f11da608ac334cc6b0e0231c2316c76f005a1b943228d408b4f1dd43b785ed0bd2199c7698f4f044e1dec7a983c71de501d672185e11c9901662e885cf0eea1dc43b785c90b7e0f343c286390dd6012420787d30b4e1dec38a871305a6146c02c807507a6207441f87db041e084405886470c863642058ce27042a3dea02cc5bf06da0de40bf85cf0eea1dc431c837706ca19a402c8227048249bc2f984151c3e0fd479940598b9e1dd43b886390cd20f3431687f1016249bc61086411c4a016455840b18eea191c32192791612189c05847f18b9e1dd43b886390b920de41bb81351722035c76d87e383fe072a316c775041e1f6c41f881d07aa18b43208647183d19a671383f51ef518b63b7802d1722345461145a78fa616fc1b68379009205fc2e787750ee218e42e483cd081e16dc1b282ed0a8a1f8c3f8879d0b4e188c04580950cd1169e2e787750ee218e42e483cd0b7e103c03a862d0b4d1fc603a87751b3a34bc6c786410f291f8e1e685bf0b6e15141b6837902fe1dd43b787a3032e0b942958d391aa62b8c6ac8c290c82016471347d38092173c3ba87710c7217443b785ed0cce089c04580950cd21dec38a87131c3a3b6c169851b07ea4a041084669879a16fc1b6837902fe04d42e4840f0ee216dc1b282ed0a8a19a43de87cf0fa61c043838d328fa71dd43b88d9d15fe367c61289ac8f9f309c3838c2e8f7b0f342df85b70a8a17242078e2d1d8e3e0c9158215184e056459f4669879a16fc2db854506da0de40bf85c9081e1dd43b887a30cd2065c172852b0f5b354c5718d57184a26820cbc1971d7d19a61e685bf0b6e15143b887a9079e19a23d4cc290e0630f23d1ce2d07ea3e0a375c5cf0ee217443b7836d06ca49741e685a306ca38dc2df85b706da1baa3c2c5d10b9e1dc43b7836d06ca49743d180491c6e1e141e685bf0b6e0db41b286eb85da151472c86eb05ca14ac69c47a7a502083a3d1c3cd0eff17242df87750ee2173c1bb836d0efd188e311879f8c8e191401646238eea1b943208c6d15621c1c311479d9d8214ac7c4479b8f5a08ac3cacec105ca3e223c2c3cd0b9e1dd43b885c90b7e0ddc1b685a300921dfe112840d0c6d1d963bc85f10e8a3d3a376c07d00fe2d3a375c76f06ee0d947298e371cb210542958e450be617bc1238e570e8a00b43228ca28b4f38b42e787750ee217242df8639081e3e0c1fa85a68ce71dd43b78b99172e190c5a546698a56386c3b885c90b7e103475583f300ea18b63808d928b4f01d43ba87711b221904616861f1b2502ee05d87750ee2321c5cb8db900f626cc02f805d1b22189c61a45a38b9e17242db85030bd6110a297cc751ae6190c6b6452d9706268a281c7750ede0ddc1b286670cc217b411f44b5837203d415c813c892f1a842ed449584d6034a22cc64907a248c442a444f8b161d8a20fc59109cd102e62d923f19390f1e14782e103b2082e911820a828f051c08343c5878a170c1e343ef88d6157c2e643bb8eda19ca1d1c47301a50e76135822485770c0c397419f8a9a1da42bc81b705f21c140ac831f033e1cba032c127058601920cdc6090cd50666008809e832706dc2278081032316bc98981a0830305643828275224905f60ce852f107a1ef20b5c7690aa61a6c398414d8d0e0e042558488824b012c1f240658a1a052a01dc0650ee21dbc2e485c50076002400a841e807700ec0328049024900ee2df85c900761034032804d029a0024092403b8ee21dbc1bc85bf06ee0db46d3803b044a310c0cc8059073900ee016876f0ee2369c22c814d0ee637b43ba837706ca185431e8637263218340b589c102fa00ec0ff8d8d0482180490c8cae82fb1dc43b787731bda00b460a860302f905ae0a6801f00ca01e43b8876f0ee637b4016876506f216fc1b681bd04be03043ce879b1096217c43087a5267e18043018d8d182a00f40e38a6d19ce0af4282813d01da03cc0c08b2c829b1dc43b787731bda00b43ba83790b9217141bb836d01ae27040a68da702d608941e586371b1a1834300817d9e863c541f98e2282d71dbc3b88da71886015c0cc414d8b920ddc1bc80d700ca1dc43b789310b8a16fc1b2840d082201343069341002a10c40518785048217cc1e583a8826b17242df837706da08942078276823b203c0eb41018ff2066a06ac5ef0775019608087710ede1dcc6f68931005a0de42e485bf0b6e0ddc0b580d51382019400381351b1a180472680ad1c460e8c025811d1ea904d62e4816b17a901960b581350ee21dbc1bc85c506e601940a6817d14d901960328e0f0ee21dbc3b98ded005a0ddc1b98e070c061ba460a8e11040e13944d7417d8ede1dc42e4837706f205ac06a9345138105ae0b580ed0ee21dbc3b98ded005a007c0c8817d032600ec01c8c1514da180c15d845d037614143e7813c832706440c9817d003e) (ReplayFast.packedGroup 6 0x31bc63686030c022ecc6308207006a001a411c419064620262f08da48fef00b46b18601078234aa3eec79f0eea1dbc69d86431a810c8e726832300261872384c7dd0e121fcc43c461d80b2174c003432386da0d9417684190eea1dcc3b7837704820c8c2f78f791ede3aec90c8ed91e620b9410887f718e631b43eb828b0c8221dc3708809081d0c8e1bb8365083209041b682ed1ef21dbc7b78ebb24323dd43a2832287c30d941b982a30b9e1dd43b8876f18e631c46368c4d0e0231ac1eb863718c618741f047d58eea1dcc3b78c6518e631bc6368c4d0d7a19047c3441988321f523f8c7750ee61fc468c8cf90c0633ea407c5e11e4d1fde7bc8ebb05ca489410844198bda0d942f4837305460db417482590fee1064407881d9d42039c76444198bda01642e987750ee633bc678860308322f22407c5e90bda01642e99237100730cc14782931d091fde75d80e71df11f562f685eb0bd239343ea8e448fe31dd43b98bcf17a218045e547d59c76395c72c87750ee60dcc1b6836505d238f4151828f05c233bc67881950c06180435d811c8fa734445e686031a251f3e3b8876f191a322c3dfc7030e0249ba3decbf917f618045f147ad8ee61dbc4a38c128f531d14325440b8ee61dbc205479d8eea1dcc6448c870c0231d20f0cf6f1d223be43a281e08eff17747bf46bf9b62190c6d6440b88161afc35e86bb18a91afe3b787730816065435f8c9e8dd72064325867390ee213a32fc41307a918b693381d88b4f37443818dd2881f12f41c943f59bce303c3038d8687c33b6c7bf828f1df509de3b8819519da1c0467941358e0e1c1401d41018bba1efa05dc0b11b6a1c0c6d940b18ee21dbc69c8d410e0234fa03ac259248d01662e885cf0eea1dc43b783790b9216fc2db837706da0d9402c8079081e091405887150e264c1c03a804b07c20f6c069817f0c6e089413b86730eea1dc42e7876f0ba202c4389807507b618dc207924080eb02c43bd876f0ba2173c3b8871505a60ddc02c807906ca103c12280bb0eea1dcc03a8f491da608b42f982111e863cac3eb841d10ee321c64488090c020e3a058c37700b201e41b2840f048a173c3ba877106f217242df85b706da0bb409a86390b4e012c069817f016211241ec83e10be609dc31683f5045a096437540b18b7e0db41bc804b02fe01e41bb85c901a60d9417692ff048a1dd43b8877f07b602c411687a90dca197c4c68aab18ca04040298e2c816316fc1b6837902fe3b043ca80b1153e2cf40a98c288eff16fc1b6837902fe01e41bb85c901a60d9417692ff048a1dd43b882770c5a19ce116865f0cd2321c645898d184a2aaa334c641132201f45a8465f983e190460d462d8b7e0db41bc817f0f2a389c0588c27153e01544c245a78b9e1dd43b881350c720db41b282ed06ee016403c840f048a02ec75a80751e923d4c0278f47045a18b41728c2100c6318a09ac05900f2173c3ba877106ee0db409a807500960f642d341358cbe0db41b282ed06f2016403c92ff06ee103c12287710b7e1dfc025817f0f3a1b9433487a90ce6322c642813518c919a63b88f890f2a19a23d4c6e50eea188c3d1c64119411e762078059045a1e6e78c87858bc23dba3bfc36d06ca0bb41bb805900f2103c12280bb1e92013c030862c8cbf173c3ba87710b7e16dc1bb836d0a8a0f6c02585a78c6e0892207c05900f217442e787750ee21dbc1bc85c90b7e0ddc1b683650bda168c281865f00960f641f080d302fe18dc389822505da09dc1fa840f0452169c375cc6d155231c461289888b4f016403c85a30ee2173c28183e10ede17443898258881f387410a8eda87eb0de403c92ff07ea08a460c8c1d1676305c61081591d7d0fd63b88ee707ea3a82080c2090e06322a05dc37700b201e41b283cd0b46091408085d10b9e1dd43b8876f009e103c3bd87150e260b4c28d85a707aa207441f87db041e0844109822d0c723dec30d80ba8b4f106c20b8edf0be63cd2207c37700f20d9412283cd0b7e16dc1b682ed0a8a103c2d38c651a7208b43ce45a7879a16fc2db854506f201e497f841b0f3a2de40408c6a881f0f342df85b70a8a0de403c92ff0ee21dbc3ca822d083619cc6468c8b190a04d6381880280b3173c3ba87710ede0de42df85b706da0d9402c8101081e0124026809702fe388475a86eb1da61dec17685451ea6169c3bc82e50c723d1c10a81348dd717242db85ed0be611022d3c40f009a01243bf440f80b204042e885cf0eea1dc43b783790b9216fc1bb836d06ca391c02583d907c2034c70a817f1c6e18dc38982251c9e39641768277042a0fd617281358f521c0461541018826173c3ba87710b9216fc2db83cd00ea0124046809701320fd422085f3020218e420781350ef63b3470e8edb0faa0fcc10a8c3082030f342e787750ee20ddc1b68213044a18dc1f683d1103a20fc3ed820f041a0b4c080879a87eb17442e787750ee21dbc2f685a70c7204d43bd87150e26387476d82d30a36065e1fa82150f4d04d61e685bf06da0de40bf81350b92103c3ba87710b6e0d9417685450f0a1bac3d68197133e2b6c6988c251a65065e1e681970a561e8a3d6c7750ee21eb2375c7850b920f342df840f0ee208243758c7f0e061ef23c2c3cd0b7e16dc2a287710f0a065c3d1852b0f511e161e685bf0b6e)) (q (ReplayFast.packedGroup 6 0xe5c40183f50bd617bc0f0878910450fd61b6836505d200d41fa87890b6e172403c844906ee08fc2d1c259130a31921fac37706ca00d403c823f0eea1dbc1b985e90cce0f8476c89931e62095415184130c5a12f420543c98f8221dc3eb83c91e7210747c443c987921e54172841d1d610f263c48210872f0ddc1b2803500f208fc1b9836d07920f843c4841907ea0e5c2f78ee505463c043bd82e90faa3e3a1fac37706ca00d403c823f07920f843c48bf308310f861bb8365006a01e411f87750ede17a433385a31dca3c0491d86bf04523e3c17083e087930ddc1b2803500f208fc1b986b905460f242f5878908320e6c20543c98d7200d403c85f50b461afc12c803500f21ae42fa85a30d7e48ec1b2837305460ddc11f87730f1a1f4c4c484190fe22f7c1e486bd07ea181469347d38f1a1ae41b2837305461dcc2e285b70f5a13bc67886bb0fa50f261148ee680b317cc02c85d30b9217141e487c9801a001a3dec7750f7a1f2430386031ad91f263ba87731b6e18146b7477f83ea075a349c69319311afe0f185d10b9e1dc43b7853d0e25140e429886683c700d403c85cf0eea1dc41bb836503c617ac2f985ef048e1afc25e87890a0607cc3e4840b1dca3dd40ea87c110ee1f5c10682130c721dfa3e4c1e30bde17cc1b983650545140e01a81e30be617ac3c486bf00f20d941bb82470bde0dcc43587c90fe6140c3bd8f8f054648ec78087d585c21f52281c1e30be617bc01a807906ca0ddc2f582470d7e1e2425e83730a051fce3b9876f1db23b944cf899b0fe5267e3ba8773177232243018c8693371dd43b986bb0c8232923f9c02d195a180c5e247c990d600d40f185f30bd61e2435f84bd00f20d941bb82470bde17442e787710ede104c1cb84191db23dd4205828b03b21f243e087f310ee215c3eb864b24ea1d141698e7e90d700d40f185f30bd61e2435f84bd00f20d941bb82470bde0dcc2818f869047140c7ba46bf83c617cc1bb80590ba60dcc35f8207001e001a3fbc2590fa91afe01a81e30be617ac3c4807906ca0ddc12380590ba617442e787710ede16fc2db86bf073e0e6c20c8ed91ede1fdc20d8f4307d64c6c4cd47f78bde3dd42f58f6f0be63b6401a807906ca0ddc123876f0fed1afe01a80790be60d941bb85eb048e17bc3b78c9f10463b647b786bf1ee91fde64686bf8e8a1dec7bc45038546102a0f1c03500f217242e285b706ee0d9428185ed0be2139c12286bf133e21ac11687f7083a3cdc20581e3078210623fbc0350a0617b42f886bf10d608b44cf837706ca01e412285b70b9211242e283c10f391afe2db85bf0b9e174c2e4803500f2140c2f6844900b217142f884e706ee0d9412286bf0fee0fac3b785d10ee248ec4cdc7150a851afe2f885ed0eea1dcc3b78dad1b6236bc35f8f871ede1af43018d0303c62fda4c2cf31083a3dba435c86b1f0d140e2e885cf0ee21dbc1b6836524ba0db41b282e9006a140c2f4878900f20ddc12385b70b92112402c85d30b9e16fc12c854318ca0fac3fb44198ee610623dec7750ee61ef2281c5f506ca0dcc15185c50b6e139c01a80790ba2173c3b8876f06ee08fc2d1850324761c544df8985133608a420583e105c23c024dfc76f0ba2173c3b8923b0e2a0d941b982a30b8a16dc27389be8fa71dd43b987d2937f1dcc3b785bf0b6e09642a18d511a9a33ac2d386bd1f1d26ce5ec86031a79261679c89851f1d266e4cd8ee4935f4cdc78149ad80b2174c1bb837324c2081a4cfcf311eea13047aa498980b2174c2e485c524c52136767841d1dbd1fde4c4884d1e69106620c87f7178218045da478984521e224cdcecf09823b524c9c2291db10bb61b2836d05d926461c9898da45a1f5a4c4c41b083a3caa4c3c99b00f62d924c2c4c11ecd21ae79a84c11eb5213620b8f48907716dc2e284ef0ee63cd47b78f190762213441d8d7d0c062f9a0f0c5ef06ca0dcc15185eb0736137c3d6886b0fe207824a3cd691e7e3ada445c5bf0b6e1512191c3231cb109de13b81350ee2065413b87031a2d21f63ba8771005a37743818d5290f31dd43b7852e90cb497c0ec45a78ee21dbc2d381351aa21c046a7485190ca21422d3c7710ede169c6a544198eea1dcc20c486b9dce3de43f8885d9e060a3474f484f8e8a2194428864a909b3e1c2648e968987130c4278f368987213426146bf8eea1dbc35f8c82909f3cb42628e8a909b13042648e8c90771dd441d40358ede17442e7877124aa00d2401c76f0ba2173c3b892548f5b200c7418c3305223b221fac7ad0eea1dcc1fa870317be356c3038d2487eb1dd43b9877107e9130e7b184c31d3520ee6038dd51af51eb63b9876f005a251c3d686051b15208e3ba877310451fde301860518f510666528bbf0c0e31e2191c36506e60a8c7298e3b1cae38f43a2931c83c307847ba4035907600d42f8832306da0d9417684190ede09643fb879b107a1d1463981df0f1920f676280e71e011fde01a85f1107609642f9832306da0d94176883d109a1dcc3b785c90b8a3cdc3a287f6909b1dd42e485c5109a1d14321926b07823492426c7730ede00b42fb8d62907b0c8c20c85e11e3120ee4078322904732745de8603193517fe3ba87731ab61af467781e30bfe2f7201ac41906460ddc1b2824106da0bb402c85d30eea1dcc1b982591046) (ReplayFast.packedGroup 6 0x9523cdcbbd0f352026306804b080a0f9a12ac0350d22219474a409b813617142e483c10c1a0dfc5de80350eea1dc431c82130bb620243cd883b0d221ef44328e951db23c5410685e70fae3dcc910868304aa0762432c00d03d91ef620c879f0f79202610985c50b920f0440486910f3620ee3ba876f10f21e7c63c864118f920260ff81f310123b6490c927e901307fc0f98808903b2074798409b86fe16dc2e48bbd0892013404d8dbb000d2026404881d8bc23c1a404c5c50b920f044048e95076249fc766480990121dd43b98c790bee31ea04dc5b70b922ef4224809b009a0dfc003409b8b8a17241e085b7177a1124209860d06fe00d43ba87710026026c00880090d2218dc2ed83d7107620745df85c506e64a5c1bb836d06ca2f047988b3b24322d24432811114192f061158418977f382c7b781f51dbd20ee2e285c907821dd43b8876f176a2fc45f78beb17d2190c380883b0d123e225dec0350eea1dbc30486629773182433045af858a1bea1a8c1bd0b5e1f743c18a6b01820d4409e4bb38002034c068826f00892ec60bd817f061e041a5d7c569061205fa5ccc55d0a89027604e8b64972f01340034b91803607c25b2c33d03612d46287850707492d2e7208e430b992d0e20a83d088b308ac20a8458967f16542204b3b9d223a3c1bd4b31a46a4b6a595c68d0702176a43bc21310ed2ca6186826106f52c962f583a8961b17942f185dd23b12ad62ee91b6956311b43404aa7891e41e23e2c5130295140e28187c4953f14342734a9da59e1bca534c5e50bba4722507c3b31f6d270623383a88e334a543a546258bba40c230cc719103d116622c86190c4a1924106877d10ad26fe38d87150676113a185c71d0e260c2c39f42ab86221cfa153c2ab06be0a9a4d9c59105a61c720bec57902f912a62548488935b146c25e8984933f11c428783c0933714cc29c85cc93271c6c39f835d0e7926268b58229205d2616346848a925f01643ed461b8526076222cc3d108b2207c30d87198efa083238bc7190baa1c5a48dc22d04191eee3dd835a923308a40ec48e98452083243fc3b5072121de0f981ca90db0edc7d9486b83fe0722433c5e52305217e342860f0e3a1c6c3ab873706f52176140929c90a7178c8d0484d8506073a425c7550cc108d62f6823503f607b2423c23b03d91cd634287350e35064e1948192908b04fc08248439092224a32fc66b0a36197a420c671107f34042d748378abe150a311c51b0c4505f60db817c905f06e498046698c8e19a2091c769024505c60dc8170904f0bec6d048238ed24cd2410c2c125a120561c092c4902306e49434803837224ba400d2e7141d12d628084b485771da415d46f38ed61bca378c76b0de105b60dc816c8e931d9c3a4474b8ece1d2a3a3c7670e8d1bbe3b586ee8e571da439540c3837a030a33ac76d0ce904f60dd813c827306ec09c413b837604ea396c7690e591cc63b487308e531da4394472f8ed21cba338c76d0ce11f9640087e48f6b20043da47ff909620523ddc84b0f751ff642f88268fc3217c3f047fb90da20da3fac86d105d1fce43688108fdf21b43f747f190fe20822d7c8470b5d1f7642285ae8fab210c2d747d3908216ba1adc7fd06b51f363fd835a8f831dd401a876f0cc106760db819c818306f406041a1836e0682227c76f089d1e563b992b8892b071424a43a3838a0e8a092c37f024905ae17e816a817f06f405f47938eda4cfa3c6c01926190fc601a83f08f13143c981476383824c223b0c1bf260d1d7e23592dc8ebb1dc495140d7838a035a068c1c501a1033e0e280ce81a70714069417b838205ea0bcc1c102f105fe0e0817e87cf0dfc1f341b3837e06ca0d7c1bf035d19fe3ba867e8cfb1dd433e467b8eea19ea243c381090d12161c0848489070e0424147418eda484a1d5c37d07550e9e1be83a687530df41d4448987021222245c38109150f8e1bf83e287d70dfc1f5414f8386053a0a5c1c302950f961bf83e487d30dfc1f4473f8ee21d0237ec7730df91cf63b787628df71dcc37d46f98ee61be237bc7730ded06c60df81b08e771dbc3b046bf8ede1d7a35ec76f0eb91aee3b8873e8ccf1dc439e461d8ee21cea032c1c300c917fe18992ca8b47002c68e44ef90da1f32225c35b0b5e4b4c3ff44458fea0d6a1fac35b10021ffa1f0c5eb087a0f2600a83ac872f012406280728493112c2da84448487090c1b0824885d723a448d86431231079617580b083c71a1c2ed41e18d1a176a05dc017026502c605881350ee21dbc05d40bda51e076202cc83f0f2500d61bb837306da0d9401a807900b217ac2f985ef048e078c15187ad10061e2417382591899016605e805903ca187205ec05903e600d403c85c90b6e0ddc1b68365047e200c17481e303c202f4224878906f221341e481d486f31dc43b78c65191a322c628870310ba3b9a0f0c80303c60db41b282e90bd20f8412c81e083c726b402c41e186ca0dcc15187730b8a16dc3d684ef032a33ac35d8cf080b300d403c85c90b6e0ddc1b6836503c217b42f98449048a200c17481e300b210642d141e383c217b401a81e306da0d9440182e903c217cc2db85c9006a01e42f684490be21dcc1bc92ff04b21f743c68f870bfe26cc0408b7d0c062cc20f1c22d1edd07860f1803500f20ddc1b98365047e))) (q (q (ReplayFast.packedGroup 6 0xd94122412380760ddc1b28123085e10c412241238c1a1dc43ba863707ae1bfc1b68365032a0ba41ec86830d0e0dfc01d85c50b6e139c2d384c3261e001a036c60d06fe49a40368122832b18341bf819480db00d4972403b80da183401d409b845e075201dc03b01360df40cac0350bb501b6036809b06fa00ec01a85db0c16048e79385e11ef101b65de806d1e322ef43c240d584261e6a057d2350fa901b6057806d107902be3a286b901360dcc1b280af05460a9400d86ff06da0d9417480350ede17242e285bf0b6e07b40ff83cb0756137c29f8259128e3562057c09b006a1bfc1b6836505d21ae43a280af24d22e442f383a0815f00ec04d837d006a1dcc3b886af01aa37fc0ca87ad015e176a06ac77300761dc4357809b06fa00d41b983651722176c15280af8b8a16fc99787f9056612ca036c3730076026c704836507e20a840e880d500da485477a406d81d60394742403b8eea1dc42ea86390c6e17242df8bc1006a026c036801b03da00ec091883b0eea1dc42ea86370b9217142df85b7080a1e8c1168b4a80db01b41cc883b045600ea036c06d02461a1c191406d82463c7a01dc09b006a095400d81ed024620ec3ba87710baa18e43b985c50b7e00ec0368f1f06f23c843a280af1e4e32ac34684b1038e325434d8c48815f01b478f86e91e2901b6342868304ee3c9a01dc0350136095400d81ed02461dd43b885d50c7218dc3b9876f0b7e16dc1b68365007632b42058f1f0d0a1a1c057840500da0ba429f86e488171a540e38c4a84ab048c04d87730ede17142df8255007632b420c80d50d06102a20cc1231e42095409183a088173c7c258869287433b341b9836505464c74776425584aa1dd41b983650d120a8c342877307423bfc7c58ee31ee60a3c62d85f718b10e863bd83998bbe3b6212ac12301360dcc1b2825505460de606a83239dda03ac78842559076026c3ba877304aa0e64272837918b63164320832318a20e5420c8c4e8733048c3b9876f08161b847904379824620ec04d84e504ee26bc77343239076048c13bc7451e410956091883b01361dcc3b7825501aa1b8413b8eed01d63a341468ed484ef1dd43b98c5b18b219046288395189e18045068f5484ab09543a28f2684ab3c040718e9a824720ec3ba87710baa18e431b809b177a17242e285b706e60d9409180150032003c00d927703664a5c12a868d01aa0a943d68323032a19a413b837918a2111c1eb83a109090de60ca80190b8a0dcc0079297002a16dc1b281b300361dd41178d050c863a0c1d083791a2109de1b28373054a1eb40ca868d0eea11fc2408277130e08bc3218e8306f3289c0898b6884ef06543b88c5d18ae102c3808f8e84ab026c091801b002a2d2441d87750ee2175431b8bbd0ee61dbc2e485c50b7e16dc258825506f21f3c6498c95192e09dc64c844707ae0e646488c770e0210663008f7886f316fc2e28b490962026c091801906e6003c94b87750ee2175431c863706f217fc08242558b7e17145a484b10136048c00c8373001e4a5c00d801510761dd43b885d50c7217242db83650d120a9427587ad032a09541bc8107038e1f3c1e5840b08323dd212acd0b0c86314a091c7750ee2175431b876f06da0d944ce812304aa0f5c173871686f30de47b084911cf90de624784991ce10956091868d0f3e2d2441d836d06ca0b9c2df85c5096209dc12a84ff18c9095612a848f1dea0b7c75b42778eea1dbc64c8c930c82320212aceff05be3b0a091c79f0ee21dd42ea8637133a10145a4883b0c72026c5de80350ede17142df836d06ca0ba413b81c70c461ae406a84b102460eb436a84e517220de412a84ff264e1a5c01d869518951a5e3ba87710c82329c34c8c4689ff1dd43b78bc518e5048e1b6836505d21dcc3b883d7263e1b9412c8c6b188a319c6388c6f15520adc34b84ff0e02048a311c37d006a2f2c2e485c50eee0d941be837305462efc1b6836505d21fda13bc36d06ca0ba43cf87710eea175431b899d080a20ec04d837d177a00d41b981ed04ee0a8c00383d90fed09de01a81ed0c460eac1d484190daa13941eb8ed91ef23be4748828d04ed188e06a803503da0df42db88370c462efc1d646238b7e0db436a84e5072a0de40bf86228f3f026c4ce87710eea175431b84050f3e1e8c1be80350b9217145e481ff07962f2e5df83a897931f3c41d47a3806a013421880a326720ea23cfc03503da267441d809b06fa2e5c3e746238eea1e7c31187a30dc926763b887750baa18dc2e485bf133a10325e2c64118d92d263ba87710baa18e431b85c90b7e2d245e0c22108192d2634186870d0a20ec3b887750baa18dc04d837306ca10145a48f631ece1d14057801900360aa43d68194977f0f640034b498bc228360758ef890772ef478c8efd0bce3e1434380eb1eb502ce05986368f9f08b41158e3a8f3b2634106479b87da18f2348cd0111210bae0ff886484ab1e7c3ba87730ede32943208cac8137207404d85c50b920f045de85b708821e6c41d879d006a1dd43b7841505d61a4478a82550bce3de47b987bd8c164b923cecf431e560ec478446918b8a17241e08bbd0b6e026c220879b10761a443de87cf0f3921e679c8f2707623de23e7c1ff1d2909562e285c907822ef42db809b08821e6c41d8691082a0ec43e7921903fe) (ReplayFast.packedGroup 6 0x1c0c1cc4c11837e0704380838987122dfa39ac55f0e6920ee5ee883a94f706e40de81b7129200e453d4c0d8b0e13a25fdc2c901fe2fce289814e97d30b2c35586fc97c309ac06b4bdfa62a1dec5924087883608bc0434bdd875611941d64bd98d12182c38e40d581aa08425eac3e908c60faa5e8c60b0d0a1ccc38d4bcf8ca2119c33f41e38702078a5e5c5990d7d2f262d985b507960e9a34bc6130615164e19781cf0b260732205c4630d1a102c34689850d2e12225e2c61107d52f063a793169697171c2dc85cb0b8217845a54bbf9ebe179c7864bbd9d52179475e4983837e070c4c14bb9800617a434585da8f5705b40ce8f170f552e46535816e97030c0c3964b69876e0ec47004b49858607ba049c46901252d0616382bf03dd2cf611081ce814f0ecc08e40a5814a00040534b29807e0114239849494ef0afc0e64a2786fa0dfc32984670881283615e8505027613c694880c089db13c42d984ec9413116c2a887dc93830b0497a49af8b3206ca4cec00b0265266e28785070755261e10f821905e1251e026843107cd24be3e789c10cfd222e95989c10d0121f62f9801b0dc20eb428483ca908f004c2f6884690f31f3c33f84750085217e2f892a8907b184421b83e69017005c14c81f08f2302143c8880b071d0e8e00692e9007e0e8c01d483b87960eaa41bc3410b3206c240fc5610d75207623592b70821024e132809301a5206e2c587110d7d203e19d86be900f198433582670d011dee2c3877a8ff302bc39647f7840a0732370c01b0dc11f3e238867e8f830c4436a47bf83fe1e7a3d6c0130bda08ec0f847a3a3220ecc8c1479f83960c340e6479b80360eb23c7c037029d1b7e36f86e70a161bf23c2c5950e7500a609b80288efb14f44c2477b8a120f4a3bbc41b07a91dd62d786c70bb51dce2af840c8b270b043b74129867204a42c981b2810f0f543c780868ee3165c2cc866a8edf09a418382f08ecb07140e1800d03fe00fa261c5ef09851c26258927b09651b96233865704ce19fa370c5f307511b562e7863b0c7211b433f46998b2606b234bc5070b1e0dea349c53d07d119a618992f08c47142c37d461989c21a2c24345cd859e1bf22e4c0f309f604e215bc2b70d2a1bba2e2c59302520ce40d745bf8a320b440a745b78a12145c09845a78a32052a27fd2e50e7d130e00c84e50759120628c86fc887b14f4346848888331a24946440b8abe159424443f18c22012c20183e6805b00b459443ef805a217a1eec02d13350f4e01683ee874300b4976437b805a1732178c02d06f50bbe177835d05e10e6612c8baa8713054c574437998e231cc3808c6a86ef10c41f543738b0a0cb497d436d865a1d2a1b2c585065a112a191ca830222275a176ca770226272a174ca711682055459e411d89920a4c08e4035966a2fdc03e897e805b00b401a8f690bca3c5212ccd5702a22c8a0f2c4df0915065629582e524dd04d696787dc8203006c0f740d5925e021a059cb7716ba04544f340b18e022e0203ac01b075501b602a92cc807700340ff8044806b0404016c06d006a3d0c3b8876f005a3d4c305923b0e2a1a143b2402d8dfe01b401a8f43005a1dd43b9836d06ca17f42fc8ef305d20b846ad40358162182403a8035082600ec11387750ee24c6409a8638816300ec03a8259006a172403685b7088e02641ee4035805a0ebc01d803506f209641d44075903a01d40598379005a01b40588a09082a486a058c03b044e1dd43b8837300ea00ec1b280b3005a089c1b6860b0162084c10687db10f248c41ea851b03c902c603a80b30076089c3ba87710c7a0fb41e8881f0efa0844169860b005a01b443c888b016102ce03685c90b6e110422186091b0101d601d82270eea1dc41bb8365048218241bc93190c72104c09a402d805a00ec01a85c90b8a3c54176837d26220c8c03a841306f20eb41d483cb01aa001c01d837706ca0914024808b016607fc997819500ca00fa03ac075005a3c5406ac5e71ee501d6036802d1e86035440382ed06fa3c543ba87730ee201d42ea86af091a0e241f683f30c7a08847114075806a1dd43b893230bb618dc109868507da01d206ac03b044e1dd43b887d91036083406a83d085db00b4176806d08260de450442ed805a01b47a1803b044e1dd43b882ed06e718e431b813584260fb409a42ed8b8a17241e0802d00da3d0c01d82270ee21dbc2db86090c1611047bc8d730f7e35c2016c2ed06e600b4305803b044e1dd43b8876f0bbe18e431b821307da08343ed923107a6146c29387130d0a3b0a016c02d101d0dce0168373101d0de601a87750ede2ee21b9c2ed06e649c4305803b044e1dd43b8876f0d0a4c8c31b871304260fb428d861907a50dce305925685db01b42f08f0884ef1a1435842558c12176a09ac61907a100b637f806d11160bb4016813510fa17dc13b41358eea1dcc3b881350e0235742fb8d60805b1bfc176806d111609540164323807600d43ba876f06ee0d94120823f0c1210f433042778ee61dc46f087031aa909562fb87730ede378c09a8d62832b00d41bb8365048a090400981ee816701b43ba8771016501b603681950bbe3c520cac5e700d9048e384821080db01b4934860d0246065434386ff04aa16fc2db804d0a860faa12cc37706ca005400d824684ab18343e0803b06ee)) (q (ReplayFast.packedGroup 6 0x6fc0a8897104b6008417b81b50b960dd43b3832105ba0fd41ad815f112a1a94061859d08c21d2c5d3863f0cf90ade0df80b902a207144b88843016606d40e0836b0b8219bc15b834505620af415a8b6717522d6c3dd8ba708c20d1c3bc86170d721b445d0857d0e92224c4248c170d2b1aa439f46178b8e0dc437d43478b8e0dc436686fa856f02e40a881bf11c202cc0e082b7063a0c6c1908b4f16ce1de40ed865d174e0d1c5d586950c2e0dc41b182a28c2f1d3c30b8f808d2b0dd41b18240868f16e41b585c106c61aec39f870b068e1cf436c92e48cbb172c1ba86550cf90ade05c8151038a06fc4b882b705ab097c32e42b78172054433781bf05ee02cc2e381b507ea221c16a8b5b056e2ea42e6868f0d52305c30fc72d17550ade05c8151037e06d433782f70f762e9c1fa888710e60dac2e0861f0e7e1a3c15b42d5836a02e40a8866f05ee05bc535884301e60b5409e461f81720bdc0a880b3037e070460b8bab05761cb434a861f16b6071c174471982be030a337c1bf0eda19763dd8ba685ab02e40df8151108607144b880231712007c2e385cb079502e642181c5037e06d40e0836b0b82070c5428959063e02e4591873f0d1e0b5435486a71586042c58882f3056a03dc6f887bb163e097c95d4379a55609f216ec02104b62e4409e42d58b820dac0e080b916461cfc0df8a85063e210c2e5837516421a0458f82dd05ea0bcc16a8aa31586071c54c86031ded0b760e081c512b2097c28282bd0ed61a3c0da82dc868f197497242dd87ea21cc15bc5f70de502e60df81c1150a0c7c42182f901722c8438f82bd0a0a0adc38b8769038207144ac85b9036a172c1ba83630d022c7c12f846107ea21cc16e86f1250a1ae431f873c85bb07041ba85cb0d0217dc58f42b78ed207040e28959037e2a1405985b9036a172c1ba83631f020adc35f87790b0a0b743408b1f04be19bc38c42dd837e070454285850ed207144ac81b505ba2c7c12f846107ea112c43987270de50b760df81c1150a16143b481c512b206d42e583750cfa18fc3a5888f1126225496783f50de609443938aaf1092195c22a8b06856f1ae40598f810ed207040e28959036a172c1ba86811eee2c7c12f86030c3e0fd454c8aa310e60adc0e38ac281730be43b4871f037e0704542831f038a256442180b30b8e0dc40da85cb06ea02e438b87791f021a0437d86fd1eee2c7c35c868f0cde097c3a3888d112a48d41fa872d056a154c56186ab162102e638f85c70b720dc41b180b90e7a1afc37c860f0d0a1c6a05cc2f90ed206fc0e08a85063e07144ac8843016606d42e5837503861ae436686cb15a604bc08882b11d3a1d3c33e8b1f04be0b7c22287ed052902ce2dc83630dfe0de435f82dd0d9a1b2c05982e5037e070c2e0836b0dfe1aec0e281b50382172c1ba8b791342355c5718a311a9633b43b4855b060613ec2bf82b1064a1a046a9825f08c2112a059c6ff0b720d8c35f86b90e7617041b586bb037e06d40e1851d0a52148c1a3834b07121da405c81530fd202cc5bb84fb0e471f74265c7fb099502e63b481bf038604bc0e281b5038229e44a78ac915c20444158832509f6132c7498839106a1c9493284450fa602e409d4347837e070439142dd86f217041b586ff0d7606fc0e082dd068e1c8e0ac81550e0a2a2a1a3c6ff0b720d8c35f86b90e7607140e08ae7068e1c8c3f48153129e118422a8ae50ca62b72391c34b0a0a0af42e0836b0dfe1aec1c487690a4614740e281b50382172c1ba884910e21a04377872308962aa40a9894f04be2b92554c1c5037e259412f8b7a868f17041b586ff0d760e241a585b906c61cec31f86bf0d722aa41a34ae7837e07045be815315cd0e260df81c107112aa60e281c10fd2054c194894f1552118432a8ae48fd307140df896508c211545bd865316e50d2e0df81c1038627340a989e6868f0d1c1a2834b0a4614740df81b50382172c1ba8505109221c443086810dde1c843388b7b02a62b9216ec6ff0b720d8c1bc873b0c7e1afc35c85c106d61aec0e281bf036a172c1ba81c30d02308416e8b791342355c5188d551aa61da418182bd0a0a097c2308c1d0fd249941fa818b030e307e05f815f02710b760e281bf036a0b6416e884302a22ea45d58971183e2e9a610c1c5036a07040e18ae316462c844ac89d9163e0b6416e8c1f8ed20af4282825f08c20fd460ec87310c61bbc390867098372c840a88ba8982f05442ad8baa908706fc0e081c313e605444ec41358ed60af428281350de10de62e0836b0dfe1aec0e281bf0382172c1ba8779182630444d083791086097c60c484383822b8c2e0836b0dfe1aec6ab855b060606fc5bc8585065a1d9c0da85cb06ea210c1fa889525121ae460b8c198d02354a60bc1b5038628c40e289a10b8e0dc4230844b0a0a1bec6aa4843837e2de42c2832d038628c40e289a10ece171c1b881b505620af415a8ced1aaa32fc3dd8d5308c21bec5f486b90da235149448d4b09ea210a3ddc5cb06ea1a021bcc5c106d61bfc35d81bf03821de46098c1115c6355c1818b790b0a0cb40e289a10ece172c1ba863f0cfa354c321825f08c20de40e18a31038a26840df8b79036a0dd41b18241048a01e43dd8ced03b62f6c01082b9018303043c187cc8f77044415887bb0341304e0df81c10e0e) (ReplayFast.packedGroup 6 0xbe439582d790f64b0c3a486b90df5096e0df81c30382270c35386a902162a0453a80f71d0106562e383710df604d40ca836d068a1db442180b305ba2f4434781c5037e06d40e082d702a20bdc4b888e104b6097c1ad87790732304c17186a70d522e745ad80f5056a0e521ccc1bf038204d40598bd102a223841ad877904b60bdc35c88430d1e18540da8399068e305c398887b110e4b0c1fa8749056215f45b386d117410e660df81c103861a9c354810b173a03d474042d785ba1ae409a819506da0d143b6884301662f4430a81c5037e07044668959150a0d6c12f831f0ef216141cc8749111a225491a82d70d1e06d40e0872b07ea2c8c15a86a915850e660df81c1026a02cc5e888cd06b61de4542831f10861a3c0da82d918260b8c35386a916222b0c15a80f7072b4b6c95f827a86db065405982dd026a070430b839502a223341b64395837e23841b64345837e070458f8151174d065605982dd120206546a9836d0c2d06562e383710df607144d08461037e2de40e0813501660b745e8890106b61de42c283450c2a1ae43418187032a17ec2fc8bdb1a460e642e7860d072a4a243488164872b06fc0e081350ef216e42e5837506c6190c3208c6b1a72090422081db072a1b9a1cccd2312020b7434185c70b96176c2f783c0832b240409a80b306ea0d8c7b6864318d606542ed85f104810656306819486db172c1ba8683030e19fa0cacf771eda3d04321864103290d6e2dc83630e761afc364860910090c7609a831d1aa90d1e09a81bf03820e62192c15115850c760df81c118350b7616a8f1d0bc23dc216ac5df0bce3c4a15bc04b07d1063e2f885da831317a440241878bd209520b3c68b09ba122a0b2c25f0ce1056e31485da82af097c2308840826b3ae42f08ea88183183405cc04b080a0fa2058c0b10e0a1c0c5d640b181622de2059cbbd0166056c05c40b3838a06fc2e58375018225940b387bb01720d2c0598ae70a0a06d40df81c1018229e42a78165026a1de42bb884910c221c415e81c512ca2dec0ab86f30bc61e4a0abc1bf018202e40598ae70bee2dea09ac0b9069602cc57381bf0382030453c854f0b7206d42e5837506c6055c0c3867d0e7a2dec35c85f70269061e2e583750d0206fc060863f02ca02e41a580b315ce14140e08a790a9e06d40ab884910c22dec55485f70775055e05c80b315ce06fc06088d70b720d8c2b985210a3e15d45bb8b73030e2dec0c486590cb6063c0ab86bf04b31b4c2ed41578e9e055a0c7c1bf072a10bc5b786011e81055e2e385b906d61704273868d0e36055c2444189837e235c2dc83630e7a1cec36b86d30312184c2ed41898b72172c22084dd1e79061e2e583750ca619f2059c165037e030405c81c1030e062405985730aee2ddc15b877882cb06fc06085cb06ea1db40b24189837e03040e08a7901720d2c2e383710a0213ec5ba8b77056e1de43dd8aa903121bec37e8be90da21a9c5aa8b5d07120bf407982b5064e20420c4c1bf038a25940e08a790b961704028805508222dc20c3c1bf038a25942e5837502cf11840b240b3817206fc0e080c114f2153c0da88490faa221441680b282cb1a045bd40b3817206fc0e080c114f2153c1a580b30b8e0dc40b2868f0df905960df81c114f20dac2e081c317022dfc39f86a70d522dd408580f50942179473b4157892e1cfa060c157017302e42e58375018230620b1c58506d903060e180b9146203046aa8505057a0b540e08ae3038a26840df8b79036a097c2308163017e0bec17f816102ca32fc61492e10042071c5ed4163838628c40e289a1037e2de40c5818706520c945068c6b19da007c01089c117b502fe0c4846104be112c1ad816302ce1a9499280bf030a04e20c4c25f031e06340c4835b0d4a4c9460f40c185aa02e40e18a31038207144d081bf16f202cc2e3831d01820ae415882b517b633b465f87bb068e354c3bc84610b0a17340e18a3103822b8c0df8b79036a1a3c35586a91a8a09642aa85010ff10b5605c8901037e2de405981c106d6172c2e083750eda1d9c3b48df31aa61de412c870b0cfa193c27f40c181720d1418e80c1038628c40e08ae3038a26840df8b790166171c1b881b506b64b6c992923505ba2f6c01084b51a8a0b5437e42dd81720d1418e80c1038a268405987bb05ba11846a94345837e2de40e0832d064a1de41a38cec863b070405c8ae3037e2de41b585c105f60c0c65f869504b10b760e18a3103822b8c0df8b790b8e06d41ad92db264a48d42e682d51a8a155428080f50896062409c42d58d1e1a9c12c855b0e5903060e289a104be1eec6a940b9816607140df81b50382210c05c815105ee25c4060859b0b52168428084fb0a0a2e745d08ba904b60adc3bc82dd063a0b541fa431d8b8e06fc15c82b5166e2d6c35585cc85bb171c1b881bf112a221c3a486b90df21a3c353861e856f171c1b886cb0df5096e0df81c106360c845b383470ef103060df80b902a207144b882f7108602cc0da81c1056e2cdc010825b05720d143bc80c1174e1db423082dd06362d9c1a38ba90c060c74061879909de117218ec2b904b600840af813d0f4a1e0422e42dd8572096c010835b05ba1a9438c40c1838a06fc4b881b50b960dd433e86530cba2e540528b4f08aa1bb418e8def01810d1642182b9038a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2792111c4870446122a28fc1c30382040a111c55d0975086e111821b05e1147621783eb17be0f9a27fc2e5243912e62ae856507d112de1d88390892f012c21283ff07cd102e2698486870f14f41c3840b07d5120600c83aa88bb12e42dd84b68807100c1bd444b809614f41c380c108061a5a222d29725320fbe28683a486cb1d9c1b240b78a0202da0abc1bd02ad0dce0db8372874707fc1d1425380ae0fba0b8c30302e105a6129816888830b0453b44198c1e10621fdc2b50b910e663b4880284af1aa412b4217859e085a0b2c46102c90e562ad8b808713183c5e043878c261a4a1b6c68925150aee2ad82ba84b7005c12d435b8032260a1a5c5f30f350d1e2ca8a26868b0d045e5431f868226ba03ac5f300e90c7628a85cc85eb0b4424042e985a2169a16ec33510350b6623480d285af0c542b386ba84bf0df4953425b8be20a7c0f8425786220b2c33385bb0df90946130823e842f144437e416f8442072a0b4c6450775058681d9049082a40f205fc263066e076c11f40b781ea04f4250882d0f4102ce956813a81631a2472f40778ab61cc202bc135016607140df81b50382070c16e868f17a202dc02b831d0ed605bc03b890116f228c44d080b10a0a1de42c280bf05fe0bec0b48161060630a465f8d570d5a18d46a28d2f070e28240cac7f5094102fe02b81bf00ee2de40e0813501660b745e8890101621de419680b7063a070c51882bd038a26840b7876b0c2a06d405f8c2904ae014c3e687e1042d02fe02b8077036a04d40df8b79038a26840b781c3146202dc18e876b057a070405982dd17a224040588779065a141405f8d530b0a1a3c30a86310c660d1c697855b0e62116c057407782de02dc02b831d0ed602cc16e8bd10d1e04d430a81c5037e06d40e085cb06ea210c0a882f7057a25c447080b10ef20c840ca834500ee0d1c6098c17170221ec443867f25860fd431f82510e962d3c2c086e5172901de09a8057036a02cc30a80b7063a05bc17b8843057a07140df815112e2070416e8bd111c202c43bc8321032a0d143178631171e01dc02a82e51c5506563b585f704be11843d8416f816e015c18e876b01660b745e8868f026a07140df81b50382070c4668ae312b227645428505057a02c43bc858502de0bd417c82f315462c8c56186350c621ab457f8345162228242fb8a9c82df06540df81c100ae2a1409a80b305ba2f4446680b10ef21614571831f016e0c740e189d9057a14140e289590ed61a3c30a81b502de095c12f82d715460d141a386330e562bfc91a845b0aae1f520b7c76b036a172c1ba816f088a4b3c96186f30e9617dc31f82e8832b06fc0e0813501660b745e88057119a02c43bc8ae3150a0c7c05b831d0386276415e85050ed61a3c0da85cb06ea0b641718c1304b6065416b816f259e1bcc2fb82e98cfe0d1216bc1c1038a256457181350166095c12f8aa30c620d1212dc1c30382276435086a316222b0c08580f71cc10656059860900ae070446680b7063a171c2e585db0bd606542fe83c115e5065609a805703822b8c1718ef6816316e41b1819480af02cc16e8bd1026a16e40df81c106c6015c0aa8159118202c43838779032b1cec35f80b98d06061a058c0b305ba2f4405c8f7680af02dc05982dd17a21a3c09a8615038a07041a58ae70a0a0af402b894f0162065456d80b90de621a443792351a021e4c572862f071215343944195837e070453c8579038a253c1a582bd0a0a1dac0da845b0a96212443880b90de502c60df81c100ae29e42bc81c5129e04d41a580b715ce0af4282876b05ba1a3c0598615036a14ac28e80b115b6116c42487d510e21fc437985e107f102c609a851d037e070402b8a790af207144a7834b016e2b9c282876b05ba1a3c0598615036a02c44348871246a21242308ae50c5e18cc1c48aa50e6102c602b8135069602dc57382bd0a0a02cc16e8bd10d1e16e40df81c106c61bbc37986b90bee1afc57287790c5e304202bc135069602dc57382bd0a0a1dac0598615038a06fc0da81530a9e2594058838900ae14ac291819516e218bc5bd85f708c220fc3c9419588b601543ea87f107f5015e0df81c512ca02cc16e8bd10d1e04d430a81c101721bcc4378d010f262dec317863100ee2dc417480571c5502e62f08f24816306fc0e2813502a625942a7834b016e2b9c15e85050ed602cc16e8bd10d1e18542dc81b50382172c1ba836306061cc4411887b110222142fb92c3259e2dec377867f0d7218fc35f8779016215dc3a58849065611545a386e516e502de05982dd17a21a3c09a8615037e07040e1819504b60d2c05c81530a9e235c1ad8779016e0e2460883030e52220495582d716ea03d4740828702150b5e34781bf0d562d5407982b504f902de0df81c1026a02cc5e8825b0172054c46b835b0ef215dc3b381c512ca153c1a5868f036a070c35386a902162dd45aa850101ea0ad405b40b9826a096c1a580b317a21a3c30a81c5037e06d40e081c3118a253c53c835b0af21de43b382d70d4e1aa40858adf1572152428082b501ee02de740852b0a5239ac24f860d017220cc4168e1724ca1f5405b813c85af06fc0e08a79065a15e42e38371071230442a682d70e51096e0598bd10d1e04d430a85c706e206fc0e0815502b223041ad87790e0e15dc190825b1516) (ReplayFast.packedGroup 6 0x226c5d7817512d2018c03780fb000e00c40e4406f837a06dc0ba896900c615b4019895f113601bc979835d06d2259410489610f9208fa0bac1bd036e05d45bc8964840306f40db896d007a08044b383831c7e08a47654175806606f40db895f175e08244b080bf02ea18f607d81c882eb06dc0de895f0412258405f82c300ca05d4310c30f039105d60db81bd12de0fb44af81b5160e4bc44b985690ac615bc310896d090a25c431e847b1ead00ce5d782c3037a06dc18985ff177a226c2d28061178200cc2dd817524c2052a019c1bd036e25944b4889b25e203f4003896d0066259c1c18ea705be3ba25e0c313254116960de81b702f21d8c0bf80ed01f603f44b8856f12c625b44ba85a5254225922d2c69b0b4a0d4c1a787050e5a0de61bc8880975f06ec0de81b7126a2ebc5dec31300ce2eb42de817e975f06f40db81bb126a27845bc89e70412278c19b82650fc608fa5d6c06709292eae0bc8baf020d2cde0348b36972b03145ca4ba9801600240d54ba78012002c19c81aa97430f3c7a84b9d807e0b045bb4b95867249840d54b91857e1fda5c7c3830a512e2615082a50be207b2590c47516412e06032817b0ac61212249c4931e1639b424c8f5c89272e0473184931e352e0624784911cf52df628c85ae96f7080c0e54b7786260bc41348b7696f30c249504b7784d600fa5b8c5f305d527d6189806102f127960dd81b713ea2792253c4a7163d168616185a087ff0afc1ff4b6f845607523c5c23910151dfe005813f165100a63bf81f50f1600a24d5c103020e15a40bf45a18a1a26aa290c5210b4114a65b78b710a4e14a48e34b71a3a614ac8df4b6fa26e44ac292912896cf005c0954b5d84e2072a392c72522f6442c29591728e4b1c94294852522111c96392911296b7157c1eb854496ab2064339c6730f512a9e553916b22e2124c83a4aa796aa2a9c83b4b55893212448bb4b53859204aa5a7c4750cfd2d062b7817e966f15b40bf4b2381f64bc244ac7e511292c8613980d2963f1a1c2444b07866e099c1784af38d0a1ad4357851505961bea425c5eb0872212a2d3c60f0b4d2b9e2ae850715cb161c1bd4ae388e218da570c33905450b4628c82d10df5120e34684828327160c0c940b78aaa02da0abc76d02ad0dce3b383728d470dfc35142eb801a0baa1c3c613070d112e346844a87470dbc1d141718ed205c2506c5f1141905a62298168892f184424b43ef8a2e0fba56ec04b0a391c1e1bf870695b7179c8254ad384e2222a18ac269062a0892557c5b30a810c1e18382e695531ccc3894aa5809a0dfc7774aa3885e4c5254ed2970b7605fa263c37f098d0f2621883c895331ccc9584a85851e246253cc5e12329217e305885e94ef350c5878151173529d631b864f0e2528c614087f68ff31a143fc4a098bca2822513c5e1234528460e681cf03e6084c105c20b03a9283614d823703e128262f091f2938317848c849af8bc244f20c4c6110311268691a873093074b5494449598bce17848fb494f8bca464a0c7c683031d21f629491ec90ef1ccc31b48698bca21a2439c5e7224121a62f391a69087088493d46bd8b221af2420c5d10e662f4438a86d506c2113a41fc745024520d62f090b4905b178488d48238bce178487d481b8bca17848ce47e18d621fdc3f048118bce480a402c3410e79200e2f0920c8da71ccc3698bd08ff7488492d47f98e661ad23f6c5e1208d1fa6147925a8fc3144437d47d38bc2454a3dfc5e10f7d1f362f0910c8f7f17948fc47bb8c1a20123d8c5e10bce47f23b5c5e50ed51e962f085e70bca48223d0c5e70bc245423cdc22d04211e662f385e1214919f62f7867c8f2717848a047878bca178487b47858bc248123b5c5e123fd1d962f390f08ebb17942f391008e5717848a647278bce45da392c52722e91b762f2914c83c3183c0f04291851a0a448bc46918d221b7238fc13d0e3b499444a47198c260faa175c76505d51c2e94481a183421e1c44a47078c264aa237cc28724f6073410981f324fd1bce115820d10ee075216bc2d70d610bae3df82eb03fe1f8c0f781cd04c20cdc5a082f08ddb11ac43e46e3968200b233ec6e30dba19f41d646d38e261aae19a873c850b0a140e746a78d6a1abc352c2cb0c450c9630983248a3b184428e46a38c26078234ac2df051a489a2e4c29321111026203840880530edc014448386f60f742538482885710ec215837a864b172429d8535064917261f585c907d11a4e19b823e8ce30fac33883e68d231b8c33ec33b0f0919c61eb86e10ef60d2a337c5410e39197617082108cb31fd424f440f8826103a30fc74f0e39185e13686808c07499444340d5883a08b40c280d48c03128c24145fda26e0b7c8c64205840a09fc0e445fb87660e3a0a4c149007d13a63ae871a829305240a58517008501ce2d885bb09d101be03780730ada4bc2204c40906f517e62c48b988bef137c1d5432580960c941bd842307cd172621683248b830b2428692968977141c25d4365836e0d92201c29b047207c21ffc32f05e10c961ff840282b317040ac8a7502aa2d6a0acc1590649170655c8cbf02a62d522d4c5b10b6612ea2d3c74f0e25168665b8b53022628422cdc58d035915e68089017082a403a290c52116b2044450c45759ffe0b7c7fd45238586052a290c11b022a)) (q (ReplayFast.packedGroup 6 0x6e44a485ad0b560d5c1a9806f151a0cec04f81690e8229cc31f82650489027e19d82c310c2218c3ff92f7077207dc1c681d11506049c36d82a880df18142d6835706a619041dd886300bb4bdc0fc402b80b601740158339023e165c0d9402b80ba016c01881b9037a06dc4a488c114f600dc06680cb14de00ac3028607150e017e544867f0ca214643268774805706e401881b700b606f44a48037019600ac53d805d003e017c0e8869314e608a4724405f837206dc53788c10b5a16ac1ab835303ee1f4427787ff10b60ee41c5805f049201a6025800680bf06e40db8a6f0c7e1d0454386570ca207b476b405d80b60b0c01881b9037a06dc02e806f005600dc02f8a6f150600e453d812500d22c9437082431ed63b5c1158a7280d3017403481b9036e00c402d81bd00de017c53f8a830a1a049c01b8a6f01960334161835706a60d242cf801f024a027c0e880bf03ee0cdc07d8244824b181c54486d10c4503ee31f83370f9613bc961885b0e822a1c32a8a8d19fa4a2205fc1b9036e29bc53988650bda19fc54386450c0a3daa04fc1b703722a0c3498a73013e38d40708e30813f06d420b841d04523b74768804b07e22b945e2406f929204a44ab405d897a017402d8031037206dc0328a7b14fe0e34034c05b00d204fc73480db1d5901a674480e11d59019602d805f8672047c0d5405d80b60b0c018800f074e0eb41a583af0bde29ec19c811f0551016e01881bb037206dc4e1833900b606ac018805b037206ec0db89c3067206f449988ab0016001c02f89c504d60174092405f837606e4018805b037a24cc032847300be034c1b48265138e082495089cc80bf06e40dd81bd006224cc00588ab036e270c02d80070672017c02581b113a216342cb89d913a60f3c75980e71de1019600581bb037200c445581b71386016c09489d7000e06f449989cf008a09bc05f89c7041227343b085b50b1a165c06989d913a60e9c02f804b071a27441e78f2880b706e40dd8031037a24cc0db89c311560024044800680931ccc13b4031809200c419c81b500ca0afc18782f100b6031c0d885b102fd016e0188b7906720c3c0da82bf05e2016c0dd81bd00d22ddc01f826300dd01a600687e680cb01a4435805b0092031407d806500d2016c01881bb037a0c2404f889700de0254003409f80ca01a402d809f006103ee034805b009200c419c81bb037a03ec1b483090d2601bc092c0d30b6a06c207dc05b009203164d58178813f023c04481bb013e05d4003406f927224dc104893a80d3016c0188339036a2e445d48b7680b700c402483390586047c0d785b102f605fc07d8313058901260188049023e0ce40d780310092047c1618339036a16cc2cb852301f605cc0d582f1249609840e7404980ca06ec0de805b018a012444b800680b700c419c81b500de019c02d80cb00d2094c1788317036216342cb8125172a06ec2eb88b5117622bc45e88b70c76189c1e78f4484a700c40378b7900b6019c03280cb067206ec0d582970d26027c5ca8175915e0824458409f9166001a037c06500620ce40dd81b5037a2e7401f8937017e24e41048b79127501965d3803080c71a1c35a403387063c2a018c1bd036e00c4004803300c601940ba80c5013e257c1138261062601ba0bac031001200cc031806502ea06dc0bc831304a505d607d83e5006e0732032c033006200240ba4063806600c400481bb036e084c0318065061e03ec59181790ada0e5a031c0330062002403180c507cb06f40db856e80c7018c0198031001206f40db83e50adf226c00343e5842600dc0e443a191ba001a031c033006206f40db81bb126a031c5bc89e70412278c19b809300c60d9c456821324c20b1643582a082eb06dc0dd8065915a001a031c1b7037627b40de8935036a2cdc3b1817f05e227ac1f289f30ad215bc16283cf0d6e27947a54033806206ec0da81bd036e01240198063126a031c04589e30412279c18483ff1755018e019821300620124031803700ca18840bc40658066018c01b82130c79018e0198213006201240de81b702ea0c2418789650412258403189690ada05ec09f88210391018e0db81bd006200cc0248175061225941048961013225ac18b8975061e0134313806300ca05ec4b785690ac625b45c0897108f60f3c79d4063836e06f44b18353069e03b407e806312d905d61a9834f037a06dc0bc817f01da03ec07e856d0ade258c4b6896912ea189c031c69b06f205aa019c031009206ec0de81b7006624d44af83130b4900ce018804d009206ec0da81b7018e023401983130bfe27d43b1817f088215bc1d082f106761c5c03189ed13d627cc4fb89e70e0a2e82031c03701f60732019c1bb036e278401b81ca80632ebc0198031006e18f45d78031005600cc16181b700c6016c06583a102ea0804104825391a6001a100c8d7000d05d601880630196016c5d7802b00de0c3c0188baf006e00cc0e4406f858606d40db82f1066e2354003406382f205ec1b485bd01a500c60198baf058606f40db895f0062018c032817902f625bc1ae836906120c5c18785690ac625944ba896312da2e044b882090d3611ec38289611eca3d74129824480c700c40de81b70066257c5d782c301f603f40e480bf12c208244b28309074205fc100856d12d100c60de81b70066) (ReplayFast.packedGroup 6 0x122a21bc4d705661634096442b8dfa081c134927a88430c1419881b4866f0cdc0174409882a08ac93743ff8bd61e321f8c54d037603dc34d837487cb0f947dc8fbb07623efa1f2c7a3076a0edc8be43df851a0a3c83143dda1b643ac1db8fa887a74254075907c877703d408743b981c2448a1d7c47b1e1e1272044c08903610e5e07b813c870f0e1c8d582e522390e1e17082df22ad0dee7ed8fdd0a563f62061c02501850dd62b9847b09ea19643ee437189f61f52144c36906de0a221b5c58917910d8e2f9834b17ba16240df40c5827e040c030831301890d6e00083ad0ba2121a0a7c12d0266144c0a74357803217da1a9c41b16aa0f521a4c74505ca048e1158122864b04fc09643238d12183c30f430f890e17e424542c786ce0b1c4d542f18bca455216cd26703a90b56232847107110b1648185da805f00bc371408b805e022a161c02f160d0af60178ae6855300bc1ff40cb805e032a150c02f081109de017867084cb00bc2414263805e10aa130c02f0649094e0178386849300bc56e4247805e147210dc02f043509160178bde848300bc4c34215805e1dea0fcc02f0b250716017876e805b00bc01641c3805e0f720e0c02f07a506fe017837a836b00bc178406b80d62f820a7c2c3029d06ce19b80a483330c8c56841758002010209ac4dd069500be01780e1026905a6026883c82531824949402f805e3a1c017837106d60dd41b185e11675049e5da8977004627ea05acbc317fa020459c40a18e661ac202bc1b524e900be0178eeb0bc23bda017c02f02ea0d6c0738eae805f05d41ad85c70b7206fc0e085cb0386015c1e081b3025202840b480170022110c06e80b5005e041423e812e805f172c2e3817506b60f040d98129014205a400b80110b72110c06e80b506e20d8c15186b90c3212ac16a802e816b0dc41ba820706d60d8c72e8dfb1cd639cc71781f5082e2f8a050c17500ae06fc0e081c3014202d409740a186ea0d8c0ba80a102d2005c11f80570b96171c1ad83c10a7a04a40e285b903f2049c5ad8198838b16e41b1861107be1cec10a419982ea0dc40b4801706c60a8c00080a106b6172c2dc83e7177211220b4c17500ae06fc0e081c3025a02d623e810502d102860e281bf06ea0d8c00884c7009a02840cc8437048100be770810d0b8e0dc40e0836b06ea070c37e8f710366383410383b503ea2a445008bed0a0a0af43778871264a00bc09c80b5178d06ce0e281c3036508562e583750cfe0dc41038363048e049c71c8e511bee392c29781f517d619045f8417581d603747378175177d07de0fb8cf702262d7a0fbc11502222e1a094c1f7025108262f6825483f32d2c725412982523c120fbc1291e260ed46fe41b5a44624620d9c00b008106be72f822482f71a242d34175850e147a0b9c0271281049e0e281bf024d05a60b48e6101b63a8a07dc37f01f505a607380dd1cb504a65b48e0507663cba093cb83024e262c0408966824f07140df852c80af0dac1b182e700ad04961678269040d03ee0048b968197032c0f8833d05e1035e063814a819b1bec3118511090d032e0f7826303e1032630589be818f14342898486817f09bc06b409fa03e409420a901c8127071c35a408d8cfe02e4340408b8a0e159c1bd4089867204c40d6406f835e06c4008813080cb1f7c144405f855a09d413d405d8afa1c0c3a488890e59016e005812a806300c489c887d23d100c601891f10a5644ea018c5270a4a44fa015c05d0672016c161811f0542016c02e81bd037200c4015800900be001c0e8805b00ba047c19c802b001201e416180310b5a0d5c1a4859f037206f404a8097011225345c489530b8a06bc4ab803d0b3225444ad838d0c8e108411887e51051017e00485d3113200dc04781ec80bb00ac0048031037206f40db894911820174045800680bb06e401881b700b606f44a4803714de00ac06480c714f6230400480790b5a16ac1ab83530b3e007c0328a87013e209402f80930d72017405f806f011902fe423867e80bb0ee402e881680bf0b0c092805f0cfe2a0c53f863f071a1082049c1b7037200c40158009037a25244608093011b29fc04680068127027c412888f006206e40db8a7300b606f44a4803714de00ac06480c714f601e42d685ab06ae0d4c1a4859f003e02fc065886f0de22a24049881725ee07dc115928908422a34366806e81270ee4049838d0da22a0a065c781102607dc1dc809304560e349448a830db62a3204fc1b7037200c400f805b005629ec0de8949019200dc5378065150e031c2d685ab06a64b3c3f9809f14fe02fc0658093151a1ae43668a890c0e1bc204fc1b9036e027c02fc8c10c0e017a04fc4ef013d032e3f992cf006206e40db8a7300b606f44a4803714de00ac06480c714f601e416185ad0b560d4c1a4859f003e02fc32380930d724a2444887fd08420e3454181250da21bc4544409380de0ee43038b7d151101be1c68a83024e0a9a032c1b9036e29cc2d685ab06ae0d4c30281f90c0a1f4427787ff10b60ee40b48741071629fc31f8643151a0cec2ca873b167e1cf436c87068057016c01885ad06ae06e40de81b7003e00ac032894914f600dc5908a6f150e18140378a7f05b2024c1358a7314e2027c277885b0e8219d411682151c25027e1ab835303f101be30281bd036e))) (q (q (ReplayFast.packedGroup 6 0x19fc00181cf01da1b9c039810d097a056c2ae817b042e12bc2a38633133e03f41bf81f300e2090405f820700820484177819f0686089c372805f0a521c9401881d505b21f1c40684b706fe0f3c06d914080bf0e044958901119a24b448b88e100be1c0c2c08151033903b6167875b048101c616785110df603f412086150c121a3c162800500e205ec00185d90ba602fc10380410f8a0a74373812105de067c076892b119a0a6c45240ed87020dfc1bd852904ae0fcc84c40bf8006174c2014037859e1bec0bd86b90d1e174c16782210482034c18c875b047a066c04882ef06861b4401b88f112562404496892500bb0bf402e403787020dfc29485e1213603a4836402b859e09c433f81cf0d0214441be899f0df603f410b868f0702056c0df84b301da040c0158037167a02fa015c6330c12185416782c5043e00aa02fc901064224b2015c7590ae21ae42ec85d30c1218fc30a8271036a0c6401582c3067a0cc437387150b0e067c02f88fb114e23cc46782ad00aa1564413405f8aae017c44e88c5053701540b8405f85f21cc443d888125864aac94488f500be23f20cfc8ef1226236c48888ff030223da015c3190eb215c435c85d90ba6182431f86150ee2066c2c785890dce0cbc14d8207005610fc48988a111ce236c48888ff00f6067a21fc43f1186233446788cb11a2231417e854b00b910fe22b8559087e01540b88927126213dc349443f914e227445188a906060172162c5d90ba60b1446385d700aa227a07ec3810006174c1898569036a06fc25980fd03522eb40208403040d06a60018005087e06a411e80a88baf231c0b8890886df17642e986df0ded056e188815b039d0c4613686310d010aae3a887550df60dbc33f425787020df41bf8529076200c20adc15b06220b2c12b86a90e0a1bf42dd850b055618c40e585b30b760e042ec85d706fe09c433f81b50e9e0db4197866e8d271d9c97e46298652160a0e4c3df20a9056e0e4815a8a032db406943978a020e5a28fc4570aa2147a0e4c6d90c521c140e486290db21c14349470b8af615f45ff46d98c521c1413886d90d011c1616586a90ded1bc6005804282e71bc40b989a48de300940108a348d3b26e44b6894113320cac08885828cf70d8417346298bd219fc138826d039518765eb89ff004625e20adc6290c3a1a2434e836906de19ec37e85bb02b61cfa33dc61d0c521ccc20c867a8d3b187431484190cfd187631482570d3a1a0c30e86d98c62073a247d07f210e123c83d46bb8d761bc458189d1159a03dc36c46bb95f22b2c56c86bb139d1bc62a8845707061bbc4ee8ad715d603dc13a907a8ddf1d9c2be92fd06420c9c56446bb855a1aec193811504ea223c3f782948dd706e451a8a59148228bc22b87670afa156419092fc827303d409c46e3942e332c55f8cb519b633040dd8559064e1b863b3857d08ae4bf236dc71d0d751b6635d871d02711aee193874c8d6f29ac09c469d8d3a056c30ec68106d2187234ec2570c521bd40468593039309b40e446678afa2fda314c6b70df61bdc2dd869d0bb618a4340867b06d2183c33346b786de0b2c16786938d0218c40e443af88ae0e0c07b83ae8ccf199c35d869d04a919e630983e2875b1a143058aa8857b0f8c15e83ac83db00640f64125850e49ec5d281250d6519d602682528ce3184455185eb00020e9426383e6880f08842038a988cb3175435946578ba21aca02dc13f00b519467cf8f971f2a1a547cc41ed89ca2a8a0f3c5d103de07340f681e70395193618987628027004c5064645846e202a312c6252065190e06d80e120b9190637587768c7b170c96346278b1a2d921bbc04d06ed18862f784dd0916187e24383ad17ba16242ae899b037d181e2e185bb081904e61588115027117e60da82410f82073a1b8c1bb06e10986025826085530c14154406d88b601b22fbc0f305f60fec68d816c88c7162423181be8b970d741b4823e88bb17a422e44d18d161224243853109a206fa205c4a508150cde48d841d131a0e3a137c22b041907a620d83f307a1079e0f381e9066d04062f98100819f09bc06745c78e9e183c1c488070cf22ac22e2c0e701d61784895417d865a05f22dcc56d020916b629a870d037e11c427c45ab80321204192812d02860f2a2d3c5a70762283a2d3c86d22790116005813f008a00fc23983c08b4b19942a784f88b3f00641d4459597620412160c271058206d217bc2f702a2044c3d5459384e202342e6445d8e9e183c331439582a205b20cec303033a1eac3dc80ed246a117434783948b07161404086470e1508c69448895046111262e1850b00ea11222b7c589088d153e19f86be8a5f0d8435f43598bd60df42ed435580aa03cc7c8435186a20d541ac84f189e204f2296c2cf0369149e34384ab090d01de18180768a4b160422888488a4706e42ad80af0575147e27e8383259114760dc854f1091144e1c1909287870f0c21d8bc88a1b004491745078b1a06c2282c5050a0e2bec2a48afe8a0f152c2a88b108a0b15542ac854f1b2913be08882b1027511560db845500fa13ba27dc47b0ae61c8a277c583032113662718bc8898f159424ec46b037d120e241849d140a046c4fe449d8222044c5e64483966a277c08a8b2e832b05ac07b85530d3606544404397856a0e5a232c68b09b2) (ReplayFast.packedGroup 6 0xc4c076403182b609c43408041091a1ad434182cf0c461fe437d85b30b761a1c16885430c6619fc30486150062019c05f4037843e0b0a019c07509020a9a018c48d021607c431f83cd02d20fa415b8bb3000205d401980890276086c01b9289111a48d43f8803101ee05ac4ed4031957a00c455d413b837203e407a817b1431007e167804102b609c4340848d0d6a1a0c37d85b30b76188c16886870ba21fe4319867f0c12007c35f865306ba017429f8067059e1bec2dd85b30a7e0b4405f80ed967a05fa05fc48d021601c405980f713b227445c789ce81672af45618b8f1575019e246815d021601c407c80f500cd01c684f80eb2111019e50a8a1b171e284a02ec54307c5007e2d985bb04e21a04319867f0a86007a019d0910bc2429a00fc63f0c2a02fc00f81f100ce017401981c5027603b2019c071006615dc0b58889251101c6076807119c202cc66440ed94c228fc059c47b0706474202ec1f100ce01740598a6519c606546c240b3806605ac43d8881258629ac944839701d901760f881c51bc9010613886810c6600ac33f863f0c2a0b3c0ad82f50dee1bf410b86b90bd216ec2d9850b030e1a2434586c50d8e150c05f801f00820c4c0da831900ba02cc0f8c5490aa615446cf40b380ce02cc0e2803302d621ec44092c314d61d1c94483970e0203b62be8a5a806703b450c8a1b142611ec019817a81db06ec076859d08ae4a246618cb1198a223c23d8115099503b63b380ed25fa15dc66e41c5838a4a244478a6b03e206ec1cb869308ae331a0f8ca5f00be298c51e847b006603b20e2c5770afa3742059c0b31bca29b409dcce71b1a376c0dd83ae81671da40598a1f19c633846648cb90376115c08a84fa816705ac34d888114d60e5c5308a65147e11ec1c191ce80cf019c6698a4900e2369a033c06719a2366c5238cff0db60e5a033c067199e2914038c3970c0605aa033c5770e024a24446888f246a29ac397816b069a333450a8cb3022a04ea02ec313036a0c6431f861500ba36546cc8d97199615342bb870125120bf4444872e80bb0c4c0da8319003e18fc30a805d016601c4033817e816702cc6e18dbf1b8a29443b4857703764bf2059c1c51b92373c52c8d0f19b615cc3b481bb055a045405941c58afa03b494481bb069e22345298a57246a1c04397405d8a96155c6e3404184e21a0433f86330b7616cc2a180bf003e18fc30a8505021601040f881c506660c6402e820104172bec5878b170dc22bba100c21b04ae15f40769289111e29ac1008457159a27442778a7c8403273c1cb8aba83e3042c0f884930436095c35d86ef157a115c55d41f1833e275457d8b0f162e2bbc0dd86e0808309c43408041035b0c64120419f833e0c6c1908d0e833f35241938ce8808309c434085bb0b66150c33f8041167a1254120823d03360244177834282f7285450986e1143d01b617d829a8083042c319850504e202fc00f85b30c7e01b410080410372141400f800b001206b417781590ef229dc0cf857d056a03cc38f928880db18243198271017e05d41f4801f0b66084c31f861503e601b4020800f001a002c0048aa70c7a06b433582ef044e056407c848f05be082a05fc609040e01d43d682410472066c0f8863d00020fa2036c29d00da0bec07c82c502da15f44c1406d80da023c05f8a1480db06e40bd80ed19c6339c4cb85730ed20c0c03642c581fa0bec07c829b14d905ee22b817a853b0a7466f8cb714320c0c15883ba853b03f417d80f914be0a6e15a810e84af2b0457e8b1b13ae0654578421b9606277457c8ac7165a06561c18194840301cc0ce820115f62c3c58b807101d90806039821b1b86335c52883030401086e0ce86e305f6067c100c2b501e6043a0cfca59128228d422f80ec833b06f40dc89548063115c018417b9992265422d80ec8207338465e8ac11432330c38180f50a2503f634d80f9073103b62be8692817f0c0c07a839902da1a6c3d78ccd0d6e32ca047ccd1148e366c5808cff022a17da039c073011e154c2aa8b00811f01cc57d855b1b2d01ce2a885570ab22c52038c45708b6269202fca4708ae28f202ec1b70376124c4f740378afa16144f88b59171a25bc5418b8700460d52018c38307f100ae13886810cfe18fc167815b06fe17641c081cf0c6600ac35a82f50dee1bf418e80ed0b7616cc279850b06de150408386690d72041c2ec86b507021854282805f0062124c01b8929121624c447a8915125a22fc3b4845707e100de0018005011e00dc9448693111a48d402e816b1212115c489405d91da115c477403786320c8419681c5040100c60018005120a24344908923123e0e8422b870106e500ae1388681039e18cc1be867f059e056c288899f042e1bec07e802b0a8e12bc2ae80ed006200dc14e8240806f0b3c37d805f0da21ae434780030c7e18541748071063202fc1978207008200dc0398767011e4a244468893246a040c46188cf11960174462410380ee249c48489131256115c27b851c811f15dc2c288e080e723d446880f3117d01c6167824080bf0ce4120403184e21a0433f85d30006073c16785110df603b410b802b095e16c41c085d906fa1824373807300621e3c095805f0cd60cf4047821b0929017e1be837f0122110a018c38100560df416785110df6174c2ec82710d02)) (q (ReplayFast.packedGroup 6 0x1fe434287330d5e182c31c830500a612f416581030a321bd409e86770bd606d41548333025e121c0a84037806e046c08a89ed13d2270c0ac89f6806f0bb40ad857f022600dc5108a2314521d9c228852282b72d845af8b6b02b315ec22887690a4505460ac81510992038c8c74159a0ba055606d90b282a343cc0709148827b11b45ae867e82072a643fc86850e661abc305863908da0b2c08140539532182c399863908da1a1435787f90596014c081c6fb0b26072a029ca990c161ccc31c846d0d0a1fe40298369060a19fc38a864f0bb5014e3fc86850e661abc3058639021e04f43de86850e661abc37a850b0a2a14642798a990abe182c31c846d0ff20b2c30a868f0dfe03dc38a92f300a606d45e782a9084219fc199863f0206370c6e28c39191e35d45288b0f1b5234245cd8303049a156c0a841038216040c0618b1b163a2bc44eb8aa1155a2c145688a83060209340a8c45105620d92061c1b901ea28dc5308a5f149a1d9c39485251109014e125827104ce09cc0a8810b018635fc61d8a5f181226ec58d82b9004e014c17f80f510b1030e3b487291102220c44387f50f06127c06189d715422a5c55681bb06020ae41fa832b1639030e07a8a371416250c502805308be030a0a8cdc3033a371461c8c01191e2944587876906020ae41958b31057504f6165860b0d0a0eb45e88335060a06d433b85db0d921bec2d986d282771b242ed410f850e1fe2085c5550aa62c6a081c49f01fb20ac41892c3110a1ca45d181631bb503e633d867e81ef182c399863905ba193c42040f38bde13741d240ed80322f7205fc6130a7a0f8a05cc42d084606fc28884d08167013400a8246815f1e6c11686730fad0246345848a811f431c2f090c080e308a492488e880db006c3cb406780ce039c07190b880cf434c070911e80bf026c911891a80bb2dbc911826e80830a3c0eb40379456046c4fc402b97ca2fd40158c00803f007c0e74033822604545b1402b871a0f7200fc02b04e219fc34082cf0066007c27985cd01721bea019c2cf0f2a02e418e401f84e21a04319802b0c2a19fc167815b00821a3c00f80330d6a1fe42e886830d0e1bec31185bb0b660b44033805f021601cc01b8cd91996285c6608cd7157e1da418187310376115c44288490afa15ec66d865319a900de13886810c6619fc304861500da017401b8a5914ae28d44ea8a51148228bc3b387030afa115c291403784e21a0431980730cfe18fc30a807105e6023c6cb8d791b9e2c546e184570ece0c84360857d01e620bc68682f700a2015401b8b9f136e066c04880d2811f0bcc15a873110f622049618a6b2556023c6e28b0f1aea1c0c07990a921260edc09e408f811e2c5c19087030afa1d2a047c2f3056a03cc1fd839904f6131417190a080e301cc56f8d491a5a350c6a38d2105f61d9c2be873108ae48d41b8405d80e6194c32a8345101e017429f808f00e234b46a18d4716ea34dc63381130ed2064a038c2f300e21fac95587b311021cc45cf8b1501e60e52038c2f3056a09f413c80f304ea2b3a036c6330c1218fc0368653068a203c02e853f00e2023c0798acf162a2a0456f81811621023e52b89ef145e28940c08a5280db18cc03689d50dd62942036c63300e618540dd808f01e6424485590a7211202bc0368dcf1a920b8c1cc406d81e606ec059870305c635e41db806c816734b46a186e11a4102be0cf82db006e35241958c66811f2c5c105832115bd017e01987f905dd00ce167869f0a22061c37d4031959e2c3c3608b16803f010434782710d0218cc33f86090c2a0b3c0ad848d0d6a1fe42e886830d0e0b4437d86230b7616cc00f806705de12340858073006202bc02f8033145a291c07e81550a862912019c0af091a042c039805f017e03e417d82b5016603b4699803302aa150c6cf40339ace043c04783b7076600cc84b40bf948602cc6cd405f81f20bec02f80b3017e353c6bf83830942424c081907a817f03e417d81b9017e34a407b849f214241fc081c83305c61ed40b640f788f6150c6c140ed81f212848468833098a49941fd40bf88ae03b202fc0f9037202fc02f8a3d14be03b61c18e65259212fc84640bf81f206e43b4807702e222042a187f509420e0c1fb8a3706ea28e2057c1b9091a01cc0578a15143a284c50c876900ee115c1c18881110a21243fa84bf093502be2468073021603d405780f7017e03b41cc8cbd02aa150c66e40f799a632ec6688345073205445ab40ed891a042c05f8077073222043fa85430942127c0ac838308f60d146c240bf99ce331c1a2880f070604bc2909056815f03d40dc848d00e61d9c0578cd1198e337c2be851e815f1d9c3a180f5091a042c03b8171110248d43fa85430942127c057810307ee15f41b840af999e11ec6664031891a01cc12b8031101e086c3b3857d015e2af45628abb13922ae422b82f913420dc2057c767015e06ec07b80b31602147c57b40b381ee0ad40b582fd06f102be3b3848d00e627444e789db139a115c1c1816b0e063c8c057403184ae123408580310d82086c3298345074a0174097853f016602fc4ec89db138606044e640bf822a03dc82c84c120b900c65668acb13962b540ca8ab6803f0b3c1388681035a0b3c020815b04e21a0424686b50d061bec2d985bb0ff2007c407803100cf) (ReplayFast.packedGroup 6 0x945338a5d02ae293a012c02500df1814035cfc901d23eda010c5ff0042058c51a8a3d146e28ec51981bd02b10026135806b01a606d4004804d068202a2010c1bb0bfe01bc0b280210bb617b4402406f837617fc0b2802106820a8c0374021804235dc4d28d751ad635e463b8b850eda156c04040218aaa03d401089a91af6361c6b68c7917161da4040c32902261152010c76d0042262c4d1896708a60ca404089a7037615ec08981908043097415c802117061184278416592a22bd45768af115ee2bbc0acc46102af15ec0ad407782f201dc4bd8bef17ce2fac5f1855b02ad01de0ac817508be1da403b8523110634040b28c070af62fe20acc97f12fa05644c0417995262a444a58a95152e2a6c2bd8451037a03c20bacc0318122ff4607855502ad04ee2bd813a82af15ec0ab4163928624cc49f893d02b22512095c73300f21fe434286af05961bec305863702561c6c1eb8151800a0884303412b816e1a1439986af0ff20b2c03c86fb0b66000c19a873d0cb6095205bc6850e6600143058715025602da09dc45102b502de34287f90e661abc16580050c1618dc03c86a50df61c5411082d1061a06d41548333025e0a1c303877d016e038c070911901d604e688d85e1222902de05b90af01d642ca05bc0b701d6057205bc0db20b9027e074864280f31ccc305863707da000c3fc8005061a1a1435782cb0d72063c37a809f00f206d43a98715075a0b4c15484210666146c2af84630bfe11740e380b70a82070415081bf0c3203cc0d7846f050e1b3c174804700f6046c07b816901c207dc2d39068821f2234447923514d6043c604813b140e04e45e94111980a2ccc5dd862917e902de3fc86850e661abc002830d0596182c31b86f5013e01e40da87530b6a0542019c2b9016e00cc5cd81111a11054600286850e660eb42af809302de103208dc0a5025e0b4c109822100f61e9c7fb409f87fa10040df853b0ea20eb203dc0a5013e046c0b4816b00f603d40b18174813f029408a815102e215e404f815f1fae3f542048fd282a3054452692d913d905460a880f51b5101ee0b4816b01ea29fc4a9807b155505d6539807d129905c60b480f502d5058e0b4816b010201fc07a894881ab3f1c7e68fb701aa3e7203cc6850e661abc3058637000601e438d87150e6a162c36592ea82b713d4078410f8aa61ca2078c7690aa6060203cc12b0009000e3fc8005061a1a1439986af0596182c2e9837f06fa0e0403c80f1000612f4087812b86c20c1a087c2cb0d0a06d41548335075a1b9c37d85bb155d03c6305871b0e2a162c2a085bb0b7a157c37d86370e9e09b433f407982ea11ac5714003800a000c199830680071a1439987f90d5e0b2c0028003061a182c30a868f0dfe043c11081c7032605e431b807304da06d4154842106320cd409585bf05a20ba443c80430d72043431f8b2100f2056c078818702e224c44858163122905c62c281a10e8d056e49188f911ba23ac472858503a6093c11840f181e2230446388d1119213f422b83728257000c34287330d5e1a3c095817102b6247446580f51171064e165822107020dfc0c983ad066a09020c9c55f0a8216d4206418791ba238c46d88d902c713f41c1816283031f5491a872882b7237c4878927123a241c49481b70b0a1da428f413989ea04e207cc33f0059028e38a87570ea6014e33f85c30df5001634287330c162a64029837f070203e40ad8599000a1c6c39a8540800b03e454c805306fe0e040ad83410b32182c3998639068e1a143578003000a1fe41658305036a099c13980a30361056e1d6855f254903e634287330d5e2a64305863908da014c1be83810302000c3fc82cb01f2056c0c3871506761b341524187860a0cbc16182c1171103e6236860b0e661a14099812d0a32061c38a830501f20aa20c3c6cd0b5d0606285817b075a1b2c20f417b8abe161c0df415b8d0a1ccc357805302b605c61c0837d09da142c60686cb0759056e0ad817082eb14541e0417180a60e041bf8a9902e2157c2a041719532182c399863908da1a1435787f905960eb45e88305066a06d407cc67701f1056e02985d31532182c399863908da1a1435787f9059616cc0ad86e70df505b6075901882d705ac0b68b9300f632020b6c07d00fe2d320b5c9b10d3a263a0b4c801127e24d40408938823740148058ffd0812400a08ac19905da046c08a89c281ef418482990590812416a029ca9901ee014c30587330c7211b434286af0ff20b2c37d808d06c24b7c38a41638aa612846d1872882772c2c5968a8b15662b5419385828207036c85840538d0a1ccc3578103153203dc1d687f90c161c5409d805282bb432c09ec5e1219d04ee285830508f2182c31c82cb0276072c09e82710bda0aa40da82070666267407280eb021742bc06d90548187042c061413b8a3216cc2af8541080a1652081ca9901ee0eb43fc87330c161a1438a830500a611e4081863881ef2a6430587330c7211b434286af0ff204ec2af858b037e1bd407b87bc82772a6430587330c7211b4165868517a20c1419a81b50cee056c09d86d280a7182c34280530bb5056e2d982aa820711b4173810301f20cc40cd40538c161ccc34286af00a61c6c38a86c901ed014e087805282a303d4019403789e6145401b41038abe162496040539532)))) (q (q (q (ReplayFast.packedGroup 6 0x2cc14492b30cca13e43ab870d005e08fc1f181cb03fe1bb2051c42f0bd618441bf80a307ce0f8c000853b0a6a0ea45518509037e11c408d84f8805f00bc12840a3885e028c404812682ab03848954127885e17ac051804b0e32125c08ac61106fe046c4034101a04e08a48af40a38bd610bc08080a3022a0554093800102b21c6429a859482ab0b242224127822a028c080842f1546055c2e085b90b290456051842f0bd6167c23585eb0b3e4c2c26a83ca8147040421785eb0c22003c12483a915460914284846b02ae10f408a81bf080215b40518105027e13aa08ac5eb0b62015401a85910b2a104433b862f0e2e0b242104101885e17ac0aa835d06d20d9c08a810702120fbc184831702ee04040939297001e0ea4122846b0e2e1d540df41278b3e4c2c271849c820317ac21783ef0c2202cc1f383e3000214ec1d48aa3037e11c41de82d50cca13e494b85a1047e1c340938100822b0d9c21785eb0c222d44130815907522a8c0ab80bf07c60af42ae82d509621e5408a41598bd610bc5a8861102b5055621785eb0c2205545a8815902b7000400c82530e320f9c25c853b0962029427580bb014505662f58155085e2d441308aa30c220dfc0ab80bf07c6157495a41578bd60ea45a8846b048a014c2b284d70b2210441d684b082ab10bc308810702120fbc130817f0ec615b41f14151885e1844019858b154600045e2413ba5c608941368664825707ec0fe81b4824f0cfc227823b0e1e162c0ee81db03be176c12f83810c4e2d9c54f813282371c342ed41158d0a1cdc35841138bba44ba088c5df2259043e134852c820717747f740fd8bbe4392037c01b00dd03e62e5866481ef0a3c1708056808b102c02240d188de0342034c37f00d103d65ea83e9080206fa078c435037d03be17280ae81ab10cc0df40d3859a2d22018c0d30062406a069c229045a45ba061c531037d02ee2f5837d0d0a095205bc6b10d6a14442d740a980a61e2400a80a8816b0a7c05d406f8aba266c03740a98b6a0f0a052c42f0ce1028e2f485c6811b145422440818836190203dc2cf085501ce309835880df006c1b1406186fe062202fc019086d002e005832480ab183c42540538a1e131a023c5ed0f1500de5fd86b0806b163c2c8866a8067163c2c88660806308ac81a402b84e62d3a012d0d5051e440a011d0f3051e433200ec2932361002628d9244800b0cc42e582e680070014001800904da00745e787bc803b1fe4002800904da1a1439986af0596000c18681b500620aa41998023003a11d404682d1038e08842808be080471fe4002830d0d0a1ccc35782cb001209b40da8031066a182c0138af30f9e17a40cd401d800a00243fc830d0d0a1ccc35782cb04da06d401883350c16009c30a868f0dfe00740528033033617a42f586fb05a21a940e385bb09e6120c023812f050e01bc015822125e605e40128127004600dc01a80b500fe04ec4bd40379fe6036c7fd402397c625f40118a0280671a14399860b0ff2001418686af0596002413681b5004e0074052800300620cd418c86330426185434786ff0cfe014c2de844d0d72063c0e3806f0bb61b3c143822125e60204241812f0222043c019803700aa1d1c3a486470ccd01566058c150e16056a01bcbb7151e01544bb40339fc63f4402f8fde8063182c39986850145009e19f83310e2900760f98005001218cc3fc830d0d0a1ccc35782cb04da06d4001860b0c2a1a3c37f80a5004e18fc3ab8715075a066c2f485ed0bd61bec16886a50b7613cc097828725e601cc0188173006600dc00e80fd0186039424f403380c203340194061a0be07d48294033820612440aa403183e61a1439986af0012009c3fc8005061a0b2c13681b50eae066c2f482d1008e1bec2dd86a50c161c54143822125e604bc2f580cd00663ebc7d08fa71f5600942488030806707cc35782d1008e029401980e31f31009e05281f3000a002431987f9061a1a1439986af059609b40da80030426182c34785db0cfe16f42e186fb0d72063c3a985ef0d9e1c541d682d30a360a1c11092f3010204bc030802700f603dc019811b1fee3f3c1f98ff4806707cc023816901c207dc05485a71f61009e09781f3008e029410980bf016e05a40b5803301a607d401390c3066e4322069c0ef1f4100ce0b4812f014a07cc00e817103ee02a41e983b1006502de05b81f50ca102de0b6902080c302940f98047025e018406a80a902d240ac82490230d2a4052054c02703ed01867d6900721be43e487583b3066d00761868047022a00743b18061000d020617486f10b7d01e62c6876080ef1644355406f836e06f44ae402d937e0cbc1514021866200b2004c7330c1618dc00187f9000a0c3434286af0596185434786ff00f21bec16886a515e6170c2d984f3016e03e40958151080a1df42ff80090042071c023817900ee18fc36988050e7a1c44052833b025e120c14380250c3a049c1168574804b3e947c9815f1f4100862ff81f3008e008401281bb004e01bc04080d3015215ec22880f101ea26f2054cb09015236e207ac1bb0af603c45938ca70aaa03d403f835081a72c646eb80a9896a180c15d4081936a2c4c6e58dc11b56117c3b4808080df009c037402583e6011c0b1845f004a275452a8a5714a2292c3b680818af6148a012c45f037a) (ReplayFast.packedGroup 6 0x36406e90ae833b1e3426f801908520eac2d185b70795060626f81808333213c3e14195a44201020c9c01909be187c0f241918bca44720c7c5f10d160e0430c829f0122063c37340c58b46002c19c82a304fe0314102418f8b162e6438785da804307fc00687e3004207aa0c4c5630a89061e3c9912883031a1c00c861f056500be345802e82ff09fc3fb417b8a66129a0bcc4df090905860b0817923f6105c8fa4179883a106c8f541779006478a0bad0e70bce440a0b9c3df0b9207220b8c5e5070d05b6044812c82d70ce4283416988724c520b2c3171681058e272813281ab18441f1842501a903c621380f082b7056c4a3415f86ee056e2e783c882b3122c24286870b5102e62f7868b01721a420abc30b00ee264a0a9c02902a503d6068860d01ea0f9c21180c282ab46343a2918682a7137403b413b8b0e163c1f1407d8d1a06fc0e184db091501be0f284df0ba24c2a017c5f102ce13740378486800b18442f5842f000a00bc00c859f03da4c2c271807d08e204ec2f5888b0a5e201a0a8c5df226504ee21785eb005e4c2c26a84e30b3e07b403e8471037e184420083e30ac6006415e83cb108a00a406fc0df01d203ac83341278bc2458a088c5e521a102ce2f09006814b44cc2f1912e813f03a4032c1112265014e0719114805f00bc014803581d60394857403384521be2017c0e9005310bc2f58611006a01940528bc507c6000402583a9154611ac28480290aca014c01780330c661c22014c42f0c2202941f185eb178a00041d4846b1546012c002837f013e104440385b104b200a204fc42f0c2202941f185eb178a00041d4846b006a2a8c28483cb0166012c032840101a200cc31981cb007a165404f81528177178481f40b3885e17ac0528bc500020ea455185090c220f8c02581ed09c601f40688126814b00d40328005085e17ac30880b3014a00041ed83a91546161c28485430b7a158c2ae856101760f2c31d8b71042604ec275884502a1054e2f0914282a305448a59013221644648a48229078d054607380db20fd04ee01a806503da04ec07380e1219904ee88c80e3216504de8b080e7221502ee0528001085e17ac02586110176049e56981cb0f3e04ea05dc0a500022a8c21785eb0c220dfc27c825900f9029605280bb006a01942f291fe8177178401a40a58bd610bc30883e7048e003c1fe80bb014903f62f08810817716cc2c383cb07490296217861107ce157c01a8065000a150a03ec005085e17ac308866509f205442a74065800a10bc2f586110166029405d85370a6203f413b83e700fa170c1f7812709a2145401488090b2a17ac03240fd814a10bc2f5800106b60ea42678137018503e62f382f0817710bc30883e3014a121426b84cf01a22c7c3d2407d885e2f1429b861107ce00142f580c3038211b407985a4806b00d407c807d014b10bc2f58b51017600045e2853708fa029203ec005085e17ac30880fd0b6a04dc59280f3000201f41f341378b6a001421785eb0c2211ac23883e70cca13e41ad84dd0a9d03f621783ff026e03f486f4137885e0ffc30890b1000a43a4059848507c62c7c26b84cf0d320bbc03980d121ca06fc87087210ada15ac5bf8ae902a6355a061c5370185049e21785eb0c222c941d28001099e2f140bd83e681fb10bc1ff85370a6206fc26784870d0e03f207cd12b01ce4602051ca69239500d601a8155000a10bc2f5861101f20ea4551850909ba135c06883e30a62028c0df40d18802034207cc0f90c2210bc40480050bd602cc000801b178a0f9c29b853107fa13440df84cf07de0e942ca851500cb049c33584f90cee18cc317823f06ba0d7c03241278a9e1afc332835d06be18cc317806580ca073a07cc42f0bd618445a880bb00022f141f384b90a6e03461fe81be817710bc2f5861107522a8c26b847d00a60f8a01ac155000a10bc2f58611006a0f9c1f18001009614dc29883a91546142426e802f014711c42d24035800a10bc2f58611006a2a8c1d2800108d62f1429b805309a200a60148806806b001421785eb0c22137426b84cf006a2c940008bc502f601f623685a4806b135c10a8053163e00d2039c5fd05ca0b8488a4035961a038489740298a9e1afc33283611561001605180050002094c0938029211a036c8954029824e01cc002800104a6006401490ed01761d92014c127000a0004129800f014600a47da80db1f4500a6002800f0146049c03985eb085e000438c85350a760064129861107ce00d40df83ef0166166c0ac8157101202ec06887990e0e04dc07c807d0052410a03ec07d0932036c8a34157a28a036c84e4127800a000400c82530146049a03ec9ef149601f44a041158bc24052014d03f052600a207cc01b0e4d015614980550c3501ce30a842f000a000438c853b0032094c30883e7006a17ac08a40558a061b0a01ac5eb0b8611b4235838909d60e92002c5eb0c220dfc9728004805f06fc208858707c5001621785eb07522a8c2848611016601cc07c83e308d600bc20081bf0796015401a85910c5e1c5c5b88004824f037c04f80e520a100be217861100e603e401783e281f310bc2f583a915461424308853b0b5900be21785eb0752092430880b308d62074017861702762dc407c402f805e073a08dd1d50bbe477a017c5eb00e610bc1d480a30c22)) (q (ReplayFast.packedGroup 6 0x1a3472f80e3047e0166346841b045e045c92d851b0f8e1f0c4c2848900ee0164918885109ae0e7c1cd808b010a085c32480ab07da19b423b404382020154346802f00860204062811101ce037485d84df0a4e41c2088d1af21ae021e0dc8086818b038c13691a88087040402a868d005e0204062811109be00640f284870a4e05ec28d8539029e128c04381bf077a0e9c209846907aa010c40c81f324420104102411182d20442062c10d01c605ac2f2827a8103062402a868d005e07441be808109be00640f284870a7205b40638223000e031407fc0ff0282067697781cc8313038c13041598bca4452080c15500a9023e2f385e1241d020604085e30bbe43da040d1010bba43ea02ac055020217bc26e868b03260204293815d0bde1a2c0c981890bde1a2c0c985e1047902060478055020217bc34584dd005e05640ce804b845e059c28d8777010220643a1922100961b9a0cec5ef0d16064c871415980aa04042f7868b0326208a080c08f005e04040ce815904aa0acc28d8087041505661e68159230d0956127819d833a0f340478101005e07140acc0870a3605640f4c5d103c9021e1178777010e20640c192212486485a0e2c0e72261067608084df011e00bc13f82b30a4e146c06e85e12146429c0e290a882372c3408d4101811e0154017810121ae4364869841b045e1ea442a8857246249b404d81f3022205bc7f081e92195066607390b0820304040478055005e438c873819921d105a607390b70bba42d2080c055005e178487f80f721f9023e02a837d0bd6023c3458255032604442f5808f0d16064c26e80550202149c0b4818981ba415a0b4c37d0bd61a2c12a81930f0d04061be85eb011e1a2c12a8055032604042f5868b03260df412a875c811f17ac02a837d011e05a43438255030204420b4c08f023f093c13c408f8bd6015401783cd011e060406e82890a4e0a1c255814d09ae0624084408f8bd6015407380dd04fe42c426f801902d241a4047816d023e067214dc44115c10a2683280f720c509fe07387a0848b179c8a84101a1ca178c8704055805e040402a84dd01c6091429380d902ce421428d811684d709ac40d85dd230909160b3851b022e08fe8c381738bce46b202ac101021a00bc071805501b20964117823f03aa496c0f98ba502e508fe20d87c70f8648c442887770c96146c0a682450e8a08fa12cc03321090156017810101c6043402a80e110e50406080825904fb038c13cd18904ef177c8c14101805e0964071810d03a2040437c827884c309842ee885284c309848ce425986fa00bc2f580e301b2096412a88690bca00cc84142598d0e093e2f0825882ab17ac0f04055a316432c8c381550526106c1178055023202f20ccc41b045e06643f441178eee021c40c81170ff5056626f80ed02b21e32088c1112195091e12385e70f32036487d416ba23a0384868408f89be093a017c08f0be605ac017827d04ed074e0e9906684fb178413dd0cb01c24452132c5e104c909d634381e30956217413a423f847e436213cd07b01b2432a122c24521ad09de01790cf01c2446a13ac287019a1962017c08f005e17cc0b541798a2e05b20b5c35709be006c175883b0a2e16dc4cd812d02d605e2017c08f005e039c07190b4805f0374071802f0be6178482b85df0bba4394870868703c6149c25586a70c5649ea047c25701c60374139808f09be1784128852720e909ce073910c84df177c2f091de84db17948c5426b90ce4672133c5e720610566223856f0b2e093c0ac42658bbe4622130c5df234d09762ef91e684b3179c8d04257a2c617848af42518bc2177c8b8407983ca485c41b80790e29054e00281528173001405c424f81da16aa126c2cd058d02a628780a8811b16cc046424b8b0e0daa124c68b0c4100a623c8028833f036c0cf403581d200d20f0c38103c100b615f802c848f437c06c908e848b0364844423f81b2422a118c227046106a60d4854084630b4c118423d81c6037482f416381ce058a11dc5bb0a1e165211cd0d10a1a3fa203bc71300ee1c6a118c60f0bd21d3c32f8322844b182c00187330ebe18da10dcbd100ee0eb2013c60b0d0a1ccc013421788360f420a7c68d0032079426f8539090e05b40a78bf306be141a10ad0010bca4022105c5e1233d08168c385e5234908062f28fc0839329e48bf41ada36e02262ef91bc801f003c34681e509be04fc00585390111002e26f800a82531a340d640c186fa04a2025c28b24b500a6351868d009600a40ef81c9018107f63be80bf09a6136c06841f78bc240aa0fad117000a447a0e0c3bf038107c62f3919883db17847f341a18bd206820efc5ef0e0d0776073902a83b70b7c8cf4157956a46e20a9c77d02a6135c26780d0818314f430982610896030415b85b302ad074e07380db01c241520e4c5d10a7a072430983eb17aa0e7c21682648393133c30041578e7a0d7419a84e882a710f43be868d0a7a184c0b384d702ae159c38d81530e2507161178352837b17ac89841bba21a17b48a741b98a3607920d8c4ab000500260a680090a4d058e07581b0801312f4004409d84b60a7c00b84c302c6165c04e41b78d1a064a0d8c5c5228506be20a921f135a0f520c7c4e1031d06b629984a883434884916874f0c1e075c0ea828b044e0db4207866a833f) (ReplayFast.packedGroup 6 0x2e641d381a500be485c0a2803903660a8a01ec083007a049c041803d0bc209ca01ec3cd011e000400a837d000e006c26f80750696000400a8097013204b401e806c8107020c1e6808f0156026e033801b09be000400a86870566121c1258b98811f006c26f8001002a17cc1a5883b087616ec4cd881481072dc48af80e7220d019e0338083049e020c03382788107019c13f806581ce0192033c0010036137c3468487130a14cc0db85cf00ce0054251807d04c60e9c238846b10ee031c00d84df130a14cc3468487094601f4000801504c60e9c0db85cf08e211ac43b826b0036137c000801506fa48bc4c285330d1a121c251807d04c60e9c0db85cf08e211ac43b851b01061794073872a8107023c04185dd2259020e16f81970105023e073912e811b09748ee408382063fb203fd2250cb901be047808a80cf000402684310a7a1c6202cc2710da9015e02b85e10bce482a02bc0b323ad012e06e90508037015c025801a80af012c071813880a7014c36e912c80a71784089404b81c2039c0ae40298f4a046a00dc8352161003e2f0906c8003006c000800e803700040258001010a17840ee400f822a4032005c5e5235100161d3853703810006007837d0002002c00285ef0d16064c85885e50bb6183485b40058016006c000802900a6015c416800f000a01643e98a8501ee1f0c8ad87d91236179c06e821322ba49ec8394059a222444c88782e1045a20fc03380ae80af42ec85e90af01ee42b2029c00b003600a4883806f2229002e00780050036090c000802908f20e2c177800b0d7217bc26e868b032603bc07390bf21a6436411484ff05ca31a45a380570fae06340c59221099a026c41c82af0f6e0a52005c01b0052003c0028059003201a407380531fd6459c8d791b3045213fc17287d700ae036c92c828b2112485c005818301063f0a029c0290036014c02c80e7001e001404680b900fe179c06d8259235902e60738029144e014a041c0ad010502368b2916900ff0b94060405980a60004073813c80a7006c0008029001e001402c85ef0d16064c029405980a6039c8c3918b22be46341a480bd0a3607a2029c0e72195006e000800f0be6006c02c807f00a620d203fc01b0be6003c02990b080b3006c2f98001001e0164073805302790166014808d0be60004007800501ce461c05e918c80a7137c076878d06ae2dc41e5842d02f10006007837d00b217bc345800100a6038c2f285db0c1a4472000c10d00b217bc26e868b01de003c0028029011a090c177818501f2059c12484870a6214dc00080b901e62d4407a80c308e605c45a38b7300fe259207cc24305de00c40398b4681df20dc0d583390dcd023634584dd0bde003c002801b026a01d433e8bdd16e202341e5405980b2038407c40598716003c002802901de0434153824302020384071910501fe0a4c114831f00b23152080c029001e001435e810d071603bc153824301c2038c07fd125220a07d414982290e8a317a07cc0e3224503be00780e101de18340718159223903be2f980ef03c6042c08685e1048d03be0868b71003617cc007806901de0eac41d929f01fd03be2f9810d04ea006c007806916e2040400284cf01de038408885d508fe079c082810703f605940e3892f0c7203e2088c5f306fa176c30680f88217038402941018be609d413e40ffa53208ea077c0d3252d00a600781df00521a8c29e84790efa054c1cf86788053003c29e80290c261a34002877d087a086c03b86ad039a0c540e7400f801e072400780d981ce061a062c7b10189031e3df91c10bba470a062d1c10bbe4712060c22d01de019c41f40bda19601cc8c5878d082602ba059c5df23c102ae128916c8117476c2ef91e4810b039c806400b96e2137c005829b0b4501be89b80f72269019e28d841300dd01568d185e12319010e93d84ab029a0a1c3268108805f1a1c2558124805b1f34883400f805a0154007868b0bde064c800800f0d1617bc0c98055005a02ca007c02f00860744042808b001e019a042c02d010a022c05590390bc24132055c4df0a4e00b405580b7a04e03747fa40ab8566146c0168043005e1784815904f20921d141708122811700b402a80b32001019e0168625005a019a042c02d010a00b40404043805a010c0608687010d010e2f58055005a010c0c08214810f0204042d0370bbe40c2040c5e115b501e63e387db0de5019e2f287ec80b304645a24055805a038c025c1f7204d010e0168b0d04de411a016c055008617bc26e868d005e012c02a80430bde06dc0aa8066801f1a3426f801903ca14e40b680c7001e088c305868d0e6600b403c400f8d1a079429c801909be05b4243800f01fd010e02c802f02020154346804307720442021c059005e040402a80430c161a340e880e3010206c4399802d00f20374831408182ee021c0ba4059805e040402a80430c161a340e880590102022c04281b10e6600b403c810a805b00b405b408ba196021c8c3408582e6021c09e40798d1a01e2040c059005e040402a804306fa1a3472f86ff08f2039c06e8085037a02040d8906e810b0a3c20d822f0fd202f43e387c32462214410b87770c96152c0be40818bce456202cc02f02020154021860b06fa1a3472f82930102038c06c805904b10206017829302020154021860b06fa))) (q (q (ReplayFast.packedGroup 6 0x1600d800b000a46041bf8015009a48dc07190dc802b07444c48014800b002c00d8005154a007a002c005003603ec005801f803e0a1c03880ba800b002c00d837f003a0744002918f1f7a00cc814804d246e43342f3919924f62e940f980a7233600c411080c0806708a401c4005801600cc056801b06fe013491b801d01fa49ec5d2821303e6074402e804100c200140eb87c30fb201447e583b301610146170820e8083038c87740338016006c00e801f24f62e94143821303e601c4822805d05c2410410780610fae0654821401f81fa002e00d801f00160a1c1bf80eb00e20394813400b803e006c075800b01f600ca005cba503e60a1c1bf801d03a2015c0288b3d006203d45528041129e002c05382008083179411c4031850e2e9493d86830081007e03c809e8037007c018927b003608840514041833a049416782d6803f00c493d801b044203ac135401b80aa006c018805524f6084c03d808905c2007c2f08ff107e6017c8a1401fa4f6084c10787d724422e940f9828714d2472c02b817f048201740ea8041239a089c00f91d08113007402a878523a5015603d803100aa022407581ed24f6084c1f9805f1059022607580b480ab0074075805480af2e9493d826900ad007e30486830bd21d6c0cd866308ce0c4400f86b080f703640e4407981d6093a037c2830439017e172852b0f4d015e0e880d28063032412780312312039c899403184ee03ac0774023953a4a6a00ec02300ae14f40a68001018e008c02b853d029a0074014c5e1049e00962f3805e803b008c02b86a304a610f4252853d029a1df433a81290002074401285f501aa0f640378087005208a40fe8079003a0a3c13b40258efa12f433a853d0d1a17a423286d7006206fc34b8bd907fa0b4c05f82110826264200ec025051a007203cc4bd0a7a184c34681d90c5a1f0c20987d9017e08444d980d080b712ac939405780ae01e401181d10d1a0e0420c805b049e015c03c81d100461a341c0841900b609e203cc1d100461a341c0841900b609fc0e8806500b712ac29382870d6604940a3862280af008c000805700b601e40d88a0880f3016c011800112b1016e0118001236e055c0d8808880af008c02d807903621ec4045805680f3016c011868d00520e040e884ab24f62e941438093024a0c5403885e12466031202dc02300f245fc02d918680f303640e2805b80f2203491881ae80731be40f840238046016c00d4023807203cc02d80ed0046074403d824e81db03a40c8403981e6016c2f0919101e617840768039079a016c0e8808b233e093c0788032807303cc02d80ed007203da078c0f100f500e61278039039103de079805b006717841278033205503d62f28261006640b2079c05b016903c63a784190d1249ec5d282870e66000c1d6821f0d6212bc0d4810e81cb013491b80e5219503b6135805b81c2016c07580ec802b1be400a40ef8bbe472202dc05b01c203ac01185e501ce4512070c0eb01c103b60e8876b00f6179c073914681c3039c89540c1974a0a1c06040a38ed6028a069c24d040d016e02d80eb015a46d2063c9590359016e06381d100b601ec064c0e101a5005600a91c880f71a145d282870e66000c35884ad0fc201ea02dc0c70192016c14380e080b71a2430581d1039a073c10f85e101c21ccc00186b1095a01ec0878753075a1c5416981f90666284402d822b181a0db4075920081c303ac07e40c981920a1c069c0d30bbe03ac8e740d381d64722064c689018e182c0e881cd039e07cc109821f01a6177c064873300061ac4256807b021e1d4c1d6871505a607e41998a1100b608ac606836d01d64732064c05d23c210640d0837f0fae206406491c481a701748eb841903420dfc3eb8819238203261068231041d031e06380eb0ed5031e07580a2818b031481e408b882a01e4406923101160e3a062d04708b24122061c77f039502ae05590cc818309340ce40b1a3e243d408e920680e3073c0e6821303e601c2054c0b30151023e0d1808e809702c4073804a817b446c06d90808173460405ac0e9222902a605491148167039c06e90688163067c0e940af86fe17b430885da8097038c02540ad8bc247ba034c01700d102ae07091188153036c83d409b8bda078204cc4ab0d6500f606481ea8073000c25684af007214ec01e4097938245f2048c37f0f75023e14c82370685020e14f808281170e145a14075870201d2041c5f1002e02d409880d3019501de305868d130a122410d80770ace12ea03fc4e104b6019c31380b480eb013491b406d815a1074116879080cf1384048403d809a03c438c40398c1a013407880d107cd008e1be85ef0161006e8c085e1232d00562ef91ce800b0a4401190c48003006c26f8001002a001401c84310792056c1d385d10152121a01cc039000a026c0624005807200140c38039000a039c0e440058036137c00080150862057c002815a807300f401c8067079a026c1274067879a00f401c809b04fd00e601e8039049e00e413f803c80bf039c8a8403d80be00f40338001002a006c12484df07c2462c8c69187222a14ac1a4405f80be0f3404d806480bf00e413c8001002a006c12484df0072022c1f08057007a019c14780e7226e08ac03f40398002006c26f8015049200f40e883cd00ce1a1c1598487061e) (ReplayFast.packedGroup 5 0x11403480af1f623f9489883b500d9007e00f802581ce44b4007800901ce009421e84ab04890096007801b0049003e02980228013037407381870012003c054400981c6039c00490b50012007e2f0801e8013002400280e70059002603180e7253e019403c868d013603340048071050e0262038c0e700e100268a7912d0012091203cc0e7003601e48a885e7225901e6073801b00e317840a8404585d607fc2e8804480c7039c0314065831e01d403f405d80e2019402e4071815201963438381003612ac1438ba503c2106432b82cf019901362708619133a2fcc0974041809a010200cc01900c901be07080b880870d7c021404580020112031c001005d01762f08023804602f201ac163006a02aa00fc01f04f5010e1ae8339019500f631d863908da1dca013c02700c6177c1334033a53e090402e81ca804f01bc05d85e101d640aa010c6850e66010c019800d03fe21d41d18361004e008401e406fa05e03a4806406380e2018c00d806e80e3020481b406f80e20214813406380c601bc038c5e11ff2036c80a406f816e018e03790310bba018c819406f8bc2179482380638362021a023c04700c601743cf4065885a1362031c017046a011c0da82970bda011c09581ee80c30afc5a9403f82922ca401f849480bf110414c824080bb04ac120884c80b71f8c10c81ff02de0bac0bf85f903fe030c09f829903462d9a010c2a9004101662e885cf14e9015e002805701d617b412b40578bda04da02ac05501ce03ac8854055a20a03a48b040538bc202ca019ca3100650146048853d075a1b5c3be404d83c2183c39980030442101c31c84a30c9e070c1d640438c161ccc0b78221080e18e4101867e8083182c399804102de088402c86388067090414280328083182c595403f8b86052a019c1b504822dea017c9af224d00561c8839302c20ec443f8f9b002a3f12002c02f000a02a2018c0e700a5007606f801c805f001401785e1017900be00285e100470374073906c803b007406e80db2231007683f80e720d5006e02d802f00660592002c023000a007400d8031006609e2018c023003600c4002401b8046006c0028381003a01049198033007e05bc07380a4807f00fc0434041804600140218064807f00740f9927d05c20232011c03f003a00140118033049d00fe00e8005007e00cc014403f800a010c13f403983961e7c1ce803e806701bc143814d005e2cf440f402f89560a1c0314023800a010c014401b80460744002802f003609e2018c04304f1008e0e88005005e01940e88005005e09fa00fc0e30331006e00281d1005e00a200ac417083646ea005c0231355)) (q (ReplayFast.packedGroup 4 0x17442ea85d91016010c00382270266013c10684bd0fae48b4009892f0032034431b4013800200241c8816307c9000e421828700660d7432280131356174416880a10005002e008929f00660d74005828700510046018826a801f0004037400b967a002a006c001000a0152004c09701ce00ba000c001001209aa000c0090001000e0198299253e011c00b801f034604ca000c0030002178408f801b0045000e000918304ca006c0544001801200442f08001000a1a341c0811f22c608240064001801e182c34683810bb606c4399800100a201040258067007a087c001871525420c1c1af83330099000e39987530d92090414086b0800306c4025800309461ccc0bd81b10c161a341c085db000201f42da8407004a017403b847d007a17d400b805f02620b4401b4011802206c40544011801209e2007c009023d00361c0800d000e07fc0b7885f0042004400740258006128c39983810f7a06c429e80d100b201da00fc2ef0d7a023a008c01103961e7c0e6805f03d6007c04a8060803f08cc11b81b4801f026c34681ff001a1f8c5188ba5007e035c0a48675007600e401582248013039c0318009001e009400f802d0d0e1a2c34685e105de00140009107226644d4039929f008a1ba437b83c51f620ed4693402d80ea00142f09107201a) (ReplayFast.packedGroup 3 0x1a003c00180010039000e000801100060bac02b805b0069000e008803306ba4a7c0058047005249ec1098003000a17c412d809d010602441138009097a004a002c011001600a4001802710862e94067927b04260a1c0198299253e011c00b835d000a26ac0a182d100920bbc00381650c6218ac31a873902121a8412f8009078a178400a8133034e032c0df847708260064107891b03b606ea00cc0010fae48b42fd806a802b000400484bd02421af427383430276089c009c79d0029001e421803306ba0a1c4d58143000649ec1098299253e011c00b83610d62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30143 : (runProg 6 (evenMask 217) (s30143,get4 s30143 0) p30143).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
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
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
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
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 51] [15] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h9 h21 h50 h66 h77 h82 h85 h89 h98 h116
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s30143 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R Z7058 u98 98),(R u65 Z24 65)⟩,⟨Z1021,Z4942,(R Z7819 u116 116),Z1021⟩,⟨Z1958,Z5397,Z1958,Z1958⟩,⟨Z2645,Z5994,Z2645,Z2645⟩⟩,⟨⟨Z320,Z3876,(R (R Z7242 u89 89) u116 116),Z320⟩,⟨(R u82 Z1348 82),Z5066,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2115,Z5559,Z2115,Z2115⟩,⟨(R Z2892 u116 116),Z6230,(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z504,Z4536,Z7389,Z504⟩,⟨(R u32 Z1534 32),Z5163,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2255 48),Z5679,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3108,(R Z6528 u89 89),Z3108,Z3108⟩⟩,⟨⟨Z723,Z4797,(R (R Z7690 u89 89) u98 98),Z723⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5267,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2409 48),Z5778,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3333,Z6686,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z158,Z3672,Z7100,Z158⟩,⟨(R u82 Z1140 82),Z4992,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z2002,Z5429,Z2002,Z2002⟩,⟨Z2750,Z6072,Z2750,Z2750⟩⟩,⟨⟨Z348,Z4016,Z7277,Z348⟩,⟨(R Z1407 u89 89),Z5096,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2162,Z5577,Z2162,Z2162⟩,⟨Z2978,(R Z6300 u77 77),Z2978,Z2978⟩⟩,⟨⟨Z545,Z4668,(R (R Z7441 u77 77) u89 89),Z545⟩,⟨(R u32 Z1576 32),Z5184,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2310,Z5710,Z2310,Z2310⟩,⟨Z3163,(R Z6564 u98 98),Z3163,Z3163⟩⟩,⟨⟨Z749,Z4854,(R (R Z7720 u89 89) u116 116),Z749⟩,⟨Z1809,Z5298,Z1809,Z1809⟩,⟨(R u48 Z2461 48),Z5810,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3433,Z6748,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3758,Z7154,(R Z189 u66 66)⟩,⟨(R Z1196 u85 85),Z5022,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2024,Z5505,Z2024,Z2024⟩,⟨Z2795,(R Z6130 u98 98),Z2795,Z2795⟩⟩,⟨⟨Z378,Z4124,(R Z7322 u98 98),Z378⟩,⟨(R u96 Z1444 96),Z5121,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2203,Z5610,Z2203,Z2203⟩,⟨Z3018,(R Z6336 u77 77),Z3018,Z3018⟩⟩,⟨⟨Z594,Z4744,(R (R Z7462 u77 77) u116 116),Z594⟩,⟨(R u96 Z1608 96),Z5217,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2343 u77 77),Z5731,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3210,(R Z6606 u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4903,(R (R Z7742 u98 98) u116 116),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1865 u98 98) u116 116),Z5337,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u112 Z2480 112),Z5839,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3500,(R Z6834 u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z281,Z3831,Z7184,Z281⟩,⟨(R u96 Z1229 96),Z5046,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),Z5532,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2834,(R Z6190 u89 89),Z2834,Z2834⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4236,(R Z7357 u98 98),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u21 Z1484 21),Z5142,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2231,Z5642,Z2231,Z2231⟩,⟨Z3048,Z6438,Z3048,Z3048⟩⟩,⟨⟨Z677,Z4770,(R Z7581 u89 89),Z677⟩,⟨(R u96 Z1645 96),Z5250,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),Z5750,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3261,Z6644,Z3261,Z3261⟩⟩,⟨⟨Z970,Z4922,(R Z7763 u98 98),Z970⟩,⟨Z1912,Z5372,Z1912,Z1912⟩,⟨(R u50 (R u49 Z2525 49) 50),Z5866,(R u50 (R u49 Z2525 49) 50),(R u50 (R u49 Z2525 49) 50)⟩,⟨Z3531,(R Z6921 u89 89),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3644,Z7063,(R u65 Z115 65)⟩,⟨(R u21 Z1044 21),Z4951,(R Z7834 u116 116),(R u21 Z1044 21)⟩,⟨Z1970,Z5406,Z1970,Z1970⟩,⟨(R u113 Z2708 113),Z6012,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z328,Z3880,(R Z7246 u89 89),Z328⟩,⟨(R Z1356 u89 89),Z5070,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R Z2134 u73 73),Z5563,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u113 Z2930 113),Z6257,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4584,(R Z7415 u77 77),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1548 96),Z5168,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2273 112),Z5687,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z6540 u98 98),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z737,Z4815,(R (R Z7694 u89 89) u98 98),Z737⟩,⟨(R (R Z1734 u2 2) u33 33),Z5272,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2429 112),Z5785,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3341,Z6700,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3688,(R Z7121 u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨(R u21 Z1160 21),Z5000,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2009,Z5459,Z2009,Z2009⟩,⟨Z2762,Z6092,Z2762,Z2762⟩⟩,⟨⟨Z352,Z4048,(R Z7282 u116 116),Z352⟩,⟨Z1411,Z5104,Z1411,Z1411⟩,⟨Z2169,Z5583,Z2169,Z2169⟩,⟨Z2985,(R (R Z6310 u77 77) u98 98),Z2985,Z2985⟩⟩,⟨⟨Z557,Z4692,(R (R Z7445 u77 77) u98 98),Z557⟩,⟨(R u32 Z1580 32),Z5189,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2314,Z5715,Z2314,Z2314⟩,⟨Z3179,Z6569,Z3179,Z3179⟩⟩,⟨⟨Z770,Z4864,(R Z7725 u89 89),Z770⟩,⟨Z1814,Z5304,Z1814,Z1814⟩,⟨(R u48 Z2466 48),Z5817,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3439,Z6770,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3762,(R Z7159 u116 116),(R u65 Z221 65)⟩,⟨(R Z1200 u85 85),Z5028,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2028,Z5518,Z2028,Z2028⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6145 u116 116),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z386,Z4156,Z7328,Z386⟩,⟨(R u96 Z1451 96),Z5127,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2209,Z5616,Z2209,Z2209⟩,⟨Z3030,(R Z6408 u89 89),Z3030,Z3030⟩⟩,⟨⟨Z612,Z4751,(R Z7472 u77 77),Z612⟩,⟨(R u32 Z1630 32),Z5225,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2349 48),Z5737,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3234,Z6616,Z3234,Z3234⟩⟩,⟨⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4908,(R (R Z7748 u98 98) u116 116),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨(R Z1869 u116 116),Z5352,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2484 112),Z5846,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3506,(R Z6863 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z288,Z3859,(R (R Z7192 u77 77) u98 98),Z288⟩,⟨(R u96 Z1238 96),Z5053,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),Z5536,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2838,Z6197,Z2838,Z2838⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4392,(R Z7361 u98 98),(R u9 (R u1 Z424 1) 9)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5146,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2237,Z5656,Z2237,Z2237⟩,⟨Z3054,(R (R Z6493 u89 89) u98 98),Z3054,Z3054⟩⟩,⟨⟨Z681,Z4775,(R Z7587 u89 89),Z681⟩,⟨(R u96 Z1649 96),Z5254,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),Z5760,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6656 u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z980,Z4927,Z7769,Z980⟩,⟨Z1922,Z5377,Z1922,Z1922⟩,⟨(R u113 Z2612 113),Z5870,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3566,(R Z6987 u89 89),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3654,(R Z7074 u77 77),(R u65 Z125 65)⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4979,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1976 u98 98),Z5414,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u113 Z2719 113),Z6024,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z335,Z3884,(R Z7255 u98 98),Z335⟩,⟨Z1376,Z5078,Z1376,Z1376⟩,⟨Z2145,Z5567,Z2145,Z2145⟩,⟨(R u50 Z2957 50),(R Z6272 u116 116),(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z518,Z4604,(R Z7421 u77 77),Z518⟩,⟨(R u96 Z1558 96),Z5173,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2280 112),Z5694,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3147,(R Z6544 u98 98),Z3147,Z3147⟩⟩,⟨⟨Z741,Z4822,(R (R Z7699 u89 89) u116 116),Z741⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5284,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2433 112),Z5792,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3385,Z6714,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z175,Z3713,(R (R Z7131 u98 98) u116 116),Z175⟩,⟨Z1173,Z5007,Z1173,Z1173⟩,⟨Z2016,Z5477,Z2016,Z2016⟩,⟨Z2775,Z6105,Z2775,Z2775⟩⟩,⟨⟨Z357,Z4068,(R (R Z7297 u77 77) u98 98),Z357⟩,⟨(R u32 Z1419 32),Z5111,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2183 u98 98),Z5588,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2994 u114 114),(R Z6316 u77 77),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z562 u73 73),Z4732,(R (R Z7449 u77 77) u98 98),(R Z562 u73 73)⟩,⟨(R u96 Z1600 96),Z5197,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2326,Z5721,Z2326,Z2326⟩,⟨Z3184,(R Z6580 u116 116),Z3184,Z3184⟩⟩,⟨⟨(R Z774 u77 77),Z4876,(R Z7730 u89 89),(R Z774 u77 77)⟩,⟨Z1821,Z5312,Z1821,Z1821⟩,⟨(R u112 Z2472 112),Z5827,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3455,(R (R Z6783 u77 77) u98 98),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z247,Z3821,(R Z7173 u77 77),Z247⟩,⟨(R u32 Z1209 32),Z5036,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2035 48),Z5524,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2819,Z6154,Z2819,Z2819⟩⟩,⟨⟨Z401,Z4188,(R Z7348 u89 89),Z401⟩,⟨(R u96 Z1458 96),Z5132,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2218,Z5623,Z2218,Z2218⟩,⟨Z3035,Z6417,Z3035,Z3035⟩⟩,⟨⟨Z621,Z4758,(R (R Z7476 u77 77) u116 116),Z621⟩,⟨(R u32 Z1636 32),Z5231,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2359 48),Z5742,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3249,Z6625,Z3249,Z3249⟩⟩,⟨⟨Z936,Z4912,(R Z7752 u98 98),Z936⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5360,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2512 113),Z5855,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3514,Z6885,Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3863,(R Z7200 u77 77),(R Z295 u66 66)⟩,⟨(R u96 Z1245 96),Z5058,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),Z5540,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2864,Z6208,Z2864,Z2864⟩⟩,⟨⟨(R u9 Z466 9),Z4452,Z7380,(R u9 Z466 9)⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5151,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2241,Z5660,Z2241,Z2241⟩,⟨Z3077,(R Z6501 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z697,Z4779,(R Z7594 u98 98),Z697⟩,⟨(R u96 Z1653 96),Z5259,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2401,Z5766,Z2401,Z2401⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6662 u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z988 u81 81),Z4931,Z7781,(R Z988 u81 81)⟩,⟨Z1930,Z5381,Z1930,Z1930⟩,⟨(R u113 Z2616 113),Z5887,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3579,(R Z7016 u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z3663,(R Z7096 u89 89),(R u65 Z129 65)⟩,⟨(R u82 Z1134 82),Z4985,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1991,Z5422,Z1991,Z1991⟩,⟨(R u50 Z2746 50),Z6040,(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨Z342,Z3980,(R Z7266 u116 116),Z342⟩,⟨Z1403,Z5083,Z1403,Z1403⟩,⟨Z2156,Z5571,Z2156,Z2156⟩,⟨(R u50 Z2964 50),Z6284,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨(R u9 Z525 9),Z4636,(R (R Z7437 u77 77) u89 89),(R u9 Z525 9)⟩,⟨Z1572,Z5179,Z1572,Z1572⟩,⟨(R u112 Z2287 112),Z5702,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3155,(R Z6556 u98 98),Z3155,Z3155⟩⟩,⟨⟨Z745,Z4842,(R Z7715 u89 89),Z745⟩,⟨Z1798,Z5291,Z1798,Z1798⟩,⟨(R u112 Z2437 112),Z5801,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3394,(R Z6737 u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z185,Z3724,(R Z7135 u98 98),Z185⟩,⟨Z1192,Z5016,Z1192,Z1192⟩,⟨Z2020,Z5488,Z2020,Z2020⟩,⟨(R Z2782 u114 114),Z6118,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z372,Z4100,(R Z7303 u77 77),Z372⟩,⟨(R u32 Z1430 32),Z5116,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2187 u98 98),Z5597,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2999,(R (R Z6326 u77 77) u116 116),Z2999,Z2999⟩⟩,⟨⟨Z588,Z4737,(R Z7453 u77 77),Z588⟩,⟨(R u96 Z1604 96),Z5206,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2333,Z5727,Z2333,Z2333⟩,⟨Z3201,Z6600,Z3201,Z3201⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4888,(R Z7736 u98 98),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1843,Z5332,Z1843,Z1843⟩,⟨(R u112 Z2476 112),Z5833,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3462,(R (R Z6829 u89 89) u98 98),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z267,Z3827,Z7179,Z267⟩,⟨(R u32 Z1216 32),Z5041,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2044 48),Z5528,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2827,Z6168,Z2827,Z2827⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4216,(R Z7352 u89 89),(R u9 (R u1 Z408 1) 9)⟩,⟨Z1476,Z5138,Z1476,Z1476⟩,⟨Z2227,Z5636,Z2227,Z2227⟩,⟨Z3043,(R Z6428 u116 116),Z3043,Z3043⟩⟩,⟨⟨Z634,Z4763,(R Z7483 u77 77),Z634⟩,⟨(R u32 Z1640 32),Z5241,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2363 48),Z5746,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3254,Z6636,Z3254,Z3254⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4916,(R (R Z7756 u98 98) u116 116),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1901,Z5365,Z1901,Z1901⟩,⟨(R u113 Z2518 113),Z5859,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3521,(R Z6902 u77 77),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z300,Z3872,Z7224,Z300⟩,⟨(R Z1329 u18 18),Z5062,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2083,Z5547,Z2083,Z2083⟩,⟨Z2876,Z6220,Z2876,Z2876⟩⟩,⟨⟨Z478,Z4488,(R Z7384 u116 116),Z478⟩,⟨(R u32 Z1523 32),Z5156,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2248 48),Z5668,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3101,(R (R Z6512 u89 89) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R Z718 u77 77),Z4788,Z7616,(R Z718 u77 77)⟩,⟨(R u96 Z1657 96),Z5263,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2405 48),Z5772,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3320,(R Z6672 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R Z1015 u18 18),Z4936,(R Z7803 u116 116),(R Z1015 u18 18)⟩,⟨Z1945,Z5393,Z1945,Z1945⟩,⟨(R u50 Z2640 50),Z5960,(R u50 Z2640 50),(R u50 Z2640 50)⟩,⟨Z3616,(R Z7047 u116 116),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3632,Z7059,(R u65 Z27 65)⟩,⟨(R u82 Z1027 82),Z4944,(R Z7820 u116 116),(R u82 Z1027 82)⟩,⟨Z1959,Z5401,Z1959,Z1959⟩,⟨Z2646,Z5996,Z2646,Z2646⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3877,(R Z7243 u89 89),(R (R Z321 u3 3) u5 5)⟩,⟨(R u82 Z1350 82),Z5067,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2130,Z5560,Z2130,Z2130⟩,⟨(R u113 Z2921 113),Z6244,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4556,Z7395,(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1535 32),Z5164,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2259 48),Z5681,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3109,(R Z6532 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z724,Z4798,(R (R (R Z7691 u89 89) u98 98) u116 116),Z724⟩,⟨Z1723,Z5269,Z1723,Z1723⟩,⟨(R u48 Z2410 48),Z5781,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3335,Z6688,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z159,Z3680,(R Z7101 u116 116),Z159⟩,⟨Z1141,Z4994,Z1141,Z1141⟩,⟨Z2004,Z5430,Z2004,Z2004⟩,⟨(R u50 Z2751 50),(R Z6080 u116 116),(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨Z349,Z4028,(R Z7279 u116 116),Z349⟩,⟨(R Z1408 u89 89),Z5097,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2165,Z5580,Z2165,Z2165⟩,⟨Z2979,(R (R Z6306 u77 77) u89 89),Z2979,Z2979⟩⟩,⟨⟨Z546,Z4672,(R (R Z7442 u77 77) u89 89),Z546⟩,⟨(R u32 Z1577 32),Z5185,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2311,Z5712,Z2311,Z2311⟩,⟨Z3165,(R Z6565 u98 98),Z3165,Z3165⟩⟩,⟨⟨Z767,Z4860,(R (R Z7722 u89 89) u116 116),Z767⟩,⟨Z1811,Z5301,Z1811,Z1811⟩,⟨(R u48 Z2462 48),Z5813,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3434,Z6757,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3759,Z7156,(R Z190 u66 66)⟩,⟨(R Z1197 u85 85),Z5023,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2025,Z5508,Z2025,Z2025⟩,⟨Z2796,(R Z6132 u98 98),Z2796,Z2796⟩⟩,⟨⟨Z379,Z4140,Z7323,Z379⟩,⟨(R u96 Z1445 96),Z5122,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2204,Z5611,Z2204,Z2204⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6340 u77 77),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z595,Z4745,(R (R Z7468 u77 77) u116 116),Z595⟩,⟨Z1624,Z5221,Z1624,Z1624⟩,⟨(R Z2344 u77 77),Z5732,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3211,(R Z6608 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4904,(R Z7743 u98 98),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1866 u98 98),Z5338,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2481 112),Z5841,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3501,(R Z6837 u89 89),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z282,Z3832,Z7186,Z282⟩,⟨(R u96 Z1232 96),Z5049,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),Z5533,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2835,(R Z6193 u98 98),Z2835,Z2835⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z4248,(R Z7358 u98 98),(R u9 (R u1 Z420 1) 9)⟩,⟨Z1485,Z5143,Z1485,Z1485⟩,⟨Z2233,Z5646,Z2233,Z2233⟩,⟨Z3049,Z6440,Z3049,Z3049⟩⟩,⟨⟨Z678,Z4771,(R (R Z7582 u89 89) u116 116),Z678⟩,⟨(R u96 Z1646 96),Z5251,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),Z5751,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3262,Z6648,Z3262,Z3262⟩⟩,⟨⟨Z971,Z4923,(R Z7764 u98 98),Z971⟩,⟨Z1918,Z5374,Z1918,Z1918⟩,⟨(R u50 (R u49 Z2527 49) 50),Z5867,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3536,Z6928,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3645,Z7064,(R u65 Z116 65)⟩,⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4960,(R Z7837 u116 116),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z1971 u98 98),Z5407,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2712 113),Z6016,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z329,Z3881,(R Z7247 u89 89),Z329⟩,⟨Z1360,Z5071,Z1360,Z1360⟩,⟨(R Z2135 u73 73),Z5564,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u113 Z2933 113),Z6260,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z511 u66 66),Z4588,(R Z7416 u77 77),(R Z511 u66 66)⟩,⟨(R u96 Z1549 96),Z5170,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2274 112),Z5689,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3133,(R Z6541 u98 98),Z3133,Z3133⟩⟩,⟨⟨Z738,Z4816,(R (R Z7695 u89 89) u98 98),Z738⟩,⟨Z1765,Z5273,Z1765,Z1765⟩,⟨(R u112 Z2430 112),Z5787,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3351,Z6704,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z172,Z3707,(R (R Z7122 u89 89) u116 116),Z172⟩,⟨(R u21 Z1161 21),Z5001,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2010,Z5462,Z2010,Z2010⟩,⟨Z2769,Z6098,Z2769,Z2769⟩⟩,⟨⟨Z353,Z4052,Z7292,Z353⟩,⟨(R Z1412 u89 89),Z5107,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2172,Z5584,Z2172,Z2172⟩,⟨Z2988,(R (R Z6312 u77 77) u98 98),Z2988,Z2988⟩⟩,⟨⟨(R Z559 u73 73),Z4704,(R (R Z7446 u77 77) u98 98),(R Z559 u73 73)⟩,⟨(R u32 Z1581 32),Z5191,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2315,Z5716,Z2315,Z2315⟩,⟨Z3180,Z6572,Z3180,Z3180⟩⟩,⟨⟨(R Z771 u77 77),Z4867,(R Z7726 u89 89),(R Z771 u77 77)⟩,⟨Z1815,Z5305,Z1815,Z1815⟩,⟨(R u48 Z2467 48),Z5819,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3451,Z6772,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3763,(R Z7160 u116 116),(R u65 Z227 65)⟩,⟨Z1201,Z5029,Z1201,Z1201⟩,⟨Z2029,Z5520,Z2029,Z2029⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6146 u116 116),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z391,Z4168,(R (R Z7343 u89 89) u98 98),Z391⟩,⟨(R u96 Z1452 96),Z5128,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2212,Z5618,Z2212,Z2212⟩,⟨Z3031,(R Z6409 u98 98),Z3031,Z3031⟩⟩,⟨⟨Z614,Z4752,(R Z7473 u77 77),Z614⟩,⟨(R u32 Z1631 32),Z5227,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2350 48),Z5738,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3235,Z6617,Z3235,Z3235⟩⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z4909,(R Z7749 u98 98),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1870 u98 98) u116 116),Z5353,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u112 Z2485 112),Z5848,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3508,Z6868,Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z289,Z3860,(R Z7195 u77 77),Z289⟩,⟨(R u96 Z1241 96),Z5055,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),Z5537,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2839,Z6202,Z2839,Z2839⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4396,(R Z7364 u116 116),(R u9 (R u1 Z426 1) 9)⟩,⟨(R (R Z1515 u77 77) u89 89),Z5147,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2238,Z5657,Z2238,Z2238⟩,⟨Z3066,(R (R Z6494 u89 89) u98 98),Z3066,Z3066⟩⟩,⟨⟨Z693,Z4776,(R Z7590 u98 98),Z693⟩,⟨(R u96 Z1650 96),Z5256,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),Z5761,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6657 u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z983 u81 81),Z4928,(R Z7770 u116 116),(R Z983 u81 81)⟩,⟨Z1923,Z5378,Z1923,Z1923⟩,⟨(R u113 Z2613 113),Z5871,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3569,(R Z6990 u89 89),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3656,(R Z7075 u77 77),(R u65 Z126 65)⟩,⟨Z1095,Z4981,Z1095,Z1095⟩,⟨Z1977,Z5416,Z1977,Z1977⟩,⟨(R u113 Z2724 113),Z6029,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z336,Z3885,(R Z7256 u98 98),Z336⟩,⟨Z1380,Z5080,Z1380,Z1380⟩,⟨Z2146,Z5568,Z2146,Z2146⟩,⟨Z2958,Z6274,Z2958,Z2958⟩⟩,⟨⟨Z519,Z4616,(R Z7422 u77 77),Z519⟩,⟨(R u96 Z1559 96),Z5174,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2281 112),Z5695,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3152,(R (R Z6546 u98 98) u116 116),Z3152,Z3152⟩⟩,⟨⟨Z742,Z4825,(R Z7700 u89 89),Z742⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5285,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2434 112),Z5794,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3388,Z6715,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z176,Z3715,(R Z7132 u98 98),Z176⟩,⟨Z1180,Z5013,Z1180,Z1180⟩,⟨Z2017,Z5480,Z2017,Z2017⟩,⟨Z2776,Z6108,Z2776,Z2776⟩⟩,⟨⟨Z359,Z4080,(R Z7300 u77 77),Z359⟩,⟨(R u32 Z1420 32),Z5113,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2184 u98 98),Z5589,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R Z2996 u114 114),(R Z6317 u77 77),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z564 u73 73),Z4733,(R (R Z7450 u77 77) u98 98),(R Z564 u73 73)⟩,⟨(R u96 Z1601 96),Z5201,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2327,Z5723,Z2327,Z2327⟩,⟨Z3189,Z6584,Z3189,Z3189⟩⟩,⟨⟨Z775,Z4879,(R Z7732 u89 89),Z775⟩,⟨Z1822,Z5329,Z1822,Z1822⟩,⟨(R u112 Z2473 112),Z5830,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3456,(R Z6784 u77 77),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z261,Z3823,Z7175,Z261⟩,⟨(R u32 Z1210 32),Z5037,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2038 48),Z5525,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2821,Z6156,Z2821,Z2821⟩⟩,⟨⟨Z403,Z4196,(R Z7349 u89 89),Z403⟩,⟨Z1466,Z5133,Z1466,Z1466⟩,⟨Z2219,Z5624,Z2219,Z2219⟩,⟨Z3037,Z6420,Z3037,Z3037⟩⟩,⟨⟨Z622,Z4760,(R (R Z7477 u77 77) u116 116),Z622⟩,⟨(R u32 Z1637 32),Z5235,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2360 48),Z5743,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3250,Z6628,Z3250,Z3250⟩⟩,⟨⟨Z941,Z4913,(R Z7753 u98 98),Z941⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5361,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2513 113),Z5856,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3515,Z6892,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3864,(R Z7201 u77 77),(R Z296 u66 66)⟩,⟨(R u96 Z1247 96),Z5059,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2074 112),Z5541,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2865,(R Z6210 u116 116),Z2865,Z2865⟩⟩,⟨⟨Z471,Z4464,Z7381,Z471⟩,⟨(R u32 Z1520 32),Z5152,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2242,Z5661,Z2242,Z2242⟩,⟨Z3078,(R Z6504 u89 89),Z3078,Z3078⟩⟩,⟨⟨Z714,Z4780,Z7605,Z714⟩,⟨(R u96 Z1654 96),Z5260,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2402 48),Z5767,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6664 u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z989,Z4932,(R Z7782 u116 116),Z989⟩,⟨Z1931,Z5389,Z1931,Z1931⟩,⟨(R u113 Z2617 113),Z5951,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3613,Z7037,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3665,(R Z7097 u98 98),(R u65 Z130 65)⟩,⟨Z1137,Z4986,Z1137,Z1137⟩,⟨Z1993,Z5423,Z1993,Z1993⟩,⟨(R u50 Z2747 50),(R Z6044 u77 77),(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨Z344,Z3984,(R Z7272 u116 116),Z344⟩,⟨Z1404,Z5086,Z1404,Z1404⟩,⟨Z2157,Z5573,Z2157,Z2157⟩,⟨Z2965,Z6288,Z2965,Z2965⟩⟩,⟨⟨Z531,Z4648,(R (R (R Z7438 u77 77) u89 89) u116 116),Z531⟩,⟨(R u32 Z1573 32),Z5181,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2295,Z5704,Z2295,Z2295⟩,⟨Z3156,(R Z6557 u98 98),Z3156,Z3156⟩⟩,⟨⟨Z746,Z4843,(R Z7716 u89 89),Z746⟩,⟨Z1799,Z5292,Z1799,Z1799⟩,⟨(R u48 Z2457 48),Z5805,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3395,(R Z6738 u98 98),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z186,Z3733,(R Z7139 u116 116),Z186⟩,⟨Z1193,Z5017,Z1193,Z1193⟩,⟨Z2021,Z5497,Z2021,Z2021⟩,⟨(R Z2785 u114 114),Z6120,(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z374,Z4104,(R Z7305 u77 77),Z374⟩,⟨(R u32 Z1431 32),Z5117,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2188 u98 98),Z5599,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3005,(R (R Z6328 u77 77) u116 116),Z3005,Z3005⟩⟩,⟨⟨Z590,Z4740,(R Z7454 u77 77),Z590⟩,⟨(R u96 Z1605 96),Z5208,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2335,Z5728,Z2335,Z2335⟩,⟨Z3206,Z6601,Z3206,Z3206⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4892,(R Z7737 u98 98),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1844,Z5333,Z1844,Z1844⟩,⟨(R u112 Z2477 112),Z5834,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3465,(R Z6830 u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z275,Z3828,Z7180,Z275⟩,⟨(R u32 Z1218 32),Z5042,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),Z5529,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2830,(R Z6174 u77 77),Z2830,Z2830⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4220,(R Z7353 u98 98),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1479,Z5139,Z1479,Z1479⟩,⟨Z2228,Z5637,Z2228,Z2228⟩,⟨Z3044,Z6432,Z3044,Z3044⟩⟩,⟨⟨(R u9 Z637 9),Z4767,(R Z7485 u77 77),(R u9 Z637 9)⟩,⟨(R u32 Z1642 32),Z5242,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),Z5747,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3255,Z6640,Z3255,Z3255⟩⟩,⟨⟨Z967,Z4919,(R (R Z7757 u98 98) u116 116),Z967⟩,⟨Z1906,Z5368,Z1906,Z1906⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),Z5862,(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩,⟨Z3524,Z6909,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z308,Z3873,(R (R Z7238 u89 89) u98 98),Z308⟩,⟨Z1330,Z5063,Z1330,Z1330⟩,⟨Z2084,Z5548,Z2084,Z2084⟩,⟨(R Z2887 u116 116),Z6221,(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z497,Z4508,(R Z7385 u116 116),Z497⟩,⟨(R u32 Z1531 32),Z5158,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2249 48),Z5669,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3103 u116 116),(R Z6516 u89 89),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R Z719 u77 77),Z4789,Z7617,(R Z719 u77 77)⟩,⟨(R u96 Z1658 96),Z5264,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2406 48),Z5775,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3326,Z6676,Z3326,Z3326⟩⟩,⟨⟨(R u82 Z1016 82),Z4938,(R Z7804 u116 116),(R u82 Z1016 82)⟩,⟨Z1948,Z5394,Z1948,Z1948⟩,⟨(R u50 Z2641 50),Z5962,(R u50 Z2641 50),(R u50 Z2641 50)⟩,⟨Z3617,(R Z7053 u77 77),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3633,Z7060,(R u65 Z30 65)⟩,⟨(R u82 Z1029 82),Z4946,(R Z7822 u116 116),(R u82 Z1029 82)⟩,⟨Z1960,Z5402,Z1960,Z1960⟩,⟨Z2647,(R Z6006 u116 116),Z2647,Z2647⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3878,(R Z7244 u89 89),(R (R Z323 u3 3) u5 5)⟩,⟨(R u82 Z1351 82),Z5068,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R Z2131 u73 73),Z5561,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u113 Z2924 113),(R Z6252 u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4564,(R (R Z7412 u77 77) u89 89),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1546 96),Z5166,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2261 48),Z5683,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3115,(R Z6534 u98 98),Z3115,Z3115⟩⟩,⟨⟨Z735,Z4802,(R (R Z7692 u89 89) u98 98),Z735⟩,⟨(R u50 Z1724 50),Z5270,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u48 Z2411 48),Z5782,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3337,Z6692,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z160,Z3683,Z7103,Z160⟩,⟨(R Z1145 u85 85),Z4995,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2006,Z5453,Z2006,Z2006⟩,⟨(R u50 Z2753 50),Z6084,(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨Z350,Z4032,(R Z7280 u116 116),Z350⟩,⟨(R Z1409 u89 89),Z5100,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2166,Z5581,Z2166,Z2166⟩,⟨Z2982,(R (R Z6308 u77 77) u89 89),Z2982,Z2982⟩⟩,⟨⟨Z547,Z4676,(R (R Z7443 u77 77) u89 89),Z547⟩,⟨(R u32 Z1578 32),Z5186,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2312,Z5713,Z2312,Z2312⟩,⟨Z3167,(R Z6566 u98 98),Z3167,Z3167⟩⟩,⟨⟨Z768,Z4861,(R Z7723 u89 89),Z768⟩,⟨Z1812,Z5302,Z1812,Z1812⟩,⟨(R u48 Z2464 48),Z5815,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3436,(R Z6764 u77 77),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3760,Z7157,(R Z191 u66 66)⟩,⟨(R Z1198 u85 85),Z5024,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2026,Z5510,Z2026,Z2026⟩,⟨Z2797,Z6136,Z2797,Z2797⟩⟩,⟨⟨Z380,Z4148,Z7325,Z380⟩,⟨(R u96 Z1446 96),Z5125,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2205,Z5612,Z2205,Z2205⟩,⟨Z3026,(R Z6344 u77 77),Z3026,Z3026⟩⟩,⟨⟨Z599,Z4749,(R Z7469 u77 77),Z599⟩,⟨(R u32 Z1628 32),Z5223,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2345 u77 77),Z5733,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3222,Z6609,Z3222,Z3222⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4906,(R Z7745 u98 98),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1867 u98 98) u116 116),Z5339,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u112 Z2482 112),Z5842,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3503,(R Z6840 u98 98),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z283,Z3854,Z7187,Z283⟩,⟨(R u96 Z1235 96),Z5050,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),Z5534,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2836,(R Z6195 u98 98),Z2836,Z2836⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4288,(R Z7359 u98 98),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u21 Z1486 21),Z5144,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2235,Z5649,Z2235,Z2235⟩,⟨Z3050,Z6444,Z3050,Z3050⟩⟩,⟨⟨Z679,Z4773,(R Z7584 u89 89),Z679⟩,⟨(R u96 Z1647 96),Z5252,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),Z5752,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3264,Z6649,Z3264,Z3264⟩⟩,⟨⟨Z972,Z4924,(R Z7766 u98 98),Z972⟩,⟨Z1919,Z5375,Z1919,Z1919⟩,⟨(R u50 (R u49 Z2528 49) 50),Z5868,(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3543,(R (R Z6936 u77 77) u98 98),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3649,(R (R Z7072 u77 77) u98 98),(R u65 Z117 65)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4969,(R Z7838 u116 116),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1972 u98 98),Z5411,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2713 113),Z6018,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z330,Z3882,(R Z7250 u98 98),Z330⟩,⟨Z1374,Z5072,Z1374,Z1374⟩,⟨Z2136,Z5565,Z2136,Z2136⟩,⟨(R u113 Z2936 113),Z6268,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z512,Z4596,(R (R Z7417 u77 77) u116 116),Z512⟩,⟨(R u96 Z1556 96),Z5171,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2275 112),Z5691,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3143,(R Z6542 u98 98),Z3143,Z3143⟩⟩,⟨⟨Z739,Z4818,(R (R Z7696 u89 89) u98 98),Z739⟩,⟨Z1770,Z5279,Z1770,Z1770⟩,⟨(R u112 Z2431 112),Z5788,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3352,Z6708,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z173,Z3708,(R Z7123 u89 89),Z173⟩,⟨(R u21 Z1164 21),Z5003,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2014,Z5473,Z2014,Z2014⟩,⟨Z2770,Z6100,Z2770,Z2770⟩⟩,⟨⟨Z354,Z4056,(R Z7294 u77 77),Z354⟩,⟨(R u32 Z1414 32),Z5109,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2178,Z5585,Z2178,Z2178⟩,⟨Z2991,(R Z6313 u77 77),Z2991,Z2991⟩⟩,⟨⟨(R Z560 u73 73),Z4708,(R (R (R Z7447 u77 77) u98 98) u116 116),(R Z560 u73 73)⟩,⟨(R u32 Z1582 32),Z5192,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2317,Z5718,Z2317,Z2317⟩,⟨Z3181,Z6576,Z3181,Z3181⟩⟩,⟨⟨(R Z772 u77 77),Z4871,(R Z7727 u89 89),(R Z772 u77 77)⟩,⟨Z1817,Z5306,Z1817,Z1817⟩,⟨(R u48 Z2469 48),Z5824,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3452,(R Z6773 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3764,(R Z7161 u116 116),(R u65 Z233 65)⟩,⟨(R u32 Z1203 32),Z5030,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2030,Z5521,Z2030,Z2030⟩,⟨Z2816,(R Z6148 u116 116),Z2816,Z2816⟩⟩,⟨⟨Z392,Z4172,(R Z7346 u89 89),Z392⟩,⟨(R u96 Z1456 96),Z5129,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2215,Z5619,Z2215,Z2215⟩,⟨Z3032,(R Z6412 u98 98),Z3032,Z3032⟩⟩,⟨⟨Z616,Z4754,(R (R Z7474 u77 77) u116 116),Z616⟩,⟨(R u32 Z1632 32),Z5228,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2351 48),Z5740,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3236,Z6620,Z3236,Z3236⟩⟩,⟨⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4910,(R Z7750 u98 98),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1871,Z5357,Z1871,Z1871⟩,⟨(R u112 Z2487 112),Z5849,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3510,(R Z6870 u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z293,Z3861,(R (R Z7196 u77 77) u116 116),Z293⟩,⟨(R u96 Z1242 96),Z5056,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2070 112),Z5538,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2840,Z6205,Z2840,Z2840⟩⟩,⟨⟨Z459,Z4432,Z7378,Z459⟩,⟨(R (R Z1516 u77 77) u85 85),Z5149,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2239,Z5658,Z2239,Z2239⟩,⟨Z3067,(R (R Z6496 u89 89) u98 98),Z3067,Z3067⟩⟩,⟨⟨Z694,Z4777,(R (R Z7591 u98 98) u116 116),Z694⟩,⟨(R u96 Z1651 96),Z5257,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),Z5764,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6658 u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z985 u81 81),Z4929,Z7775,(R Z985 u81 81)⟩,⟨Z1924,Z5379,Z1924,Z1924⟩,⟨(R u113 Z2614 113),Z5872,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3572,(R (R Z6995 u98 98) u116 116),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3658,(R (R Z7076 u77 77) u116 116),(R u65 Z127 65)⟩,⟨(R u21 Z1105 21),Z4982,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1989,Z5417,Z1989,Z1989⟩,⟨Z2734,Z6032,Z2734,Z2734⟩⟩,⟨⟨Z340,Z3886,Z7258,Z340⟩,⟨Z1383,Z5081,Z1383,Z1383⟩,⟨Z2154,Z5569,Z2154,Z2154⟩,⟨Z2959,Z6276,Z2959,Z2959⟩⟩,⟨⟨Z522,Z4620,(R (R (R Z7434 u77 77) u89 89) u98 98),Z522⟩,⟨(R u96 Z1560 96),Z5176,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2285 112),Z5697,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3153,(R (R Z6548 u98 98) u116 116),Z3153,Z3153⟩⟩,⟨⟨Z743,Z4828,(R (R Z7706 u89 89) u116 116),Z743⟩,⟨Z1796,Z5287,Z1796,Z1796⟩,⟨(R u112 Z2435 112),Z5797,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3392,Z6732,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z177,Z3716,(R Z7133 u98 98),Z177⟩,⟨Z1181,Z5014,Z1181,Z1181⟩,⟨Z2018,Z5484,Z2018,Z2018⟩,⟨Z2780,(R Z6109 u77 77),Z2780,Z2780⟩⟩,⟨⟨Z360,Z4088,(R (R Z7301 u77 77) u116 116),Z360⟩,⟨(R u32 Z1425 32),Z5114,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2185,Z5591,Z2185,Z2185⟩,⟨(R Z2997 u114 114),(R Z6320 u77 77),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z565,Z4734,(R (R Z7451 u77 77) u98 98),Z565⟩,⟨(R u96 Z1602 96),Z5202,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2329,Z5724,Z2329,Z2329⟩,⟨Z3190,Z6588,Z3190,Z3190⟩⟩,⟨⟨Z777,Z4885,(R Z7734 u98 98),Z777⟩,⟨Z1828,Z5330,Z1828,Z1828⟩,⟨(R u112 Z2474 112),Z5831,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3458,(R Z6786 u77 77),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z262,Z3824,(R Z7177 u89 89),Z262⟩,⟨(R u32 Z1212 32),Z5038,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2039 48),Z5526,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2822,Z6160,Z2822,Z2822⟩⟩,⟨⟨Z404,Z4200,(R Z7350 u89 89),Z404⟩,⟨Z1472,Z5136,Z1472,Z1472⟩,⟨Z2224,Z5625,Z2224,Z2224⟩,⟨Z3041,Z6424,Z3041,Z3041⟩⟩,⟨⟨Z628,Z4761,(R Z7480 u77 77),Z628⟩,⟨(R u32 Z1638 32),Z5236,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2361 48),Z5744,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3251,(R Z6632 u116 116),Z3251,Z3251⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4914,(R (R Z7754 u98 98) u116 116),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5362,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2515 113),Z5857,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3517,Z6893,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3866,(R Z7217 u98 98),(R Z298 u66 66)⟩,⟨Z1255,Z5060,Z1255,Z1255⟩,⟨(R u112 Z2076 112),Z5543,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2866,(R Z6212 u116 116),Z2866,Z2866⟩⟩,⟨⟨Z472,Z4468,Z7382,Z472⟩,⟨(R u32 Z1521 32),Z5153,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2243 48),Z5662,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3081,(R Z6508 u89 89),Z3081,Z3081⟩⟩,⟨⟨Z715,Z4782,Z7611,Z715⟩,⟨(R u96 Z1655 96),Z5261,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2403 48),Z5768,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6668 u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z999,Z4934,(R Z7783 u116 116),Z999⟩,⟨Z1934,Z5390,Z1934,Z1934⟩,⟨(R Z2626 u116 116),Z5956,(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3614,(R Z7043 u98 98),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨Z139,Z3668,Z7098,Z139⟩,⟨(R u82 Z1138 82),Z4989,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1996,Z5426,Z1996,Z1996⟩,⟨Z2748,Z6052,Z2748,Z2748⟩⟩,⟨⟨Z346,Z4008,Z7273,Z346⟩,⟨Z1405,Z5087,Z1405,Z1405⟩,⟨Z2158,Z5574,Z2158,Z2158⟩,⟨Z2973,Z6290,Z2973,Z2973⟩⟩,⟨⟨Z543,Z4652,(R (R Z7439 u77 77) u89 89),Z543⟩,⟨(R u32 Z1574 32),Z5182,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2305,Z5706,Z2305,Z2305⟩,⟨Z3157,(R Z6558 u98 98),Z3157,Z3157⟩⟩,⟨⟨Z747,Z4848,(R (R Z7718 u89 89) u116 116),Z747⟩,⟨Z1800,Z5293,Z1800,Z1800⟩,⟨(R u48 Z2458 48),Z5807,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3397,(R Z6742 u116 116),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z187,Z3741,(R Z7146 u116 116),Z187⟩,⟨Z1194,Z5019,Z1194,Z1194⟩,⟨Z2022,Z5501,Z2022,Z2022⟩,⟨(R Z2786 u114 114),(R Z6128 u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z375,Z4116,(R Z7306 u77 77),Z375⟩,⟨(R u32 Z1432 32),Z5118,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2189,Z5602,Z2189,Z2189⟩,⟨Z3006,(R Z6330 u77 77),Z3006,Z3006⟩⟩,⟨⟨Z591,Z4741,(R (R Z7455 u77 77) u116 116),Z591⟩,⟨(R u96 Z1606 96),Z5211,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2338,Z5729,Z2338,Z2338⟩,⟨Z3207,Z6602,Z3207,Z3207⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4899,(R Z7738 u98 98),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1851,Z5334,Z1851,Z1851⟩,⟨(R u112 Z2478 112),Z5837,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3467,(R Z6832 u89 89),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z276,Z3829,Z7181,Z276⟩,⟨(R u32 Z1219 32),Z5043,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),Z5530,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2831,Z6182,Z2831,Z2831⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4228,(R Z7355 u98 98),(R u9 (R u1 Z414 1) 9)⟩,⟨Z1482,Z5140,Z1482,Z1482⟩,⟨Z2229,Z5638,Z2229,Z2229⟩,⟨Z3046,Z6433,Z3046,Z3046⟩⟩,⟨⟨Z671,Z4768,(R Z7487 u77 77),Z671⟩,⟨(R u96 Z1643 96),Z5247,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),Z5748,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3258,Z6641,Z3258,Z3258⟩⟩,⟨⟨Z968,Z4920,(R (R Z7758 u98 98) u116 116),Z968⟩,⟨Z1907,Z5369,Z1907,Z1907⟩,⟨(R u50 (R u49 Z2523 49) 50),Z5864,(R u50 (R u49 Z2523 49) 50),(R u50 (R u49 Z2523 49) 50)⟩,⟨Z3525,Z6916,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z309,Z3874,(R Z7239 u89 89),Z309⟩,⟨(R Z1333 u18 18),Z5064,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2110,Z5550,Z2110,Z2110⟩,⟨Z2890,Z6224,Z2890,Z2890⟩⟩,⟨⟨Z498,Z4512,(R Z7386 u116 116),Z498⟩,⟨(R u32 Z1532 32),Z5159,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2253 48),Z5671,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3104 u116 116),(R Z6520 u89 89),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z720 u77 77),Z4791,(R (R Z7688 u89 89) u98 98),(R Z720 u77 77)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5265,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2407 48),Z5776,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3328,Z6680,Z3328,Z3328⟩⟩,⟨⟨(R u82 Z1017 82),Z4940,(R Z7805 u116 116),(R u82 Z1017 82)⟩,⟨Z1953,Z5395,Z1953,Z1953⟩,⟨(R u50 Z2642 50),(R Z5990 u98 98),(R u50 Z2642 50),(R u50 Z2642 50)⟩,⟨Z3618,Z7055,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),Z3635,(R Z7062 u116 116),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨(R Z1040 u116 116),Z4950,Z7832,(R Z1040 u116 116)⟩,⟨Z1966,Z5404,Z1966,Z1966⟩,⟨Z2648,(R Z6008 u116 116),Z2648,Z2648⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3879,(R Z7245 u89 89),(R (R Z326 u3 3) u5 5)⟩,⟨(R u82 Z1353 82),Z5069,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R Z2133 u73 73),Z5562,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u113 Z2927 113),(R Z6254 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4568,(R (R Z7413 u77 77) u98 98),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1547 96),Z5167,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2269 112),Z5686,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3121,(R Z6536 u98 98),Z3121,Z3121⟩⟩,⟨⟨Z736,Z4812,(R (R Z7693 u89 89) u98 98),Z736⟩,⟨(R u50 Z1729 50),Z5271,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u112 Z2428 112),Z5784,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3339,Z6696,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z161,Z3684,(R (R Z7118 u89 89) u98 98),Z161⟩,⟨Z1148,Z4998,Z1148,Z1148⟩,⟨Z2007,Z5455,Z2007,Z2007⟩,⟨Z2754,Z6088,Z2754,Z2754⟩⟩,⟨⟨Z351,Z4044,(R Z7281 u116 116),Z351⟩,⟨(R Z1410 u89 89),Z5101,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2168,Z5582,Z2168,Z2168⟩,⟨Z2984,(R (R Z6309 u77 77) u98 98),Z2984,Z2984⟩⟩,⟨⟨Z548,Z4688,(R (R Z7444 u77 77) u98 98),Z548⟩,⟨(R u32 Z1579 32),Z5188,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2313,Z5714,Z2313,Z2313⟩,⟨Z3175,(R Z6568 u98 98),Z3175,Z3175⟩⟩,⟨⟨Z769,Z4862,(R Z7724 u89 89),Z769⟩,⟨Z1813,Z5303,Z1813,Z1813⟩,⟨(R u48 Z2465 48),Z5816,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3437,(R Z6769 u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3761,(R Z7158 u116 116),(R Z193 u66 66)⟩,⟨Z1199,Z5027,Z1199,Z1199⟩,⟨Z2027,Z5517,Z2027,Z2027⟩,⟨Z2807,Z6140,Z2807,Z2807⟩⟩,⟨⟨Z385,Z4152,(R Z7326 u116 116),Z385⟩,⟨(R u96 Z1450 96),Z5126,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2208,Z5615,Z2208,Z2208⟩,⟨Z3029,(R Z6348 u77 77),Z3029,Z3029⟩⟩,⟨⟨Z605,Z4750,(R Z7471 u77 77),Z605⟩,⟨(R u32 Z1629 32),Z5224,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2348,Z5736,Z2348,Z2348⟩,⟨Z3233,Z6612,Z3233,Z3233⟩⟩,⟨⟨(R u82 Z920 82),Z4907,(R Z7747 u98 98),(R u82 Z920 82)⟩,⟨(R (R Z1868 u98 98) u116 116),Z5342,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u112 Z2483 112),Z5845,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3505,(R Z6850 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z287,Z3855,(R (R Z7191 u77 77) u89 89),Z287⟩,⟨(R u96 Z1236 96),Z5052,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2064 112),Z5535,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2837,(R Z6196 u98 98),Z2837,Z2837⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4388,(R Z7360 u98 98),(R u9 (R u1 Z423 1) 9)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5145,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2236,Z5652,Z2236,Z2236⟩,⟨Z3051,Z6448,Z3051,Z3051⟩⟩,⟨⟨Z680,Z4774,(R Z7586 u89 89),Z680⟩,⟨(R u96 Z1648 96),Z5253,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),Z5759,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6652,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z979,Z4926,(R Z7767 u98 98),Z979⟩,⟨Z1920,Z5376,Z1920,Z1920⟩,⟨(R u50 (R u49 Z2530 49) 50),Z5869,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3564,(R (R Z6986 u89 89) u116 116),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3651,(R Z7073 u77 77),(R u65 Z118 65)⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4971,(R Z7840 u116 116),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1974,Z5413,Z1974,Z1974⟩,⟨(R u113 Z2718 113),Z6020,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z334,Z3883,(R (R Z7251 u98 98) u116 116),Z334⟩,⟨Z1375,Z5074,Z1375,Z1375⟩,⟨Z2144,Z5566,Z2144,Z2144⟩,⟨Z2946,(R Z6270 u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u9 Z513 9),Z4600,(R Z7419 u77 77),(R u9 Z513 9)⟩,⟨(R u96 Z1557 96),Z5172,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2279 112),Z5692,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3145,(R Z6543 u98 98),Z3145,Z3145⟩⟩,⟨⟨Z740,Z4819,(R Z7698 u89 89),Z740⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5280,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2432 112),Z5791,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3384,Z6712,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z174,Z3710,(R Z7130 u98 98),Z174⟩,⟨Z1167,Z5005,Z1167,Z1167⟩,⟨Z2015,Z5476,Z2015,Z2015⟩,⟨Z2774,Z6102,Z2774,Z2774⟩⟩,⟨⟨Z356,Z4064,(R (R Z7296 u77 77) u89 89),Z356⟩,⟨(R u32 Z1418 32),Z5110,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2181,Z5586,Z2181,Z2181⟩,⟨(R Z2993 u114 114),(R Z6314 u77 77),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z561 u73 73),Z4720,(R (R Z7448 u77 77) u98 98),(R Z561 u73 73)⟩,⟨(R u96 Z1599 96),Z5196,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2318,Z5720,Z2318,Z2318⟩,⟨Z3182,(R Z6578 u116 116),Z3182,Z3182⟩⟩,⟨⟨(R Z773 u77 77),Z4875,(R Z7728 u89 89),(R Z773 u77 77)⟩,⟨Z1818,Z5309,Z1818,Z1818⟩,⟨(R u48 Z2471 48),Z5825,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3454,Z6777,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3820,(R Z7162 u116 116),(R (R Z244 u77 77) u85 85)⟩,⟨(R u32 Z1206 32),Z5032,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2032 48),Z5522,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2818,Z6152,Z2818,Z2818⟩⟩,⟨⟨Z400,Z4184,(R (R Z7347 u89 89) u116 116),Z400⟩,⟨(R u96 Z1457 96),Z5131,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2217,Z5620,Z2217,Z2217⟩,⟨Z3033,Z6416,Z3033,Z3033⟩⟩,⟨⟨Z617,Z4757,(R (R Z7475 u77 77) u116 116),Z617⟩,⟨(R u32 Z1634 32),Z5230,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2352 48),Z5741,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3248,Z6624,Z3248,Z3248⟩⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4911,(R Z7751 u98 98),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1873,Z5359,Z1873,Z1873⟩,⟨(R u113 Z2511 113),Z5852,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3512,Z6884,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3862,(R Z7198 u77 77),(R Z294 u66 66)⟩,⟨(R u96 Z1244 96),Z5057,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2071 112),Z5539,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2841,Z6206,Z2841,Z2841⟩⟩,⟨⟨(R u9 Z463 9),Z4436,Z7379,(R u9 Z463 9)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5150,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2240,Z5659,Z2240,Z2240⟩,⟨Z3075,(R Z6500 u89 89),Z3075,Z3075⟩⟩,⟨⟨Z695,Z4778,(R Z7593 u98 98),Z695⟩,⟨(R u96 Z1652 96),Z5258,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),Z5765,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6660 u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z986 u81 81),Z4930,(R Z7776 u116 116),(R Z986 u81 81)⟩,⟨Z1929,Z5380,Z1929,Z1929⟩,⟨(R u113 Z2615 113),Z5883,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3575,(R Z6996 u98 98),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z3660,(R Z7078 u77 77),(R u65 Z128 65)⟩,⟨(R Z1121 u18 18),Z4984,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1990,Z5420,Z1990,Z1990⟩,⟨(R u50 Z2745 50),Z6034,(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z341,Z3976,(R Z7259 u116 116),Z341⟩,⟨Z1394,Z5082,Z1394,Z1394⟩,⟨Z2155,Z5570,Z2155,Z2155⟩,⟨Z2962,Z6280,Z2962,Z2962⟩⟩,⟨⟨(R u9 Z524 9),Z4632,(R (R Z7435 u77 77) u89 89),(R u9 Z524 9)⟩,⟨(R u96 Z1561 96),Z5177,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2286 112),Z5700,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3154,(R Z6552 u98 98),Z3154,Z3154⟩⟩,⟨⟨Z744,Z4837,(R (R Z7712 u89 89) u116 116),Z744⟩,⟨Z1797,Z5288,Z1797,Z1797⟩,⟨(R u112 Z2436 112),Z5800,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3393,(R Z6733 u77 77),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z184,Z3719,(R Z7134 u98 98),Z184⟩,⟨Z1191,Z5015,Z1191,Z1191⟩,⟨Z2019,Z5487,Z2019,Z2019⟩,⟨(R Z2781 u114 114),(R Z6112 u77 77),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z366,Z4092,(R Z7302 u77 77),Z366⟩,⟨(R u32 Z1426 32),Z5115,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2186 u98 98),Z5592,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z2998 u114 114),(R Z6324 u77 77),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z567,Z4736,(R (R Z7452 u77 77) u98 98),Z567⟩,⟨(R u96 Z1603 96),Z5203,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2332,Z5725,Z2332,Z2332⟩,⟨Z3191,Z6596,Z3191,Z3191⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4887,(R (R Z7735 u98 98) u116 116),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1834,Z5331,Z1834,Z1834⟩,⟨(R u112 Z2475 112),Z5832,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3460,(R (R Z6787 u77 77) u116 116),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z263,Z3825,(R Z7178 u98 98),Z263⟩,⟨(R u32 Z1215 32),Z5040,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2041 48),Z5527,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2823,Z6164,Z2823,Z2823⟩⟩,⟨⟨Z405,Z4212,(R Z7351 u89 89),Z405⟩,⟨(R u21 Z1474 21),Z5137,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2226,Z5632,Z2226,Z2226⟩,⟨Z3042,(R Z6425 u116 116),Z3042,Z3042⟩⟩,⟨⟨(R u9 Z631 9),Z4762,(R Z7482 u77 77),(R u9 Z631 9)⟩,⟨(R u32 Z1639 32),Z5238,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2362 48),Z5745,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3252,Z6633,Z3252,Z3252⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4915,(R (R Z7755 u98 98) u116 116),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1899,Z5363,Z1899,Z1899⟩,⟨(R u113 Z2516 113),Z5858,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3519,Z6897,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3868,Z7220,(R Z299 u66 66)⟩,⟨Z1307,Z5061,Z1307,Z1307⟩,⟨Z2079,Z5544,Z2079,Z2079⟩,⟨Z2870,Z6214,Z2870,Z2870⟩⟩,⟨⟨Z475,Z4480,(R Z7383 u116 116),Z475⟩,⟨(R u32 Z1522 32),Z5155,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2247 48),Z5666,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3100 u116 116),(R (R Z6510 u89 89) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z716,Z4785,Z7615,Z716⟩,⟨(R u96 Z1656 96),Z5262,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2404 48),Z5770,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3318,(R Z6670 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z1014,Z4935,(R Z7784 u116 116),Z1014⟩,⟨Z1937,Z5391,Z1937,Z1937⟩,⟨(R u50 Z2639 50),Z5958,(R u50 Z2639 50),(R u50 Z2639 50)⟩,⟨Z3615,Z7045,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3670,Z7099,Z141⟩,⟨(R u82 Z1139 82),Z4990,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2001,Z5427,Z2001,Z2001⟩,⟨Z2749,Z6068,Z2749,Z2749⟩⟩,⟨⟨Z347,Z4012,Z7276,Z347⟩,⟨Z1406,Z5091,Z1406,Z1406⟩,⟨Z2159,Z5576,Z2159,Z2159⟩,⟨Z2975,Z6292,Z2975,Z2975⟩⟩,⟨⟨Z544,Z4656,(R (R Z7440 u77 77) u89 89),Z544⟩,⟨(R u32 Z1575 32),Z5183,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2308,Z5707,Z2308,Z2308⟩,⟨Z3158,(R Z6560 u98 98),Z3158,Z3158⟩⟩,⟨⟨Z748,Z4850,(R (R Z7719 u89 89) u116 116),Z748⟩,⟨Z1808,Z5296,Z1808,Z1808⟩,⟨(R u48 Z2460 48),Z5809,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3399,Z6744,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3756,(R Z7152 u116 116),(R Z188 u66 66)⟩,⟨(R Z1195 u85 85),Z5020,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2023,Z5502,Z2023,Z2023⟩,⟨Z2787,(R Z6129 u98 98),Z2787,Z2787⟩⟩,⟨⟨Z377,Z4120,(R Z7321 u89 89),Z377⟩,⟨(R u96 Z1440 96),Z5120,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2201,Z5603,Z2201,Z2201⟩,⟨Z3009,(R Z6332 u77 77),Z3009,Z3009⟩⟩,⟨⟨Z593,Z4743,(R Z7460 u77 77),Z593⟩,⟨(R u96 Z1607 96),Z5213,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2342,Z5730,Z2342,Z2342⟩,⟨Z3208,Z6604,Z3208,Z3208⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4900,(R Z7741 u98 98),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1853,Z5336,Z1853,Z1853⟩,⟨(R u112 Z2479 112),Z5838,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3498,(R (R Z6833 u89 89) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z277,Z3830,(R Z7182 u116 116),Z277⟩,⟨(R u32 Z1221 32),Z5045,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),Z5531,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2832,Z6184,Z2832,Z2832⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4232,(R (R Z7356 u98 98) u116 116),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u21 Z1483 21),Z5141,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2230,Z5641,Z2230,Z2230⟩,⟨Z3047,Z6436,Z3047,Z3047⟩⟩,⟨⟨Z676,Z4769,(R (R Z7578 u89 89) u98 98),Z676⟩,⟨(R u96 Z1644 96),Z5248,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),Z5749,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3260,Z6642,Z3260,Z3260⟩⟩,⟨⟨Z969,Z4921,(R Z7760 u98 98),Z969⟩,⟨Z1911,Z5370,Z1911,Z1911⟩,⟨(R u50 (R u49 Z2524 49) 50),Z5865,(R u50 (R u49 Z2524 49) 50),(R u50 (R u49 Z2524 49) 50)⟩,⟨Z3528,Z6919,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z310,Z3875,(R Z7241 u89 89),Z310⟩,⟨(R u82 Z1347 82),Z5065,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2112,Z5557,Z2112,Z2112⟩,⟨(R Z2891 u116 116),Z6228,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨Z501,Z4520,(R Z7387 u116 116),Z501⟩,⟨(R u32 Z1533 32),Z5160,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2254 48),Z5678,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3105,(R Z6524 u89 89),Z3105,Z3105⟩⟩,⟨⟨(R Z721 u77 77),Z4793,(R (R Z7689 u89 89) u98 98),(R Z721 u77 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5266,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2408 48),Z5777,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3331,Z6684,Z3331,Z3331⟩⟩,⟨⟨(R u82 Z1018 82),Z4941,(R Z7818 u116 116),(R u82 Z1018 82)⟩,⟨Z1954,Z5396,Z1954,Z1954⟩,⟨(R u50 Z2643 50),(R Z5992 u98 98),(R u50 Z2643 50),(R u50 Z2643 50)⟩,⟨Z3619,(R Z7057 u89 89),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30143 ok30143)
