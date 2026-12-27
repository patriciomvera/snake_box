import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s32816 : Store4 := (node (node (node (node (node (node (lf 1597575) (lf 3195205) (lf 1597575) (lf 1597575)) (node (lf 8707709976289488437388) (lf 725164211529007112) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912858267791) (lf 9076707888363561631756) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846250187) (lf 129753513033766) (lf 16846250187) (lf 16846250187))) (node (node (lf 1187857) (lf 3309943) (lf 1187857) (lf 1187857)) (node (lf 12416639157) (lf 17248583748) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771141) (lf 8707745986390446866446) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528305913909) (lf 111063828348996) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 6107160603) (lf 9371873810140984098832) (lf 6107160603) (lf 6107160603)) (node (lf 2105535) (lf 8707556831907562078216) (lf 2105535) (lf 2105535)) (node (lf 138003407855819) (lf 1044919782925025306) (lf 138003407855819) (lf 138003407855819)) (node (lf 69827243499579) (lf 9076861044835752968266) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 161631833489447) (lf 8043618178033072422952) (lf 161631833489447) (lf 161631833489447)) (node (lf 128107668906181) (lf 9003074032256896827400) (lf 128107668906181) (lf 128107668906181)) (node (lf 1712289) (lf 107763145932836) (lf 1712289) (lf 1712289)) (lf 3178761))) (node (node (node (lf 40134926082057) (lf 3244363) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879702697) (lf 882794047046451212) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 135249326424076) (lf 5436448785) (lf 5436448785)) (node (lf 13429788191944845393964) (lf 1126007667169984562) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 7674638256168252833928) (lf 3539325) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16845873339) (lf 1107996566926999585) (lf 16845873339) (lf 16845873339)) (node (lf 135804653068499) (lf 9224281842053018107918) (lf 135804653068499) (lf 135804653068499)) (node (lf 9298276040563618382004) (lf 9076861041537218084932) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10478164998020239958028) (lf 8043537106642709839900) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1613893) (lf 7453232278088559411208) (lf 1613893) (lf 1613893)) (node (lf 6241755165) (lf 7748524308352129875994) (lf 6241755165) (lf 6241755165)) (node (lf 2072701) (lf 134154512400466) (lf 2072701) (lf 2072701))) (node (node (lf 26940786647049) (lf 7600959373956556062766) (lf 26940786647049) (lf 26940786647049)) (node (lf 1486246156383649867) (lf 7305604284502109274124) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 16443580645) (lf 9076707901557701165092) (lf 16443580645) (lf 16443580645)) (lf 3522833))) (node (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (node (lf 11289920815357227335731) (lf 891801247240732698) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 63227757764691) (lf 7231862345302922264590) (lf 63227757764691) (lf 63227757764691)) (node (lf 13577380161132188794928) (lf 1044950569250865202) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 14429708441) (lf 963877534184423468) (lf 14429708441) (lf 14429708441)) (node (lf 12685058221) (lf 17248993398) (lf 12685058221) (lf 12685058221)) (node (lf 8120901705) (lf 134149948997646) (lf 8120901705) (lf 8120901705)) (node (lf 140204444672183) (lf 8707809067571555745862) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 122606218076303) (lf 8043564129339985739806) (lf 122606218076303) (lf 122606218076303)) (node (lf 1468220762757857351) (lf 7748515291257270468616) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376054815) (lf 9076743924857162055706) (lf 6376054815) (lf 6376054815)) (lf 9445872510601273245884)) (node (node (lf 128105521160329) (lf 9298077847537477845046) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551710733) (lf 7748380185467472363532) (lf 59928551710733) (lf 59928551710733)) (node (lf 1108013067185733798) (lf 882796790993535014) (lf 1108013067185733798) (lf 1108013067185733798)) (lf 3227941))) (node (node (node (lf 43432789811215) (lf 3342697) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633258023) (lf 909818394999078950) (lf 65424633258023) (lf 65424633258023)) (node (lf 1744981) (lf 91268994875406) (lf 1744981) (lf 1744981)) (node (lf 7986896979) (lf 16509747250) (lf 7986896979) (lf 7986896979))) (node (node (lf 1253513) (lf 6198817656675055681552) (lf 1253513) (lf 1253513)) (node (lf 12819325087) (lf 639585917232857096) (lf 12819325087) (lf 12819325087)) (node (lf 50033349713947) (lf 9076536759274302636058) (lf 50033349713947) (lf 50033349713947)) (node (lf 136905775554777) (lf 9076897071433748742214) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1315079681447624741) (lf 8855419026968287068190) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57729259987013) (lf 8707773004689676255240) (lf 57729259987013) (lf 57729259987013)) (node (lf 729169) (lf 9224480007033692536858) (lf 729169) (lf 729169)) (lf 1056889)) (node (node (lf 59927477723173) (lf 8043699252721969889338) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306960629957) (lf 8707745985290935238668) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905372803241) (lf 9002902911963730853926) (lf 136905372803241) (lf 136905372803241)) (lf 3277107)))) (node (node (node (node (lf 11208302727) (lf 3342661) (lf 11208302727) (lf 11208302727)) (node (lf 12819226791) (lf 74775448141832) (lf 12819226791) (lf 12819226791)) (node (lf 122609439662223) (lf 115458116829196) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727060930667) (lf 135251071254566) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 82209907429036952849072136) (lf 3473785) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622761) (lf 945864782056669254) (lf 12416622761) (lf 12416622761)) (node (lf 14832804037) (lf 9224254820455253835790) (lf 14832804037) (lf 14832804037)) (node (lf 13724918087124272185396) (lf 8560235113882099269700) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 120407194837147) (lf 8043492068447412797464) (lf 120407194837147) (lf 120407194837147)) (node (lf 2105533) (lf 9224065665972369047560) (lf 2105533) (lf 2105533)) (node (lf 9224371956933029675210) (lf 1107970178647736346) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204713140459) (lf 137452510462026) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 127005338427527) (lf 9150485872852442087464) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107668906121) (lf 137448081276936) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892581) (lf 7748524313849688014884) (lf 1892581) (lf 1892581)) (lf 3178765))) (node (node (node (lf 92918464454791) (lf 3277139) (lf 92918464454791) (lf 92918464454791)) (node (lf 11879686289) (lf 738678859104550926) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 9224479999337111142412) (lf 14027448521) (lf 14027448521)) (node (lf 139104396091597) (lf 1062958370958917682) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 150638596341786) (lf 3539327) (lf 150638596341786) (lf 150638596341786)) (node (lf 1126004373065261210) (lf 1157554860700041298) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16577650899) (lf 9002956941965119864846) (lf 16577650899) (lf 16577650899)) (node (lf 2023543) (lf 137452107808836) (lf 2023543) (lf 2023543))) (node (node (lf 14832345229) (lf 9297996768450533867548) (lf 14832345229) (lf 14832345229)) (node (lf 178125984563269) (lf 882780298319118344) (lf 178125984563269) (lf 178125984563269)) (node (lf 16980353243) (lf 9002902905366661087258) (lf 16980353243) (lf 16980353243)) (node (lf 68727329366077) (lf 9224471030620763357266) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 101716168335525) (lf 9150512897748741242926) (lf 101716168335525) (lf 101716168335525)) (node (lf 129207314800843) (lf 9002704739286475030540) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906676933) (lf 115459727441956) (lf 15906676933) (lf 15906676933)) (lf 3424537))) (node (node (node (lf 1207006484530069517) (lf 3490145) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 64324987412517) (lf 1062934183112704026) (lf 64324987412517) (lf 64324987412517)) (node (lf 6107619411) (lf 8560027918612425900046) (lf 6107619411) (lf 6107619411)) (node (lf 132507057856689) (lf 1108000964973576242) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14429708423) (lf 918841538581725238) (lf 14429708423) (lf 14429708423)) (node (lf 16980091053) (lf 1126035157578367094) (lf 16980091053) (lf 16980091053)) (node (lf 14564384969) (lf 9224470993237368012814) (lf 14564384969) (lf 14564384969)) (node (lf 9372063017957968363734) (lf 9224317901636362715206) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8191210140627843104910) (lf 9371765731446508404766) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 113812943986823) (lf 9076680864566774104072) (lf 113812943986823) (lf 113812943986823)) (node (lf 14967070927) (lf 9003056027753991962650) (lf 14967070927) (lf 14967070927)) (lf 14093889002893308837950)) (node (node (lf 8560118005452542083208) (lf 9371873831031705026614) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912724082885) (lf 909804095509250060) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129453998121) (lf 1062940778772709414) (lf 62129453998121) (lf 62129453998121)) (lf 3162407))) (node (node (node (lf 1216014783430656015) (lf 3408241) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12819292327) (lf 107762944606258) (lf 12819292327) (lf 12819292327)) (node (lf 12544200349672429731908) (lf 891790796242960398) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 7718199347) (lf 1126035154961088562) (lf 7718199347) (lf 7718199347))) (node (node (lf 14563877001) (lf 6641584550441164013584) (lf 14563877001) (lf 14563877001)) (node (lf 17114325175) (lf 8707502788712033533960) (lf 17114325175) (lf 17114325175)) (node (lf 121510733439179) (lf 7305658335394219212826) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905641238745) (lf 8707809069770579001418) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 99517413531813) (lf 7379472340983537303592) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259986953) (lf 9224281838754483224584) (lf 57729259986953) (lf 57729259986953)) (node (lf 1827033) (lf 7453232293481722200100) (lf 1827033) (lf 1827033)) (lf 2105593)) (node (node (lf 11879686309) (lf 9298140900131284402234) (lf 11879686309) (lf 11879686309)) (node (lf 8707854109071898132676) (lf 7748524300655548481548) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052579048063144) (lf 111061815083046) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3473717)))) (node (node (node (node (lf 13355835527) (lf 3260743) (lf 13355835527) (lf 13355835527)) (node (lf 1450033) (lf 945844441561317384) (lf 1450033) (lf 1450033)) (node (lf 999913480378728590) (lf 127552744914956) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 59930564993069) (lf 891820483057057842) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 114908697059469) (lf 3244411) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622825) (lf 17248600134) (lf 16711622825) (lf 16711622825)) (node (lf 65426781003847) (lf 8707754993589701623822) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641205973) (lf 9076743947946906239044) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 119857371906203) (lf 9371765728147973521432) (lf 119857371906203) (lf 119857371906203)) (node (lf 1450145) (lf 7453223270889304653832) (lf 1450145) (lf 1450145)) (node (lf 9224362949183415074970) (lf 7748515301152875118618) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140204578791643) (lf 8707908153360427843666) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 1035927981531652230) (lf 8043744278822639026216) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8560262138234951729288) (lf 639588116256112652) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925351) (lf 9002902910864219226148) (lf 1925351) (lf 1925351)) (lf 3211535))) (node (node (node (lf 110511187435657) (lf 3424597) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686353) (lf 1044923633766301710) (lf 16174686353) (lf 16174686353)) (node (lf 16174948557) (lf 7231817309306648477710) (lf 16174948557) (lf 16174948557)) (node (lf 139104127393965) (lf 1126008766681628722) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14295670941) (lf 900827138327379996) (lf 14295670941) (lf 14295670941)) (node (lf 8389107765) (lf 1098993766457311314) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061571270) (lf 127552879132686) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 65428660084791) (lf 7748542346939895201862) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 52228882915343) (lf 9150566931048665137180) (lf 52228882915343) (lf 52228882915343)) (node (lf 125907840344261) (lf 1044909887320375304) (lf 125907840344261) (lf 125907840344261)) (node (lf 14832803997) (lf 8560199061995336056858) (lf 14832803997) (lf 14832803997)) (node (lf 139105067245805) (lf 137454523727976) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 101716168335497) (lf 8043618184630142189620) (lf 101716168335497) (lf 101716168335497)) (node (lf 1053962173398212802) (lf 7453223273088327909388) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15369543845) (lf 9224416962136467374116) (lf 15369543845) (lf 15369543845)) (lf 3391773))) (node (node (node (lf 112711552966797) (lf 3195235) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025317) (lf 1107974029354909722) (lf 134702591025317) (lf 134702591025317)) (node (lf 120410953392339) (lf 9076536752677232869390) (lf 120410953392339) (lf 120410953392339)) (node (lf 1153054011328954544) (lf 1099005860212703282) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 117659959279768) (lf 981891933633462330) (lf 117659959279768) (lf 117659959279768)) (node (lf 8523341883) (lf 7231754255613330292744) (lf 8523341883) (lf 8523341883)) (node (lf 16711885013) (lf 7231862351899992031258) (lf 16711885013) (lf 16711885013)) (node (lf 9372063017957162926262) (lf 9076843028238220197958) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 270361) (lf 9371783745845017919518) (lf 270361) (lf 270361)) (node (lf 8486466157489772093634) (lf 8560181037701221892104) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 17114587351) (lf 9003074042152501477402) (lf 17114587351) (lf 17114587351)) (lf 1153061709118619870)) (node (node (lf 15772115117) (lf 9371927874227233570870) (lf 15772115117) (lf 15772115117)) (node (lf 130305886871749) (lf 9395650572) (lf 130305886871749) (lf 130305886871749)) (node (lf 1621361843598065704) (lf 7748515307749944885286) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3309863))) (node (node (node (lf 96217938927759) (lf 3506545) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655861) (lf 2105394) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771155) (lf 1062927584633176078) (lf 134704738771155) (lf 134704738771155)) (node (lf 16846348531) (lf 8707755023276515573828) (lf 16846348531) (lf 16846348531))) (node (node (lf 1269787) (lf 9297978747454954586128) (lf 1269787) (lf 1269787)) (node (lf 9371806279240076607646) (lf 6051225685288554807304) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 121510733373595) (lf 91269800181786) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445854497302006923448) (lf 9224317903835385970762) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1026919682631073957) (lf 9150368779262130241576) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 114912455614661) (lf 9002956938666584981512) (lf 114912455614661) (lf 114912455614661)) (node (lf 1810649) (lf 945846087204618276) (lf 1810649) (lf 1810649)) (lf 3252619)) (node (node (lf 11611185293) (lf 9298276015816687157320) (lf 11611185293) (lf 11611185293)) (node (lf 8707854107422429315212) (lf 9002902897670079692812) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052578913616040) (lf 8560235097389424853030) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3375425)))) (node (node (node (node (lf 1122313) (lf 3457353) (lf 1122313) (lf 1122313)) (node (lf 3288670225) (lf 10805641224) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 9003074034455920082956) (lf 5436465225) (lf 5436465225)) (node (lf 68726792233005) (lf 1062957271447273522) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114910844559497) (lf 3416479) (lf 114910844559497) (lf 114910844559497)) (node (lf 67624193450035) (lf 1044946172882255946) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564384979) (lf 7748542316153569624078) (lf 14564384979) (lf 14564384979)) (node (lf 139104664330421) (lf 9076843027138708570180) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1286173) (lf 6862900449926877265948) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 90169080578056) (lf 1614019) (lf 1614019)) (node (lf 6241869901) (lf 9002893898167406329882) (lf 6241869901) (lf 6241869901)) (node (lf 9372081034555501002938) (lf 9224416987425234813010) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 22542605918217) (lf 8043618180232095678508) (lf 22542605918217) (lf 22542605918217)) (node (lf 50033081294923) (lf 8707502790911056789516) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925315) (lf 8560199067492894195748) (lf 1925315) (lf 1925315)) (lf 3408145))) (node (node (node (lf 900803498022609030) (lf 3490135) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7717953587) (lf 10805690382) (lf 7717953587) (lf 7717953587)) (node (lf 16174948497) (lf 8707556835206096961550) (lf 16174948497) (lf 16174948497)) (node (lf 9298240007368015970476) (lf 13556596786) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14228553880) (lf 1135014318951071772) (lf 14228553880) (lf 14228553880)) (node (lf 12685107381) (lf 1157559260223012968) (lf 12685107381) (lf 12685107381)) (node (lf 5973401625) (lf 129751902421006) (lf 5973401625) (lf 5973401625)) (node (lf 13798705064518622036022) (lf 9002920943954426413126) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 10671579279) (lf 8043537107742221467678) (lf 10671579279) (lf 10671579279)) (node (lf 1026932878649893058) (lf 1107960283043086344) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 6376087639) (lf 8560235090792355086362) (lf 6376087639) (lf 6376087639)) (node (lf 9445872513900345131228) (lf 9224480052113669275756) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 128104984289445) (lf 8855337975369133785142) (lf 128104984289445) (lf 128104984289445)) (node (lf 51132458688581) (lf 9224110704167666089996) (lf 51132458688581) (lf 51132458688581)) (node (lf 15638257831) (lf 134151425392676) (lf 15638257831) (lf 15638257831)) (lf 3440927))) (node (node (node (lf 112161730035853) (lf 3342691) (lf 112161730035853) (lf 112161730035853)) (node (lf 16443154597) (lf 1157552658589745188) (lf 16443154597) (lf 16443154597)) (node (lf 981902380739748034) (lf 7453232281387094294542) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 8255348851) (lf 1099008059235991602) (lf 8255348851) (lf 8255348851))) (node (node (lf 1261038684137005064) (lf 1135024766928781398) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 4228243487) (lf 8707493781512778776584) (lf 4228243487) (lf 4228243487)) (node (lf 16711884953) (lf 8560027925209495666714) (lf 16711884953) (lf 16711884953)) (node (lf 66528306077753) (lf 9076861042636729712710) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1319065) (lf 9150512888952648220702) (lf 1319065) (lf 1319065)) (node (lf 8486466157489704943750) (lf 9076689871766028861448) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 17114587295) (lf 135250265948186) (lf 17114587295) (lf 17114587295)) (lf 1153061708849987774)) (node (node (lf 15704998060) (lf 9372062982216054931510) (lf 15704998060) (lf 15704998060)) (node (lf 130305886871693) (lf 7305793435686459179020) (lf 130305886871693) (lf 130305886871693)) (node (lf 128108608430249) (lf 7748524314949199642662) (lf 128108608430249) (lf 128108608430249)) (lf 3522857))) (node (node (node (lf 927828394321764486) (lf 3342709) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8120639541) (lf 1044942872669356065) (lf 8120639541) (lf 8120639541)) (node (lf 14832804051) (lf 1125977980355887118) (lf 14832804051) (lf 14832804051)) (node (lf 2007157) (lf 9224263857341322543172) (lf 2007157) (lf 2007157))) (node (node (lf 3959660571) (lf 7600959357463881646096) (lf 3959660571) (lf 3959660571)) (node (lf 1564861) (lf 7305604282303086018568) (lf 1564861) (lf 1564861)) (node (lf 122610245066907) (lf 882790193923768346) (lf 122610245066907) (lf 122610245066907)) (node (lf 69827377979483) (lf 9076843030437243453514) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1368103) (lf 8855256902879259574312) (lf 1368103) (lf 1368103)) (node (lf 128107668906183) (lf 127552476479496) (lf 128107668906183) (lf 128107668906183)) (node (lf 1777873) (lf 7305793448880598712356) (lf 1777873) (lf 1777873)) (lf 3449251)) (node (node (lf 15906218125) (lf 9372062995410194464846) (lf 15906218125) (lf 15906218125)) (node (lf 52232104534087) (lf 8560199054298754662412) (lf 52232104534087) (lf 52232104534087)) (node (lf 8255266891) (lf 9224317884044176670758) (lf 8255266891) (lf 8255266891)) (lf 3506497))))) (node (node (node (node (node (lf 1589382) (lf 3227973) (lf 1589382) (lf 1589382)) (node (lf 1433647) (lf 747686057956655112) (lf 1433647) (lf 1433647)) (node (lf 122609439695047) (lf 9224281840953506480140) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056427) (lf 9003074048749571244070) (lf 2056427) (lf 2056427))) (node (node (lf 9346855575561) (lf 3408249) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639145) (lf 1107993271278157892) (lf 12416639145) (lf 12416639145)) (node (lf 14564368581) (lf 107761669537806) (lf 14564368581) (lf 14564368581)) (node (lf 68727329169461) (lf 9002920942854914785348) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50031738740763) (lf 8043483061248158040088) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548473) (lf 84671522357256) (lf 1548473) (lf 1548473)) (node (lf 120410684874907) (lf 1062934181702942746) (lf 120410684874907) (lf 120410684874907)) (node (lf 114248139091603013227069530) (lf 9224434997425697816650) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 161631833538599) (lf 7527172394363048755240) (lf 161631833538599) (lf 161631833538599)) (node (lf 119310502109321) (lf 9224434961141814099976) (lf 119310502109321) (lf 119310502109321)) (node (lf 9445732885817342951584) (lf 9002893903664964468772) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3211529))) (node (node (node (lf 1188972293469110281) (lf 3293515) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 11879702673) (lf 1157532865769537548) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 137448349712396) (lf 7583965257) (lf 7583965257)) (node (lf 132507057873069) (lf 909835981346619442) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 417819) (lf 3359103) (lf 417819) (lf 417819)) (node (lf 12819325083) (lf 1107996567665557578) (lf 12819325083) (lf 12819325083)) (node (lf 14967038163) (lf 8560235084195285319694) (lf 14967038163) (lf 14967038163)) (node (lf 9150688575524852891828) (lf 9224434994127162933316) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10537361549) (lf 9371765730346996776988) (lf 10537361549) (lf 10537361549)) (node (lf 46734412161093) (lf 7748380183268449107976) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369885) (lf 8560181047596826542106) (lf 8389369885) (lf 8389369885)) (node (lf 68727732084845) (lf 135254024044626) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 57727112224777) (lf 8855337970971087274030) (lf 57727112224777) (lf 57727112224777)) (node (lf 1486246157188956235) (lf 7453178237092054122508) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 15638241477) (lf 9224281854147646013476) (lf 15638241477) (lf 15638241477)) (lf 3522835))) (node (node (node (lf 24740957921293) (lf 3408225) (lf 24740957921293) (lf 24740957921293)) (node (lf 1482805) (lf 945840589646340122) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 7305649321597894688782) (lf 5839167571) (lf 5839167571)) (node (lf 13577380161131920359472) (lf 1062964968028782642) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 12282175623) (lf 981891932693938220) (lf 12282175623) (lf 12282175623)) (node (lf 12685058205) (lf 17249026170) (lf 12685058205) (lf 12685058205)) (node (lf 5973286937) (lf 135249460641806) (lf 5973286937) (lf 5973286937)) (node (lf 136905775308983) (lf 115462009143366) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 122608365592731) (lf 8043591150937750011934) (lf 122608365592731) (lf 122608365592731)) (node (lf 179225630408775) (lf 8707745983091911983112) (lf 179225630408775) (lf 179225630408775)) (node (lf 8523604047) (lf 9224317877447106904090) (lf 8523604047) (lf 8523604047)) (lf 2089087)) (node (node (lf 6789194545579406164104) (lf 9371864823832450269238) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 59929625468997) (lf 91268860657676) (lf 59929625468997) (lf 59929625468997)) (node (lf 1908841) (lf 891803990382493734) (lf 1908841) (lf 1908841)) (lf 3260709))) (node (node (node (lf 43433863553039) (lf 3178861) (lf 43433863553039) (lf 43433863553039)) (node (lf 11437512784544570728498) (lf 1157554857747251238) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 64327135158341) (lf 9002758783581515202574) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986896947) (lf 16778215474) (lf 7986896947) (lf 7986896947))) (node (node (lf 1515673) (lf 7379409277394614468624) (lf 1515673) (lf 1515673)) (node (lf 17114325179) (lf 7231763262812585050120) (lf 17114325179) (lf 17114325179)) (node (lf 67626072694811) (lf 9224110711864247484442) (lf 67626072694811) (lf 67626072694811)) (node (lf 136905775456473) (lf 9224471024023693590598) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 160531650773029) (lf 9150566932148176764958) (lf 160531650773029) (lf 160531650773029)) (node (lf 40136939708425) (lf 111059801817096) (lf 40136939708425) (lf 40136939708425)) (node (lf 663585) (lf 747687701452734500) (lf 663585) (lf 663585)) (lf 1056881)) (node (node (lf 59926403915789) (lf 8043735281518988918842) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 9002893890470824935436) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789159081) (lf 7748542329347709157414) (lf 132506789159081) (lf 132506789159081)) (lf 3309875)))) (node (node (node (node (lf 13355786375) (lf 3162439) (lf 13355786375) (lf 13355786375)) (node (lf 11745419407) (lf 882794046778015752) (lf 11745419407) (lf 11745419407)) (node (lf 999913480378728646) (lf 9002956940865608237068) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 62129722712141) (lf 137450094542886) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 82209907429036952849055752) (lf 3506553) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416622745) (lf 1044943976006484038) (lf 12416622745) (lf 12416622745)) (node (lf 16443416773) (lf 7453376396575170412558) (lf 16443416773) (lf 16443416773)) (node (lf 13724936101522781667380) (lf 8707809066472044118084) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 120409073885339) (lf 7379454317788934766616) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515697) (lf 6125057697579801018376) (lf 1515697) (lf 1515697)) (node (lf 8191345281055680184474) (lf 1125984577425653786) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067229371) (lf 9076897073632771997770) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 819750800968704134) (lf 7822347321140702724136) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 8560262142083443769540) (lf 9076897037348888281096) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925349) (lf 8560181053094384680996) (lf 1925349) (lf 1925349)) (lf 3244301))) (node (node (node (lf 110510650499207) (lf 3293523) (lf 110510650499207) (lf 110510650499207)) (node (lf 16174686381) (lf 747686058359308302) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 6051225688587089690638) (lf 16174948559) (lf 16174948559)) (node (lf 139104396091565) (lf 13288128562) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12147990681) (lf 963877532305375248) (lf 12147990681) (lf 12147990681)) (node (lf 4094124061) (lf 14094180434) (lf 4094124061) (lf 4094124061)) (node (lf 14967038151) (lf 9076743918260092289038) (lf 14967038151) (lf 14967038151)) (node (lf 69827109511255) (lf 9076897070334237114436) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 8117414157133615939724) (lf 9371783744745506291740) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 178126521434181) (lf 891787497708077064) (lf 178126521434181) (lf 178126521434181)) (node (lf 14832853149) (lf 9076689881661633511450) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672658288700) (lf 9224480037820018114642) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 92919941079177) (lf 9371873826633658515502) (lf 92919941079177) (lf 92919941079177)) (node (lf 8634058124478226456770) (lf 9224065668171392303116) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15906676901) (lf 9002956954059747770404) (lf 15906676901) (lf 15906676901)) (lf 3473689))) (node (node (node (lf 1207006484530167821) (lf 3514795) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 11363716799950966136882) (lf 10805788698) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7718232147) (lf 8707601871202370748430) (lf 7718232147) (lf 7718232147)) (node (lf 1153054011597586640) (lf 1126015363751493682) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14429905031) (lf 927848737836482614) (lf 14429905031) (lf 14429905031)) (node (lf 16980091037) (lf 5239505895649074839560) (lf 16980091037) (lf 16980091037)) (node (lf 16711885015) (lf 9224480000436622770190) (lf 16711885015) (lf 16711885015)) (node (lf 9372063017957968363702) (lf 8707908146763358076998) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1318945) (lf 7600896314765679738910) (lf 1318945) (lf 1318945)) (node (lf 127008023060679) (lf 9224254817156718952456) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114587355) (lf 9076843004048964386842) (lf 17114587355) (lf 17114587355)) (lf 140204578889951)) (node (node (lf 8560118009301034123400) (lf 9371900852629469298742) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130306155323595) (lf 945832893065084940) (lf 130306155323595) (lf 130306155323595)) (node (lf 66527500509225) (lf 11140481062) (lf 66527500509225) (lf 66527500509225)) (lf 3211559))) (node (node (node (lf 1216014783430770703) (lf 3441009) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16577454263) (lf 108862456250418) (lf 16577454263) (lf 16577454263)) (node (lf 12544308438262711230546) (lf 909805195020877838) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 16577896691) (lf 7453376426261984362564) (lf 16577896691) (lf 16577896691))) (node (node (lf 14564139161) (lf 7379454313390888255504) (lf 14564139161) (lf 14564139161)) (node (lf 12819226783) (lf 78074452492296) (lf 12819226783) (lf 12819226783)) (node (lf 138003542139091) (lf 7748380193164053757978) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905641107641) (lf 115462277578826) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 125905692598437) (lf 7379481348182792060968) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933166948361) (lf 8560235080896750436360) (lf 48933166948361) (lf 48933166948361)) (node (lf 1827025) (lf 7748380198661611896868) (lf 1827025) (lf 1827025)) (lf 2105585)) (node (node (lf 11879686285) (lf 9371927876426256826426) (lf 11879686285) (lf 11879686285)) (node (lf 8117504253868195217548) (lf 8560181039900245147660) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855486620552901755048) (lf 9002920926362240368678) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3506485)))) (node (node (node (node (lf 1368199) (lf 3293511) (lf 1368199) (lf 1368199)) (node (lf 7583703087) (lf 1044923633363648520) (lf 7583703087) (lf 7583703087)) (node (lf 999913480378695822) (lf 9076842996352382992396) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 68727060930637) (lf 909834881834975282) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 114908697059465) (lf 3277179) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622809) (lf 1157540566511796298) (lf 16711622809) (lf 16711622809)) (node (lf 12618104422856315822162) (lf 108861181181966) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 136905641205941) (lf 9224317900536851087428) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 981886983952629915) (lf 8043618169236979400728) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105521) (lf 7748371176069194350600) (lf 2105521) (lf 2105521)) (node (lf 9224371956382669815962) (lf 8560172040397571784730) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204578660539) (lf 127557442535506) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1384489) (lf 9150566937645734903848) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769480) (lf 7231763265011608305676) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1990887) (lf 9076689887159191650340) (lf 1990887) (lf 1990887)) (lf 3244303))) (node (node (node (lf 110512261177481) (lf 3490133) (lf 110512261177481) (lf 110512261177481)) (node (lf 3691421747) (lf 1062927584633036814) (lf 3691421747) (lf 3691421747)) (node (lf 14027432081) (lf 7453178238191565750286) (lf 14027432081) (lf 14027432081)) (node (lf 9298240007368016167116) (lf 945866977925742642) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12080873624) (lf 954870333855924252) (lf 12080873624) (lf 12080873624)) (node (lf 4094009373) (lf 1157554862176436328) (lf 4094009373) (lf 4094009373)) (node (lf 5973401685) (lf 9003056021156922195982) (lf 5973401685) (lf 5973401685)) (node (lf 69826975031351) (lf 8560199086184591867974) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 52231030431771) (lf 9298140883638609985564) (lf 52231030431771) (lf 52231030431771)) (node (lf 125908377247941) (lf 1062924286098292744) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980353229) (lf 111061009776666) (lf 16980353229) (lf 16980353229)) (node (lf 139105067245789) (lf 9224480049914646020200) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 128105521160359) (lf 7379535399074901999670) (lf 128105521160359) (lf 128105521160359)) (node (lf 1679437) (lf 7748371178268217606156) (lf 1679437) (lf 1679437)) (node (lf 9003074085041038983332) (lf 129753378816036) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473693))) (node (node (node (lf 94568470151309) (lf 3228003) (lf 94568470151309) (lf 94568470151309)) (node (lf 16443187381) (lf 747687708901818404) (lf 16443187381) (lf 16443187381)) (node (lf 133605092925651) (lf 9224110705267177717774) (lf 133605092925651) (lf 133605092925651)) (node (lf 9445818463007429755056) (lf 1108013059601662002) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 117659959230598) (lf 1135017070347386952) (lf 117659959230598) (lf 117659959230598)) (node (lf 4228309039) (lf 7305541231908302716936) (lf 4228309039) (lf 4228309039)) (node (lf 14564368537) (lf 7305649328194964455450) (lf 14564368537) (lf 14564368537)) (node (lf 9372058511608756486326) (lf 9224416980828165046342) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 270353) (lf 7600959365160463040542) (lf 270353) (lf 270353)) (node (lf 7896134315035445444742) (lf 8707754990291166740488) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 14967038111) (lf 9076861018447473901594) (lf 14967038111) (lf 14967038111)) (lf 1153061709118619838)) (node (node (lf 12483674284) (lf 9150666024534118629430) (lf 12483674284) (lf 12483674284)) (node (lf 112713566560397) (lf 1098955282677383180) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803303) (lf 107763280150566) (lf 136905372803303) (lf 136905372803303)) (lf 3326247))) (node (node (node (lf 113811198713999) (lf 3178869) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825655833) (lf 141303753916466) (lf 3825655833) (lf 3825655833)) (node (lf 14564368595) (lf 9529868302) (lf 14564368595) (lf 14564368595)) (node (lf 16577880275) (lf 108864805060676) (lf 16577880275) (lf 16577880275))) (node (node (lf 2080612379) (lf 9371765723749927010320) (lf 2080612379) (lf 2080612379)) (node (lf 516153) (lf 6125012661583527231496) (lf 516153) (lf 516153)) (node (lf 138003542139035) (lf 9002758790178584969242) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854496202495295672) (lf 8707908148962381332554) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 125355869667493) (lf 7379508369780556333096) (lf 125355869667493) (lf 125355869667493)) (node (lf 119310502125765) (lf 9076743914961557405704) (lf 119310502125765) (lf 119310502125765)) (node (lf 1810641) (lf 1044925280483164196) (lf 1810641) (lf 1810641)) (lf 3318163)) (node (node (lf 15906218149) (lf 9150548944137946316878) (lf 15906218149) (lf 15906218149)) (node (lf 8707854109071898083468) (lf 9076689873965052117004) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1925227) (lf 8707809049979369701414) (lf 1925227) (lf 1925227)) (lf 3408193)))) (node (node (node (node (lf 22541666230281) (lf 3539273) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703081) (lf 17248092168) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 9076861010750892507148) (lf 7583965263) (lf 7583965263)) (node (lf 13429788193594314408012) (lf 13153894450) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 6493974569610265067656) (lf 3441021) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 67624193450011) (lf 17248632906) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384967) (lf 8707773007988211138574) (lf 14564384967) (lf 14564384967)) (node (lf 134705544077493) (lf 9224416979728653418564) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 33537051025421) (lf 7600770212876601507868) (lf 33537051025421) (lf 33537051025421)) (node (lf 1630403) (lf 747672308289945608) (lf 1630403) (lf 1630403)) (node (lf 6241820749) (lf 9076680874462378754074) (lf 6241820749) (lf 6241820749)) (node (lf 9372081034554964132026) (lf 129756465823826) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 57727112241189) (lf 7600878309163263246382) (lf 57727112241189) (lf 57727112241189)) (node (lf 58829174317131) (lf 78074720927756) (lf 58829174317131) (lf 58829174317131)) (node (lf 1990851) (lf 8707773020082839044132) (lf 1990851) (lf 1990851)) (lf 3440913))) (node (node (node (lf 900812294115631238) (lf 3539287) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3959873587) (lf 17248141326) (lf 3959873587) (lf 3959873587)) (node (lf 8855378520966094717072) (lf 84671925010446) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9298226494919463764140) (lf 1098989367538040882) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14228553884) (lf 981891931754414110) (lf 14228553884) (lf 14228553884)) (node (lf 12685107373) (lf 17248911468) (lf 12685107373) (lf 12685107373)) (node (lf 5973385289) (lf 9003074035555431710734) (lf 5973385289) (lf 5973385289)) (node (lf 136905775538391) (lf 9076707920249398837318) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12819095707) (lf 6862963501421172195358) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276696404162) (lf 1125974681821003784) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 6376087631) (lf 8707809043382299934746) (lf 6376087631) (lf 6376087631)) (node (lf 9445872513900345131196) (lf 137455329034356) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 101716168319113) (lf 9150485880549023481910) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928551710789) (lf 747674507313201164) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781959) (lf 135250937036836) (lf 16577781959) (lf 16577781959)) (lf 3473695))) (node (node (node (lf 918828892453732493) (lf 3178857) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1098981675520925860) (lf 17248321572) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1089988771796639938) (lf 7748380186566983991310) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 7852679251) (lf 1108015258624950322) (lf 7852679251) (lf 7852679251))) (node (node (lf 1261056277933719577) (lf 5829855753602429288464) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 8523341855) (lf 9002641686692668473352) (lf 8523341855) (lf 8523341855)) (node (lf 1794139) (lf 8707601877799440515098) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950812216) (lf 9224434995226674561094) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319057) (lf 9371873817837565493278) (lf 1319057) (lf 1319057)) (node (lf 1646665) (lf 9224263824355973709832) (lf 1646665) (lf 1646665)) (node (lf 9371950412022486253726) (lf 137449289236506) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 2105473)) (node (node (lf 15704998062) (lf 9372080996614564446262) (lf 15704998062) (lf 15704998062)) (node (lf 130306155323589) (lf 7453367388276404027404) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835899561) (lf 8560181054193896308774) (lf 136904835899561) (lf 136904835899561)) (lf 3391789))) (node (node (node (lf 927837190414786694) (lf 3211639) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3825541145) (lf 1044942876494856260) (lf 3825541145) (lf 3825541145)) (node (lf 134704470319301) (lf 7453367389375915655182) (lf 134704470319301) (lf 134704470319301)) (node (lf 64329148440629) (lf 7748542345840383574084) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 6107144219) (lf 8043681215233716191248) (lf 6107144219) (lf 6107144219)) (node (lf 1564857) (lf 7453178234893030866952) (lf 1564857) (lf 1564857)) (node (lf 138003676356811) (lf 891797393312727066) (lf 138003676356811) (lf 138003676356811)) (node (lf 69827377979451) (lf 9224416983027188301898) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 30239724216359) (lf 9150404808059149271080) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595147913) (lf 9003056017858387312648) (lf 128106595147913) (lf 128106595147913)) (node (lf 2105561) (lf 7453367401470543560740) (lf 2105561) (lf 2105561)) (lf 3482023)) (node (node (lf 103915460010125) (lf 88520082333708) (lf 103915460010125) (lf 103915460010125)) (node (lf 43435743043599) (lf 8707773006888699510796) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846266603) (lf 8707908129171172032550) (lf 16846266603) (lf 16846266603)) (lf 3522881))))) (node (node (node (node (node (lf 9597689991) (lf 3260741) (lf 9597689991) (lf 9597689991)) (node (lf 11879702695) (lf 74770146402312) (lf 11879702695) (lf 11879702695)) (node (lf 113813078204559) (lf 8560235083095773691916) (lf 113813078204559) (lf 113813078204559)) (node (lf 1925323) (lf 9224434977634488516646) (lf 1925323) (lf 1925323))) (node (node (lf 26939175837705) (lf 3424633) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639129) (lf 945864778902454305) (lf 12416639129) (lf 12416639129)) (node (lf 16443449557) (lf 9002893891570336563214) (lf 16443449557) (lf 16443449557)) (node (lf 13724936103172250681428) (lf 9076707919149887209540) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 6107389979) (lf 6420178589958019465240) (lf 6107389979) (lf 6107389979)) (node (lf 1548465) (lf 9002704737087451774984) (lf 1548465) (lf 1548465)) (node (lf 138003407855771) (lf 10335174682) (lf 138003407855771) (lf 138003407855771)) (node (lf 114248065300118170422165562) (lf 134153975529546) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 100617059377319) (lf 7600959370658021179432) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595131529) (lf 134149546344456) (lf 128106595131529) (lf 128106595131529)) (node (lf 942187) (lf 9224254832549881741348) (lf 942187) (lf 942187)) (lf 3293449))) (node (node (node (lf 1188989886728896521) (lf 3342667) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16174686383) (lf 1098955282677243916) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 9076897039547911536652) (lf 7583965201) (lf 7583965201)) (node (lf 139104127639757) (lf 945864778902454322) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 679963) (lf 3383707) (lf 679963) (lf 679963)) (node (lf 16845889723) (lf 1062964968028782625) (lf 16845889723) (lf 16845889723)) (node (lf 135804116164807) (lf 8707809036785230168078) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298262528114529304756) (lf 134153572876356) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14832345243) (lf 7600896313666168111132) (lf 14832345243) (lf 14832345243)) (node (lf 1459212463857270853) (lf 91268592222216) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832853205) (lf 8707755000186771390490) (lf 14832853205) (lf 14832853205)) (node (lf 68727732084797) (lf 137453047332946) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 89464347826477860678565896) (lf 9150485876150976970798) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1486246157188972619) (lf 8559982881516640485388) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 15638241445) (lf 8560235096289913225252) (lf 15638241445) (lf 15638241445)) (lf 3375385))) (node (node (node (lf 42333143965709) (lf 3440993) (lf 42333143965709) (lf 42333143965709)) (node (lf 31339638579237) (lf 945840592800858138) (lf 31339638579237) (lf 31339638579237)) (node (lf 6107603027) (lf 7453223274187839537166) (lf 6107603027) (lf 6107603027)) (node (lf 111225898279994892218925104) (lf 14093533234) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 14429659271) (lf 1135014320024813612) (lf 14429659271) (lf 14429659271)) (node (lf 16980091061) (lf 1108019659557224564) (lf 16980091061) (lf 16980091061)) (node (lf 8120901657) (lf 137448483930126) (lf 8120901657) (lf 8120901657)) (node (lf 140204310323383) (lf 9002956972751445442630) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 12819095695) (lf 7527091324072197799966) (lf 12819095695) (lf 12819095695)) (node (lf 179226167279687) (lf 107761266884616) (lf 179226167279687) (lf 179226167279687)) (node (lf 8523603999) (lf 8707908122574102265882) (lf 8523603999) (lf 8523603999)) (lf 115457138711704186634616894)) (node (node (lf 8560118009301034123428) (lf 7896134305132256542774) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 59928551661581) (lf 882782497342373900) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642313) (lf 909818389160411174) (lf 66528037642313) (lf 66528037642313)) (lf 3309861))) (node (node (node (lf 43433863667727) (lf 3244397) (lf 43433863667727) (lf 43433863667727)) (node (lf 12416639143) (lf 17248337958) (lf 12416639143) (lf 12416639143)) (node (lf 64327403610181) (lf 9224119712466432475150) (lf 64327403610181) (lf 64327403610181)) (node (lf 8255332435) (lf 1108019656671526962) (lf 8255332435) (lf 8255332435))) (node (node (lf 1777817) (lf 8043492064049366286352) (lf 1777817) (lf 1777817)) (node (lf 12819292335) (lf 7748272096877392019464) (lf 12819292335) (lf 12819292335)) (node (lf 67626072629275) (lf 747682203894595610) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905775456441) (lf 9224480031222948347974) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 160532187643941) (lf 9298140884738121613342) (lf 160532187643941) (lf 160532187643941)) (node (lf 57729796874311) (lf 9002920909869565952008) (lf 57729796874311) (lf 57729796874311)) (node (lf 106390194915959185433296928) (lf 7231871364596804927524) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 2105599)) (node (node (lf 11068316686594672459788) (lf 8855419042361449857082) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 130305886822541) (lf 9224254819355742208012) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835670185) (lf 8560199068592405823526) (lf 136904835670185) (lf 136904835670185)) (lf 3326259)))) (node (node (node (node (lf 1171591) (lf 3211591) (lf 1171591) (lf 1171591)) (node (lf 12819226767) (lf 891801246032773128) (lf 12819226767) (lf 12819226767)) (node (lf 8191291231262545068174) (lf 9224317869750525509644) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68726792478797) (lf 9224471006431507546150) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 79724190736521) (lf 3187075) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622837) (lf 1157554859894734918) (lf 16711622837) (lf 16711622837)) (node (lf 9003002018649834406084) (lf 7748524301755060109326) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104933028053) (lf 115461874925636) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 120409073901723) (lf 7600842268271616311320) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515681) (lf 738665109035188232) (lf 1515681) (lf 1515681)) (node (lf 9224371956933029675162) (lf 7305793443383040573466) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067163867) (lf 9224471026222716846154) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1035923583082487942) (lf 8855364989270316662824) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7969930299079227113608) (lf 9224470989938833129480) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1990885) (lf 8707755005684329529380) (lf 1990885) (lf 1990885)) (lf 3293453))) (node (node (node (lf 92919001325703) (lf 3375445) (lf 92919001325703) (lf 92919001325703)) (node (lf 11879653521) (lf 882794047180668942) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 6125012664882062114830) (lf 14027448465) (lf 14027448465)) (node (lf 132507057627309) (lf 1098987168514752562) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14295474329) (lf 1135014318145765392) (lf 14295474329) (lf 14295474329)) (node (lf 4094074925) (lf 17248698450) (lf 4094074925) (lf 4094074925)) (node (lf 16577716439) (lf 9224317870850037137422) (lf 16577716439) (lf 16577716439)) (node (lf 69827109511223) (lf 9224471022924181962820) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1302559) (lf 8043699236229295472668) (lf 1302559) (lf 1302559)) (node (lf 178126521466949) (lf 909801896485994504) (lf 178126521466949) (lf 178126521466949)) (node (lf 14832804045) (lf 9224263834251578359834) (lf 14832804045) (lf 14832804045)) (node (lf 114852675792889672121417788) (lf 129757942218856) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 128104447402149) (lf 9150666020136072118318) (lf 128104447402149) (lf 128104447402149)) (node (lf 1053955576194228418) (lf 738667308058443788) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 16443547845) (lf 9224317882944665042980) (lf 16443547845) (lf 16443547845)) (lf 3490073))) (node (node (node (lf 95118293082253) (lf 3539297) (lf 95118293082253) (lf 95118293082253)) (node (lf 11363716799950966136868) (lf 17248239642) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7718264915) (lf 90169483231246) (lf 7718264915) (lf 7718264915)) (node (lf 1153054011597586608) (lf 1062977062656868402) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 100066162573446) (lf 1144021519950659638) (lf 100066162573446) (lf 100066162573446)) (node (lf 4228341815) (lf 5682227753418909384712) (lf 4228341815) (lf 4228341815)) (node (lf 14564384921) (lf 6125057707475405668378) (lf 14564384921) (lf 14564384921)) (node (lf 9372063017957968232630) (lf 127556637229126) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 270367) (lf 8043618172535514284062) (lf 270367) (lf 270367)) (node (lf 118210990497927) (lf 7453376393276635529224) (lf 118210990497927) (lf 118210990497927)) (node (lf 14967070879) (lf 9224416956638909235226) (lf 14967070879) (lf 14967070879)) (lf 140204578889919)) (node (node (lf 8560118009301034107016) (lf 9371909859828724056118) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912724082829) (lf 1044912086343630860) (lf 114912724082829) (lf 114912724082829)) (node (lf 1621361844068098088) (lf 1107976775717503014) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3227943))) (node (node (node (lf 96216999387271) (lf 3457393) (lf 96216999387271) (lf 96216999387271)) (node (lf 16577388711) (lf 141303082745906) (lf 16577388711) (lf 16577388711)) (node (lf 12544308438262711230532) (lf 945833992576712718) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16846332147) (lf 7748524331441874059332) (lf 16846332147) (lf 16846332147))) (node (node (lf 12416393353) (lf 8855193839290336739344) (lf 12416393353) (lf 12416393353)) (node (lf 17114325167) (lf 9076437670186895654920) (lf 17114325167) (lf 17114325167)) (node (lf 121510733439131) (lf 8560036932408750424090) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445854497302812360920) (lf 9002956974950468698186) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 125906229502117) (lf 7600842277067709333544) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 8707809033486695284744) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105567) (lf 91270471270436) (lf 2105567) (lf 2105567)) (lf 3187075)) (node (node (lf 15906250925) (lf 8855365006862502707272) (lf 15906250925) (lf 15906250925)) (node (lf 8707800064226900869260) (lf 8707754992490189996044) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150634525732254580904) (lf 9076707902657212792870) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3522871)))) (node (node (node (node (lf 1630343) (lf 3342663) (lf 1630343) (lf 1630343)) (node (lf 3288702993) (lf 1157552656710696968) (lf 3288702993) (lf 3288702993)) (node (lf 999912930287337614) (lf 9224416948942327840780) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 68727060930605) (lf 945863679390810162) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 97316510998665) (lf 3375485) (lf 97316510998665) (lf 97316510998665)) (node (lf 9150418326558640242840) (lf 1044946171204288545) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 119311441748167) (lf 9002902898769591320590) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641074869) (lf 8707908145663846449220) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 119859250954395) (lf 7600959361861928157208) (lf 119859250954395) (lf 119859250954395)) (node (lf 2105505) (lf 8560027915313891016712) (lf 2105505) (lf 2105505)) (node (lf 1810525) (lf 8707745992987516633114) (lf 1810525) (lf 1810525)) (node (lf 9372081034555501134042) (lf 9003056058540317540434) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 26940786663461) (lf 9298275998224501112872) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443753096) (lf 7305550241306580729868) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1892547) (lf 9224263839749136498724) (lf 1892547) (lf 1892547)) (lf 3293455))) (node (node (node (lf 110512261243017) (lf 3539285) (lf 110512261243017) (lf 110512261243017)) (node (lf 63225610018867) (lf 1157554856136638478) (lf 63225610018867) (lf 63225610018867)) (node (lf 16174948553) (lf 7748326143371455447054) (lf 16174948553) (lf 16174948553)) (node (lf 9298240007368016167084) (lf 1044946171204288562) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14228357272) (lf 963877533110681628) (lf 14228357272) (lf 14228357272)) (node (lf 8389107757) (lf 17248878696) (lf 8389107757) (lf 8389107757)) (node (lf 5973401673) (lf 9076842997451894620174) (lf 5973401673) (lf 5973401673)) (node (lf 13798732086666477846614) (lf 8707773038774536716358) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 10551960966121102983182) (lf 9371927859933582409756) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 8412670172896167502018) (lf 9127215112) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 14832738461) (lf 9002920919765170602010) (lf 14832738461) (lf 14832738461)) (node (lf 139105067245757) (lf 137454792163436) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 128104447402121) (lf 7527109351664846848054) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388921925) (lf 8707601870102859120652) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577798375) (lf 9003074047650059616292) (lf 16577798375) (lf 16577798375)) (lf 3490077))) (node (node (node (lf 112160656195725) (lf 3260771) (lf 112160656195725) (lf 112160656195725)) (node (lf 12685058213) (lf 90170758414372) (lf 12685058213) (lf 12685058213)) (node (lf 133605361361107) (lf 747675606824828942) (lf 133605361361107) (lf 133605361361107)) (node (lf 1990771) (lf 1126027458379579442) (lf 1990771) (lf 1990771))) (node (node (lf 117659959279750) (lf 927853686511222860) (lf 117659959279750) (lf 117659959279750)) (node (lf 4228309023) (lf 7453115184498247565320) (lf 4228309023) (lf 4228309023)) (node (lf 16711885001) (lf 7453223280784909303834) (lf 16711885001) (lf 16711885001)) (node (lf 2039929) (lf 129755660517446) (lf 2039929) (lf 2039929))) (node (node (lf 1319071) (lf 8043681222930297585694) (lf 1319071) (lf 1319071)) (node (lf 8486430125394151096454) (lf 108860778528776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114587343) (lf 9224434971037418749978) (lf 17114587343) (lf 17114587343)) (lf 9445881521099733975230)) (node (node (lf 128655344124076) (lf 9372026953419035902006) (lf 128655344124076) (lf 128655344124076)) (node (lf 130306960629963) (lf 1107962482066341900) (lf 130306960629963) (lf 130306960629963)) (node (lf 132506789404841) (lf 9002893904764476096550) (lf 132506789404841) (lf 132506789404841)) (lf 3424553))) (node (node (node (lf 113811198828687) (lf 3277173) (lf 113811198828687) (lf 113811198828687)) (node (lf 8120639543) (lf 891820489163980868) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785989) (lf 1098956382189010958) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846315731) (lf 9002902928456405270596) (lf 16846315731) (lf 16846315731))) (node (node (lf 32437673631771) (lf 8043618164838932889616) (lf 32437673631771) (lf 32437673631771)) (node (lf 466993) (lf 693629112761401352) (lf 466993) (lf 466993)) (node (lf 122610245066955) (lf 9076545766473557393434) (lf 122610245066955) (lf 122610245066955)) (node (lf 2056315) (lf 127556905664586) (lf 2056315) (lf 2056315))) (node (node (lf 125356406538405) (lf 8855247895680004816936) (lf 125356406538405) (lf 125356406538405)) (node (lf 128106595147973) (lf 9224317867551502254088) (lf 128106595147973) (lf 128106595147973)) (node (lf 2105565) (lf 1062939679261081636) (lf 2105565) (lf 2105565)) (lf 3350935)) (node (node (lf 12684992653) (lf 9371909873022863589454) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 9224263826554996965388) (lf 1695823) (lf 1695823)) (node (lf 8255283307) (lf 115459861659686) (lf 8255283307) (lf 8255283307)) (lf 3440961)))) (node (node (node (node (lf 40133852274697) (lf 3162443) (lf 40133852274697) (lf 40133852274697)) (node (lf 7583703057) (lf 1098966828892192776) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 9224434963340837355532) (lf 5436465169) (lf 5436465169)) (node (lf 13429788193594314407980) (lf 1098986069003108402) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7674638256168252850316) (lf 3473789) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 67623924949019) (lf 1098989367538040865) (lf 67623924949019) (lf 67623924949019)) (node (lf 16577667287) (lf 111060204470286) (lf 16577667287) (lf 16577667287)) (node (lf 9298276040563618513108) (lf 129755526299716) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10478164998020239958042) (lf 8043492070646436053020) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1663171) (lf 7231871349203642138632) (lf 1663171) (lf 1663171)) (node (lf 8389369941) (lf 9224254827052323602458) (lf 8389369941) (lf 8389369941)) (node (lf 9298289549712696230074) (lf 9003074072938827055186) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31338833174537) (lf 9371765740242601426990) (lf 31338833174537) (lf 31338833174537)) (node (lf 58829979623499) (lf 6051225687487578062860) (lf 58829979623499) (lf 58829979623499)) (node (lf 1089999768121016514) (lf 111061680865316) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3457297))) (node (node (node (lf 900812294652502150) (lf 3359067) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7717969971) (lf 1098966829294845966) (lf 7717969971) (lf 7717969971)) (node (lf 1728595) (lf 9002704740385986658318) (lf 1728595) (lf 1728595)) (node (lf 9298240007367613317292) (lf 1107996566926999602) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10671562887) (lf 981891932425502760) (lf 10671562887) (lf 10671562887)) (node (lf 12685107357) (lf 1157559260491448428) (lf 12685107357) (lf 12685107357)) (node (lf 8120901717) (lf 9076861011850404134926) (lf 8120901717) (lf 8120901717)) (node (lf 140204444672231) (lf 9224281872839343685702) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14966579355) (lf 8043555122140730982430) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276964839618) (lf 7305793433487435923464) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6376054863) (lf 115459056353306) (lf 6376054863) (lf 6376054863)) (node (lf 9445872513900345000124) (lf 137455463252086) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 128105521160357) (lf 9298059833138968330294) (lf 128105521160357) (lf 128105521160357)) (node (lf 42336231399437) (lf 7231871351402665394188) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577781927) (lf 137449960325156) (lf 16577781927) (lf 16577781927)) (lf 3178789))) (node (node (node (lf 1171471) (lf 3211625) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 882796797234806822) (lf 1499191) (lf 1499191)) (node (lf 1089990970819895490) (lf 8560036925811680657422) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 7852679219) (lf 1126029657402867762) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573028833030774792) (lf 6420151563962208682000) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325111) (lf 9224002615577585745928) (lf 12819325111) (lf 12819325111)) (node (lf 67626206978123) (lf 90170288537626) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955257345633878072) (lf 135253218738246) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1351717) (lf 8043735266125826129950) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 7748542312855034740744) (lf 44535120453701) (lf 44535120453701)) (node (lf 778329) (lf 9076897047244492931098) (lf 778329) (lf 778329)) (lf 1056895)) (node (node (lf 1417261) (lf 8043681238323460374586) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 7748515293456293724172) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108474212521) (lf 8707755006783841157158) (lf 128108474212521) (lf 128108474212521)) (lf 3506477))) (node (node (node (lf 927837191354318991) (lf 3252619) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639529) (lf 1157552660737228868) (lf 8120639529) (lf 8120639529)) (node (lf 14295916741) (lf 7748515294555805351950) (lf 14295916741) (lf 14295916741)) (node (lf 68727597867093) (lf 8560199085085080240196) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 50031738724379) (lf 8855337954478412857360) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564849) (lf 7748326140072920563720) (lf 1564849) (lf 1564849)) (node (lf 122610245001371) (lf 909811792090644506) (lf 122610245001371) (lf 122610245001371)) (node (lf 68727732002875) (lf 129755928952906) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1324087980348211239) (lf 9371765736944066543656) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128107132035269) (lf 9224416946743304585224) (lf 128107132035269) (lf 128107132035269)) (node (lf 1777825) (lf 7748515306650433257508) (lf 1777825) (lf 1777825)) (lf 3514795)) (node (node (lf 130303739076749) (lf 141303082745889) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858300615) (lf 111060070252556) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906726091) (lf 127554489745446) (lf 15906726091) (lf 15906726091)) (lf 3547567))))) (node (node (node (node (node (lf 1122439) (lf 3293509) (lf 1122439) (lf 1122439)) (node (lf 11879702671) (lf 88519813251080) (lf 11879702671) (lf 11879702671)) (node (lf 122609439694991) (lf 8707809035685718540300) (lf 122609439694991) (lf 122609439694991)) (node (lf 1941613) (lf 134151559610406) (lf 1941613) (lf 1941613))) (node (node (lf 82209907429036952849072140) (lf 3449251) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16711622839) (lf 945864784204152902) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206597) (lf 9076680867865308987406) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724936103172250681396) (lf 9224281871739832057924) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 102815008792731) (lf 7600770210677578252312) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548449) (lf 9076491713382424199176) (lf 1548449) (lf 1548449)) (node (lf 138003407790235) (lf 1098962979258777626) (lf 138003407790235) (lf 138003407790235)) (node (lf 114248139087094465260372026) (lf 135253487173706) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 127004935774343) (lf 7896107275837910876200) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107132035209) (lf 135249057988616) (lf 128107132035209) (lf 128107132035209)) (node (lf 23757471850) (lf 7453376408669798318116) (lf 23757471850) (lf 23757471850)) (lf 3326217))) (node (node (node (lf 1188989886728962057) (lf 3457357) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879686313) (lf 1107962482805096460) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 9224470992137856385036) (lf 14027448525) (lf 14027448525)) (node (lf 139104396091621) (lf 1044943972181000242) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 679987) (lf 3506559) (lf 679987) (lf 679987)) (node (lf 16845856923) (lf 1062964969438281810) (lf 16845856923) (lf 16845856923)) (node (lf 14430134471) (lf 115458251046926) (lf 14430134471) (lf 14430134471)) (node (lf 9298276040562678857908) (lf 135253084520516) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12684861581) (lf 8043618171436002656284) (lf 12684861581) (lf 12684861581)) (node (lf 1459212463857270853) (lf 9002758780282980319240) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832853197) (lf 108861986488346) (lf 14832853197) (lf 14832853197)) (node (lf 68727329366109) (lf 9076897078030818508882) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 97318121824421) (lf 8855364992568851546158) (lf 97318121824421) (lf 97318121824421)) (node (lf 120410416455883) (lf 84671790792716) (lf 120410416455883) (lf 120410416455883)) (node (lf 16443613413) (lf 8707809048879858073636) (lf 16443613413) (lf 16443613413)) (lf 3408153))) (node (node (node (lf 1206988891270283277) (lf 3473761) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 33538661834789) (lf 1062934181702803482) (lf 33538661834789) (lf 33538661834789)) (node (lf 7718215763) (lf 7748371179367729233934) (lf 7718215763) (lf 7718215763)) (node (lf 132507057856721) (lf 1098993765584617522) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14429905049) (lf 981891933230809140) (lf 14429905049) (lf 14429905049)) (node (lf 12684992669) (lf 1126034058066739316) (lf 12684992669) (lf 12684992669)) (node (lf 14564384981) (lf 9076897040647423164430) (lf 14564384981) (lf 14564384981)) (node (lf 135805189939383) (lf 9076743949046417866822) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14966579343) (lf 8043600158137004769310) (lf 14966579343) (lf 14966579343)) (node (lf 179226167328839) (lf 9002893888271801679880) (lf 179226167328839) (lf 179226167328839)) (node (lf 14967070935) (lf 127553684439066) (lf 14967070935) (lf 14967070935)) (lf 14093889002893577273406)) (node (node (lf 8560081976655523119240) (lf 9150512902146787754038) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344827939109294114947084) (lf 891789696731332620) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642281) (lf 1044926379994791974) (lf 66528037642281) (lf 66528037642281)) (lf 3326245))) (node (node (node (lf 1216014782356914191) (lf 3285391) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 16577405111) (lf 1098969579348983846) (lf 16577405111) (lf 16577405111)) (node (lf 64327672045637) (lf 882783596854001678) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255332403) (lf 1126034055449444402) (lf 8255332403) (lf 8255332403))) (node (node (lf 12416393353) (lf 8855148803294062952464) (lf 12416393353) (lf 12416393353)) (node (lf 12819292319) (lf 8559928836122088685576) (lf 12819292319) (lf 12819292319)) (node (lf 104576584825608357357961242) (lf 7231871359099246788634) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775325369) (lf 8560235117180634153034) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 160532187676709) (lf 9371927861033094037534) (lf 160532187676709) (lf 160532187676709)) (node (lf 57730333745223) (lf 9076707886164538376200) (lf 57730333745223) (lf 57730333745223)) (node (lf 1827037) (lf 7305658340891777351716) (lf 1827037) (lf 1827037)) (lf 2105597)) (node (node (lf 11068532865974057410572) (lf 9150566947541339553850) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 130306960629901) (lf 7453376395475658784780) (lf 130306960629901) (lf 130306960629901)) (node (lf 9150666052579048063176) (lf 8707773021182350671910) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391797)))) (node (node (node (node (lf 11208351879) (lf 3227975) (lf 11208351879) (lf 11208351879)) (node (lf 855780697969049742) (lf 909815644542287880) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 936862535504150670) (lf 8707908114877520871436) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 68726792478765) (lf 9224480013630762303526) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 97316511015053) (lf 3219847) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416524441) (lf 13288874054) (lf 12416524441) (lf 12416524441)) (node (lf 1761367) (lf 8560181040999756775438) (lf 1761367) (lf 1761367)) (node (lf 139104933028021) (lf 9002956971651933814852) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 102265185861787) (lf 7527091320773662916632) (lf 102265185861787) (lf 102265185861787)) (node (lf 2105529) (lf 7305649318299359805448) (lf 2105529) (lf 2105529)) (node (lf 9224371956933029609626) (lf 7453367395972985421850) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067032763) (lf 9224480033421971603530) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1035927981128999046) (lf 9150512894450206359592) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8560226109437932765320) (lf 9224479997138087886856) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1876163) (lf 108862657576996) (lf 1876163) (lf 1876163)) (lf 3326221))) (node (node (node (lf 110512261111943) (lf 3391829) (lf 110512261111943) (lf 110512261111943)) (node (lf 16174686377) (lf 945833995731091470) (lf 16174686377) (lf 16174686377)) (node (lf 14027432137) (lf 693632411296284686) (lf 14027432137) (lf 14027432137)) (node (lf 139104127590573) (lf 1107994367903711282) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14295670937) (lf 878296495806578716) (lf 14295670937) (lf 14295670937)) (node (lf 4094074909) (lf 1098993765584617505) (lf 4094074909) (lf 4094074909)) (node (lf 16577650887) (lf 8707908115977032499214) (lf 16577650887) (lf 16577650887)) (node (lf 66528440148023) (lf 9224480030123436720196) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 34636696870927) (lf 8855419025868775440412) (lf 34636696870927) (lf 34636696870927)) (node (lf 117111747322053) (lf 945830694041829384) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980353237) (lf 7748542322750639390746) (lf 16980353237) (lf 16980353237)) (node (lf 114852675792886373586534460) (lf 9224435013918372233320) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 128104984289447) (lf 9371765743541136310324) (lf 128104984289447) (lf 128104984289447)) (node (lf 1053962173263995074) (lf 7305649320498383061004) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 16443547813) (lf 127554355527716) (lf 16443547813) (lf 16443547813)) (lf 3522841))) (node (node (node (lf 112711552868493) (lf 3162467) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416622757) (lf 1098966830100152346) (lf 12416622757) (lf 12416622757)) (node (lf 12470512453668972429395) (lf 9002749776382260445198) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1153054011597390000) (lf 15570108466) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 117658348617862) (lf 927848738104918074) (lf 117658348617862) (lf 117658348617862)) (node (lf 4228341807) (lf 630578717978099720) (lf 4228341807) (lf 4228341807)) (node (lf 14564368585) (lf 738675004639838234) (lf 14564368585) (lf 14564368585)) (node (lf 9150697582724241866934) (lf 9003056051943247773766) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270365) (lf 9297996769550045495326) (lf 270365) (lf 270365)) (node (lf 127007083520135) (lf 7748524298456525225992) (lf 127007083520135) (lf 127007083520135)) (node (lf 14967038159) (lf 129752707727386) (lf 14967038159) (lf 14967038159)) (lf 140204578693311)) (node (node (lf 12550791341) (lf 9150566945342316298294) (lf 12550791341) (lf 12550791341)) (node (lf 121509793849541) (lf 1062926485121548300) (lf 121509793849541) (lf 121509793849541)) (node (lf 1621357445551554600) (lf 1125991174495420454) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3260711))) (node (node (node (lf 113809185431687) (lf 3482023) (lf 113809185431687) (lf 113809185431687)) (node (lf 1107989974287311014) (lf 1318962) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 119311307530437) (lf 1044913185855258638) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662547) (lf 8560181070686570725444) (lf 16443662547) (lf 16443662547))) (node (node (lf 14564139161) (lf 7379481334988652527632) (lf 14564139161) (lf 14564139161)) (node (lf 17114325151) (lf 9224011622776840503304) (lf 17114325151) (lf 17114325151)) (node (lf 138003542139083) (lf 8707610884998695272474) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854497302812229816) (lf 9076743951245441122378) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 98967590600869) (lf 8855220874082240544808) (lf 98967590600869) (lf 98967590600869)) (node (lf 99135754527527676485861384) (lf 115457848393736) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1826977) (lf 891802890870865956) (lf 1826977) (lf 1826977)) (lf 3219847)) (node (node (lf 12684992677) (lf 9150512912042392404040) (lf 12684992677) (lf 12684992677)) (node (lf 8707854109071898132620) (lf 108861046964236) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150666052579047833768) (lf 9224281855247157641254) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3350935)))) (node (node (node (node (lf 13356032135) (lf 3375433) (lf 13356032135) (lf 13356032135)) (node (lf 7583703085) (lf 1157554855733985288) (lf 7583703085) (lf 7583703085)) (node (lf 5436465229) (lf 129751768203276) (lf 5436465229) (lf 5436465229)) (node (lf 62129722466349) (lf 1044942872669356082) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 114908697043081) (lf 3391869) (lf 114908697043081) (lf 114908697043081)) (node (lf 1531963) (lf 1044946175029739594) (lf 1531963) (lf 1531963)) (node (lf 135804250415315) (lf 9224263827654508593166) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104664461493) (lf 127556503011396) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 119859250970779) (lf 6346391615862070296604) (lf 119859250970779) (lf 119859250970779)) (node (lf 9445588753034933305504) (lf 8707601867903835865096) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869909) (lf 107762474844186) (lf 6241869909) (lf 6241869909)) (node (lf 9372081034555501134010) (lf 9076843034835289964626) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 31338833174565) (lf 9371765739143089799212) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 8559928838321111941132) (lf 1663051) (lf 1663051)) (node (lf 1990891) (lf 7748542328248197529636) (lf 1990891) (lf 1990891)) (lf 3326223))) (node (node (node (lf 756688309946753158) (lf 3424599) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 3959857203) (lf 9529729038) (lf 3959857203) (lf 3959857203)) (node (lf 14027399313) (lf 8559982882616152113166) (lf 14027399313) (lf 14027399313)) (node (lf 8855504637150434525356) (lf 1062960569982206002) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 116560313417880) (lf 981891931620196380) (lf 116560313417880) (lf 116560313417880)) (node (lf 8389107741) (lf 1099005863232700520) (lf 8389107741) (lf 8389107741)) (node (lf 8120901719) (lf 9224416950041839468558) (lf 8120901719) (lf 8120901719)) (node (lf 13798732086666477846582) (lf 111063962566726) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 10551960982613844549658) (lf 7379454321087469649950) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 954875284611965122) (lf 1098953083654127624) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16980353181) (lf 9076707896060143026202) (lf 16980353181) (lf 16980353181)) (node (lf 139104664527037) (lf 9224471044914414518380) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 97318121808009) (lf 8043618185729653817398) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928820162635) (lf 90169349013516) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638257863) (lf 9224434976534976888868) (lf 15638257863) (lf 15638257863)) (lf 3359007))) (node (node (node (lf 112161729937549) (lf 3309923) (lf 112161729937549) (lf 112161729937549)) (node (lf 16443220149) (lf 891802896977936420) (lf 16443220149) (lf 16443220149)) (node (lf 133605361377491) (lf 7305658328797149446158) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986913395) (lf 15838576690) (lf 7986913395) (lf 7986913395))) (node (node (lf 1253401) (lf 1135020368882270286) (lf 1253401) (lf 1253401)) (node (lf 8523341879) (lf 7748263089678137262088) (lf 8523341879) (lf 8523341879)) (node (lf 14564270233) (lf 7748371185964799000602) (lf 14564270233) (lf 14564270233)) (node (lf 66528440393833) (lf 9003074066341757288518) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1319069) (lf 8043699237328807100446) (lf 1319069) (lf 1319069)) (node (lf 8486466154191170060422) (lf 9002902895471056437256) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 14966972575) (lf 134150754304026) (lf 14966972575) (lf 14966972575)) (lf 1153061709118423230)) (node (node (lf 15704899756) (lf 9298276005921082507318) (lf 15704899756) (lf 15704899756)) (node (lf 121509793849485) (lf 1125976880844259340) (lf 121509793849485) (lf 121509793849485)) (node (lf 136904835915945) (lf 7453376409769309945894) (lf 136904835915945) (lf 136904835915945)) (lf 3457321))) (node (node (node (lf 783713206245908614) (lf 3309941) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3825639449) (lf 945863684692525124) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206611) (lf 1107963581577969678) (lf 134705007206611) (lf 134705007206611)) (node (lf 1126035163149394130) (lf 9076689904751377694788) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 50029859676187) (lf 7527172381168909221904) (lf 50029859676187) (lf 50029859676187)) (node (lf 96718788214909369626001440) (lf 7231817306008113594376) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356819) (lf 9224119719063502241818) (lf 138003676356819) (lf 138003676356819)) (node (lf 69827377979499) (lf 9003056054142271029322) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 125356406571173) (lf 7379517376979811090472) (lf 125356406571173) (lf 125356406571173)) (node (lf 110514274869385) (lf 8707908112678497615880) (lf 110514274869385) (lf 110514274869385)) (node (lf 1810593) (lf 11006263332) (lf 1810593) (lf 1810593)) (lf 3416479)) (node (node (lf 15906349229) (lf 9150666037728258162766) (lf 15906349229) (lf 15906349229)) (node (lf 44535523139655) (lf 7748542315054057996300) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315742795) (lf 9002956955159259398182) (lf 7315742795) (lf 7315742795)) (lf 3473729)))) (node (node (node (node (lf 40134926016521) (lf 3195211) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702701) (lf 1157559253780561928) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 134149814779916) (lf 7583965261) (lf 7583965261)) (node (lf 13429734148749316948012) (lf 1107993268392067122) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 7674638256168252850312) (lf 3506557) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107355) (lf 1098989368410800202) (lf 12685107355) (lf 12685107355)) (node (lf 122609976631495) (lf 9002920913168100835342) (lf 122609976631495) (lf 122609976631495)) (node (lf 9298276040563618513076) (lf 9003074065242245660740) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 85837127663781805736280076) (lf 9371657643955939688476) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 7305658325498614562824) (lf 1728707) (lf 1728707)) (node (lf 6241820701) (lf 7453376403172240179226) (lf 6241820701) (lf 6241820701)) (node (lf 9372076526007534436538) (lf 9224435001823744327762) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 57727112241161) (lf 8043618181331607306286) (lf 57727112241161) (lf 57727112241161)) (node (lf 1486237360290627659) (lf 693631311784656908) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15906709733) (lf 9002920925262728740900) (lf 15906709733) (lf 15906709733)) (lf 3490065))) (node (node (node (lf 900812294652559497) (lf 3318163) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 7718002739) (lf 738678859909857306) (lf 7718002739) (lf 7718002739)) (node (lf 50033618231379) (lf 738668407570071566) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974385) (lf 1126010965704917042) (lf 1974385) (lf 1974385))) (node (node (lf 12282224793) (lf 1135014319756378152) (lf 12282224793) (lf 12282224793)) (node (lf 16980091067) (lf 17248977012) (lf 16980091067) (lf 16980091067)) (node (lf 5973385241) (lf 9224434964440348983310) (lf 5973385241) (lf 5973385241)) (node (lf 140204444672215) (lf 8560235114981610897478) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 105014032031887) (lf 7379481342685233922078) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630279) (lf 7453367386077380771848) (lf 1630279) (lf 1630279)) (node (lf 8523604055) (lf 9002956948562189631514) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513899808129212) (lf 9224480056511715786868) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 128104447385737) (lf 9371846809433940754486) (lf 128104447385737) (lf 128104447385737)) (node (lf 59929625469003) (lf 7305658327697637818380) (lf 59929625469003) (lf 59929625469003)) (node (lf 15503777959) (lf 9076897052742051069988) (lf 15503777959) (lf 15503777959)) (lf 3195173))) (node (node (node (lf 25840603766799) (lf 3309929) (lf 25840603766799) (lf 25840603766799)) (node (lf 34638307680295) (lf 891803996489564198) (lf 34638307680295) (lf 34638307680295)) (node (lf 1089990970954113218) (lf 8707610878401625505806) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255365235) (lf 16375513138) (lf 8255365235) (lf 8255365235))) (node (node (lf 10330573028833030774792) (lf 7600743184681767469072) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819325103) (lf 5682236760618164142088) (lf 12819325103) (lf 12819325103)) (node (lf 67626072694859) (lf 9002749782979330211866) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775554793) (lf 137452242026566) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 29140078370853) (lf 8043744273325080887326) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964805) (lf 8560199052099731406856) (lf 48933166964805) (lf 48933166964805)) (node (lf 761945) (lf 9224470999834437779482) (lf 761945) (lf 761945)) (lf 1056893)) (node (node (lf 59926672416781) (lf 9298059835337991585850) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323533) (lf 8560172032700990390284) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803273) (lf 108862791794726) (lf 136905372803273) (lf 136905372803273)) (lf 3195187))) (node (node (node (lf 927837191354310790) (lf 3277175) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8120639513) (lf 1157554859760517188) (lf 8120639513) (lf 8120639513)) (node (lf 16443416787) (lf 8560172033800502018062) (lf 16443416787) (lf 16443416787)) (node (lf 68727597867061) (lf 8707773037675025088580) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3959676955) (lf 9150512881256066826256) (lf 3959676955) (lf 3959676955)) (node (lf 1564833) (lf 8559982879317617229832) (lf 1564833) (lf 1564833)) (node (lf 138003676356763) (lf 945840589646479386) (lf 138003676356763) (lf 138003676356763)) (node (lf 68727731871803) (lf 9003074068540780544074) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 161631296618535) (lf 7600896320263237877800) (lf 161631296618535) (lf 161631296618535)) (node (lf 114912455598217) (lf 129751499767816) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105553) (lf 8707745998485074772004) (lf 2105553) (lf 2105553)) (lf 3547567)) (node (node (lf 130304812884109) (lf 725157614459142152) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858300559) (lf 9002920912068589207564) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941739) (lf 9003056034351061729318) (lf 1941739) (lf 1941739)) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p32816 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ae2018cf850bfe181c3b2876913b21dac4ea876713b61d6c2bd85750c6a18cc01882f50abe158425e84c1098a272c4df8911065e123433c80ad12460adc397889701c21ddc2b1886911e6087432242f580621dac3b385ff0c66181c3b2876913b2276c3ad857b0aea15b417a86790cfa19fc4e589af091a02bc05883d11222248c0a88523056e1e9c3bb87b1112e047439680f10a16274427184e515251e9e3b2876913b209fc0a887a701b50bd67c286070eca1da44ec876b13aa1d9c4ed875b0afe0c5418987c71246053c29182b708a61cbc17a827d04fe225c44f897d12221ddc3be88690f6a19140908423084a01044df88f3006a02823e3c76b0ece17fc31986351f0a181c3b2876913b227543ad87c70dba220c442888b0eee1de43be889710d61eb444c891102a2037c00c856311e629f610e84250c8922663b3876513b61d6c05680ab139626bc28e82b10e5d1f1e13f8279122202ac4d74453856e148c36e872f11060d2e44c889680631d943b489d90f8e25f413e843d0ed61d9c2ff86330c6a3e144ed875b1502272c53e900506961b7433f89af0062114c2b188f300363dee05789108ac715fc18a83132005114e3b58769142a11f47bd85e880631d943b589d504361da44ec827d1f0a181c3ad8019034a1f543eb87790ef621ac3d586450ac6108c21280df137e23cc018891086971d6c3b3876513b61da44ec8f85087a1f1c4be827d150229f44e5876b13aa086c2ff86330c0e23342bf857b0ac212dc2608645139a26fc4358453065e1de42ce87d50696069400c838ca00b1d943b589d504361da44ec827d0ece17fc31986351f0a181c3ad857f062a0c4c44288890ef21dec43587d70c8a0694212801911e6400e02780a0950319f425e851d0dba11ac7e9888294fb1f1c3b587670bfe18cc1d9863503ba3e143b2876913b2276c4e58a8108fe11f455c8a7d0cfe40067ff832c95031d944e5876913b20ecc3b389db0ed617a42f8859306b60cbc54082430cfe1a7c55f4a8195020c947ffc8091ee73e2c0b347c78f8e19bc7b94ffd9f3a060252cc7c5100f20fc40347c78eca1dac3b385ff0c6a0c3c7ff8ffc8eeb296453e81610f8e1dd41964fff8eca1da44ec876713b619fc55f4ffd9f8a26ba7c2c7650ed627543b489d90b8e25f42e185ff06260c3c7fe8fff1f0a07327fec7650ed627543b489d90b8a26fc2e3897d0b8615fc2bd85a91ffa0e527ffc7650ed227643b589d50b8a26fc2e3897d1ffb00bc7f947af8efe1eba7fdc3291ff3161c3ff8ff7911a213a7fac67f04b626ba7f9c7651f2723340014aa98cea3e4a536caa9014e29b27b7c3bd1edd3fc60bf8fef804a1f243c0c88d0f013e4e3b387650e2a141452647d38fa63e4c1a24fed894e0d627f5c01506b1070e113816903853f767ee87f486b30c6c1ac4a23885e288a7f4c3010ada05227eac5a3067921067ea85648fcf15943a288a3108109363f3824c9fcf254c2854fe58b4a05d2482c06300c224127f1c66d0b39288e197838c8da30c64214854913421b442c183a7099e0cf2510ca2114460c5a329c76b0ca526862928527067924361d3840c920f241c02f890c8fe71fcc17b46d188521b442c1495388b2116c33a850e927f254c0318061127d254e4a9805f13413f8618c833a8da30dcc20646cd8d9a164c3684fdf8efe21327eec77911093f6e2b287b11132210a7ebc5171fad079617b81e50fe61f6e44c87da9faf14e47eb4fd982ae14d4028812a9faf12cc21f856508d23f564218fd3913220ba424c77d10921592451c8a511453f4626a86f09f9f168c19d4fcd8bf618ea7e5c5e50de53f26338859c9f8f180c2ce4fc582d23f0e160825a9f8316e42ce4fbf8b3e16727dec2c1044e0c5a7ddc5fb0b393ee629987409f6f005c0014fb5849e06a40ba4fad86323eb27d9c3fb1cd93e062c38f8102fd1e4e3c9880e9f6301ac3e6c7cd0f2721f43c94faf863a18141d8435186360d423a4c75d0e913eb623e845c9f5721f4448483d8aca20f445288409f5307c40294863911a218a7d3c25902ed3e962bf83150626013c04e4f538ce63d4a7c7cf8f06853e8e41f88129f43172c1a24f9f82fe05947cecf770f913e6e07080b48eeb1dd44044f999ec60d0a7cbc7750fa53e563e983471f271dd440a4791911e1e427c8c4a7002a03527c6c3fb1f193e3e409883f0fa1274e3b587690b92172c4e94f8d8bee3dc67b88586904321f44104f8b8eea1f1a7c4c31d07a60cf27c2c76b0ece3e127c3c007000520ae41f882a9053219c4144f8583e618d27c1c5871f031f2c44788509eff066c0b24f538ed21d947a94f7d87823dd27bdc5890ed61da42bf857b0b6e0e342f84f799e821f7a7bbc88d0f79293652680a314e11e2644687889eeb17dc7b4cf6907453d0e7a188209ee71da43b3847f0d391f8643387e09e970234002807a93f316d456048238d5e27e23b9c8230ee63d2a7b8c8571ed60e927b7c3a31edb3d741944f6b907e208a7b4c8230b0e1dce3b988569ecf0e947b2c3471ec73d1440f4f6187763d7e1d1832d1ebb20747adc88d0ffd3d661968a809eaf2b041308a709eab00540014f5389521b227a8c00d00053d3e00280029e9b0eec1964f4b8cae161a7a4c587068e3d1e4288f45911e20323b8c77110a7214c2c34f4390fa214a7a0c88f0f95) (ReplayFast.packedGroup 6 0x9363b2876913b2047c488827f02a200bc4df84c10ed627541268279009e23cc10e856105e909e612687650ed227643b389db009a19fc4d7811f122209fc3b589d5005e26fc2e284c1084600c42bf857506260c241f98201064205740b4836f12fa206c10d81a50efe1f62026c7650ed2276408f891104fe09f43b589d5005e26fc2e284c1084600c43b389db0eb615fc2ba8abd0dba184c44489c30ef62064126836f009a0c841f9424d8eca047c488802f137e006400e856311e5047e09887650ed627543b489d9005e26fc2e284c100621d9c4ed875b06260c241988327015e02b44d78923056209e436e811f110608043bb815d04990c9e09887650ed227643b3832713b50cc613e81310eca1dac4ea876913b200c43b389db132e185455e83278cfe02bc4d7427d82621d943b589d50ed2276401789bf0b8a108c3b389db0eb619e413e85a10bce164c34f8327132e085c30a82b50c8a21a43bb88970e5e148c0588922864f09f42d087690ece1dac01785e70b261a7c2dc85f10cf204c4018876506260c3c18481c302d200641008f7b009b01043b2876b13aa1da44ec802f137e171426084230eb609fc36e88850ef2047c0a8879b12460134479821d0115047e02087650ed627543b489d9005e26fc2e284c10ece276c3ad8453023e184c479804f138509f633c813108c21d943b589d50ed2276401789bf0b8a1304018876713b615fc2ba8ab30c2a184c4cb89c3064e0fcc020804f00a223cc491811f04fa09e44be89af02d21dd2193c48b02631d943b589d50ed2276401789bf0b8a1d9c4ed88cd139619f4098833b1f9e16b455c41318ece1d944ed876913b2272c33e876b13aa00bc4df85c5006223342bf8575061e0c9c4e183f300820d241988abd0c2a265c027805111e6248c098827d04fe09e44be8911135e000c016801303850d262ba857f00621d943b389db0ed6275401789bf064e270c1f980410ed227642e288cd06260c3c5598615132e013c02888f3124604c413e827f04f225f448889af02d20734016800286631dac3b487670b421a742c985e6864f184c1918a7e806716b419e402f8eca1dac4ea876713b600bc4e1861300622aea017c02f00321d94466857b00663d5451140338eca1dac4ea876913b200cc4be85c704fa00bc00c876713b623343ad857f0af6272c33e84bd0a3a1b744418777105e11b41908f55071900ce017801900621da43b3857f0af60c4c1878033069a2af419385c3072a0734197833104b21a9a193c03300620d3455e8ab30bba0c9c01887690ece1a743378a6c864f00c40198193076600bc00c835b0af611841978a2314fe0c9c3ff88010eda1dbc3e487831fe600bc1ad80310eca004400b8349004a28d453189c900c605f21a6c02f003200c43b2876913b21d9c4ed88cd0afe15ec2ba831506260c3c33e867f139626bc1978a2301620fcc0018011002e027c0e18052806700bc00c80310eca1da44ec876b13aa1d9c4ed88cd0afe15ec2ba830f0c2a1f1c4cb856311e600cc1f98395071a010402885c312460d3408f867f135e3edc0e1434d8eca1da44ec88cd096e27341a68002823f1d9c3b289db056e148c3b589d5084a08740a9876913b21d6c18a811e82631d9c3b289db056e148c3b589d5084a08740a9876913b21d6c18a867d097a047e36e8883110a1ddc3bc87b10f36211408f80870aca03c4098805d1fd22522019c7650ece276c3e3876913b21d6c190832f139619f425e851d0066170c36e88830eee20bc23640338ece1d944ed832f13961da44ec867d06621dac4ea802f003218544cb8313061e07340b486a7157d00be01887650ed227643b589d50ece276c2bf857b06260c3c01985c30b8e25f40178a17072a073430a86130b62265c4e18169065e26bc353867f143d00be3b2876b13aa1da44ec80330b8e25f40178f928f33022c2b0c79b08371de43d480dc806700c43b2876b13aa1d9c4ed857f0aea106c30a8613132e270c3e380330ac20fcc020804f00a223cc4918153043a148c15b82f50f321ddc3d881208f8f1d943b589d50ece276c30a89970ed22764466830f04fa09e43e3897d135e070c3d3c013000500ce3b2876913b2272c25e876713b619f43b589d50836184c4e18615132e00c43ad831306121b7444287790f3600cc50a8563143e23cc2d0821d0d4e1a7417a8593040205a42f440338eca1da44ec89cb097a1d9c4ed867d0eb61b74444877b0fae22143bc879b0ed6275420d8613138618544cb80310afe15d4189830900660bd41f9820106620e140ae8ab9034a1a9c0b4897c85eb010402788f302a60bd220dc0310eca1da44ec876b13aa1d9c4ed875b142e2acc1bd83850066106c4358779110a1f1c3d389cb0cfa12f436e47a78eca1da44ec8031142e1f1c559837b070a29fc546835b08c21e9c25b89fd868a274619588999eb6202a3e3c27d04fe25f401a89108f4f00c450b8ab306f60e143b2876b13aa00cc20d886b0ef222143d489fd0ed227643b389db0eb61b7433f89af01ba3dea20dc0310eca1dac4ea875b0afe15d42b68645083e106c21289c3139223cc1f9808d082500ce10d821d12fa00cc479456180621d943b589d50ece276c19789c30c26285c1c28ab285eb109404540318eca1da44ec876713b60c3c1848f85006216ac2cf85a71fea)) (q (ReplayFast.packedGroup 6 0xc7c2bf856d005e25e47a88412805f26745548ac3133a00ac18f859d149a15fc2b6840b02f20c04187826f0cde1da43b38ab515822afc7ab86d7005e271c4eb896f0df228ec4e7845712f91e5e18f8f508f2b04e408b46c786c215ee231832a864b0d841924161849205821a7c7ef0f2d061e7d8818282f720fc3ca402b86260c3c2ca817b005616dc2df89d8805700ac0bd81870c7900ae4ce892b00ba16542c8857f0ada104c015896f12f22932015c591125601741808313041e076c2b6857f082626742ca85930af6293454889f90056043422f80c9000500ae180830f0b6a09bc0c48347102620fc3e88301061e16d4137892b00ba0c4c10787df02f6064c3b4876500560d3c18a86ad03022992015c92b00ba165401580028af727540bd434f92b6017c480431592b2017c47f41898ed21d940c48823005d062635586b3138d05ee0bd85b9156a05ec18a81890c790c560bd857b062a24ac02e85910b2a26740bd85bf0ada15fc209834f12de25e47f483ad0ed6075c4b58fa500c6019447388e30b9223822bdc5bf0b7216542bf857b064e0e4a0bdc92b00ba0c4c180820f02f5171e36b86b8869f1dac491834f0b96171c4f6434f8ed61da44fb85c913dd05ee1a7817b0b762b020bdc17b069e16444ce892b00ba16542bf856d149a104c4bc896f12da27e455a417b94ca0d3c2c881db03ae2674495805d0b2a15fc2b689f9149a17042098ab502f61b1c4a4898d12de25c20bdc5c1149a25240bd499b833e06024bcc50307611f7e4cd87690eca26ac35689a8869f16440ed834f14ca1aa4180830f04de1da43b5804d06b616dc14b899d0b2616442c48767155229345488ac314e2197c1308979091e0d14406888f0fbe0904121869f1fca2afc1248a5a92f300bc4ce856d0afe24ac02e84130ed226344b789c50d56271a1a7c9a714ca1aa4180830f04de165455a8a7104c225e41a78002934f1aa42e0487f90ce21fa449c867112525b63b5876912da26a42e389a693b3072c4e5c00b000525c64b889229347268c4fa496b8ed225aa0bdc56d0afe24ac02e84130b6a16542c88ab512f205ec491896f00c601941d683b11f4a043447049238ed61da4491498f83263e024b8c19f1f0e286a4b7c9cb152125ae4b7898f12e217144b549d58b2a0c4c1878f87039527361dd8f7493970fec54d49c982ce1ef62c38ff70f7926fe7c7818293733d0440049af9ff20cb24d6c4e51ee126962fc84e50749224638387718ee222424b7c76b0ed225ba4bec00d12f9268e4e286ad13e5267655680a714e1265e7d18346931f171c2e489a492df26b44b785cb134526362ca85930a06117a4bec13901a924ae4958a3a90ab21542c349798ed61da44bc89d31372171c4dd49798ed61da44bc897b0b8a25da4a4c5950afe15ec7c38392926b3e0c0c0492b801a18f2491c98d131e17144c2491f801a04e403f49119f06060a42cc8590b0d24364288586919b123c1a348a58cbe199c539489786c20ca2445c5871e8e0d0a444c93f11f1037e0a7827b01bd2216114809c9107152c3ac487b8aa212c21c8c0ed01710e3e1c78579072121c6213890c90db10bc29385828c871d8c321486b886e0272419c2130c811a6634c852f0e7920be3b3828d0d1e1bba396c2b70e591e962f787a48837168c20d48198b520ce23fac4c90a9e10a42c1479986160bec3cc47ed801a01da290c4b901b504860a980450a4204823ecc14f0566010c09047d78cde0c7c23f845c8c7309fc26285650c72036a3e9c7d303010cee19b833b0b520fba3e3c20b03b5086e10d832a8f5b19cc3d647b781c200da3dac3d300a91ec6438879f90961e7a015c76b0ed20c542bf8313013e00ac014804c81bb054406e47ad8ed21d942da86c88f4319ac2d0872f8b6a16722ecc5d90b3919f6291867d0f421cba36ec4a7019d1a9e0a8827f098a036c35386dc8f53148c15b872f023a1e8644f879d90961ed23bfc5b70729040e3bf89351256040c48f477f8efe254407b89ea8f3316fc107477f81fa03d44b3477d8b620cea057c0af007d030e06180028ef70bdc06e87f50ef3221c3d447778fea0bda3bacfdd05ed1dbe0a8879888a70544445877d08a51db63be88328eb71dfc3f646a791161a8642587ac8cfb0adc090463d8b2a000a31cc7a9110e2112309c461016917c63bd879c8bdf22943db4575863216a419e4563911e21ea2b0c0e101a500ce18c80328983296419544bd8b5e05d2019c48b006511b615481da88a71eb406d442386920ca220dc38506710d36196834994b20592198c77f0f410c9e004800285eb3d1c2c3427d8b5e3e9a13cc5871e860e82126c329043729640b141318ef621b208fc63d0b1618e2026c5f10b1217ba018c6a70b1a1a82017c7650ed6275401789bf08461da44ec85c50ece276c01889970c2a1d6c10b864510d61de43d4811f122209fc0a884c101b500c63b2811f122204c43b589d50ed2276401789bf0b8a00c43b389db119a15fc18a8313061e0c24026867f135e09344e18613156609e410080b10436000c02a80190042027c4be800f038509e63b5876902da05a42f8421b80621d943b589d50ece276c3098a170ed2276401789bf0b8a2acc08f891104fe1304211875b06260c0413c86450426086c10e899d12fa23cc0da808d041d09e60a8841b10d5) (ReplayFast.packedGroup 6 0x161c4108fa310e9401e0529005814e34127eac5b91fa9400e07080b89fef0da41a14ff59a7a3fce0518e449fdb09740c04fe987f60e827efc36315fd3f760538c6e9fb312441a24fd5835a0632184c36d06113f460c082611a093f3e0528c3a9f97029c5c84fc58232012a7dec43311093ee61ad848f06ad3ede13780cc9f6311847a64fa7870a1fea27bc4a712460d5c21484f69f4b118422e44f786ae2aa41bc84f69f271c7438b82e90ec93e1638f8715057e1d027bdc2c50e813dd614386ee90eb0fec43a83429edb0eec7b3c8530b0e20844038f538746136c7a94f5988fa1fea7abc48f06893d4e22e8f4988c20cb24b8c3f512e13d1e2538aa89e87168c1ba83389587141422e4ac187420fd44914abf894e0d5a55ec47908b921f61ad887c9567123c5594abb8cea117255cc863109d2ad621a84cf071513de27584f70b052ace26d8aa8955b11ec22d4aa98cea117a222c8530b0e20844038444811f023c02941b38b7206ca54dc58707f6265a0d9c1b304ca063a549c4310c9d2a46215864e951b029c61f4a819f460d1253fc6ef009929f63368a738b421672538c013031929b60528a65814e33ea531c3290092296e3c78808920b00541ac835707ea0d6c4824a4d86ee3f8238dc37106a91c6638d85970e3128ee0cc8162946b109c19c4a2389b60e9250fc35b08c21fea50dc2610305285e17a8344942b0eec13c49f99ff20c224fbc24902cd27d618c85a30b3927ce0cf8f80911b0d841a24445865a11141d147478d721ad43ae82d7111a1d1a4f7c0a71c3527b6070803c93d70da41a249db84ba064c0c749d986da2be24ebc6d70d1127561fd8f650741274e09c87ec93a316c40bb49cf8866027a4e3c4d90171271612a817693570f8c19e49a98782269e04180489347090c35149a186c60d1243ec87d06a926760d18162931b029c727497186aa0d6c194495385921d02399c66d0e661c72483c3bb120b3db41d048a78632000a447c0a71b91223642488a6910f1c8431f861a910716c419e487d87ea0e8243ac3a110e70d6c438c3b3067121be091811490cf0c6c7aa486587820e8242ec0a71b95212e1fd83468cfb048c05d46398c8204c4421433b86320cea0a8c1510c71053e0a7867c907f0c7c4a947a9829e1ea241cc905120d037e25f80de90671d8c41946a78ec21a9a290c1510a411cb63af872c8ffb0a247de47698ed23f2a08ec14f02391d163ae87448e8f1d743a346db8ec21b6a045c1530115021e0a980868c8b1d8c32240db82a2036a06cc15101b11cae3af872a8c831d8c32040a98ffa02a23f7c84b10711f963f787e48f1f1fbc3c747878fde1e1a3c6c83f0f191e1641f8784904f21bc4134837910e20da418c8871061216e433887490af21f4432478b90fa1e2a426c88f10b91e0e4478782908f22344394845911a216a2c3c8570b0d159642685649087211c2b247f9908a15923fbc8430ac90bde3fc82f68f471fdc17b40a98f4602a209ac14d026904de0a681368113054c04447678a9221c23b2c76511051a663b3869892df1da47e8488582b62212435c15b10d5206618c881892db1d8c53e4923802a3fb2480c3191fa9229618c89a083870a240e147fb86323f3a3f8c7671f711dae1448fc48143056c050409b82b6026a04fc15b013d0ce618c8338813b056c04e412b82ae04aa1d6c31d075919463b586508c9f1dac327464d8ed61932325c76b0c950cde18c8336867b0c6419e445b863e116a22cc31f08b10cd618c833486af0c6c1ab435386360d4a1aac31b06a9117618f845c87570c741d543b1863a0ec21d7c31d075d1d063b387408de71da437947598eca1d62378c7690de11bbe3b486ee8ddb1da4376414982aa05223abc7650ead1d563b287548ea71d943a947518eca1d4239fc7670e7d1cf63b3873c8e771d9c39d47398ece1ce220dc31908351f7e1638fd88ac3001c2b047d5910e1f523d6c2f70aca3f7c3fd457f8fe20bda2b6c2f70ffa1fea236c13900f110560088358881f066c0c0430f861e103c73486691e55103e33286671c910c4e2fc849109be3d9a187c6610cc6197c7254189882a15ac207402b805626740c484a90f590c261dd8328831306243018aa913390c0618f80028313248c548899d063e15fc2b6831306120c040c4860512da104c107897908d906262bf856d081625b451d896f158622943ef8301061e09bc4808189158125b63cb899c92d70d0c4adcf450f7d25663de8162909f213c2c3445f863e117a4a4c4db1ee106260c487690eca268a495c5ff03f20762015c02b14ca248e47f899c9203123c7a448ff863e1e9a473c899068923867b183a48fff004c06a402f8416003c0c8402b805600bc2c5899d15522b0a015ca91005629344ce85030ffd21461b0882393a20d0a3ffc02b005e163c2c6858b1f5e0ebc22e845f07ea0ecc2308333091e0d1c405888d0ffe3d62406c899065100ae548802f101a16343b4876500561b2436580cb1027163c001480d933a1f7c452858710a2223c406817906020c3c137857f0ada102c409834703122b02409c96f0f2e28ea3efc5f915351f2e391861a805f00bc0158f53133900be0178603158600bc30285f3149a22940bc8301061e09bc5488ab51eae161c428888f101a1f2c0c089d306860d144b7848f12fa28ea017c99d149a))) (q (q (ReplayFast.packedGroup 6 0x1b728d6c6df0d3d46ae3918659157146a606d87790eed469e15b872aa34b168436f85eca34707740b34a0d86da0d8450651a187b2047c38783aea33f0a24140818ea3170db436b832b231617428cec037007a10dc4424a63877a298a8cdc03d006e132421b8582a333088411290ce8c8708742128642a32f0c6c18e842b08154656210851b0ff106161418221030a072a8c9c00701a9464617081490946153422f518f899e131c1ab518d8a56143234cc2c50d31462e403885ea31310141d651878b7217aa8c2c5bd1f91460e26586eca303004c1348190a2ff10b48bec549082545e61ec81fd00ad0fc60c782e5050200aa142c00922f20a2c14283f102e945ee0f881d8a2f300dc4359090a2ef0e541ab517598e645ce71c83fb1c5545c6177916f8ab205228b6c5290e7d45ae21680a0a24f073c893516983b2076c0f781e904120c5a893c5a5224d458e0f89162a2cf16948b2c5b51275458e0eb81d9219a45028aac53322a945860f881f307e5457e302915d85da0b8c0ed50ff8c0a0b9487f515b85da44728acc7190e3e19b43a051578b62181489f817702e6076415c9144a2ab435439f9153857e07628a8c60511070eb42d88883075e0ce426785490a4a10a42c1486d8a8e21b28a7c3bd065145360f985ab0c7545060f89093227245040bb514b8e461a2a832d0650e55452610181d6a28707640eb817302ee44fc15c9142a2830ae48a05147854e04528a2c605220a075c8a1c2df2283088418b513f82ee0a240b9513d837605d289dc36d065144e60f89093051205da89bc083004944d621a8650a25706ac8955133a2420092898ce2706c6385a897c52d0b0544b612a90d2a25705cc1608174a25312bc0695127835a05ca892c5ff03de07621f8c589031d0fb61f8857307d9448e36586d309961bca890c7871011447e1b18328a23b15543ac511b801206c40c55119a1da174288bc5490a9e117a88ac5011551444e0ed82bb03ad444621c8231013a41ac327486d899221b2887c5ff0b3944360fb910b85420762884c1f900ad0dce1e783730b05440e0eb82dd0506440a883c1db2206075a882c60503b1440e11382bb062d44060c6818b0b2243fe16e81daa1f3003c87c50fd82b6056400481ab006d43ee0ad815521f3082c03b505f8b76417a87bc3b3065943d631a8637058a43ce299873ca1e310ac1128650a1df0d842e7834321db3e8c42f50eb8c6a43a62188650a1cf131c872c54f0b05438e28083aea1c33d047a283450d5e060286fc0a121bb088c0eb50db89961bc286cc4a90ce6116a3b4c2910ed1435e3ed81e6842f085c320504b87a2412a86ac2c90c621cfa430c19f0ba221840c045dd8992135c06945d98bba1762869c1270165417e00a905ea1a3136437950cf8b2a163c2f44abb8a022aea866c1d705be0762865c5270a5a117280ac05900aa08a404f4fbf8bf63efa015c02b202913de01584f690db00ac43647f580561fd2368c02b0da11ff601587fc8b0700ac2c1431780560c5a864c6510c960894863c1ed03ad43161d990c387ea0eb2343d08d0d0d428614b81da8c3b187430d81dd07664282860c31d1ea924a6499896481ef03dc49450bf8c0a167285ec80710ed42ee3458f739ee621e21a4c349065527861fa83428fcf151416d87e6927b19d47e3493b8ce23f1a496c92d12ae03d44f049178a0a044207ec917127a03f449d50b9811a00e23d9c603054e07622f8c5f10f6542de26f8f68a16b067c0bf50618cbe161a4f4c60320c124ce4f480f5126542ce2fb8278a1631ef40b250af877a09e2856c807065542ae0918058a1530eec19488070bee161a853c1dd15732ae431050a58b1e3d52851c5c902c542860ec83af052e136c382509f800a0c0284ec1990fa5426e28183ae92a31be44a8509987a60eb284bc47f08b542561fd8f98a12707c40b95091801206ac01e508f802a0d52846c847109d422e2458fe0957f002c55f47bb8be21eea844c19b02fd421e0d58172a10b195c2c3508383f20faa840c19b20ff058c83ecf9d02fd21867cb8860a0f7169c2ce5079854e24aa83bc36111151ad636b86b4a0eb129c22f5073863a000a7ffcfff0651171e32b85c6a0e30c6c4e5506f8cb6118c227506d80160d5a835c5ff03f2075a834c65d109d419e2d5859ca0cb0d2c3fb50639ff20caa7dccfb90ba1418615381daa0bf12bc1ac402b90ce00aa82ecffd02c5416e7a08180a0b3243442685d0a0a30c6c7a84f999f320e823cdc1ab20a10226044827f098a1e6c3bc80dca0af0ecc13c505586c20932829c5fd07b20eb2828c009031920361b0880ca09f22641a1480d901a0d0a826c0050075412e2fe83aca0930a1c378504782560b0c05c50458a4a143a821c1db075a01d481f5041844a193a81fc2eb029140f61b98fe0958719d456145cd8dae173281dc07f00f240e611180a0a06f12441a350359a22028c70a498f931e05ba819c78f104940c62f286a2a05f11f4441502d84c20602815c0a3160540a60518d16a04f123c812c46108b5408e24790218a0a2aa280fc3f5068d40766e0901b8146339a80cc4db0fad3d4e1dd8f529e8f14147a34ac187762b0280bcc37014631ba80ac2c1043e0c5a7bdc71f0e2e14a47bd50138dae1742808c4630d15403e36b8686a01b0f041dd8bc4a01708ac327500990a6) (ReplayFast.packedGroup 6 0x6400d8939030a170c2f1896d0bc1016e06f86a10e0203d40898045004205540ab82d102060b3c4a082cd128e056c47282ab0112181c02d85e1024203f43178155117615bc17f87570eb21b1449d4121884a010c0f387dd0fb61e7c434808b0c8a006400d85c3030a24e202dc155117615bc2c0831105fe189c328875722ca1d62022c15b02aa037c35080f511ca02240ab87630ebe17844b286290c56255c02d804513f5044e0ad815501be1a8407a88e5011215bc0ab82ff042a087407e85e10c4618ac08987570eb219c438e411382b6055406f86a101ea239410e85e10112055c10a80fd0c5a255c31589030d2e0aac30381130e5a227c3ce81208043055406f86a101ea0aac380814b02ae0c1c2bb80210aba157c25c84bf098a130c4af895d0ca625548fd88a9020615b445086f50df21a3439e402182aa037c35080f50e020224303815705ee09cc13f8277128e194c4a191f50206108434b89030df21cb444f889511461a3c29f895f0d86008432185e08d1f056c0aa80df0d4203d4472814b109210943a285e10d520082210c0890afa0c1c2bb882f0d1e475c39e42f782b6055406f86a101ea2394155870102961e8c3f982f702620074210877b01be1a8407a81551272255404486070b020c4432085e10bc61942210c15b02aa037c35080f511ca0aac044860702ae1084212892d0bc218b407e804321ad1a8606f815501e625322f0c15502ae24bc07a89608043037c2be830d0de21c040ad81590bc2177c01f86a11432006c01088fa8d4305540ab892101ea24e2329c0df0ca6279a34bc0df02aa055c494469583e60752329c15502ae242231cc5bd0b39185638e87190ce244722f8c6730952117a28fc673094a117a1a5c21d0c810b5610e84250c710ace2fe83d9075d0abe23d827b8cde117210cc66310a5070e2f8808a834b06fc0b941518b421b7c2f341338b421b7c2f4412f8336415208dc5f52355044e08986ff0df6259a089c951129903de3ce811c81bf05540ab8113149502260aa81570226292c06f81050111037e044815502ae037c07d891881bf0404044c94f0b020c440d28159129e244c06f89e7098a09fc10c88d102ae249c0ad88f502aa2534186814b060e15dc188821d084a03dc499873f0e8219b40448133055e0acc08d89b113321dbc34b8019003626040b481c3039a16e47e3408991a20564489815b11ea05544a6815705b604bc16c82d5020602244cf89b70e12006400d8185130104ce10e91a881ef0874262827f056e03dc09991a881ef148c212815081bf08644a781591226055c493815b11ea05544a680f70afa0c340a583070aee47dc06f827b04e609dc4c089b71362194c8fa89e5020610942a2834b0e821bbc3b489330d52277429184c30fcd0d2e0ac891302ae249c0aa894d029619e434a868f13c624cc28f84bf20c908664a7858106221d8c0d2c64f13c9037e4a791ff23ee08640ac891302ae249c0ad88f502aa253407b857d061a052c183857706220bdc3f987770f3e1a8400e834b0faa27748fe89810036037c4f189630e821bcc49985c30bbe148c39681a513ca05742128615011626640208200a3fb253c8ff91f7043203dc8fe51ff82aa25340ab82db05aa040c8fa89b6a3ef055c4a7892702aa25341838577055e0adc4d891f7126547f60ac891302ae249c0ad88f502aa25342be814b05ee1fcc350834b003a27743b4896313c612fc06d401d8d42130c00e49638cf21a3449985230e5508660ad88f5043208744c0865313c922a62be815504f609dc49c89430d2a1da2450c57d061a055445488a10e8a1aa437786790d1a258a8fdc56f05fe1afc3ac51f982aa055c16682d1128e47d4081477b84f61dea8fbc68f0e81190e0aa80f502b62394155857d061a20bc3788f75120625942e186790e5622740988642a3eb15bc17f86c10eb147ce301871c92c71cac4b2401d803a03724a7c0f9129d1dee00d82190ef51c262b782ff0e121e843ac494f82aa055c48ec0ff123920de3fc8837092503de37a856f05fe1d5c07b49318f5e036a484c93101ea258a481c0f50a462592380c15502ae056448480f51205194e2c083110bc2194a07bc15502ae040c2bb83070dea1cfc37c80f702aa25340ab80f3124d1be60aa81570e021bec49440f782aa055c37c80f7129d47c6009818ea3df463c2c14dbf8cc619746df51ed843e0802399c5270e6545de8ed9176a3d70d8450b51e9841606328f3c10923cb14ac09551e38c0a0eb28f0c28d0d2a1bca8efc2290141121e269848c890312042438582a3bb0f441d751db86ae10a41ac460f8c1e1a2a8ecc66b20f5475e33885fb0e3d47561d784270761474e1e5909aa3a317ec33687310e39473e29383eea39b0db40d1899d0b9e472e42687bea0db0ddc83651c988c202ea8e3c31d12f2140c8e2c59708bd1dfe1068207062d0d4e2b4856b06b21dfc1a951c383ba0a5c0ec51c18bfe16ac8a151bf8c023e12873c4270cea432c33a8aa921ce11728dec32907360d0a8ddc46f0ff546e6239849908b11df618c877ca36f412c2a483ae93eb16d44fa51b58cda180c398871d0e2e0bb43b251598c0a0be4152915f22b146c60f181629f3b3e740c14a87a3622a1a8d9c15b02aa00442028078a363140c520507d833241f451d51af8332093236ec15502b2)) (q (ReplayFast.packedGroup 6 0x218c44981670c2e186430e491d810e090c347c70b0c1a1a3a384c58b1456318c62f8421157e3192307c0870486183c4ae90430e12167c48e83f520a625242318c5b194632640cd836102ca1efc3e28f771e8a201c8de884e9293318c64f8cb3117624be0cd90b0923b24bc2318c5b123a328a497cc63196624760cd836112d60592384c95d08c21c2462d9011123a1e74081825b0516028c05a8123186924764a4892e8e13029c808460f810e090c307859f0e12310c62b87e7991e066c835816504062472384c59f048626643848c5b0f3e328a384c59f04861c243cf8fdc8c1f021c4cc8ca70486029c63a860f18e11a3e2c78f8715d1183e3f3868f0c1d0f7e1ef809700ad0f9e1f3812900b141960c4843aa0ab049c0fa8052a08732542318c8ca02331b42318c74a01f15e47aec3e9202932d602c843300a5328616e83168e030f3438043538806127c1a941cd8b1a16240e641918e1e06420e6c495231e116a0c8c2bf0e79031e00980e101c6031c0c781910442073262ccc4b139a31124fcc5f706c627e262ac4e51ed130fe1d891d521c930e60518c3a986700240c741b18362063a616c58d08b930ae2c6845a957f17d43f34aad88f204a405d4a8d82b2055c0594a4b8446027a50cc2ed0ead1ce62948738942b12a436749fb86c62b9a4f3c1290919021e4b6808693cb13841d149dd83ba0a5c88249b7930212324bac1b5007925b62c787a6810f021c230867d1876258e0518c7292bb313c2318c46929321647c5858b033228ec4948f8091d3066401346979866028c635455592da3162043c69712c61554626858b18c2327466089490bee32e40fc906b219a167c1078c731962089411082230492066c4ba808711d125262c489490b3e32c42c388070656044c1ad8abf15d525263ee8cb88d2f155434b8c4c8dbb123c4a4845e8d2f2774630455592c6155436e858b12ba167c82983fd0d2d257651c858b197217d42108cc48dbb15542c6858b147225722aac9e50aaa33142fa89b7197115562c6858b0dba14041d891d50aaa104a4f2cc930b0e201c195836312662baa4aec9af07660ebc1d684e909ea0ff42c1849512b926c61b1832a92c7258c4d88c4d214a27724f1c0a718e5277664e8cc119261f7465c859f19621e7c1248c7286f300541bc849b06ad275e3e281648d2f0acc1ec892b03f241ac86490cd041e047c34b830501bd26c64d88ca6936f0f6482982b30a92104c216910893630c842c580a5187619f40918981133f123426980b293332a3462349818a4a14b41d7497981da00f24b6c7dd18bd259e1958f5d0749259613085c692c71c2462d4961996a167c65e495f89322576239845a917717dc65d859f20d632cc101819b06c222ea4abc50108b92556405834492a3035c013494f8932116a4a6cc2d014631524a3c93315cd250e19588991fb1250663880a3187224ee153850510dd24e61b189fc9267163c7c3492f8b1e20ba496c199147605fc494c1dd2291249e61580a3187d1086280842121ce0ec2490c5250b0524763df8f412111246640385f90b0d244e64f87dd19752426005837b06ad240e0538c6a91f712bc47ac01506ad2396252845a91a30a9c38f48bb9f0205fc3e888a99f46201c8de48a182ca1a042e8489d83362256124816490d326e419548498ef61f72417cf8715c91fce124860d8fce1834307c32d101220147c5885b0c1e059a306c6110c1a42ea3f3c85510b226bc42d8f8b0d1618640b347df84ba0902347c6110c1a059c347885b0f851f762fb83bb135d1f6e124879e8fab31646328c5d0bf21ec61b090628f531ea42fc85f519351ea665085f7197d1e8e64b85f519211e7e0cd836106911e7665685f519491dee23090d88eef1f7c3b7c1d90ed343341544745814a30ba396c0a718e91c2e1b1819906911c260538c54820707d4081470187ae160a37cc86d07611b76280842105660f5c8df46c587660eba16ac15305a91b0e2fb8a1489ef16dc27b428583560a12350c15323291a5e2fd91a08d2b0b7c8a0437386e20dca347c65b20211a3632b900e8ca7181482146458cae275a0a7c2b7029d08763378aac810f0874043464387a246da314c2092201189e8ef90de8c471d7c3d444258bfe1a521a5c425069505462da8150826716d409945e18a46469a2b6c00f23d1157e2fe91dc839316b484541c783920c2c0e3455d870246ea29fc1f32381144e2fe91d28a23180c88644218c02438a1e3c31f12f10bde30283ae81eb004c07a40898b56022202dc2e300b50bce26891e085a3005436e42cf8aaa465a166c29321a10aae29990d4853718140ed41fd8b620ce20d9c0130365079e18e90be830b0d840a5d0e10ba1048626d848f08bd044e1b6832a820b0b24297873e8207180c88541018a360f1a043c425010e1ec41a540fd8a26159c28840f58b7a09b40c840df8a521cf206ec2bf0e161cf2044c1fd02e5016e38980458a961d5a010c56f05fe16d43ac401d81be0074082801d01be03ec06f801d02aa055c0808918803b055c00e892701be055448e401d81be022430381550d421c0407a8113008a0084179829b23f2194c262805b0d2e240c396889b0ef2037406f86a101ea05540ad88e50e02044c022802105e60224303829b00b6240c34b872d113e00744aa889d02620b3c4a082cd128e) (q (ReplayFast.packedGroup 6 0x48be36f86c8a45b180c0ed522b87ea478a914c4e50745489e36f8177244b1a8c082c1050d3d3f5618b877f0546074a3cdd12b0f3606ac843818f02ea087c172919f062d0fc633186671e7906b67ea81ad02ea0fc40b9522398f2196463a5163a33e00aa45dd16303e222ea86dc6a50d3a0a3486d52219a82197c6a14e499c92195c7234dcf98ee197c63c4dcd9b9e197c6e6521f9a12487632f8d0aa437398432f8e62a4333ad42cf8eb2a42f3afc2cf8ec0a3f336242d28ebe9d9f47e42d785a51d9d48562fb8f60a42719a432e8d890b5e3b12908c1dd0f65483e3308e3ca41b33842d28d4aa41716342c484af0d9d06c613281b0947b0f140f18a3ca4130eec2fb887ca40f17dc6f444098812169c2cf8ece88133b2c2d08ed6880310242008582a40b3b142d08ebe90fb201c7b5887d0651480e28382b2a403141c1d750a38336428a468d15b11a147fe31791f291a3141c46851fd84923b5a8fdc6651c6147e66c585a11b2147de36a87430d9147768ee85ad0b5235428fac231045e00ea8f4c2870de523861fd88e11095325e64b8d7ca3c3123c4254f858b1a162c7c24843908616c42d48d9a908739fc2d58d7a904f209c42151dd9a32169c68a51d7a3ae3bdc2d18e82a3af16842d68e7c9c07380c2d585af1dfd380e6cd85a71b3d37fe70185a51bfd380e7018cd8a37746ec2d285af1ded380e2d08cde9bff16bc6a44dfb9bf6169c2cf8dfe9bf737ec2d08e02a3a7475c2d591d2a3af3bcc2d28d9a906320c423551d38b3e36628e0d1c10b3e168477f51c19de6169c77b484188d62ac45578840a37f1e343e251bb9b3e16846cc51039a6a16846984db59b6a16ac88151b78b5e16b46684db599a216a466d4d7f9afe169c2d48d829aff35fc2d68db49b5746dc6d585ab1e3946de2d785a71b4d46ae8d58dab0b623a3a8d5c5af0b5a35f28d4d1a91b56169478a51a98b5e16846d251a7981616bc5d94a5b94b6012a8d0d1a10b4e167c72851a19c9a168472c4be18b5a169c5f05197a32e169c2d48e8ea32f3a2c2d68f1c919b0fd44665195980a168c5ee5141a2823a3c2d18f14a28316842d68e88a23b14046af510d98161684602510b975a16c45e251038b623452880ccdf0b6234626b9ce170b6235ca873c58d0b161ecc15389e90a0e47b4164871ca1af435c42750e5858e07623f8c5af0b5616342c585070f660a9c1d781ef0fe11dc63b887c090d700dc435803ca1c70f1444b4a5994b2447a86fc1cb02dd435e7ad8896a1ab19743338f28a1a3141c1d84cb586c632d2861c3b321860d0a85fc343218a225a85dc19b0b161f143e890a382c624a4844508b89f6104a827c08d00a506ee0dd9043849e05ba80bc6690cb63942808c1f10f653f7604080389ac7162c2c4820b005e15b488187c6996b413c88f4cb39ae6067c6b14c9f9b6617d46de4c978b52369a450c1a31141325633486611c3d324e6c085a91b65323e1b1834298c72de42cf8b7e98bf0db40d1824c947b161c429884f100e215c7bb8a3d065127867a289e098bb182c2e74c5b8cb619a463a4c598ace15cc2054c5786c6208a622c19b03462c8a55fc5f51e351fc63f8871c947b428c30f4a3386b60cda4fdc3611eee3d6c4228163112e185c2e749dd8f9242224e7c1eb03b12666230834892d715248224087a14a021a4aec123016925362fa884e929315cc2969014928f0ec41d685470a4e14324a0c223124f014c4e78058810f25b4043491d84b60b0c05a491383460d2245dc15702b6014a3d6c36113f51c1e16182c1196a1c1a392c5f51ff11c1e18282c30582027c0294697875a1524286461982ce184488f460f832605922aac0a7194d065e16082b92209021e04382430c1e15542308619032e310c62b8c8b0e4a1c1c64841978c3216341218c61032e313c64f89491176167c427858719763d6c7b58f52832f318430c84610f5a065c34b8ac30b3e090c8358203122605940cd901692271efc7a09089202d1a5e2c6845b08ba151c0fc892b05721a5c287810b10a3096c14580b48d2f432c2958058832f1eb42308197158621444a085f70d2d21463d681970486213c7bb816703ba162c0eb90cd0206096c16bc30b041d065e23384650b1a118422e84db08b6123c121858b0f52213c42a88590b0e3ddc4498f971f46059c0b2834503ba06540cb835d05ad1f9e02987d588660fa216bc3470f5207640eb82970406060c16b8cc48f831c8c38247ad8b1a118422e84db08b6123c3d68ac3124d1eb66228c530bf247ac624859f18b11e8e2fc91ea8e4b163422e870989b6273230ec1670c42215c3e046198b1a118422e84db04861404626861918ae325430e87078b3e1f9a30ecc9719221e8c391884f10aa3ddc449816713ba1c1230cc58d08c2116c2478c4d048618642cf905307ea31841a3880b1eee05940cd8cb08c33118430c861d0d1f17d465c461d8b1a11742808cc48c33090c2c6845d0a0614044278f7702ce07742c59105219a0ae415442d78e0e1c14391875d0a860b5c3928a330f59155664980870486163c30c8c4d0aaa167c30e879f0e163e1c573461d8faa07e43d9894c8aab090c489868f0aa91866043860f0486313430c859f20a60fd430e879f0e16251a30ec85118b918660438243189a162c384891d147a32ec2108cc90bea26bc42788551eee) (ReplayFast.packedGroup 6 0xbfc183801d14d60aa433a8aa9095228b4168856f0b02103453488e308ba11842478345101620547ad8f971112080c1958a8314362972516c30d02b6055417f8159001a43e47db488991c616042be838b11120cac5164a6b82aa055c0884a298b4a28a2534ca4f02ae056423e80b494cf0fec4258f63073d297e23e90d890330f4440c4a1d82fe020c7f747cd8f0a009236dc0690f9a05fa229ca670afa0c3418881590de62adc52b8a1d03960da40cf890b1312131413f84530db5295e0ad8159127d29560cc817e94730c4417f820f1471294e20983ac94a317ec8ec4a4f814e2aaa51fc65d0cc628fc5278ac508fe198c3338ac91586028c5284a4f8cba199c51f84a921b211fc56390210146293a51fc669155528e64448a3891c728fc4718a7494570fec5154a418dae218251fc8e314f60da4505493f800e00e2315c7310c5624fa514c25b1519284e0aa815702b228460678a0d88a202d2503ca69061a055c1838159014e29dc54680b508fe096a1d3ca4120e6001c1d34a01863a0c9a1d3ca41141a0e9c18e83210b0215dc8b083b3000600545004a0388c20d32500c31d000600343028a031422284c5038a0094271604190857d071a07745098a5f235d284e0aa815714ae28a451f8363021e073c4444a11942628440518a54942329fc0ab81590332184c1a64a03863a000c5298a02940f0f1c50880a7140d297e1b18a87014e29aa529c31d000607740098a5f223e20247c58a5302ce29fe1218a8c94830c842c0857721060fa2506c15502ae04445068a131401280e0098a029427028c5034a0d876605540ab8111063a000c7d7801507ea32d452080a314d524fe2be830d0b0224fa444c15b02aa222249fc5b70b6a0e3453f48ef863a3d3a471ca0d14260d8c5454889927e2224477806511c522260ad815511114aee072848501694ae624184890b0544a600a9128a17b044c85e864481df03bc05c512b8b4a44aa95bc291256b089c0e549c789a2271a959c36113f94ac61de8f5ea55f134c068441f8e7645b420f873ea55b1334269845a814308b405052ab82d205ac35241a58b4a0692954c4c70a5e160a173c2e701a54a9e162873ca54b003406952a3800e0332950c5ab02e54a7e2c485910c6514de29b8740a5231d5c364443988724a42929c599139d20ce0f881d2836f07a40db81728fd30b9c9294617858e0c5c1138229006d11de2549020883f11dc13d427583360d8440690ef0c2e0d0c411841f101620547bb88451f2e05942e8818102fe0ab413a86810466092c3f481311065185e406861721dd32861408ca0a53b1e1440380270656035c94dc4610171467600380e1233947c613691f0a53302cc05c853102554a5e2db859ca52b14942a585829f3f06647cf52938c061c7a8f7d1ef082545a63029168a5032604940514d8bfe4532805c60503ad18b6316900aa1cb4394087528fa2c2478a0d3c1a7251d062e007818aa51f07a4947858b02e54a46118809ca51f07a410281d6a51b19bc22d85ad24f14a2e02a842d00de4052944c119021d4a1e31b863305924a16297873ca507164c2c883af08ba117c2969281898e30fa93cd2791fc11bae26586e10dd51436292847f0a1949fe1de8f68a4fb0ef41d1527b82460152375c6eb09b2034c06782e704dd0a1e14082870d3d21b643683cf0fea0ec293cc33d10da1172897cfe10672131c8975277821e153408a527583c6059a939c21f24e5234646890d0897b096425e521ba3aa14d41f951b78246249a84ec3632139021e0208086835700240d548d18c062342873c7f121cd0b563b182d489ef005427b51b3863a46ca3cdc0090f350fc61f8921aa20346dc88044218c0210824bac00912e90a1618582848d6b195c35a414f8ebe053a37cc5a50df143f62d090fc8363001c0d8525b8b42496a49ec31f1279435633490d48c8717f432150b9800a42e21bcc5b706f124262db890891f716ec47d504d811a41327a9c5f71ea549ce08b82eb041d49c6091810ea4df0a2c12d526d8e621c527f1c5a71fc549ae1b681a3226d49a60cd905ca4cf07cc13e50fb886a402a6b1c00f21f6358a92fc24301ae02e20d6c5a5035930ce2dc81b5186546b62d2859f1b6d44ae0df81748df300040d64011880a004437c4415880a105287ec66b23593f363988fcca17f180c45d508786c2428c7d18807217d06ae89590fd0356421c0f4925ea403180490050d18c024342307c2430c1d0a560e08294a4cb11843524fc98b6a3f22931c36103361f4a930c4c70d9d193e218864ea4bf18a418b525d8bda193e117864e835b16e40d6525b8cd61b7c34e47c18bea1f0231cc66b0c71428e3e287d1214549667cb90a291a323444f452578bf2356a92ac5f91cc507de2ff81f7053e0762921c5fd2485494e141826ea4a30bbc3ac524f8cda3f1a926c7310d49492e4e28fb5062d49260c98180a48f17fc8ec52459b2e17e46d64bab9dfa17e479a4ba3974617e45d5524387fa100c2c183d509e20eba920c3d509e20bda91fcd610cc248823bac7750db548f60ee8203210148ee3e88180a47315443ab46f986aa1be41ac49a38daa268a4e2c1ef13891e6e87e879aa31319ac8c451b38c023f228c4c6df0d451be68d984050df2462291bc4631cbd48d61018f80a46707c413e523183e205da3f7c7ef0fd5))))) (q (q (q (ReplayFast.packedGroup 6 0x365c5fb8f87215625b45ae81dd1bc6267493491bf9eee08f4427482f92de163c05380a3105e47bc194880110121e0c7c58f550b4216bc6c48d211d7e46fc0d18025133a02040ee81e317d247de0918052a3df16842c4835b11ea3afc1b691bf8b1e3e1c5a7469b816a1a6c059482f92de16842c780a7105e0d8c1b0919b9f0e2daa417c96f0b4216bc19488031042466c41783a0a337029c0518d2f1dce365c86b866704723bc49088ffe905f25bc2d080a707f620bc4828ca2905f25bc2d780a721ae08e44828c47065220247c5858f02ca068c41749058b1e3d42471c58912091d9e2c688e308bd10362a48767066e0cf4214858d081a45a622d84e90fe91f6615c82dd0551070e3ec804303850276111809ca2a71cec164915298cb31941fd8deea2c711d419e84751859455e15f8316933f0c7c18c899f017545462a58508a28b00042ab854f019d450e2c289d4a2630a4418b512f8576441e1528316a12f0aa416f906a92df19bc84b489b8bbe25ba3fdc3810ff520c6217858289b3136414986ee8e571cac418889a894319cc250845ea1cb0ae416f8316a1bb0ef440650b78cca42da530c66514c133f605380a519f9420e05380a51a0d40ee0b2832b04864a6a4bac1e912ea05ba30ac60521a2141c15386149fdf069c18b82a314353f6e33082f51fb13f5623784d7255a16347f04a2b88f628aa050c42d01413f3618282f9041e074a03ac145027201d40ed911305513efe21485829f6f381c1248dca9f0b37f40d18d6c96172c2c58d4b2782720332585cb2704922c2a5c2cb19166a09245c24cb3996606640d18dc69ef32ca41b08b2a9ec70d845984d9ba26232861b4836d1c2130fe2a984b09593029c79141e5947e3f820cec199033a0792260c4c102cd2b1e0538eb085cf0b9c0a4448989120cf244fc3bb0cb626ba07bc0f7113d0dee1bd88fa958b14b405d4ab781c60c5a555ce19077a38da51ac139021d1fe641887f8803711f400d44018a92149423784010b061b4451a4aa9801a04e4067496786c60fec4b34a9788ca14ec7ed4a8f877a17e41fd8278951b118424792b2951716dc00a892320ea129c27b83790a9225ac8ed84ed0b052a1e14f90e4950703840674a7f84c2060c7bc824094f73bfc1248d9a94ef109c1be833894eb153c19c8427149d25ae22d896b08bd29be18f86751f7d29ae91f8665244129a618182892531298626f8f70902334440538cf8873b196c425880b10223d147ad8829121a0cb41ce906e94bb0fec4258f71091e136c22c401b8036116a52bcf9502fd006e00d927894a7006c8b14a4f803644ba51fc01b257128e600d92a89463006c9404a2d803630fa515c01b251928a600d92829437006c8b44a1380364a52508c01b194121b600d886c941f006c8f746178036185a37cc01b0df1283600d924a835b006c0d64a0b8036490a503c01b1fa9100600d84008843006c210470180361c02240c01b090114fe00d853e93ff006c8cd477f80361dfa4c2c01b220d25d600d9144927f006c8a1469580361a52490c01b22ad245600d915086e7006c1b948838036220a015c01b005513de00d84f68feb006c3fa46d180361b423fec01b0ff9160e00d8582862f006c18b490b81c225d2471c015003616241ac854923b6116c0e689208d2316242fa87230cb2215442d88930d0a47dc38145db8b12004c136818f0d9e176c148869109a21bca444c3c9075922161e885748283050481d47a5813a221486e476b894613e422f462ba37e269a2c0c5f50b0d15f62d48fe08aef0f442fe86328adf137c1d1452181ba18d2229c5a71f990ea60f1811a874f11847af431186b60d22186c1f325410c1e2dd924685ff17dc43242d18bee2eaa0adc19902b33fbc0c04157833205920aac4611045008618e8f868037006c537401d8b5218ea00dca4f05a22a3c527815502ae056400e801b004104d622880d0803718ac2c0857d14d2293c168838b14ae238c183876b002600342b7840d01460c3418881cb05fe097413786a921b2118423f8453003629ec54b80611461006e00d8a0b141e27fc030c3fb1045006e0ad815502b2006c1d3819f10c223ac48589370fa61b6429080610a821e9409a43a79456298200dc15b02b223e448a801b13090c1e52782ff060e00742808503055216045348577220a0e9c527801d0e2a1dac009862b0b0215f453482d10716238c44483a914712226527871505a216042b78a528ed7293c509801c8e2b0034839462b803a293c0aa815702b2284400e8a4f02aa055c0ac8021002618ac527801d147e0c3417f825d04de43642da8673063e0c34183847f151a090c12d85a50b3a18142f985770ade05540ab850f021e0a5c12087e110a918ae527831f0cea286c527801d061a05540ab82ff02b216e42da826f00432834068401d94d2293c18f830706220bfc00e8a6b055219d45548603095228b4444893f140e286c0108715041e075c18385770fae2a343a0876b0c55286e301830d060e3f1c53e8a28940f293c55484a90cea180c18f856f0aee0bfc2dc8fc71f7e29f43ac8f84927f0c340ad815505fe056400392a304de06d401b4889949e29a4168857d02b616040ac838b127e0c1c00e82ff14d6293c1548aa9095228b4168856f0b0222242098fae874f45841d38a069113293c18f87a7149e) (ReplayFast.packedGroup 6 0x187c3d1848f0b5a1f5c1e184db0a0a28f45edc6670cc63aba51ec5f70b1e3da42c383c11f460d141b48f8715a11ae6126801112ee20bc097861f0f46123c2d785ad1af61f5c1e184a7095214145ed8e6b1d0a3a1c0f186630bea27244278587121a08cc7bb8fa30ac61ae47d0816292ef04bc30f87a30022093424785ad0b1e028c25384a90fae343468d84db0cc625dc68785011a3a17d42c38fa3068a0da47c38af692ef163c384cf8d1ea230c2097c61f0f460044126848f014628f409783bb11ce129c2548d2b0fae198c384412f97be004412684a9094e28f430f85a10b5e16b42c780a3025e334c69580031f0e25b4065838f15f2071c67481a306da09844bb412f849a004451e861f0f46123c2d7858f0b1a028c1b08c9b068a202c7ad832b08c2255c671812f18bf3e1c5844bdf802209342538a3d0c3e1e8c24785af0146347c66a812f12662bea51ec61f0f460044126848f105e2f7c51e83610d360d144058f5b065611845618c5f1937199c2fa91ea98bf0f0c6014a3d97be0934008882f0c3e1e8c2d78c0f0cc6129c6c387d7078614145f38ebd0bea28f2607c4a9094e3aea5efc61f0f460044126848f07762774333866311ce12a42538bde91cf0d84473889697bf3b9423f8ac293bb17dc2c68f6c93ab161c7ad89699ed63d4a30fc011049a129c3d18011049a16842d680a30c3e344c25483c30fae20bc74c8bdf09b639f43318f7c92ab0f047b4461f8f460044126848f0b42163c2c680a30c3e348c3eb847f0952136c6a58663139a34c44ab8d4d0bea161c7d189a1129b3e1c57f463fa08e02d230fc7a30022093424785a10b4e16b433c882f12aa3acc8dd87d70932128c1e1850509da160c5fc83ed1df625341e281e30bea213c2c387891eb6218c7d180490652187c1a3808106b618fc1fa843a92ab004423f87a3002209342d0858d08ba2b0c26d89cd129b199c33184a91e651e8e008824d0b42169c2d6867901461e8c74a8d450fae11fc4178ac30786136c8e08f2f181e199c2fc927e8f47004412684a7002209342d785a70cf2028c23f894d1afe336c6c6882f15861e8c701494d8b4e028c6a780110b5a169c126848f08fe2b0c417858f129a3a8c73f8e711f0e199c2fc8b430b0e0da4540494d8022169c126847f158620bc2c6845d09b6253476d8eb50cce17e41e1927f17d925360088ac3049a20bc24785a70b1e0d841a2880b0f021e8c1e18f871ea22fec5b0926b19351e8e1b0824d091e0d144058f5b112e0ef43d185a7078630723d1c6670f4520be2c6858b0a0628c422e40118022169c0538f1a8d370d8447390e280ef133405a40118146029c126801100ee1a6c24785af105e335c4998afd025e23ae8528d20905f093400883c30f5f029c604412f86da068c4fd895480ef16b468883c317b9004634d85a10b5e16b40538041002201dc6be800d000e005400981e318fa2d04736838f038e020c0d1836911d625a4114809a80ef0f140038015002601dc589836d249501de1e281e318be2d3c0978b228023004483980a7014616bc66b85ad1a221a6c0f183c518be2bf4126848f0b1e16249088d2f1e9e30d44ea8d21095e21f46a086630b0d004634d85af0b5a029c0088d7d00ee24cc5a0407783c6029c4ce8f7700ee0ecc1e08e7b129a4804749407783c626743e2878d134e012463e8081027201dc101908121f23742008c5af014e24cc417801103c636a2008c3c50d36093424785af0b16162405387af16260db4194880110063d143c58345134e36240088c46905f0f1434d85af014e20bc3d7858f1b2e2c4c1b68a6301063d4462347af98be1eba417c0a703ba078c6cb8b1306da1ecc6d6866721511a6e2d080a71e250f0e2c780030246031434d424d8b4216b433c858f0b16029c4b7882f244227748e6824d1d123e1c5b583c3235e0ecc1e283ad248644328d7c5a10b5e36942d68e890b1e46bc3d38df087870d8c8f7424d905e4734053896f244216bc33c858f049a46ac7c383c3130e492e19488011e821e0c2c78f8716263d44852896d188e36246b5880d033e26260bf806380c600924c3c58f0b160ecc1e283ad24862eca126c82f239a2774053896f244216b4499824d168226743e28f770f1a25347498507240224141d98c7d134e2f7409192bb022204f4380494d8cce25323d7c0a716dd0f0e1b091ee849b029c4b7882f244227748e689330b4216bc2d690a512da0e3c0e383c3169e2c8c1b0819b237e0934349c5f5076648045ba43c38cf2068c1b6899d18be086c4c387bf0f8a0f0c2598783253a11ac0138693106a26243d7827f01b5490e001923f82464a2a8e6c9dd0146029c4b792210b4216bc2d68d111a72335c05180a7126625b457e8ceb06da46fc8d7860b2399277605180a712de48842d085af0b5a162c0ee923f1a2234e466b8933214a075c4b68afd1a42080c67581a313f6277291fc0a712de16bc6d481dd014e25bc91081e3105e029c4b78c09024642ac95d870109fa04f408852218b4e3c6a417c96f0b4e029c78d896f0b4216bc2d6858f0b16029c0519211105e35f47448d11244207740f18bdd1f0e048c0eb8f51128325040295221814e163c8df87a71ba13ece7d98c7ca37f066c93491bf02c548462fb8eea905f25bc2d085af0b1e029c051882f07660eec1e28d2f1dce)) (q (ReplayFast.packedGroup 6 0x3eb423e850508b6123c1a3896d1f46428c70245cb8c3e16a42d885a307320244008858f014e3c745538aa51e22325c32e82491ea232942e585f91e3e27a43d9896d040607748408df28b970fec42785871ee23ddc4238fa302ca0d0c42583650b963f5c344461f814e3a3430f85f907320244008858f0b1a1d242d5859f0c5e14146c28e9b1d5a09247c38b4b03460da40b287bf1e8a1e0c1a28343004e123c1fd80d715523222317c61f0bf200442c6845d08be1184254862f0f663aa2317c59f0b5616342c581dd0c5e1d746c28e9b1d5a3abc1248f730c891d76153871c8e933a8c381c2a7158614143d9847912a647ca30fc0910c3e3a72348c5871f4616347b88121068d187e30f859f1d2d187e00885db0122213c42c8f970c3e16ac649461f9eee00442c7861b0466092420787a71ba9186e0b2819b0346163c7c3896d163902662c48a710026163c070809887330244008858f0732186c3b38e711cea16ac2cf865d1af239bc124861f109e3ddc0b281a3013b3e1c59e40999ea200dc43580990139187e2c685f9078639e230dc39909cf029c74643998122163c05385a907320efe7aa8ec0873316a42d885a3002216343b38ed71d96363432e82491f5a11f426d84f909da141422d8edb093217e42c1884f1ed23ddc1d98165066e068c1bf8b5281230efc1cc80910fce1f147b58f770bee139c8528011014e41a476244e78bee00442c687671f5a11f426d84f909da116c1d1849907660f042c18337086e41a493d8bf0877f0e6404887e71eee17dc008858f014e0efc2738f5120d232a2273c84f0cce198c2c7858d1f5a11f47a8850521b2332a1dfc0910fce1f147b587bf1e8a17dc2c683fb074a136c30d80910fce1f147b585f707f60e841db83bf074a1efc7a28f770022029c051884f10960d0c333865d0a7212d42738ab1155e20f21ccc0910fce3ddc2fb83988c37478422f439980220e6442785db8cc619742e284771d5511a62c684a90bb643621ccc011014e41a474740918022163c0538b97177a16940488e8f1d1219747a88c7d0732429473643998bee163c1fd85871f460d0c7c38369168102465de85a5172e17dc008858f0b1a187c23484a921b2408422f846109b613e427685c51f1a3da41d983c1158a0e6404884730b051716333865d1d5911a62fb8b97177a169430f80110b1e16342348eab0cc63d442c38c851f463e34090884a88d317dc5cb8bbd0b4a187c2c7858d0cba213c2c3890d108e3e8c2b1846908c20e642e2848f2042117c26d8f8d1ea232222e2c84b068a17141b4861b0d0b171c11986448c37163c5a48f4f190d17162d2858f1ea231fa1ccc5f70cba214c7d585871f46213c42388630b1a1c8c342868b046e1f0426d845f091e0d1c1a283990c36171474b44698bee2e5c5de85a50cba214c7d5890d0ac6161c7d1884f108e187c2c680a708ba2b0c22d8a5d09b613e4276848f09323da47b88583068a0ecc1e083bf076e0fe404887230f8208dc34584bb08d220b47e988a30d2102465f28c890246024402a46918cba1c8c3e0870304760a643ae87490b8e29e43fb461f8ece00442c68e6f1cea1974427890d10a6211c2b18fab0d2239dc5ec846108ba2b0c22d84db1cf2123c30f4c4f8476171a5ecc6d70cba191434282330e46171c8118e788d231d9c2c684a921b2408422f84611cf2136c3484bbd972e004430385b30b1a0e5c0538d7d151635e46c1865d0bee163c427858710a6211c7d18fab17b21184627845f091e212c5de4c4f8cba029c6be84db0a0a3614618c7230f822f7e11b868a97b317dc2c38fa30b1e29745decf5118812e5e2fb80110b1a168c2d88b97177a3eb423e8acb0ece141486c82431b1636446ca8dbf1b262f06391908d0d192ef65cb85b1014e42946c44b978b1e3d442d885a30bee029c5cb91ab1b4a311c32e83fb0b0e3e8c1a18f8706d22c4a5cbc58f1ea216c42d185f7002216347d6847d1596136c282845b21b2090c2478dbf177a3e345cb8c4e977b23846244b978bee3e344278c5118a6211c5a3c7230d191d9e253876692ef0fec85947e78022029c4bb824304921f9c5658ad18022029c7904acb8b1e163423e845b155b02e406280028fcf0e5c74787e715592b167a88c84955b163c7c3896d168e28ec6ea47e78c0e07740f18be3024642ac55687e692ef181c1cb801102ce05940ee81e3144225da519c205062d28862d1815d0b1e28847c3812321563d44029892708660c1418583e904b62b12510c5a30b1e162c0ec81d71f0e0b7c14f8ad103322ef40d98205144125de0ae86070022163405385b3066628cc7d6847d12ee4364331865d184928ce8ca819b147925de0ae86070b66064c2fb89770336068c26d858f0b1a0ccc7a88a3d09f213b45194a3d92da2f02519c47d08b6129c51980e1000e27fa519cad31f1a2b2a4bbc4db02ba0ccc60284f909da25da199c58f1ea23e1c09190ab124e0ccc182830b04b602ea4bbc58f0b1a11f47a8845b091e1264253858312ee2fac4708b9692ef0f7485549558cba1ef23d1c4ed15791ae684686888c3f171c11d87c087871ecc153850523fd09362c38f691f460ecc5198344825f11f456140118f461ae42fb8977025e004412685ad094e12a430f8e770fae0f0c33184db12aa2f6230fc011049a12a435c8977025e) (ReplayFast.packedGroup 6 0x37c2342cf8702ba0c840018123001a187c2308981091a15e4072901501660ecc1218707065a096c404830b1f16468c493461f82461a1433e439982ca06646fa41e18186024400880a7126607840ae8399214a3b1490b865d0c1a118430f88130d8b19f4091800d0d0b1c1c428461f8c0e2fa41e281e30236439c76441e18b1e3d548fc41a183c63ffa061c091064200442c780a70b86030c0d085b30c0e187c3428f87214a2d3c7628299034605941a487bf08ca1e0c4268025004e17442e786d903c11a4e1b681a308451a160d08683814e36a230fc0a70122030c0d083210022170c2d983610b961f1430f90bb1b51187e0fb858f1f0e181c30f8da88c5f0ecc900461f8b1208640b28b230326004c538818f0c52081430dc265062d172e2c585c99f46201c1a183dda18a0ca216ac507228d0686852858f0b1a162c2c49067018602440538f8712da3d44568865d053206842e48df30bb617d43f88df885330d8414c41a18642170c1c7858f0b1a162c2c4906703422d3c760819f0b96186a0d0c58f0b1a162c2c490670bb606845b6869307b9068619085c3071e163c2c6858b0b12419c0cf81a105aa186e0bf820303ae05ac0b6897285ab1f443e48fa30f0a201c4228343068a00940138329065617442e7853d098a146c16a41a18bb6162c2e581a102fd176e2c5834b921a435c7a290c2834317d42ed834b101a20041fa90d10341176e1d9860b075a0fd487745cb8fa21f247a08807108a243462e83288b9342944b68dd889db36241248ec4896f3e1c5b840c38186204a1cccf21014e09246d4433386da06764cd88610fa21a0485640c3802600540038239046608dc12180910022029c0ce85ab04fe030c4008f41133637dc1248d6a81870054003858b0696030c362427f962609245b840c3864200542e18007071e163c1b6811308c202ec05c810b018626ca0cec3210b860e3c121858b0b66057413f84b707660ebc90083ad0e7248fc0ce833307320db408984610d0602ec08589de87332d3c5b690e315ad0cce4008f4107320ccc2fa8b6c896f0d2c40083dd1e820e621eecb4f16da20342fa83f521a22dd21ccc8011e8a201c4cd8dd91be616046478df907ea43421a5c897069509fe427885910a63d6c7cb8fab04fe0ecc86b834b86520a661b68b4e84ff162c1d79201075a136c91f8299066609fc38243339bf2266c5ba42998642170c2d9815d1e3a469c8718ec484ff1f04341811316d9067678e83c5234d0246048819d0b1e029c13f815d0b4a16c48d58e890cba3e1c5a090a512da3d447368dd118fa067c14c858f0b1a162c2c490670b623a2c2fa87f11d2509fe0ce80a704fe465c64b82491d1a163c7c385a30b523c445b690a504323b0213fc19d014e09fc6d44299921a018c7c0427f833a00442c780a704fe3a3c32e82491f0e2d044b68dd1033205943df8f771e82213c0bf85f5040627a4749427f8b460674008858f014e3e1c852896d1ea209fc11982491e2a32a47628b711bee31141b4815924d2020c0ee8333181509fe2c78f5112da42947c3819d0022162c053827f03ba078c1998a3d15ae45247cf427f8b46067405381671eee09fc8a08b6b1be219747cf8203109e17d44f48f1884ff059c3df8f410c0e06740538df5237e066c84485f5040627a40d0cb750f3a3b24031c7831e8a0da40318342812306740488011014e3bb473d865d0b6216a46cb8ee9049248444e485a91dd216c46cb81dd03c60ccc5fb419d812200442c7858d049a06740d085a30b6209fc2fa89331f5a11f4282845b16d23c3424c84a90dda3c3c001896d019637bc0e38da304c23bec36b81a312f509fe0d085a90b62168c12680910022163c779884314f61d9c75a82191f0e2d820d0c19d049a0244008858f0b1a3a0c1ee81a10c0e167c4218e7d049208647c38b3e8433068c1b481650f7e3d143c1884d068a009c01285cf0ba212dc13f81e181b60d2c098c1310f55068673f85f50e063a1a0cec24d012208640ce85a90b3e39f20cec091049a08648eb865d00220e640ce8e7d0b4a35ec12487bd02ca059c0ee81e31441067632e824d0b1e16342d185b1152a2a646cc8fad0492136c2828efb109e214c7bb8fab1f0e25b40b281670f822d7c6f281a103c6078414c819c84330934048821907ba1d9c2d485b1049a00442c68eb51d72361c32e82491f5a11f4282845b1d7a2f0460743dd8ece39aa10cc24d0122004410c8843073216a474185db0492213c7bb861a8433093404880110b1a08647d6845d08be3a0c2ed8461091e12a4427890d1d0a211c2b186848433093404880110b1a136c282821908b6118423e8e830bb63a1c42788530e46211c7d58bdf0e09086628284db049a0244008848f04323a0c2ed8e870952243442987231d0a158c7d58c4f0e09086604885b108a2123c28284ed09f209340088acb093212a412185830b96198c10c884f0b0e215c4238fa3068a0d6c19b83b307ba17246cf8b471b4517264278f77139205940f185c917fe1f2c60145cb8b6200447878da10cce27240ee81e3066630021ccc24d01223bf2126c58d0a0620bc22f409181220e6430f85cb002218bc2d4858f0b1a3eb423e8f5109b6116c24788e119761974126462f8b5216c42d183970b1e16342fc8fad1ea2141479787a907f636dc2d4858d0b16))) (q (q (ReplayFast.packedGroup 6 0x3e8c403815906890dae2c7858d0b16162483382b1033a3e1c16dcb610b022da2158cde70b0237ba0efc5a5049a163c8e983c51f0e000c5af84ed223e1c9477d417d849a36720acc48f204a0caa0a6ceb90492361a06cd021151a2b0a042c091077a08e411982370486030c3b3824d002216342c580a310260034003801309da02140ac824901b2123c06280b90166118408c832d1002200c7a0878b009607740af81d7040605f46fd88e71bc1036622f845b09b611841968f5f100220242fc8f411f1638344968b8c810b13b41de80410642181c2fb83ed22a6021422f845b09b60e9a042c3bd094612a406280cb019226d44a289c1121e0a8c0a6875f056209dc3aa89c30a8a0b6c09b87b90bde1de42bf80d901b602140ef836b14c505661de8159096d13b68108505054e1306064811682b313040ac859f1b1a2a3c62541598bf20ef40ac90d7151e31220accb0f1ace362c621836d0106067c0ac44c18bf2163c2c6858b0b12419c2d284c11bba3b2c5a9819f06da4a742c344c18bf20ef486b8a8f195d12de2c7858d0b1616248d684b720ce32fc76d84231e5d12de6ca8db118a6108e1fd880c877f16347b343a389b63da2188cf8716ad030e85280c28533063c132821b83b2075c151829f146505ae0538702823b0c4401c40c382d6030c04880110b1e029c08e8eed1d62092410d8ee70b3e3ba44998b5d06c606845fb800303c2004c1d983b11bc5086e0ae83210b1e170c2d9860704323e1c5ae411d82d6057404880110b1e029c08e821b09da24cc14c8b4f0d260ecc1de81e117d1086e048816b014e086c1d186930e910e8e008816b014e0924790421b81220d840b580110b1e029c1d983bd0746090c1248c0b0cfa42ac23084b703ba068c10d43a381220c84008816b02ba170c2d986070b1e029c1b08219077a0ecc0f08f8715ad07860ae8f87000642ac00681dd0c3e1184260411d82d6057404880110b1e029c08e83bb077a485c0f0859f1e2a30141248f8700060034009861f08c21b620f0c16b012200442c780a71e3a301c12483a2823b05ac04880110b1e029c08e82390cba435490287b3096e07740f0411d82d6024400880a7023a181c2cf92171e2a09244998b6b06c60ca47ff880703ba161c2fc87b31e310ec61b1819908450476053811d1e3502660da8098874705747c3800316da0034009861f1be60e66230870a823b024405385f7073204744278f5b223e1d2208ec5f702d6057404880110b1e029c0518a89150a13b4762811d02ba3e1c0018b4f001a0664501861e8733163c05383990f4e376208ecbe903c6059c30e87c50e521c9c3c688071ed6012c0248f4d10ca0e8c08e841d152d0e662fb816b012200442c780a7139a1b0c42789af0a760fdc7ad851706520d7c42082490f4e163c7c38b2314b20e620b5c0c30122029c0b591a90cba0ec485291f9077e36942cf8da7077617dc2c7884f1eb6447c7c38b12877f163c2c6858b0b12419c2d28f111ea2328c1fd86c28763365c2d28ee682d7030c048816b0762172c90943b1814e0ec42d58da887631a140b58091014e0ec41dd88671d810ec6048868502d6029c1d8858f077d0ec62fb8ffb0bee3fe43ce801507611e762c78f8705311a16061861b814e3baa0b5c0c3012200442c7858d0b161624053833f06c2186c3428d9720ce3ba40b5884f21ae3d6c1d983c506562fdc23081230cfa05b402c416b8b1e16342c5858920ce3ba42e183210bea3bc43d98f8712da07c40b5838f16ba378c1f68bf7033e0f144c146858b860c842c7858d0b161624314879d0bf2241434283fb101a0ef43d59067180e3c7c153917a8f5716cc922907917651e7631483610b1e24347a2834307f63d44342cca50b56311a314c5f70776435a30dc0c3012200442c780a70b0a19747768dab07763d4484a8ca88c230eec84a45cb8022029c2c286630cba3bb46d58f27077612bc47143b18b120eec4b886c284ff0054257826d01a60b3436741a1878a06820f0c3631ffd030e0618091064200442c78589014e078413f8f151f0e19745b583630b961f141d88f110b5636941248165032606646f8801314e218a4102818f03ee186a1d8c6070b0216cc3f88f1884ff1eac1d8827f0b4a167c04883210022163c2c580a71f0e184425b8b130d0a0fcc56b9201078a078c08d879c8c231eac1d8827f0b4a167c0f080c301220c84008858f0b16029c1b185cb0c220ecc1f98cb50d0a0fd48d490d10cba16046d64611812207841b185cb0f8a163c7c387ab0b4a00442c580a724020eb486a83f50b0e32d42fa89870c2227dc79447ab876209fc2d2859f03c2024419080110b1e162c0538f1d1b4e19747c3868516da0fcc1b192010b963c7c55f85868763167c0f080910b1e162c05384f1075e0ec41d983f50f563e1c65a8b6c8f5713c42c583af07620fd41eb83b30b4a167c0f080910022163c0538cb5096e3e1c5898ad703c6046c8738b7484ff029c2c591d50a0e02440f0827f075a0fd400890d50b3e1d744868f45191e1d223cec58f1f0e2dd23aecabf1e4909fe00890d50b4a167c2c780a707660f3413f8f1f1b5a303479481e304923e1c7ff836316e909fe2cf80a7157e163c42785871eee172c1b18f870b4a167c00880a704fe2c4c56b927516d91d262c787039f0e2dba36ccb6b0e16) (ReplayFast.packedGroup 6 0xd841b18ae70b3e2ba21b5c0c3012200441b5836312ce0e9c664865d0b0d0dae0088b8d15de19741fd869082fb1d9c126817d06d6208a0bec5f907f60e6c6328aef076212da043c663010a012403080c3012200442c7817d1f0e000c204800d0732161c34883a707f60d8c57485ab010d0e662c78003002600347c3858b0bf2048c1cc894103ad0e660f881f90c3e2e0c6db83991c0905f62c783bf0d2217e41b58823068613b4230880b0b56167c5618f5b06520ef40be8c1504323e1c56e436b8bf2163c1b083630a76167c7c3858f06d62df229dc5f90b1e24cc1b58b8289db208c1a1846110162b0c7ad914f18390efe126858d07f60efc1d388770b0e17e41cd832910023d141a2848f2042116c23089050f5233242cf8645196d0efe1b083630b1e3e1c631434d810a0124061809100220d341d983bd077e026427685870d220e9c1fd83630b1e3e1c001800d15d913b62fc8f39185207e485543bf81220d341de80850092030c00890211586123c23084091836167c6128c130cba0efa204d0210b1e000c09180c9122d0efe1b091eb0736208a1a6c0850092241406180910022102404c834d0bf20efa204d0211586123c23088e7065a20047a2884b12c10d366658f3907f6167c4068f32816f17e479e40998cce197479f40858092030c04880110b1e27741dd82b10cce198c32e8f3f2042123c8a18f51198d012603080c30ece024400880d9010a012404c80b7175e27745f6859f17d6066c0b287bf1eee3d0442790890bf2080c4f48bf4816f1d9c2c783bd016e27741df85f906d63b6c2cf8ed2816f0efc2fc87670b1e3e1c1b58d950d262d6a04cc7670b1e16342c5858920ce27745f683bd077e17e41b58eda8093021400880c30ece036403080910b1e16342c585890812026402490670f4e3772024c7670b16162402481dd016e11a41a68bf117e62fac5d786d708ee2b4c0d8821a88ef0db40d18165239617421a6c7671b1e0ef40ee876712663b3434987b3077e17e45ad40b78b1e2efc6ed8d67077a1a4c7c38b1e80931d9c05b8bbf1bb6359c1de81670d263ffc3e28b1f06b61e3400380e11fba012205bc76717de11a419085b30b1a16241de80b70ece1f1443b81671b22364c6c58645077e11842fc8ac31b2902de1de80130f1a201c025832d0232118422d80c7016e467c0fb825a8133162c2cf85a517da37746c683bd013206cc5a9834d02ce1f143c689a71ac63242204c01101861d9c06c89dd01210d360ee821a862316344038968810b0044061876701b202442c7858d0b16162404290670006004c18889dd1bb90c46008809101861d9c06c80850b1e16342c5858920ce0c442d28f8713ba2d4c765836d06663b6425490d92042118476d891906550cce1308a408623277476b40d98cce198c32e8ee308ee3b82042c06101861d9c0488011010a1974008809101861d9c030808506220d344ee80d8856317dc2c684a90562436206cc58f00c2030c3b3809100220ccc12e858f1f0e018406187670122004413080d902ca1f143e1880710b6102423086c50005102634486d507863b645ac859f02263b421e1c58d0b1228521a6c311047609742c780c30ece16342c480030026359c1308d9309521b4c810845f0e86365426d85f911210c4606183c30122030c4ee858f00c2030c3b3809100220c44199c7a70b1e3e1c6ee8b1f0006167c0068ddb0c3e0db40d189988623163c7c380d9029b3ff40b240d9833606645a8859f16a502162c78f871b220c44001896d001a378430f819908c20d341a483bb06da1022030c0c30ece0244008858f0b1a090c1198239010a0364030814d06660f0c1248003024619f44b680b308c23784062902108be3b8c26d85f91ebe3d841d984092156077493443c38ece363a199cbaf04922fc20a6c5a50b1e16342c5858920ce1d9c7c380030026277476b8ddd1d960ccc5a9406181b2021411c8233018602442c7858d0b16162403090670b4a05341b083631f0e27745bb414d8b1e16342c5858920ce05344ee83a70b0e17e41b58c1c829b163c001801302990ac61dd846108be067626d8f5e829b163c2c6858b0b12419c4ee83a70fa2161c2fc814d202238120a6c243029a0602030c0d9010a08e412180c3012200440ce82490562018460f42b186c60d842c78f8716f6167c4ee8b80833b036404282390486030c04880110b1e06741b083631f0e2c542cf89dd162d0676030817d8b1a27741d38bb50b0e17e41e18bb880c3163c001867d001a1184030808681b3021411c82330486030c12680910022163c06c817d056209245d88f870006048c588801301660d8c6b480c5074e0674810858723a617d46d142b1849a163c6cf8f8700062d9400983631bd60e9c0cc923a82fb09342c7815d0b4a0ac41d3817d0b0e145c1b5c4ed00050ac62c7836106c6077e7c38b5e82fb25b41d387d10b4a163c2c6858b0b12419c1268f870006077c0c1817d040627a416d41df89da0ac20bec243033a06045fc814d832607c40b740d98466030c3b3824d012200442c7814c810b08cc0618767049a0244008858f010a03640a6ceb9029a16947c3896d1d662d341998dd681b3021411c823301860934048801101b2092478240d9849a163c0be81df06c203641d385870a2e1e9c1b545179c0617d478643a78b1a)) (q (ReplayFast.packedGroup 6 0x44051834d160a0d9c6ae434d81460124063836b0022163432e8249031e0d347d2436b9602354c1b3c26121390d3626d89cd069a2b3457d83c503c6140408d8b0882fb1d9c06380490022028c6798cef15e633a432e82490699024e1e289ae80c3163422d847308be149408e859f0ece031c02480a3012605f45788dff19b6334c1b1865d00c20e9c66a8581222a338a0bec58d08b6118406380490022028c0be836599e633bc0d0c65d0fe505f62c6845f0ece031c0248011014605f412182390492354469481a1160a161c1b18199253905f62c6845b08c21d9c06380490022028c0c78d2902fa34920c7c70b16022c140bec65d0c19024e00380e115061534173858301260e1c01c411d8ece031c1908049002216340518d4919b233b4691824902fa117c22d852508c211cc3858aff000e038454182db0a9a0b9c0c98583012604720bec7670146012469180111a9209240638321091e12642548d4b04c2427457f800701c20b6c0c9814c818f0124008858d0b12029c051817d031e168c2d88d4919b234e4124847d08b643641618d4b15fe031c67680c38332030a063c013018e02e405a919f03c1063e0be80490022163c05380a31a323444689865d0b3e169468a8cd106ce09243de81650006001c0098af70332339a0bec0490022029c05185c302fa36d488086070cba063c3b383650b6634341b38587121a3e8c2b1836b091e12a41a28d1b06b60da42e38af704c203848488ce686d7028c053804902fa440432e8db5031e0d941b3885510b6214c7d587671a1a163c2c6845f08b6136c230836b1a3a44543848d0e86d7197461843678bee17d468784211a390d963b380a3002201242c685b108fa334c86c82c319c22bc41b4833312da33320c7cd110b62335a0bec0a3014e0044024817d23ba1974124818f1a2216a469d418fa3ba1d9c0c78d0d06ca086457b43658ece05742e1858d000e0384161846108e60b6c0c981650f7e1f0c7a0885b0c8a1a2468d86d508d20f0c7f68ce685b700f401b843707150b0e070800708ba116c05c80b509460b0c295825b051227fa0c7c7670b1a16a40c78a471a4a059423e87bf0f863ddc22d90d91e8a158c42d884f091e354c1a283470d6a191434686d706ce0d942a1851d0dee1d1a0bec15d0146029c00880490b86163c2c686070b6605f469f8fad08fa1d9c22d90d91a52123c6ae86630342161c7d1834506d20a667c38b04834317dc2fa911d1a6905f62e1801102ba181c2d980a3014e01242c6865d049234f40c7816502fa3ddc42785f70bea297c69b8d610a023eb20c7c15d0b86163c2c685890326068c0cd81a10026063c132847d08b6031c10dc91d01710786161825a83433e1c579417d82ca1efc3e18f77109a216c42785cd0c121a3206cc19b018709840a640918b1a162c55e8a2c810b0f140f1861c80c3163422f845b09b6118490a40498b1e3e1c024806101860934048817d091e03640d0821b16220a640428b61074e167c3e28b5f02ce05940ee819303360784590429980220124061824d16ca197403080910b1a162c303860d08c2117456184db16d20b6c2fa83a710a60c8c7d5811b23861f0210dc58f0b1a162c2c490670b4a2d845af869b19362b542048b6883430364061817d0952123c0248061049a0244008836303420d141d3880b10ee22047ad832b065211841d98ac3010e161c28b821b0b020f146d18c0303e242aa10dd1d307321a3435a86f71e0616ac6d141e18b16162410d41a1812203641b1804900c2030c12681a1074e1f140b3816503ba064c0cc81a30b1616240f08de50437004c14c41e18b16167c6f381b30435068604880d906c6030c0be84a9091e0124030824d0022163c0d0836b180207844b683b3076237b21b5c0c30122198c1a6c36313420e9c40587c50b0e3d6c30c40d9818605f42548499009201843b3824d0122004475c80d9169a303c1b58ebd158610242308be7069a42f41e28eb3065a16944048d871f160efa1b5c767049a2d3475c83210b1e16342c585890dea0dac230845d096e361c83385a51d6a1ce4759838f0dda1c8c1b686d713e112de25b92190dae11da25bc5f50f7a0efe2c7816503321e9c6eb436b869a42f43918eb30d16169443b88791b0e201c7c58167065a07740f183b321562f9a0bec04900c2030c3b3824d012200442c6902108b61184043817d1d722d3475e834d0e461a2c42d87c3100a0cb408983b3078a3acc5f385a52156468c6c3434d9d6a48642d5836d1226361a0bec011018609340249021010e163422d846100c202440be8b630022030c12680492042021c2c6845b08c20184048836306560e9c40087d10fc621dc7a2834512da0d341df836b1e1a37bc344870b0daa368c1e185a504ba266c77d436b8022030c12680492042021c2c6845b08c201842fa836b0d121a2c36a86fd0fbe0f0a1dfcf0f1bda17d438583999e0216ac6d0434d8022030c12680492042021c2c6845b08c20184048834d1e1a37bc322870b1df616946d1434d8bea0d341b5ce03043247021a6c6890d161abc37e824082fb161c42a83a710b60d8c0428b6522962da2043c6670cba3c32042c36106c62d7c2cf8b608093018406180910b1a01240428087069a12a486c84692042117c23084db120a24cc0be836b0cce161c34883a707f6) (q (ReplayFast.packedGroup 6 0x496c443815091332a0483040af870a3e9c89581bf015d224600a91da9113180428083aa90f316a41e8904b0c8621e2316c4310c592206339845e90f30cf419c8429147d0d2e1b0834a8d2b16ac495869520d521de12c80ba90d744cc88f43738f023ddc7ad802701ae40ea048c40307fa28fc048837306791c660ec87190a66254a1abc37506ad1e263c48f5b00960cb408c91c890cb078c4d4483584ee11ac498883490831d2c42086f090c308bc0e2485185ce033a423cc4103322b8a421c8431f0a2c92421c19903362de2343c65d04921a1a420c30b0ca1189629986250e7d1c3e387916c907b3d941cf482f8792160a416c66d0b4e4932409c19b029912be332884e880319b42fd926c86a7417c25785bb0ce643643b3907508020d4a402c3fd11111fde12c827d097a4adc35147f388c627f23f8c6cf0d960b8c91c47e78b46006a322c1230165085632b908d0c89070e10a81c28fbf127425685828c3b16340acc36102b2223220ac3ff07590d5e2d1835706aa29dc2d1861c86a700548c7917723b6248c5459075082a0d4c2748a0e8f9719d400d47c38b5a11ec7f047c1891e1f021a0c363237a0d041d2848f09b60cac3e0c46108b11eee516845e8f73038495147ab9f120f4c2c583ac8f3f30ac7f0479da47e0eb23b8c5f914c11d7e005906d14ea0d523aac5f907f62982039c42d00e51d26298848c8b0319642c0474789ca27323a1c5470a1d1ca687282eb021d1c9e0538ae08c2317dc308472586c23f62384c91f119a25f237ec1b902e51be61fd905706791bb62a6903e8db3117c22d835986b2476c2a48525231e160a362c08b0f7604da349c27301b51a362ff90c68d130ae4508468583d2457418b461f84420c2c17e8603130918762a78a4e8a5f1b7c33591890a5e1a7a30cc5a50df23f02306c31b252d134626892608c1316d491745cd87f60d0a2e5c5f50cb21dc22bfc67308ba116c27484970b050cbe23e8fad0b2e16341d7832f1fc1154e2a98557238d0cbe197845d08b2165c4364545878a447a039c0731495150e32b86d720b114ee140829b220a43fc015451d8bf2315228bc28f253113b64e2817502ee089c18b44678b32163c23344b7845a026a233c1d903ae05dc89f822121c91146130899a8813198c32e8f2687870a3c0e543bf9f6a27147f743658f6648f44f44349847a08e40a642b18336031e486884f1e823ddc1b2818081230ce47f08427147d012605c8281043500e60538d3c8023028c02480a71a7a024401c85a5009200440518d490cba1d9c69180c71266032c1a482b1074e34c42c084211a99024602480a3012234cc158c349018e012400880a3056204744ee40918146004402480c70ece00e42d289330196024440383a7065634a457c846121b234ac4b6833319d102461df83490122161a1dfc0490022028c333865d023a357c2549114812317d442f87d10146004402480c70ece00e42d28933019641cc0098421161233dc6af8333012235821ccc17d129e11cc0be436b814633c21a6c25d249102460cf899b012217421a4c0a30092163c2c6858b0b1200e48338d4e823b198c32e8d5c81431fb4050807e8197032c1b08fde81972764691403992da00e2030c0a7014634f201cc049014e028c01c88eb018e029c0248011014600e469f8cd719d60184233846508c209245228a430b1e032c08e81991f0e2bf208ec0c7014e05943df87c51e8a3d04403818104c204720f0c00713d9032e1ad80ca823b0d141a183290a7a105c41b40cb86c20d8c69c8afd000e038401e80b9016a07040f04061814e012400880a31a7e092432e80c7019605941a487bf06b63d040c082611a8223ec690836100c1032e0cd80619a72167c3068d3a8073031c190804901461d9c01c85c3019633346698361074e1f4443b811d08c211cc03081811336064c0be8af080c3028c024801119be197412e823304c21a240308ce0823b031c05187670092334c0088361074e220466f858d08b64364247896519c1032e00880c7064200e42e185b30c0e028c024858d01960d841d387c510be047422d82c3091e0d144058f5b06560d340cd926306cb08cc0b2434d99e62284579411d818e032c051801100920d841d387d10f8a170c3b3832108c211cc08e8cf3049208640b28af3031f064c0bec00701c20b6a08ec79f0466103a065c0a3002201243b38d2919d21974124819b01b2059469587bf0f8643647a0885b08c20604344809184ba018636a83c280731d9c02480a31a4e024403084a90932128c247811d0b3e031c02480110b1a162c05180cb000e0384161846108f211442c189ff070e064c01c8433085a0eac1b280c700920044051817d02ca08e41248d510fba440a0bec04901461efc7bb8f41030208f4130884f1aa617dc69b40cb818e0124008858d0b16028c0be834d06d6032c582865d049227740c78afb08c21c044ab83ad16120fd44cb85808197031c1b18199213a0e9c11989d68123018425484990946123c08e859f0ece031c02480110b1e162c0518dff19b63334669920d1b7e09844ee8cd507321c047c38003084202441d68af10196338c39c84e90fea0d8c39189bc8733336c5ce83c50732008457843999342226488f434d8ece0124051817d069a349457c8ba11a5606640f1836784c241721a6c0c70092) (ReplayFast.packedGroup 6 0x44c246dc767094e248c49e81e712d52366248884a911b17dc5fe446585a22eac2fa8f08881716342c58827081611948b4845c904f163488b44659302133c2c14207840e083401590e503b109fe4fd87c8820300445e780110202163c2c4858d0b16419c5d641018022236c2d38bd3111a236c23281010022209c2d48bc511b2068c2d48bc5022620047a085a70b86163413f88eb1fda2eea46cc58d08c2118c4728bca911b236c2d485a708ca04040088bd5111a1d9c5e5488d978a2f4c2318681104f41c4567476386b60782363c65f0bf22162340c1a3231504062328101104d11a63b2895b13d5040600888dd17a61d8c3408469020200445e583610b1a162436388011e8a21345ea91f104da064c2e886d51eae1b3a3b1c011178d1a060088bc7104e11a400888dd06c22f4c5e585c788c6250a234c01111ba2f4c23485c700222f522e3c8db0b3e209c19080110b1a119436b8bc706c20e9c42f85d10326068c1cc8ace892f068c1b4911913d511a62348101820200445dd4101802204045e3444181c24a62080c465111a103c3e88fa3100e040430e810108ca223420787cf10fe1f447d1815d0022236448986790b86163c2c685b31f5a11f422d848f13d60d1c1a285c715b20d6c60d8337092e177c1e48bfb07f63d3c5cc410188ca2234413840f0f9221147bb87d1100e3e5c0cd88dd06c2498c0b2832b0b9e17443b18681144a302c080844110b1223623280111776004441388dd04ba066c5e98bc706c222343df880102ca1b1c1958bcb0d02446430e488d909a3d142c6858906c222342e8848f0daa43843678c20922716a45e24827904e00445e24827802216a45e74101901220541b08343068a225c8de832b0a7a105c080851b0966209a487c58f064d23ee2b8863e91d744a4166920a91c711844fe48df891e25ba46ec5a711b700445e748d997c230642d48be291af19cc22f85b500890c4e1fd831291a7029c60248cd88fa1be2462c48f09b62382460c663109d22fe2c78f4e88cb004423248b986c615ea232cbcf0b3e2f321afc46506be0caa45bc5f91e6122d63e287d1125922ce00891a0899b13342ef44c385be455a03fc00d00fd036e26180da916307d47e6404f809e3ef2457c2c90c6247b2456c5a70d4a18ec23090f691570db489b489b9136362c2cf8d8c913716ac2d28eca910f122c05c44e58a564542271d1d5075e0f542c14407880e160a270c4e11c96139471944e189c2138c71f45378cb6199473343e387c60cda165c2cb0a6d193e7c592588bcf17b432785e690f70c2c18182010edd21ae274858285d30eec7a6832908c20d6c44340458dbe182436782e90089210e124876490831b5c7dc85c69073160441ac19f06da4a720a5c369033e21340a5482d899e284a3ffc26d0ffd0e461298390864b0d84192902706891d960d1816481430034050472985fa1ca213fc5bd04fd0e76231839c8ebf198c53f475986c621aa3a7c15d10851d2e25f88348d0b07bc3424733861625d2395c5f9216d10fe6508f78828315ac0a042b78ad610fa07bc2b701ed1c761bb875e81df093c07747138a060cba349c4b90d25182633586088a5f168429740998cc60262204c66908111c3e0038a828aef16a42bb42d1872e0b42374c5a123111b0615f870e832314a40c846bf8ab2494235ec1a71419188e36f866b0b421a7416291888aa31b3c2a886ca8c37081434643578b6e0d5a2f0c605213115360f18a3a8a47088c866820e8a2b0bac17280cc897749742f3445387f63bf221fc57904d612c220ec741029d01de2638076880334141f5c0a51c890bb61309262859f186c71c40f78bc2148c07b42b5815a043a118d0291c3508ae27f85828387123405d41af9f06103a0a7c2ed05be1c5a06ac54d05c204340a4407b9f260b7413740438456194200fc66d0e6220b42d3869d051a007c16085fb03da0c5c1528717245a0bb4015401f8cda169c398869d0bf6114c31a843107d60c7418f80d5035e1564177801f0e3a1ccc2c186e10ec9007e06a845307d60c7418f81af05de15642fd85a70e6218d4167866d0d3a10c418d86bd00020c64416828d0c0e19e437a82b90e260c5c324822f044a08c40a7925100f61b840a4858301e2041c28a8043003e22dc45988af117222c421f84bb056a1caa00fc62311a6235c46288bf115a107400f81c28087230446c88ab008622d20d7c5fb0e6219b438b84010a4e1534086850a81ab19b42d387310d3a114c2fd863508620fac18d831f0d7a00042ca882d086217ec398866d01aa06bc38b874b0d1106be14682e90d82226c0d787588d7b132c2ef84010d7e21ea2efc5270a8e160a0a7c4d50715019641c88df11b6019446e40438086053a2e9c5fb1fc50fae416825708a617ec2d387310c6a10c4336869d0ba60fac0e485df2191174e22985fb0b4e1cc431a84310cda1a742e985270b061ba486445d38bf6169c398866d0d3a10048e882e30eb21af42ce43eb88a617ec2d387310c6a10c4336869d105a0a342b483eb08021d3c4208649062d0fae2b384530bf6169c3988635086219b434e84fb07d616742e98651044a41aa0d7c5fb0b4e1cc4336856b035e152c38b868903da18d43a5c649219106be14685a70ad210048e882e90e961a24824826f0c9206bc2f548a38a9213bc1fe8582910f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa1c2e984771a662a34418807b04ba2ac4176819b03021f443e48fa31eee1c9444e42ed84ba00540cd81810f921f3c422887f1082420a03dc66104ba01ec1768ced19de18a44338ce885db1984558819b10ce2a9c692849105d90a1e2e9847704ba0a1c6708cf51a82352c33a819b127a06043e88fa3100e187436c8d2a850f2a1423b85d319ba0a1c53b89fb0ece2b4253dc3bd1ecd29de49e89fb9a7e2a5c56c49d58cea23060308cfe850f34cc03d828719d633bc676893d0ece33a456e8ce4850f01ec301866d050e23044ea8aa515e22bdc69c49d591b629ec55748c19a76236c5788d24850f24f49278d391a760c6c0cd85f71a4233fc4fd88c080f7180c33687310b4e0a1c03d45d3a00a356468b8d330ba6275467545d388ee29dc12e8d3319ba2afc2e98a7d1a7634fc2fb83bb0cae421449a880703260664194876315f929f6699847714ee337455f85d3127a29fc57385f7109e161c7ad8f6b150229f2573c0111a05174e12e85a10ba6348469d85f70776180c927800119fe198c4608935121a161c7ad819303323d047b5832915fa060c7f4835b040630d42f5904d03ae444c8fa820094f7198c67f45d3863e29ea23bc4771ab116ce1d382490f8a3dfa23bc8671a6616cc6668ce715ce2b146748ce719da0d8418f867519ca198c3148cef0ba633cc36b8249147a11dc0c9839915e52b9e4ea8ac5951a33aa4eac67514de33bc2fb8ce50cc6275446042ed9a8a0bb4681492982ca23260c981e08b67401469989290b66344c6688d110336232468a85f715ce33e2464c675063e17ec544859c8b6724a466e8ac5119216cc49e8ad8919334cc4948cdd158a2324301924f154a2bc469c8d3b15ef2b7467f4af195960d841d390a2954b348c6928aa519f52b9e130866312692b763318628958b2b145688ad99a4234e469f8cff03360d84569c24914792b4649e8acd1596066c1b083a70fa2217c81690131a0d2b360088cfa95970044680489d9a4634a444e8cfa958b174c00f831f08c2348469c819b10d2098467f49299252344454cca8119f124a66998a99157e232453d89290bee34ec5408d029253180c53f884f0b0e3d6c7b58a7d150224a469f4a7d99fe29f468148c99a660c7c6908d3b19fe17dc1dd82610cc6230446489350b0e3d6c1f6819303323dac1948afd1fd20d6c8268c34957f29bc69e49298492198c13088c1121a3ddc7a081671252060a558c0a71a012abe3b38d3919fe34ec0cd8261154f17dc49a4aa584c2198c2fb81ae9533335c50a893c952f2a5c13082490022204c49e8d38952f33fc54ac76712792a3e0538d08951b029c6724a89802233e2542cceb15073394540c011127929fe33186571a0d29f633a8f5294f7180c53e4a798cc6341253bc4f71a7929c60cc8a6184c224d252ec1991269296e1b48fda92a3034c0c9895094b316f48f8494f8922268201ac259039200d444345e3929e0c340f985e321e9293e2d8866b04b2122c37487f6949b0c647c34a4b89220da44f590ed202529063de854c892f124424b4357802a0d5a388c3630b8d152e2a5871120891cbe2d2872e93470c7c46b87a10e221822234c497134611a2161c47d058528f680991cb02c91c6e23e8fa6892b129424f84950b5a11ec4bd871b0b0526e612480d88227044c4dc90b48db3129c00a86d89467093c89e418d831a41040994a2584da30ca510c83119ad28560088cce8c230d843084971870625c2434c18106c221a2509ccb11dea0fec7664775814e37d23b0cad916860ef45b042478ec20924123877494233e540c04a0f814e3502506ccf1014a37d2501c4990b052206339845d14622202402c3691f1e42d2364c6c923d21b4a00ec5fd00390dc61b889b5100927c65918b6b03362c4a4f6c07323c5275e31d89d7023d277e182820e932f265c84d457f8ce615fc27a845c93b3471484d4819886a20624ebc59f21e11fd64e1847d0fea0cda4e8c5a90bfa15dc2af89d10c6d101e2d4840688170cdc19e84290815101e2fe928687ff0ffc20346338c6e18cc4e8c2c901bd273625389c388fa30ac19e49c1903219321a8c56b06a126f6274916288eb478c36882f6875711d443585830756117a4dac58b06711e7e23e879e9367266c23e85270a923f9a236c00d08d926ae293852d08b126a62198a4a858b0aac39f82c513a1266e23e8458933310bc1c549978b2e11724c3c2fd040107f61b881fc9307004c00381c692fb329c0418b6e92f716b433790db0a520aba19dc377084e293419b833b0b1a432a1f1c58312e60f8c2d1839292eb11d4616897287c711d41f1497388ea26aa38dc3711fc1109e1b8800b149a0cdc2c484270e3525c61bf858292d320bc23a88891f7e0ce24b3d1ed245925962db8a7c905f0f3c41748a3a3c6228c17b49618a9e256e2fe8a0b0759153e2fe83d50796177c51643ab8a8e153c1d5495787661caa4a9c5b10035253e0f989d0833b43642548461033a22024a2c6730035250e2818a2892832cec2fa8b328a6f049c3b443958cd214da1a8c5690a8e0e541a8486b89ea21aa498c3d50796160a48eca5b065112ae1ea84aa8b9f067c2e74831814e333a255d08f1fd612ac41849199c2a029467c488f911e37ca48bc3610b9118861dd862092270df42d1833891d7131c95748e58cda1cd434f48dd844e) (ReplayFast.packedGroup 6 0x33941248687042a1c8c2308cef0afa15d41d983e11ed225c426d84a308b10b0e67a8341058633ca0e6c49519e60d040e68af2868334cc67a8ced19ee1b1c7c5884319c906be06c8ac501b201ec67a8d33035e33dc1a08ce90cbe17e42d18f5908fa0cf41ad83b311323da424784db13350d0603d83751eb10b0e6998cf70bf21f0c2e9821c835f01ec2d1893c81b301ec69980d9035e358467085f91a12199c16182b11a950b0e68482c3141d0cee2458900858735843338d330bf20b0c6ae824906761c6c583433b833242c20d7c0d900f634cc66e81af087a03f424f9257084e0d0419d8661121a3d0426f8563063210447c384768823029c18c89cb15e90cee3308ab103360d044868f410676114468380150a860d6c20844279a66495c1a0844f0c3a19841a084df10aa20a44868f41033240b4213835719f5127e69983410b5a122c4ab833c88ef071c57c8b0510222bfc248819b0d5a1ad2227c9570835109e33084911132287c22741af99ba036403d8d330d6620c423b81af1a8634e467f85f9056106be699884d24ae0cec23b890d1e82109c40881af0b0e3dac4868f450632348c680801110ea3d3c61b442786320984448433b88ee1f3c43e85f904c22434680814b19f507364e6847d0e3a41b400584270676073424f85df12ea160a43ec4770f9e17e452e484d939a0c6425389b3124520c603d80d919ba1acc69982871062350c69c8cff0bf2066c530483181b201ec66e83e50d6734cc14386b31062350c67f85f904c2297449a8afd03260e161c281e0906334cc4188f59070a2c0a418c1991eb211f41ad87cf0d8e1e1c7c5802724be05923e7c1991a16357c130824902991ace1438d330586350c67f85f914e22bf41c281c8892f067c49a43e588f60874157897b0e850dde2ff83e512e607e449580dd0c750b0e33787e681b3356403d86b310620364161831906ee3e1c55890830dae029c67d849715e90dde03d835586323d52161c3190b5a493a06cc8310d6601ec18c8d331152275406c835506ee3f1c00882c319fd0dde53f887d1f8e0ddc3e785f7121a3d044268af504c22042426c14b15991f3e58087631a050dde6a28aff109a34021aac07b0d6622a44ea80d91a661f3c005906d06ee0d5453a86d9002233fa3e7c9d514fe21f436c87cf15f922a603d8a2b1a7920c603d9005106121f66a88b051a0e21362fb8a7090631bec69e47cf99fe1d8e12480c28df7168c3e546b380f6288433a83190d65125624a821c8d6728547e340d9863216a47dd407b9a2e0364547807b01b2219c21e8a6b1a660d0453283238bf2215441484df09223f6c22783230e55104620883548d5b1ab435989932306264230ec0a715e910461fa87708683029c68540d981b2356213fc2b11a110756684866710b23e2c7bf8249094e25bc6ae418f8df6090206cccf101b234f412e807b1a6633740ea818f11d20d0413f865f0d8e24347c58f970fca061453b85970cde0ac430e8d4884ff35346aa87cf1a5a066c13f434191d2097414381af0821063e12e8d330682063c2fc8d4d0f9e34b43e883611151063e6998341063e21f412e890d14ba3d04408818f0ae215a428791b886830d042fc8d4d0336342c46d84a70cde23d46af835b15a50d0618f887d04ba005441841d580f634cc92b807b050e34cc66e831f04ba0d040ea8f8710b21f944868f4114ba34cc57a8a770b2e19bc42641d590b21f947c5890d1e82097452e831f0bfe0a643378b030302060c0c9820320d61d8c1de8b9f175209240ea4763909e3d6c3b183288c3b060c124820303a90d0612e8a5d094e242458142998b3e443a06cc07b068223046998cdd01b20a1c30e88e9053121061dd8fe88c3b23a430e884091d317e42fb8d549083161c7b58411033624d41308ac11a0510462c38d011a8a098452e8aff0016482206cc31f1a66104443e88410bf234b46a68d0b04c203649318249091e25bc6af487d8caa11dc2d3910e908317fc48688591e823e2c3f2818504c20ac40c1820320d607545d28249077a3da480c8d48831f063c0c044119a66495c2084831921a3d042c3887d126a060c1de819b040641ac5d24811881e2bfa208c2870bfe248c7c8881107ea155c81f8841215e41ac0d78ba4868301ec69e8d33050e495c66e84111a660d0414cc90d1e8220c42c38f6b109e3d6c42c87e51f160c7c47482610306080c54085970cde0754124829895033d4c6a74a77921a3d044188a7714fb001c1804a778b0e3dac4278f5b1ea62c02418c199205a33ec4fc8d0286830c7c2ff859f0b3a19bc2ff85871ed6213c7ad890d1e823d1418f8831068227ee7c38b0283ab09040b3829703ba0752474c31f11233e1c57a4341833240b467d83fb068120c642c8f8b121a3d04496883104c21f947c3884d960a060c124820321420902418cc2f1e9e2bd2208cd330c3a495c699890d0b0e1e0c20884a7002a23d448480d324120d6c06b88e916011046418805d12463e44253855711221042420c26112463e441fa8557215e40fc8358b9e9063167c18f910f0cde20c46178c3d0492030c56f84a7121120c62ff8811924601d47c847cf881e35320c2c84d1a0233ec0cd81848c3b195436c45d3891e0d6c44c44778cae197c6af42ed96063d3c61d42878cc6487203dc07b10222a6403dc287151e)) (q (ReplayFast.packedGroup 6 0x1ad421080608d6b018c28f86b48d8f44544448499094624c235ac42119fd174e90083d70a0e480c30082a713d245644e7820e8a3f174c16a851e8d67029c59542d5a4020b5402887b28d5b0034453468d83324172312c0a71c5518761f986158ace104a28fc51f2009174e053851f1a0a17462839201054e27a43d98117115e04ec30a451f887a147a288c511062e1dfc346451f8146147a280d22d03b2087c10782f912cd0a1e14385008b9f16ec8d945bf833e22aa28fc0630a3d16ce1b185c88adb067c50e451f814a35c2280c82f1145018e38a806284d3197465440638146029403182690c020c7421085011c82421c70a909907ea428c7c38fa31fee2cba280c4210c020c741cd8e15089e3e1c59744fb9f4622d2275cf8715d913167c38b30894b196c70e449583260d6c01e40638e2a018a23bc9170f89018e1348477098a129418e80a3014a10847208f8718da12540cd8b2f0f7e020c1b480631fe1129625284c5814602942108bca894b129405180a5084231b2252c5a3063a028c05284211f0e21e424a8b2f1c861efc3e281990106078c3c1878d004a21cc4d34495863a21e47c38e430a9a2cba23bc477014602942108e1488ef09a401080a50c02113c21080a3165d113e1b185c91169100e0518b3487730664647836313110ed60528ff284d3029413443a38a46075a1cdc3d321320ebc2d186d106710d4633086691c5d09a61348ff2850f100c27d8fae84d309a414382ed814638aa143c5010b2641d213fc0a31c5109a61348a951fe509a621080a31c4906161d1811d823a150c0c241d59a3a199c67c4185823a34cc005818524ae16ec2de84c50b2616240ea8ce905da0ee20eacd33098a337408e925706a10616699800b023a13140c284a50736495c13482ed1a4d06162628cdd023a0ed400585930b1234cc0ea801b04d206146b085f904fd0616134819b030a347467c85f914c10616134819b0b26061413082b10bf234b41b08869204e1f4a134d21f050e199c6b041d5823a34cc92b8cdd098a0754143811d098a3374699925703aa066c4868f411fa107560ea8d60823b34cc00583b519ba131408e84a5092a11dc1cd8d050b26349c1768d59042a18a41b0832104d2355c1248a3d0432064c1cc8b02873716fc678411d9a66002c66e84c5023a16ec252839b1a0a19746938d5704d225bc6a7848f0776239a1cdcd270c52353c134877b089d04762628d3300160ed408e8cdc84eb193c42c41858336342467d818506c21efc400890d0652058c1cd8274823b05e42e084eb023a129c4b744eb9a0a3564158821504d226e46ab44c5876a351a252c5930b12006c68b44958b7a33c223bcd050cc63562176c3610b2a164c2c387b11f4611842e6845b091e27ac17643b58746002c2dc83b519e10ee600d8ce6876b337400583b90b26162400d8d330b6a0ed46ac92570b2a164c1438587121a3dac7a08d171a0a29ec1308ba714ba060c58182031e9e41ac61d88411a9d0f96155876e8773002c2dc8cf100160ee42da8d58877329e4699800b19ba0ee410a8d0504d2355c12480c31606002c2ca8f8687731654682826114ba27ea1dac5b71a4d09a623f801e805f15b4017820b04ca09a44c243a380c234121bdc3a313350d66265869c823b29fc08e8d0880174014005434190460d0c230880f067711744108a2286133d14647400b918223fc005430789d62af2174c7c50fc605944ed824085870fec647400b99e24014005424789021a72005c00b1a79084e0cd83690eca009c2e785d1098a084c123407b8f7a210a005c00b14be01ea10ac5f71a9d06be18c87a10676122c311862524b5002e802800a808b110c1a2400b9a2e0b0c699800b11d201140d78d391a7612542c38629100e34841848340835f011469982c3001601ec10a86731a6623a43548d451492291c18383590db23492022cd330586002c474807b008a335c69d83bb035e348467f84950b0e213c4038f7710c6447c19482e915fa0d6c69f8249125106be69d88e919fe12540d7837b1a7d06be42981af0b0d0d068388afc808b002c161807b068201141bac37507ca357a1bac6590cba342a022c6730952011422f43419a6621246a743079aaa199c681400b858601ec3548d33076a002c66b8a43148a350c69c85f9060e348424a8358860f34e418d830708ee34fc1a08cfe80170b0c03d8d33063e19cc923910f001628541dc85f906ea19641f2c6671a0d0ee66af8d0b1a5a0f946a6437586ea161c1d3893301950ed669e8299863e19cc14c437b8492213c7bb815706f62bf21acd0d70f6247ac83b83b5077212cc1fc883686a30ac4682400b894a19cc28f896b08b60d64822800b06a1150e6ad86671a09127e23f90d8892b350c3338cfe88ef350c32c8d3e8657111c195444f9aae34143ed8d268587401416144278fbe1582208c5f708c6227a161c2c311810d06124892e858724f45448d3300f60b0c66e8341127a104410a8ae6882324f418f8a511596355c6938d0507cb0d842d943759a5233ec4aa889c868301ec33886d8858734f403d8a6f127a2b9c5448d33042b0eec2fb819c839b12a44d1845e835f215c40382e881b3168418f8fc908fe1f5c386925a80f7036456280d919ea06bc6768ccd00f634cc5418cf70bf2197c0e68ce905862bcc1f28cf30dae) (ReplayFast.packedGroup 6 0xe1c4164505a0fa2cd21a4c9e9041a144434081c10db1031e1a480c689f7097438444f7814e2d72224c3bd179d0e7e4868f711e8a11241a3439d888a111c2268f5e86a7136c3c68fc5022908ee7a081619eee24b202fc05f0b461f2c0b0405f80be018c0c280a31c35017e0b086750476018c0c2802b0c06017c051909f1669017e45a805f100e0d4a1b3c4091c9105860b080631fe6061212fc5f71da908ee0318185014638ac27b81611c89061e32e8f0a82c3018c097c0a5030903fe247835b0699017e27d89a080570e74031805f030a03fc015825e825b1f2c651402b805603fc1ce80a70df6329a07fc0ff067e00ac18c839d00c6017c0c2812d06ce04bc1fd816104760a9c1b988a71f0e06244c186b512fd0586031812f07f60c644f487b306e60d9410181dd030626fc7c387c906b61ad47bb81c902c23c52097c12f0c5504b607f802b06320e74031805f030a168c053812d22ca1bec18c89e90f663e1c10181dd20fa2dca096c5a30a0a04b410189e8825b0fec13085a3030626fc0c387d106b604b47b582a7022e136c438839e8a0b0c643e589e90f663e1c10181dd20fa2d7207fc02b00c6017c0c280ff06ce0dcc1b283551d7d03fe0158319073a018c02f81850b4603fc32a86690cc615042db8fc681ff00ac282839d00c6017c0c280a706ae03fc2a0c5a30632180c1b98fc91d8d03fe1ab82610d520c6415389e90f660dcc10181dd03061f247cb8f7701fe3e1c7608b4f236a06640b08ec48a0b00ac1ce806300be061405385410a0a3d1c315c3651dcd15062d187cb06ae3ac2282c3651d65010639890fc80570104015850484bf029c12f450580c6017c0c2836704bf27a43d98373040607748408ca28057097c020839d00c6017c0c2802b06e6029c63e402b80c6017c0c28367005627a43d9837320f2080c0ee8ca520fa0eec57281231f360384230864504864002015c9e90f660dcc10181dd20fa00ac5724367814e0e7212fc041073a018c02f818506e6029c64c406b814e3b0a020c06300be06141b3839d008201ac15389e920f20dcc0538e8b040621bc93884db025a219c7368fb31f1a08f40c3406b8c060a9c4f487b30206273c1b981dd040621bc93884f305d60c5c071864512ba41f41408253167e123426385608083018c02f818506ce0e74020806b014e180c153907906ca040c4e783731e2221bc93884db0276485418b846101c62572035c0a706ca0dcc773404186ce0e74031805f030a141430182a713d21ecc83c8103139e0dcc10181dd014e0044020816702c628ec12182390466064c03583fb137e1b0c1ad81e116d901ae3d981dd13d2080c1b986030c5619140708b4e8083080c02087bf0f8a3d143c88f410c620fec83e817f03061734425806900d6065412f835d0a821b12318c80724e20bac18b886701c63b047d8895c8c2f04ec938450580c6017c0c28367073a029c30182a713d21ecc08189cf06e621bc938820303ba13cc27f82eb062e41f40718b5d0c8a0704003828113fe034a1b3c39d00c6017c0c2836706ca0dcc46987b303ba27a4101837320fa029c0158ad686cf0e74031805f030a029c00887bd13d21ecc1b2836706e63a240ee8203077a185c5b580e1000e467428a81930ffa1e243e4817e86e70a9c18f850506e640821b3c06300be06143d981dd13d2080c301839d02f218c43bd802b1682066404183671f661b6a1b3c31b1f920d9c748477b82f2018c02f81850c6227a43d981dd0c2e00ac5b7462b863641c47e4896516e22dcc124877a8c2f0664315402b81c2001c8ce85150382185c01580b28f7b27a410187b302f218c405381dd20fa2d748ce819320fd0d360f0834d0ac118ae1de862b02c51dee0b382611f3914061fa905f22e90e76031805f030a0d94727839d00c6017c0c281790c060a9c4f487b30a02087c107876785d649c2260c65b1cbd0e763de806300be061463984c1067e06241ce81791c8a18c628285fb854e27a493987b2873b0fec2cf85fb02f20e7433889f51f92386c2fd89e90f6641e410f8bd1041e0ef40a7863111a90e762fd8e610d0223642488e5f1f460e7445a8e1b149a2cd2340c2a7236a27a2260c5fb02f20a9c4f487b320f2077410f820f05d6043c08c8e2b20e22f4459a88b501061e3402343b591b2198417a43738982000a1a9c48f204a26c202fc9630ef60ed433a80f102f20c1c05183530806066434083fb06e6071c02f847d1f5a006c2d685a908b6136c247884b11c220f440585f707663ddc4228e4d1cb21fd41b488a11315017e19f8675071e366c2e6880b102a1e047cb802502fe017c1018937232248b21b9c67507f61f9c70d819906c6323c1b9880a8d03018c36844a78b52006a1a9c0a30ef60ed403187c308060bb433a83530ece129c00d845b12de386c2308e5f1c9e1a0473047c3814619d45458e2a8f7b018c71c47b1877a2f4207cc48f103a116c7ad8f4881e703cc48d80f912951dee53e83b4860f19d418345298e2e14a43a047498cc2196c732471d8cb638b207fc5f710b103ce07f80f312491c6e2fb88408db316d48d243358b520cd2368c0a31c71192610786490c691ad60bc819913e1174e05987490171147e93591212275018e210851f1b521c54210851f00c61ad40bc85d31a791ad62e886b48a9b078c315854c8d6b))) (q (q (ReplayFast.packedGroup 6 0x238c56143e390ce15741f1486990d238f443486671e1d25d60538e3890bf028c00546bf8d7e3baa12fc25f1d6d03b60768b628347029457a404386c216cc0d1885f2025007600e80430aed11de23b899c89c3028c2704973814e398a017c0a51ab5003e007802f000525ae4488eea805f16542cc802e8a4b02ec292899e866b316419a41418a9205024b4c08d006d24be18e892e924719a43328e628db319a48fd46b5a1aa392c32c8e46836b390470a8e4321c62f2a0c6c1b50db20e1c0c6446d86c20d8c5af438186320c9a19ac5490a110a76236891e843b1a0c6bb821d06e6248a10ec29d1b0235dc6de8667043a1fdc6ce8683063e0cd46b68381189a0fec83b86c31b5e36cc14c8f871b762c641308363137e3e6410183bd20d62eda1c0c7970d050cd647f8682853b1ab46268d771b7a199c10e87f71b3a1a0c00888cc843b1a0c2108d77124608743028683063e0f1c84d83f5076632d47c38b18843b1a0c6c0821d1b7236f43028d77067e0cd41c0847b1b66337414e86b4866b1a0c10e8db91b7a35dc19a8db30d6a1c4c14e8cdc92a347dc84b48db8dc22542460c31f064d2206302847a8e6301b48fb455f8c0a11be2818880881b11f4318832f081a13d42f088c0870328ac39843358bfe28ac2af864307a2236c27488a908de0e0419a4553930e0aa223dc503078e426c8ea84130ace154c38982af8222048c1f9421d8b5a11ec157821d0c621b6c27a8a028a83456c2a0496783ee259a3d5c3630f55259e30d81b28a471814291496588c6024a291c1f907b241ac29191088c3b0bdc7d791d50c39258e133831692af48e436549558b460ce20d9c1b30b7222722a0c5410cda4a4a4a8c86f040347b4100829b05fa0aa2398d04b0c861cc440c84128dc3181417c8305041e444a123c5ad0cd61b8412345d185aa17424a5d1e31f5e13f4417493786c21bb23ffc3630ddb24347a28345204e418a173c0e1000e12a42f8870f09ea0b9a07ac4a901ea17c437687fe88bf28c422f48e3891e238a354c503063e000c09191b90222154c06487010d5124be2fe91d889770e3425d462f8c5e0ca2494c01304da254452c4925876632d217ac2f5191d248e0518cdc8d6b172c26d832e87570f442d485fd0cea2aec1d5856b0d69246e7ac855d06fa18c42c1886b0946266a2bac47d0ae9245e00990729213004c45347b5863a0f4c09192430f6a405484c8437136923d637991230ad22862474c19f1495236e398881921912366239886a91ab06444eb48d386d2067c4c483429183478c31f8fd5105d22be239857e864b161c7d188070649222e1b4888a8f5717242c344fb9f4613ea236d03908d9102e1e9847d08161eaa454c5fd07fe24c41d64081810211b2451c66716e9147e1de851e888b0ef422248a18cce19a4749489f8cd23a3239ac3c10e551a063bf922c84570a9c4f487b30c061a048f68a870e6a08aa44ec3170412460244cc5f71cad22462fc8f248d7f17dc78d43678d7e0d9a446cc951d22198c70a46838d0635da444cb890ec63cea43ec65f1d591fde3fb8d9c825f04bc6f448759c0217d4705467f8cc61adc33f824090e7195c59b487183e20e8c7d4486f8c0a402c88282df13be1da20c3c1871c7921a632f86631c7d218e1b98848909b22345fd4849814634ca421c663108501ee32e807a9087195c71d408584921c8c04248418ce6167241ec0a3023920c6337847f07391ff63fe8dce905b05d495a817690533aac32c8eae9023093c7f247fd8cc6199c66547f78bf236f23f1c5f919891f7e2fb85f91e711f6e72f86591cc51f4e72a86591ca11f3e333865d19911f0e2fb85f91cb91d2604c87488f7b387c32f8e208ef717dc65c47498e92196432b8e688e93399432f8e668ddf397432c8e588bcf1bbc2f347338cc6199c70743238cc20c8a35ac46f12d10eae23783aa8a2319ac288447582ba1ad21bbc58d06ed0ce623a8338880f0f44203473187a22742394c2fb0e511c661478a68839b19cc0e646fb806a293a36dc3c9067914ce89a89c0858b14cc16244e38bfa138a362c3050e6506ae48781aa8d7f19a43a442998b6a0a6201ac03509791aa628189d8803b0f4400e4631879e26f2315c5f924510dc61e483708057057401545418c061c62288c5a5244d0e762d787f686cb028c6e5412f8bf2382a02fc56b1eb900ae015879706ca04bc02f8f1286cb00ac3cb836487130dcc051818486cb0e241b2806087130e741c4450582962cb21cec79700550e46074899887133914097c0a7025d0d262fb8e9c86572004195890c825f017c727806306ca04ba0e0c585073901c626d82a70f29017e015805f00e21ecc0ee89e904060dcc0e0907d16dd070605381c081db17dc5bf407193d2083415387b30c063d3c03880ed0b3614443bf8541150e0b24115c6bf0e2d070602f87b303ba27a4101802b06921414076c7b313d20a9c3018f4f0b3601c43bf820705920b1c8f984f3133d01c600281c101da0e4401b8389070e01c40878117024a08aa1c8c1c112f10d2602f87b303ba27a4101802b00c61414301866d0f6607744f483730692150472286ad1c72168470d8e611cae19842fb83bb0fba2ae423087210722081c35245418b42083436f854103821ff4472877e8a831b6487d8132869319b415386030e62007c8e883490e2e) (ReplayFast.packedGroup 6 0x106a027c5770c0e0b141ca804f0b521b7636e80a71dd6245449083b303ba046c790473389fa0a8c08b46dd8bea38e472f891512421c8c1d990a68d23424c91881f1037202c449345a9809e181c16283950b5119960f485e585460c5a2d4c5f50b620d5c20dd00900d608161cb87711c49013e303804f040a029c3ae404f8b52181c162839500ba013c4cf80af8b6238fc59d8605122a248445d8853076607745eb878b134d013e20d81a5009e02ba2d4c5f70c0e0b141ca85b1201216a22edc1f10bb50b1624581c9097a00cc12c85e5058a00c232dc0a71e5118860538ec88bb705cc0dc91b68b5316a41ab8ec88b53029c1ab8e308a67196c4b2450b914226d2205c8670815091e2b48246830f210c0c343778cde0dda244c5f70c41109e3998dcc880f1f3c9114005800a25a2142c259110d00261428008837b06f4408400f801e00221f3c83f0a150f861b085da80bf159c02f40918b5a00cc245903d01210ba62d483e08123002430286e1012221e41e9894b10de47b417443e187c212221e8c5f50125007644283d1080e3d0c299801d060a4a121efc3e707be109a31cc29f116118be1fd8f708c3728fc3fd8582881b1c4c206433386d20cca2decf9702b115de4338553843a363a204c6570d390ed65b1831317110d062fc8eb6803b15dc40c801c864f0d841a04159901220540ac40098c36002410e42ff933a305a00fc6690cba302a004c01f14fa0022136c31f0cde41ea004c00918e600242aa41b18fc632720aac77b193900260aa826d001206c400f426d8802007c004862f014606140d8c1f703620c9a11fc6690cba3a3a102c5f51cc506361fd82fe801300240aac8c1003d002611f8155040a007c0108e451c36196c2c2861b00121134225844711c227f436e8e3b06c216f40c68e34847f08147228155040a186c00f833f14020e048ba8e1b20ee38e41da8e61144a393a102c63902aa007c50086670cd2002430d833f0146004411e823f030a06241368eeb07f6081420483951e3e18442a98f188813180c8c282a7119d081632a8409040a0c3a136c6691cf63ecc450888d0c06461413688ca8c7318bc0aa801f0c36029c74686bf121a3d1477583fb0b9a1b0c83b835b12163c42317ca01003d154e2dc818c8a871dac2c1453797a619645eb44c18982391223bce3b0bf2399a22fc3fb0a850f7692a8e388703226471c433b878225da195ccfd1c6505561c0801e807319a4451401f88be31cc30d815507f6242422f8039166a007c70d88e324aa01161b18c8f10460bd440784610caa0cea00fc61b0072117c484804502aa2cd470d801f24aa0d8c1fd832a803f0d8c00f836307f60f72195cc8f1e8a0cac72243dd904648dc72241558072055402289090c36117c59a8e1b1c7217f4184c96706120f1a0aac0451212117c01c861b166a055470d836307ba007c23b85bd125e19943484477861e161c7d188cc87bb154c1ca86910c5d055630d85f31c360d8c1ee85a71c720c742d986390f8a05541d9832910023d144664155867e0eb41d784fd082610a4215863703ba11dc0b18193230e393a00fc33f003e24a40aa43dd86c617cc71c83dd0f0e391472f862f117220047a285368c5f391472f87111cc1154e1b1833f1252323c4058f5b0c5e154a022c9090c36117c0228899166a395c1cb8906808b23fc484845f0c36249402289231c89199671986651c7d26d671086651c29011659a89b31c8a386c1b1858720c63e8c02249259212117c01c861b067e24a459a8e391c36249490046b59c76196471f4395872a1ad24d9ce630bea395a330c6611c89255e73485f51cb5253e5978665167524a61fa90d122e51b769078e32873f0fec1cf468f8d1e331234ec3fb0dba2a6a311c6df0cde1a74311841e84570da473e4205840a08aa348c3630b0e3e8c3c28537868a123c494451f92ae1b3a22fc8ff0aaa245c01c861b1212029c4d98e8d0a3e2dbc102845f12d61a4478d451f87f630245b7851f0a6e253a4d9c0a7122e3baa4cbcc0701062db24bcc3fb1e090c261fa830892cf0d8c28189b1065211841d98996929f3c6c4b38f1286130c2440048c592de23143eb49079c361a4471c48cd9c3639144a78e608d230fec1b189068aa738ec71988b91c2509a61e88574807300e468288ff04d1150e34888cc88d338fc2c08e3687d717cc2cb87fe87bb0d8c40a880907ba323a174c55303b509a61f58039802600e200dc58b0b2e006a07ac66904d1010e334865d1e4100e630d80a3030a0cfc01c840d084218145818d170a86004407a8d590086355c4b7847f0cde25e424784691a8d010e30285b30f8a092402181671a8e07742dc9105052e0ba24d2cb6906c63a1a4c2c3fb134925564ae926f0cf9186e433861b1c551dc68b9877090cb0ecc4aa461b91fe261229bc2ff206621920d8c61b0b2a06c222fc5ff0c3607e449591b70a6e249a13dc66f08be09ea44ed28b0a9246320d8c1b11139268e26b8392933f029c792499d8bea308a4c9c5f517112646296848c931718042839201243604524bcc5b912f1261e0518d2084af095c86942058026000c2ca810313d21ecc0918209040a294c55b80b2930b029c4338ec284cb0dcc2108184831709940c549839c321ffc599497f9c62197c717497b90ce38aa4bcc31f0cde29ca471c3632042)) (q (ReplayFast.packedGroup 6 0xcdc2c684cd1f59013e23e804f0f3e266c1c1886a809f0dfc1e48336809315dc18c8f51009e0e5c08e8033145611f44338109094e0ddc174857507b615f452683930ad246e407284c90092143a084c04f072e00cc433811d028628ac3a4847d02f229340e381e302121634486845b1f5a123c8c187390022052c0d78e2f165638a47138e310dae06643918994835f24347a2845f068a31bc1b48ae0809f0c647a8811d006628ac23e8867081a013c253837705d215d41ed857d149a0e4c2b491b901ca13241f380498092034405a81f723cd013e08e80331456219c20681430e9229340d7804f0bea2434282801103c711f4433833d1fc210bc1c985710ad246e407284c907de25741f3414394be00ca043c0870d69047618c8f51023904262fb8108823b00cc08e85770b46251423e8fa71456078c0a1925483c7086408e41438bf2222405b411d80663d641be814305d2186c433840d0946266c27c86d10239050e0198867081a11f43f386550b4625147d38a2b0286078c2fb8219806611f44808f5906fa157410c84a30b06091e29a80b5018a229a10cc47d12020ecc3f3865506f5078e2bb803308fa28ac2d18fa7128a1f9c32a8867081a050c7ac835b035e17d448681e31e8a1e0c7a08e2318d62cb41a181991311078e2fa857708fa24047d38f5906fa219c20683b30fce19541ad890d1e8a078c24784a3068a0f8c5a68c8b0a9a2f9a0f1c867081a3d641be847d120226ac4cd861b09f220f20d7cf0f16d238fc3b18f0c828715dc433804f0212050c714845f18e1050e2bb81430df22d4c5388ed8828715dc65e8cbb0ec62ba2084c5f90f861f7c5c187631e6d013e71b8eff16c21d8c7804033806614fc084803302ba013c78d4109806614fc019815d009e029c72b409183d21bf203dc1430e6500ce03d860510f2024432a81090b5a122c0e4803303ce1b6c8aa830f035e16ec1238a4d072504261ca80918d5a01ec302887904ea00cc8aa85ad09161b6c0e481090aee024410c81e308ea0e4c26a8031048605947bb875d109d078e2bb807b10f2042413a85ad09163e240e48033012208641d981e306b605e43fd82ce84330d6c2d68f890c0a05e47d3838304320b3e3ae88db121a27844a5427586323d44167810900f621e42bb86050eba216436e831904ea466a10ccec91d7e086476042cf821201ec43c85770c0a168c1cd8339076629343ae88590dba2dc45ba8b6d07522b5a0f1cb4f1d8232342a68be8821301ec2bb831903c63d443028879006645540e4886d0b5a122c36d8f8902f2024452682cf072615a426b84d50062236c2098faf016a042c084853b01a10b3e0488a4d00660ecc0e4835b0b5a122c7c4887902f21fec46d894b07ea0d5c1a18fa3014e26cc2c341e386323d4418c8f8700f615dc16781e286af029c5958e29178e153463441e390f2181418c80a71366216436e8b3b16662cdc56781e30236219430288590dba029c32784c4859f18141e985e1075e41cc3da889c843317d413a407b80f60b3a109c9230b51058610381d680f701ec0b0896b06323d4401983b303920d6c43385ca82c300cc1d9872b12e501ee03d8eeb12ea01ee2bb807b12d629345b78199018e391203dc3191ea215dc0b08395149a01ec109835516aa1d5439342138bf212bc4228f770f020c647a889f314ba1d94169827104321d5452d8a37042631ca10cc3550c4901ee5c483551dbe3cec03d8e6282c326341ca83191ea215dc526821902c217e42d1900913c505865c485a3033205842f9900910b2332463c8f8b112905860b080a724a908661ab862480f7092403d85f704311b767c58f971259058618c8f5102c1196e07180b882c3168c0b0900915dd188675a85f51d79058642c8f9702c2213a2e5cec3212a329a2d4cf250cce39120d7c395035e0c3a27bc2030e11137e0518e56870b0c5c0a287b8858b21247114285a00e3fd2057c0a7014a340a027c319009e15dc7a881790c0e0a141c2892103ba24541d980af02361cb465440af815e32b2142c035058a0a121c2c3191ea2329c1ca83850d5a181c3d480af1206293405384df18de31d457087350b9627cc5c88297040620ca1e1d09303e206e4503438587860e541c283191ea23f3c18c8f510b62176c48184df1efa3f2a20dcf7d17290f0e18c8f5119890e160df8384840b0f0428e40af814e31e2027c1790aee16c4027841b10ce02bc01a8677040a17040f34205815e00d418783c3040a0b3c2fa85b1201201aa102c30f059e17d42d89009040902be3038179050a13dc1cb891512420ecc0ee80af0bea11443e7865b0b521884053833316e916a60538f2a88a338c459d89571caa399c4748e4a815f0c3c057811b121a3d143c18f4102961f8c2d48451014e2dc22d4cb8b11a63b820a5ce2d1ca239940a58b36815f0c3c057890d0f9e3d143c18f410b5211440538b748b532e3c4698ee489ef05e4142830f078617d44868f450f063d042d48505158e0f3c36e814b09ed1b764698b668a0b388c71e85051c690f0e3c5876a850b09f425e8285044e0f0a20dc57706aa1dc420d81790df60e5436e47e3814e3c521e7c0a71dcd07961e783c912e207923e7c0a71e31106e0bc86fb072a1e2c2d885f708351e2e2fb83950b6240243108e308ee325cc792476b9de2029c71f45a98b62) (q (ReplayFast.packedGroup 6 0x40a21c1c86300690dde43383578146349a081c867063e3d4464540ef8cea0c7c23f87d704fa12f412c92ab0d461c342eb859c806b00d40778e4481030ddc638403590ce020438a80810a7e03bc0198035080102061ab860301de00cc1c1853f010216bc2d28393020607c40eb82030efe093c1c0898e810314fc01990bf02860e141c9827d04b207740408bc71c520ef42fb8789109d0206019839b179e2aac726880d06c202bc1fa808114c50e6e2fb83bb0c52213c3c48bcc87270e141c98e29082238b21c9c393179e2aac726889921ad0e4e2fb86291ca214cc5e643859c4638d471b8bc9078a0e0486b41b9839206e471484231c990e0e1ab80ef0a7e0dfe8ba8e390d86395a0dcc5f706fe06e4634437f873e11145e3437d870245d413c86c308910dee71190371c790dde63a841118d506e63148c6e82270d840898bd30ada2cda089c36108c61fcc08984911671027e8f58725091e158459c4089a0e20224829917903720ff404f435781de0d560198e1a86a71c5470943499c22319c59488d31c2d091e0518d4081df219c07741e58f3227a20e4c3bb077a0402077c0a71d8607240779267014e07941a941c981de12f40c992672466029c0e4803302f20d241ab8e7a81df0294077853f03cb029c1aa86291e3503be29f837b06ee02941aa80a7039200cc0bc8357033e0794077831d0e0503be5fb8ee916ba1a6c00380e103c205f424784cf0ae2177438780ef048e18fa0f2c37d0e2a07921becbf71dd20f1435f90d686af0d5c78d4377814a029c0e4837706f7004485f4377832600cc0bc834906ae3ba21a4c31d1f0e187c0e583490e310d5e7758c09063a1c541e28f870e0625f43ac4355814e0724789435380663a320f2c01103c90d26153898a867b44bc3404333801a0cca19dc25920060e7219cc31d0e2a3e1c01a83378e32072a0ddc1bb062d086677c846d0b8e3bda0f2c9c504320ba430188bb0ce2079401a81750a2e20b2199c28f04ce0cca07fc90d1e82161c7d18a9b01fe1732199cb270e310ba64e281b714660c5a10cc6710c060a943a68218859727140db8a3307090ace829917922fe0aca066c139001a033215bc89b1d9e14cc5f5428784d6448a10cc5290e3d072629f8033043219b425e81fd03260a1c15b88d103910ade12f8a611db90a1e0de85a50c06086413e81e9225e096427684bd037e064c01981fd0cda19e42e18287063a43fc14d88d103ce176410185d709ce05fc3e887850596029c13082b706c6009c35389ba859716cc5c342879592098405386bf1269086603581bd0b4a2714048831704320a940a1860300660a1c14d8203006a029456480a704c2060c3e885b300420ade0518afc850f06f42d289c501220c5c10c814300660a1a157c46312f10a1e2738ac9050e029c35f428784c2029c429885910423e5c0518183040627a469d8d330e3630d2142c3491d01086615286030ce2459c3a6871f1ef61c5c165852483fb12f40dc81bf04b206f42d2866d0b6a1ba436f848511ca0c5c3a686090d960adc25d40a58066139a01ac6010a0e480486891d50826155c2b382ae806700cc01580350f9616c42bb4035806600ac2bb80a5006a00ca096c12d0e3a3892096c6690cba3b12052c033005615dc05280330b6204b410c8286814b0c647a88285014a04b20a7c0db02621902052c14f014a14fc44c40a5829e39142d88219006605e40528d050bf6136c27984ff1ed2160c1d981fc825b053c0968e2a850b053c09683551c4509d626d8f7c8433120c81e414f86aa053a0e4c0a7130d053e096806a806b05e401a814e825b0c647a8812c828727140de80910efe0c5c152922c81eb03d40a1412d806605e40158577006a04b40a7c043098104b6019802b0aee16c485f8179006600ac2bb8035050a04b415387b30a7e0ccc0ee814f172231c463585f71efa0f041a98586829f05e4019802b0aee16c414280350a7e0ccc0968e391132402201ac66d039200d2096c285006600ac2bb85b1063205e40a789c50f6614fc0f482e9066609d40968f8704310cce28385fa84eb05e4019802b0aee16c414289c50a7e1ecc0f482e913d2080c0a783191f0e09d41fd80a7066620145b6833b15ad0cce6028f111e2a3c5c0c685f70ee50ba64f486030ce217ec10788a508390b3e8ce81728433029c10c4275879e029c7778eed06662d72123c13b04dd053e1428033005615dc2d8831902f206f43019167138a27a429f8091041e17ec45284ff0e82186c0a7857906fa244c2c985e6806b122c01a839c839316c424581c9097a0964818421995ca0864655412d805615dc2d880a70259079612781e484330ccc65441e583ca05cc30f81ca83cb180c0f48685225e3dea0a1cc5b1c8904760c0817f04ba080c178404f8d7e01260538380806700cc024804f021316c400d88ba809f0124019847d10ce1df4027902f085e04741c98571021214fc1f7411d806611f4024877d205e10bc0278109003628ac0a1811d048e0fba0f1c62b01463dac71485811c59071e2348e3a835f18842fb85f91db5050e2d885e2821311f431887130c7e246c084404f8066012423e877d205e10bc027853f08fa050a027c033009216c481781e50946013a08ec79f138610bc08e414387de14d47cd411d9386473c4cd410988fa219c4d1879f1fc2) (ReplayFast.packedGroup 6 0x1ee203ec07b0b323e1a03dc01f00f60794482923102ea271403e871909da1dfc09f81db05c2028203ec9c502ee05d4918807d066608fe3bf81d080fb16442cb807d05f60a44141851e83cb01ec12782550efe07942c5816d03ad0796127807b04aa1dfc00f81e5047e22ec0ed82a905c201fe03f87ed085a189a11fc13f00f5079612782550efe04fc0e8c1db0cca075a09fc5991ea101f63bf81cb03d207c40e88317027e01f20e5d00b0cca0a6a077c77f01220f0c18b8a07054604fc14d807d822e043c19a852b00fa14242b591de80f700cc0bc807b01de16242c5858d0b5e16940f281cb03d205bc11081d683fb038c94c41fb8d8a072c17d830301c60aa48bd929883cb099c07180b909a2174a0e5c1cb02de07bc3428287062d03be03d801f02ee07cc077802f02f2007c0bb81f300b6072609689c502ee05d4918803301ea0a3c14180b90166174c298857911d645848f382f681eb05dc0f981dd02ea064c918801f09da0a8c09d868f05fe0a6c0878203023205fc3e8878d008e029c041894081df05e400f807b02ee07cc02d81c901ea03ba0e4c179003e01ec0bb81f300b605d4019814105f60a4414782830172174c2b484c70eae1b320a0c14102ea064c00f81b589da061e1518f81126a080c12e813b022e043c27282f0828305d40c9803302820a3c14180b90166174c7c088eb0406041c14d414182ea064c27682a3246a0a6a096c53f08c903be53680ef024b0e7c67e407b80f6041629f80a706fd03ce1b182f5055e418a03dc24f04b2007c019853f00f616242c685a502da44148058203020a09740c187d11e82201c48680a71cbe03cc4a0410591ea1fc203dc07b003e03de29f80af814e26ca017c02f0bea02ba03dc24f04aa181449f81e9062e1a1445d8259003e01ec3128587105624347a290ff0c0a16cc07b81050d9a0b3437982f311f50416247901f128d03de09d82a3022e043c26d80ab01a2123c8f5906f16f501ee12782550c0a24fc0f4831702d20c74397807b01e903be2c38807014e03ba07aca6d0c0a161c2d9902b166901ee2da90ff00f604ec1518117021e13c405580d1093a1aec2c185ed086a17a2044ce250cce3b2202dc259097a09f42d7866b0a22016a020c089008103ce6cd857a81df2b8463a88b918d101c6182830304aa07ec86f405b905a0e74148810480871cf431a40358f2a003409c8a35024a14242a3870f0281007e0218421003e16bc01a80110981010e00f85af0b5600d4019804300b603bc4338e111c5238b471183bb0cae01c471740ef80b6007c2d7803510ce04b2030c36d115644848a7405b8086007c2d285af0b56162c2c480350caa018407a80ef03e2075c10180f701f6016c49980f281f716f485a40f78b5e1302077c3610b1e161426080f7039203bc84a8f51172103de5e481871c6e0f144068f510a0103d62d285af0b56161471a90171c823944726865707760674729405b80b645ea079c873167101861aa80438022007e00f842102f200d432a801f00c2219c2c28033217e03d40218e111c5a388c5e38657077a0674717404381ea007c0bc80350caa018407980f5217e007c433831f006a19542c291670f2e45d407b8e3900860c9c5e640f786aa03d601a865d003e05e432a806106e6028c6ab40f39cc2195c72f40ef877a0d844738ab31edd01c62c2819c80c311fc077833a80870ef40ce401f806a01841c18035003e018402184c080df06d47124061803e00d432a86630cd2018401a801f0cd21974790804384fa07a425e853f217e195401981790085018646882468087173c030833880830acc839905300de45e200fc0350caa05e400f804304fa12f41138071217e03cc0208e2a81e7180c32a80f3063641c43068fc7066e072c82881e481e70d447124071803e00d432a8669047e01047614061a4ce180c30681fc8087007c01a865506ce04b4020c5bb06363f1a00fd0bf006a1bd40198041003e010c33c926704fa077470d8e391c9e2f441b08585077a225c7b7891d1006113407d88571c8603dc2444043803e130401a401f808200d40198669003e09f425e825903ba064c44f8eeb18120ef43c487c9047a060200fc65d0cd21614079801f1dda3c541de8361212a3dbc030807101e901060198035067e010c020830707071984730430780660cfc0218041006a08fe33186691e45010e01a84c1008600d2020c259008207f2079c23f094a385201ac035084203ca152c3571c55050e5ca8093192103ce15280f30b5600d443380330286384471189dd1c510a9607985a50b5600d433a8033054a0c1c0088393070207c434e838307660eec02b8983011a31c21c9c5a50b560c7c0e483830bee393440683fb1ea231c21c1c31f0ffe1a741928b311e9e31ba183c2a501e616940a18e3506c216ac01a867507021bb202dc95f095217c402d86c8854b00cc70d8143802203ce43380f31c5600d4079837306ed03ce01a886707060e4c71c80f30f2e45d485f8e4f21ba2f42079c03507060e4c71c830706e642fc4e2812b037a050c0488317054a219c8ba818906fa341421282eb01e50e4e1aa8383806a0dcc85f839307060ea43cb8c3907f6028c6a390dd174d0ea601a8373217e050c61c83fb0d86028c6a78ba703e60ef40d28cb516050e6e23f8876872700d41b983858066))))) (q (q (q (ReplayFast.packedGroup 6 0xc03881d70ed21cc4077402f805e00cc01680111c3500d6127865a805f00bc0f8909308ce3d44017802d01de3fd401989ee805f00bc02390510069011e00f809e806b00cc01680351cda007c749802f0a7e3a2c2fa8b410a16019474489f3092e161c10184fa806b00bc00f809f003e00bc01a802f006600b41cb80a706a500be019802d005e40d4019802d005e029c48c402f806600b400f850b008e385463e8bdd005e219c736402f803e00cc0168e930a7e3a2c2fa8b41138a016c2c38f6b031a39ec302802f03ba24fa02dc01f006600b4749853f1d1617d40bc84bd00b6064c5308e90805f181400f8033005a3a4c29f8e8b0bea020c74788590b0e046c3c3834f1f2e3e8c1d988d3075a3a241fa81bd005e01a2023c53f003e00cc0168047014e03ce71085f51c31011e433801f006600b42858047014e384c7108c670eaa3842023c5871f4621647cb878f0f0e00cc4e28605127e07740f480a706922ca45e28c67037a020c18b8047054604ec944407b83e2424c2338f868097091c0bb402d809600b47fa404b809601ec7a788bf0b322714519823e80f7012c499817900fa012c037ca3305d203840038f870a2a16640e8404b8066012c0f8923301de048c855807b00de02ec05984d31321012e433804a80df162c0b6824f02c1012e0bc801f0a7e03cc02585a5005a00cc3ae8587100e004403740f3861e016c1ca404b803e012c38a80348097007c025812d0a7e00b42c388071d8630245b785451e35012e29f802d003e1d74302893f03ba14fc01680f3049e038c02580b281e7181449f81e903ba271429f802d03960c5c0e7813b021e012e08c88590f1e03cc07a804700960f144cb40f595ae1eac5f440f395ca1eac64640ef83e242ac8fb91b7045a26a40b9858b03ad00b6433802c805f080c0e8402d803e248c0168905005a00bc09f88ba805f2714017802d01021dfc07782e91e9e16640b440ef805a007c017809f938a02047a885990ede07a403f4081849e1c640ba407f8efe0c5c0a2807e805f00b401781f123ee01ec2c5858f03ae01b4001407b83e2048c04789c52272281a017c02d120a00b44e2802f14663d3c2cc823e805f00b400f802f006b27147a880350272166403f823f039e44fa032c9c5037a03ba017c715005b007c0bc802f0b16163c2d2806500f607c4001876f04aa01c4896802d02dd01ee017893300ca00bc2d285ab003e01ec53680f30f52029c0dc832a80f7019401785a50b5e16ac2c5807b003e027c083825502da1dba032c02f0b1605e403e806503e247dc85581d7219a088c0dd89a880cb00bc2d285ab003e057403280f5010206bc2c382b7106a24cc359408181ea0194017807b126616942d785ab003e029c04081b9038e086441a8b2c81eb019401780f51266041e01785a50b5e16ac00f80a71656389c7148e31107238b2082cee50bea3b6207ac02f0b4a16bc2d5807b003e24cc04fc58b014e027c4a0895708a21c442fa8e58813f24340828463029501f60f7829f1f99019601785ab0b1601ec00f8179049e09540b681d103b2080c16f826f00ca119403e4065805e162c2c780030b4a16bc2d5807b003e001c31280650d1e029c0898e4e80cb24342c38f450b66029c04f8b30805f271401780f500ca48c42204065805e019400f81b704b207cc2ff90f5034a06fa032c0f500ca29b4079801f014e03de3e18e370bea38fa07ac07b003e019409680f5246214fc03e40f5805e0ba407a82a302461ca441940f5803e0194096853f00f601f64868f45014e45d41be837a80cb0084017c9c5003e00cc032802f246205dc0f9807d14da03cc05387c319f903ce05381250e8901f694c860501ca03cc8f2807d136e02ea079c60503c901f630291e501762604286856b0a924a3a017c06500f6007c0bc82590cee00bc079807d14d903ce12c85ff03e60c3434a90f508ce08bc2ce85d5066d01f612c801f014e0204092895712821c4423b402f80ca29b429f8605003e029c01787ab0345019631280f700f603cc03e80f5006648c429f83ed0cf205d425b8177044e064c00f817908ca06240a082fb037a0a441478753041e0e3c32680b90166076c21d84850a62042c08385830ab6123c8f58cb11426019452b86a70629050600f853f08ca05d40c981b4820b418c3d58f6281eb05e40bb8175044e00cc0f280f505f60a3c10780b30216076a07ac175032627140e880f5246901f607b923100f6007c33b8105037a14fc0bc85c103ce119403e410581ee007c0e4814081e703dc0ba819302ee14fc4e2801f0be6165c30280f3244a061c46e40f78a7e007c12c80f7020a22ec0538e2d178e38a4718846307a10416302810480fb029c03e40f7841a22ec12c853f00f6007c05380f7025a01f207bc0f70f562cd2106c25901e714fc03d801f0be6166430280a722ea01f483b82f50bb6131203ec08106fa38f407983b480f701ec03e8f4f0b32163c174820d02d3076c16e82ca80fb01ec499807c81431f640b482a880fb01ec4e282e900fa48c4070826b253204ec951407d80f601f40504247837e43d20f2cfaf05ee475430a9160837f19448748573254e45320b4c2e32245028612c8a3305d2001c070826b254614548b882e110660b3c0b481bf03ae16442cb912280fb01ec51982e9138a01f40e882eb05ca) (ReplayFast.packedGroup 6 0x161c71483111c4501ee12681fc808300bc2d585af0b1a00b400f8033006a26cc03081790066007c016802f0b1616bc2d585a5006a26cc18f804710ce057402080659ae62ca47108e1d1c32442c21f819f01061f342c04041808200d40bc801f005e162c2d2802d063e011c2d585af0b1a1624433803300ca389c7168b2b1c6238a45e385810f0a16fa032c31f008e219c03281070fa61bbc308808680cb01ec3a4895f03f612a43798255014214ec3674041806a05e400f802f0b161694016831f008e16ac2d7858d006601f412681d101ee080c020806180ca319a020c58d1c3603dc43380b100821f4c29b80871656067c030406590ce2b8463484070ffd010607d869d0ffe2cb201ac011005f00bc04f8035003e019429f89b2806b05e400f802d005e01040328867006600d45708c6718d2101c1f585871176201c5c885450a7e31c201ac179003e00b4017804100ca219c0198035012220b408180ab1c222ca47108e1d1c26385c1fd8659111502ae0bc801f005a00bc020806510ce02ac1ba87d30dde021c30883bb03c638c2055c033003e00b4017806510ce041c45d91750b2e044c34e8e2a812300d40bc801f005a00bc0208065138a219c0198091062e02ac7088e211c3a384c67c83fb0cb226b2055c065005e007c01681790082024407a8867006602ac14c874922ea38e43d882788157219c08380ab0e91041e07782c519f638c43a38e2881df161c40380ef07f62cb471b8545179103be089827905ea1b0c3b040b1a2ea0df4089403582f2007c016802f008201944e288670066181445d876f03d21a1418b90ff006a20b40a2874910b224343c38f971e8a0d2403d8e27165616fc5e3407b8b0e0d2c2d98b30806b007c017860500ca00cc0bc802d10ce010403d87490b0e38ac70d85b3166900be032802d10ce007c019853f01de00d429f8867005e2714096814b016245d418b82a3020e04ec08b874909b63dc4089ce131c460bd459641038bfe049207ac1f111761a44493859708ba116c2958742815716d403d8673095243642f8826b01e90106020883080cb02ac0328384819734742fa8d14815700b443380330a7e03bc0558035861606f412780e3006a026c1c78176815700cc032801f005a00bc2e280ef0a7e27140a580b1062e0a8c09d80ab022e32045c9827518f502c629f80ef02960fb4433818901220e3c0b640ab806600b429f89c50296007c09688670546041c09d8e73022e043c26d84f90ea23a041fd88e1074a123c40f8f41023a064c0ba80b10156116c068859705ca0742032c11300ca007c0bc802d1062101c61c8033005a219c1c7801f0a7e03bc065803508c2052c3d481430f5a418a065c02d10ce03bc29f89c50066040c0a58189062e0fb40b640658232019404fd1390101019608c8179005a044c4188867003e20b404f85f31176032c09280a302c201940d74125917607cc18690f5045e0cda065c09f0be622ec0898179105a04640168831138a007c3b781e90d0a0c5c04d90ff028a050204fc11910ce0d5c0898179023200b44188867003e049404f890d1e8a028c065813e824b044c0bc882d023200b441889c5003e18143b7868503d20c5c87f81450e9204942c341458952436417986cc823300b400f812d005a219c08980330a7e03bc1c78187023205e4016886701de14fc089883100660e3c4e2801f029606241f6816d062e041c3a48144823300b44338113006614fc077838f0232061e185824f01c600d404d817782ea11cc23c828302960fb40b985830c9a41920b9c4a3027a034208cc179005a219c077853f022620c4019838f138a007c0a583ed031205b418b81070e9204620b6c0ef03d205cc49f84b7045e165c21d87a312be150a0a5c8671101044e4e2802d003e06f40178091062e044c2038c39020700b4433853f01de0a8c09d811709b6140c0a58103083632420a5c9c5003e00b408382a30276045c27c8751021e04b442c8f97023a064c0ba80ab15d60a8c09d811707d61ffc0e8845705ca0342089c1bd138a024418b81130be622ec04d814a82d334b42fa8d248297007c016812d0be601ec017814a82c334cc2fc8b0880cb34cc5d183fb00c9052e2f988bb138a007c0a080a324ae34ca0a0c01f0a7e43fc8af873b05fe40ac04180a31ab2098447888f30dee356a096c5f310ce14fc23d812c822706f44e2801f005a00bc048831702261d240a08377028b00b4433853f01de0a8c09d811709b6140c5f78ed51efa3ada0a0c119121a161c7b58f45003e04940a08b0316c626145c4414186c6028c09fc5cd1a65049630285b320550466016853f01de0a8c09d811709b6140c3178b630b0e201c1b182f50652114c1e28bfc822700b400f802f10ce16d433981e7037a27140488317020e0d5c04f87ff0d3a2d8a083c2a309524364135813b056a034207dc6550fa603ec037404188fe09f425e87d712de0e6c33792ab058e151c8f2852b22da010428740f58a961b4a04fc0a306e901ee18f86730e5d01c632e86671dc501be59b8659167501961de8cb480b719743338b8c805f0c7c23f8259155a25ba016c02f126600bc03d853f006600b4032801f0a16016c019802d1d162f7400f8e93005e34440039073040a39ea02dc05b005d0196019802d014e00bc48c805b938a01ba023c1f122f6)) (q (ReplayFast.packedGroup 6 0x4c410b40498eea372a023c91f22d6274a017c53f002f00bc0248047001e06e40d4801713d20a9c28390d1240229642a04017802e011c0078049036e00ba00bc5f3008e003c024802f037206a41818421002e15cc2bc812b009e093c25e81c2809f15e42b5882f1105005e024802f008e003c0dc82fb002e478c7d784ef07e616c435e4017805e0c7400185f3008e003c03185b1009e0124017801700b9018e0178047001e01247da81b880bb422c30e404f808e003c024802f037206a4105818a808f013c05380471b95013e0248047025a00ba024c049008e00bc43a80fb001e26cc00883be8093028c4d9404780660124004802f0be6011c45a805d0b66007c03180a301e5012602485f5001200bc2f98047116a01742d9804f003e018c01980cb0abe140c7578e2104f6030c1248eac8093026c004802f0be6011c45a805d0b66007c03180488137026c00f802f00c6028c07d409b801200bc2f98047116a01742d9804f1f46007c031855f078e140c1fa827b068e123c05880f31d421d8c74f405d809e219c023801f005e018c00485f300ba026c0b4855f0a060414714827b23fa030a04dc86704fe0176433801f005e018c2fa805d1a5a028c718405d809e219c023801f005e018c00485f30abe140c0828e3104f6030c1248ee2809f007c0178063015e1d72024c03301e5011e00f802f00c6327a017c047005e11940cf804902aa082c4f481868093219c12f802f033e011c004804906d2013c2dc8ef48093219c02e818904be0514017819f034e011c2328009003217cc02486bf0cea186432681b3031a0e3c2c490bf109a026c1f6808311fa23e447b860b08a506ce232867512a605120c6c4650702029c008893d0d7d013e433825f028a11940048363050a16c449e804e830f34cc0518380808f11942fb80470f66061a023c145008e069c2fb80090be607c40f78c17031a1f1c0ed877b0406020c433825f037606cc79641bb80120fec1b480690f2617320c6c4650bee0a9c0c3c4df0429011e2fb802f1b9217dc0178465014e028c6f98373008d0516017800f031a061c0c6800f005e05120c6c00f005e06346e2818d001e00bc2fb8dc8831b0e24232402f88ca007c015818d1b390026004802f037505c68388e3082df29f473d41518cd61b7c37490fd02a215443678387147105360d381f30b56402c8829127029a130c0d4817104a2091a0a6c5ab03e643ac8a6402f829a00240b7887514020024017416f829a14fc0b741afa01643c431a4173a1b21bc4018414d803e05340e4840282df003c0d781c6829b071c18e800f029a05ae7c38b24829b06f40e3816f02d6219c2bb81cb0bea0c742f980331f0e2c0c5bf8b4516aa49042af83c7049a01ec28189430a26421c5c38b852372104c5bc8261071a28b409e814d08b204440c980ad0bda3dd40b9416b838e072c18e816a83972cd40e4c021038d05be0e3831d001205ba0e3c00903770f740dd8009014e29f44b541bd801206f40dd83dd014e427c4b541bf86823af207dc0fb1a9d06f64778b35014e1e5c5b741bb80122d8c2fc8b88836f06e40d481f1208500260db801320e600220dcc1a70356286a0dbc00901da06be0108b2481db007c031404799de17dc6994009835e06dc0d78047001206e40d4830d01d906e60d780470012069c0d581b9084a03b20dcc1a704120c5c89280ec83570a848834009921e06ac85f8008808f06bc2f981b9034e358c10587c703ae07cc02380ed22361a2489e41b9835e06de00f853f033d06be0d781b5801e068a0d7c02b0aa641c458c41a39b96029c05182651be9067e9038e00831b17dc05b8d74830f17dc4474177863e16d44204145828a378a0bac0a31b9105b61b28cf0816f02dc0b0c01f005615da05bc8670bf23b7c05b80331d5102de05b80a7112102de00f85f91b7a058405b831f02da3cec12480c302df3e1c5c4416d863e058405b826105a2007c2fc8dbd02f21f5c4b784db091e42745c48f4f198a04ec53383bd18450586168801f0bf236f42f98397014e25ac14c8673116e00cc754864f02b105766798cef023633da0a2c0a71b89036623f85a101b2188a0a0c57f115e11e40a0858282870ebc8be83ac828321ac250413f8d2e0eba09dc5ff125607e41d1905512a101ce83583d920a64424291808d00e504b62108df4803b0dc400e864309022212092c01f0aed047636c8e248233127c7164117803e0872089c2bd209d041e45484e909c5040e12e84f6813f20a404f887c81f717d46ad40f79672197c59d40f5a3c60bdc27483fe81df17e42b740898cd20222023c1ef067900a630288bb0b4a07c488280290606065c02340298c0a41cc8bd81f1032e0af40b780291f5102c6281899a8157165c2c688ba81431d242378374813f19e432b8828812312a446b407d8b6e0de44ad8a0b095501ee2fe894304d901862fe8061075901967fc854480c30f2c14e4047860a0aec86f40418b8a388432c8e1c806b2a4454991e2805b048c438401f805a29f400f8797005900be4c98b7e803f00bc2d7858d005a007c0198179008200d4023806500c1011e12783030b4a16ac2c5831f01ee011c03d4065806a01041278303005a219c019802f0b4a16ac2d7858b063e007c0ae8179008e01940fe824d00fa1d243778087201a067203ec86701de) (ReplayFast.packedGroup 6 0xd14044408381c20c7c18c859b0b2a0c0c12b812704360164296848d0ad21b8c24e929081030384869831704ce01f414a406b82c201ac040805d00020c6418d858f0b320c74070864512ba47dc8558699012e14b41f483df0c6a099c4308ab500790206029805d00020c6418d80810106099c07081c510a215a416d40838b3616548c9916f0da50206029809a80d7014c03580810106026e256849d0292038402e800106320c6c16d92a304ce0712041c0010b3616540708851019e15a42ac86c8810301ac0ee805302c20c7c02e80010632166c18d831d0b2a020418b81c5058e0aec0879277022a14242b886f305b602fc06086ce81030c640b0831f072a00042cd831b0b2a099c073807d0d9e127416d8193001225642bb406b80a6000418c859b06361654035831704ce039c03e86cf0aa24a8c24e814901060b6a035c05302c2017400083190b360c6c2c78303058207fc0e2922500af1bac0be40538002025402982270f6d014e01d859903ad010e00489348077058400083190636163c2cc831d00d60c1404a821f0442089401b803b00ae014c07489990a6a10bc099804307d101ae057809b040605842bb831f00ba0c742ca83170c7207d4458800b01fa0ae4058808100d502c60b0831f063a1382057c09b02c20c7c02e859b0b1e0e54057822101621b7c0e240af863e058418d8319072a026c02e8001015e1bac36f817c815f017400083190b360c6c2c780af0162025410f803700760e4402b40b1862e22c415f82b90d3d02be8cc820e8113022408e409b80ba0b5a041c2890c8902060c9807f80123e0203ec00106320c6c14882930dce1b9416d40738b321dfc0fa811303b101ae46388bd02be230a031c009122101861458289000901762c785950f36003a027c0090b0d012e0048ffa808f0024486402f83320eec4fc836306520ec4400823520b5006600c84068047320c57589f91971006647f8018803b28ac641401982c2318200bc009126d00561b1822a8013005c035802b001200641ee8009002a212200cc017016e006400f8d768033005c05b802b24a9005e00b8dcb002e00541b540178be6005c00e80191176003a00cc017002a007400985f3001e020493381ad034e07cc00c804a803b16ac0074019834e1af40d582090849002600b88790032007400a90c10046028c6e58015003200248608023014617cc023802f0032430400a82ed0045011e00485f3008d008e00e80090be633c40118047803e22d42a9402f8b66386a011c0090be6349c2d98d16803b005c2f9814d001d006600b80190d8e0fd455d84610756219c00a80090462315c1524019802a3fd48038015808e005401785d0802b0054011804700d6013c00c805d003a005c0f681f703ba058c3df8f4102fe080c14d82a3062e1f1440385f301c601842bc85690286104c1d98faf065a042c3094061802e008c0f681f7008e006402e81dd00d6058c3df8f4102fe080c14d82a3062e038c00e832100c60974920804f00c2034409e80d509c5018600b85f30a9e28b484d810b016a02cc129848c802b005c01181ed03ee011c00c805d03ba01ac0b187bf1e8205fc101829b05460c5c031825d002a038c030401d80e6011c00b807d1c56007470d407d80e6005c01181ed03ee011c00c805d03ba01ac0b187bf1e8205fc101829b05460c5c031825d205a21e47538e7301c644a2039c0470032002402e802303ba01ac0b187bf1e821f1400b85f30b6601cc81688791d4e157c273407390f2386a02ec02303ba01ac00c81630f8a005c0fc804f008e00bc007878d001217cc5e18c61134e0ecc84d8048803301ac0048199005e003c0238017003201f46ef85f300ba374c18480488033002400c874e80c3034c24d8960809f011c3cb806b00120064017800f0046077400b85f303ee07e40f6924100fe01841ff80eb009e033412e877500c71a340044047802e008c0f681f70be6018c004806b0332077451d87bf1e8205fc10181db05460c5c00c81f9008e417412e88b50f0a00ac1ee81b1016e09845fe8f07010600cc07180251d0244a41b181be80d700bc2bb4063805e003c097802f0369017643c8016804717cc3d981d703b20a8c011830b005e003c1078063009e00bc0078e0b00ba02dc7844063809e04e400685f3005e003c00485f900ba1fdc09788b51f4600cc0718e81019e123c4d088671d6d017609c800d005e003c00b800900324904039879700c20ffc3ba83f5080a03ac2a980cf019a0664247825d142201aa027c139001a00bc0078017001200641ee8dcb1aee4904039806103320ffc1fa840501d6033c066848f04ba284471540238be6076415181d704061ecc017800f002e07dc004877f062e15dc1088221044a088c02e8073009e372c7cf88b5033231cc0bd87850012005c3038bd1010601a401188ed004a106413b814e809f005c2f9802f001e07dc0eb87b304061dfc2bb81d905460c5c110822504460174039800901363e7c0318249009e005c660807b0aa9026e2f987b3002e07dc00880a70c6a18dc879807b1be9013e00485f3009e22d2031c0170c0e17cc08086350c6e43cc03d87ae80bb005c00485f3025e0f740d888b5016e013c09d8bfc809f00240cc817f0f923ddc51d817b0f0a3e7c12280170c0e020c119806902b6008c476841901b6))) (q (q (ReplayFast.packedGroup 6 0x15e08289171be9003608289171bea037448b8269001a03fc03d901a801b245c2108e0b0cce1814027880700ae077400681d90cde01ec3b782bf032e22b202bc8670212245c2108e0b0cce01e4449860500ae041c1218e0704f609b42d384db09ea0434498886b23c610ac11b8061253d043633784710d46132c22d41098a7e245c00541078492015a06ec9171b9502361e586470c664752006c9171c0e03fc2108e0b0cb2077408683b307960204230800d08b6117424c85de801b07740868917001a0f5430281d703b20b7c04680dd021100360ee810d011a041c00681e6821b043417b400d8c0a07641ea800d0a41041e30281d9145204340c883cb219218d2046c58d020e257c046410da3c618140eb88d503b1041e27a88271f5d02362cf89170842382c703865901fe14fc2718107126213a443585770dc2478c215873d023e077402b89171c0e09242108e0b0cb2219c6e3808d1b85042e6598b0a81ff245c70382690a7e35942108e0b0cb2181403e8f8b1b820924051816719ce0774008909b078e07dc0eb81d921e603fc16f81098f2e1922082c91710b9006e318832f003611f438984f50c7e3f5441787f5075904061de80b281ff18140d74029800600a2050c0a1072903f6433847a81cb007c4234005800a3182064cbdb0f7901be02d806e807300e44a740bd90ce0e62047c605089d017e00f81848053181401481f10edd015658690711add014e8b686c11f9901262ff873707c900b60cc80be801b10c432585ff2191000e001805300660c643d380488007017c0068003001e25b435e400d80be0004016805302462574322800d03d607d40fc83170502094c0668949201e1232006c64512ba000401691f7215603f429683e920d617fc4d48207001a0a04593400380be00b409180e3017a0a9c14f831700aa07ac8fb80fd011e04ec1d183e90b32149c07f8002817b038c02f812324e228d445880bd062e494c001405f8546185a016c1230c0a1c5401681111f5e47542ab90c1082500b683982d50c0a014c016810d220a076c4e7917b03ba07d417583170aee0424322824304a60e5402b402d89fa13c438a860520e60c740298123150e1e9c7c3879d0f6a1c0495d807701ca04040688281005a096a029c6a9063e3d4453e805308e611e423e8123020a017c2c180fd03e2014c23e8123020a017c23f847308f2160c07e8301127604243228fc3051a048c140810b01920bec121857703ba059c7c5875700fa1b343a4410b826a0442084c0e3017a49c415d81eb0bc904160fc91f7215626a483540fda3ee10cc8554053860204143cb805301f9041609181f11f5202ac34a90ab02121e8c3ea41018cfa121c32240ff817a044202ac12300aa08a485540618e42018207ec9550cfa25740708706810b03bc63040098012021207dc0090c5d0196004806481e7002446240ef8012117a075c009064d03a60048408808b002402240e780122a6a06dc0090d390356004832481a7002437640cf80121112065c0092561024e0048092818f002483140c3801229ea060c0090d7102fe00480c6816f002452e40b580122902059c009033902c60048fe8815f00243434097801249f204ac009215d023600483e081130024158408380122792040c009135d01f6004885880f3002442a40758012213a039c009074101ae00483a480c30024382405d80120bd2000c0011f0d015e00489c880a725bc062895c807b00243ff403b9e9e0006000858f0b3222ea002cddf07f637a2000c005063e01740008319063600ec17d830b141a039c322895d00c20a24146820f006e00f404b9111099e433c1c5403b863e01740028a0d00a600ec18b809503d647da029c05d00ae18e201dc59905461d9c0ed400b843a359a002c00b000a014c046859b0b2a01ac039826701ce01f401d8a190d9501ae04685991e9601d43f640578b320c0c039911280a70c7c0158682800b0014005403b8002051c01d4005811a0c7c02e80010636038400290b900a6132461f84b10077451403c400b863e017418c831d0b2a15dc0b0803b061e038402b80a3014e002c4ae8461010201ac63e87dd02763292035c009063e0c3c0708081014e0c6418d806b01fe39b2035c00901c2000403540818012029c0008319063a05bc035d063092a031a02bc00901c20c7c0b0830f00020c6c18e8057010201ac7118e331c7e3f6c67e84af06b619147bb860f007901ae18f8319063601ac004831f0636214c07f88211c4a05c40778a6d07660eec85581f91c510206004831b063a38bc07f8e3c80d7384471083131c29015e18f831906360c746358c6918da319c63c832318ed014e2b087e90e1d00ee02e83190b360c6c2ca803b05f20bec17e826b00a6096c2b087b9093a0bbc36586df038a05f2029c03b04d6014c02e803b05f60bf403581c500020c642cd831b0b1e020402b86a28103017401d82fb05fa071413583190b360c6c2ca84d102f901ae01d826b05f205842cd859500d61b7c87e86e90a5e054436785511472191c39f406b807609ac029c31f0632166c2ca80e1017202cc26889e68077014c035808100d6014c0b0803b062e0b04041403b807600042cc826701ce034c24781d700020a2401e835b03ba022204dc009142d022612181610aee059c004831f06361efc7bb8f45109e) (ReplayFast.packedGroup 6 0x11c2b180ed02ee00fc2c98a29007a004c22d808d11b100fe2f685eb0daa136421c803f160a2c1c12480af04c2063c35b403d801213d4032800b002a1814018804f0b920d6c0238f45091e0d1c915800501da05e405f819310de004c316893109960132018c0471e8a0f1c84d850307ea0ecc1a387c10101006e00280ed0146317a00ac00f000a002430280ed01460282007c31f000a0024076860500ca023c843800f0cce198c7c38030801f0024302827b0a0613d4274866f00160194002832101da007c023804f1e8a201c4b7847f091e0d1c1fa91e3002a00f400d887b22aa0fcc0cb8579001e16840b9403d800a03b445485a700920d6200ac00501da05e44378013055624c42d3835880170024302800b04f6140c27a800501da01944b7848f002a011c7a2834707ea478c1e68701099a01dc12b8776802b002c23f800900ca001404780ed0cce198c01090d9171d002e0048065000a023c076800b000201ba005c0090016041c0ee80608017000c004800500ca023c00080a316090026055807b000a00ac01e8087008e3d0471c801500ca010c1ad83630012012c86c84a908c20d345b081a116c900260238f41000a00ac00f902d03260024051800a80130d8c1ad832103c201cc5b289a500122b52025c00500563c2c7808f0f16ce00240008c00808702ac03d8005005600f404380471e8a38e4032843d01a6026c063804b068619cc29e84b3082e146c021826115422a8c41b4043800a02ac015803d010e02dc18f8f8716c500f600280ab0056024c01e809110d100f60028e39008609843378065015601ec069835b00fa3e2c01e8093002a00ac0488f0116ce000460091b1032602e2021c66f00ca01ec00280d306b6011c7a0803d012638e400a8043032603640f080ad16cd024e03280ab1c7201ec3378017000a00ac77d8667007a034c5af835b0126232402140939c720014055802b1df6199c00a8ef300f6098477c90d9000211840498bf8802f001400b81591f163e5c7bf8235081d01ee00280331d01005671c8005015600ac05980150cce3bec0cd80be802b01ec00a806511be026a059c01500f619bc2ff8005015600ac032831f0f4221a4069807b14563a0200ac35b00f617fc00280ab00560c7c00a87a110d2011c7a0802d000a02b47c38b66815b40b44648b62802b01ec5158065063e00540ef836114fa2cfa03dc5ff000a02ac0158065010e02b41908e39011202cc1ad83631e0a092408380bf03ba064c0eb81d904060a5c3af80b90ce60a6403d40b983c22d9a059c065015600140158087015a38e40238f45009e10f41d380c70096026c1a184610966146c1d9848f0a7a105c22c80b3153e2a743fc40b38bfe0014015801f020e028c0ee81850c7607dc06f40ad800a02ac01580870bfe10f4019802902de2cfa044c089000902ae032809d822e001203dc0bd16bd01ce0f08b6080e300cc002406580ca219c0388a7d169901c643380651c46001400f802d1b0d0196002886701da181404280651c6229f459580290cb204644bf402980520012032c0050066219c03980850c0a03b403680652136140c03d83b300e2013c403809d065a118422c91b90a9d0196042806d10ce29f4032409d90ce0c7c04e4085824a0012039c005003e15dc18f897b1f0e181403980fd10ce01b40324073863e3d3c4338b5500db00b4002406581462be2030c00100c1015e1fd8815104a01f4425806b0caa048201dc03b17a100d65e68001166100c65c787a116f900a603a823b008d006e302800501da007c100876e80270014076801f02f2236a007c605000a03b4337810d01ea0ecc8aa926506590016007800500361af410480130c7a460200dc96d0009003e007800590ba37d443380051bbd003632a80b101f2450a002cdcb02da0dcc7058667000a381c5158dd30cde0c7c01e816a8017000c0c24005863e3d444338005001600346f48c610036068c705401b8cf2196403c80db01ce03ec3f0885b10fe19cc24784db1b963edc704845908c2030434586ab0d5e1bfc33f4005801a37a4002801b0caa374c3568084803700144a98dd2800b001400d800d1bd20ef40598005063e00346f48e0901d2195c630803d1e9e2c92002c867001a37a432a80ab009e201c7b58bc3077a453c0398363164a427c002401b801a37a45e181f10d2a372c700865d077627e406a8b25034a37f2006c057001a006c3cb814a8037015c48b84211c16006c3338dca8037015c014801b122e407402780210052219c00689170c0a00c40518ce90b662bca018cbbb1b92370c0328b1a805300840018057060201840f581f500da478c9458031005219cc25490d9015a00d406890ff12c500d617b84f52322194a014c917001a015c2108427081600a401885770602219c03682f709ea478c03081eb03ba000c01a8413085201f47c5816702c6090c0628e070492037405c845510ce2c2c6e1803d1b8103760c984d9009a042a062c50d12de031405c403180ae01b4210800d122e01840fa841f03ba00a4433860501ea105400581410062109c03e403188e63e2c0b38243138e00c470389f71b9501b602b891700c20f5c1e683b303ba1084001800d0c0a01b43378e071c16046c0ba815c80db257c43587ba80c3000c18084210c0a075c03090550edd018603689a913d9)) (q (ReplayFast.packedGroup 6 0x1c070835b0b3200dc04d8437091e2aa43d2401181460042007c005002a003c00b80011721005e00a875500022f5a007c00f0eaa2b82005c00b10ce004a005c005003e087400d801706c600140cc8019191e017465a880b102a146c3c08f771f2e009c0ab8163030212fc139867b055a08d40054019800a006c00b802306c60074194851b008e1efc0ab867b03321d2c01387850f021f444058a5503020d1416982710d6208d4259853d0031008e1b18005002e006c00e832903323d143c18f41068a0ee401380250302123c259853d01ae097401186a10ef21a4a011c009254a28ba00ec19906c6200440488071e8a1e0c7a08f8b009e0d14013818102ae058c33d84b30a7a09cc3588235055a124c3f7824a8037005c1b18005013a24e43858199018e26c441188010a7a1e0c7a0802714aa060425c827305a61ac411a80198926098c3ad883a802f0d8c00b80c7002e0d8c22589fc802f111c1b18443013500561de81c1019d004e31280091d8500460018d32801f007c586802b1675003615e876e8017092c235876d0fd5002600b8009002603cc03880111d4a001400f8009010a00ac00b801100260fec0058a7d072e0114051805b030a02540018ada80170014019800b0012004c008801701e63872005c011001619bc72f400b802e004c004808507f60014022800b001e004401580db01d6003445983bd006a05dc1f840138f2e31cc3cb8011198219bc0028009072e007c00980150186028c0c28003173500563cb8011003a3302009c797002233040078005010a00ac18f87fd0cce1e8411c823d102632da005c797000a021401586070026006400a800b0ff9005600c8797002600446608a2b010a0c7c03680151f0e2b8a00ac7970026013c0088cc10cde005200cc79718e6004e008801700120fec009801901b61b0c33780ef1c390066009801b0022001400c80331c39006600b80f30011004e0098017010a002402b834f07f60014036804701f6039c85986c31e8a14e41e083b70b9a12d405180bf011206541b78817103617bc198808b00ce01a416c8136801f005c00485970032008c06d800f0027004c00dc01700360022007c5970012021400b802301b60014015800f14561f6a007c00f21b2118400c8009002e008c1fd85f109b601ac40e8f5b1e9a386a011c019001e17fc3cb8c7300170214002802b198a00446608a2b002e00243338c830046000400540198f2e00a42ff8597002e0014042802b0012006479a866701b500662ff8e56801f006400785970f2e005c00480db18e50066002808500560fc2007c5ff0f2e005c00280850056002400787fd013200645158bdb00370eec006400f801e165c00b800901b6330a007c5ff0b2e162c0088005010a00ac0bc800f1982006c121847f0fae1a9420f82c900a5003e2cb800f002d00a62ff8cb88033199c3318f388017002486c8461010a17c426d80cb0ce6004400b800500561f743338c27039a002a009c005010a00ac01985c5093e2f6a008c797003202140278f6b008e3d14002801f00120e5c00981850022005c015831f00663e1c014802d18f20b0c59d402d809e3dac4c28c728053001400f8009072e004c0c28011002e02140158e21130a319a00cc009000a021433c80170056006453e83fb006601bc02280408027000c0428029002219e4002802b0012004c3a481010a6d004e18f8f870006021401480f10022005c002802b001210f402788071ed60d7c0098a05167628245678095012e02a41fc83f709ba1592014c011010a19e4002802b063e00cc001802d013e3e1c5e28b29016a00a42ff8e18805b00140198011002e00243398a7d005a011c06d8f451e82319c017807f02060602016c679000a021401580408023021400b80090cba092403a8f77002200b433980db14fa02140b2802f800a00cc18f8f5101c900b6042865d0492006c0088005006601d47bb831f1f0e055c5a4401b80ea3ddc03c87e1000a09840b3806304820774101829703a5004632e80110b2e17fc00480c3009e00141cb801f0146061400a8003182d004632e8085020e077400280751eee09240ab8017011200241cb804f100e0d7c00f81d703b2028c0088203052e06143af8003053e006c33981770186304200dc005002e011c7a08203030609740018009063e10f400d84eb0efe038c066401b809e3dac02387911e8a0fec07d884b0b9a02c403480950a720d7428c8153144e20da00bc97b000a02140168867063e3e1c5aa40159ed6201c7a9800880270fac014400f81b60022005c005010a00ac0048017005e30540008b7c8013001400f8065043a0024005831f1f0e003c30280291669003e004800501da019418f800f0abe004c0198041011e01bc7a782e68027127c007c00b001200140768065001e023c53e80f6801f001400480ed001e00cc04f400f801200140768a2b0191002e002800901da002c00780130e9228ac5ed4013801e002c004800501da004c0198040802700242af800f001600140768a2b01460752007c0050066002c004860514fa00a45a2400b8012181400280ed00ca0c7c047800f00163d3c02d80312055002e032800500121814843808f063e005401880a3129a001403280090016003c00a8605006202fc0c9801101460c7c047801b009e17241ad807d0fca) (q (ReplayFast.packedGroup 3 0x41c400980030056084c71c80cf0076003a001c005003e087402a40018016001400f857700120014003802b000200e400a804f1ed6007c001800d002e0044041805e802f00240c28b750a3a2d72006c009000e000c002802b000200e400a83b3003200340fc80a7002d003600680588033000c002801f0b22217a006c00d03b1005e0048b6d07762d7200ac00900ea3ddc002802b0c0a000c00a8017017611844c08081076604fa00bc605000a00ac121819702ce07743b740158012000c302812702521dbc028813e80030004003c009000a00ac1098009014e2dbc01090710026001400f80bf0146064c0c281e11f0e) (ReplayFast.packedGroup 1 0x600041aa80048007002400280a50003002c0008b35004200247228009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32816 : (runProg 6 (evenMask 217) (s32816,get4 s32816 0) p32816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6331 := (m.poolC false [12, 53] [63] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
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
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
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
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h66 h69 h74 h75 h85 h89 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s32816 := ⟨⟨⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1147,Z5970,Z1147,Z1147⟩,⟨Z2010,Z7014,Z2010,Z2010⟩,⟨(R u113 Z2724 113),(R (R Z7623 u55 55) u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z353,Z3856,Z353,Z353⟩,⟨(R u96 Z1440 96),(R (R Z6556 u55 55) u119 119),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2176,Z7132,Z2176,Z2176⟩,⟨Z2962,(R (R Z7744 u55 55) u119 119),Z2962,Z2962⟩⟩,⟨⟨(R u9 Z631 9),Z4882,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1647 96),Z6788,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2338,(R Z7438 u89 89),Z2338,Z2338⟩,⟨Z3121,Z7810,Z3121,Z3121⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5368,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1858,Z6875,Z1858,Z1858⟩,⟨(R u112 Z2485 112),(R (R Z7527 u55 55) u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3351⟩⟩,⟨⟨⟨Z161,Z3665,Z161,Z161⟩,⟨(R u96 Z1232 96),Z6062,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),(R (R Z7032 u55 55) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2759 u50 50),(R Z7696 u89 89),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z405,Z3879,Z405,Z405⟩,⟨(R u85 Z1501 85),Z6621,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2227,Z7151,Z2227,Z2227⟩,⟨Z2995,Z7761,Z2995,Z2995⟩⟩,⟨⟨(R Z697 u10 10),Z5083,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1712,Z6810,Z1712,Z1712⟩,⟨(R u48 Z2363 48),Z7454,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3158,(R (R Z7827 u55 55) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z1001,Z5543,Z1001,Z1001⟩,⟨(R (R Z1894 u5 5) u33 33),Z6937,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2550 113),Z7544,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3399⟩⟩,⟨⟨⟨Z247,Z3758,Z247,Z247⟩,⟨(R Z1276 u17 17),Z6314,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z2086,Z7085,Z2086,Z2086⟩,⟨(R Z2864 u55 55),(R Z7712 u89 89),(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨(R u75 Z545 75),Z4348,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1556 96),(R (R Z6696 u55 55) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2259 48),(R (R Z7167 u55 55) u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3032,Z7777,Z3032,Z3032⟩⟩,⟨⟨Z765,Z5230,Z765,Z765⟩,⟨(R (R Z1787 u3 3) u33 33),Z6841,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2408 48),Z7472,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3210⟩,⟨⟨Z1035,Z5678,Z1035,Z1035⟩,⟨Z1934,Z6964,Z1934,Z1934⟩,⟨(R Z2626 u119 119),(R Z7578 u89 89),(R Z2626 u119 119),(R Z2626 u119 119)⟩,Z3491⟩⟩,⟨⟨⟨Z309,Z3800,Z309,Z309⟩,⟨Z1375,Z6418,Z1375,Z1375⟩,⟨Z2136,(R (R Z7103 u55 55) u119 119),Z2136,Z2136⟩,⟨(R u49 Z2907 49),(R (R (R Z7728 u55 55) u89 89) u119 119),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4768,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1601 96),(R Z6737 u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2313,Z7409,Z2313,Z2313⟩,⟨Z3081,Z7794,Z3081,Z3081⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5303,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1821,Z6858,Z1821,Z1821⟩,⟨(R u48 Z2465 48),Z7488,(R u48 Z2465 48),(R u48 Z2465 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z1113,Z5720,Z1113,Z1113⟩,⟨Z1967,Z6996,Z1967,Z1967⟩,⟨Z2672,Z7602,Z2672,Z2672⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3641,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1185 85),(R Z5987 u89 89),(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z2021,(R (R Z7018 u55 55) u119 119),Z2021,Z2021⟩,⟨Z2736,(R (R Z7628 u55 55) u119 119),Z2736,Z2736⟩⟩,⟨⟨Z378,Z3862,Z378,Z378⟩,⟨(R u96 Z1450 96),Z6575,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2180 74),Z7136,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z2970 u50 50),Z7748,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z648,Z4932,Z648,Z648⟩,⟨(R u96 Z1651 96),Z6792,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2342,(R Z7442 u89 89),Z2342,Z2342⟩,⟨Z3133,(R (R Z7814 u55 55) u119 119),Z3133,Z3133⟩⟩,⟨⟨Z981,Z5379,Z981,Z981⟩,⟨Z1864,(R (R Z6880 u55 55) u119 119),Z1864,Z1864⟩,⟨(R u113 Z2506 113),Z7532,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3372⟩⟩,⟨⟨⟨Z173,Z3703,Z173,Z173⟩,⟨(R u96 Z1241 96),Z6114,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),Z7036,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2774,(R Z7700 u89 89),Z2774,Z2774⟩⟩,⟨⟨(R (R (R u9 Z429 9) u10 10) u11 11),Z3886,(R (R (R u9 Z429 9) u10 10) u11 11),(R (R (R u9 Z429 9) u10 10) u11 11)⟩,⟨(R Z1515 u89 89),Z6636,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u75 Z2231 75),Z7155,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z2999,(R (R Z7765 u55 55) u119 119),Z2999,Z2999⟩⟩,⟨⟨(R u74 Z715 74),Z5146,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6829 u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2377 112),Z7458,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3176,Z7831,Z3176,Z3176⟩⟩,⟨⟨Z1017,Z5563,Z1017,Z1017⟩,⟨Z1911,Z6943,Z1911,Z1911⟩,⟨(R u113 Z2554 113),(R (R Z7548 u55 55) u119 119),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3434⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3762,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1316,Z6331,Z1316,Z1316⟩,⟨(R u9 Z2096 9),Z7089,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2879,(R Z7716 u89 89),Z2879,Z2879⟩⟩,⟨⟨(R u75 Z556 75),Z4480,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u96 Z1560 96),Z6710,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2273 112),Z7171,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3046,Z7781,Z3046,Z3046⟩⟩,⟨⟨Z774,Z5257,Z774,Z774⟩,⟨Z1798,Z6846,Z1798,Z1798⟩,⟨(R u112 Z2429 112),Z7476,(R u112 Z2429 112),(R u112 Z2429 112)⟩,(R Z3236 u55 55)⟩,⟨⟨Z1039,Z5686,Z1039,Z1039⟩,⟨Z1951,(R Z6984 u89 89),Z1951,Z1951⟩,⟨Z2647,(R Z7583 u89 89),Z2647,Z2647⟩,Z3498⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3827,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u75 Z1403 75),(R Z6494 u89 89),(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R Z2158 u10 10),(R Z7119 u89 89),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u49 Z2913 49),(R Z7732 u89 89),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u75 Z600 75),Z4786,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1605 96),Z6743,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2326,Z7414,Z2326,Z2326⟩,⟨Z3092,Z7798,Z3092,Z3092⟩⟩,⟨⟨Z920,Z5317,Z920,Z920⟩,⟨Z1828,Z6862,Z1828,Z1828⟩,⟨(R u112 Z2473 112),Z7493,(R u112 Z2473 112),(R u112 Z2473 112)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u85 Z1122 85),Z5745,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1971,Z7002,Z1971,Z1971⟩,⟨Z2676,(R (R Z7608 u55 55) u119 119),Z2676,Z2676⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3647,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1201,Z6002,Z1201,Z1201⟩,⟨(R Z2027 u119 119),(R (R Z7023 u55 55) u119 119),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2744,(R Z7688 u89 89),Z2744,Z2744⟩⟩,⟨⟨Z383,Z3869,Z383,Z383⟩,⟨(R u96 Z1457 96),(R (R Z6588 u55 55) u119 119),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2203,Z7140,Z2203,Z2203⟩,⟨Z2986,Z7752,Z2986,Z2986⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5001,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1655 96),Z6798,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2346,Z7446,Z2346,Z2346⟩,⟨Z3145,Z7818,Z3145,Z3145⟩⟩,⟨⟨(R Z988 u81 81),Z5403,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1868,(R Z6890 u89 89),Z1868,Z1868⟩,⟨(R u113 Z2511 113),Z7536,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3384⟩⟩,⟨⟨⟨Z185,Z3710,Z185,Z185⟩,⟨(R u96 Z1247 96),Z6146,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2070 112),Z7072,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2780,(R Z7704 u89 89),Z2780,Z2780⟩⟩,⟨⟨(R u74 Z504 74),Z4152,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1532 32),Z6643,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2236,(R (R Z7159 u55 55) u119 119),Z2236,Z2236⟩,⟨Z3015,Z7769,Z3015,Z3015⟩⟩,⟨⟨Z739,Z5184,Z739,Z739⟩,⟨Z1750,(R Z6833 u89 89),Z1750,Z1750⟩,⟨(R u112 Z2387 112),Z7462,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3189,(R (R Z7839 u55 55) u119 119),Z3189,Z3189⟩⟩,⟨⟨Z1023,Z5603,Z1023,Z1023⟩,⟨(R Z1923 u69 69),Z6951,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u113 Z2558 113),Z7556,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3452⟩⟩,⟨⟨⟨Z293,Z3767,Z293,Z293⟩,⟨Z1348,Z6342,Z1348,Z1348⟩,⟨Z2110,Z7093,Z2110,Z2110⟩,⟨(R Z2891 u119 119),(R Z7720 u89 89),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4536,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1576 32),Z6721,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2280 112),Z7401,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3050,Z7785,Z3050,Z3050⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5267,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1812,Z6850,Z1812,Z1812⟩,⟨(R u112 Z2433 112),Z7480,(R u112 Z2433 112),(R u112 Z2433 112)⟩,(R Z3258 u119 119)⟩,⟨⟨(R u85 Z1077 85),Z5701,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z1956,(R (R (R Z6988 u55 55) u89 89) u119 119),Z1956,Z1956⟩,⟨(R (R Z2652 u50 50) u51 51),Z7590,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3505⟩⟩,⟨⟨⟨Z334,Z3831,Z334,Z334⟩,⟨(R u32 Z1414 32),(R (R (R Z6520 u55 55) u89 89) u119 119),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2165,(R Z7123 u89 89),Z2165,Z2165⟩,⟨(R u113 Z2930 113),Z7736,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z618,Z4847,Z618,Z618⟩,⟨Z1624,Z6779,Z1624,Z1624⟩,⟨Z2330,(R (R Z7419 u55 55) u119 119),Z2330,Z2330⟩,⟨Z3103,Z7802,Z3103,Z3103⟩⟩,⟨⟨(R Z931 u81 81),Z5337,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1845,Z6866,Z1845,Z1845⟩,⟨(R u112 Z2477 112),(R Z7515 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3322⟩,⟨⟨(R u85 Z1127 85),Z5786,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1975,Z7006,Z1975,Z1975⟩,⟨Z2680,Z7612,Z2680,Z2680⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨Z141,Z3656,Z141,Z141⟩,⟨(R u32 Z1218 32),(R (R Z6014 u55 55) u119 119),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),Z7028,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2754,(R Z7692 u89 89),Z2754,Z2754⟩⟩,⟨⟨Z398,Z3875,Z398,Z398⟩,⟨Z1479,Z6607,Z1479,Z1479⟩,⟨(R u75 Z2219 75),Z7145,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z2991,Z7757,Z2991,Z2991⟩⟩,⟨⟨Z671,Z5062,Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6802 u55 55) u119 119),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2350 48),Z7450,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3154,Z7822,Z3154,Z3154⟩⟩,⟨⟨Z992,Z5459,Z992,Z992⟩,⟨Z1873,Z6896,Z1873,Z1873⟩,⟨(R u113 Z2516 113),Z7540,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3393⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3722,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u9 Z1264 9),(R (R Z6154 u55 55) u119 119),(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u112 Z2076 112),Z7077,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2784,(R (R (R Z7708 u55 55) u89 89) u119 119),Z2784,Z2784⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4184,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u96 Z1546 96),Z6664,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2249 48),(R (R Z7163 u55 55) u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3023 u51 51),Z7773,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R u75 Z761 75),Z5203,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R Z1761 u66 66),(R Z6837 u89 89),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u48 Z2402 48),Z7468,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3205,Z7848,Z3205,Z3205⟩⟩,⟨⟨Z1028,Z5668,Z1028,Z1028⟩,⟨Z1929,Z6958,Z1929,Z1929⟩,⟨(R u113 Z2605 113),(R (R Z7561 u55 55) u119 119),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3463⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3774,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u74 Z1353 74),Z6380,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2131 u73 73),Z7099,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R u49 Z2898 49),(R Z7724 u89 89),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R (R Z586 u10 10) u11 11),Z4688,(R (R Z586 u10 10) u11 11),(R (R Z586 u10 10) u11 11)⟩,⟨(R u32 Z1580 32),Z6726,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2287 112),Z7405,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3067,Z7789,Z3067,Z3067⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5289,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1817,Z6854,Z1817,Z1817⟩,⟨(R u112 Z2437 112),(R (R Z7484 u55 55) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,(R Z3262 u119 119)⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z5706,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨Z1960,Z6992,Z1960,Z1960⟩,⟨Z2664,Z7598,Z2664,Z2664⟩,Z3515⟩⟩,⟨⟨⟨(R Z348 u69 69),Z3849,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u32 Z1426 32),Z6545,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2169 74),(R Z7127 u89 89),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2946,Z7740,Z2946,Z2946⟩⟩,⟨⟨(R u9 Z624 9),Z4860,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1643 96),Z6784,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2334,(R Z7434 u89 89),Z2334,Z2334⟩,⟨Z3108,Z7806,Z3108,Z3108⟩⟩,⟨⟨Z936,Z5359,Z936,Z936⟩,⟨Z1852,(R (R Z6870 u55 55) u119 119),Z1852,Z1852⟩,⟨(R u112 Z2481 112),Z7522,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3333⟩,⟨⟨(R u85 Z1131 85),Z5836,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1988,Z7010,Z1988,Z1988⟩,⟨(R u49 Z2698 49),Z7617,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3635,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨Z1148,Z5978,Z1148,Z1148⟩,⟨Z2014,Z7015,Z2014,Z2014⟩,⟨(R u113 (R u85 Z2725 85) 113),Z7624,(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩⟩,⟨⟨Z354,Z3859,Z354,Z354⟩,⟨(R u96 Z1444 96),Z6562,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2177 74),(R (R Z7133 u55 55) u119 119),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2965,Z7745,Z2965,Z2965⟩⟩,⟨⟨Z634,Z4916,Z634,Z634⟩,⟨(R u96 Z1648 96),(R (R Z6789 u55 55) u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2339,(R Z7439 u89 89),Z2339,Z2339⟩,⟨Z3126,Z7811,Z3126,Z3126⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5373,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1859,Z6877,Z1859,Z1859⟩,⟨(R u112 Z2487 112),Z7528,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3352⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3668,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1235 96),Z6064,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),(R (R Z7033 u55 55) u119 119),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2764,(R Z7697 u89 89),Z2764,Z2764⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z3880,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u85 Z1506 85),Z6623,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u75 Z2228 75),Z7152,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z2996,Z7762,Z2996,Z2996⟩⟩,⟨⟨(R u74 Z702 74),Z5137,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1723,Z6811,Z1723,Z1723⟩,⟨(R u48 Z2364 48),Z7455,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3163,(R (R Z7828 u55 55) u119 119),Z3163,Z3163⟩⟩,⟨⟨Z1005,Z5547,Z1005,Z1005⟩,⟨(R (R Z1896 u5 5) u33 33),Z6938,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2551 113),Z7545,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3410⟩⟩,⟨⟨⟨Z261,Z3759,Z261,Z261⟩,⟨Z1307,Z6321,Z1307,Z1307⟩,⟨(R u9 Z2087 9),Z7086,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R Z2865 u55 55),(R Z7713 u89 89),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R u75 Z546 75),Z4352,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u96 Z1557 96),(R (R Z6700 u55 55) u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2260 48),(R (R Z7168 u55 55) u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3035,(R (R Z7778 u55 55) u119 119),Z3035,Z3035⟩⟩,⟨⟨Z766,Z5242,Z766,Z766⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6843,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2409 48),Z7473,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3211⟩,⟨⟨Z1036,Z5679,Z1036,Z1036⟩,⟨Z1941,(R (R Z6967 u55 55) u119 119),Z1941,Z1941⟩,⟨Z2628,(R Z7579 u89 89),Z2628,Z2628⟩,Z3493⟩⟩,⟨⟨⟨Z310,Z3810,Z310,Z310⟩,⟨(R Z1383 u11 11),Z6432,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2144,Z7104,Z2144,Z2144⟩,⟨(R u49 Z2908 49),(R (R (R Z7729 u55 55) u89 89) u119 119),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4774,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1602 96),Z6738,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2314,Z7410,Z2314,Z2314⟩,⟨Z3086,Z7795,Z3086,Z3086⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5304,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1822,(R (R Z6859 u55 55) u119 119),Z1822,Z1822⟩,⟨(R u48 Z2469 48),(R Z7490 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z1114,Z5733,Z1114,Z1114⟩,⟨Z1968,Z6998,Z1968,Z1968⟩,⟨Z2673,Z7605,Z2673,Z2673⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3642,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1186 85),Z5990,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R Z2024 u119 119),Z7019,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2737,(R (R Z7629 u55 55) u119 119),Z2737,Z2737⟩⟩,⟨⟨Z379,Z3863,Z379,Z379⟩,⟨(R u96 Z1451 96),Z6578,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2182 74),Z7137,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z2971 u50 50),Z7749,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z654,Z4942,Z654,Z654⟩,⟨(R u96 Z1652 96),Z6793,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2343,(R Z7443 u89 89),Z2343,Z2343⟩,⟨Z3138,Z7815,Z3138,Z3138⟩⟩,⟨⟨(R Z983 u81 81),Z5390,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1865,Z6881,Z1865,Z1865⟩,⟨(R u113 Z2507 113),Z7533,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3375⟩⟩,⟨⟨⟨Z174,Z3704,Z174,Z174⟩,⟨(R u96 Z1242 96),Z6118,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),Z7068,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2775,(R (R (R Z7701 u55 55) u89 89) u119 119),Z2775,Z2775⟩⟩,⟨⟨(R u74 Z497 74),Z4028,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1522 32),(R (R Z6638 u55 55) u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u75 Z2233 75),Z7156,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3005,Z7766,Z3005,Z3005⟩⟩,⟨⟨Z721,Z5147,Z721,Z721⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6830 u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2378 112),Z7459,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3181,Z7832,Z3181,Z3181⟩⟩,⟨⟨Z1018,Z5565,Z1018,Z1018⟩,⟨Z1918,Z6945,Z1918,Z1918⟩,⟨(R u113 Z2555 113),Z7549,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3436⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3763,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1330 u10 10),(R (R Z6334 u55 55) u119 119),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u9 Z2099 9),Z7090,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R Z2887 u119 119),(R Z7717 u89 89),(R Z2887 u119 119),(R Z2887 u119 119)⟩⟩,⟨⟨(R u75 Z558 75),Z4484,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u96 Z1561 96),Z6713,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2274 112),Z7172,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3047,Z7782,Z3047,Z3047⟩⟩,⟨⟨Z777,Z5260,Z777,Z777⟩,⟨Z1799,Z6847,Z1799,Z1799⟩,⟨(R u112 Z2430 112),Z7477,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3249⟩,⟨⟨Z1040,Z5692,Z1040,Z1040⟩,⟨Z1953,(R Z6985 u89 89),Z1953,Z1953⟩,⟨Z2648,(R (R (R Z7584 u55 55) u89 89) u119 119),Z2648,Z2648⟩,Z3500⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3828,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u75 Z1405 75),(R Z6498 u89 89),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R Z2159 u10 10),(R Z7120 u89 89),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u113 Z2921 113),Z7733,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u75 Z601 75),Z4789,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1606 96),(R (R Z6744 u55 55) u119 119),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2327,Z7416,Z2327,Z2327⟩,⟨Z3094,(R (R Z7799 u55 55) u119 119),Z3094,Z3094⟩⟩,⟨⟨Z922,Z5330,Z922,Z922⟩,⟨Z1833,Z6863,Z1833,Z1833⟩,⟨(R u112 Z2474 112),Z7494,(R u112 Z2474 112),(R u112 Z2474 112)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u85 Z1124 85),Z5746,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1972,Z7003,Z1972,Z1972⟩,⟨Z2677,Z7609,Z2677,Z2677⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3649,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u32 Z1210 32),Z6006,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2028 u119 119),Z7025,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2748,(R Z7689 u89 89),Z2748,Z2748⟩⟩,⟨⟨Z386,Z3870,Z386,Z386⟩,⟨(R u96 Z1458 96),Z6604,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2212 u11 11),(R (R Z7141 u55 55) u119 119),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z2987,Z7753,Z2987,Z2987⟩⟩,⟨⟨(R Z667 u73 73),Z5007,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1656 96),Z6799,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2347,Z7447,Z2347,Z2347⟩,⟨Z3147,(R (R Z7819 u55 55) u119 119),Z3147,Z3147⟩⟩,⟨⟨Z989,Z5409,Z989,Z989⟩,⟨Z1869,Z6891,Z1869,Z1869⟩,⟨(R u113 Z2512 113),Z7537,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3385⟩⟩,⟨⟨⟨Z186,Z3713,Z186,Z186⟩,⟨(R u9 Z1257 9),Z6149,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u112 Z2071 112),Z7074,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2781,(R Z7705 u89 89),Z2781,Z2781⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4164,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1533 32),Z6656,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2243 48),Z7160,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3018,Z7770,Z3018,Z3018⟩⟩,⟨⟨Z740,Z5185,Z740,Z740⟩,⟨Z1755,(R Z6834 u89 89),Z1755,Z1755⟩,⟨(R u112 Z2388 112),(R (R Z7464 u55 55) u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3190,Z7842,Z3190,Z3190⟩⟩,⟨⟨Z1024,Z5653,Z1024,Z1024⟩,⟨Z1924,Z6952,Z1924,Z1924⟩,⟨Z2574,(R (R Z7557 u55 55) u119 119),Z2574,Z2574⟩,Z3455⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3769,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u74 Z1349 74),Z6350,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2112,Z7094,Z2112,Z2112⟩,⟨Z2892,(R Z7721 u89 89),Z2892,Z2892⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4584,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u32 Z1577 32),Z6722,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2281 112),Z7402,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3051,Z7786,Z3051,Z3051⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5269,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1813,Z6851,Z1813,Z1813⟩,⟨(R u112 Z2434 112),Z7481,(R u112 Z2434 112),(R u112 Z2434 112)⟩,(R Z3259 u119 119)⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5702,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1957,(R Z6989 u89 89),Z1957,Z1957⟩,⟨Z2659,(R (R Z7593 u55 55) u119 119),Z2659,Z2659⟩,Z3506⟩⟩,⟨⟨⟨Z336,Z3842,Z336,Z336⟩,⟨(R u32 Z1419 32),(R Z6528 u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2166 74),(R (R (R Z7124 u55 55) u89 89) u119 119),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u113 Z2933 113),(R (R Z7737 u55 55) u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u9 Z619 9),Z4848,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1628 32),Z6780,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2331,Z7420,Z2331,Z2331⟩,⟨Z3104,Z7803,Z3104,Z3104⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5342,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1846,Z6867,Z1846,Z1846⟩,⟨(R u112 Z2478 112),(R Z7516 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3326⟩,⟨⟨(R u85 Z1128 85),Z5825,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1976,Z7007,Z1976,Z1976⟩,⟨Z2681,Z7613,Z2681,Z2681⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨Z158,Z3660,Z158,Z158⟩,⟨(R u32 Z1219 32),(R (R Z6016 u55 55) u119 119),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),Z7029,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2755 u50 50),(R (R (R Z7693 u55 55) u89 89) u119 119),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z400,Z3876,Z400,Z400⟩,⟨Z1482,(R (R Z6616 u55 55) u119 119),Z1482,Z1482⟩,⟨(R u75 Z2224 75),Z7147,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z2992,Z7758,Z2992,Z2992⟩⟩,⟨⟨Z679,Z5065,Z679,Z679⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6807 u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2359 48),Z7451,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3155,(R (R Z7823 u55 55) u119 119),Z3155,Z3155⟩⟩,⟨⟨Z993,Z5524,Z993,Z993⟩,⟨Z1874,(R (R Z6897 u55 55) u119 119),Z1874,Z1874⟩,⟨(R u113 Z2518 113),Z7541,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3394⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3724,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u9 Z1266 9),(R (R Z6156 u55 55) u119 119),(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z2079,(R (R Z7078 u55 55) u119 119),Z2079,Z2079⟩,⟨Z2785,(R Z7709 u89 89),Z2785,Z2785⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4236,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1547 96),(R (R Z6676 u55 55) u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2253 48),Z7164,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3028,Z7774,Z3028,Z3028⟩⟩,⟨⟨(R u75 Z762 75),Z5211,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R Z1762 u66 66),(R Z6838 u89 89),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u48 Z2403 48),Z7469,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3206,(R (R Z7850 u55 55) u119 119),Z3206,Z3206⟩⟩,⟨⟨Z1029,Z5669,Z1029,Z1029⟩,⟨Z1930,(R Z6960 u89 89),Z1930,Z1930⟩,⟨(R u113 Z2615 113),(R (R Z7562 u55 55) u119 119),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3464⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3793,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R Z1355 u89 89),(R (R Z6388 u55 55) u119 119),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2133 u73 73),Z7100,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R u49 Z2901 49),(R Z7725 u89 89),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4734,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u32 Z1582 32),Z6728,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2295,Z7406,Z2295,Z2295⟩,⟨Z3075,Z7790,Z3075,Z3075⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5291,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1818,Z6855,Z1818,Z1818⟩,⟨Z2453,(R (R Z7485 u55 55) u119 119),Z2453,Z2453⟩,Z3264⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5707,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨Z1962,Z6993,Z1962,Z1962⟩,⟨Z2669,Z7599,Z2669,Z2669⟩,Z3528⟩⟩,⟨⟨⟨(R Z349 u69 69),Z3852,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u32 Z1430 32),Z6546,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2170,Z7129,Z2170,Z2170⟩,⟨Z2956,Z7741,Z2956,Z2956⟩⟩,⟨⟨(R u9 Z625 9),Z4863,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1644 96),Z6785,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2335,(R Z7435 u89 89),Z2335,Z2335⟩,⟨Z3109,Z7807,Z3109,Z3109⟩⟩,⟨⟨Z941,Z5360,Z941,Z941⟩,⟨Z1854,Z6871,Z1854,Z1854⟩,⟨(R u112 Z2482 112),Z7523,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3335⟩,⟨⟨Z1138,Z5879,Z1138,Z1138⟩,⟨Z1990,Z7011,Z1990,Z1990⟩,⟨(R u113 Z2712 113),Z7618,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),Z3637,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1175 85),(R Z5985 u89 89),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2016,Z7016,Z2016,Z2016⟩,⟨(R u113 (R u85 Z2726 85) 113),Z7626,(R u113 (R u85 Z2726 85) 113),(R u113 (R u85 Z2726 85) 113)⟩⟩,⟨⟨Z365,Z3860,Z365,Z365⟩,⟨(R u96 Z1445 96),Z6573,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2178 74),Z7134,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R Z2967 u50 50),Z7746,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R u9 Z637 9),Z4923,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1649 96),Z6790,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2340,(R (R (R Z7440 u55 55) u89 89) u119 119),Z2340,Z2340⟩,⟨Z3130,(R (R Z7812 u55 55) u119 119),Z3130,Z3130⟩⟩,⟨⟨Z967,Z5374,Z967,Z967⟩,⟨Z1860,(R (R Z6878 u55 55) u119 119),Z1860,Z1860⟩,⟨(R u49 Z2499 49),Z7530,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3357⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3670,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1236 96),Z6089,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),Z7034,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2768,(R Z7698 u89 89),Z2768,Z2768⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z3881,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u85 Z1507 85),Z6633,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2229,Z7153,Z2229,Z2229⟩,⟨Z2997,(R (R Z7763 u55 55) u119 119),Z2997,Z2997⟩⟩,⟨⟨(R u74 Z704 74),Z5140,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6814 u55 55) u119 119),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2375 112),Z7456,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3165,(R (R Z7829 u55 55) u119 119),Z3165,Z3165⟩⟩,⟨⟨Z1015,Z5548,Z1015,Z1015⟩,⟨(R (R Z1897 u5 5) u33 33),Z6940,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2552 113),Z7546,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3432⟩⟩,⟨⟨⟨Z262,Z3760,Z262,Z262⟩,⟨Z1309,Z6323,Z1309,Z1309⟩,⟨(R u9 Z2090 9),Z7087,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2866,(R (R (R Z7714 u55 55) u89 89) u119 119),Z2866,Z2866⟩⟩,⟨⟨(R u75 Z547 75),Z4364,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1558 96),Z6702,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2261 48),(R (R Z7169 u55 55) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3043,Z7779,Z3043,Z3043⟩⟩,⟨⟨(R u75 Z767 75),Z5249,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z6844 u55 55) u119 119),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2411 48),Z7474,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3234⟩,⟨⟨Z1037,Z5681,Z1037,Z1037⟩,⟨Z1943,(R Z6982 u89 89),Z1943,Z1943⟩,⟨Z2645,(R Z7580 u89 89),Z2645,Z2645⟩,Z3495⟩⟩,⟨⟨⟨Z320,Z3813,Z320,Z320⟩,⟨(R u75 Z1394 75),(R (R Z6436 u55 55) u119 119),(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2150,Z7106,Z2150,Z2150⟩,⟨(R u49 Z2910 49),(R Z7730 u89 89),(R u49 Z2910 49),(R u49 Z2910 49)⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4779,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1603 96),Z6741,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2315,(R Z7412 u89 89),Z2315,Z2315⟩,⟨Z3087,Z7796,Z3087,Z3087⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5305,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1824,Z6860,Z1824,Z1824⟩,⟨(R u48 Z2471 48),Z7491,(R u48 Z2471 48),(R u48 Z2471 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R Z1116 u21 21),Z5743,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1969,Z7000,Z1969,Z1969⟩,⟨Z2674,Z7606,Z2674,Z2674⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3644,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u85 Z1188 85),Z5994,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2025,Z7021,Z2025,Z2025⟩,⟨Z2742,Z7631,Z2742,Z2742⟩⟩,⟨⟨Z380,Z3866,Z380,Z380⟩,⟨(R u96 Z1452 96),Z6584,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2183,Z7138,Z2183,Z2183⟩,⟨Z2984,(R (R Z7750 u55 55) u119 119),Z2984,Z2984⟩⟩,⟨⟨Z660,Z4971,Z660,Z660⟩,⟨(R u96 Z1653 96),(R Z6795 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2344,Z7444,Z2344,Z2344⟩,⟨Z3139,Z7816,Z3139,Z3139⟩⟩,⟨⟨(R Z985 u81 81),Z5393,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1866,Z6882,Z1866,Z1866⟩,⟨(R u113 Z2508 113),Z7534,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3378⟩⟩,⟨⟨⟨Z175,Z3707,Z175,Z175⟩,⟨(R u96 Z1244 96),Z6130,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),Z7069,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2776,(R Z7702 u89 89),Z2776,Z2776⟩⟩,⟨⟨(R u74 Z498 74),Z4044,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1530 32),(R (R Z6640 u55 55) u119 119),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u75 Z2234 75),Z7157,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3006,Z7767,Z3006,Z3006⟩⟩,⟨⟨Z724,Z5160,Z724,Z724⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6831 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2385 112),Z7460,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3182,(R (R Z7833 u55 55) u119 119),Z3182,Z3182⟩⟩,⟨⟨Z1019,Z5581,Z1019,Z1019⟩,⟨(R Z1920 u69 69),(R Z6948 u89 89),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u113 Z2556 113),Z7551,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3437⟩⟩,⟨⟨⟨Z287,Z3764,Z287,Z287⟩,⟨(R Z1333 u10 10),(R (R Z6336 u55 55) u119 119),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u9 Z2102 9),(R (R Z7091 u55 55) u119 119),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R Z2888 u119 119),(R Z7718 u89 89),(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4512,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1573 32),Z6716,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2275 112),Z7398,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3048,(R (R Z7783 u55 55) u119 119),Z3048,Z3048⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5263,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1800,Z6848,Z1800,Z1800⟩,⟨(R u112 Z2431 112),Z7478,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3250⟩,⟨⟨Z1041,Z5697,Z1041,Z1041⟩,⟨Z1954,(R Z6986 u89 89),Z1954,Z1954⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7586 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3501⟩⟩,⟨⟨⟨Z332,Z3829,Z332,Z332⟩,⟨(R u75 Z1406 75),(R Z6516 u89 89),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2162 u10 10),(R Z7121 u89 89),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u113 Z2924 113),Z7734,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u74 Z605 74),Z4795,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1607 96),Z6746,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2328,Z7417,Z2328,Z2328⟩,⟨Z3099,Z7800,Z3099,Z3099⟩⟩,⟨⟨Z927,Z5332,Z927,Z927⟩,⟨Z1834,Z6864,Z1834,Z1834⟩,⟨(R u112 Z2475 112),(R (R Z7497 u55 55) u119 119),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3318⟩,⟨⟨(R u85 Z1125 85),Z5764,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1973,Z7004,Z1973,Z1973⟩,⟨Z2678,Z7610,Z2678,Z2678⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3651,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u32 Z1215 32),Z6008,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2029 u119 119),Z7026,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2749,(R Z7690 u89 89),Z2749,Z2749⟩⟩,⟨⟨Z391,Z3873,Z391,Z391⟩,⟨Z1463,Z6605,Z1463,Z1463⟩,⟨Z2217,Z7142,Z2217,Z2217⟩,⟨Z2988,Z7754,Z2988,Z2988⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5013,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1657 96),Z6800,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2348,Z7448,Z2348,Z2348⟩,⟨Z3152,Z7820,Z3152,Z3152⟩⟩,⟨⟨Z990,Z5415,Z990,Z990⟩,⟨Z1870,Z6892,Z1870,Z1870⟩,⟨(R u113 Z2513 113),Z7538,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3388⟩⟩,⟨⟨⟨Z187,Z3715,Z187,Z187⟩,⟨Z1258,Z6152,Z1258,Z1258⟩,⟨(R u112 Z2073 112),Z7075,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2782,(R Z7706 u89 89),Z2782,Z2782⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4168,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1534 32),(R (R Z6660 u55 55) u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2247 48),Z7161,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3020 u51 51),Z7771,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R Z746 u11 11),Z5186,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨Z1759,(R (R (R Z6835 u55 55) u89 89) u119 119),Z1759,Z1759⟩,⟨(R u112 Z2389 112),Z7465,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3191,(R (R Z7845 u55 55) u119 119),Z3191,Z3191⟩⟩,⟨⟨Z1025,Z5654,Z1025,Z1025⟩,⟨Z1925,Z6954,Z1925,Z1925⟩,⟨(R u113 Z2603 113),Z7558,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3456⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3771,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u74 Z1350 74),(R Z6358 u89 89),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2115,(R Z7096 u89 89),Z2115,Z2115⟩,⟨Z2893,(R Z7722 u89 89),Z2893,Z2893⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4592,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1578 32),Z6723,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2285 112),Z7403,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3052,(R (R Z7787 u55 55) u119 119),Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5272,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1814,(R (R Z6852 u55 55) u119 119),Z1814,Z1814⟩,⟨(R u112 Z2435 112),Z7482,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3260⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z5704,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨Z1958,(R Z6990 u89 89),Z1958,Z1958⟩,⟨Z2661,Z7594,Z2661,Z2661⟩,Z3510⟩⟩,⟨⟨⟨Z346,Z3847,Z346,Z346⟩,⟨(R u32 Z1420 32),Z6534,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2167,(R Z7125 u89 89),Z2167,Z2167⟩,⟨(R u113 Z2936 113),Z7738,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z621,Z4854,Z621,Z621⟩,⟨(R u32 Z1636 32),(R Z6782 u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2332,Z7421,Z2332,Z2332⟩,⟨Z3105,(R (R Z7804 u55 55) u119 119),Z3105,Z3105⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5348,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1847,Z6868,Z1847,Z1847⟩,⟨(R u112 Z2479 112),(R Z7517 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3328⟩,⟨⟨(R u85 Z1129 85),Z5827,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1977,Z7008,Z1977,Z1977⟩,⟨(R u49 Z2686 49),(R (R Z7614 u55 55) u119 119),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨Z159,Z3661,Z159,Z159⟩,⟨(R u32 Z1221 32),Z6018,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),Z7030,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2756 u50 50),(R Z7694 u89 89),(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨Z403,Z3877,Z403,Z403⟩,⟨Z1485,Z6617,Z1485,Z1485⟩,⟨(R u75 Z2225 75),(R (R Z7148 u55 55) u119 119),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z2993,(R (R Z7759 u55 55) u119 119),Z2993,Z2993⟩⟩,⟨⟨(R Z694 u10 10),Z5068,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6808,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2360 48),Z7452,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3156,Z7824,Z3156,Z3156⟩⟩,⟨⟨Z997,Z5531,Z997,Z997⟩,⟨Z1879,Z6932,Z1879,Z1879⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (R Z7542 u55 55) u119 119),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3395⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3733,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u9 Z1270 9),Z6158,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨Z2083,Z7079,Z2083,Z2083⟩,⟨Z2786,(R Z7710 u89 89),Z2786,Z2786⟩⟩,⟨⟨(R u75 Z543 75),Z4296,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u96 Z1548 96),Z6680,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2254 48),Z7165,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3030,Z7775,Z3030,Z3030⟩⟩,⟨⟨(R u75 Z763 75),Z5217,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R Z1763 u66 66),Z6839,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u48 Z2406 48),(R (R Z7470 u55 55) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3207,(R (R Z7851 u55 55) u119 119),Z3207,Z3207⟩⟩,⟨⟨Z1030,Z5670,Z1030,Z1030⟩,⟨Z1931,Z6961,Z1931,Z1931⟩,⟨(R u113 Z2616 113),(R (R Z7563 u55 55) u119 119),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3488⟩⟩,⟨⟨⟨Z300,Z3794,Z300,Z300⟩,⟨Z1360,Z6410,Z1360,Z1360⟩,⟨(R Z2134 u73 73),Z7101,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u49 Z2902 49),(R Z7726 u89 89),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z590 u11 11),Z4737,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1599 96),Z6730,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2303,(R (R Z7407 u55 55) u119 119),Z2303,Z2303⟩,⟨Z3078,(R (R Z7792 u55 55) u119 119),Z3078,Z3078⟩⟩,⟨⟨Z883,Z5293,Z883,Z883⟩,⟨Z1819,Z6856,Z1819,Z1819⟩,⟨(R u48 Z2457 48),Z7486,(R u48 Z2457 48),(R u48 Z2457 48)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z1095,Z5712,Z1095,Z1095⟩,⟨Z1963,Z6994,Z1963,Z1963⟩,⟨Z2670,Z7600,Z2670,Z2670⟩,Z3533⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3854,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1431 32),Z6548,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2171 74),Z7130,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2958,Z7742,Z2958,Z2958⟩⟩,⟨⟨Z628,Z4864,Z628,Z628⟩,⟨(R u96 Z1645 96),Z6786,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2336,(R Z7436 u89 89),Z2336,Z2336⟩,⟨Z3114,(R (R Z7808 u55 55) u119 119),Z3114,Z3114⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5362,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1856,Z6873,Z1856,Z1856⟩,⟨(R u112 Z2483 112),Z7524,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3337⟩,⟨⟨Z1140,Z5934,Z1140,Z1140⟩,⟨Z2004,(R (R Z7012 u55 55) u119 119),Z2004,Z2004⟩,⟨(R u113 Z2713 113),(R (R Z7619 u55 55) u119 119),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3639,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u85 Z1177 85),(R Z5986 u89 89),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2018,Z7017,Z2018,Z2018⟩,⟨Z2734,(R (R Z7627 u55 55) u119 119),Z2734,Z2734⟩⟩,⟨⟨Z377,Z3861,Z377,Z377⟩,⟨(R u96 Z1446 96),Z6574,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2179,Z7135,Z2179,Z2179⟩,⟨(R Z2968 u50 50),Z7747,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨Z647,Z4929,Z647,Z647⟩,⟨(R u96 Z1650 96),Z6791,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2341,(R Z7441 u89 89),Z2341,Z2341⟩,⟨Z3131,(R (R Z7813 u55 55) u119 119),Z3131,Z3131⟩⟩,⟨⟨Z972,Z5376,Z972,Z972⟩,⟨Z1863,(R (R Z6879 u55 55) u119 119),Z1863,Z1863⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z7531,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3359⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3675,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1238 96),Z6095,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),Z7035,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2771,(R Z7699 u89 89),Z2771,Z2771⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z3885,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u85 Z1512 85),Z6635,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u75 Z2230 75),(R (R Z7154 u55 55) u119 119),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z2998,(R (R Z7764 u55 55) u119 119),Z2998,Z2998⟩⟩,⟨⟨(R u74 Z714 74),Z5143,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6815,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2376 112),(R (R Z7457 u55 55) u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3175,Z7830,Z3175,Z3175⟩⟩,⟨⟨Z1016,Z5562,Z1016,Z1016⟩,⟨Z1899,(R (R Z6942 u55 55) u119 119),Z1899,Z1899⟩,⟨(R u113 Z2553 113),Z7547,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3433⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3761,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1312,Z6329,Z1312,Z1312⟩,⟨(R u9 Z2093 9),Z7088,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z2878,(R Z7715 u89 89),Z2878,Z2878⟩⟩,⟨⟨(R u75 Z548 75),Z4452,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1559 96),Z6706,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2269 112),Z7170,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3045,Z7780,Z3045,Z3045⟩⟩,⟨⟨(R u75 Z768 75),Z5253,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6845,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2428 112),(R (R Z7475 u55 55) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,(R Z3235 u55 55)⟩,⟨⟨Z1038,Z5684,Z1038,Z1038⟩,⟨Z1948,(R Z6983 u89 89),Z1948,Z1948⟩,⟨Z2646,(R Z7582 u89 89),Z2646,Z2646⟩,Z3496⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3823,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u75 Z1396 75),Z6438,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2153,(R Z7118 u89 89),Z2153,Z2153⟩,⟨(R u49 Z2911 49),(R Z7731 u89 89),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u75 Z599 75),Z4780,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1604 96),Z6742,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2318,Z7413,Z2318,Z2318⟩,⟨Z3088,Z7797,Z3088,Z3088⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5306,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1826,Z6861,Z1826,Z1826⟩,⟨(R u112 Z2472 112),Z7492,(R u112 Z2472 112),(R u112 Z2472 112)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R Z1119 u21 21),Z5744,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1970,Z7001,Z1970,Z1970⟩,⟨Z2675,Z7607,Z2675,Z2675⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3645,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1199 u119 119),Z5998,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z2026 u119 119),Z7022,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2743,Z7632,Z2743,Z2743⟩⟩,⟨⟨Z382,Z3868,Z382,Z382⟩,⟨(R u96 Z1456 96),(R (R Z6586 u55 55) u119 119),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2189,Z7139,Z2189,Z2189⟩,⟨Z2985,Z7751,Z2985,Z2985⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4993,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1654 96),Z6797,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2345,Z7445,Z2345,Z2345⟩,⟨Z3141,Z7817,Z3141,Z3141⟩⟩,⟨⟨(R Z986 u81 81),Z5394,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1867,Z6883,Z1867,Z1867⟩,⟨(R u113 Z2509 113),(R (R Z7535 u55 55) u119 119),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3380⟩⟩,⟨⟨⟨Z177,Z3708,Z177,Z177⟩,⟨(R u96 Z1245 96),Z6143,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2067 112),(R Z7071 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2778,(R Z7703 u89 89),Z2778,Z2778⟩⟩,⟨⟨(R u74 Z501 74),Z4132,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1531 32),Z6641,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u75 Z2235 75),Z7158,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3009,Z7768,Z3009,Z3009⟩⟩,⟨⟨Z738,Z5183,Z738,Z738⟩,⟨Z1749,(R Z6832 u89 89),Z1749,Z1749⟩,⟨(R u112 Z2386 112),Z7461,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3184,Z7836,Z3184,Z3184⟩⟩,⟨⟨Z1022,Z5597,Z1022,Z1022⟩,⟨(R Z1922 u69 69),Z6950,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u113 Z2557 113),(R (R Z7553 u55 55) u119 119),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3439⟩⟩,⟨⟨⟨Z289,Z3765,Z289,Z289⟩,⟨(R u74 Z1347 74),Z6338,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2104 u33 33),Z7092,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z2890 u119 119),(R (R (R Z7719 u55 55) u89 89) u119 119),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4524,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1574 32),(R Z6720 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2279 112),(R Z7400 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3049,Z7784,Z3049,Z3049⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5266,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1801,Z6849,Z1801,Z1801⟩,⟨(R u112 Z2432 112),(R (R Z7479 u55 55) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3253⟩,⟨⟨(R u85 Z1070 85),Z5699,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1955,(R Z6987 u89 89),Z1955,Z1955⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7587 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3503⟩⟩,⟨⟨⟨Z333,Z3830,Z333,Z333⟩,⟨(R Z1408 u89 89),(R (R (R Z6518 u55 55) u89 89) u119 119),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2164,(R Z7122 u89 89),Z2164,Z2164⟩,⟨(R u113 Z2927 113),Z7735,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u74 Z607 74),Z4816,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u96 Z1608 96),Z6747,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2329,Z7418,Z2329,Z2329⟩,⟨Z3101,Z7801,Z3101,Z3101⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5336,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1844,(R (R Z6865 u55 55) u119 119),Z1844,Z1844⟩,⟨(R u112 Z2476 112),(R Z7513 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3320⟩,⟨⟨(R u85 Z1126 85),Z5765,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1974,(R (R Z7005 u55 55) u119 119),Z1974,Z1974⟩,⟨Z2679,Z7611,Z2679,Z2679⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3652,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1216 32),Z6012,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2032 48),(R (R Z7027 u55 55) u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2750,(R Z7691 u89 89),Z2750,Z2750⟩⟩,⟨⟨Z392,Z3874,Z392,Z392⟩,⟨Z1466,Z6606,Z1466,Z1466⟩,⟨Z2218,Z7144,Z2218,Z2218⟩,⟨Z2990,(R (R Z7755 u55 55) u119 119),Z2990,Z2990⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5058,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1658 96),Z6801,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2349 48),(R (R Z7449 u55 55) u119 119),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3153,Z7821,Z3153,Z3153⟩⟩,⟨⟨Z991,Z5453,Z991,Z991⟩,⟨Z1871,Z6895,Z1871,Z1871⟩,⟨(R u113 Z2515 113),Z7539,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3390⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3719,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u9 Z1260 9),(R (R Z6153 u55 55) u119 119),(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u112 Z2074 112),Z7076,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2783,(R Z7707 u89 89),Z2783,Z2783⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4172,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1535 32),Z6662,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2248 48),Z7162,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3021 u51 51),(R (R Z7772 u55 55) u119 119),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R Z747 u11 11),Z5198,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R Z1760 u66 66),(R Z6836 u89 89),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2390 112),Z7466,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3202,Z7847,Z3202,Z3202⟩⟩,⟨⟨Z1027,Z5658,Z1027,Z1027⟩,⟨Z1927,(R (R Z6955 u55 55) u119 119),Z1927,Z1927⟩,⟨(R u113 Z2604 113),Z7560,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3460⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3773,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u74 Z1352 74),Z6366,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2121,Z7098,Z2121,Z2121⟩,⟨(R u49 Z2895 49),(R (R (R Z7723 u55 55) u89 89) u119 119),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z565,Z4644,Z565,Z565⟩,⟨(R u32 Z1579 32),Z6724,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2286 112),Z7404,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3054,Z7788,Z3054,Z3054⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5280,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1815,Z6853,Z1815,Z1815⟩,⟨(R u112 Z2436 112),(R (R Z7483 u55 55) u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,(R Z3261 u119 119)⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z5705,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨Z1959,(R Z6991 u89 89),Z1959,Z1959⟩,⟨Z2663,Z7597,Z2663,Z2663⟩,Z3512⟩⟩,⟨⟨⟨(R Z347 u69 69),Z3848,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u32 Z1425 32),Z6542,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2168,(R Z7126 u89 89),Z2168,Z2168⟩,⟨(R Z2942 u89 89),Z7739,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z622,Z4859,Z622,Z622⟩,⟨(R u32 Z1642 32),Z6783,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2333,Z7422,Z2333,Z2333⟩,⟨Z3107,Z7805,Z3107,Z3107⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5353,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1848,Z6869,Z1848,Z1848⟩,⟨(R u112 Z2480 112),(R (R (R Z7518 u55 55) u89 89) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3331⟩,⟨⟨(R u85 Z1130 85),Z5832,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1978,Z7009,Z1978,Z1978⟩,⟨(R u49 Z2687 49),Z7615,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨Z160,Z3663,Z160,Z160⟩,⟨(R u96 Z1229 96),Z6020,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2044 48),(R (R Z7031 u55 55) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2757 u50 50),(R Z7695 u89 89),(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z404,Z3878,Z404,Z404⟩,⟨(R u85 Z1500 85),Z6619,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2226,Z7149,Z2226,Z2226⟩,⟨Z2994,Z7760,Z2994,Z2994⟩⟩,⟨⟨Z695,Z5072,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6809,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2361 48),Z7453,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3157,Z7826,Z3157,Z3157⟩⟩,⟨⟨Z999,Z5537,Z999,Z999⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6935 u89 89),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2549 113),Z7543,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3397⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3756,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u9 Z1273 9),Z6294,(R u9 Z1273 9),(R u9 Z1273 9)⟩,⟨Z2084,(R Z7084 u89 89),Z2084,Z2084⟩,⟨Z2840,(R Z7711 u89 89),Z2840,Z2840⟩⟩,⟨⟨(R u75 Z544 75),Z4308,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1549 96),(R (R Z6692 u55 55) u119 119),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2255 48),Z7166,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3031,Z7776,Z3031,Z3031⟩⟩,⟨⟨Z764,Z5225,Z764,Z764⟩,⟨Z1765,Z6840,Z1765,Z1765⟩,⟨(R u48 Z2407 48),Z7471,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3208,Z7852,Z3208,Z3208⟩⟩,⟨⟨Z1031,Z5671,Z1031,Z1031⟩,⟨Z1932,Z6962,Z1932,Z1932⟩,⟨(R u113 Z2617 113),Z7564,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3489⟩⟩,⟨⟨⟨Z308,Z3799,Z308,Z308⟩,⟨Z1371,Z6414,Z1371,Z1371⟩,⟨(R Z2135 u73 73),Z7102,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u49 Z2904 49),(R (R (R Z7727 u55 55) u89 89) u119 119),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R Z591 u10 10),Z4743,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1600 96),Z6733,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2312,Z7408,Z2312,Z2312⟩,⟨Z3080,(R (R Z7793 u55 55) u119 119),Z3080,Z3080⟩⟩,⟨⟨Z894,Z5298,Z894,Z894⟩,⟨Z1820,Z6857,Z1820,Z1820⟩,⟨(R u48 Z2461 48),Z7487,(R u48 Z2461 48),(R u48 Z2461 48)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z1111,Z5715,Z1111,Z1111⟩,⟨Z1966,Z6995,Z1966,Z1966⟩,⟨Z2671,(R (R Z7601 u55 55) u119 119),Z2671,Z2671⟩,Z3555⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3855,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u32 Z1432 32),Z6552,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2172 74),Z7131,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2959,Z7743,Z2959,Z2959⟩⟩,⟨⟨(R u9 Z630 9),Z4880,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1646 96),Z6787,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2337,(R Z7437 u89 89),Z2337,Z2337⟩,⟨Z3115,Z7809,Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5365,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1857,(R (R Z6874 u55 55) u119 119),Z1857,Z1857⟩,⟨(R u112 Z2484 112),Z7526,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3339⟩,⟨⟨Z1141,Z5958,Z1141,Z1141⟩,⟨Z2007,Z7013,Z2007,Z2007⟩,⟨(R u113 (R u85 Z2714 85) 113),Z7620,(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32816 ok32816)
