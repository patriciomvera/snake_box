import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s28140 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 3219847) (lf 1155209) (lf 1155209)) (node (lf 1482805) (lf 9298140907827865796680) (lf 1482805) (lf 1482805)) (node (lf 64327672045589) (lf 9224263824355973709832) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936101522781667380) (lf 7748542328248197529636) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 6493974569610265067656) (lf 7379409281792660979736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4094074909) (lf 725164211797442572) (lf 4094074909) (lf 4094074909)) (node (lf 67626072694811) (lf 8560036925811680657422) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578660539) (lf 9002956957358282653738) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 86322065875085) (lf 7896134290838605381660) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276964864197) (lf 141303753916438) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 106390194915959185433296928) (lf 9002893894868871446548) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391763)) (node (node (lf 8560118009301034123400) (lf 9298275998224501112872) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 13758931085) (lf 1157540566243360838) (lf 13758931085) (lf 13758931085)) (node (lf 128108608430249) (lf 1126035154961088534) (lf 128108608430249) (lf 128108608430249)) (lf 3457353))) (node (node (node (lf 1188989886728896521) (lf 7379382255796850196496) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 65424767508503) (lf 9372081009808703979598) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470204565) (lf 9395421196) (lf 134704470204565) (lf 134704470204565)) (node (lf 113039213253971786519593014) (lf 9224137740059081523238) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 46731190542357) (lf 7600878297068635340824) (lf 46731190542357) (lf 46731190542357)) (node (lf 8523341879) (lf 1157506477624295438) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855771) (lf 738671705165316116) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445872513900345000124) (lf 134153707094086) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270361) (lf 7379517371482252951582) (lf 270361) (lf 270361)) (node (lf 57729259987013) (lf 1157533966891794468) (lf 57729259987013) (lf 57729259987013)) (node (lf 876647) (lf 1044919782924828694) (lf 876647) (lf 876647)) (lf 3227941)) (node (node (lf 24741897609229) (lf 9298239972726016966702) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609439694991) (lf 1157560359734657128) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980517037) (lf 9224137733462011756570) (lf 16980517037) (lf 16980517037)) (lf 3424599))) (node (node (node (lf 1207006484530069517) (lf 7379454313390888255504) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 3825639449) (lf 9298276025712291807322) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415315) (lf 9224119711366920847372) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445950812216) (lf 9076689888258703278118) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 30238650343447) (lf 8855401009271242670104) (lf 30238650343447) (lf 30238650343447)) (node (lf 1056817) (lf 1157516373631746068) (lf 1056817) (lf 1056817)) (node (lf 16980353243) (lf 7231862348601457147924) (lf 16980353243) (lf 16980353243)) (node (lf 2105597) (lf 137455329034356) (lf 2105597) (lf 2105597))) (node (node (lf 1026919682631073957) (lf 9372080983420424912926) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 119310502125705) (lf 17248370730) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892455) (lf 1107976775717404694) (lf 1892455) (lf 1892455)) (lf 3326251)) (node (node (lf 97318524510375) (lf 9371846809433940754486) (lf 97318524510375) (lf 97318524510375)) (node (lf 7583965201) (lf 1044909887320145928) (lf 7583965201) (lf 7583965201)) (node (lf 17114456239) (lf 7231871364596804927524) (lf 17114456239) (lf 17114456239)) (lf 3309923))) (node (node (node (lf 1216014783430656015) (lf 8855337954478412857360) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 103916399583387) (lf 738678858701897736) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973385289) (lf 9224281840953506480140) (lf 5973385289) (lf 5973385289)) (node (lf 69827377979483) (lf 137450362978346) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 32437673631771) (lf 7822176177757792567324) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105505) (lf 141298250317846) (lf 2105505) (lf 2105505)) (node (lf 14967070935) (lf 93468420816916) (lf 14967070935) (lf 14967070935)) (node (lf 3293449) (lf 9224317901636362715206) (lf 3293449) (lf 3293449))) (node (node (lf 57727112241161) (lf 9150485872852442087464) (lf 57727112241161) (lf 57727112241161)) (node (lf 119860593524939) (lf 17248632906) (lf 119860593524939) (lf 119860593524939)) (node (lf 15503777959) (lf 16509747222) (lf 15503777959) (lf 15503777959)) (lf 3547567)) (node (node (lf 3288719401) (lf 9150566947541339553850) (lf 3288719401) (lf 3288719401)) (node (lf 7718215763) (lf 7453250292487068925960) (lf 7718215763) (lf 7718215763)) (node (lf 8255348851) (lf 115459727441956) (lf 8255348851) (lf 8255348851)) (lf 3277173)))) (node (node (node (node (lf 1220749) (lf 3375485) (lf 1220749) (lf 1220749)) (node (lf 11363716799950966136852) (lf 9372026963314640552008) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 102762974726248130400518164) (lf 9224281838754483224584) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104664330421) (lf 9002956954059747770404) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 188437) (lf 7895918115857467949080) (lf 188437) (lf 188437)) (node (lf 8389107741) (lf 765700456734605324) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439179) (lf 7305676343195658960910) (lf 121510733439179) (lf 121510733439179)) (node (lf 139654822838458) (lf 9076897056040585953322) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 8117414157133615939724) (lf 8855401011470265925660) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1468229559387750471) (lf 10805788698) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 2105567) (lf 7748542319452104507412) (lf 2105567) (lf 2105567)) (lf 3473689)) (node (node (lf 58827026571307) (lf 7896161321232462676012) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535523106831) (lf 1157562556476244038) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150666052579048063176) (lf 6272640667264605274138) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3195211))) (node (node (node (lf 11342651529) (lf 9297843639466133225488) (lf 11342651529) (lf 11342651529)) (node (lf 135802102669479) (lf 9371909876321398472788) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834291348) (lf 6125012663782550487052) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905775440087) (lf 115459861659686) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 117108525703317) (lf 7822320290746845429784) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819325111) (lf 765700456868823054) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675162) (lf 882786895388655636) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093889002893577273406) (lf 127556905664586) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1319065) (lf 7600959365160463040542) (lf 1319065) (lf 1319065)) (node (lf 57729259970569) (lf 1157560355171254308) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892581) (lf 11006148630) (lf 1892581) (lf 1892581)) (lf 3162407)) (node (node (lf 11611234469) (lf 9371765743541136310324) (lf 11611234469) (lf 11611234469)) (node (lf 13893165199) (lf 1157562559697469558) (lf 13893165199) (lf 13893165199)) (node (lf 16980222125) (lf 115459056353306) (lf 16980222125) (lf 16980222125)) (lf 3318163))) (node (node (node (lf 13758505101) (lf 9371702673355143708688) (lf 13758505101) (lf 13758505101)) (node (lf 8120639513) (lf 9372081028500401651824) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164807) (lf 9224137725765430362124) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775456473) (lf 8560235097389424853030) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5838725143) (lf 9372026936926361485336) (lf 5838725143) (lf 5838725143)) (node (lf 1564849) (lf 10805739540) (lf 1564849) (lf 1564849)) (node (lf 14832803997) (lf 9002749779680795328532) (lf 14832803997) (lf 14832803997)) (node (lf 3219847) (lf 9224281871739832057924) (lf 3219847) (lf 3219847))) (node (node (lf 1324114369164197927) (lf 9150404808059149271080) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 7969930299079227113608) (lf 909820594022334506) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7986798663) (lf 891806189405683734) (lf 7986798663) (lf 7986798663)) (lf 3424565)) (node (node (lf 11879702671) (lf 9371927874227233570870) (lf 11879702671) (lf 11879702671)) (node (lf 14027448465) (lf 7305604282303086018568) (lf 14027448465) (lf 14027448465)) (node (lf 139654084542638) (lf 9076545771971115532324) (lf 139654084542638) (lf 139654084542638)) (lf 3260777))) (node (node (node (lf 113811198828687) (lf 9298122862643030704144) (lf 113811198828687) (lf 113811198828687)) (node (lf 138001528610987) (lf 882794046778015752) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901657) (lf 6272559595874242691086) (lf 8120901657) (lf 8120901657)) (node (lf 68727732002875) (lf 8560172049193664806954) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 50031738724379) (lf 7379481341585722294300) (lf 50031738724379) (lf 50031738724379)) (node (lf 1459212463857270853) (lf 141298653020182) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038159) (lf 9002776801278559600660) (lf 14967038159) (lf 14967038159)) (node (lf 3244301) (lf 9076743951245441122378) (lf 3244301) (lf 3244301))) (node (node (lf 128104447402149) (lf 8855364989270316662824) (lf 128104447402149) (lf 128104447402149)) (node (lf 14631420107) (lf 17248698450) (lf 14631420107) (lf 14631420107)) (node (lf 66527500755017) (lf 1098986069003108374) (lf 66527500755017) (lf 66527500755017)) (lf 3260741)) (node (node (lf 3288702993) (lf 9372062984415078187066) (lf 3288702993) (lf 3288702993)) (node (lf 12470512453668972429395) (lf 108860778528776) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 8255332435) (lf 137449960325156) (lf 8255332435) (lf 8255332435)) (lf 3211639)))) (node (node (node (node (lf 1613973) (lf 3473789) (lf 1613973) (lf 1613973)) (node (lf 846777897163456660) (lf 9371900864724097204300) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 121510330785989) (lf 78074720927756) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135043461982617780) (lf 9076843009546522525732) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 679959) (lf 7895963151853741735960) (lf 679959) (lf 679959)) (node (lf 16980091067) (lf 882794047046451212) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066955) (lf 115458251046926) (lf 122610245066955) (lf 122610245066955)) (node (lf 14020102025499227619420) (lf 115461874925636) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 86441664369572614550765582) (lf 9372026939125384740892) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1035945575865450695) (lf 1157532866709061658) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 2105565) (lf 9076843000750429503508) (lf 2105565) (lf 2105565)) (lf 3391773)) (node (node (lf 102816082665643) (lf 9371756733043346669614) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448523) (lf 1157560357721391178) (lf 14027448523) (lf 14027448523)) (node (lf 9150666052579047833768) (lf 8560036932408750424090) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391821))) (node (node (node (lf 110512261177481) (lf 7600761199080276983824) (lf 110512261177481) (lf 110512261177481)) (node (lf 135252682408119) (lf 9372026969911710318676) (lf 135252682408119) (lf 135252682408119)) (node (lf 65426781003847) (lf 9224065668171392303116) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144050661371723990) (lf 137450094542886) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 12147990677) (lf 9298059816646293913624) (lf 12147990677) (lf 12147990677)) (node (lf 12819292335) (lf 1157532865903755278) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 6125012668180596998164) (lf 6241820749) (lf 6241820749)) (node (lf 17114816703) (lf 127557442535506) (lf 17114816703) (lf 17114816703))) (node (node (lf 160531650773029) (lf 7896125284738862252062) (lf 160531650773029) (lf 160531650773029)) (node (lf 99135754527527676485861384) (lf 1157532867514368038) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241477) (lf 765703198936973334) (lf 15638241477) (lf 15638241477)) (lf 3309863)) (node (node (lf 11611185293) (lf 9150539922645040398388) (lf 11611185293) (lf 11611185293)) (node (lf 5436465225) (lf 5682263782215928414216) (lf 5436465225) (lf 5436465225)) (node (lf 138554572898476) (lf 137449289236506) (lf 138554572898476) (lf 138554572898476)) (lf 3473761))) (node (node (node (lf 112711552966797) (lf 7600842263873569800208) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622761) (lf 1157502079175065608) (lf 12416622761) (lf 12416622761)) (node (lf 1108004270019068102) (lf 115458116829196) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 136904835801273) (lf 9076843010646034153510) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 84628054252200188107210772) (lf 6420178592157042720796) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1548465) (lf 1157533965818052628) (lf 1548465) (lf 1548465)) (node (lf 6376087639) (lf 7231871355800711905300) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 9076897070334237114436) (lf 3416479) (lf 3416479))) (node (node (lf 126455515512999) (lf 8855274917277769089064) (lf 126455515512999) (lf 126455515512999)) (node (lf 8560262142083443753096) (lf 1157559256062263338) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577798375) (lf 1098971775351734294) (lf 16577798375) (lf 16577798375)) (lf 3359035)) (node (node (lf 12819226795) (lf 9372080996614564446262) (lf 12819226795) (lf 12819226795)) (node (lf 16174948553) (lf 90169080578056) (lf 16174948553) (lf 16174948553)) (node (lf 1657395039200477232) (lf 7748398213060121411620) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3408241))) (node (node (node (lf 927837191354318991) (lf 9372080975723843518480) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1126004373065261226) (lf 1157552656710696968) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14564384921) (lf 9529638926) (lf 14564384921) (lf 14564384921)) (node (lf 69827243630651) (lf 7748524317148222898218) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 102265185861787) (lf 7896026204447548293148) (lf 102265185861787) (lf 102265185861787)) (node (lf 178126521466949) (lf 107762944606230) (lf 178126521466949) (lf 178126521466949)) (node (lf 14966972575) (lf 111060607123476) (lf 14966972575) (lf 14966972575)) (node (lf 3244303) (lf 9224480033421971603530) (lf 3244303) (lf 3244303))) (node (node (lf 128105521160359) (lf 8855401018067335692328) (lf 128105521160359) (lf 128105521160359)) (node (lf 42336231399437) (lf 17249026170) (lf 42336231399437) (lf 42336231399437)) (node (lf 66528037642281) (lf 1098987168514752534) (lf 66528037642281) (lf 66528037642281)) (lf 3211591)) (node (node (lf 11879702701) (lf 7896161336625625464904) (lf 11879702701) (lf 11879702701)) (node (lf 14631469267) (lf 134149546344456) (lf 14631469267) (lf 14631469267)) (node (lf 64329148440629) (lf 9002893903664964468772) (lf 64329148440629) (lf 64329148440629)) (lf 3342711)))) (node (node (node (node (lf 22541666230281) (lf 3383707) (lf 22541666230281) (lf 22541666230281)) (node (lf 1098981675319459988) (lf 7896161339924160348238) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 117112149942421) (lf 8559955859918876213260) (lf 117112149942421) (lf 117112149942421)) (node (lf 69827109511223) (lf 93469628776486) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1946361877) (lf 7600842268271616311320) (lf 1946361877) (lf 1946361877)) (node (lf 16980091053) (lf 1044923633632083980) (lf 16980091053) (lf 16980091053)) (node (lf 122610245001371) (lf 137448483930126) (lf 122610245001371) (lf 122610245001371)) (node (lf 16980599029) (lf 137452107808836) (lf 16980599029) (lf 16980599029))) (node (node (lf 999903581619609754) (lf 7527046288075924013086) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 126458200178887) (lf 1157518573728776228) (lf 126458200178887) (lf 126458200178887)) (node (lf 1777825) (lf 738675003700232214) (lf 1777825) (lf 1777825)) (lf 3522845)) (node (node (lf 12483674283) (lf 7600977388355065577518) (lf 12483674283) (lf 12483674283)) (node (lf 14027448463) (lf 1108000965712068690) (lf 14027448463) (lf 14027448463)) (node (lf 7181262891) (lf 93468823470106) (lf 7181262891) (lf 7181262891)) (lf 3391829))) (node (node (node (lf 24740957921293) (lf 7379409277394614468624) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655861) (lf 9372026971011221946454) (lf 3825655861) (lf 3825655861)) (node (lf 65427317907479) (lf 9224110704167666089996) (lf 65427317907479) (lf 65427317907479)) (node (lf 2039929) (lf 9224254833649393369126) (lf 2039929) (lf 2039929))) (node (node (lf 954862087519273109) (lf 8855364980474223640600) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 17114325167) (lf 1157560353694859278) (lf 17114325167) (lf 17114325167)) (node (lf 6241755165) (lf 8559982885914686996500) (lf 6241755165) (lf 6241755165)) (node (lf 1056893) (lf 134155988795496) (lf 1056893) (lf 1056893))) (node (node (lf 11611218085) (lf 9371900839435329765406) (lf 11611218085) (lf 11611218085)) (node (lf 110514274869385) (lf 1157560355305472038) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876133) (lf 909818389160312854) (lf 1876133) (lf 1876133)) (lf 3162411)) (node (node (lf 26941189349415) (lf 9372062981116543303732) (lf 26941189349415) (lf 26941189349415)) (node (lf 7583965261) (lf 747672307484508168) (lf 7583965261) (lf 7583965261)) (node (lf 16175128751) (lf 9224263834251578359834) (lf 16175128751) (lf 16175128751)) (lf 3162467))) (node (node (node (lf 43432789811215) (lf 7600959357463881646096) (lf 43432789811215) (lf 43432789811215)) (node (lf 9150418326558640242840) (lf 1157506477221642248) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973401685) (lf 137448349712396) (lf 5973401685) (lf 5973401685)) (node (lf 9445854496202495295672) (lf 115460130095146) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 972878685320454292) (lf 7600770212876601507868) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1515681) (lf 1044923634168954900) (lf 1515681) (lf 1515681)) (node (lf 6376054815) (lf 8560036929110215540756) (lf 6376054815) (lf 6376054815)) (node (lf 3547567) (lf 9224281872839343685702) (lf 3547567) (lf 3547567))) (node (node (lf 26940786663461) (lf 7527172394363048755240) (lf 26940786663461) (lf 26940786663461)) (node (lf 1486246156383649867) (lf 17248600134) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1892551) (lf 13556596758) (lf 1892551) (lf 1892551)) (lf 3408193)) (node (node (lf 11745419407) (lf 9298059835337991585850) (lf 11745419407) (lf 11745419407)) (node (lf 63227757764691) (lf 91268592222216) (lf 63227757764691) (lf 63227757764691)) (node (lf 1974481) (lf 9224137738959569895460) (lf 1974481) (lf 1974481)) (lf 3506545))) (node (node (node (lf 44531361882121) (lf 7526974227183351070744) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094124085) (lf 725160913262510092) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 9224065669270903930894) (lf 16711885001) (lf 16711885001)) (node (lf 114248139087094465260372026) (lf 7748542331546732412970) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 1286173) (lf 7896107269240841109532) (lf 1286173) (lf 1286173)) (node (lf 14295834821) (lf 115457378631702) (lf 14295834821) (lf 14295834821)) (node (lf 761945) (lf 135249863294996) (lf 761945) (lf 761945)) (node (lf 3440913) (lf 9224471030620763357266) (lf 3440913) (lf 3440913))) (node (node (lf 6789194545579406164104) (lf 9371927866530652176424) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13758980293) (lf 1157552660737228868) (lf 13758980293) (lf 13758980293)) (node (lf 13282196226605860044840) (lf 1099005860212703254) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3342663)) (node (node (lf 16174686381) (lf 9298113886230101524552) (lf 16174686381) (lf 16174686381)) (node (lf 46734814781461) (lf 7748515291257270468616) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329169461) (lf 7748524313849688014884) (lf 68727329169461) (lf 68727329169461)) (lf 3473785))))) (node (node (node (node (node (lf 1220745) (lf 3244411) (lf 1220745) (lf 1220745)) (node (lf 64325255864357) (lf 9371927884122838220872) (lf 64325255864357) (lf 64325255864357)) (node (lf 64327135043605) (lf 8560199052099731406856) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205973) (lf 9002920925262728740900) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 7674638256168252850316) (lf 7526983234382605828120) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8389107765) (lf 738678858970333196) (lf 8389107765) (lf 8389107765)) (node (lf 67626072629275) (lf 9076545759876487626766) (lf 67626072629275) (lf 67626072629275)) (node (lf 139654890217690) (lf 9076743933653255077930) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 121506572230805) (lf 8855364982673246896156) (lf 121506572230805) (lf 121506572230805)) (node (lf 1630279) (lf 738678859909857306) (lf 1630279) (lf 1630279)) (node (lf 1827037) (lf 9076680871163843870740) (lf 1827037) (lf 1827037)) (lf 3522835)) (node (node (lf 8560118009301034107016) (lf 9372062974519473537064) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8117504253868195217548) (lf 1157552660871446598) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835899593) (lf 90170288537626) (lf 136904835899593) (lf 136904835899593)) (lf 3490121))) (node (node (node (lf 1188989886728962057) (lf 7526956208386795044880) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 65425170161687) (lf 8855401042256591503444) (lf 65425170161687) (lf 65425170161687)) (node (lf 9003002018649834406084) (lf 882782497342144524) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 113038991888536552793096246) (lf 107763280150566) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 46732801155093) (lf 9297978751853001097240) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243487) (lf 88520215674894) (lf 4228243487) (lf 4228243487)) (node (lf 138003407790235) (lf 747678904554274836) (lf 138003407790235) (lf 138003407790235)) (node (lf 2089087) (lf 135253218738246) (lf 2089087) (lf 2089087))) (node (node (lf 270353) (lf 7527091324072197799966) (lf 270353) (lf 270353)) (node (lf 40136939708425) (lf 1157536165915082788) (lf 40136939708425) (lf 40136939708425)) (node (lf 942183) (lf 1125984577425457174) (lf 942183) (lf 942183)) (lf 3260709)) (node (node (lf 33538124849165) (lf 9372026949020989390894) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893197967) (lf 1157562558757945448) (lf 13893197967) (lf 13893197967)) (node (lf 16174915757) (lf 107762474844186) (lf 16174915757) (lf 16174915757)) (lf 3490135))) (node (node (node (lf 1207006484530167821) (lf 7600815242275805528080) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8120639541) (lf 9372063002007264231514) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415303) (lf 93467883945996) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445145505848) (lf 7748542329347709157414) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 47830836387863) (lf 9298122867041077215256) (lf 47830836387863) (lf 47830836387863)) (node (lf 96718788214909369626001440) (lf 765700457271476244) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853149) (lf 7305649324896429572116) (lf 14832853149) (lf 14832853149)) (node (lf 2105593) (lf 137455463252086) (lf 2105593) (lf 2105593))) (node (node (lf 1368103) (lf 9371729708147047514152) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 1157532867782803498) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986815079) (lf 1125991174495322134) (lf 7986815079) (lf 7986815079)) (lf 3506477)) (node (node (lf 97318524510351) (lf 7896161326730020814902) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448525) (lf 6125012661583527231496) (lf 14027448525) (lf 14027448525)) (node (lf 139654084739278) (lf 7305658340891777351716) (lf 139654084739278) (lf 139654084739278)) (lf 3342691))) (node (node (node (lf 1216014783430770703) (lf 9150485859658302554128) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 138001394393259) (lf 1157515273314795528) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901717) (lf 9002956940865608237068) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979451) (lf 7305793452179133595690) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 50029859676187) (lf 7895963154052764991516) (lf 50029859676187) (lf 50029859676187)) (node (lf 9445588753034933305504) (lf 91270269943830) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070927) (lf 7231889370199221420052) (lf 14967070927) (lf 14967070927)) (node (lf 3326217) (lf 9076843028238220197958) (lf 3326217) (lf 3326217))) (node (node (lf 57727112224777) (lf 9298059825442386935848) (lf 57727112224777) (lf 57727112224777)) (node (lf 119860593524939) (lf 14093533217) (lf 119860593524939) (lf 119860593524939)) (node (lf 1908841) (lf 16778215446) (lf 1908841) (lf 1908841)) (lf 3178821)) (node (node (lf 3288719377) (lf 9150666026733141884986) (lf 3288719377) (lf 3288719377)) (node (lf 63228026216531) (lf 7748398197666958622728) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679251) (lf 127554355527716) (lf 7852679251) (lf 7852679251)) (lf 3309941)))) (node (node (node (node (lf 1351821) (lf 3391869) (lf 1351821) (lf 1351821)) (node (lf 134702591025301) (lf 9298276015816687157320) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311307530437) (lf 8560235080896750436360) (lf 119311307530437) (lf 119311307530437)) (node (lf 134705544077493) (lf 9076743930354720194596) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 221205) (lf 9297870665461944008728) (lf 221205) (lf 221205)) (node (lf 12685107381) (lf 9395511308) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139091) (lf 107761669537806) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 9224480015829785559082) (lf 2072701) (lf 2072701))) (node (node (lf 8117414157133615890572) (lf 9298122869240100470812) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1468229559387799623) (lf 10335821850) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 1826977) (lf 9002956945263654748180) (lf 1826977) (lf 1826977)) (lf 3490073)) (node (node (lf 1342130966160048171) (lf 9298122878036193493036) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 52232104534087) (lf 1157540566511796298) (lf 52232104534087) (lf 52232104534087)) (node (lf 9150666052579048063144) (lf 91269800181786) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3244363))) (node (node (node (lf 13490135177) (lf 5829873768000938803216) (lf 13490135177) (lf 13490135177)) (node (lf 135802505322663) (lf 9298140914424935563348) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 84671790792716) (lf 1761367) (lf 1761367)) (node (lf 136905775308983) (lf 127554489745446) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 12147957909) (lf 7896107267041817853976) (lf 12147957909) (lf 12147957909)) (node (lf 12819325103) (lf 9529729038) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029609626) (lf 945837291111366676) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17114816759) (lf 134153975529546) (lf 17114816759) (lf 17114816759))) (node (node (lf 1319057) (lf 7822320294045380313118) (lf 1319057) (lf 1319057)) (node (lf 99135754527527676485877828) (lf 1157562554194542628) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1884388) (lf 882795691481792534) (lf 1884388) (lf 1884388)) (lf 3211559)) (node (node (lf 12684992683) (lf 9150485879449511854132) (lf 12684992683) (lf 12684992683)) (node (lf 14966972559) (lf 76974940848136) (lf 14966972559) (lf 14966972559)) (node (lf 138554573095116) (lf 127553684439066) (lf 138554573095116) (lf 138554573095116)) (lf 3375457))) (node (node (node (lf 112710479126669) (lf 8855211853688846254096) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639157) (lf 9372081032898448162936) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571270) (lf 107761535320076) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775456441) (lf 9002956955159259398182) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838921751) (lf 9372062965723380514840) (lf 5838921751) (lf 5838921751)) (node (lf 1564833) (lf 9933168660) (lf 1564833) (lf 1564833)) (node (lf 16980353229) (lf 9076536755975767752724) (lf 16980353229) (lf 16980353229)) (node (lf 3252619) (lf 8560235113882099269700) (lf 3252619) (lf 3252619))) (node (node (lf 100617059377319) (lf 9371765736944066543656) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560226109437932765320) (lf 1157536166317735978) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986798631) (lf 909820588183601174) (lf 7986798631) (lf 7986798631)) (lf 3473717)) (node (node (lf 96218744414351) (lf 9150666024534118629430) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027432137) (lf 8559982879317617229832) (lf 14027432137) (lf 14027432137)) (node (lf 139653413453998) (lf 93469494558756) (lf 139653413453998) (lf 139653413453998)) (lf 3309929))) (node (node (node (lf 95668115996815) (lf 9298239956233342550032) (lf 95668115996815) (lf 95668115996815)) (node (lf 138001528610971) (lf 1157532865501102088) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384981) (lf 81373390077966) (lf 14564384981) (lf 14564384981)) (node (lf 68727731871803) (lf 9076680883258471776298) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 120407194837147) (lf 7600842270470639566876) (lf 120407194837147) (lf 120407194837147)) (node (lf 1459212463857270853) (lf 270358) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587351) (lf 9224137730163476873236) (lf 17114587351) (lf 17114587351)) (node (lf 3293453) (lf 9224317903835385970762) (lf 3293453) (lf 3293453))) (node (node (lf 97318121824393) (lf 9298086847040151207976) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679437) (lf 17248878696) (lf 1679437) (lf 1679437)) (node (lf 66527500754985) (lf 1126007667169984534) (lf 66527500754985) (lf 66527500754985)) (lf 3293509)) (node (node (lf 7583703085) (lf 9371864833728054919240) (lf 7583703085) (lf 7583703085)) (node (lf 120410953392339) (lf 111059801817096) (lf 120410953392339) (lf 120410953392339)) (node (lf 13651140118578579005522) (lf 7305793448880598712356) (lf 13651140118578579005522) (lf 13651140118578579005522)) (lf 3252619)))) (node (node (node (node (lf 1613989) (lf 3506557) (lf 1613989) (lf 1613989)) (node (lf 1098981675520925860) (lf 9372026965513663807564) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134705007206611) (lf 6124985642184786214924) (lf 134705007206611) (lf 134705007206611)) (node (lf 1117027413064843444) (lf 9076897052742051069988) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 679963) (lf 7527046284777389129752) (lf 679963) (lf 679963)) (node (lf 12685058221) (lf 1157532865769537548) (lf 12685058221) (lf 12685058221)) (node (lf 138003676356819) (lf 127552879132686) (lf 138003676356819) (lf 138003676356819)) (node (lf 114852675792889672658288700) (lf 127556503011396) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 105014032031887) (lf 9372080982320913285148) (lf 105014032031887) (lf 105014032031887)) (node (lf 117661570236615) (lf 891801247240732698) (lf 117661570236615) (lf 117661570236615)) (node (lf 1810593) (lf 9076897043945958047764) (lf 1810593) (lf 1810593)) (lf 3440925)) (node (node (lf 102266259734699) (lf 7600959373956556062766) (lf 102266259734699) (lf 102266259734699)) (node (lf 114912858300559) (lf 1157552661676752978) (lf 114912858300559) (lf 114912858300559)) (node (lf 9150666052578913616040) (lf 9002758790178584969242) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3490125))) (node (node (node (lf 110512261243017) (lf 7822122127965194256400) (lf 110512261243017) (lf 110512261243017)) (node (lf 135252279746726) (lf 9372062998708729348180) (lf 135252279746726) (lf 135252279746726)) (node (lf 47834326425623) (lf 6125057699778824273932) (lf 47834326425623) (lf 47834326425623)) (node (lf 1144050661371723958) (lf 7453367402570055188518) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 14295474325) (lf 9371864807339775852568) (lf 14295474325) (lf 14295474325)) (node (lf 12819292319) (lf 1157540562485264398) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 84672327663636) (lf 8389369941) (lf 8389369941)) (node (lf 9445881521099733975230) (lf 134154512400466) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 160532187643941) (lf 8855364983772758523934) (lf 160532187643941) (lf 160532187643941)) (node (lf 114912455614661) (lf 891803996489564198) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241445) (lf 11140382742) (lf 15638241445) (lf 15638241445)) (lf 3326247)) (node (node (lf 12684992653) (lf 9150666023434607001652) (lf 12684992653) (lf 12684992653)) (node (lf 7583965263) (lf 6272559592575707807752) (lf 7583965263) (lf 7583965263)) (node (lf 138553767592108) (lf 8560172040397571784730) (lf 138553767592108) (lf 138553767592108)) (lf 3490145))) (node (node (node (lf 918828892453732493) (lf 7379508356586416799760) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16711622837) (lf 725157614459142152) (lf 16711622837) (lf 16711622837)) (node (lf 1108007568621101254) (lf 127552744914956) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9445854497302812360920) (lf 107763548586026) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 84628054252200188107210760) (lf 6715326497336932417564) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548449) (lf 909815645347594260) (lf 1548449) (lf 1548449)) (node (lf 6376087631) (lf 7305658332095684329492) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 9224471022924181962820) (lf 3449251) (lf 3449251))) (node (node (lf 126456052383911) (lf 9150422822457658785832) (lf 126456052383911) (lf 126456052383911)) (node (lf 1663051) (lf 1157560355573907498) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 1125993373518610454) (lf 15638257863) (lf 15638257863)) (lf 3391803)) (node (node (lf 11745452175) (lf 8043681238323460374586) (lf 11745452175) (lf 11745452175)) (node (lf 14027399313) (lf 7231862342004387381256) (lf 14027399313) (lf 14027399313)) (node (lf 13577380161131920359472) (lf 8560054952304818077732) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3441009))) (node (node (node (lf 113261375897743) (lf 5829873772398985314328) (lf 113261375897743) (lf 113261375897743)) (node (lf 1126004373065261210) (lf 1157559253780561928) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368585) (lf 891790796242731022) (lf 14564368585) (lf 14564368585)) (node (lf 69827243499579) (lf 8560181056392919564330) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 119857371906203) (lf 9371765730346996776988) (lf 119857371906203) (lf 119857371906203)) (node (lf 117111747322053) (lf 108862456250390) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587295) (lf 115458653700116) (lf 17114587295) (lf 17114587295)) (node (lf 3293455) (lf 9003056058540317540434) (lf 3293455) (lf 3293455))) (node (node (lf 128104447402121) (lf 9298122875837170237480) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 1157533969039278148) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129453998121) (lf 1126008766681628694) (lf 62129453998121) (lf 62129453998121)) (lf 3227975)) (node (node (lf 16174686383) (lf 8043735289215570313288) (lf 16174686383) (lf 16174686383)) (node (lf 14631485651) (lf 135249057988616) (lf 14631485651) (lf 14631485651)) (node (lf 68727597867093) (lf 9076680879959936892964) (lf 68727597867093) (lf 68727597867093)) (lf 3408249)))) (node (node (node (node (lf 40133852274697) (lf 3506559) (lf 40133852274697) (lf 40133852274697)) (node (lf 9002857885867424645268) (lf 8855392031758801862734) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319253) (lf 9002677717688710758412) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528440148023) (lf 7231889380094826070054) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 3557007381) (lf 7379508360984463310872) (lf 3557007381) (lf 3557007381)) (node (lf 1564735) (lf 1157552656979132428) (lf 1564735) (lf 1564735)) (node (lf 138003676356763) (lf 9224263827654508593166) (lf 138003676356763) (lf 138003676356763)) (node (lf 16980599005) (lf 111063962566726) (lf 16980599005) (lf 16980599005))) (node (node (lf 999903581619609742) (lf 7379481342685233922078) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1646665) (lf 11006910500) (lf 1646665) (lf 1646665)) (node (lf 2105553) (lf 747682203089190934) (lf 2105553) (lf 2105553)) (lf 3359007)) (node (node (lf 1417261) (lf 8855364992568851546158) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 1157560358258262098) (lf 13893198023) (lf 13893198023)) (node (lf 16980517093) (lf 7231889373497756303386) (lf 16980517093) (lf 16980517093)) (lf 3424597))) (node (node (node (lf 42333143965709) (lf 7526983229984559317008) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655849) (lf 9372081014206750490710) (lf 3825655849) (lf 3825655849)) (node (lf 65426780905495) (lf 91268860657676) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393833) (lf 7453376409769309945894) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 2080579607) (lf 7896161310237346398232) (lf 2080579607) (lf 2080579607)) (node (lf 17114325151) (lf 88520618328084) (lf 17114325151) (lf 17114325151)) (node (lf 8389369885) (lf 9224065672569438814228) (lf 8389369885) (lf 8389369885)) (node (lf 1056889) (lf 135255500439656) (lf 1056889) (lf 1056889))) (node (node (lf 12148088997) (lf 9298122870339612098590) (lf 12148088997) (lf 12148088997)) (node (lf 128107132035271) (lf 1157562554328760358) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443547845) (lf 945847186716147734) (lf 16443547845) (lf 16443547845)) (lf 3195179)) (node (node (lf 26941189316623) (lf 9372080995515052818484) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448785) (lf 9126985736) (lf 5436448785) (lf 5436448785)) (node (lf 16174932143) (lf 9076843004048964386842) (lf 16174932143) (lf 16174932143)) (lf 3195235))) (node (node (node (lf 43433863553039) (lf 7822320286348798918672) (lf 43433863553039) (lf 43433863553039)) (node (lf 1531963) (lf 88519813021704) (lf 1531963) (lf 1531963)) (node (lf 5973401673) (lf 7748524300655548481548) (lf 5973401673) (lf 5973401673)) (node (lf 2056315) (lf 127554758180906) (lf 2056315) (lf 2056315))) (node (node (lf 972878685320454280) (lf 7895918118056491204636) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105529) (lf 1157552657516003348) (lf 2105529) (lf 2105529)) (node (lf 8523604047) (lf 9002758786880050085908) (lf 8523604047) (lf 8523604047)) (node (lf 3383707) (lf 8560235114981610897478) (lf 3383707) (lf 3383707))) (node (node (lf 31338833174565) (lf 7600959370658021179432) (lf 31338833174565) (lf 31338833174565)) (node (lf 1486246157188956235) (lf 13556596769) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1892519) (lf 14093533206) (lf 1892519) (lf 1892519)) (lf 3440961)) (node (node (lf 7010555477762724118670) (lf 9371846811632964010042) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5839167571) (lf 93467615510536) (lf 5839167571) (lf 5839167571)) (node (lf 1974449) (lf 107763145932836) (lf 1974449) (lf 1974449)) (lf 3391859))) (node (node (node (lf 82209907429036952849072140) (lf 7822122132363240767512) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094124077) (lf 1157506477490077708) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 90169483231246) (lf 16711884953) (lf 16711884953)) (node (lf 140204713140443) (lf 8560199070791429079082) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 85837127663781805736280084) (lf 8855337961075482624028) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 125908377247941) (lf 141301337702422) (lf 125908377247941) (lf 125908377247941)) (node (lf 761937) (lf 137448886583316) (lf 761937) (lf 761937)) (node (lf 3457297) (lf 9224480037820018114642) (lf 3457297) (lf 3457297))) (node (node (lf 8560118009301034123428) (lf 9150666016837537234984) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14832738507) (lf 1157559257807093828) (lf 14832738507) (lf 14832738507)) (node (lf 13282160193960348811304) (lf 1108013059601661974) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3375433)) (node (node (lf 11879653521) (lf 9371900862525073948744) (lf 11879653521) (lf 11879653521)) (node (lf 64327135158293) (lf 7453376393276635529224) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936103172250681428) (lf 8560181053094384680996) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3506553))))) (node (node (node (node (node (lf 1351817) (lf 3277179) (lf 1351817) (lf 1351817)) (node (lf 64325524299813) (lf 9150666034429723279432) (lf 64325524299813) (lf 64325524299813)) (node (lf 102762974726248130400632852) (lf 9002920909869565952008) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641074869) (lf 9224281854147646013476) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674638256168252850312) (lf 7600770210677578252312) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4094009373) (lf 1157515273583230988) (lf 4094009373) (lf 4094009373)) (node (lf 104576584825608357357961242) (lf 9224119712466432475150) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139654890217658) (lf 9224317886243199926314) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 121506572230797) (lf 7896161312436369653788) (lf 121506572230797) (lf 121506572230797)) (node (lf 1468220762757857351) (lf 747686059164614682) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827033) (lf 9002902902068126203924) (lf 1827033) (lf 1827033)) (lf 3408153)) (node (node (lf 1400875) (lf 9372080988917983051816) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1157559257941311558) (lf 1695823) (lf 1695823)) (node (lf 128108474212521) (lf 7748371185964799000602) (lf 128108474212521) (lf 128108474212521)) (lf 3539273))) (node (node (node (lf 11342585993) (lf 7600743184681767469072) (lf 11342585993) (lf 11342585993)) (node (lf 65424633159703) (lf 9150548947436481200212) (lf 65424633159703) (lf 65424633159703)) (node (lf 8117540287063797563540) (lf 891789696731103244) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 113039213249465437307715638) (lf 108862791794726) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 10537345173) (lf 9371765728147973521432) (lf 10537345173) (lf 10537345173)) (node (lf 8523341871) (lf 141296773808142) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029675210) (lf 765693303332192276) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 69827243728991) (lf 137452242026566) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1319071) (lf 7600878300367170224158) (lf 1319071) (lf 1319071)) (node (lf 57729259986953) (lf 1157552658589745188) (lf 57729259986953) (lf 57729259986953)) (node (lf 942187) (lf 747687700647411734) (lf 942187) (lf 942187)) (lf 3309861)) (node (node (lf 11068316686594672459788) (lf 9372062977818008420398) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14966972615) (lf 1157560360539963508) (lf 14966972615) (lf 14966972615)) (node (lf 16980418765) (lf 108861986488346) (lf 16980418765) (lf 16980418765)) (lf 3539287))) (node (node (node (lf 10537279629) (lf 7895963147455695224848) (lf 10537279629) (lf 10537279629)) (node (lf 3825541145) (lf 9298276037806919712880) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631495) (lf 7453250294686092181516) (lf 122609976631495) (lf 122609976631495)) (node (lf 113643749955257345633878072) (lf 8560199068592405823526) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 47832447000599) (lf 9371909843336049639448) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564861) (lf 1157518572655034388) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 7748371182666264117268) (lf 14832804045) (lf 14832804045)) (node (lf 2105585) (lf 7748524331441874059332) (lf 2105585) (lf 2105585))) (node (node (lf 1324114368627277863) (lf 7379517376979811090472) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 128106595131529) (lf 891806195512819754) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274567) (lf 11408850966) (lf 7047274567) (lf 7047274567)) (lf 3375413)) (node (node (lf 11879702699) (lf 9371900852629469298742) (lf 11879702699) (lf 11879702699)) (node (lf 14027448521) (lf 6272586614173472079880) (lf 14027448521) (lf 14027448521)) (node (lf 139654084739246) (lf 7748380198661611896868) (lf 139654084739246) (lf 139654084739246)) (lf 3178857))) (node (node (node (lf 96217938927759) (lf 9298059812248247402512) (lf 96217938927759) (lf 96217938927759)) (node (lf 138001394393243) (lf 1157516372826439688) (lf 138001394393243) (lf 138001394393243)) (node (lf 5973385241) (lf 9224317869750525509644) (lf 5973385241) (lf 5973385241)) (node (lf 68727732068443) (lf 7453367404769078444074) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 3959660571) (lf 9297915703657241051164) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 93469293232150) (lf 1613893) (lf 1613893)) (node (lf 17114587355) (lf 7305676346494193844244) (lf 17114587355) (lf 17114587355)) (node (lf 3178765) (lf 9224416980828165046342) (lf 3178765) (lf 3178765))) (node (node (lf 89464347826477860678565896) (lf 9371846801737359360040) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 13826097355) (lf 14094180434) (lf 13826097355) (lf 13826097355)) (node (lf 62129454243913) (lf 945863679390810134) (lf 62129454243913) (lf 62129454243913)) (lf 3195205)) (node (node (lf 7583703087) (lf 9298239979323086733370) (lf 7583703087) (lf 7583703087)) (node (lf 7718232147) (lf 9224137723566407106568) (lf 7718232147) (lf 7718232147)) (node (lf 8255365235) (lf 134151425392676) (lf 8255365235) (lf 8255365235)) (lf 3342709)))) (node (node (node (node (lf 1613965) (lf 3416479) (lf 1613965) (lf 1613965)) (node (lf 134702859460757) (lf 9372062992111659581512) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771155) (lf 9002956938666584981512) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135043461982748884) (lf 9224317882944665042980) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 679957) (lf 9371657641756916432920) (lf 679957) (lf 679957)) (node (lf 12685107373) (lf 10805673996) (lf 12685107373) (lf 12685107373)) (node (lf 121510733439131) (lf 108861181181966) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084797) (lf 108864805060676) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1302559) (lf 9371909845535072895004) (lf 1302559) (lf 1302559)) (node (lf 118211393167559) (lf 17248239642) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810649) (lf 9224317874148572020756) (lf 1810649) (lf 1810649)) (lf 3522841)) (node (node (lf 1342130966965354539) (lf 9372026947921477763116) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 43435743043599) (lf 1157552661139882058) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855486620552901755048) (lf 7231871359099246788634) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3293515))) (node (node (node (lf 13490266249) (lf 6198808649475800924176) (lf 13490266249) (lf 13490266249)) (node (lf 104465954168998) (lf 9371927890719907987540) (lf 104465954168998) (lf 104465954168998)) (node (lf 48934106587159) (lf 7305604284502109274124) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310192311) (lf 134151559610406) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14295441557) (lf 8855337958876459368472) (lf 14295441557) (lf 14295441557)) (node (lf 12819325087) (lf 10805690382) (lf 12819325087) (lf 12819325087)) (node (lf 6241869901) (lf 1044916484389912596) (lf 6241869901) (lf 6241869901)) (node (lf 140204578889919) (lf 135253487173706) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1351717) (lf 8855337962174994251806) (lf 1351717) (lf 1351717)) (node (lf 99135754491495030974873608) (lf 17248337958) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1908965) (lf 945846087204503574) (lf 1908965) (lf 1908965)) (lf 3227943)) (node (node (lf 11611234445) (lf 9371846808334429126708) (lf 11611234445) (lf 11611234445)) (node (lf 8191291231262545068174) (lf 78074452492296) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 138554573095084) (lf 134150754304026) (lf 138554573095084) (lf 138554573095084)) (lf 3408225))) (node (node (node (lf 112711552868493) (lf 9371720687753653223440) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639145) (lf 141302814277665) (lf 12416639145) (lf 12416639145)) (node (lf 999917878962176198) (lf 108861046964236) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 136905641238745) (lf 9076743931454231822374) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 47832447049751) (lf 9372080980121890029592) (lf 47832447049751) (lf 47832447049751)) (node (lf 2105535) (lf 17248190484) (lf 2105535) (lf 2105535)) (node (lf 14832738461) (lf 6272640663966070390804) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 9002956971651933814852) (lf 3318163) (lf 3318163))) (node (node (lf 127005875314855) (lf 7379535391378320605224) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560262138234951729288) (lf 1157540564364312618) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 6912794663) (lf 945849385739436054) (lf 6912794663) (lf 6912794663)) (lf 3506485)) (node (node (lf 11745452199) (lf 9372026953419035902006) (lf 11745452199) (lf 11745452199)) (node (lf 16174948557) (lf 9002704737087451774984) (lf 16174948557) (lf 16174948557)) (node (lf 1974385) (lf 7305676355290286866468) (lf 1974385) (lf 1974385)) (lf 3342697))) (node (node (node (lf 113260302041231) (lf 9372026932528314974224) (lf 113260302041231) (lf 113260302041231)) (node (lf 138001260044443) (lf 1157533965012746248) (lf 138001260044443) (lf 138001260044443)) (node (lf 14564384969) (lf 747675606019391502) (lf 14564384969) (lf 14564384969)) (node (lf 69827243696219) (lf 9224254835848416624682) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 120409073885339) (lf 7895990175650529263644) (lf 120409073885339) (lf 120409073885339)) (node (lf 178125984563269) (lf 1318934) (lf 178125984563269) (lf 178125984563269)) (node (lf 14967038111) (lf 107762072190996) (lf 14967038111) (lf 14967038111)) (node (lf 3326221) (lf 9224416983027188301898) (lf 3326221) (lf 3326221))) (node (node (lf 128104984289447) (lf 7896161319033439420456) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535388921925) (lf 17248977012) (lf 44535388921925) (lf 44535388921925)) (node (lf 57731273269289) (lf 945864778902454294) (lf 57731273269289) (lf 57731273269289)) (lf 3342661)) (node (node (lf 7583703081) (lf 7822347338732888768584) (lf 7583703081) (lf 7583703081)) (node (lf 119861130461395) (lf 115457848393736) (lf 119861130461395) (lf 119861130461395)) (node (lf 2007157) (lf 7748515306650433257508) (lf 2007157) (lf 2007157)) (lf 3277175)))) (node (node (node (node (lf 882795696851353736) (lf 3539325) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 1098981675520925844) (lf 9372062994310682837068) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 121510330785941) (lf 81373255860236) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135041811574325428) (lf 9224471005331995918372) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1234031379621265428) (lf 7895981166252251250712) (lf 1234031379621265428) (lf 1234031379621265428)) (node (lf 16980091061) (lf 891801246301208588) (lf 16980091061) (lf 16980091061)) (node (lf 122610245066907) (lf 134149948997646) (lf 122610245066907) (lf 122610245066907)) (node (lf 14020102025499227422780) (lf 134153572876356) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 122606218076303) (lf 6715371534432717832222) (lf 122606218076303) (lf 122606218076303)) (node (lf 126457663258823) (lf 945844442769276954) (lf 126457663258823) (lf 126457663258823)) (node (lf 1777873) (lf 9224470996535902896148) (lf 1777873) (lf 1777873)) (lf 3473693)) (node (node (lf 11678351531) (lf 7822320302841473335342) (lf 11678351531) (lf 11678351531)) (node (lf 14027448519) (lf 1157559258746617938) (lf 14027448519) (lf 14027448519)) (node (lf 8255266891) (lf 9076545766473557393434) (lf 8255266891) (lf 8255266891)) (lf 3293523))) (node (node (node (lf 900812294652559497) (lf 6346391609265000529936) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1107989974287311014) (lf 9372081013107238862932) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65426781003799) (lf 90169349013516) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144050661371592886) (lf 7748515307749944885286) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 117110136348821) (lf 7822347312344609701912) (lf 117110136348821) (lf 117110136348821)) (node (lf 17114325175) (lf 1157552657113350158) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 7231817312605183361044) (lf 6241820701) (lf 6241820701)) (node (lf 2105473) (lf 135254024044626) (lf 2105473) (lf 2105473))) (node (node (lf 160532187676709) (lf 9298086841542593069086) (lf 160532187676709) (lf 160532187676709)) (node (lf 119310502125765) (lf 1157552658723962918) (lf 119310502125765) (lf 119310502125765)) (node (lf 2007269) (lf 882796790993436694) (lf 2007269) (lf 2007269)) (lf 3424553)) (node (node (lf 6936768500368374268044) (lf 9372026952319524274228) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465169) (lf 81372987424776) (lf 5436465169) (lf 5436465169)) (node (lf 17114734823) (lf 8560181047596826542106) (lf 17114734823) (lf 17114734823)) (lf 3514795))) (node (node (node (lf 1171471) (lf 9371756716550672252944) (lf 1171471) (lf 1171471)) (node (lf 16711622825) (lf 1157503178686709768) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568553951430) (lf 134149814779916) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445854497302812229816) (lf 108863060230186) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 84628054252200188107194376) (lf 7379409283991684235292) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105533) (lf 1157536164841340948) (lf 2105533) (lf 2105533)) (node (lf 6376087583) (lf 7453232284685629177876) (lf 6376087583) (lf 6376087583)) (node (lf 3482023) (lf 9224480030123436720196) (lf 3482023) (lf 3482023))) (node (node (lf 126456052433063) (lf 9297996775047603634216) (lf 126456052433063) (lf 126456052433063)) (node (lf 58829174317131) (lf 1157562554597195818) (lf 58829174317131) (lf 58829174317131)) (node (lf 15638257831) (lf 13153894422) (lf 15638257831) (lf 15638257831)) (lf 3350935)) (node (node (lf 105015105872015) (lf 8855337977568157040698) (lf 105015105872015) (lf 105015105872015)) (node (lf 16174948497) (lf 7305649318299359805448) (lf 16174948497) (lf 16174948497)) (node (lf 13577380161131920359472) (lf 9002776810074652622884) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3457393))) (node (node (node (lf 1187857) (lf 6715317487938654404632) (lf 1187857) (lf 1187857)) (node (lf 1126003273486385306) (lf 1157560353292206088) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16711885013) (lf 84671925010446) (lf 16711885013) (lf 16711885013)) (node (lf 114248139091603013227069530) (lf 9076689890457726533674) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 119859250954395) (lf 7600959364060951412764) (lf 119859250954395) (lf 119859250954395)) (node (lf 125907840344261) (lf 141300532297750) (lf 125907840344261) (lf 125907840344261)) (node (lf 778329) (lf 127553281785876) (lf 778329) (lf 778329)) (node (lf 3326223) (lf 9076843034835289964626) (lf 3326223) (lf 3326223))) (node (node (lf 128104447385737) (lf 8855419032465845207080) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249052440094493409292) (lf 1157536168062566468) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 66527500509225) (lf 945866977925742614) (lf 66527500509225) (lf 66527500509225)) (lf 3260743)) (node (node (lf 11879686313) (lf 8855392028460266979400) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 137448081276936) (lf 1744981) (lf 1744981)) (node (lf 68727597867061) (lf 9224254832549881741348) (lf 68727597867061) (lf 68727597867061)) (lf 3424633)))) (node (node (node (node (lf 40134926016521) (lf 5756068777307456864272) (lf 40134926016521) (lf 40134926016521)) (node (lf 1499191) (lf 9298239990318203011150) (lf 1499191) (lf 1499191)) (node (lf 134704738771141) (lf 747674506507763724) (lf 134704738771141) (lf 134704738771141)) (node (lf 65428660084791) (lf 7305676356389798494246) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 5704687637) (lf 7379517368183718068248) (lf 5704687637) (lf 5704687637)) (node (lf 4228341815) (lf 1157559254048997388) (lf 4228341815) (lf 4228341815)) (node (lf 138003407855819) (lf 9076842997451894620174) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980598973) (lf 115462009143366) (lf 16980598973) (lf 16980598973))) (node (node (lf 270367) (lf 7527055295275178770462) (lf 270367) (lf 270367)) (node (lf 44535120453701) (lf 882795697723179044) (lf 44535120453701) (lf 44535120453701)) (node (lf 1712289) (lf 10334978070) (lf 1712289) (lf 1712289)) (lf 3178789)) (node (node (lf 26941055131685) (lf 9298086850338686091310) (lf 26941055131685) (lf 26941055131685)) (node (lf 113813078204559) (lf 1157562557281550418) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175112397) (lf 7305676349792728727578) (lf 16175112397) (lf 16175112397)) (lf 3490133))) (node (node (node (lf 42334217707533) (lf 7600770206279531741200) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825655833) (lf 9298239996915272777818) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215151126) (lf 8560036924712169029644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440393785) (lf 7748524314949199642662) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3691192343) (lf 8855392002071987912728) (lf 3691192343) (lf 3691192343)) (node (lf 466993) (lf 141297176461332) (lf 466993) (lf 466993)) (node (lf 14832853205) (lf 6272631656766815633428) (lf 14832853205) (lf 14832853205)) (node (lf 1056881) (lf 137454523727976) (lf 1056881) (lf 1056881))) (node (node (lf 12148121765) (lf 9372026940224896368670) (lf 12148121765) (lf 12148121765)) (node (lf 114912455614601) (lf 11408850977) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547813) (lf 1044926379994693654) (lf 16443547813) (lf 16443547813)) (lf 3244331)) (node (node (lf 34637770743847) (lf 8855337975369133785142) (lf 34637770743847) (lf 34637770743847)) (node (lf 7583965257) (lf 882780298318888968) (lf 7583965257) (lf 7583965257)) (node (lf 17114652879) (lf 9224416956638909235226) (lf 17114652879) (lf 17114652879)) (lf 3228003))) (node (node (node (lf 43433863667727) (lf 7896107262643771342864) (lf 43433863667727) (lf 43433863667727)) (node (lf 67623924883483) (lf 141296371154952) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901719) (lf 9224263826554996965388) (lf 8120901719) (lf 8120901719)) (node (lf 69827377979507) (lf 134151828045866) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 7969822190145161560200) (lf 7379454319987958022172) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1450145) (lf 1157559254585868308) (lf 1450145) (lf 1450145)) (node (lf 6375989279) (lf 9076545763175022510100) (lf 6375989279) (lf 6375989279)) (node (lf 3178761) (lf 9002956972751445442630) (lf 3178761) (lf 3178761))) (node (node (lf 22542605918217) (lf 7896107275837910876200) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486246157188972619) (lf 13557309514) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16577781959) (lf 15570108438) (lf 16577781959) (lf 16577781959)) (lf 3473729)) (node (node (lf 1450033) (lf 8043735281518988918842) (lf 1450033) (lf 1450033)) (node (lf 63228026200147) (lf 7231889363602151653384) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175145137) (lf 108862657576996) (lf 16175145137) (lf 16175145137)) (lf 3473779))) (node (node (node (lf 82209907429036952849072136) (lf 7895909108658213191704) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4094124061) (lf 88520081457164) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 91268994875406) (lf 1794139) (lf 1794139)) (node (lf 140204713140411) (lf 9076707904856236048426) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 85837127663781805736280076) (lf 9298059818845317169180) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14295867589) (lf 127554154201110) (lf 14295867589) (lf 14295867589)) (node (lf 729169) (lf 7305793440084505690132) (lf 729169) (lf 729169)) (node (lf 3490065) (lf 9224471042715391262824) (lf 3490065) (lf 3490065))) (node (node (lf 8560081976655523119240) (lf 9298239969427482083368) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13758980237) (lf 1157560357318737988) (lf 13758980237) (lf 13758980237)) (node (lf 13282196222757367775272) (lf 1108019656671526934) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3408201)) (node (node (lf 16174686377) (lf 8855401035659521736776) (lf 16174686377) (lf 16174686377)) (node (lf 64327403610181) (lf 7748524298456525225992) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936103172250681396) (lf 9076689887159191650340) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3187075))))) (node (node (node (node (node (lf 1613961) (lf 3342715) (lf 1613961) (lf 1613961)) (node (lf 64324987297813) (lf 9298239987019668127816) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726246480931749908) (lf 9076707886164538376200) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104664461525) (lf 8560235096289913225252) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7674638256168252833928) (lf 7822131139562495524888) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8389107757) (lf 747686058225090572) (lf 8389107757) (lf 8389107757)) (node (lf 104576584816600607743361050) (lf 93468018163726) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 138555311210682) (lf 9224416965435002257450) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 8117414157133615939732) (lf 8855392004271011168284) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1468229558850879559) (lf 10335035418) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 1827025) (lf 9224263830953043476500) (lf 1827025) (lf 1827025)) (lf 3424537)) (node (node (lf 32438747504683) (lf 9371729710346070769708) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523139655) (lf 1157560357452955718) (lf 44535523139655) (lf 44535523139655)) (node (lf 136905372803273) (lf 8560027925209495666714) (lf 136905372803273) (lf 136905372803273)) (lf 3162443))) (node (node (node (lf 13490069641) (lf 7895891089861657165840) (lf 13490069641) (lf 13490069641)) (node (lf 11437512784544570728470) (lf 9298122900026426048596) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 9003002018649834406036) (lf 1125976880844029964) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204444672231) (lf 111061815083046) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 99516339658901) (lf 7600959361861928157208) (lf 99516339658901) (lf 99516339658901)) (node (lf 8523341855) (lf 1157515273717448718) (lf 8523341855) (lf 8523341855)) (node (lf 8191345281055680184474) (lf 9932292116) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138711704186634616894) (lf 115462277578826) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319069) (lf 9297978755151535980574) (lf 1319069) (lf 1319069)) (node (lf 57730333745221) (lf 1157559255659610148) (lf 57730333745221) (lf 57730333745221)) (node (lf 194621209395302) (lf 765702099425329174) (lf 194621209395302) (lf 194621209395302)) (lf 3326245)) (node (node (lf 11879686315) (lf 9372080992216517935150) (lf 11879686315) (lf 11879686315)) (node (lf 122609439662223) (lf 1157562559563251828) (lf 122609439662223) (lf 122609439662223)) (node (lf 15369609389) (lf 111061009776666) (lf 15369609389) (lf 15369609389)) (lf 3359067))) (node (node (node (lf 11611021453) (lf 9297915697060171284496) (lf 11611021453) (lf 11611021453)) (node (lf 8120639529) (lf 9372063014101892137072) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068499) (lf 7748398199865981878284) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775554793) (lf 9224281855247157641254) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3691241495) (lf 9298239960631389061144) (lf 3691241495) (lf 3691241495)) (node (lf 1564857) (lf 9932382228) (lf 1564857) (lf 1564857)) (node (lf 16980353237) (lf 8560027921910960783380) (lf 16980353237) (lf 16980353237)) (node (lf 3187075) (lf 9224263857341322543172) (lf 3187075) (lf 3187075))) (node (node (lf 1324114369164148775) (lf 8855256902879259574312) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 8560262142083443769540) (lf 1157533967294447658) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274535) (lf 882798990016725014) (lf 7047274535) (lf 7047274535)) (lf 3391797)) (node (node (lf 97318524477583) (lf 9371909859828724056118) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948559) (lf 84671522357256) (lf 16174948559) (lf 16174948559)) (node (lf 131956832059566) (lf 8560036937906308562980) (lf 131956832059566) (lf 131956832059566)) (lf 3211625))) (node (node (node (lf 113810124972175) (lf 8855391997673941401616) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015911211163) (lf 1157518571849728008) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901705) (lf 9076842996352382992396) (lf 8120901705) (lf 8120901705)) (node (lf 68727732068411) (lf 7748515309948968140842) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 6107144219) (lf 7895981168451274506268) (lf 6107144219) (lf 6107144219)) (node (lf 46734412161093) (lf 93467145748502) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070879) (lf 7748398204264028389396) (lf 14967070879) (lf 14967070879)) (node (lf 3195149) (lf 9002956974950468698186) (lf 3195149) (lf 3195149))) (node (node (lf 92919941079177) (lf 9371864816135868874792) (lf 92919941079177) (lf 92919941079177)) (node (lf 14631403723) (lf 14093918290) (lf 14631403723) (lf 14631403723)) (node (lf 62129454243881) (lf 1044942872669356054) (lf 62129454243881) (lf 62129454243881)) (lf 3227973)) (node (node (lf 3288703017) (lf 9298276008120105762874) (lf 3288703017) (lf 3288703017)) (node (lf 7718264915) (lf 107761266884616) (lf 7718264915) (lf 7718264915)) (node (lf 7986896979) (lf 135250937036836) (lf 7986896979) (lf 7986896979)) (lf 3162487)))) (node (node (node (node (lf 1351829) (lf 3441021) (lf 1351829) (lf 1351829)) (node (lf 134702322458773) (lf 9372081006510169096264) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307530389) (lf 9224317867551502254088) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135043461982748852) (lf 9003056033251550101540) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 221207) (lf 7379454317788934766616) (lf 221207) (lf 221207)) (node (lf 12685107357) (lf 9396297740) (lf 12685107357) (lf 12685107357)) (node (lf 121510733373595) (lf 111060204470286) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329235005) (lf 111063828348996) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 52228882882575) (lf 9298239962830412316700) (lf 52228882882575) (lf 52228882882575)) (node (lf 127008023060679) (lf 882794047985975322) (lf 127008023060679) (lf 127008023060679)) (node (lf 1810641) (lf 9003056024455457079316) (lf 1810641) (lf 1810641)) (lf 3375389)) (node (node (lf 1342130966965370923) (lf 9372080991117006307372) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 52232104501263) (lf 1157559258209747018) (lf 52232104501263) (lf 52232104501263)) (node (lf 9150634525732254580904) (lf 7305658335394219212826) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3342667))) (node (node (node (lf 110511187435657) (lf 7379400270195359711248) (lf 110511187435657) (lf 110511187435657)) (node (lf 1107989974287311014) (lf 9298239993616737894484) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 52232641470487) (lf 7453178237092054122508) (lf 52232641470487) (lf 52232641470487)) (node (lf 135805189939383) (lf 135251071254566) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 117110136316053) (lf 9150485864056349065240) (lf 117110136316053) (lf 117110136316053)) (node (lf 17114325179) (lf 9530515470) (lf 17114325179) (lf 17114325179)) (node (lf 6241869853) (lf 1125981278890541076) (lf 6241869853) (lf 6241869853)) (node (lf 17114816735) (lf 137452510462026) (lf 17114816735) (lf 17114816735))) (node (node (lf 1315079681447624741) (lf 7600977379558972555294) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 99135754527527676485877768) (lf 882796797234806822) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443580645) (lf 1107975676205760534) (lf 16443580645) (lf 16443580645)) (lf 3260711)) (node (node (lf 11879686285) (lf 9371864822732938641460) (lf 11879686285) (lf 11879686285)) (node (lf 5436465229) (lf 666607513118081032) (lf 5436465229) (lf 5436465229)) (node (lf 131956697825452) (lf 135250265948186) (lf 131956697825452) (lf 131956697825452)) (lf 3440993))) (node (node (node (lf 11611119757) (lf 7379481334988652527632) (lf 11611119757) (lf 11611119757)) (node (lf 16711622839) (lf 725156514947497992) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568621101266) (lf 111060070252556) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 136905641238713) (lf 9224317884044176670758) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 13745439023113) (lf 6346391615862070296604) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548473) (lf 882794047583322132) (lf 1548473) (lf 1548473)) (node (lf 16980353181) (lf 91269397528596) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 9076743947946906239044) (lf 3350935) (lf 3350935))) (node (node (lf 1035927981531660455) (lf 8043618178033072422952) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8560262142083443769480) (lf 1157552658992398378) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908967) (lf 1044928579017981974) (lf 1908967) (lf 1908967)) (lf 3522871)) (node (node (lf 105015105904783) (lf 9372062982216054931510) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027432081) (lf 6272631650169745866760) (lf 14027432081) (lf 14027432081)) (node (lf 1657395039200673872) (lf 7453250307880231714852) (lf 1657395039200673872) (lf 1657395039200673872)) (lf 3285391))) (node (node (node (lf 113261375783055) (lf 9372062961325334003728) (lf 113261375783055) (lf 113261375783055)) (node (lf 855787295844155546) (lf 1157540562082611208) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16711885015) (lf 765690004797308942) (lf 16711885015) (lf 16711885015)) (node (lf 69827243696187) (lf 7453376411968333201450) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 120409073901723) (lf 7379517370382741323804) (lf 120409073901723) (lf 120409073901723)) (node (lf 178126521434181) (lf 2105366) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587343) (lf 108861583835156) (lf 17114587343) (lf 17114587343)) (node (lf 3211535) (lf 9076897073632771997770) (lf 3211535) (lf 3211535))) (node (node (lf 101716168335497) (lf 9298113868637915480104) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132458688581) (lf 17248993398) (lf 51132458688581) (lf 51132458688581)) (node (lf 66528037642313) (lf 1044943972181000214) (lf 66528037642313) (lf 66528037642313)) (lf 3162439)) (node (node (lf 7583703057) (lf 8855365006862502707272) (lf 7583703057) (lf 7583703057)) (node (lf 14363033811) (lf 127552476479496) (lf 14363033811) (lf 14363033811)) (node (lf 66528306159669) (lf 8560172045895129923620) (lf 66528306159669) (lf 66528306159669)) (lf 3309943)))) (node (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 1098979476296204436) (lf 9372081008709192351820) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 134704470319301) (lf 7748299120674179547148) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 9224480012531250675748) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 7527055291976643887128) (lf 1220629) (lf 1220629)) (node (lf 12684992669) (lf 1157533965281181708) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356811) (lf 135249460641806) (lf 138003676356811) (lf 138003676356811)) (node (lf 14020102025498824769596) (lf 135253084520516) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 999887088878043278) (lf 7379454321087469649950) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 126458200129735) (lf 1157516374705487908) (lf 126458200129735) (lf 126458200129735)) (node (lf 2105561) (lf 9224480003735157653524) (lf 2105561) (lf 2105561)) (lf 3490077)) (node (node (lf 12483657899) (lf 8855337970971087274030) (lf 12483657899) (lf 12483657899)) (node (lf 114912858267791) (lf 1108000964973576225) (lf 114912858267791) (lf 114912858267791)) (node (lf 8255266859) (lf 9224119719063502241818) (lf 8255266859) (lf 8255266859)) (lf 3375445))) (node (node (node (lf 1155085) (lf 6420178585559972954128) (lf 1155085) (lf 1155085)) (node (lf 135252682399910) (lf 9298239994716249522262) (lf 135252682399910) (lf 135252682399910)) (node (lf 65427317907527) (lf 7748371178268217606156) (lf 65427317907527) (lf 65427317907527)) (node (lf 1144050110474928310) (lf 9002893904764476096550) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 14295670933) (lf 7896134288639582126104) (lf 14295670933) (lf 14295670933)) (node (lf 12819226783) (lf 1157559254183215118) (lf 12819226783) (lf 12819226783)) (node (lf 8389369933) (lf 7305604288900155785236) (lf 8389369933) (lf 8389369933)) (node (lf 1056895) (lf 137453047332946) (lf 1056895) (lf 1056895))) (node (node (lf 99517413531813) (lf 7896161313535881281566) (lf 99517413531813) (lf 99517413531813)) (node (lf 128106595147973) (lf 1157559255793827878) (lf 128106595147973) (lf 128106595147973)) (node (lf 1876165) (lf 891803990382395414) (lf 1876165) (lf 1876165)) (lf 3457321)) (node (node (lf 1433647) (lf 9298276004821570879540) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 7305577260705321746440) (lf 5436448841) (lf 5436448841)) (node (lf 16175128783) (lf 9002902905366661087258) (lf 16175128783) (lf 16175128783)) (lf 3539297))) (node (node (node (lf 25840603766799) (lf 9371765723749927010320) (lf 25840603766799) (lf 25840603766799)) (node (lf 16711622809) (lf 725160912994074632) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 135249326424076) (lf 1777753) (lf 1777753)) (node (lf 9445854497302006923448) (lf 111062083518506) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 972865490711117960) (lf 7526983236581629083676) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1515697) (lf 1157540562887917588) (lf 1515697) (lf 1515697)) (node (lf 6376054863) (lf 7748380189865518874644) (lf 6376054863) (lf 6376054863)) (node (lf 3514795) (lf 7748542346939895201862) (lf 3514795) (lf 3514795))) (node (node (lf 1384489) (lf 9371783751342576058408) (lf 1384489) (lf 1384489)) (node (lf 1486237360290627659) (lf 13154656324) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 2023655) (lf 13288128534) (lf 2023655) (lf 2023655)) (lf 3375425)) (node (node (lf 12819226791) (lf 9150485882748046737466) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 7748371176069194350600) (lf 1728595) (lf 1728595)) (node (lf 1974505) (lf 9076563786369625047076) (lf 1974505) (lf 1974505)) (lf 3482023))) (node (node (node (lf 9346855575561) (lf 7379400274593406222360) (lf 9346855575561) (lf 9346855575561)) (node (lf 1126004372998013082) (lf 1157503178955145228) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564368537) (lf 7305604285601620901902) (lf 14564368537) (lf 14564368537)) (node (lf 114248065300118170422165562) (lf 9224263843047671382058) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 119859250970779) (lf 7822320292945868685340) (lf 119859250970779) (lf 119859250970779)) (node (lf 13758963909) (lf 111061479538710) (lf 13758963909) (lf 13758963909)) (node (lf 778321) (lf 134150351650836) (lf 778321) (lf 778321)) (node (lf 3375377) (lf 9076897078030818508882) (lf 3375377) (lf 3375377))) (node (node (lf 128105521160329) (lf 9298140890235679752232) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027432139) (lf 1157540566109143108) (lf 14027432139) (lf 14027432139)) (node (lf 13282196226605860044872) (lf 1126015363751493654) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3293511)) (node (node (lf 11879686289) (lf 9150539933640156676168) (lf 11879686289) (lf 11879686289)) (node (lf 64327135158341) (lf 7453367386077380771848) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528305913909) (lf 7453376408669798318116) (lf 66528305913909) (lf 66528305913909)) (lf 3449251)))) (node (node (node (node (lf 40134926082057) (lf 6420151563962208682000) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339772698647) (lf 9372026966613175435342) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206597) (lf 765688905285681164) (lf 134705007206597) (lf 134705007206597)) (node (lf 113039213253971786519593046) (lf 7748398214159633039398) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 29139004497941) (lf 7527091320773662916632) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228309039) (lf 1157560353560641548) (lf 4228309039) (lf 4228309039)) (node (lf 120410684874907) (lf 693635708220522516) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980549821) (lf 127556637229126) (lf 16980549821) (lf 16980549821))) (node (node (lf 270365) (lf 9371756724247253647390) (lf 270365) (lf 270365)) (node (lf 48933166964805) (lf 1157532867380150308) (lf 48933166964805) (lf 48933166964805)) (node (lf 9445732885817342951584) (lf 882790193923571734) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3195173)) (node (node (lf 33538124898341) (lf 7896161322331974303790) (lf 33538124898341) (lf 33538124898341)) (node (lf 14966972619) (lf 1157559260223012968) (lf 14966972619) (lf 14966972619)) (node (lf 16175112365) (lf 8560054946807259938842) (lf 16175112365) (lf 16175112365)) (lf 3539285))) (node (node (node (lf 42334217805837) (lf 9371657637358869921808) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639543) (lf 9372026973210245202010) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748167) (lf 9076545758776975998988) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950943288) (lf 8560181054193896308774) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838675991) (lf 9298113859841822457880) (lf 5838675991) (lf 5838675991)) (node (lf 1056825) (lf 747686058761961492) (lf 1056825) (lf 1056825)) (node (lf 14832853197) (lf 90169885884436) (lf 14832853197) (lf 14832853197)) (node (lf 2105599) (lf 135256305746036) (lf 2105599) (lf 2105599))) (node (node (lf 125906229502117) (lf 9372062969021915398174) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107668906183) (lf 11409825834) (lf 128107668906183) (lf 128107668906183)) (node (lf 15369543845) (lf 1098969576328445974) (lf 15369543845) (lf 15369543845)) (lf 3309867)) (node (node (lf 25841409253391) (lf 9150485880549023481910) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436416017) (lf 891787497707847688) (lf 5436416017) (lf 5436416017)) (node (lf 15503843503) (lf 91270471270436) (lf 15503843503) (lf 15503843503)) (lf 3260771))) (node (node (node (lf 1216014782356914191) (lf 8043681215233716191248) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 11585104751533025091610) (lf 725164211529007112) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 5973401625) (lf 7748542315054057996300) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979499) (lf 135251339690026) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 1269787) (lf 7600815248872875294748) (lf 1269787) (lf 1269787)) (node (lf 2105521) (lf 90170758299670) (lf 2105521) (lf 2105521)) (node (lf 8523603999) (lf 9224119715764967358484) (lf 8523603999) (lf 8523603999)) (node (lf 3211529) (lf 9076743949046417866822) (lf 3211529) (lf 3211529))) (node (node (lf 57727112241189) (lf 8855337967672552390696) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416455883) (lf 13557047370) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577781927) (lf 16375513110) (lf 16577781927) (lf 16577781927)) (lf 3522881)) (node (node (lf 3288719405) (lf 8855419042361449857082) (lf 3288719405) (lf 3288719405)) (node (lf 6107603027) (lf 7305676339897124077576) (lf 6107603027) (lf 6107603027)) (node (lf 7986913395) (lf 111061680865316) (lf 7986913395) (lf 7986913395)) (lf 3178869))) (node (node (node (lf 82209907429036952849055752) (lf 6420178589958019465240) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4094074925) (lf 141296639590412) (lf 4094074925) (lf 4094074925)) (node (lf 67626072694859) (lf 7453232281387094294542) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067032763) (lf 8560235099588448108586) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 85837127663781805736230924) (lf 9371864809538799108124) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 15369674949) (lf 141302814277654) (lf 15369674949) (lf 15369674949)) (node (lf 663585) (lf 8560172037099036901396) (lf 663585) (lf 663585)) (node (lf 3522833) (lf 9224480056511715786868) (lf 3522833) (lf 3522833))) (node (node (lf 8560118005452542083208) (lf 9372026945722454507560) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027432133) (lf 1157562556342026308) (lf 14027432133) (lf 14027432133)) (node (lf 136905372803303) (lf 1126034055449444374) (lf 136905372803303) (lf 136905372803303)) (lf 3424585)) (node (node (lf 16174686353) (lf 9298122893429356281928) (lf 16174686353) (lf 16174686353)) (node (lf 64327672045637) (lf 8560181037701221892104) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724918087124272185396) (lf 9224263839749136498724) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 3195259))))))
set_option maxRecDepth 524288 in
private def p28140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ad405480a7138a26a4259828385061a5a39bc2490486229405389a880a304bc36286c10b5616b435f851105c20b5439b8f3d11e601440854f3d9f5a1afc36189cf0d8a273436089d10d6a145c17082db09760a2434b858110160af412382490da2252c45287d101ba175401983bd13811cde35f86c3139e1b044e885170a2217b42f984271389160614484bb0c8a1a5c27fc7f302cb2034405412f8d8a1b042d585ad1f5a1afc36189cf139a274435a851105c20b54097894b048e07b40b2809709fe160432287f30fea1b44369880b0fa6175427d83c10d2e215c144804d1f5116060b280970d7e1b0c4e7851705c20b6c23480d9114913fe0b280970d821afc36189cf13a20b6c16a85ed0bea08544d4445d9e1a06320b2c6bf0d86273c097894b048e0f5c36286c10b5616b47d689d10d6a145c17082db1f5e27142c08fb508ba19142fa89a902ca13fc39a88570032229405780dc8e6b146c17082df1f6513fe36286c314b229c420c8f3d0b15059635f86c5139a07b436189cf048e3eb435a801702ca1cd439b86d30daa1f4c38485d509fe0ef41e080d51382215c01788a488bb1ad436086bf13a21b0c4e78fad07ae04bc4a582471f5e16044e286c5139a07b42d5851b0a2e13f422e84670baa271c4e087d305e61b4c2958735061e059400b83489f6b1afc36289cd03da1b0c4e782470d8216ac2d68fad0d6a146c17082df0fea1fe436986d50fa61cdc2ea81650782005c42b8fb3809a021a7d7c5f308c612cc32284050e861fca2c0c12f0d8a1b042d5836b0b5a066c7d686bf0d86273c4e889c51f5e2b6c20d8419173e2de42fa858105e13ebe36186c50a9e162a2c0c76d1ea204d2097c6c50d8216ac1b585ad03363eb436181570b021834307852b07ea105c10081370a9e04ba7d3cf69028d3e0e3928f658f521daa2c0c6bf0b021b1436085ad05b63e9c7c1412f964a2de409787278e4e3d941784fa78d7e1b0c4e786c50d823eb44e885f51ea62e7a2c0cfa70b0214aa7d3c6bf0d8a1b042d685ab1f4e3eb436189cf13a20b6c5cf85f51f073e0c4d44fa78d861b0428d85170c1a14ac17985811f4d3eb635f86c5139a1b0c4e7856f138215c44a585630a36145c16f82db1f5a3ebc0c0834f1f6315842954faf8d7e1b0c4e786c5139a15c44a5856f005a27027d6c6bf0d8a273436189cf0ade27042b8894b0ac6146c28b85371f5700b41a8470d8db21c327d4c10b11e53e9e1a386c30d820b7c16d852b0c1e158409b817a9f4b083c3074421884218327d1c2ed0ec7149c3b18fa18ffa1ee27cfc6c50d8214e42d64f9d8a2e0b8416d80d89f37155c2e14f998ab20c62795c3711e553e5e28d8517001a00041a84f9580421ca436ec7fd0db93d6636086bf0d06128458647338e663d641844f93840e04d27c8c6c50d8216aa7c7c6bf0b893c2e093828f05520b8a43fc05b00b221fa548ca9115260b8a4c9c2f3098a0e0a44cc88500ae22623acc759058524a62938f0b0315246e494805b00b2246a494c92900ae264a3abc75705853e3609b81828f671b643db47998da61fd23c9c127099a01440844743901a1e6225bc6d70f6614020d2c4b7034a0dd43a187b50f251d5e3ab88179032205a3a3c80d0e8d3e2e1618747101a1d627c4c4790cad2c7658f8b1d05c52a162108212950707d41498137150a2a0c1714f8783ea0a4c09b81b49f0b04a47bc851705c51d263fb87489f0704dc14982129f0314b42954f7f852607d41714ac185e60d4255fcabf15820b8a59fcb41167e0b8a562c6b10b892b0e5618ac505c53df61ac8f279e4e06327bdc5370a553de609480da8e57149c39581449eef156429546f18aae14aa217c7eb0de110b6217842d0a013dd635585570c6d1d4640c87509ee70b0c3ea87d70eb93dc63f588029edf14f429549518bc2149a4a6c6c50d86254c4a6856f12a13d567aa83068eef1ea43bb4f6d837e063a7b5c14502663da679b87288e831b0c28b85110bda10a420189f68d9f1b3c3a04f678e820bb47b2c6cf0ed93d8e2cc8f6186ba3c9c0c74f5f9e420c1a7aec6cf0e653d6e399830b1eb31b3c3bc46ef90021bba7abc54d0d8a1b0c2c4858b0636055c18381451eab1ddc3d487309ea7153c2c449cb8d8a1b0c2b9857513953cb679685268f171fac3c54f518d9e1c9a7a7c6c50d823d127a6cf370e713d2636286c11e911e563d487949e971b1436186c10d7e291c2fa8a489e9306a42d64f478a4e1cae39588010f753d161bc85aa9e87057c0994b0d961a3d060478aee9e7f1b0c35f82db059a08b43194f3d8a521b14361851b0a2e154c1a485929e77145c288800f002610a279cc4170c193cde3fe871c9e6b1b0c36082db05aa183c79782109e671ff43724f318d9a0d6a784cf090f153cbe36186c108361832796c7c10f1a0d72795c35b1e533c741764f278e7e1e363d4878c9e4b2c7c0af8b788d9b1e3429386cd0f813c8e1858f218ee21e2278fc35b05e23c763c38f1b8ffa1d8a78cc6c30d7e112431846c98e761b2439581449e2f08940a34f079e0e063a78ac52706163c4e3dd877190021dc2788c5271e16063a39ec7eb0e791b2e36587bd8f7a149a787c44d0c613c362938f0b8e7a3c263f587bc9e0f1cec782c8010e553c0e36286bf039a17124d9c6c50d8615d42b989b29e030b7c16d814b02f5) (ReplayFast.packedGroup 6 0xc53685170a360d2436286bf05be0b6c5398b7b170a0c8c504800f119625940c189398a5a259a465c6c50d86055c2b88485173d21be36186c114d9206636286bf103215bc4e648198d8a1afc4e38a088f570b7c16d8f8c8efb15c449c413f8022206409f471b8a0201ec36a87b08dcb1b943d5413f80061afc36188cb0d8a0fd4360851b0a2e0b8416f834913222834004808710de006c3bf852d0efa16b44b38a73027e1c6a40cc6c30d7e20642fc80ab13711b5636a86fa903300441fa80ab103129b629a860c90331b0c36086bf0a36145c3088b7b170a000c1a48a730646283238dc5f913711b9640c871a8d8f1e1c36386e5008528ce06a884901fd1fa640087e8942b1b0c360820f0a7a183a4d2c77f06522692509c5170a360d2436286c30d8214bc2428fa512cd2846100860e93d73e0c17749cf810e21b24e6c57512fd27260078182938f15c44b249c5803a29c24e0c6c10d7e1b0c52586c51492146c28b8351141e15bc00d8a70935f1b0c36086bf1496186c51d49a586462e0a4c8c6c50d86145c28d8349090a1afc50688cb1306007c3bf49878d8a1b0c24286bf148e23244bf8a090aea007c53849678d8a1b0c28d851705be0b6c0bc83490aaa16224a5c2db05aa2a1410849439f0604ca49fc6c50d8615540b9858a92730064538491f9e26149a47fc6c30d82183a0b4c5330d8a1b0c2aa81690b1522ce2938f0906b1215e17688559f0604c2426c5351f212126388880d0e091a362968f908b271b543ea44278d821b142d886c30d7e285450b86b50a2e0b8416d82d5084e013c00488ff0d1a000406e8593116626bc23482490b0217b4005821a8d1b1b0c35f8a150d8a284c2b1856f1f2e27aa2c9c6c30d7e285412186c1142e17d435a851705c20b6c213804f001223fc06e858108d222ca213c6c30d7e28543608a170d8a284c35a85170a220b8416d82d5084e001409e8139001e26bc4b380dd021617d41218571116623fc2348580884f1b0c35f8a150d82285c3628a130a36145c7c8852d0a6a14dc21389af0bea2e7c2b7857113d63eac4b344278d861afc50a86c1142e1b1450986b50a36145c16d82d5043602ac05b8003016222cc508835111fe11a412485f3084e27aa2c8c6c50d862e7c5938175090b164c294859080cb019404b868d090920fe36186bf0aae18ca3bfca6d14d60c84538468d85b60b5434682108ef7191419887f90fae1e02242c6c30d8214d430744278ade16020d8c1b10b59019602880c1084e031404b850905c20b34032877b090a046a3bdc31b012e1b1436186c10d7e0b6c16a8941127a24fc49c856f0be6028c5398b9f123e14b42c981750435121604b82db05aa121410d868d827a3e7a242c051012e0304062842700ca121411e86c30d7e1a3451980a313711a3604b86bf0d6a145c284856f16da1a342ea87d30da61dfc3fa8331065e190c20183030c2e114c5144485812e1b1435f851105c20b6c16a8a31014602844da89110436002c08544278d8a1afc28482e1059a0ef41df83b1127a21b450f80670235019628b85110852109c11e86c50d7e146c28482e105be0b342428065023624f40f7883f0d1f0214000808280cb145c28884290d8a1afc28d82e105be019449e81ef107e0034003808680cb145c288842905ca1b1436186bf13820cc43c086d50ff21a3c52381e503de2694032886e8d1f1b1435f86b505b60b54322868d1e9626d479d821a8d1b1b0435f81e503d607b40f7868d0bea21c403289a68d1b1afc16d82d50d1a019442a884d10ae2122346c6bf05b60b544c8898710ae250a242c2e50a120b84166868d090a046a346c6c50d861afc35a893d127e15bc19885d50efe1fdc3e9448580aa0f5c172823d02421b1436186c10d7e1ad428482e1059a046406f89c106621dec3bf87810db61b4c36a87a70df21f4c3fc807d0baa21b45248a471472252c033864507d61a343478a1f147e134c24249c18d8a1afc16f82db0ac627142b78575138225fa4e2c5630d8a1b0c35f82df05b6291c2b989831383004c003818293530b7c16d817b000a06024a5c055047a048436286bf0d6a1be43ad807d058621b414f8065134504fe36286c3027e04dc2c948f38d861b0429d860c90af04dc10d477d8a5e1b0c360860c8e6f1534240c30906570bbc097cf1b0edd02a628b82db1ef1014635f86c3139e1b044e882db05aa3eb402885390a5a14d45cf85f5042626a2028c6bf0d86273c36286c10a2e14442d5812f00a2118c2338469138a270445282f308461094057860e80a304bc36286c10b563eb435f86c3139e274435a85170a2214240288097015217b42f985f5138a26a421180af016a0b941bc82f3114a23cc4e0812109760a2419586d10e22202c07d869501be129c4e4848109062e2a195c6bf0d8a27341de86c3139e092409086b50a2e1424382877d0fe6034419586430876185c22789c68153014404b8fad0d7e1b0c4e786c5139a1b044e886b50a360b8416f80a911e6047c25d82890b021a5c15e82470492202c409894b114a1b4436b87d10e2e175407f83bd078200dc4e088570066021a054c051012e1b1436085ab0b5a3eb435f86c3139e273435a87370c8a1fcc3fa87fb0da21b4c36b880b0fa61c2c05488a50242035400b873510ae3cf60f783c10ba902a636086bf13a2)) (q (ReplayFast.packedGroup 6 0x19c4d686c50d7e146c28b85110a120b8416d82cd01be046449e80e3147e129c25488c901b21d3c4dc8419153a2dec5c7838306e2109a03cc0670d821afc3628a49051212ec3618a470d6a145c288850905c20b6c16685f308c601e406f8119127a038c51f84ab094e196c1eb8693101e1b4c3cd8243080901e635f86c30d8a291c3608a490be60a2425d811f0d6a145c17082db090e232406c80970c5d019e36086bf0d8a292414484bb0d86291c28b82e105b6069406f8079002e019c5188487119204fc06c448788c6047c12480a10813035442480fa827f000c03c406780f2069436286bf00ce28fc24f80df0d82292414484bb023e1ad428b8511000e109421180970bda18ba03cc6c50d7e069406f813f00f228c209fc6bf0d861b1452382df059a0b5416d8f8511920924234851b05c226b4043886d0d82292414484bb023e1ad428b85f301422a1407d86d10e261c143f986d301aa19143cd801b0ac6102450482e506a101e635f86c505be0b3416a82db015e3e14464851b05c226b4043886d034a019c51f849f00f2282400d809114dd02de28b8509089e11342ae831480f31b0c360851b0a2e144417c8351084a108c05b852f0c1d019e36286bf00f2134451c85170a12134c50f82cd05c2135449e811b073a11341eb86c1149212ec0d280df06a613dc02a806710da01a44d181e30dee1b6c3d384870cb611f41f880f901ea144416a8271032a0d9c2d381a906f23cd409f84288def02bc36086bf0d8a292414484bb023e0b7c16d82d5059a1bdc387807d01f6005c0678f85119101e623e81a501f203d423e8711034a037c07c86c50d7e1b04524850905c20b54166827106d21e4403c80f302360e7409fc003027d01e64d686c50d7e145c17082db01b229ec03c88c88f231b1435f851705c20b6c16a809701b2232404f89b50422085429e8f488e2311f427fc6c10d7e1a0a03cc6bf0d861b14523824908d21b0452482890976047c4d686b50a360b8416f80fb0e221b4438287ad01aa140400b8079139d069636086bf0d8a292414484bb023e1ad428b82e105b6069427f88c90daf036404b874f0c5f03ec38b86d710261a5a27fc0af0d7e1b14166850905c2046405d893c89531afc36282cd0a1202bc1708119127a1b0452486c3148e1ad428b851108d2092406180c1147201441f5844f0952185c317865b0a5613fc2f685f5084626d429f894a89ff0a2425d869309fe19021bac3eb08490a0e36286bf0022001c17b82fd141228c45368b36834b023c057c6c10d7e1b14524828909761b0c52386b505b60b540d286d1101602bc1418697136a17b42f9821b016e28c2121c0970142036446440af800a069436887110d821afc3628a490976047c4d686c3148e146c17082df010e21b45428a31170a17b42fa89b506ea259401c898d026e090c5048987015e2cda121c9ad0d7e1b1428d82df05c2021c43686c1149212ec08f81a50da21c445c285ed06ea259401d8427150a28c428b824315810dd636286bf150a28c428d82df05c226b4043886d0f221c443608a490976145c288809714fe10a417282f3084e00ec1dd8374970b1b1435f81a50da2202c3608a49051212ec35a869694ff1afc36282e105b6145c04b80dd1192027c4da851b05be26b4043886d1412261c53f81370072263259bc6bf0d8a146c16f82e1135a021c436851705b6037452c801b11912a1635f86c510161b04524828909761b0c52386b50be61a5a536c6c50d7e145c17082db012e02845364a7f8d7e1b1428d82df05c226b4043886d0d82292414484bb023e145c16d80ff14a2025c00d8a6d81ba2322121c6bf0d8a146c16f82e1135a021c43681a50da21c443608a49051212ec08f824305e6109c01d8f4101f9090e29986bf0d8a146c16f82e1135a021c43681a50da2202c3608a4909761b0c52386b50a2e0d242a9858b14fe00e44c68137050626d20d2c6c10d7e1b145248289023e26b43618a470d6a146c28b851105c20b7c38287f3048626d453688c908d2092406980d1002e025c0508087146221b400c801b12fe282459b812d026e263401c81a506a22a1421441a583d20b9417984270776069259bc6b505be0b6c16a821b03062a162f685630c89090e35f86c30d8a291c3828243119229b67ce82df05b60b5416680031f09090e121811f08d2027c0684a33824228ca50ac6c30d823ce24fdc7f70e0d273610888fe935b26b436286bf0d8229243618a4705be0b6c16a800b0012000410889b50bea2db447f852f1f2e060c4c3442188422e123adc75b0585272659b8b2702ba29ca4e3c5310b11271638387f70df102d651880b5136926e629a8f2e8f3b1b5c3ce474f8d821afc3628a490d86291c2f985f5146202bc4da46d98db21d3a4d6c2df05b60b5416680011f0926967bc88c8827f1b14361851b0a2e00441a4813f0a5a3d4a210ca7306462dea09fc5170a3600441a48421027e1b0c35f877f141a27ec4d28b9f0bea02dc4d649a58022145c35f851b06921dfc3618a0d05be0b6c4e48818932315cc4e24965851203fa141c5f50505232e121864488431b0c360853508421b0c35f851b0a2e0d24509877f119628323bfc9a50efe2dcc1928b789197284c16f82db119628540c148cb8a2e146c1a48a1310322daa09fc6c30d820fd4008813f0be6) (ReplayFast.packedGroup 6 0x1b0435f86c31496145c28882db05aa086c214810f937617dc51a40d98d821afc507801700520b8428482cd0236250406c88cd08022e7c55a810f15fd100635f86c101b2233450780170d8a1b0c24281750972000c36086bf0d86292c124802900ca1ad428b851105b60b5410d89bb080212a456e82e50146029225cc6bf0d8203644668509059a0b8408d8941141e005c014859115c2043c55344018d821afc28482cd05c2046c4a08207157a2a84087c10f08010366170851705b6000c06c4401823a1b0435f86c31496119c032856f077a00a435a85170a22142412480c31476114c30b86430fea1fe43fd87f70fae1ed43d787810e16140419880d508020b94213c097014b10a451a40458d7e1b142e4402b8fb21ed437e4029814a01142b185ed0d821afc3618a4b00ca1b1435a802b141e12142338029004a23344388249084d00ae36086bf008a158c2f686c31496019435a802b004e2334438824908d2109e32287f50fee034e3e98f3c814b034c28d8517014a0d2417c88f2814b0b6c213853505aa029400589cc890f1b0c35f85510c61034e36086bf0d860b8416d84270a2e037446680450a6a1b1428482cd0b1215442a98555045e274422980b6808b109c36086bf0d86292c03282e10a2e144416d82d501a6042c24380dd119a12e4507856f14e2006c022887089730b8421382d50a22034c7cb810a890f0b54213851105c2034c000810a82cf21c43be898481a71afc36084871376109c3618a4b00ca0b8428d851705be0b6c069816701ba0d444668a0f0ade29c400f89850276060a0b3c6bf0d821b0c525806502ce10e62b78571141e00b44c2416788721b0435f8427090e26ec16d82d51352059c10844398d821afc3618a4b0bda10e412484690d6a19143fa87f70fa6034c5bc80650a36145c4c281ed000202941a38b83141e0c742ea44398d821afc21382e10a2e0b6c25c40d38d7e1b0421385ed0d86292c03286b505c2145c16d82e501a6283c21c80170952092425cc0d9119910e603286c10d7e1b0c525856f05c2146c28b82df05b6037453888cd003621c4006808681a71afc36089130a36145c069834f001a0292069c6c10d7e1b0c52580d3085b091c124898500662332069c339002e04fc21385ed0d821afc3618a4b00ca1ad428b850909ee2334234842d0ae22614018887103de0f042c086410c2e112c51d80d3142e0bcc51a80a115ae134c56840d3823e12e401d807f0dfe1bec3b087d70f6e1c24280843901a5160603283c103de1b0435f86c3149611a408f87f50ff61fdc3da86f90e1601fc06a803b0142285c1798a34885b1b0435f86c3149613dc46684690672005c09f811f084e17b403286b50a2e142456d8b930c8a02843fa87fb146a1fdc3da82f30f5e1c2c50b80d3077212e4216844d147513de19c8017027e047c29a85ed0d821afc3618a4b00ca1ad4017803310e226140f783c10ae22e4c5c184d30c7e1fd430687f705e61be450b803b00fd134e36086bf0a2e142430b8431089628ea254c3bd0ade119c3bd44878a6a1b0c3608a10884f109c075446393a218d405b44278d821afc004884d10de02940568003119a1cd443880110006284c4e044098a5e0d7e2a8852a86271ed4187c7d90ba50a0e03286c10d7e146c28b82df05b6060c1a78985029b264450740a5814a03aa09fc53b142902de36086bf135e053451d40a58a6a2c3428d8511027e21340528003002202dc1c142158f6a1c5a05bc21506d2127c14180b7061e14aa141c51b0a2e090e18c83130aa60d4210ac50905c20b341ce835f023603ca0d2c6c50d86085209fc535034a04fa10ac5530b15069609e88fe829b0314580413f8a6a0b6c16a89cc81d71b1436085350b5902d603286c30d7e27a42b88956816314ec29540af84ba0632054c6c50d7e01e62ac85c280cb1b1435f851105c20b544d680651222042c00180af135a02a403c8a9c815326b435f86c500ca244416a851105c2042c052c6c30d8202c4059861080f301e435f86c50a360b7c17089ad010e21b4057851105aa019448881090216145c5398077156e02a4464801b141200441c18349073a0da4075806c80f31afc362851b05be0b844d6808710da02bc28b82db109a29cc03c897f0032269203cc6bf0d8a21340578079014a2822057c2d5135a144417086bf0d8a0194488810b0d8229243618a470be617d405a40a58d7e1b1428d82df05c226b4043886d0a220b540328911021629cc00d80a5119101e635f86c50a360b844d682d50a220194488810b0a2e004403c835080cf1b1436085b080cb26b436086bf0d8a29243618a470a360b8416f82db05aa0b3403280871f0a21b44648067084e00ec528801b003228244bf884d153a17d44da85b10f5601e62c28f9080cf146c4d680670a220a0c1c1406580ce02bc36086bf0d8a292414484bb135a1b0c52386b50a36145c288850905b60b3400b8079146204fc0d288c908d2092412182150bda102421389930706282420b80650d2e160440588190da21fcc3208617089e08d451c814d086a10ec18b8b8088130dac42682158d821afc3628a4909760a2400b8079146204fc0d288c90d86291c23482490486025c04f89b505b60b5410a4243823e10220d2c13f0d821afc3628a49051212ec08f86b50a2e0b8416d86d6827f))) (q (q (ReplayFast.packedGroup 6 0x442022c11f050a00e407f4033840e33ba014c41b07e1006e35f86c1005223347ce8003003500a600d80330006006c056802915ba00142004033815a00a436086bf05c2145c28882d5012e10a4054810b0089006e35f86c10a360b7c17080a9010e21c409180ad0d86292c35a851705b6036c466824908d227042b180d30fee1fd438386450066283c00d8a6b01aa025c05240338d7e1b0417082db0a2e036c46680d30fee1c1c28d82df0152021c43880ad13821b0c52584690492048c36283490aa600cc4c2858b003214cc18780d480671afc360851b05be0b84054808710e202b416d851701b623344e083490aa600cc3618a4b0d6a11a4124856301a61fdc3fa86430c2e1914033810f05be0b6c1668179039608c40aa410f80521b0435f86c3149604ec79d810e81a71afc360851b05be0b84054808710e202b44e0856300ca1ad4069406780ce02a60568001001600240b34067815a00a436086bf05be0b540338005000606d4200898f164e2a740d08b5080cf1b0436282df05aa02a403381b501bb14e42d540a98a3602b40198511070603741ce80a881bb1afc360851b05be0b840438871015a1b0c362851706920a0c50785391ea61dfa056c0290d821afc3618a4b05c2146c28b851105be0b6c16a8007001a004c008810b010e086c06e891310e226ec466809f15ba29642fb801b015a28d206cc54d0e66051a056c2f9141d02160e58198808b28d4050891280671b0435f86c31496019416f82db01b204dc0198045010a2ad42b78571141e261419c8182810b1b143618553066e271a022c03301b200a436086bf0d86292c170851b05be08d40a68421008a21c4042801706860cba022c04507ea04dc0198aa7156200a455b84010d821afc0018009015a02cc52a8a77119a244c00d80190072091e42a82ee808b00a40198ab7026e100411a80d90d821afc3618a4b05c2142416f82db059a28d42fb89bb07de046c5528941000602ac52a88cd003600640608a0f130a274418681790296011211ac033156200a455b86c10d7e145c2888331156502de0da83830b6100ce06c82e10a2e0b6c21380330686036c36086bf119a1afc360851b05be0b8406c842700660d0c04288710a120b6c166811b1282015c02c89a714420c3451d8487018602dc52e89d1003208d40a5898482cf00a436086bf05c2145c28882db05aa086c06e8401085226ec466824715b900ce213813701b200a436086bf0d86292c03285170a220b7c16d82d502ce086c21689bb0ae226140c1833900662b3421488cd048f028c51a4167884e04dc06c86c10d7e1b0c525806505c2142416f82db059a059c2b88985030600c40198871119a046c4a0805700b2269c5108f01061a118a0b3c097084e1b0435f82e10a2e0b6c0b388cd0006036a0b3c6c10d7e1b0c525846901b2059c00b8339048e0c4a0b3c1370d821afc3618a4b00ca0b8428d82df05b602140c1816686271b0435f86c31496092452680650d6a29c406a84a906261c2a213c42700ca1b0435f86c31496283c2b7832f14e204dc001842d80522e7c59286c10d7e0b6c16a84b8865f019436086bf141e0ef43618a4b08ce0364181856f065e1e0c3da87fb026e00a436286b505b60b542a985890a6210b410d8401119626ea216c6c301b2154c36086bf062e019450783bd1496119c181856f065e1e043eb87090f061ed43ec87fb00520b8428b850905b60b3404b811b128204742168449000629cc06d8a75119a18f406a442d8d821afc3618a4b00ca1ad428b8509089e185c32182bd0ba5109e36086bf141e0b8428d851705be0b6c00b808510e2006c06d88cc88432adc55a863b15710cc621183f714690bce29c8f48826f003c36086bf05c2146c16f813710e200140424137800a04da0a6c55d1e3104de00586bf0d820b8416d851701ba233409680d90052019428882d5021610b448980a1013e28d44dd84290a7e0cc401c803b131e285c09b82f3130a06940a6433185ca1b0435f86c31496019416d82cd14a20cc400c8a0f130a0bcc541806681b31afc360851b05be0b8406c808510e21084008800f0507145c28d83490d8a1b0c14189390909108621086bf0d82146c16f82e101b2021443885170a220b6c16a80dd02162334489842700260c3c216ca7b14b201dc550442180120364210433188d20f040f781230ade006c03f83310dfe1d843c244278d7e1b0417082db0a2e037446680290a3614441a48429141e28d400d80a114b1108601486c10d7e146c28b800d00160d242008421141d036636086bf0d86292c032843901b10c3e01486c10d7e0b8428882db05aa025c085821b1226027c4dd40d98d821afc3618a4b01b210b406c84a909a60d1412386bf0d82109c4388123002e0c3c3da84fb0faa1f5c3fc870b0d86292c35a84f7130a00cc0ba88cd08d203543228097080113ee03286b50ba513de0ab86c50d86153c296858a861f03642698345048e12a403286b5061d109e01380d8848f005c01486c10d7e1b0c525806505c2146c28b851105be13f427d83c1077221c450b8083006200bc026804b006e2614466898f1226091c1428a330142109a269c51b0a2e0364003834689732b6c10d8207137512a603286c10d7e07b40f78985006221c2052c0290d821afc28b851105ca100c05244018052) (ReplayFast.packedGroup 6 0x270623e83f08827104c1f849bf8636055c42b4237801a3142119c237058e08ca4dec47d06d61e024ddc7bd0a4e1e2c7b2835b137311f41f883f505e126d625083f0935f10541f847bf86361efa3fac73f0e7a3d943c687bd05da0d642a087f4935b023c6c64985885626124d3c54f0a55269623684528927122c249851e934715242a18e3e9327001c5dd49918916263e20883f0931b3cdc4a34987882e0fba4c2c47d07e50f7e3de85270f163d941ef4983812234624bfcf1b05d912a6293838d095125e60488d5482db05b40a849678a5e14aa4b2c6730e7d255e0488d5692a30bb402086ed8dda1db24a6c6cf0315252e19983149293154c19b8314928f057409849138aa6244a4a2c1bf044a05224a0c54b029124fe23e835c90170e14405493d837e052249cc08d1829244e19b83169223247c18448ff8a9e14c429548f382060052466c7bd037e1cf40c548cb82ba1caa1efc2f107be0d6a464c1bf03151f163e286a891330c94184487f843a21c60ab815290db18ec2ff4855871a3c8c1ac411382aa05440898849849a08c240dc26504d60b8a40cc07700812036100861290171a8c2e547bf8f7e0c52402c091177d200e0b18130900302446ae47fd82ae04c23fdc1d902a11fe60db876a8fef05540a981b702ae1fb23fac31b070a0c523f6c18b0fd73d3409847e1836e17342e347df9e520d623eec5410f0e1e3c79b87db8d9e04c43ebc18b0fab055c0db81508fa718ec3e7c3130fd2188a3e3c5591edd1f1625b881a8f87024469947c1812234fa3dfc38506b11eee08080f48f731a8c30f43398b9611f419c47b7812234f23dac38d06151ece2e885930f251c762a3871c8e83025c3a047a990fe22623d1c2831ead19be243866e8be7121c2f945858a9a1612087c465021d034e35e80d281531ae40544761823e2592128c2511efd191635d864481fb047c07e40fb823e03ea353c6b70d4d1aa635b86a88c831aec320407f824601fa03dc12300f5173e35e85ce81ab048406a40d18242034234bc6b90d2d1a4635c86908d2b1ae434a45d18d7a1742381c7610e051c663b087188f071ed43d147558f6a1e0a376c7550dd91b8e3aa86e28dd71ea437546e18f521b823d0c7f70f411e6e3fb879a8f4f20343d34095901a02523a9c80d0ea51ec63e787e08dd31fac37447af90021f1a36fc8010dbd1eb63fe87de8f571ff43e245eb8fba17aa3d3c7db0bd5149e3e085268a031edc28047938f6214023aec7af0a011c063d6850085871d7416140958e020252381c703012902ce36282830d7e170a03ec12300f9013e02780b28f2315340a447858d863e22043c12b010d02060958080820f049c08340838256020a084c1270211046e092811a8233049408c47818b320d6a06bc12901ad196636186588caf1b0c32b46558d861952329c6c30ca5045e09281168d671afc35946a18d821a8214bc2970f251df62438b468ef7156c781476b8b9a0e142e3475f858614043d9875e8e9f0244694473585861d843af47338ab20ea418c471d82be051a38bc7171d8617a475a47178bce179475b471187ea0bba387c16905061b14361858b127e259a385c3070e131dc438f45d38ba604c237fc7b90a4d1b36366835d08fa1bfc1f94707835a065a37fc42b1e291bf6012806a8df73c841ae46f98396055237bc3210deb0cac18346f386420bba372c12f05d91b6e13686d78d821afc342448785063c0c24386d385063cfa2fac6c10d7e17d2368c2830d861afc28b85091e1d1b2e19086b587ee0bba243c2831e06121c59644b986420ba2243cb0d0a361afc14186c50b8614242e281d3075a06dc1c28f0316b2145c2848487085a12e4198469385061b0c35f86330c62087421583308d1f1d5437a46738f521bca198c54d066119c621d830a8cdf2d1c5a7832116850b86170851b05be1a3a335c26d0d0919a631d86228ccf05840a34643893e0da231fc6c10d7e1274341448788a6121a31ec7cf0fd918be3e788048c0f1f0c4a845f38be62d4a2fac4a30d0517ce5a68431168d0a0e2ad82828bab04d42e9c5271f421c72141c5590505169e36186bf00ca290c2b889788b231b143608065147a198c4ef45859eaa05222c0cf050ec914fe3b182f089f719e436588028507155c2a78282897312e429f8b86897313ec25c4283859a0b6c11789a9050610b42138b6a8a7f2e0421a8af489f710c421d8afa885b10b459644f7869a2daa269c34d0d8a1b0c17c8663129a278c2ba89d485f31b1436186c105f112e65cd8433160112a63bb830a869b1b0c35f806510320d342b98a0c890f127c1f944678f520c843b582ec88c719a4338801a88731efc29344278d8a1b0c21389cb137a15c44df442d96de089457744278d8a1b0c4a389490ade2512210cf47028d100633186611ec10d3636186bf1032260a1a5c19b0b590ce61c2835c86633d6c0a4413f974a2e6c09f8b7c865f1f0c29343138f76149a187c42b06150be6522897d0aea281a141c51b0a2e0d1c003834e846b19cc335801a843719bc333801a83cb0dac1ad41678b323df209dc32105d904de2938f13060d04462ad81da821f047c050824501a9042e303852a816702cc14b80ac81ff0d2c28a834c81b70f2c25f851e81a707942e840ad824e042a054c2890d29029623684e9078a147a033c5010dca)) (q (ReplayFast.packedGroup 6 0xb54166856b16a6037431d874100122b0a2b5c59503ca17842f689fb0d8a1b0c36086bf05b60b54179856b0c76282c50685270cc63d944eb81910b62084c1b589ab0bf20ba22b5c6c50d82149c7b282ed06d60dc42d881ad153d086e2a1854716a61dec59c401b8bea07942f0801b05061b1436081850b2e0c541c2821b141e150c5be80dd03622ca42b58acd033616c41b587de8ad71b14361856b0ace28120d8c6c50d8214e40d840dd826e1b14360851b0a220e0c06e80b6843717d40f2813716ea2e4431d874115aa002400780b683cb006c2b18137165a2e3c5d285950bca150c10d866516a20cbc3de86ff1ea21e2c78d85f30c7e2dec29b81e51f2118fe36286c105da0dac3c98b470b6117ce09b8b8f13f61b14360847d0c7e11fc0c88b950b6216b41b5853707e217cc5bd486f8a6a14aa31fc2350d821afc31f46d18d821afc4e98a030cc62802332cb2705e62d4231fc9db0cc2276200dc01b0beb14dc580413f8bca17a409f444b8a8615145c3421b8b2e149c197878d0d9e086a00dc137090e112c00d85e50a8617d45a58b4316a2165429a86c30d822b7430645f58b2e04dc4fd81b70dfe149c1978f1b0f1a1b3c10d8b75171e2ac436286c10b6221bc1b585f387ea0ba210dc59713f606dc36286c10316063c0cd823503ca16c200dc487026e27ec0db8b91170e2d4c2ca854508c6283c10d801b1ec1118e14186c50d7e118a225c487026e0a0c36286bf0bc2112c5c88b8716a616542a28a0f08c70e142e1444b8bc227ec0db86c30d821afc2a1863b1416283432f8663065e1b3c0c78487026e0a0c16f82db05aa0b345a18741158629cc00480b6826f2e142438a8314fe17d409b844b0cde165c332444b970a121c16a82cd0bea09c409b85170a3629fc54183470d821afc225846313b6197c4ec444b970a121c2fa8b70826f04dc5b88b37170a18fc2f9844a8beb0b5416685f48be7177c2f186d11735112e2888a7f0a2e2cdc2f6863f08462e14541813712522a4c28d8347090e27ec0db86c10d7e1424342825b0da2112c788866f169a17cc1fb89f0925324a45c18ba30a9218fc3688ba09253121c16a82cd0a8a2e242fac6d70bea09ba09bcb85150604dc5b5854516b104de59b85e114fe2e1454189fb036e1b1436081370a7216ac2d6836b03362a1209bcb370bc22a4c53f8b85150627ec0db86c50d8204dc2d8836b06fa24a437f8f1b05da2a4454b81a1150924a63378fa2826f2cdc2f0865b14fe2e1454184870bda27ec16f82d5036a2a741c289290efa19bc09b4929833606dc4944a9394fe2e145418487166e27ec0db86c50d822dcc5a18b790a8a2a4c2d8819b06ce2c446318b7f0bc224a2588c4871686165c5888b7e95272e7453f8b1f170a2a0c2438b43166e27ec0db836b06fa2a4c0d08d1916ee2dfa68ccb79090e2d0c5b985450bc2165c542461f8c76187a631ca7f16ef13fc588c4a3093a2c440498b76982f145c288800308520fba5cec28314e52e1614186c50d7e0e6c2e14b818eee0c1a5a3c19b02612cde5b68b2d8a6a2c06141852a95ff0dac1764afd93f61b1436086bf0b62064434246698bbe19a24e8c7951eca0fdc57e89d105dd2bf62f183f707d12bee0d6819495eb2e9c2ef85e3175205345ce47eb8fd60632566c1310e4a2b343904aef83162a9e0cd8aa682731b14360851b0a2e14441c180b7027216c2570c1650e012b761fa8ad18ec60bba312cad10c492b5e4e8857c941f149c3c6832f0d9e1b1436088b306ba0dac11a8a0f0b612b4631e8438959b1e3439e835d046a0632562c26d033106965c983f7173d04e609c8005034a0d42560c54314692af67d3813095730c4c3d7857c956f3d7c1ac413796aa2d442f0813695671b8c3bc4ab18336062a553c36b0b6119b636286c10b5616b41b5819b0cda062a552c18f04b61a12336c6c10d7e1cfc3c6878108fa1a0a332cb8916fe0c845d1401b8cca19b400d40b78d8a1b0428d851105be0b5405b4a9785be0b6c16a82cd164a2c741908b2095230b7c16d82d5059a2a6c54b832115212a861908856953b0df41b24a85890e1ef4293873d1eca062c5a1866f05d92a0e53f848705061b1436186c10a36145c16f82d50a5a16242d685ab0b160d241be81750369174e0d085d294ff14dc7a74a7b86421b9253bc12f060d1b96372830694e714e42954a718a8a04da532ca7314e2057c5324a7382ba058c59a49fb85061b147c74793973e058c53980b30f260e6c5c747938f26000454e41a58a5a06923c9c36b06e22dec29b8f90857b048c3c9875d0daa27ec03e82bd01a929d631d857894df0c6c2c64a6d88620c2a535cd350112334252ecaff15fa0b8a52cc1650eb103a6074804294ab10ac528c3f507dd29362158a4b87ea0fb2524c4a107e5291e0478d3494870a4c0f882e2947f156418a4a3d982e100c6314a3983ae2b1251ac63b0af917f631d85fc9463066c4944a21811a33ba50fc08d19d9285e1fb8cda942b18f43974a1399160c8c5d64a118b9a15ea507c19b031928261c6835893d310c418447578eae1aa24f1c78b06b5277e0468cd293ab023466749d1863610ac18b494d929a1e3a4e7c42b0c4925061128940939b33040448d2a93970fc41f7843f0925271e1ca894a890b16ec2424655849e19524e0c9c106b90cee1ca833b0629) (ReplayFast.packedGroup 6 0xdac2d8819b1f260d2a032c4f7070202cc1c285fb13f606dc22581850272166400d82830d8a1b0c36086bf0a8615a42b2856d00ca25ec522814b080218cc5d441a596f20694178417581660e140ba444b8b321b0435f844a89ef0e042cc89fb01660e140db82830d821afc295853509ee112c57a44f78bc22db2243c6c10d7e19743358af488c7057c0a242f785ee22ca225c6830d0a11f412d8f60885b2d0c1948a6685f30c6c36186c105f215cc2b7898087030bd400d8487070214dc3bf800101b90e0624382f5003627ec0db86c50d820b7c16a80b31f2216b41c2836b033601443378381002606d217ac01b06360a0c36286c30a5a16220d8c2070265006e2fa801a82d304dc5c6835906ae165423e84ff174502d60d08f928037118c09b801b02d22e3405a8b4f06921d9c39082f516f21b1436186c101ba06c459282ed05de0dac1fa85b1033604d410084270c2218fa213c4030697002456d43498b3227ec0db86c50d821cf43c5818b154e0d6217bc5df0bc62e840a68b9285eb006c05a8169169e04dc5c689fb036e146c2848b8308c60bd429a8b9f01660eb40ec8b350d2615345d085df0bf50bd600d80b502d22d3c09b8b8d02eb16644fd81b70d8a1b042d682f70b5505a64fd81b705061b1436186c10a36145c296858b0b12055c0b4870f069205d40598f910b5a0e141b5819b05ea215c58b87a316410bd63878b730f462cc20b4c68d06d602d409c81690a5a1b1414186c30b16055c09b86c1069616b40cd842705ea215c2cc8b22884f2dd42cc8b4286971a341b586c30d8a0a0c296858b13f602d409c814b02d21b042138b43163e0d2c3fb44278d861b14141852d0b1604e40b481570d820d2c4fd81b705ea3d9c0c542f590ae2c6205ac1370d8a1b0428d8511016a14b417a85ac816b108c00d80b5173d108e09b86c50d82146c288853501d60bd62d581ad070502d600d8b79046a0bb478d822f016a2e8410985df0dfd08d609b8b8d0d8a1b041b583710b6206b454d422f826e2e342ca8ba3027f3d6409f42139742152c3bd8b34816b17b400d8b79026e2e3424386c10d7e145c288814d03ca2e4c0d2813f08462e8c23f8a2d145627cc33182f513b9006e00d80b505061afc361863305b60b343bd822c83cb121c0a685110a12129436d84a6816b0b5416680b504e21b0435f868308fa096c09b89fb036e0b7c16d82d5059a2d842b88b3e816b006c36b8b71016a04dc4fd86c30d7e144428480b303ca04e40a6814b094a2da431a8b6108fe0c3436841e58166006c36b8b71016a158c09b89fb0a3614241d681d9135102d636b813713f6146c2888509016a12940a680b3075a0764369401b93f61b0435f856b0be6006c0f2821301d61a140c88b4084271b0400d85f307ae10b409f82db05e60b541098afd0ac61b0c16f82cd0ef605ec1178007046a0bf421384f716de18645058961135627dc2fc89c8885b15ac2f9801b03ca0f5c2b186c30a36145c2888b5316a218ec05985f508462d0c1fb89f7068e0c34512843515d107961eb813713f606dc36086bf0b32169c225842d016614dc29a83850d0a1a0c12d847d031e079439f45a78b3227ec0db86610b4e2e9429a866c8b4f178c2d346618bce169a00dc56b003627ec0db86c50d822ea42a180b3070a19845d3853501d616ac0cd836b0e822d54028c59900a11d060cd89fb036e0bcc3bd8b2b1676057c09886659ed20512330c0b3070a17cc00d8ba90bce150c2b589fb036e18ec2fd8b5505e61dec5958b3b02be15f40a286219eba1f322fdc9fb036e1b143608599065e22cc3678aee8be7006c5b88f5916d1169e4fd81b70d821afc2cc87bd0e7a2a922b8c4631ec515ae09b8b60827f04dc28d85110a122bf427f8383094e00b61368706803700b400d85970a6e10b4172813f13f606dc36286c1146216b2216c13713f606dc14186c50d821afc2a185c31f222e442d6838505ef0dac0cd8051929a0d6200dc02d00a2006a05ac56b016901462b1818500a10796141878d06ba2e3c5ba89d1171504e64fd82830d8a1afc16f82cd03b60ea42e140518a2e146c1a381371f2e04e2016c01b0cb6158c09b851b0a2e144428481e5090e0bd4383823506a20e0c0168051109a15ac2528c17061a02ca028c28305b60b3402842358a6e0bdc7c840b5816a08d42d342f5826e27ec36286c10a36145c28881910b6216b417a835100020e0a028c23100a2054c216456b8d8a1b0c360856b046a19844f289e70ae225522b5c6c10b2215ac2b889770cc6253a2b5c6c30d82290433189e0827f178409f41e58436006c5a981e516a2179429a8f9106d61afc14186c50b860e1409b8b4b0b2a22ca0f2c5e5026e2d2c2ca89fb05061b1435f851b0a1218ec0f285c3070a15ac0ec83ad061a04dc5a585950f7a10e43c587b106ba11f4330847f0bf6292c5a6456b870a0b7c16681db0752149c5c0877c83cb18ec4fd82830d8a1afc16f82cd0872149c189863d0eee1ebc310857d043a055c2e1838503ca076c1d483070ef907961418152803717d40f285e1026e27ec36286c30d821afc00d821b0ad62dd45c88b4b0c76282c50686630cbe275c29381911eca2bfc2d8456b8036086c2fa81e50bc2158c2ca856b16862df4179863b06261ebc2be877b1e4a2cc22b5c01b043617d40f282df05b6)))) (q (q (q (ReplayFast.packedGroup 6 0x684098486596c60244575486386422442261c4c30211107e0fb8086883b107420f82e290bf0de41b3485383a6066206dcf9901b628fa3ccc317078a0c62389c32b060919961b383c306d1191634c86868ae31ebc38f42438a0a141c121442d878610b41f9857107e1182629082ed06aa0c1a302c4ff09c60d9a2c7c31b128511a63558f9a86eb156c0e685c684930574332894681fb3da409840e38646057442b409f8f02166479340998a3204ac09281270a2604a44698a8d001600240008099105e208441c88770142027c42d885308521814304860b0bda218c432824908d20a2425d858f06ea03cc42f80e301fa2c3c52f8b030e2624a43cc81630c89163e0958125107204a44108127105e0b6416982dd059621740618adf14b62bc4494815702c6057452e858f15c521de5468009157602640958125107204a405d8820813302640bcca8d00122b2204cca8d0132002c0048129024e21dc04d82d905a604a4108889a818302245784099951a0004469809914d2033c578409981322a34005800101820064092812711aa02ec52d40c1929e0b64092812705ba24a446a88dd02f223a40a588ef01822bb2474c127024a2354095806b11d2015c52980cf1545253e53080cf15bd253678d8f3705de028c0994943825604a40ab8019006a293a494c0a1013e0bd21bac5190a260dd2469c00d002229e40448a7c90ff150c2018875865218ec17787a30af9213619180d8907f0d0c18a481b8a5a269a3fdc37112a111564e2807c88a3115428284508fc70db41b7875c88e711cc23583168f473d943e547938ab61fea3bfc55f0a551df61d183648ef716ec0d481948eab06a429c85ae8c430ae4157819885630ac4310474189de0ad43594715855e1aca06dc4e101b51c3e1b882ec8db706dc0ca46d786520bb2369c07700411b462ad81d902a91b165f786c39d3e0c8c74946c18dc61db235fc32305d91aa62b081548d27033c011468d8b4e15f2338c4e309d20fca31fc1cb0ab6021631f80848cdf12741f9466d83320a340ca466b839a0652331c17302a1036e23680da8cc30734562462b8ac218aa32ec24f10de1962315c1510c56066231fc1510c570654154824d0c5518d6156811a8c5b1ddc2fa462b83ea0a3413b462388060bba2c7c5550b1d188615481988c2304ac09285fb839601aa2fcc98d0e5117d62a483088be7132c35045cf8a8a0c842bd83070b4f1ddc3e545918ac20c522b8c46b0adf13a4171456d8aae1aac318456b893a0d9a077c2ad09ce03bc08c45699e0a1dc4184861b028d147e31586548a3711bc32b406188d6018228bc54f12cd144614e82390eb107ae0f585d08a1313ac15a862d0d6513fe1bc836489ef07fc04344d382c215f43108146892712741f84487839a2bea227c5d70a9e112c15c85c28897153c2eb85c6885b12fc26283f0884f175c2d7442382e208a40a9401b8036290a200c01b13950e0600d849286af006c40d40db8036036a052c01b0149094600d8250869b006c78542e38036147a13bc01b05c509d612e8cb2843309d41628276842f086416782168697069c0ca4349803606540a88155034e0934171432d86d60be61c2836485ef3d943f142f592860bba179c385060d0b8626f82a70ebd0b7e46980c310e90b6e25080f285ab09b40cb42cd8daa1c52141c5430f5e1fa42be887f0c4508d60b08144845f1794197421b84ba063a06cc43b044a0362109c54d028907962a48670834b179429341758a8e1caa0b4c78d0e4905361b888b2827f3d9417741398a8a0c1a09bc32114e103ae0ae80d881bb127c1b340b7831e259403140b3871a2ada055c41907dd019615386a880c30fac227401b826e2d8400d806100ca02dc2fa80dd000210b2030c2831ef6018417982df05b602dc00d81370a36144416a82cd070602ac58e83290002298a055c06106d602aa030c01b016e0bcc17a82df05b61dec0bd82f906360d3403089fb0d8a1b0c36085b115fa06443a084d30cc615cc2b789528157108c075806101660e14459859502720534055813f16fd0536211813f174d02ae1c080b307520b8405541398ef602dc03080b3070a27ec0db87290f0e0d5c23e84ff08c62cea055c01b016e0bcc17a82df05b61dec0bd82f906360b541668f371e360bc420185f90266057c53289b3157e02ac01a40eb803602dc17982f505be0b6c3bd817b05f20c6c1a68381090e2c3205bc06100ca0e04059838505ea2d3c07580b7084608bc17b8b9e81d702cc17a8065169e1dec59a82f3164a01841c289fb036e14dc7c8836b02d21e247828145000e2992030c065070202cc1d4838506060bd400d813713f606dc36286c10a4204e40ba8b4f156a0bcc3bd821303ca0d645928b35029a13fc3c4878717262e8c3778f371e3611fc03083bf01d6173c3ec8755034a0b9429b832d0b5a066c4a341a585ea108c0d240eb85e60bd416f82db02f62c944fd86c50b2225d40c88a6501d6001c0d2417580ca006c36286c305be0b6c16a82cd043615a42b2856d12f605d41798b3e82eb0bd44fd8f01107d04e603282f5003627ec14186c50d861afc1b58f910a7214dc05b821b0ad215942b686331e0225ea05bc2f5169e08d45bc406581660e1417a81370d8a1b040c283490e421d9c0ba85390a6e14d405b806516f22c945cf842705e2) (ReplayFast.packedGroup 6 0x29ee2a28a7a8f671af43d94a938a6a2d524a2c54b1289162e2ef858a8ccf151c33341d58abe0752057c597015d298e2af8a9293b3156c531421b8b2e086a0f7c52d03dd18fe2a989d88c23184431f4b6f839a156c0a840318ac200c2146c5351f6109be146826e96db1a643414b6b8b0224a25b4c32902c61b4a5b0cb61198600145db4b61801e000c5ea4abd82be2af2042c61101090c362aa830c96b3380c2cc8dd48b671a642d945898bae16225aac699035a16ca5a9c5ab0b6a1a0a5a8c1a90d3216b2537c54d0ee23c141838a6f04252d3e1908aa393ae1ddc7b28aa2969b1a2c0cd85b2959b0c841958acc83ab08ac0ea815496970e8c225413f864204fc4ebc7250e62275a5a3cb471db2166473b4b478b2e16547374b439a92165c6b94b419eba275a2e0c5c1158910d621a89fa84c306ac130819680630ea439981d900620c5423687ad06a12cfe2cc85951aa52cee2eb858c94df055c5374b39835a0df42d74adf95be26a62eb89a8966f1a6430a4b3588fa1912598ce010b2a3832596cb2d1cf216547424b2d8b2e16647754b2b898216aa594cc2f0b2a30c204fc3710342027a550c2011542184a247c37b091e0d9a593ccdf0b2a3352592c19b036e03f2406c639101918ae0e6862a9647191c30947838f061d32590c5e51d792c7e72f85e51cc12c7664c85e1192926a61d481d913512c6630a860d0a37094c28d4aff86362bfa58bce0b0bca3832588cde70bca37a2587ceb50bbe3aca586cc970bca3262581ce310bca38ba580cdaf15fb17946d84af5844a33e23cfc5df1d591c6629a8e5c874f1c643cf4397874e0e5c1714af18e4a1efe7b2878d0f7e0bb2577c4a312212bae7a887fc953f128c1b349d782be2a7a2e0c5c10946275a574c5351d412b8e2f48ea4861b0c344ec4adf875207643c98031152f2a5c0374031875207643c9806f00620c5256ec1b7070a018a56dc0ef00e52b5629a8cf68cb314b4754424f849e196237dc2ad02311aee1c686fb0f6915e635e86bb0af12b362a2832108652ac62a28ab095871bac3924575880615d2187c385061d2afe0af887681fb057c07e846295632ac437f4ab587f22ad255dc3f907ee306a386c70d10292ad61fb8ce8954b15145524ab19e3604ea553c4a306d129de1918a7685f30dac17c8306954b0c843bc876d15470c1c196813a954318e42be4a9f8262278c2314a9b82aa09340a84a9783f6060a549c22902a9021629481cb010a1be253bca770d7d060e0a88155049a060a548cde302c236fa542c15f03612a0e0e58afa93a3058c4e84a7f86460c1a42bc32902c6215a53ec3f7048d29e62f18de494eb0c8c3114a719ea206c244cc545113129a623880d694cf15342a28dc694cb0c8c37a443388660c22531c1cd02a92986281850d0899297e18d83850b210c3628f817302a2054c264830c94a70c6c21584f6949f293c2a585471939293e6408543190517fe015857a85ef0bdc2ff4a458ec624a2214c46b085105c60b8814e8def151437b4a4385260a2c0cb42e1823a0b82520c59510c528e60e282768c6714a4319467f81da19fa51ac2a904ed21260aa884902a10b461548a34858b0b1416882cf0462060c0a94a318a5228c251ac2ab0d5119fe14781068adf19fc2b74a31887e11cc1f7456f85221a8215ac3690cca15ba0ebc52903ae055415a85ca8a1f143c28a8428945b1aac34142b78a52170c2cd868282370adc08d47ad872a17644d444858f5a3252186c30d090928ae21f833f09ed28963b682f0942b073433645b18b7616c23d6c20718d515d679b8f1b0f5a04cc17785750bfd21c60468c6a8c671aac319439b90e204ca06dc39b06d2036c1b24a0f86460bba506c4bd098a0d9a505c15f13f528162a5815f1469280e2cc835c94030bbc78e835c93f7152c1128147142a19a24eec9dd06cd27de190898093e71b8c3e649e98642279e177812f05ad2796191873693c7066c36d49e1893a15ac4eec42d06d1197632e847507dd276e25e82e293b30d0c18b49d784da1a224e9c15f0642274609989cb8bee15f24e4c3db05dd27162a2832115a126ce4f1876685eb057c19082f49357024463842838bbe0a0a170c6b705c11f7629087dc8f67048c3d948638a8a218a4d4c5590b8d144613c851089a7151c26945698a9215a2315c62b0d5117f62ef85fc90db150c53a461f8bbe21b22c5c5430c3d07be2a7858a805707bc01549658a92259246ac55710dd18161bc860488c7151c23146698a8619a216bc54913d105fe2a888d482fb05fc16b817c8c7f18fc368406189c20182211c5510845268e2ad8a38931b16641ac49818a9a0c224bdc54b13450cee2ac833a815312ec054476189761d8241fc5610631147e2a9883e89ef158418b44c988de147a1eac3d509ed013e264804e92ef0c844bac5690af924a619482ee8b17175c2c5402b878201ec015892892cb10ec184474389821a820edc1f103b50d1e2ae83468e0b1d0c3824961878224a234bc4bb0d2d255637f87ad0c010a0e31d828292a71aac34449518bae153c2e2494f88920fca4a1c3a306d1044616e82cb022124a60f785d08f6707bc1e087b292230df41b348ef882e0fc2474c2cd00fd235629786470b11234e23f8f308f43057c550469582ca1a52032c4df00c91d763ae87a10879226e2a6814690ef)) (q (ReplayFast.packedGroup 6 0x2a244bc5870f0913762da852a876b04741da805909ba019a026c3cf0099224e14582ab024d220e1b88a7a90f317a446948518bd211fc796483f839a06642ad89d9055209422e1c5d70b85090e19d8a2b025211141d28242907b15242f3891f05ad0f261e48a349077022c65f48378a9e14b459d46798cf2063c35181b70b950f1623c83c5025120d627585c290572a440ae81631c55208e5f3832117d1207e3618be717d20c845f746c38d8618ce19283291d1918ae0af8bee872b0e54094402b837e00aa2fdc9eb026916ce6508091198914761038c148a3333d41038eb88a271f0c714450b98b20974615407f803a01fa263c561107e1e642718128894b0c8c1c68a00885b15145be416f82d605bc093441d97e2081c5da4401834220621cbc54d1eb6084a1c0c3c507a211a21abc16110e900ee01d8a0c869300ec26342b580760ad217ec03b13b90b8e01d8b74849700ec12542dd807618aa16cc03b072d0b4e01d89e081b700ec06d42cb8076107213bc03b0859094601d8348803700ec00d422d807610020edc03b0701052e01d8356814b00ec052412b80760942094c03b05c5049e01d8276824b023c69340f1807614a418c84e30f320fbc51889da809b013420f40e18a8614fa05dc49507e5014e5618818807703c401d8011159101462248a48807f14a435586330296171201dc03b106e076c16e403b80761464576403b8a26147401d803d80120e0a01dcb5701c200ec54f8367093a207c576403b970e00ec01e822d150100f601d80e10256049c01e805100a62a3201ec125024e00f201dc0e1024a049c01d8837007b0b6c252403b95da014401d803d017600fa01ec37116b900ee01e803a807f049c0948879025604a44498039104500f60958125024e00f446b8039107500f60958125024e00fc01e882a84e314d42d9422d80122e0a01dc12b024a049c48c88cf007620d20c8c38d170105e61b8878081e3022457640e1906e038416e81db16b903860708aed011205e2070c83701e203845ab82d90256049409382cb02520dc4116827104620bf443c8883104600e4449819105a6015c44b42fd95da02ec095812506e208b42fd835301c22bb428581270a3a20ec46b80391232064448e82d305fa0eb405f84a5089224c2169c12b024a17ec556427196ae0dc4138422d85b20b2c116827195da04940948271124602ec44f427195da049409480c7017a220a078c2d3059609c4092812701e220de5848aec83b7127c0ed48318e4a251a40fc091011e2c523e8c55d10dd1ea679b81b08eeb057434acf95028d163e0ae813289a71dd431e866885fb015c02d892e83b7049409380f282cf0bf41f840e782ba0512060c5430fa5014602880e70abe0302073c05116fe039a088c55b14e5039e07381110181039e16582d9046201442ad8154813316640c5406d8c76134a028c05102560494035806d0b7e0302028c05101322bdc0078a5680a3026452e82cb03b6142c28e83ad0d2a014455640e1824a049c0784051833604ac092812900a20e3459981bf01c220dc40f80bb15e503862cc88c90e7e1e340df838d024a049c02c88d101c20d6c01d800b1529038623e8125024e039c0798b1280a316640cd8125024e0384418858f02ce014412d81bf01ca1f422c7c831025204943d4819b0016112c01d8a87152a2a6446481bf0e761dc478281390b1e084a418c125024e23ac02b88d881c3066c0958125024e214441e8831037e03840058a8706e2004c59740e1824a049c0b3825b01c21f460788b048d2b2974285851d075a0b2c0ed809916922d145548695168a0e340958129104a049441e80bb15c91a563e8838d0a16049409382cb00ae23640058a89007624bc2d485a3126a17242e3869512651f461c6800b0256214409388eb0a160b2c544803b133216a42d1899d0b92171c4cd8695851212ec2ab89610d661f4432d869494bb026452dc55914e5295e0448ad28a33022456442dd96ca024457640c194e6026616982dd036a003440d82dd05a606d40048001018200dc28c851d06a2026452e832914ae022452d4a5d95b20b6416982dd0596022452e4acf837e03f2060c2dd05a606d400480c1159d12962858125024e144c07980f104da1292393cf9308061c9a5c3c08f15d91b96191854d0dc92c260478b08970b06fc1094b839592022c5844b7f825604940ec806a96fb0c842404a3986e23c7a32ac4790ca911de27083f088e311c423b83ee946b07ec04344c788d6131c171474b8786132e1c184cb0b59173e29485aa820f0f341c1404b8096041a1dcc22d0462157c0a8423f82be151c1908a7b0b9e0c1c37a83b90ede1de479b87ab1eba04cc2be8147028a09fc11f85f7013a08243a580d38b26034a50bc161064a0362125c24b146928360e88a38856b283415a44f3897e12aa267c4cf1c6a38dc1fd8cd0899f133c50b8cd6899f100c1fc8e4a823313cc08c4109899e0422083c4cd0211029e0538106929b1b740ae894d00452dee23c865296f31854306847904a6195a2c4c52d0b112dde29685d70b5e16ac14c84c70d410ad623582b496eb12f423584e105c52dce1b8835a8ceb11fc2ca867496e315141844b55864218224f1c15d128e278c0a245c18b822a9a1cec39d154d2af62a38abc81d70c8c07548758a8621d256fc55915bd) (ReplayFast.packedGroup 6 0xbc21583ef16260a2c29a86990c1a16b42bf827104a6196c02282af04d60ab446a85b716da195c25f8505094e0df426182a9007a356a022cb13051614d434c860d0b5a094c23b403d88ae11e401e80cd018a221444088730072222a01ec2df007a13640618705113a228445186b70762227a01ec9251242249c01cc4d707621ae444f402f84e214d434c85ad079a18345898253005e00f425f803902521394342828b008a15fc3788656807314d434c85ad162600e414584dd0d0900e658985350d3218342d6802f007a094c01c80459ede084201cc5350d321834237847908f6115c13884bf0b5a2c4c12985ed0cb62df4342867f0072049c2db824b11260ab40228a27145226244cf89f11176241450c89c3126e0a240ef84bb0095011626f8065008a242c48688f910fa239c476890111e2236c14381df00970ec411e82e0808b047c05088ab118a230c45b86b70d222324409403983ba07f40f981ff008a137c02589ff1316230c4b988691216091400f8039050a0284519404b8d721a444078811102a1e6c36a8405009621f447388e311da048414382450e6a0a94486404b814222ac44a8827112200e41df807e808b289c4198a29131225b44cf88bb120a1ae41438245054a2964054403d84a62db432282af051611da017c5350d3216b43068b1304a6083401e8457005e2db432282af024e177432b86270a5500be01e84f909ea115c589820d012e09c429a86990b5a0f3430682530bda196c25f812909ca139c270802f144e24dc51486910a5620242bf88170cae185c153402f879a115c25f8129092e1384273849b152a13f427c82530bda196c2308465005e1a44407881110261e6c36a8215080e0b941c180370ec20114053804b112a222445b882700b207a403d404591f214ac44b8587068d00be12989ff1316230c44b834f014e00bc00b890b008a21a201ecb751626083c106809704e214d434c85ad079a183412985ed0cb62dec25f81290c9a11ec237801107de14ac5be8685007a129c1be855b0bb616e4261817b024e0a6c15681e100ca137e25a84b312150196032840483c3267c4438a27126e28a44b688bb1312078414384df048a1d5a032c7970f3a205c40986911276019451d403d897e128c01e4b7d8a6a1a642da85ac96f72c4c10685350d3216b4306825316da1914157847696eb141429a86990b5a183458982530a5615fc46a86568c5b18b40d2441595e6125409443ed891a10541f6422b86462602114c22b0452049a17cc3210a8a0be25b2c08b1a352d760e98195009a01ba5abc54b1e2d2d2653a8f8303612d162b081509677002400582109673024c6154b3798a22cce0488c20914b30540458c2a911b30540448c208ad715ac24e836b06d20e1453d4705914a033444640d181460904202870501a1221e08e8121110d20ce091811f10652cbe6ae808f1b552c961038d5e88ef176c093417b83fa05ea228c46f08a611dc2284b1592ca1ddc0d2475b8d6e0a943ad47578d6e1d5a12bc47b04ae195a538cdc11b8e0c846e146a799e633dc1fb8cec854f0a9c353444d8a0e145422644eb89d62db23f2c2070c3e057c53887e48c470c843114b138a6a2cda584c54702be2802582c56d11aa1bc42648f74834b15240d245c38a9e170a57bc3f70e6d19761908964899314b429484c90cb917d6177812f0be92bce1f983f115db1114572c411025101160f480448903148c240432b86420cac4fb4ae181162f12358c6b10d092b662948612869f0d7c295855d069d2b4e112842095930c845b8411b8642266c4fb406989e201a408d41678a76105c0b3830094970c8c304830506ba10ac23e8a4b05dd18d627686348ddb1bb417848518b2a21421cac3a507292b0e2ca838d10a112ae27084aa95730c8416b4ab3955a3be42f28ef6955b17a42f38efe9553399c0488d46953302440468c9e8ea7024c045808f195514462ae84e388920a3e1f983ef06321e6427184bd08e604a2084c2790a221d4c12f40ed851e03b4084424b8516092a54ac4e3078604a2475c5df11d511562ab845495230e341834a8d95f62ce42dd8a9c95130fc41f78489088204a2543c5430bbe18ec55c4a8183420262469c8d30289054e2b08152810307ec040470b864a1c2c4014a5d85aa2c9456246c98d923db252bc3710fbd28d648f8138941b2acc0114a019f4e04ca4f5c36b11ad278621580f081eb03cc31a80f493bb0c844ce49db933a149a366c38d0d9915c61948163026615c42be49cf8a8e3b8a4cec7771eca0c244cdc42b14a20bba136c38d14f5013e4da84a105aa09b402780f4933309b44294935954e2a7c1c2836b14f524ce3bb8f65060e0cb619682ec85f30c4c558877105f124c609d82ed06522ff215ac49f056a0fca497ca550cd1248e24689ae923b1124078c0f107e5106620c89b491af0c8446b813a9233106c4da48eb8a92149a474c39106c9236629383250eee2dc215ac49f0569235e0978b7091a7016c01042b5856a0fc2468c5cb06321a8c4e7411985760462126c1fd049a049a022c045007223a222ac6ab0b8909ce3018b7a843309cc10c82ab03290d6e15c86b285830a4409342bf8f2a1e341f4852506b50af615e82bf0582035622a80d484ab095409348cf88360fba34bc2890d2d232626d83b1096d227e08f84bb15c2))) (q (q (ReplayFast.packedGroup 6 0x18ec230857c896717942ca832e8937058c43a449782be151c0df872a88a306dc4a043fb842a1c2444c40bd817a2cda161c3f713cd02f629a8c550586315c6108c4d07f60b0c21d854907060c8431d85f5133a0fd43f783ef07e219a42708451017a114c238846d115d11ee2a28163064a1a3444c42c387f6109c29a82c3070631546268c210a8a0c8417787651e361dc4564842b07e611cc62c844d03ee310a239c4a108e5111e05f802285870fd423d83ef088e10ac29a838318aa313462c88d705860dac62788e9151111ee4da8477984211ce0478c2a88c31f2c3e48f650c7a24bc17744579826022460e434b8696049a213c38318760fec29a854702be31546268321084e1c7c3b281330d960bbc62885f70d1a046a226c5e10b2e1bfa213c5471e0a05140db87af0ee214a41908407860e1dac2bd43fb8a6e312a161c5e1148109062a3832902c61cac19783130a4e1b8c7a88f5d0f5e3d940108023128e199c2bd86d703d20eec120827f01a60a7c161420f847e083a1e9c15f044a28021e6c5970b2a31121e0c5090e820c621dfc59705590ef64c388ef076b10ac23e86ba876330f42a58c66856f2c14355846908820adc2ec81da87430c8c35a43838a5a314a1a7c5290e4a1cfc43b83478faa2a02170c52905c21efc0ab873f02a20cd60db8a8085c71c9439889e285c3166429482df86e22bc443b42c18a9a29fa155c2ab05810b2622582bd070a0a8215ec52d084d0aee1be877c8573250c3be83a310a6074c0778195009a01c20b7c16f02a10ab62a58f4712790aa619486d2854f167c0ca42a58cca0d9c1bd812885470e8409442a186d6263214dc335087e0c5a14bc39f02510a562f185e91d810a4e0aa8a9b03060b24118428b95ba0c52144c5970b323b22143cf5116810a1612d847d12a509ce10c819684df1224094426b8ab221ba129c63b15ae19a2125c32502c215243d78974848b12f423984c6846b0c8425c8a5516e108560b181328183177c060407f8bda01fa068c46501a1083e2a2870a841b165443c41ff8c66208a0fcc535099107de50a883e83e717a433a41f18bc62ab20f6c58304e5077629b8f44838315644e341b58a9e16220d3c3a9147d05ee260856e82cb1554331413d8bbe19a430f85430c7621b42fe858b0afa0ef425982a108c20c2c37f84db0cbe1f12095c6470a5e183414a8b22824307041a5411f864a0584506889882333e54109410f889a0b8a084c5991c8d03562a382348187023c69940a9811e31c2053c46d07a604a2050c4e91069020e7b985d080ff1a9c1fd84031d21019e75080331bb9019634e868480bb1a64307405b87462a9a02ccb25194d00e662a851d186900d63848130805f0a74084401f83b60fca00cc5350032007c2db852a803f2c4c017801903f214d434c860d04a60a4c0938039055e2db41348065006a15fc46a86570a361434282801f027a084201ac019162600bc0fc85350d3218341298293024e00e415780350b9500e634c86b0806b0ae41558684803f0a4c10783ef036a2a74253401990361a6429a85ab162600bc149860d04a617b432d81650cae095c28d8b790a2a115c0bd807f034e01641be866f154e0a5c02e8019007204ac3108f8680330a5c0ab80350032019c090801f0186020c06a80a109ae0ec4053805b10d5028648180a91439016e09084d7014e243c4d084b50142016c15e40d5921228dc054c10f0e1a02a2041c867120e28bc5118a1b077e1ae404140c3803e15cc5f7406782ae00d40ee83bf00ce21ec45e88bf117622d435e808389ae227a033c3bf0246019c46388c1023e22e2033c01d0ae6302c0498bca80330a5c00c81dd115222c445588ad114e048c0f8405d83ee020c09382bb00e50066090829703e6046400c89f510b627c44f689f9132a24ac35e84bb00b9006625a80a1003221844fe8a0713de265c49686b900bb0a8c06183b480331af400c884f10b220e41d982a300ba217409084d70186019a00cc1ed048a006448d83c101a907ce41788fb11ea23e447e88f703e30f0408fc4d7023d00e60ff80391082258c4ae895f12b612ec0f84039807207cc1df86b90d2e227c408859312c225c426b8968807321144218039108d07fe46f88dd105a238447188e509ae0ec409180a683e725bc4b9896b12fa12d40f8c4d70f650776413881d104a208401c882880b32c4c01782930a6a1a64306825300b22cec06641a782f616f4437417b962614d434c860d04a600bc2d581650cae1a140ee817b0592069c137417b962614d434c860d04a600bc2d581650a36195c28685050d0a2db40ee817b0526049c13481b500b2083c066866f03c307840478a991b5107863a98d1c83bb2db434c8685162600bc14985350c1a094c251814b00b206bc066417b86fa0fbc25341658d3214d4589802f052618341298165024e1ab4342889308a9059601781f108a9047e22c80a78d7212cc05340cd8a1a14541c140a78e020594348407f8572006a03dc4cd01e9019634c81f902961ac4093404b8bae16b201ec08b1a3d00be29a86990c1a00f45b68b130d0a0a2c017825316760164048804a80b300440098210809709c425f85350d3216b41e68383094601160498d1c807b14d45be852a805f14d42958699005e2df4342402f8a6a1a6430685ad0afe00bc3788256805f) (ReplayFast.packedGroup 6 0x206c6d3802f01321a6a32ecda50cba347234dc86f0cea0e6c37f8d830d5a36ac6d684b90d1d0e6e2a485431b6900be40d876b1b4e00bc04cc5991b3100be122842b1b06366411881b7005e150c6d5402f90de19d432d832f1e223d443678099033a0b4410e802f07350b466d580c11b5908c62958245088a28c435482930f5a2a6c19e81db04621a6c168402f96162c1c017478186d60af2168c2d10d0d1dae06b8d8a8adb15b41f7476382721bd43b0c77307ea1e2c4e047578a761bc2187cf050ee21aac44d8213043a06dc7ba830f0b9502ae21580aa8ea7046c65947438a6e1bc21ecc3d907dd1ad679b858e81af3dec06b4693800e2f1a08dc0891a39035e2b7811b1b45033e06780d7111d1a466d685e11b61138e0ae83230d250fa6191894c82373e046d4811b07d2369c43784e31b62165434885e11b591a4635a8da506261bfc3b88f1b0d211d061c2823e8e730f8417746b58a9a151c6da411b8ade046c6d4413b864204ec53d8765070a1ebc50884688237046c6d143978d562c1415b842b08820e141cb859b036e115208dc3e91f02360c35a852b0d562c1422082b70b3611540db8dab0236118a2cdc59b078e076c341411b8e621ddc7b2811b1b491ad61f4860388922c122b6c6030ad9059e6ca86b51b2614ec0b34735800e2f0a35acda71b2a36442a18d9709663d440b181b1002232c20b3cda71b2e16540b386b5130d1a362a5832f1ea236ac6d68a85196513ce65b81b11b6d059e20b8167130e0c0427084f28957105c4c388ef078612aa1f4cf7b0d190cce199898685cf16542a48431034a1e5441e83e905ce0832391cbc300021ab4614470d833620dc57f82bc8e1716546d84705870a053236ac4030a7d1b4e2a583130d7b1ebc2a58dab1b4a057c4bb46b786e204ea35ac42b063618b2358c5950b323682136c37104d91ab61b889ba8d2f0c842304631863618c2329c1570ca50b6616c83168d1b36bc3468d8b0ade1a5a352c36b06e22a4c61546979b463e046c1886f1b52152c6d28dab02be0c844ce87cb158236b2348c11b1b5519561b586548d1b15bc6d785831b1621bc6c1868d1b591a3e5e3800118551a366d58da902be14ac68e89e113f519fe0ab88368cbf055c32f46758bbe36b2332c15d0841198e1fa80188cbf0c6c41b4657865e1bfc5688f510f560fd455081328cab066c15e4653906e19540f7413d82661c7c3918f370ee21ebc3f487b10279169e21883251132169c560447b886211ea326c6b50f462b02325c323058518de3b18a748c6711ec40683fa823f033c08f43338892111421f853b082e0f0c19981288bdf2dac33345819252160406a43158bde15f216cc2d9062915462a88f808c630e14313c1b50b8618e43dc43e388560f8a28ec48b08250cf60948395067a28fa23ac3850a390f8e1fa842c87bb260c6c243d98aae1aac2b68475049d0ba629283dd13020f641f189b305d10f763b787731e361e2c17483dd0f01187e79b844c8c1f2bd465342d9887e0b62108c2110c2513c62a68f5b1135045e27881168c1b31bc6a4838d1a9517f60df8c708bef36642eec08f1a8917466d7808f1ac116f60478d588b6f38a40498d8a84eb09742db82748b7315bc6d445b7840e36b22cfcdb1011633ea2c9cdb10b13023c6b144718ab621ba1c9c33d0251035e23880d6849f18c4127863686c32a2424883f085330d8414bc391052d029629d8417130e029418041dd8a6e077442f82990b5d0a8e1c982a2879f16bc2d5829985321d0a043c489131d01261b28367072209ba012c1fb079e01240128086898311ac57243c38a762c6426088ee86670ccc18083c31295161e2a989668b07154c7c043a7874e03ea2bfc417003115de2018954848b15841f7824507e50cfe2a98799067e0c5a2b9c55f129e112412283ee8ae31cc406a417582c205d22b7c0911a39158e0478d5a8a3b03543f084e687a7151c1e9451b8b021b5a261cf05098509be248826e86f70dec1bb81288a2b3a64729825d1b4501e63f487af0a8618ec2c585770d46173403c44f99672314227ac0911ccd0116048804489d3394c64581bf1c45139e0b085470af5137e5f684dd81222eea26dcd3309b3023c6c544d39aba024475844cd8126260a19fc33f025113261b5877c898f192c0bb81ee898706fc06a44bf83423d443ed44bd866e069a25dc321126511ce0d08371003a2a021ddca8714a6030200ec73f0e721bac7b28f3700820bb400e813084ab07d412a41cf8bbe2aca0e1cec5011a33f200dc1c3039e006c449819687630ec42a18547187d0e0e29485c50b8e13bc35942059e8e1e42101c0610a5229cc61a41e980c230d205ec2250876134c4fb4061817a018448e8b3680c314dc29a8383151e2a2c62a8c4b18ae150c31d8b3318a230840308bab0652058c25c8571093611842be87e7040a080c1fa83ff07fa088c3e587cd07e20fbc3708f651ea211cc21580210dae200c62c858b077607a410bc6a50ebd018629a853718aa312c030840300063052030cc57070614d462a80bd0a6e2ccc62880f1085611142b18a310ca6177c31d8543189604b40018217182a081c2ba89b10fce1bfc030850f0692162c4db86a30cbe1a0c62c428b8b3203041978313043a031c34782830d520c6c14544b98f563cdc2a1832902c6274443a44618a86)) (q (ReplayFast.packedGroup 6 0x1746478ea914ba395c1628c4f0f8b356400487b9811233c23d9c15d13251eb65f387a3800633b239dc871192119561c685d70a9e14b40df859914de1cec3c4818b0caa26323cdc9ab19211e663bb88ea8f2f3a9c3cac0911ab11e2e0468cf08e6b10ac5288a0e8c0710ec505432794aa27da02bc0570151045e783846280af1cd406f805b02860f74193860302ba1e2c40d817d00220e342a6830301fe1b0c4ad8a910ede1de436e8f5d0042051402b8117122d1e2e02d85bc8c07206c5f58bef006a00445f34327811e0f7439a84ab1036162c1868327002235746aa866d1abe1e2c3018d608f170ca40ae8ac1050e1f32193c5590a56023c6ae85dd00120c9a3b5c599031d1d8672f8b571a891d4e2ef8e948e6b000c1ee403582be0e342a68321047e00d45484723872e1bc2388c37114491c3672d8d5d128a3aea1e3c2311eee28c4078844506790eb61e383ac8e17179c2f18ebe8df3055c38646c18a6e0c02346c5310601189e2ae8f7a84ab20dc12a81b48ae32da436086d680b70b4c02d44f38c7a189a13bc08f1a5103e60b0811880b7016c07c8de080b709dc02d857084ef0b4c13b84f301f22bbc6d4427781f215c42e08a9f09462a9c13b8e59070a356c2088c91037e036c74e85511d6a10ec11283308ae313cc07c82d31b5103e607c8aef0d1912ee25d85708da7036c6ce46bd81b6369207cc0f90e9d16962d28a2c81f303e402d868c8d630234354c091194d1a960488d4881f303e459945f986f22a7a2b7c1a102ba17e45c240f989e603e42e0856e81f3024435286930d1a31c41628d5d0aa22a7c1b58aa7070a128c0d0854d1ac229b43b78f33073e010c07c80f48d4b036c4ab469381223512346c4f30add19d6191893289e3089421d84f08cbb1ddc17145ff80062fba015c02b004116ee0db806e8b3b0c6c09c458b811e2eea2b1c54d02ba29fc19188d28a5f15345a744f385a612aa275c3f506550c3e2ab830e8957024c2b1448b8a96273a23dc5e71d4510467588c5119220b1472c43dd8116023c6534327858a080a186c08f1aad0bee5ab8d6c85a30bec2088298858b068456740a186f61674050415383a6065202ec167005e01742ab815280bb00bc2dd858d1b4e00bc168816707ba13ac181815f0a8236a42ab8daf0bfe368c34984310a520fec23d85a7040218e402e8dac81c30dc4070416782ce155c0174167805e0b142c581670ab636542f28d9682cf369c01782c50b16059c2ca855b1b2d059e186858b0686360c16282d1005e15046d386ff1e6e0c9c2458011095614bc279865d0ab6059a32ec0110a821bfc79b8007176206c45e6452f8b16360c1a1802f02c61972193c3270a5d162e6d78da7058a1c2c0178da705a20b141a18d83061a162c0088b010d19162e6d18b010ce90d0e168858b06851a36255868c8b17369c16282d11b0e00bc2ab855b0ab236f46dd85e51b22165436942c5805e16ec09ec02f0aae16340178d830ab2162c5858b071b5e368c6d28011196604f4162469b850e0cba2c5c02f1b4e0b442c58d830b1a156434d82211b5e369435e83210eca1a94176469b9b06156433ac5410bfd19b620d80188bff057c6d78da50d7a0c8438f876506260bb40988355047d16361688daa8b170b440178da71b0616341a184eb0b1617fc2af8d8a8bff16341a185ff1b32162c2a0839b1b4619762ad87348b1736642ab858b0bff08842f682c51b4513ae275802e86870d0c6d9458d8b1a16ee2ad8d8a8b1b13ac6cc8dab0aae0c84181858b044236bc35e87650e2200622c5c5990a82057c1cd85d30d1d14be2ad85591b1d13ae2ac8da4827b081c0af87e514aa04f2245c55b1b190e6e2cc85270eee1bfc3d586dd02c60c9401085d3152217fa1a1c0111972022469043278a82149c4e2877707ea0fbc21588990ab61c8a0edc1db025213ac00f430d8ab200ba11ac37104690b462a7802e858b15fc6d642b186460b044a6876e82a7054c6d442ab8bbe1ab204cc323013109b60e680070525098e3708777064a058c2238898805f00bc008875284a30aac02542238a6e3dda110c6751b5d072e3c78b72838f072c37c866d056209420b6c1c702d905be131816e82e705cc0b2830d0686147c29785bb0b19054e2f38dae805f15bc0178da881331bd43b08306810b1e2c49f402f805e368c3b58da71b063e0404c80851b4e15cc4378dab1b4a0c846cc877f0a4626742918dad062a0d3c34740999f02369c3b58099010b1dfc2b9808481333e046d3876b02a6026410cc5451b5502660a980990a4e27746d541538ae63692017cda91b5e368c6d3876b103600bc0a98219044216546de8db9090e1844594826d18f108861cd8da71b562bf429387771b4a0c845588a9106e231d45418c2a84332bf41cd8da70d62149c3bb865d1b5507a60db829282a7369c40d802f1b56150c0a9870b1b4e1dac57e852b0d5a07a40d6870700020b1410c42178fd20874065822304421fdc141858b033e0674193821682a7369c3b5802f1036360c6d5854315fa1ac41978db11ea20914356842b08e23ddc6cc820305a208740a986a902ae06dc0998f11001209d2017c02f1b5d0c560b187250f960c5410a4231891626ba017c81b0ed6369c0178da30a5608c4042cdab1b4a021463a838d090e29ec1b8820284630734118402f9b46) (ReplayFast.packedGroup 6 0x10645da466d800e1e8a31ac13b0bdf02ac01a881b00b63a4c044805919e90c9e09d80ab00c200d4063815f1012394c1938bdb04c61c942bf8e5d002206c46704327806a02ac404813b056f001c729413b8156018409d81a1056e2afc3848326856f04ec0d08061006a206c02d8ea906e2038c11acbef0112000c67a413b815601842a6803500b6031c0af88090642395c06c83710276397a063c0ab006a206c02d82351cb502ae12080351036031c758406d856e1bc2030c66d015600d437d880f00da00240308f7680db01b40448c15001a33b2036c0890c6a2ed428883290c1e33e42f7806d07ea006467b480f8df600d4626880d8012203202cc41900b120360448cee8df71bec33680ab02be00d402d81a1011e022455e805d044a2034028860f1d5a10642ac82df1d2d203637d866d00b6203474d46fb8df619b4055803500b620240448ce100b2292402889190856397c5058e5c9013016c11a46fb8cda00d402d82351ca919b605580350482031e02d8ea705563964063841198a20fee004808919e5031e2cc815f157e06843928abd01fa1fac3c68225036e096c0638eb48557016c52e8058815700d4120881b00b63ac474f8ea9015633d40048c5307f6396c2cc808f00ba014420c89191d763a4c75c854b05550fee02d881b04823ac401a8235809e0162055c08900690166047805c806b00d440d805b10123574055805d094229244da842b07ea01640018419177627946aa40598656355400388ef177601641fd40ab9036357402d8809006a02ac6a2823518420c3e00483dc846b35642cc815f0a9a2afc20885d30e3e0c3c3368d610bbe357a055c81b1aba202401a854d046a30840008bbb022e0b8c6aa877701560f7211ac81b1aba016c6ac8809006a0a1c1ee87790eda000c11a8bbb1aaa02ae05588988d4f092c5f5432782be0c8419382468823022c55f87251eca3cdc38f815f0a9a33c435b8599061e33b437f8cf90afe104201ac6a7103600d44048d571aba057c0d3873307520c6c22484451ac21bec6a28599150e09ac6af46fb809e074c42986fb00e520362cc881b1d3e151c0af8abf0342174c39287210fd61e3439e825b150206dc0638ea30bbe3a84406857f1d19203659a8178901309046ad47e7989a00045f447e1811633d235acc5300022fba213cc57084e1bc2322c20915962b1c7c5424181221914120854d0fc21a9c35a8d45000e2eec1cd85e30bce357c3ab8d608fc3355435a815f0d4e09042a683211a8a166441e8739061e358239cc7650e720c4a35ac81b1ab9198e3318eaa84830904322c81b1aba016c52e818e88f7074c562818e8483090423d86271aad11ee120881b00b635146ac8599001a357461088091ac1090604686a7048211ec40d8ca91a8e16640048d671846057c2a385d30bc623546b4447b84821a9c40d8e931ca633b474b815f0a8e166400485e70ba6312a120c6a70482329c6a2881b1aae00242ae8d5d02be0ec616f8c2084831a9c40d81430fc21ad46a2859908f600245458c57151e0ec41208c5288f716640ae837110ee11ec32287250a821efa35ac81b19ea33845658ac719f2151c2cc82418bce1bfc12086b48fc31a9c3f087e70012000c5d547e790361f9c2cc8d611aba20262a585e70fdd11ee74f847b09161fbe0af85d28fcf000c5ed47e18d4e206c67a8ce119f22ed40af85470b32179c2e986348d4f016c6ac43f98de23a5a03fc6a700fe0fe475947db81122eea3e4c0891aa91eee677879f8112355a3c5c7b91ab10b7e2cc82de8e6b02445de472d811a02445d7470d811a2eca357c9791d211a26001865c8d0b1a4c72c465d8d62131667980891ab5109626284248c8b0f7c1f083e71e3d18d60008c148b9f1e2c6ba80891a1116d67828f3713c510462ef8cf6822f153417181171eca1cd21a4c79f1d550ce662780b51d550cc63bb8f650e6a08aa16dc36b16990afe729800d1885063e049805c822f153432e822a820304042508a4905b618d43dd405386e2014c09840c78aae1aac19c8952816f33840448d4480af023467a40359036016c02b805d006a324c4d58c91136a0fd4524842b02be02dc64a80c7192e112437883971919031e5058c70816f09ac2bf8c8d0656322a01ac7c91036016c02b805d057e02dc52e80b702be031c2ab86ab1ef6045c01a81bf0b32118c394872d1e6e1cf40c7825b12a612842088eb30362002467940359cb2014401a40c78a8e057c19881bf0b322b3c162849708c6066c39887290e5a1ddc3c68f370e7a063c12d80c7161e128452489b50d121a1c21586af06921ed42da85df0362315c3dd8cf88b6b315475087bb0ab23dec28743319cb2397c524842b066239745058d44866309ac2bf8034818f19144de8270816f3ac40278a490856128472d81bf0b3216d402889531d3e357412d838d0662031c05b45b59cb6166475d854b0b6a3ae42ef83131e0a1c322dac26b0d3221bc5b68e9f0b6a21541b585ce857f1f2402d805700ba0afc3ed8a5d0aae1aac7bd81170d26166416284970bc6023462a800919ed045e13586990d0a096c01a81bf0b32045a01ace53006a39523edc81b10010afe3e4881b00b6015c02e8801057e297434942bf837e1664567849708c6066c38583e107ca0f9c398827106d60afa3eac0911af51f2640d805b00ae))))) (q (q (q (q (ReplayFast.packedGroup 6 0x397c62b837105e21db425f8a731bcd15d62928c551cba0dc4178876d097e0f765398de48517246420c804f0ac215cc05d824508560f746aa8c8b1d2e3a54729854305150f7600489b507ea013c2b085730176091421583dd1cbe315c2cc837105e21db425f800f1bcd0f7648c8009046226d41fa804f0ac2150c060837107760bc42cc87651cba0a0e1f6831b050503061018fb081773574044808f19ea36ac20c89b5009e002474983f51cb6314c2cc837105e21db425f8a731bc501ee028881b00f602ec08d80c106670f7465940c18176003c06042179aaa023c6d140c18ae615841a98167011e358c6b085950bca120c2a187bd1e5a1cf47b8838505ba177412e8342817715cc10b80bb0016030410780d5111a150c2f283bb00260dba070cd5f011233da060c00f0177085c2b985610182083c2a180d50bca0c641b78333001a223437f8f37017602246948d5f016a0b746a240bb8bca150c2b083330f7a1cf465f8cf701c206dc54080bb19c10dbe3e48cec8633150c37f831906e22234000836f0aea02246948bbb0a6a12e22bac5ed197e2ed456a84b982c60ca432b436f86de022469484131abd0dbe65f8bb5097233da060c0110ae603041b784f79d2e10a62f28e9886df002421485e506dd10a60048c991bd231641b8857100062fd2060c009042e15cc0608e971bb6312c2a187bd0e7a10a426dc4711d2910a607081b715020b7472940c18012085c2b980c106df379c64b8c5706e215c41b6c00317e5085e16e85648183150c00483190dfe0c4c1b6836f06e2308462c8c35018211c462a40c180122a2c547856109722eac18b82dd0856310c10b80c080f7206c03d8d5d0112003c67a43ed89ee164421f839487770dc418cc6ff1e3622cc52f82ec81c315840aa8151043a055c1dd405186320384717805109b5038640d8e2b0632040c699808f1b1626d40278919083204041fa8e191c5a388c61d85990bbe03821a0c5390de10c662458428862f0fb418c831706820e52214c51118fa07a403d8e31160638bc71185950a8615646df86ff0dba149c081842917b22da40048c3a885300043df837118750fae2cc85951c4108b63a98e9683831ab460840f18a56070407883eb0459031e4da8009018e10a22b3c385068515962cc85951cc1154e2cc8be48a6314c42f085df1d8514c675f85e51d81148e2b285670041123624684fd96ca328a246c089011e32c2245c00f020511ce0088e22884f0dc44bf441f809e394a173c5e705cd10562a686f480ff0b9403f42d188160b421cdc54507350f0e20b83c283bb0de40ee4413840e15d21fcc54914d90fae2058aec874b14d45a8411b8116046a1cbc54d091505ce2aa8172868f14f46c141cf8c2e073a087c3eb021d00d609680348687165c33c426d8ab2234205dc5610ae609b203dc81b00f638ac16e8e5a802b005422280ba802b033c09480c700290cde0448ce0864f023c6a7430f9a62022466642bf811e350a150c7eb0342080a121c1c1082a1234579422f811e3492067c0090252123406740f58ac205cc12140cf91e603d2055c48d082501ee0678de31a5236fc0478d831a5228ac2a9817300f602240558cbe819f0d4c0678343061e08bc120c01107b908be2c4848304ba023c610809f1aa9087e638808918d5083e6b0808919f103566b1808919f5033e067857301a7206c71540cf8ab2033c00380010b32034c29180d502e6314c749837105be1fd41a340d59c56147c31f833b074a10fc09489230205034e2cc80d302e6314c75d8ebd097e08ba069ce2b1876388c58187050a3d033e2ac80cf001a083c06a80d3145601ea107c1e90b320a6c03d8c531d763af414985e5036e3c34540407b838214c419b89131292111457683950602123403d41e98022040a069c0d317dd03560698bd8819f1564067881b17de0354749413b897e0cba082c009022d034e069800d020a3574044801119e9041619b8011020622344898a2b0b22068419d8aed070a1f74150868c81a7034c7118e931aaa02240558cec81a7150406780d50a8216640698587020622340d082df0ca61fda081cd330112333a06acc531c5607a423940d3815631f461d807703421fec32f80528157090c28181030155033e06380d30112002406740d39aba090c69940cf999e090c67a40c78a060414055c48d01e901862f18e128057058419480d50056139a023c0351bc1009e2ac83a9034e074c2e3806f032a0f440138047083d01662ef8e08806b02ac030854d006a090402d865b0276033c063820f02be01641928a17057e0c9c1cd82630e621f2c18a871d08c615f42bd87a70bd6087c3f980d309fa1902193c00d189d0afe0af8e97072e0fe202cc0cf027602ac01a805b0556016415582bf000202245da42bf800e2eaa155cc4b00022f9a107c0cf0bdd045e0448cf4818f031c067813b006a0aac15f40cf827602ac030854d060600d4120881b00b6196c0a182e5022e0c9c0af832101b2109c000817d01fe18d410780cf07360e1c13183150e621f2c2f5846301a615ea067c009019e33c231ac15f0e462fca213c3030286109a193c6b502ba21343918eba822f04ec0558061006a206c08b815f06420aac06c87231cbd045e72d81170d6904ee0558061006a016c09d83270c6a2afc392808f0112098c02e866d17ce) (ReplayFast.packedGroup 6 0xa8e151837b06c90d1e57d8c368687175c26582bc866b0dc42b8428f8a8e1fba141c259002a1e5a12cc007000a0962136c37107bd0966136828304b10a2e0468cfa84b3005474880151bc200d475b8595000231441b8800319e60a2c758851f070a0d643c38f1b05e201fc2048eb50e2e0962145c0151bc200d475b859518a20dc40af85590f7e1c940d8886f1d6509b6003826d0507000c358426d802a38a47488005002a09b40008c5084db00546f082dd1cb209ae2cc828b1eed09a60488d3884b3152c0a6425386e208320c6c1a1031908ce19785d30d9e055c19a8b44843706fc10d416f84d207340b741818e162c3a0a0c18102810056288801484430a0c689403d807a02240478cb483db179476941098b2e0422085cb3f1a9503c61e68c488193081c2bb40a78a36199a018c4210cca18aa00ac015004e160c018407988960d6c2e14031806200540d380db063601e46998d591ac235146ae859904d6357c543815f02c20efc6944079802a069c18d80db0062032408580a700f207240788ebb1d86151c13585311d7e113479b87ab041e0044001800f1d2e2fcc6f389d115a103c608580310192029c03c826b0a6203c20e4c5990b2e3aba078c54b044a0054399842b01b603c47548eaf1d56165c3e940f18b3200541d481c880f30054399842b034e0c6c06d83a91c5e38ac7138b030a8616641358e2d00f20c4a053c0150e6610fc21581a70636036c2ac83a9046603c44da80a707ea07b401a82530442379c00780050a1e0d42129c59914e6377a110c0150ab20ea40e485df07b907b67178e231c5638b417780790ec9042e00a8733085615640188e191cb6397c1c989fb10de3972064c5d101b6032401880150752156406d85f7021607b42cc826b0a6207220f6ce2f1c56362c7138b031c62150c2cc8253065e0974241862f0d9e0d0a085c5d101b61364064810b002a0ea42cc82210393152c1128439065e18f47ae845104d9042e01a85590a56023c1a340ab8b32165c77840a78ab214ac00a81a7136a07b44da84a10ab214ac00a8733088a069c1d487c701562464085860b051e029c534868702fa01bc12c81c902950c461888e7a87830ab46e743bf800a2eea1c9c16102be2f6c0028dca867711f45b940318062158400a83a90da203c40ec83c10b9500c600a89a900620052170cbd1176a06c45f842d9811233b2147c28f088a10fc00a839305b10a2e1b882e0802b036c00a42538a8610e2028c5e51d5d00560288d59002a014412940cf819e369a129c00f0f7103260478da6802b036c1e980150ab203220b9c08f1b3503d669c808919a9033e0478d38802b014406d80150a223ab200ac0db00a235646ef80cf1c4e00d47578c8f0bca089400a83bf1cad005606d80510ab2377c0678e271ab20fb407a8ea905160cec00a80030f7103d6112854b02be0a1c3e687f110de094c75540cf80a2036c1f682dd1cae3a3c2b98ead1bbe15646ac83c71d5e17942cb83d90a863aa40b98a2b01ea0cec28180cf0f710f6619784bf0f72002462743c780a2036c1e385831d510f1e4da83f501b615cc75687b9078e24641ec8bea86730ce467843ed80a2036c0b380db0b790f6624d8eaa87a7059c02885bc87a3165464c403d807a32a219eced10bc23b5205dc5df0175090e0d4800b0e961d5209ec00f06dd035e0d486db1281014652d805080d3177c6f2405180d2014401a8c7b00a2160c0348035027a34a41a98243006a0fb41e985591bb6372c6f380b10b32035c6f242438ab214ac224856d07b104f60288069006a34a4028806906a604f4028806906a60f4c01a824300d226d41fa805107a2111421f85830ab214ac01a823102020cf4101837105e21d946f18dcb09862f421e9c04f02790f461a98a49027b023c09e43178b32165473643118b2a3a1a156c5990b2a376206bc2250bbe15640a18313055a10843f4808f0112374c0b0866901ae32f41e88bce8537165474542838bc2345a063c2830bbe031a121c089197d08d608b8d5c81930a6c121406984d61564288858300a2050c0348a4f192e324c64c8c7b02be12cc7ae8b5718e101a62c180510a62050c1a980691bce34a46f18de51bd20fb4112863b0b2a1f3c210808f0856022441580d7197e0c5c5e84069828608cc29882350a8e057c28285750b2a15946b18ec307a608945058b57040e33ec55e842b0e52066c3d5859301922b0418b831b032a05f41888069122915d60af8547065e125c7ae82870ec114162988ec11d7e357c2ca8ad2846b357475d8ebd0a9608942ca866504690fb62a585471c210f462158316872b3af42f08eb8867f39742f08e60863337942f08de885171434282843f067d0a0e6c085e11af9031e2f28d7e8177179468a407b811e3502028c81b00a201ec063811b0666031c2b980bb051a08862e885df044209160478d5e81771584122843f018e08c42228129051615cc05d85d10a860c4c1468a730ac209142b985d108560d4c0b3808f0506357a145c599072a0fb41e883750bed031e2b080bb05160c6406380f106dd031e2b082450ae60a3406343bb997e022469440c785ca26d41fa804f018e15d218cc561009e02dc2cc83191ef60dba18cc573041e150c18c83bb00162232145c9b507ea013c2b085730832002448c828b045a15d629285750bbe)) (q (ReplayFast.packedGroup 6 0x6ac114433785ba395419b8e9d061a085219bc95705bb0b74170c0150d090a8600a879a85270044358426381b60a0a10ac04f03f70b4c02e41d7802a21244d181d70ce20eb20b2c5990abe098a089c033009a044c0b28611004a351412381fb1886002419b41fb806618440128e5703b2157c0fd8e53016e000c5ed832314ae0e1440d834c83f7184400880b682cb0134019855f02ca07ec10a81d90da21e4c0ab82930002002415082d910360d340c1838503fa171428483ef01120fd437b8cf4854335546538bbb169211c46af42938526080c37842938b32157c13185991d3211c440d8e951d2617842c8426380d612fc1fa878f06760fc210ac1fb02ca16646ed83bb001230d41b8847110360c645588de283f700cc2af8f7a82cb00cc3c9802502ae35646ef81fb0012313c43b87250006377c5f5826302c907ee012878a82cb1964378412b9ab202240088cf08227157c0ec86f108aa1aac2e58b050882166a074c3f303f60fc2019c6110822013400a80e91bba3954751859903b21e4c12781570066005c0b287e71d3e150c2e985df15d100ce026824f002a03a47518be915d2206c2ef8e9f0a861044026801501d239542cc803307ba3a7a074c12b0526013410a800102561494208835303b2156c3c9824f02ca055c089816705c23dec150820303420d3c375878d09720dc40748b7289733a5c2ef84da85c3379c2ef886f1bc90a4e72f85df0e32093a10ac1d90ab60f74149412b809a08540958e5f03b21b443c9824f01e6059410e81571ca6396c19084610e3104ae10a8001082216640ec8793049e05940ab81510256174c101412b82a2166437f87ab0ab6379c6f184711ef637940958dda842b013410a8e5f17b61b443c9824f043a055c0798e5306461c6440d84611cb508560268411042a0b845f9839b07ba3aea170c411049e1e4c0ab85990a92174c19782031ea20024099847110360b841cd8518842b379c6e58bd10a9216642ad850f1ef6376a033cea50bca3a8a019c04d002a37741978f5102c608542e98c4d0012003401980671d1a2ba425c44a786461c3a089c79303b2155408986fc88230094756804d07ba3aa400a8e9b08e23aac2ad86d10f263dec10e81570d2e3a3a161cc4f03421f5c2e9424f8ab614aa126c323149226d40fdc42b07ea1202028c0511d5907562088d5a83673acc03f8cf3040e3e4c5a68600835f058c560404d95be1844026418f8eee0c520a5c3f7093502c61fb8acc80cb0c8416140618bce0182026c025009a3a740328e591d4e16646f0879302ae076475a854901623a442388eb3030223ac19783130f1a3d443d7813103360b24758812b86422b02058c79302ae156c00680b118a206042e94065804a04ac238806481e7156c7bd40738abe066c0d781b304521fda035c4bf0e210136012812b08e201940c0814b1d3639542cc818f1d46156c0ec8a9b0f261b44089806b00e607ec1c280f308fa013479685431d3d01963c986d10ab607640ea84550d5601942eb824d0b961a741d58683094e1434530824e829711c40ec812b0302052c2d38e531cba397c161864b06422f6c0b28e5a8b4f07642d3818f0b32156c0ec8a9b0f261b44089806b00e607ec1c280f308fa01340a88f2c8b4f3a3c7568eab0586192c1908beb02ca3aa20a8c5450a923aea0a5c00d000e0542032c55b03b22a6c3c986d103aa115435585db049a052c032404d92a2175c29681650cf616b402685aa8b2315142e941138ab60764089458987ea006403f45838ab600ba2bbcbdf0dae39ca2b9cee50dae300209dc597027504ae308812a8a3f09ac628412b95be1974001812b004a2cb432e80111d3a3adc7538bed1d2237841918d5b162a3ad42af800908473a44628851f0eda1c3a095cadf0cba000c09541cb8122072a123c565048d072e6b18c211ab205b41e4847f03950f266a284bf184104ae308812a82ab2b444e286c48257197400481550cba00444ab874f12f215cc09582b3812205b2123c1c91cad05b66a285971ac504ae3c98157012235145dd8c21064606842e9824714fa15141fa8d5f025635720aac65d001205460ec855b02aa2124159807300d60f240a8412b83aa05b4211812b024d15d60488d728aab156c0ec8292839f073c55985e11df505b62aa816c804b156c1d181d9004a1df22b9c5e90ae302446b1456d80fe1bd228fcc51097e39621dcceb70bc23aca1a6c1d514c6055454b83b880df0c841918c02804b01bc012815081e703dc1a680f28a370c844cd8b70877f127c488410d86460efa02fc10d00bd14463bc878f0eda292a287c32313b514161b88ab08a071e6453f42e788fe0b9a276c001186d132e2f485e71c2d130e5538a9f09430e141b58a76890717a46f44475923e29fa087c10f08a613b407943dd8aaa3e021d4c5b3011a0ea2043c379010e0f72228c4491bbd11360b085a6803f102c00f4449887e11163a78de0887f0ad413b417b82f61c1a207c83b1b050fb657b8091086234ba1efc9e919950d2e01d834a80930dec02443d9864a0f620bdca9d06fa2bec48881ad02f616c21b0c0911a5d09be137840f06c10f7605284fe86b70c841ad886287b311d409c43d3864a28d21e3c321077f24cc2934363870a0d8a1d4c0891a5909de13b8d8280eb01d42dd43938bca18b41adca5515a1) (ReplayFast.packedGroup 6 0x2eb404c807307ae04845098c8b029632642ca8471192a2c740bd8c870736324c29686f1192e15240fa8b150c5a2b4431b838b070e1c0c22c83ff0a0105ee24381cd0cd630440cd8a5706e2215c1c2844b1925052e027824d190e0e6c1ee8c928243017c082c011043d026602f8045191e0ad4039c79b00bf011400e80f300be0e3403984710242052c0bd83230a223d440c180990fbe295c2a2836b031e1bc42968203020a35720c7c54902a23afc62b82bd0012066c7c98cf883070c8c29085950aca29fc243876f084e31620bdc471071a2fd45f885950bc204dc0b1c81b17dd052e1818a49136a0f7421583f5103e1c4a090c471071a2f9c74a81211d3216542f08237024f206c74941218606292420f83dd08563a4c36183050a8a063c1cd4073803a017c1c68045024e052c26f832302c61f7c52b836b02f615242a28121030639646288eb51d6201cc15e41838ab621bc02f801d024e052c26f8323071a058c52b845518b2315423f83f709490486243812118ad05ee00e805f071a049c0a584df02c6156c23a886f0529058e2ca82d101223ada0a5c127003a017c1c6804509be19840a5814f8a8a053c0b185511d61058e04885511ab9053e2a4826b1d69052e1918a7f0dea1dbc3b883f50b123c6c00c870f0296166439c82fc829739641fb8e5c824f03cc35740959d2a1784366405f81e60074022805f08e2049c0a58323056a3aac04a86f10cb215140b1899d0e4a1f2c18a89d10af6143c37a85cd070a0dd42348246812b11c415a8eab16be2d6c19183d701be3ab42ef814f1d5e05ec123809482f73ab42ad8487189e060c7c08ea8829f093c4da865907ea126a0a5c2b51d1d049e15a8bea80bf11c407984df0d5e1e5c00e804504de0a540a5814f0a8a049c1be800900be1db43b48f510f621ac4758852d0365049e00e80450296053c2a281210a42049c40d8eb0824f2ccc2ad80910d26357c1d084bf0ed90486090812709a5053e137829502f604347a8814f05660a9e75b85971cb108a662c85971885053e2ad812104c219ac0e6822903361ff40a7414b84de0a54191881b049e05440bd810d0dc60a9c19b8b690706052c6284383953a00241c2856c866f3af42cb8e5a854f07340cc82a704ce0e0a137c3230cc2128c5538a9f15de0e141b582ed0eca1d9c3b886e914fe152413785a50de1049e2ad8261039a049a19acd550112002467641278332099c093432d80122eaa17ec00918a10be675385e91d5d0b7674c85e91d210b5e75585e11d5d0a5614a83b885a316546b1405780ae3ac2150cbed0bd22fd2137ce5f0802315a12ac6f10a61038606a85e101c109063ed8bb4846f15141e942198342313a0c0c0911d4d05c61498180824f08a40b8812683fb233c1da8028839710c41fc863105ad03062cc86cc808b11c400e81cb0b062f1c06081fd1b4601146d482d31b621a442cb850f1036086204ac3230a9218b458a81f50c6e2b4422c8437012a0e241ff8700846709bc17e41fd839636b400e8583018207f41688db1001a14dc3788011185636bc65980b50a92187a0fec5b9039711c405481cb0182007412084ab011e162c2de838d0b32357c10b832307ba35742a28137133a0c520fac5490a05072e25580c1003a090404782d31abe355404085930b2e0be41ee8d5c818303040fb8d98835f0c940d7418382c62da44f98ac082f70c8c3bc876d065a29fa060c1f70bb902062f0859280bf01fc507401d80be00746ee405f802a111400ec1830012060c04081cb1caa3234626801d1d3607d40d0807700223a343fd8053063619fc361401d8102060c0fa80810396395462681a1030603047528597191a05ec03b81fd093e004406e86431d1a0dac1c2801d10320634373825b0dde017c07b41fd810212e20fac00317d1072e0408c8d03961e7c67780091d36313425c800317d201dc0e6866b142a06640cd826701e63a3419a87fb1d3e0c6c12a41cb82f602040e4c2b50971060e04087ba82f70fec040c2a1002a020411b84550103036c16e8015018202040c1851f1d4d020606d82dd0182020400a817b1d22060600884c482f705ec0e48091011a35542f48011129233c460a838508fe068411987dd140505ee0c08e9881030054040823708aa020616e817b0b2e06142b080150182020417280db0506060c7588ea708460ca45f64183830a15840e54081802a036c04082231d2102060488c210b2e17a419b8091050601dc6ae81a10ac2058c40185d30e3e1c8436f873d0a46062c0db8b45030602040fe81f510950cde14184dc84d702446b0417b818205ea0c0c011051505ee00a85711d6d0406546853502f50306060834d1bb903061ee80c1075a3a3419b8e9f0302255c74e824f15d209ac6ab808919de023c0808da484d73a6c6468c4d03420cd41b88be90e4e000c677406b8b3201aa0c0c0c104d6060225cc30d1b490fee4ab8e9c875b0304146cd5701120044677426b8182255a0c0c2d31d39030614683ad066e005406081811d2209ac0ea423787f6356a0c0c015030223fc758418186a60a0c00a8bed02c6189c2cc8eb50302150c2e9823681830eb419b829301221ac46aa800904d6030222ac0090d610eb600a83ad0823036c75343ad81b61e520a5cc5318aa315c0a58baa85a3093c24e82d109250d3600a84448677))) (q (q (ReplayFast.packedGroup 6 0x152c2a38d10897339ac7348d47142e2f72063c5ed018d12ae1b88595094f100c2f0853e84bb165c12e85e108b900f6007803c818f177c19e40bb8176022406340cd819a09c2252c00502c5128e0458dac82c7004c007816306dd03e67468e930d8603e20b1c53902c5109600787ba849b31642f48c50819b0334212416382c6003c3dd8231802a19720b1c4a302c6124c0078231094a093445244a598b217943788c56862f003c0c142318646058c2928493001e08c4074847d1e561e2a118c323001e03a424f818282d7127c074416382d62eac0b58163092608c41698beb0b320dc455889a717dd0c562528bb484632f6c0b5c32302c6124c181800f04620b4c287859902d6269c3788ea9062a3ab40b0876510fe198c177423182c6124c1698317134e1bc43b28e5b0496397a0b1c231094e2eac0398beb06e22ac40b144a78462091c2878492846308c425144a581162f1a251c00f048108c62518493001e043422d85970462022c6d844a38926003c24dcce101160ad46cc4493801e1972243c369093201e2242c08d001e1aa223cce990bc23a52235cc591822086c61543d986261eac7ae877107b10c5e5ed8c43094e395a144c31705123992234cd6b0b2e351a22dc64301ba0e141b586e488ab127c4a1443f802a1bc4751443997e217845fa42458ee2091205ece711d02353405e8e7e886f165c2ba442f81b639c2182c3051ca9109e0088978884716641b886c716e5107e0df86c88803064c62943f986e20c8446b89851e550f8e7b2878d07810f4e4da8d98879b00145f743c986e229ec53b8bee878b26d41f18a4887830dc44dc8178817b02f474143b997ce05d474943b780b600d46ef43b5923e26021d6cead044a35621c1c15d18050dd622584ef12a10d3e2a68e9c86933b846bb80d91df50cee2a689568667151c2a68eda864f151c2a68dfa862b3a6c75686a71d510c1606d8e568443151c2a68e9e83e3005474840bb817608820e7c1f1039d071e0e3801c85fb01346e2411382260072019c03300390b4656f801c809b013400e412382461c6a159c54b0965026604c8c7a853711fc2cb85e9065e10e442886cf0c5e159a0eec1e703b909ee2cc8dca81330264222426f871a3cb20f3c39f0bae14b40f7883708f20f141bd8b2b054907761b4807909ca170a0e6c5270e56197c49940998132075a0e5c39f06d1026622480988183175c0ee40998132030400e8743039611440f3857f1b9616640e641e78102079a060c1d70182372c04cc09904f61124137801d1036299c46a83190d9a377a14cc44b12a20e7c31086b284df09ec13742858e1e30e213dcde90b2a1142137c01d039611440f3cb110d9904762ca86cc8183007400a8ddd023a1bc440d855714ce030458286ab00da10ac22083850b360c2c2e28773036e1cf422885990d760a143b540c1823a206c53388d506320304228411d802a04746ee41d7802a37720e6c6cd00d301a46f3411d823a206c0e6859908a107366df81cb08a21b341c681bf1bce376c6f185df064237942c280190c3a13aa08ec451023a19546df411d8b320e3458881cb002a12a445987bd065e149c79684d1095a10bc39e8f5d0eee2a4453883b708b606fc39588cd1eda1e44031823b03ce09ec14e811d16361d7a0e5c54d0a9237220b7c5df0d9904de0478d9c81e30f34078859918c102ae055813682a315243bc87f1039504de14d8e7c80e701cc2ca855280e730242cb8be0808b0c9c6cf401d803a011463d81511bbe0e3409b807302de064c1ee8de283271514190876282df0e342cc8dcb07ba121c6f1888318690546022843f00e5052e2878bd0826f01140428dda8133013c13b40958eda1de428d408580220eea040c2ad0782165c7024073888a011603980450006087a039c073008a0074137808100020ad404280950ab611c40fb881b048e05bc0a581370a8a02640a8416f8a6206cc19f816505ad04de0a5838d029a028609b8c528133314c0b28e5a812b206c00e804500e609bc04082b5010a3a6474785951d2615142388094810b000402783dd08e229244da842b07ea02142ad852b040610b472d806b1d51021674a8e931896394c74785450b321b343da85df0eee3a5c1a7877e81030284042801d0566160c0478471103602646ac838d1abe020409b8d5c8277165467d40999ab216542c94085803a02842c1881b011e026405085831036023c6ae804504de028409d801d0b0611c4159808f064226740b78527010a0e141c6806d069105be2c1808f0bba16646ac416b99e21664670413b8ab614ac5b781cd13b205bc0b581d70676064a050c81b003a02842a28b2e81430074137855b008a11c440d82b3000202840fb82991b3230ac6d8869102750a66159801d04de156c02284711036000405081f7011e05b41e485930c0e357a118ccfb0b2e3382050c49d0a56124c33783f5085611ac21680a1053208c4161408586421bd409c83f50ee60fc40428d5885871f846d542b380e6085a137c689008909ae3b68779064227245b842459ac22ae46ae4237943e3a420fac93918a106ce62a85e118b1063e34880810489060e08d833282973aa42a2814a82f739642cc8ea682971ef439e82c31cad048675585951d8102662a28d5c80e7001c022405f890a04d2022c04501be007402f8aaf1556) (ReplayFast.packedGroup 6 0xc7414e823b151e2a2c3af40398a9a1bfc79b85270dd600e407dc061008500e62a681ed002e1bfc79b85271eca00f401c80e39e8604d409986f90d6903860428069006a0b5c03a803501c200240d940e1806a06841b880e3000610e203ac069006a0382034c0690a9a00f40428163088a000c0a5406980d200240b14069807a1124042803d186a01a46ef837102c609dc01e8075123237842f382e91bce0c6c1908de30c8e06d203ac03d090637844678003085604145e84069807a30d453c831900d2378402d85571bbe0fe47c08de280831ef439e85270dd60e8c3be836b0a7e03ec0d0804100ea062a07dcabb1479026e0ae803d00b6153433a872510ee06ca03ec81b1805010e2a686ff1e6e1ef439e85270f1a1bac0d085d3029a0dc4020804316e606344a3813502b20e1c03e80e5095e0a0416680fa80c306841b88043013604d202cc06100b2382a093c4cb162d041635f812f045502160c2803d0286021404c810519163a34274854d024e08b4357854d006a06144668f11034214541df8c4a845b00f404c8035030a11e416e84f708120ad4749815f083d049e0428105191600f404c80351d1a3a3c09384970caa3a4a093c479016710a40594105851a00440828127010e1972093c011007a021404c854d024e003400381ec820b02140828127007a026424b854d119a06840068c4f0caa314a093c011010a049c32e803d013200d4043853704a9049e008865d0a9a041400880850a6e049c01e8099006a0952093c3bd0f1504160828085810a047e0b886ae823b153421d8b5701b213c4397831b070a13ca050c81b1de9021608e80850142047c7468127007a376c01a84f70a2e0aec74987ef1895049e01e8ddb006a13dc747803d1bb608b4155839b024d08b601e8ddb051e049a08fc011000e23bc4c384e1085614ec20b845308da11bc0da811f04821eec3198234816b0a8c24482a4810b047401e80a1010a3a5c1168ddb1d2a0cbc7a88f5d016a0aac0ae8b571aa902d601e8ddb034202d44a387ac83db0cbc7a881ed0342251c20e813483db00f45d580390b1d0216003811d001a004404280350a620284120815d0ba62232042c03d0109031e19e80c703d908de40d8c18846300f4224411d807a047401a87431bb507161c2806c823b23543a1811d066a1bc440d820308f20a3c749411d90361d0c2ab811d0006071208fc03d197e37745e88d29023e378a0e2c03d1399058e01e83ba823b00f46f58df11bea2f4c6f783270bc20f6207cc1c504a100f6249803d056a0c5a066cb211d7502862a5854d1d4500f6118800b007a03e42c380f905060054050803d001e04740b18013019a30546798ced04a633ea08ec0a1007a14f400786f1097d03e6050803d001e3054677854d01f206a40098ced019a0dc467d8595046e2adc191811c846f0e340a98c6a81f3003c05080f919dd08c600780a119e105fe2a3832904da0f9c795411d800a2ed2083c6f11d5902ce46a8e968143003c118800b084a13ac08e800f0026153401e80f90352054c066817f020e02841b882370165041e046810682ff06a429e85d7057a0d0c1218507079605fc03c40b39d7a324c2ca80b306460f3211bc37114f62ac41c683d08143304462c838d0b2a206c05041078352054c12c8236819b06a400c8107019909660d481530a9a00f429e86f1000a206c586838d079108de2928c5118220e3440d84008283310c62885990de2206c62b8c53064205041c98c58828300641fa85f50856022c5248c2a823b003c0098237007a004c2a688d51d2e03e40d4815319160474083c1a9074a14740838270823b3a64214811c81f31534252403d801e08c4005833301f2050c00784db007a33cc12c814081f3001407c4333801e00f435440f9801e00f467780f9001e004c01e8cf10a9a136c0a9800f007a30545da8ced18d609ce1b8838d14ed03e60d484da807b002c01e80db011a03e42688259066503e612c80f909b600f40a180130352065400281b702823b747798ecd097630320a0c2d3035214e40ba80490282143432182610d421dec2d640f981f2096629989a681f303e4758803d04b23a7c26d800505a6050c5f7845b028109660098e9281f303e412c840309b606a40ca8005036e16045f6425984b2100c29c843f000a0d5c5f442598806136c01e81430ad60c8420a83850c86050629c81a9032a09cc00281c5059e290c0a041cb871e1d720bac491039503e626d803d000a0ae400981a918962f9c645819500ee06dc07c40d79d3a09645f6403d8926134400584db002600f42518eab18aa3a541b880151d42013c09081a9032a00145f883230166074c64a403d802600f474780151d36136c29c800517d629d43b286f11e0a3ab406b8d58807b004c0ba8539001e1bc44d3803d0806022c1618daf06ae00145e341758026005426d804f02ea313474684ab1d4905d626d81a9032a00140278539002613140db81d304aa05d42ca8e9917ea3264201838d14c905d60ba836b06e20af41dc41758daa2f9c6458175071a0d6474987890a9e175c53744c5989631640d98bab0b2a1312280cbc708aa284a20fcc8b0a2a107a277c47d01d1136e00584da89d7003c3c544dd8de233e226dc0050926058c268c54d002a10921ecc32f07b21bfa264c4c90a7d13162a68636897f)) (q (ReplayFast.packedGroup 6 0x155c2a780751a1e34146898d0b19920c842188ab9006a20f419587771a2a165c4eb8ab480eb33cc2ac85570a9e0fdc03a8cc307be331a03ac54f19ea155c67c815f0ab219341908cee80c7017c2a7855700c6330467f8d031a02180c6544063811a3a4202fc55b00be0186668808d1c69017e2ad854f0aae1564030805f0ab6156403084cf00c601a60468e4a80c7155c2a7855b011a393417e8e490bbe18ec10382f70c4501864ef8e3c80bf336c66b8cd900ca3372021c8cf083618a456c40398a4203742508642805700dc00a80750072017c0ae8061012200dc01585410a8e018c61080390bfa010a031c09101b60054400865d1ab212f400483b11aa9018601c805f02ba00dc01585470a8200547588061192206fc02181d480c3036c00a8ea7097a1974748800905be314202fc0370083036c141801509bd00ae01b80db0072017c030832f1ea200ac01a8037002a018c0ae89470ba61cac046818700d200242e7804119f501a6627804118b1018e1418bf517d602341068bb506e20cb2030c02b0bd200e401a8570805700dc00a84110072017c03086ff0f560cbc7ae8f510a4e1e343708037002a0c0c06b815d128e174c395819b005606dc1648eb080c300dc01c805f01b600d400a87170aba0c0c75380d702ba0b7c0ea405f806e00543578223006d01062ac829a807300f41a68037807200dc4ab4039807200dc0e48e9c807300dc74d805f0072206c1104039806e010404280390dfe1eac1978f5d1ea2149c3c686e10fce251c465802b033606dc1648e9e80bf00dc0208039051e206c74f4057977e023c5e4404383421fb201cc037008600e401a8ae31d39010e01b8041006a3a942f08ea10086355c3dd808f0052127c6d24043806e3a6c0218055989a00243dd4043810a00dc02080351d4a178475081a10f7600a4001847d17d205e40b48946808300dc01cc03d1bb900de04280690072010401b80750bda010c2a6865d000601540d0810d175501562a686ff1e6e038a021c055008600242e7873b092e195402b40438a9a017c04b8043119a018c10c4043991e010c608405f8a9a1bfc79b85270dd6173c0fa806301f5015603a805500be078404b8061034213e2030c54d0dfe3cdc01e8131013a057c2c6405f8a9a017c0d08b3680bf037c37f8f370f7a3dc439e85270dd604c409a818b08ba056c0ac81bd04f2017c04b820910ca1d143a387490ea21d643ad825f0d722d9c0f98b5e80bf173c0fa80610c8900de2a6808500d2010401c803700fe026c02f80090305017e2938777093e0fc41f983f5085614fc02f830a813715343de873d006a276c19082b508d606844668517192501fe04280370082026c01c854d13b60c8422a85170bfe0b0a01bc54d010a01a4020803713b60c8403f809f0d9a1f1204fc81b192501fe2a6807f119a1b3410c407f8382323a01bc039010a01a42a680410a1e276c190807f006e206c35a409d8a9a1ef439e803508ba02bc28580431d5d01fe2a689db06420f5c0c2807f000602740d08203189e050411b409d80fe000c2a686ff1e6e1ef439e85ed08ba062c098813504f206f40dc815b0c8a022444686ad1ab101fe2a6850f00aa09045d58beb012e010a03ac0090cb9017e1b583628083010401c8069001200d446a80d50bca083a020c03900d2010401a88d50e2d010604280690072010402f88cf0052127c248807508ee00a424f807f011e02a416285171ab901fe63a82c50a2e36aa03ac035000611dc0d08075013a2fd203ac1a10006179403a8daf17e602bc198873e80eb110405a405f830601a40428039056a010602f8041005211f404b85ed00ea068403f800317d60276198883080ff06841eb8f2b0846027c51c831f096a09f407283a7080901d601a8c590bca235462b40418082017e01a82f9049a0dc40d087a100be3ac42f48ebc80bf1c5c32381b5137e07ba020c041006a33ec2f288d519f1010644680410e4a3d943c6808907823562020c1a1006a2afc09a804106e2018404e86ec808301442048ea880730214034803900ea0104004865d00d215340428075007201fc02f819b00820df41e380dd057a0b0a03fc54d01c201fc26440e180820efc04d80010629026e2a6810c8083010404d854d021a03840d088cd00062eb2070c54d182206fc24b81cd18a5026e2a680410dfe3cdc2938f650136000c07081a101c7251c26f40e198aa31441d08baa81370154020854d0a4e00d41728003021a2fd45f88bab034209742808932808315343de873d006a010402f81a118b2304410d8c2b056a07d202fc6ff1e6e233402f40418a9a07b400b803501361154020409b8dfe3cdc3de873d013606840c6813504ea167a04dcc1501161a3a03ac039010a01a403a8035031e0a540b58001064610e203ac0690072021403a80350006026c21c4039810a01a407080390012038a099c54d0dfe1eac79b82e50d6a274c0aa412f93963d0a071c54d0dfe3cdc0718c4f0342251c082c00317d5038e04b80630086080c3788c5700062eac0ae884d184100e632e808501c201a401c80850a9a00dc000850f010a01a42a686ff1e6e149c7b2841d01c500e62a686ff1e6e0ce401c80638a9a0c4c78287bd0e7a149c3c686730eee06fc466838d04de2a445048f6d127a2e14540819f033a018c25684d5063e) (ReplayFast.packedGroup 6 0x2e604582b717ba00441bc8bb301ba2b82045c59717ea091c2cb800300fb0a2c03e8d0d195e0ad40478cba80fb0a2c04580891a460ad46bb406d80da02e403e8025804a007203ec111017101b605c806d0b322f6c05e80050b3201be0898e5480db02e4036807d00dd02f600a8005009901f6002803280df02e40368c070ab60444026801d05a221bc29583dd0da21e4c5fd807d180a14dc10e815717ee01bc230406d822200fe2af804d003a00542958113168e2c1403686d10f261aac220859b03f200fa05cce190b3202e405e82691c85007e00f83ee817b166408480cf1036391405e8e33149210ac4da83f5002a10b471d40bd883203d205cce190b2e02e43e180bd05a638a205ece4f056a365a05cc0931c5238641698597057d02d6008830e8163119c4eb40af809617cc15e409f86ea1acc4a8409d8b3200aa04dc15f016101962948b5280bf0e7c24c836880b305c402c8e9112f201662a7805f1d6201642ab8065013e00d438b4059813e01940af80350aae156402f80590a8214a4057809b013a2cb432b828f064239c204ec0af006a150434d80b5050e027205acee10b2a3b5a04ec7cd0eda057c2a083210d6e0bbc2be8ee907ea15a438f80b4813702e42ab855900ca017c04f815f006a026c1908e59013a0d2204dc03501363b8205cc55900ca017c04f807f1d3902be01a80af1dbe3b8462d809d1ce20a1c15981011dad02be0af80350a8214a41908657015e319404e8595188e01fc62f40af8642057c2a080af12661c9454e8741026102be190815f006a1504596813f050e0fd43bc876d0f9a18242be80b51dd215a438f409f80be019401e8557013e011c09380af09d9011e01e8046815f019401e854f00be381c04c85591bf2150470680af00c60f1c2cb8dd0815f38045988504813f155c02f8065007a382c2a78e07013215646fc854117ae092c3b2893106d61df4023812716620c4a02fc05f00ca00f42ab836100be01942ab809f1cbe00d404e8ec2813f019404f805f0aae153c3ea828704d5027e02f85590aae3a8a02fc065007a156402f809f017200d404c81d3015d02e62ac8065007a017c2a7809f0bce150405c8a21017a37ec04c8dff1bee214c001847f0566165412d8bd51eba0c4c27d81610652199c3d786190af902f62ac854f017a3a7c7528287056502f62ac8e9a8173156402c806500be027c0318a21007a02642ac854f1d3e02e41128d5681730a1c3b685570a9e14a45848abd0402066c0cb81950b7e0d941b4836b05e20fd456c861504ae002407680b8816305745ff409f8d4a027c01a8437006d027e01e8dcd006e00f42cc85971bee016c6ff405f80ca00f402c8431013e017c1908ab90e6e1dbc1fa8f370f5602d4058845100320ab205ac5411e86057c100857d0c722b62058c05f15721dbc78d832100ca00f404c815303a602c40d6845105ce0a12058c03d015f2b1426640a98622166418885971dd9027e2a784310bce218c400409b813a10ba042c03d1b9a00d473b40758bce38ba032c0650122156c69940698b8216da031c1d310a60e8c56d894280b3016403180658ab638a2031c05900c601942ad8e2280cb156c2a7806900ca155c2a7855b1ca202c46a0406580ca1eda034c55b0f81018e2ad80590ab2389202cc55900c63a340318e9500c601642a78e9280b3153c2ab855900b2018c034803d00ea37cc226800317a501d603180750aae3a5a03ac60300c63552034c03d1d8a37b47658ecf1d9a180c6b240638a9e00f42ac85570a82018c0348edd1dee3bcc7048321006a057c5598ef9013a3a0403f8ee70b2a1bfc18987ab12e901a6031855900d202446b84069807a155c2a7806900ea0c8404280991c26385441e805b08f62d62042c075064200d40af8eff01b235fa03ac03d1c1e00d477e406980d202446bc4069807a1504294806905ce01d40af845080eb2ae43b787ab1e363cdc190803d08a204c4176857b03360dac2e685ae80d317a401e85411c260274744807f1dde165434d40638a9e01642ab806300d201d404280b10d9609143b2408582be15642ab8ea3086a15646ab407587ee00f404b85590aae01d46fe835716c101d601e855706420fb2034c54f007a018c2ac85570a8201a403a8451006a057c1908349013a02f403f8ee90c0635d203fc3210a822a8a03ac5591d3901a601e8047039e01a46fc8edf1dc2057c2598f5d05f501a601e8047064201a403a83ff07fa01fc3bb8f650e1e13b41908139070e27dc26b815f16aa2a1c2108b971732032c3ae407f86a600f43e585270b2a2cc45028efa80eb0d4c01e86f31eca149c596813f166101a6190803d008e01d47b282ef007a011c03a877706423d9430486ff0f563cdc189870f00d204cc5eb407586a61f2c29385951662303c0d78efa80d300f412589d11c15018e02f809a80c31b84171405f8a9e200202cc5590aae153c2ad8059007a133c02f806119ae334c66c89e919b901862ad8059007a01a42ad854f0aae156402c805f007a023471e8e4d1c920c8431187650ee2259469d405f807a018202cc55900b2018c0e1405980be01d4046807f080615642ab854f0a82021402c8e071bf20c842288ad106a6011c59840858ab2155c042809a813b165c015409b8a9e3ac2042c20708061f9417a8ede80ff023475940758ab2)))) (q (q (q (ReplayFast.packedGroup 6 0x148417186e101b605740478c77185a0aa440d8db4808b036c046803500c202e403f8597008a3d9403e8d0719360aec3be801118ba0dac76381a10156022c0db8b4a80fb01fc022803b0a4219d403e4045807602340ae8521008901f6046803500fe165c03e80111d3101fe05c80db00c201fc6348ce50746020c27f8ce280ff036405c80db011a00d401d801100fe398c644894307461df41b580df1cea089405380b11ce5037e3be837704660244217407f8172321c00880d9011a020c03f877d06ee08cc27a4083811a2cf440d80831cb5036606d8b3d011a00d40308b43194a004423480831036353a05cc0db011a00d403080b91686036459e8ca5001200ec046803500c23294008846906462b9c0ae8521183e01dc3ba811900420a7c0dd86df0dba1c7c3b2876f128e163c50782ed14fe08ac0d1823908b212c41b9838f0ebd036601d808d006a01842cb856f195e002461340b9811a00d405c8597037e01f40458009034208a205cc0b90936018405c809119cd02e6004801101b6023401a80d901be024405c40df81be13d401d8077011a057429083230d2a008406586dd0ede08aa06fc091188d036606d80d9056a04da06cc01101b20ad40b940d9807600e42fb40d7811a00d475b40cf811a06640cb81b70336022a046c231007a02f42cc8dcb007a02f42ca809903a6023413b40bd807a377a046cac51bd10186030809702c501860448061011a356a03fc03b02ba00d400b8525097211a408e8e6a80c300543cf80610a6e00ec0ae80350a4a1bc403f80bd0b2a358c7618a17023a3af205ec03b0a4a35647568a17023a3aa203fc0150f3e01841bc80dd0235018601d815d006a01fc0308e9916923b02030c03b02ba14842cb87c91692357c72e806109c501fe00a803b02ba14d443788d50a9e1b0c05e85950b2e01fc6aa80d91d2d01fe01d815d019e213472f810700fe3aea067c0351aba05b403f8d58817b00ec0ae80351d32358c4268ec2810b021470e40af8a5a02ba05cce710b2e3b82058c52d0b86113c272835f0d6502ae01d80170aee165c2b9408b80761484124405786f6015a040c3050b2e3a92034ce990b2a3a3a025c0590a55012663f8595190901163928731128e06240a2403b809201a405c803b0b2a01141418ea4808b00ec022804b0b2a02e4002808b013201a404080ab1d3202c440d8ebc816314844eb8321032102ae05c8005011601a41e8803a810300ec2ca806900220352025c069010200ec2ca8e30807700ec04080491c4d00ee01d803d0116026405c8049008a012c0ca81b705062d7c5ad8c8f1d363aa423187310e521ddc79b87ab0156057c290813f064204c411f80b113ee1164258857b071e0e2425b87d903d5012e024803d008a06b40cd803b0116026405c828316be2d6c6478e9b1d52313c02580ab82563a3a025c2870f9a275c3bb8abd02be1484190813f0f4227dc135857d060e116425883730c36032c0e5403b80d2011429680bd019e00ec0d58291009500ee01d80aa819f065c0cc81ab007502f60348049007a02e40bb883703de193c29682cf015e066c1a2831b011602647478121000633c410384030bf502e60248beb00d216545fa40a9850e0252017c16700b200ba024c04503ee01245ec80490006040a024c049000e02a43578007056a085a054c045007a022c04c80a90a5e01a40248093046a000c02440a98092000c06d87ba812702a42638093015701cc0cc40a98532024c0bb81dc81270744296834b035603e40cb4057852e0d92024c093007a022c06d8099008a02a4024805917fa14bc7bd8bf8809300f402281750116026405489d70eee012402b852f17ce13fc05583850b3902ae1bc840b0d81015e06d82b500ad02a6049881b18160ad45e5808f1781024e0498bef01b6201401e808b0132011429780a88127024c054c73500221cb2049c0db100a0114034852501560a640db8bf3012605445e38f5d015102ae01e808b0132175c022852d00d210245f883f701262f1c02f8261091e02bc350819b0b560dac1bd82f10c921db457581ee8153084c05e8486811701a4045859517ea000c06a408b808a074c034808b02a6066c429802700da377c7138e9b1ab201cc754815f157a0a1c11287790f9a3ab42ab80a906421d0c74740a98a42101a039c951055e01ca04fc2af013d022e031804480e714b4378809e80d30204039805b008a0b4c034405b807a016a039c073000a0204039803d17b102060fb804480e70114039803517a200d404c81d3158a000c2074073808a01b4039805d81860172039c04f0a2601b6308801c808b01b401e8045006a09ec036803d076e0116036803d011601cc05c8015008a02045a3881b0152033c055855701ad033e190803d0102057c06c810a808b206c1a9806d007a114405c808b056a011403980cf017201b40458557056a005406b86d3011e2d0a06bc15f0a420c8404a899d1ea23d743e5813108c615ec3fc823e819f02e4039808b167a01b401e80cf066e0d4c18280838642057c2908aa512663d447ae87cb1e8604c423181470af215ec11c823f04fe077c14f83b30105033e00a80991b9a374c6eb8d270efa10ec4f540b9811602e472c40bd82ae079a05cc08b0d2501ce039808b01722f745f180110e1902e60038aa880e702e403980070511) (ReplayFast.packedGroup 6 0xac49a8e2280d700d400e8999007a114404e8dca80ab0154169804d001e0154169865c80ab00ac12785290a72013408981c7002a26d41fa8ddd1caa3a3474d806b00a902161b8808c805702140098011006a00ac1d440858a6e004c042802b1c5214dc00980850f85013e181897b0a8a3942015c537002602142fc804f015a1d0c01540ad803a0294713402b802226d4205899114920054015810f04ca003405640858efe00ca027c015009e196c08d808481b3004401e810281ab178c71440a58a6e1bc40288e2d18fa38bc2a480f8805700544da8a490056102c22940518026021c0288011016e026e0058102810f004400a814302261e7c036cccf022633ba028c01100a207dc0814051930e035432d88ff0eae14ec20b8b19078623bc270805110a6054c0e987150b52168405285c880a301443ab88ff0a76105c58c88ef09c2001c008803d01aa196c34f83c3002a0e5c04c809b00da04a41bf85d90d8202942d7811d03360b1c35985c9036e03f474f406d8a7611b423783010c2616a41008195036e3daa028c75711fe14ec20b8b1911de11f4003803d0d16035432d8087002a0e5c09085a902a606540cb8099036e096c06c805100da1ffc4038f05050e0e0c0a240d9802200543ab88ff072e036410f41218eae105c47784e1002a2694360411d8f0a084206ac0110afe035203bcf2100ed046e0058e2482331c5c3e88294822b3d4404040f787ee178c04140e187ee0382015c495022a03da005c00b005500de00580368193002c064410d801605fa085c00b11b1042600584a68203002c0fe40fb8016064a07cc00b02dd03d600584a881e3002c52240ed80161892072c00b1629038e005826c81c3002c51c40df80163caa018c00b0061036600583bc81af002c56840cf80161ab205fc00b029902e600581a4816b002c27d40b180162712055c00b1e3d029e0058ab6811b002c558408b8016218a041c00b0a7d0206005832e80ff002c37f407d8016175203bc00b06b901b6005867680d3002c23a40618016143a02ec00b0a9a0ed2025c00b0a9a1caa024c00b0a9a0812022c00b0a4d00fe00583128077002c2f08403138900e6005835a803b00f401a8098801700740fb80450f86002c0228e288017005400580451c4a07dc00ec01d0092002c01c8599002a395200ec0390b321a4a005c0390b32011401d8521007e0c8c005804b06aa0bb43b28771061210ac02e8091011e00746c483eb1492387a00ec03b007e0c8c01c804b06aa0bb43b286df0a421dc4184805d017e008c0ab855b0f2629cc00e405d807e00ec191803900960d5417687650f5e0e1400583030b320d4c02285211a6218342ad879303b2055c22585c71422353a025c00b007600fc19180390b3201142908a6514fe0fd43b78f370f56012c59f8d310032156c6a883dd14e6353c4e88d26809700e401f803b0a4229dc1b88a6507ea002c2ca859906a602440478089009603c40048cea809700e42cc83d3009300e41a9817a80170124025800b00da00ec01f8323007201142908c1d1a4a0dc43878a770eda0e141c68f5118da054c0e9819b0896200c69e40498092002c0368045011e024410a8e2880970124005806d00720d4c022802d00b9012601c8595008a002c0368e308017012c0d4800b007e00e42ca8353008a00ec29081f702a631041398048809706a402282d503ee003c246403f807e044c088803f807e01141498e22807f00e42ca8045007e38e401c8595008a350c1a9801101122c9a01fc03f008a012c69d8d35009e004427e404b807e01140258e35009e26b2025c53700960114027805f8022123201fc0390b32011405a8e1a807300e401f4057801e013201cc0db007e017c01c811105a6013201cc03900ae165c2c9405780ae00e46cc80570bb900e601c803f80c2017c02b803f0065018629c824f00bd00e602f803906f2004c06e804c8073017c02b803912ae3a7416980808073044c0308091027a00ec290803909860a9a030c03b0a423554261816c80bf011402f80691a65015e02b806103ee017a030c1f700c201a6022810300d211ca030c0450916349202bc045025a01b4699805700220184096806d008a388c034c0450076023c0488d8b1c5200e400a8e2480c304b4036805f808a389a02bc12d00da040c022c061008a015c0088cf100c2015c0468035002204ea02bc0690b2e165402f8057008a3a3c022803b011a14841918e5705c61ddc219899d1d4d01a6022808d006a3abc02f8045011a00d401d852100ee0b8c3bb8f6500d200ec191860880ef01140468035048d017e02f808d006a3a940468035002a15c406b405f80ae16540228e9b002a060202bc04500ae16546ac4057811a00d46b1404580760234290804505c601f433a80571aaa018401d8521008a0234171807d006a015c3bb801109fe18141bc838507220c1c18d83250d8232b41658b7680af01f401d808d02ba018402b8537002213fc1c284f109b9015e01d808d02ba0114067852105c601f433a86e101b6005c15c81011916312c04780771b460084247826104ce017c18d86c30696015c32881b480fb036c03e87bb00223a3203ec0db00fa255c15a8e9c80fb011401d801705720404046852105c61b8406d815d00fa31cc61282a9103635ba03ec0450076005c15c8101011a)) (q (ReplayFast.packedGroup 6 0x6c00180151caa3864621854d019e235458f403b8076000c00a806e8077000c00780b6806f00dc0018e56806f00dc0058e26806f13ac00a81131d3500a618b80288063000c00a811b1ca900a6238802f0006023c02a401f819e01840478c1d00022ee200dce530007007c00d80030096357c02885171aaa02546ae401f80520024025801f0006003401a803b013a358c61085e1019d00a600f804b0006003401a809d005201fc6538d63011a104c084819b0f023572014c04b0006003401a8028803f012c001800d006a007c014c5e11ac5007e00f804b0006003404e807f1e6e355465387b30361007e00880031aa9006e01b8003803e006c01d809d0062000c06785510051000e018809d0036012c03b8003002223fc08b400397ce000c16c4031801a027400d8081050e012a014c04b013a01dc35a401f801a006c00f804b0076027400a807d007e066c7828153032a06dc0a4894101963a8c07a8c96803f006c006804b013a02240408029003e145c1438cf48053006c04e804b001a00fc3b8808101120054143801f0f76083c3078519009210ec0f2854f036e202c076401f801a012c04e801b00ee007c112836c803f00fc782800d006a05240db8199003e000c018401b8106145c0428015003600a43dd8095009500a608b801b810a020c01d80150052000c23e801b1d3e2fbc19180df0012314a00dc03b010600a423e808500b6005403c800303fe037c006804b006a21bc04a8067189a010c57d820b00350216041805b001a012c01a80b2810700540418ea1001a012c01a853100b611e42a880950729020e006804b006a14c402d8479002a17847528551012a3af203cc05b001a012c01a803b002a020c2f685e108f214c458e80791d49020e0418085001a012c01a88d516190216006804b006a00540428ea50bca2ba421f40858076016c04e838d02020dbc04480fb15aa269c67a408380b6003402580350076005423c8531163a3a8403cc38d01f615441ca405b81120034008804b006a016c2f08cfa80b700440288cf68097012c006803d1bb600440b1800c8097012c006803d013202a40e9881b15f600ec61a8de3064203c2025c00d007a026405481d310362bec01d8c35010a378a01dc00d007a00ec016803b001a016c04e80af00960144060800d010201dc143800717dd012e057803b001a016c05280830aa201e414c8157036e012a041c03b015e0034052809d010201dc1438bef1d26020c00182c2815f02bc006803b00b60ad40c740af91aa00ec006805b014a02bc04a80b10a2e0332058c03b001a016c29840af8076003402d80af018e004405d40af8076003402d805109ed020e01f87710c86037424f838506d60c2c52680828077029404e803b00a23a3c057803910363aa2057c0af0076003401a8eaf0a6a1794083403b813a0034057803505ae02d40408f51007e1ebc0528eab0076057c190812f016100ee04e80a5015e003401a82d7016a3abc755803b19e23aa42a88ead017a03946ac40bd8646041201dc03b01920234084865905b502d600680af006a0b5c052809d1d5e3aac7478011007e33c4782808d00ea066c0af81951d5206dc2a883ad0f2102be05e800c814b00540528e9a80ef01dc00640a9801a00f40eb40a5856a005418686bc813f0984057409d801a15342a58015087e14b4110409581520032046c1151f2501de03f85b5007d01d62f08074801b07dc3e1800d1c5101c661d800900d9003600a800d1c49007e04f8950801b02540618017015a027471380a5011a00341f883f3003e0e641d584c0803f0fc40e9815310a6007c33e8b5d05fe0194295401f8d0616842e4400d83a6214c23e8681003e10ac0388385001901c603b830a801b074c429800d00e1007e340801f001a0e64038408d802202b40288e2d1c6217840408f51008a1ddc04e8e27018602940a9885304b6074c00b88ff01a60c94046842b07e611f405a81ad0d460bcc038c5c907aa03bc03840d3833633647c981a91b8d025604a8e2281872f6404a8007000629aa04ac0ad012a018404a8323018631f40a9809d1c4e03a423e80df01a9025604a800317b1025640d80c318fa054c0d680ad012a01147b2809d1c4e38ac190870f08ad025671580c318fa054c0cd809d1c4e0c8407880f9012a3d4440180d281f30274713832101e230ec0008bd881e313bc06f40d5835a30ea069c1ad035230ca061c09d1c4e0e3407d80d2815b151471585490aa238ba04ec09d03ee38a40fb82b51b1607dc061407985a605d40f38078813b1f0c1eb84850099013e4bd804f1c8102362a2810a809f153402740758f5201fa035c02701310156699800b1a89011e6ad8037802a355a016c0630131007640d801c805700f401b8dca803b01ac00a8055008e00d400e839d05060234015800b1bb6378c6ef8bd11b9600b40868c3480ab01ac00e839d0506005402a802b1c52388c715807517b2027407883f507ee0064716409d9c56150c7178733034e110c1c08350803b01ac00a8055003a144a03ac0151c52035403a87d11c5902360358055002a00f4289406b80aa00ac046806b1c4a388c1e28e2a811b01540468e25007a00d46ee408d80d601540158e291c4638ac04e8e27011a30ec00489d4811b0c84714837101be023423e807501aa1aac5b68e2c813b) (ReplayFast.packedGroup 5 0xf404c81d3068e000c006803d013201640e9801d005a3804191801106e20bac0538765070a1ebc2e3844b0b9a139c703401d8646004400e80d7003a0c8c1f28480803b0f84006832307b6017200dc0030d0900561f383e101550046001814e8013000c02b8013001600241708014801300540088009084e07c2004c0090006006c6288003002a006c00685470a96028400e80db003f000c753401d8006009c06d8019001a00d42a3803d050632445f68eb102ba10246ad8053011e066c04f802e8037005400c80db0122003401a85470a9620046ac8c211ac6358423f840901c2357a00cc00d007a01aa00ac0130676000c1a780138f86000c714400780060fea002c209080a1e743a64003800a00c4002801502220f5c023814300060024044806c8007000c0028015022239546ee80071d1a00cc0128e9a800b004c00a8003005600746df801f1c5e15240038e230032001400d401f80260054001802b003a0d046df401980260054001802b003a36fc29c80190de22c0a00ec1110225004e009800b003a001c0018e530a9a206c01c8e5a803b00640018b1f11aa0cfa009c12d022602b440d812d0226006400180131606235401b4013800e04b40898e2b0072388a003c0070026014400c8003003e00a400e81e8805300442a6800b1cc233845ed8e5d02ba01d200fc031003b004c09680868027007400f80130225007e00e80150222377200ec1e9000600540154019803a00640088029081e006400e801f006a017a014c01901b2007e07980198032044400c803d003a000c26c805480372f6403080308033010c00e8019003600d452381fa803700640218003002a00ac6e040198086007400c82d3005e08bc001800b0249006601a8043003619bc7138049003a07ec00c8e2d002a389401480351c5e177c00f401b808600d4215801b05a6389a014c0150a823e04014401b806a010c00e81fb00920064716801b1f02150401d8015003e389200dc01500f6177c0478d37011634f200cc0190a3a10340ed85070096006c713404b8032103434c886f093a0dec032401b86a6006a024c01d03f6154401a8043002a023c1698e271a6e34f40e280fa8087000c00a82d30226355c74d8e8d1caa377440680328077177c7174037867e002c71885e11c5900a61cb804e803700a401b801b002a00ec021800f1bba044c0058dbe808700ec1dd803d08e2040a01dc015025a00ec3dd8113013500ee0968051002a002c01d8e2302263a3201dc00b0012246404b812d002a00cc08980711c620f8c05c88d51c5d00ce0968015006231340b28032803700dc0148051000600ec05b89190012))) (q (q (ReplayFast.packedGroup 4 0x11a00bc003001a005c01a8005000e046403b8017800a006400340058006003401e830306460074002802d013238040e9805902a6007c1c285c7002e0dc41a340178006005c172803d0286112c2d18e0701fe05f40b08958803f000c006803d000a02640a9801d005a38041918011035a30dc1b880a6800b009400e8323002200340ae801f05620b0403486e50ede1de425886dd1e6e3d74011858f0262226c232823d0be209fc002401f800600340ae8035004a00741918011070a00a4176836b06ca007c38f803f0b1e04c42f8827f004208ac075876f04721b741f4820900460be45b38b630e9211941c587e280430c8c01482ed0962004401f871f0b1e00840ae80cb028e1cc43708446804317c40ae801101a2008c37086dd0e621dbc073889b13020a7c11c861d08b2135c013401f870a0c8c006801d004a00a4176836b06ca12c41d7815d00221dc436f8f051302158c011802101ce226c22c84d7018a078c015812306e2007a015c00315f100a60ae832300221d943b68f650ee21b7c7828f51008a2604011889b0b1e04c42f8845909ae028c062823d0c3a09fc21e87830411009600e83230022003401289e502ba035c50784150eca135c36f8f050046039c44d845f018a08f414f861d004f10f411386d90f490096001801d001a) (ReplayFast.packedGroup 3 0x54c429806303a6066c00b82a105f200041268371002a1e8400c40178006004442981d3001a00d40048081050e005c00cc0731d61005e00680110012020414380911aba003442981d3006a01ca008c01700221e5400b800d0082001c2978801002e003401a80090a2e024c5f880f706d60d9c2eb852d079d005e0018011001a0104003803517da3a9c29780931d6100460018041000e003401a8009002232440ea8003071a003401a80bf06e229ec14a851709a500464d58ac30ae100260018011000e098c0048bec800b006c00b8005001300243584017802e006a00ac0e306e20052002c003000a005c0048cf30112)) (q (ReplayFast.packedGroup 1 0x12000c0030002047a002c0030cb9000600d80050006003401e8009000e02646f08bd100c600046ef80151869001e0018009001a00d402080070022) (ReplayFast.packedGroup 0 0x300160002001c013000a000c0264005801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28140 : (runProg 6 (evenMask 217) (s28140,get4 s28140 0) p28140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 24] [15] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6249 := (m.poolC false [10, 24] [15] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h66 h75 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s28140 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3868,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1307,Z5781,Z1307,Z1307⟩,⟨Z2155,Z6855,Z2155,Z2155⟩,⟨(R Z2971 u50 50),Z7539,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z400,Z4927,Z400,Z400⟩,⟨(R u32 Z1531 32),Z6042,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2314,Z7101,Z2314,Z2314⟩,⟨Z3147,Z7670,Z3147,Z3147⟩⟩,⟨⟨Z702,Z5166,Z702,Z702⟩,⟨(R Z1759 u97 97),(R Z6288 u75 75),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2471 48),Z7254,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3403⟩,⟨⟨Z1040,Z5415,Z1040,Z1040⟩,⟨(R u118 Z1969 118),Z6576,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2664,(R Z7397 u75 75),Z2664,Z2664⟩,Z3656⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4741,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1370,Z5837,Z1370,Z1370⟩,⟨Z2182,(R (R (R Z6921 u25 25) u75 75) u89 89),Z2182,Z2182⟩,⟨Z3021,Z7577,Z3021,Z3021⟩⟩,⟨⟨Z472,Z4994,Z472,Z472⟩,⟨(R u32 Z1579 32),Z6104,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2340,(R Z7174 u75 75),Z2340,Z2340⟩,⟨Z3207,(R (R Z7702 u25 25) u89 89),Z3207,Z3207⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5248,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1821,Z6368,Z1821,Z1821⟩,⟨(R u49 Z2495 49),(R Z7301 u75 75),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3491⟩,⟨⟨Z1101,Z5582,Z1101,Z1101⟩,⟨Z2018,Z6668,Z2018,Z2018⟩,⟨(R u118 Z2775 118),Z7433,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4789,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1425 32),Z5866,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2218,Z6970,Z2218,Z2218⟩,⟨Z3075,Z7603,Z3075,Z3075⟩⟩,⟨⟨Z518,Z5043,Z518,Z518⟩,⟨(R u32 Z1640 32),Z6184,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2377 112),Z7205,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7731 u25 25) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z931 u81 81),Z5312,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1853,(R (R Z6452 u25 25) u89 89),Z1853,Z1853⟩,⟨Z2575,(R Z7330 u75 75),Z2575,Z2575⟩,Z3525⟩,⟨⟨Z1175,Z5671,Z1175,Z1175⟩,⟨(R u48 Z2050 48),(R Z6773 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2833 119),Z7491,(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3773⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4864,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1500,Z5974,Z1500,Z1500⟩,⟨(R u48 Z2253 48),Z7015,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3108,(R (R Z7642 u25 25) u89 89),Z3108,Z3108⟩⟩,⟨⟨Z621,Z5081,Z621,Z621⟩,⟨(R u96 Z1657 96),(R Z6240 u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2428 112),(R (R Z7227 u25 25) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3357,Z7781,Z3357,Z3357⟩⟩,⟨⟨Z999,Z5379,Z999,Z999⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z6504 u25 25) u89 89),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u113 Z2617 113),(R (R (R Z7351 u25 25) u75 75) u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3620⟩,⟨⟨(R u32 Z1206 32),Z5744,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u9 Z2093 9),Z6821,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R u49 Z2898 49),(R (R Z7515 u25 25) u89 89),(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z3873,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨(R Z1330 u25 25),Z5785,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2162,Z6862,Z2162,Z2162⟩,⟨Z2991,Z7549,Z2991,Z2991⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4931,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R u32 Z1535 32),Z6054,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2326,Z7109,Z2326,Z2326⟩,⟨(R (R Z3157 u117 117) u121 121),Z7685,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z721,Z5179,Z721,Z721⟩,⟨(R (R Z1789 u3 3) u33 33),(R (R Z6306 u25 25) u89 89),(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u112 Z2475 112),Z7265,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3436⟩,⟨⟨Z1046,Z5488,Z1046,Z1046⟩,⟨Z1984,Z6600,Z1984,Z1984⟩,⟨Z2675,Z7411,Z2675,Z2675⟩,Z3663⟩⟩,⟨⟨⟨(R u66 Z181 66),Z4749,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨Z1395,Z5842,Z1395,Z1395⟩,⟨Z2188,Z6933,Z2188,Z2188⟩,⟨Z3033,(R (R Z7581 u25 25) u89 89),Z3033,Z3033⟩⟩,⟨⟨Z498,Z5014,Z498,Z498⟩,⟨(R u96 Z1599 96),Z6122,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2344,(R Z7178 u75 75),Z2344,Z2344⟩,⟨(R Z3235 u55 55),(R (R Z7706 u25 25) u89 89),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5269,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1834,Z6396,Z1834,Z1834⟩,⟨(R u113 Z2506 113),(R (R (R Z7309 u25 25) u75 75) u89 89),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3498⟩,⟨⟨(R u118 Z1128 118),Z5597,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u119 Z2022 119),Z6712,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u118 Z2780 118),(R (R Z7437 u25 25) u89 89),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3756⟩⟩,⟨⟨⟨(R u66 Z286 66),Z4798,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R u32 Z1432 32),Z5871,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2229,Z6981,Z2229,Z2229⟩,⟨Z3086,Z7612,Z3086,Z3086⟩⟩,⟨⟨(R u9 Z525 9),Z5053,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨(R u96 Z1645 96),(R (R Z6190 u25 25) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2387 112),Z7212,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3320,Z7747,Z3320,Z3320⟩⟩,⟨⟨(R (R Z962 u3 3) u17 17),Z5360,(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1866,Z6462,Z1866,Z1866⟩,⟨(R u49 Z2589 49),(R Z7334 u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3566⟩,⟨⟨(R u119 Z1184 119),Z5701,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u112 Z2065 112),Z6784,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7499,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,Z3797⟩⟩,⟨⟨⟨Z346,Z4892,Z346,Z346⟩,⟨Z1507,Z5990,Z1507,Z1507⟩,⟨(R u48 Z2261 48),Z7041,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3114,Z7646,Z3114,Z3114⟩⟩,⟨⟨Z628,Z5105,Z628,Z628⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6248 u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2432 112),Z7235,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3375,Z7801,Z3375,Z3375⟩⟩,⟨⟨Z1019,Z5393,Z1019,Z1019⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z6508 u25 25) u89 89),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z2636,(R Z7359 u75 75),Z2636,Z2636⟩,Z3637⟩,⟨⟨(R u32 Z1215 32),Z5751,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R Z2104 u33 33),(R (R Z6830 u25 25) u89 89),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u49 Z2910 49),(R (R Z7521 u25 25) u89 89),(R u49 Z2910 49),(R u49 Z2910 49)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z3877,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨(R Z1354 u89 89),Z5801,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2167,(R (R Z6890 u25 25) u89 89),Z2167,Z2167⟩,⟨(R Z2995 u121 121),Z7555,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4946,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u96 Z1549 96),Z6062,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2332,(R (R Z7121 u25 25) u89 89),Z2332,Z2332⟩,⟨(R Z3179 u54 54),(R (R Z7690 u25 25) u89 89),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z749,Z5189,Z749,Z749⟩,⟨(R Z1812 u97 97),Z6312,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2479 112),Z7281,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3452⟩,⟨⟨Z1070,Z5520,Z1070,Z1070⟩,⟨(R u119 Z2006 119),Z6624,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2679,Z7417,Z2679,Z2679⟩,Z3672⟩⟩,⟨⟨⟨Z186,Z4760,Z186,Z186⟩,⟨(R (R Z1409 u75 75) u89 89),Z5849,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2203,Z6945,Z2203,Z2203⟩,⟨(R Z3046 u121 121),(R (R Z7587 u25 25) u89 89),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u66 Z502 66),Z5019,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨(R u96 Z1603 96),Z6132,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2359 48),Z7189,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u119 Z3252 119),(R (R Z7712 u25 25) u89 89),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5279,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1844,Z6412,Z1844,Z1844⟩,⟨(R u113 Z2551 113),(R Z7320 u75 75),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3505⟩,⟨⟨(R u118 Z1140 118),Z5635,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u48 Z2035 48),Z6749,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R (R Z7443 u25 25) u89 89),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3761⟩⟩,⟨⟨⟨Z293,Z4818,Z293,Z293⟩,⟨(R u96 Z1450 96),Z5956,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2239 u75 75),(R (R Z6985 u25 25) u89 89),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3098,Z7621,Z3098,Z3098⟩⟩,⟨⟨Z588,Z5059,Z588,Z588⟩,⟨(R u96 Z1649 96),Z6200,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2402 48),Z7217,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,Z7766,Z3331,Z3331⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5369,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1870,Z6484,Z1870,Z1870⟩,⟨(R u113 Z2603 113),(R Z7340 u75 75),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3589⟩,⟨⟨(R u119 Z1189 119),Z5707,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u112 Z2073 112),(R (R Z6795 u25 25) u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2864 u54 54) u55 55),Z7505,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z3827⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4903,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1514 u89 89),Z6008,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2275 112),(R (R (R Z7057 u25 25) u75 75) u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3120,Z7653,Z3120,Z3120⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5132,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6254 u75 75),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2436 112),(R (R Z7240 u25 25) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3385,Z7817,Z3385,Z3385⟩⟩,⟨⟨Z1024,Z5404,Z1024,Z1024⟩,⟨Z1931,(R (R Z6532 u25 25) u89 89),Z1931,Z1931⟩,⟨Z2646,(R Z7367 u75 75),Z2646,Z2646⟩,Z3644⟩,⟨⟨(R u96 Z1229 96),Z5768,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z6836 u25 25) u89 89),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2956,Z7528,Z2956,Z2956⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨Z158,Z3881,Z158,Z158⟩,⟨(R Z1358 u89 89),Z5817,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2171,Z6911,Z2171,Z2171⟩,⟨Z3006,(R (R Z7567 u25 25) u89 89),Z3006,Z3006⟩⟩,⟨⟨(R u9 Z460 9),Z4971,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1560 96),Z6078,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2336,(R (R Z7127 u25 25) u89 89),Z2336,Z2336⟩,⟨(R u118 Z3189 118),(R (R Z7696 u25 25) u89 89),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z773 u75 75),Z5213,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R Z1817 u67 67) u97 97),Z6356,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u112 Z2483 112),(R Z7293 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3458⟩,⟨⟨(R (R (R Z1094 u69 69) u81 81) u117 117),Z5551,(R (R (R Z1094 u69 69) u81 81) u117 117),(R (R (R Z1094 u69 69) u81 81) u117 117)⟩,⟨(R u119 Z2013 119),Z6647,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u49 Z2700 49),(R (R Z7423 u25 25) u89 89),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3708⟩⟩,⟨⟨⟨Z261,Z4774,Z261,Z261⟩,⟨(R u32 Z1414 32),Z5859,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2208,Z6958,Z2208,Z2208⟩,⟨Z3052,Z7596,Z3052,Z3052⟩⟩,⟨⟨(R Z508 u73 73),Z5032,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u96 Z1607 96),Z6164,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2363 48),Z7196,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7720 u25 25) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u66 Z921 66),Z5297,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨Z1848,Z6444,Z1848,Z1848⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z7324 u75 75),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3517⟩,⟨⟨Z1149,Z5651,Z1149,Z1149⟩,⟨(R u48 Z2044 48),(R Z6766 u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2820 119),Z7460,(R u119 Z2820 119),(R u119 Z2820 119)⟩,Z3765⟩⟩,⟨⟨⟨Z309,Z4860,Z309,Z309⟩,⟨Z1463,Z5964,Z1463,Z1463⟩,⟨(R u48 Z2243 48),(R (R Z6991 u25 25) u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3104,(R (R Z7636 u25 25) u89 89),Z3104,Z3104⟩⟩,⟨⟨(R Z614 u75 75),Z5065,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1653 96),Z6210,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2408 48),Z7221,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3339,Z7775,Z3339,Z3339⟩⟩,⟨⟨Z990,Z5373,Z990,Z990⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6500 u25 25) u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R (R (R Z7345 u25 25) u75 75) u89 89),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3615⟩,⟨⟨(R u119 Z1193 119),Z5715,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2086,(R (R Z6807 u25 25) u89 89),Z2086,Z2086⟩,⟨(R u119 (R u118 Z2869 118) 119),Z7511,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩,Z3831⟩⟩,⟨⟨⟨Z366,Z4912,Z366,Z366⟩,⟨(R u32 Z1520 32),Z6034,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2285 112),Z7081,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3131,Z7660,Z3131,Z3131⟩⟩,⟨⟨Z671,Z5151,Z671,Z671⟩,⟨(R u66 Z1753 66),(R Z6267 u75 75),(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u48 Z2461 48),(R (R Z7246 u25 25) u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3394,Z7831,Z3394,Z3394⟩⟩,⟨⟨Z1036,Z5411,Z1036,Z1036⟩,⟨(R u118 Z1956 118),Z6548,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R Z2650 u50 50),(R Z7385 u75 75),(R Z2650 u50 50),(R Z2650 u50 50)⟩,Z3651⟩,⟨⟨(R u96 Z1242 96),Z5772,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2145,Z6841,Z2145,Z2145⟩,⟨Z2965,Z7532,Z2965,Z2965⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z3869,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨Z1322,Z5782,Z1322,Z1322⟩,⟨Z2156,Z6857,Z2156,Z2156⟩,⟨Z2986,Z7543,Z2986,Z2986⟩⟩,⟨⟨Z403,Z4928,Z403,Z403⟩,⟨(R u32 Z1532 32),Z6046,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2315,Z7105,Z2315,Z2315⟩,⟨(R (R Z3152 u117 117) u121 121),Z7671,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z704,Z5168,Z704,Z704⟩,⟨Z1765,Z6294,Z1765,Z1765⟩,⟨(R u112 Z2472 112),Z7255,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3410⟩,⟨⟨Z1041,Z5416,Z1041,Z1041⟩,⟨Z1972,Z6580,Z1972,Z1972⟩,⟨Z2668,(R (R Z7400 u25 25) u89 89),Z2668,Z2668⟩,Z3658⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4742,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1379,Z5839,Z1379,Z1379⟩,⟨Z2183,(R Z6922 u75 75),Z2183,Z2183⟩,⟨Z3023,(R (R Z7578 u25 25) u89 89),Z3023,Z3023⟩⟩,⟨⟨Z475,Z5000,Z475,Z475⟩,⟨(R u32 Z1580 32),(R Z6106 u75 75),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2341,(R Z7175 u75 75),Z2341,Z2341⟩,⟨Z3211,(R (R Z7703 u25 25) u89 89),Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5249,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1822,Z6372,Z1822,Z1822⟩,⟨(R u49 Z2496 49),(R Z7306 u75 75),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3493⟩,⟨⟨Z1112,Z5583,Z1112,Z1112⟩,⟨(R u119 Z2019 119),Z6672,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u118 Z2776 118),(R (R Z7434 u25 25) u89 89),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4791,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1426 32),Z5867,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2223,(R (R Z6971 u25 25) u89 89),Z2223,Z2223⟩,⟨Z3077,Z7605,Z3077,Z3077⟩⟩,⟨⟨Z519,Z5045,Z519,Z519⟩,⟨(R u32 Z1642 32),Z6186,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2378 112),Z7206,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7732 u25 25) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z936,Z5339,Z936,Z936⟩,⟨Z1854,Z6456,Z1854,Z1854⟩,⟨(R u49 Z2577 49),(R Z7331 u75 75),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3533⟩,⟨⟨Z1177,Z5687,Z1177,Z1177⟩,⟨(R u112 Z2058 112),Z6780,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7492,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩,Z3774⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4865,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1501,Z5976,Z1501,Z1501⟩,⟨(R u48 Z2254 48),Z7019,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3109,Z7643,Z3109,Z3109⟩⟩,⟨⟨Z622,Z5082,Z622,Z622⟩,⟨(R u96 Z1658 96),(R Z6242 u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2429 112),Z7228,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3359,Z7785,Z3359,Z3359⟩⟩,⟨⟨Z1005,Z5380,Z1005,Z1005⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z6505 u25 25) u89 89),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2628,(R (R (R Z7352 u25 25) u75 75) u89 89),Z2628,Z2628⟩,Z3632⟩,⟨⟨(R u32 Z1209 32),Z5747,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2095,Z6822,Z2095,Z2095⟩,⟨(R u49 Z2901 49),(R (R Z7516 u25 25) u89 89),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3874,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1349,Z5786,Z1349,Z1349⟩,⟨Z2164,Z6863,Z2164,Z2164⟩,⟨Z2992,Z7550,Z2992,Z2992⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4935,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1546 96),(R (R Z6057 u25 25) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2327,(R (R Z7118 u25 25) u89 89),Z2327,Z2327⟩,⟨Z3158,Z7687,Z3158,Z3158⟩⟩,⟨⟨Z723,Z5181,Z723,Z723⟩,⟨(R (R Z1791 u3 3) u33 33),(R (R Z6307 u25 25) u89 89),(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u112 Z2476 112),Z7275,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3437⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5497,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1988,Z6604,Z1988,Z1988⟩,⟨Z2676,(R (R Z7412 u25 25) u89 89),Z2676,Z2676⟩,Z3665⟩⟩,⟨⟨⟨(R u66 Z182 66),Z4751,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨Z1404,Z5845,Z1404,Z1404⟩,⟨Z2189,(R (R Z6935 u25 25) u89 89),Z2189,Z2189⟩,⟨Z3035,(R (R Z7582 u25 25) u89 89),Z3035,Z3035⟩⟩,⟨⟨(R u66 Z499 66),Z5015,(R u66 Z499 66),(R u66 Z499 66)⟩,⟨(R u96 Z1600 96),(R (R Z6125 u25 25) u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2345,(R Z7181 u75 75),Z2345,Z2345⟩,⟨(R u119 Z3248 119),(R (R Z7709 u25 25) u89 89),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5270,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1839,Z6400,Z1839,Z1839⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R Z7310 u75 75),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩,Z3500⟩,⟨⟨(R u118 Z1130 118),Z5614,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u119 Z2023 119),(R (R Z6720 u25 25) u89 89),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R (R Z7438 u25 25) u89 89),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3758⟩⟩,⟨⟨⟨Z288,Z4809,Z288,Z288⟩,⟨(R u96 Z1440 96),Z5872,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2236,(R (R Z6982 u25 25) u89 89),Z2236,Z2236⟩,⟨Z3087,Z7615,Z3087,Z3087⟩⟩,⟨⟨(R u9 Z528 9),Z5055,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨(R u96 Z1646 96),(R (R Z6191 u25 25) u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2388 112),Z7213,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3322,Z7748,Z3322,Z3322⟩⟩,⟨⟨Z967,Z5362,Z967,Z967⟩,⟨Z1867,Z6464,Z1867,Z1867⟩,⟨(R u49 Z2590 49),(R Z7335 u75 75),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3568⟩,⟨⟨Z1186,Z5702,Z1186,Z1186⟩,⟨(R u112 Z2067 112),Z6787,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 (R Z2839 u117 117) 119),(R (R Z7501 u25 25) u89 89),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4899,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1508,Z5992,Z1508,Z1508⟩,⟨(R u112 Z2269 112),(R (R Z7042 u25 25) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3115,Z7650,Z3115,Z3115⟩⟩,⟨⟨Z648,Z5107,Z648,Z648⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R (R Z6249 u25 25) u75 75) u89 89),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2433 112),Z7237,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3378,Z7802,Z3378,Z3378⟩⟩,⟨⟨Z1021,Z5395,Z1021,Z1021⟩,⟨Z1924,(R (R Z6512 u25 25) u89 89),Z1924,Z1924⟩,⟨Z2637,(R Z7361 u75 75),Z2637,Z2637⟩,Z3639⟩,⟨⟨(R u32 Z1216 32),Z5760,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2110,(R (R Z6831 u25 25) u89 89),Z2110,Z2110⟩,⟨(R Z2916 u25 25),Z7522,(R Z2916 u25 25),(R Z2916 u25 25)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3878,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨(R Z1355 u89 89),Z5813,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2168,Z6904,Z2168,Z2168⟩,⟨(R Z2996 u121 121),Z7564,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4957,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1556 96),Z6064,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2333,(R (R Z7122 u25 25) u89 89),Z2333,Z2333⟩,⟨Z3181,(R (R Z7691 u25 25) u89 89),Z3181,Z3181⟩⟩,⟨⟨Z764,Z5192,Z764,Z764⟩,⟨(R (R Z1813 u67 67) u97 97),Z6314,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2480 112),Z7290,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3454⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5543,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z2007,Z6632,Z2007,Z2007⟩,⟨Z2680,Z7420,Z2680,Z2680⟩,Z3677⟩⟩,⟨⟨⟨Z187,Z4761,Z187,Z187⟩,⟨(R (R Z1410 u75 75) u89 89),Z5851,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨Z2204,Z6946,Z2204,Z2204⟩,⟨(R Z3047 u121 121),Z7589,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u66 Z503 66),Z5028,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨(R u96 Z1604 96),Z6144,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2360 48),(R (R Z7191 u25 25) u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3260,(R (R Z7715 u25 25) u89 89),Z3260,Z3260⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5288,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1845,Z6414,Z1845,Z1845⟩,⟨(R u113 Z2552 113),(R (R (R Z7321 u25 25) u75 75) u89 89),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3506⟩,⟨⟨(R u118 Z1141 118),Z5647,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2038 48),Z6752,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z7447,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z3762⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4828,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1452 96),Z5958,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2240 u75 75),(R (R Z6986 u25 25) u89 89),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3099,(R (R Z7633 u25 25) u89 89),Z3099,Z3099⟩⟩,⟨⟨Z590,Z5061,Z590,Z590⟩,⟨(R u96 Z1650 96),Z6202,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2403 48),Z7218,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,Z7767,Z3333,Z3333⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5370,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1871,Z6488,Z1871,Z1871⟩,⟨(R u113 Z2604 113),(R Z7342 u75 75),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3591⟩,⟨⟨(R u119 Z1190 119),Z5712,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u112 Z2074 112),Z6796,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2865 u55 55),Z7506,(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4904,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R Z1515 u89 89),Z6020,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2279 112),(R Z7059 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3121,Z7654,Z3121,Z3121⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5137,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1749,(R Z6258 u75 75),Z1749,Z1749⟩,⟨(R u112 Z2437 112),(R (R Z7241 u25 25) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3388,Z7820,Z3388,Z3388⟩⟩,⟨⟨Z1025,Z5406,Z1025,Z1025⟩,⟨Z1937,Z6536,Z1937,Z1937⟩,⟨Z2647,(R Z7369 u75 75),Z2647,Z2647⟩,Z3645⟩,⟨⟨(R u96 Z1236 96),Z5769,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z6837 u25 25) u89 89),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2958,Z7529,Z2958,Z2958⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨Z159,Z3885,Z159,Z159⟩,⟨Z1359,Z5819,Z1359,Z1359⟩,⟨Z2172,Z6914,Z2172,Z2172⟩,⟨Z3009,Z7568,Z3009,Z3009⟩⟩,⟨⟨(R u9 Z465 9),Z4981,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨Z1572,Z6080,Z1572,Z1572⟩,⟨Z2337,Z7144,Z2337,Z2337⟩,⟨(R u118 Z3192 118),(R (R Z7697 u25 25) u89 89),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R Z775 u75 75),Z5225,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1818,(R (R Z6359 u25 25) u89 89),Z1818,Z1818⟩,⟨(R u112 Z2484 112),(R Z7294 u75 75),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3460⟩,⟨⟨Z1095,Z5562,Z1095,Z1095⟩,⟨(R u119 Z2015 119),Z6648,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u118 Z2771 118),Z7424,(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3710⟩⟩,⟨⟨⟨Z262,Z4775,Z262,Z262⟩,⟨(R u32 Z1418 32),Z5862,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2209,(R (R Z6960 u25 25) u89 89),Z2209,Z2209⟩,⟨Z3054,Z7597,Z3054,Z3054⟩⟩,⟨⟨(R u9 Z513 9),Z5036,(R u9 Z513 9),(R u9 Z513 9)⟩,⟨(R u96 Z1608 96),(R Z6170 u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2364 48),Z7201,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7721 u25 25) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u66 Z923 66),Z5301,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨Z1850,Z6448,Z1850,Z1850⟩,⟨(R u113 Z2556 113),(R Z7325 u75 75),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3519⟩,⟨⟨Z1154,Z5652,Z1154,Z1154⟩,⟨(R u48 Z2045 48),(R (R (R Z6768 u25 25) u75 75) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2823 119),Z7477,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3767⟩⟩,⟨⟨⟨Z310,Z4861,Z310,Z310⟩,⟨Z1466,(R Z5966 u75 75),Z1466,Z1466⟩,⟨(R u48 Z2247 48),Z7002,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3105,(R (R Z7637 u25 25) u89 89),Z3105,Z3105⟩⟩,⟨⟨(R Z616 u75 75),Z5067,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1654 96),Z6212,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2409 48),Z7224,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3341,Z7776,Z3341,Z3341⟩⟩,⟨⟨Z991,Z5374,Z991,Z991⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6501 u25 25) u89 89),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u119 (R u113 Z2614 113) 119),(R (R (R Z7346 u25 25) u75 75) u89 89),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3616⟩,⟨⟨Z1195,Z5716,Z1195,Z1195⟩,⟨(R u9 Z2087 9),(R (R Z6818 u25 25) u89 89),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R u119 (R u118 Z2870 118) 119),(R (R Z7512 u25 25) u89 89),(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩,Z3835⟩⟩,⟨⟨⟨Z377,Z4914,Z377,Z377⟩,⟨(R u32 Z1521 32),Z6036,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),(R (R Z7084 u25 25) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3134,Z7661,Z3134,Z3134⟩⟩,⟨⟨Z694,Z5153,Z694,Z694⟩,⟨Z1755,(R Z6268 u75 75),Z1755,Z1755⟩,⟨(R u48 Z2462 48),(R (R Z7247 u25 25) u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3395,Z7832,Z3395,Z3395⟩⟩,⟨⟨Z1037,Z5412,Z1037,Z1037⟩,⟨(R u118 Z1958 118),Z6560,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R Z2651 u50 50),(R Z7386 u75 75),(R Z2651 u50 50),(R Z2651 u50 50)⟩,Z3652⟩,⟨⟨(R u96 Z1244 96),Z5773,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2146,Z6848,Z2146,Z2146⟩,⟨(R Z2967 u50 50),Z7533,(R Z2967 u50 50),(R Z2967 u50 50)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3870,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1325,Z5783,Z1325,Z1325⟩,⟨Z2159,Z6860,Z2159,Z2159⟩,⟨Z2988,Z7545,Z2988,Z2988⟩⟩,⟨⟨Z404,Z4929,Z404,Z404⟩,⟨(R u32 Z1533 32),Z6048,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2318,Z7106,Z2318,Z2318⟩,⟨(R (R Z3153 u117 117) u121 121),Z7672,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z706,Z5172,Z706,Z706⟩,⟨(R (R Z1787 u3 3) u33 33),Z6298,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2473 112),Z7262,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3433⟩,⟨⟨Z1042,Z5417,Z1042,Z1042⟩,⟨Z1977,Z6592,Z1977,Z1977⟩,⟨Z2670,Z7404,Z2670,Z2670⟩,Z3660⟩⟩,⟨⟨⟨(R u66 Z179 66),Z4743,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨Z1380,Z5840,Z1380,Z1380⟩,⟨Z2184,(R Z6923 u75 75),Z2184,Z2184⟩,⟨Z3025,(R (R Z7579 u25 25) u89 89),Z3025,Z3025⟩⟩,⟨⟨(R u66 Z496 66),Z5001,(R u66 Z496 66),(R u66 Z496 66)⟩,⟨(R u32 Z1581 32),(R Z6108 u75 75),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2342,(R Z7176 u75 75),Z2342,Z2342⟩,⟨Z3223,(R (R Z7704 u25 25) u89 89),Z3223,Z3223⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5250,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1828,Z6380,Z1828,Z1828⟩,⟨(R u49 Z2499 49),(R Z7307 u75 75),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3495⟩,⟨⟨(R Z1121 u54 54),Z5585,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u119 Z2020 119),Z6704,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u118 Z2777 118),(R (R Z7435 u25 25) u89 89),(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3724⟩⟩,⟨⟨⟨(R u66 Z284 66),Z4793,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨(R u32 Z1430 32),Z5869,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2226,Z6974,Z2226,Z2226⟩,⟨Z3078,Z7606,Z3078,Z3078⟩⟩,⟨⟨Z522,Z5046,Z522,Z522⟩,⟨(R u96 Z1643 96),Z6188,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2385 112),Z7208,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7734,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z5353,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1860,Z6458,Z1860,Z1860⟩,⟨(R u49 Z2578 49),(R (R (R Z7332 u25 25) u75 75) u89 89),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3563⟩,⟨⟨(R u119 Z1178 119),Z5692,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u112 Z2061 112),Z6781,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z7494,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩,Z3793⟩⟩,⟨⟨⟨Z334,Z4866,Z334,Z334⟩,⟨Z1502,Z5980,Z1502,Z1502⟩,⟨(R u48 Z2255 48),Z7021,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3111,Z7644,Z3111,Z3111⟩⟩,⟨⟨(R u9 Z624 9),Z5086,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1712,(R Z6246 u75 75),Z1712,Z1712⟩,⟨(R u112 Z2430 112),Z7229,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3372,Z7786,Z3372,Z3372⟩⟩,⟨⟨Z1015,Z5381,Z1015,Z1015⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R Z6506 u25 25) u89 89),(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨Z2634,(R Z7355 u75 75),Z2634,Z2634⟩,Z3633⟩,⟨⟨(R u32 Z1210 32),Z5748,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u9 Z2099 9),Z6828,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R u49 Z2904 49),(R (R Z7519 u25 25) u89 89),(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3875,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1352,Z5787,Z1352,Z1352⟩,⟨Z2165,Z6866,Z2165,Z2165⟩,⟨(R Z2993 u121 121),Z7551,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4936,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1547 96),(R (R Z6058 u25 25) u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2328,(R (R Z7119 u25 25) u89 89),Z2328,Z2328⟩,⟨Z3165,(R (R Z7688 u25 25) u89 89),Z3165,Z3165⟩⟩,⟨⟨Z724,Z5182,Z724,Z724⟩,⟨Z1796,(R (R Z6308 u25 25) u89 89),Z1796,Z1796⟩,⟨(R u112 Z2477 112),Z7277,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3439⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5505,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1990,Z6608,Z1990,Z1990⟩,⟨Z2677,Z7413,Z2677,Z2677⟩,Z3668⟩⟩,⟨⟨⟨(R u66 Z183 66),Z4752,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5846,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2193,Z6937,Z2193,Z2193⟩,⟨Z3044,(R (R Z7585 u25 25) u89 89),Z3044,Z3044⟩⟩,⟨⟨(R u66 Z500 66),Z5017,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨(R u96 Z1601 96),(R (R Z6126 u25 25) u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2350 48),(R Z7182 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3250,(R (R Z7710 u25 25) u89 89),Z3250,Z3250⟩⟩,⟨⟨Z883,Z5273,Z883,Z883⟩,⟨Z1841,(R (R Z6408 u25 25) u89 89),Z1841,Z1841⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z7313 u75 75),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3501⟩,⟨⟨(R u118 Z1131 118),Z5616,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2025,(R (R Z6737 u25 25) u89 89),Z2025,Z2025⟩,⟨(R u118 (R Z2782 u117 117) 118),(R (R Z7441 u25 25) u89 89),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z3759⟩⟩,⟨⟨⟨Z289,Z4812,Z289,Z289⟩,⟨(R u96 Z1444 96),Z5930,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2237 u75 75),(R (R Z6983 u25 25) u89 89),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3092,Z7616,Z3092,Z3092⟩⟩,⟨⟨Z531,Z5056,Z531,Z531⟩,⟨(R u96 Z1647 96),(R (R Z6192 u25 25) u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2389 112),Z7215,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3326,Z7751,Z3326,Z3326⟩⟩,⟨⟨Z971,Z5363,Z971,Z971⟩,⟨Z1868,Z6468,Z1868,Z1868⟩,⟨(R u49 Z2591 49),(R Z7336 u75 75),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3569⟩,⟨⟨(R u119 Z1187 119),Z5704,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u112 Z2070 112),Z6790,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2840,Z7503,Z2840,Z2840⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4900,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1512,Z5996,Z1512,Z1512⟩,⟨(R u112 Z2273 112),(R Z7055 u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3117,Z7651,Z3117,Z3117⟩⟩,⟨⟨Z654,Z5109,Z654,Z654⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z6250 u25 25) u75 75) u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2434 112),(R (R Z7238 u25 25) u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3380,Z7807,Z3380,Z3380⟩⟩,⟨⟨Z1022,Z5397,Z1022,Z1022⟩,⟨Z1925,(R (R Z6524 u25 25) u89 89),Z1925,Z1925⟩,⟨Z2638,(R Z7363 u75 75),Z2638,Z2638⟩,Z3641⟩,⟨⟨(R u32 Z1219 32),Z5761,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z6832 u25 25) u89 89),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2946,Z7524,Z2946,Z2946⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z3879,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨(R Z1356 u89 89),Z5815,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2169,(R (R Z6906 u25 25) u89 89),Z2169,Z2169⟩,⟨(R Z2997 u121 121),Z7565,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨(R (R u9 Z429 9) u25 25),Z4960,(R (R u9 Z429 9) u25 25),(R (R u9 Z429 9) u25 25)⟩,⟨(R u96 Z1558 96),Z6066,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2334,(R (R Z7125 u25 25) u89 89),Z2334,Z2334⟩,⟨(R Z3182 u54 54),(R (R Z7694 u25 25) u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z765,Z5196,Z765,Z765⟩,⟨(R (R Z1814 u67 67) u97 97),Z6322,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2481 112),Z7291,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3455⟩,⟨⟨(R (R (R Z1091 u69 69) u81 81) u117 117),Z5544,(R (R (R Z1091 u69 69) u81 81) u117 117),(R (R (R Z1091 u69 69) u81 81) u117 117)⟩,⟨(R u119 Z2009 119),Z6644,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u49 Z2698 49),Z7421,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3704⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4769,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1411 u75 75),Z5852,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2205,(R (R Z6948 u25 25) u89 89),Z2205,Z2205⟩,⟨(R Z3048 u121 121),Z7590,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z504,Z5029,Z504,Z504⟩,⟨(R u96 Z1605 96),Z6148,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2361 48),Z7192,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3264,(R (R Z7716 u25 25) u89 89),Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5290,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1846,Z6428,Z1846,Z1846⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z7322 u75 75),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3510⟩,⟨⟨Z1142,Z5649,Z1142,Z1142⟩,⟨(R u48 Z2039 48),(R (R Z6753 u25 25) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2818 119),Z7455,(R u119 Z2818 119),(R u119 Z2818 119)⟩,Z3763⟩⟩,⟨⟨⟨Z300,Z4837,Z300,Z300⟩,⟨(R u96 Z1457 96),Z5960,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2241 u75 75),(R (R Z6989 u25 25) u89 89),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3101,(R (R Z7634 u25 25) u89 89),Z3101,Z3101⟩⟩,⟨⟨Z591,Z5063,Z591,Z591⟩,⟨(R u96 Z1651 96),Z6204,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2405 48),Z7219,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3335,Z7768,Z3335,Z3335⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5371,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1874,Z6492,Z1874,Z1874⟩,⟨(R u113 Z2605 113),(R (R (R Z7343 u25 25) u75 75) u89 89),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3613⟩,⟨⟨Z1191,Z5713,Z1191,Z1191⟩,⟨(R u112 Z2076 112),Z6797,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2866 u54 54),Z7509,(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3829⟩⟩,⟨⟨⟨Z353,Z4909,Z353,Z353⟩,⟨(R Z1517 u89 89),Z6024,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u112 Z2280 112),(R (R Z7071 u25 25) u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3126,Z7658,Z3126,Z3126⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5149,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1750,(R Z6260 u75 75),Z1750,Z1750⟩,⟨(R u48 Z2457 48),(R (R Z7242 u25 25) u89 89),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3390,Z7821,Z3390,Z3390⟩⟩,⟨⟨Z1031,Z5408,Z1031,Z1031⟩,⟨(R Z1950 u54 54),Z6540,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2648,(R Z7370 u75 75),Z2648,Z2648⟩,Z3647⟩,⟨⟨(R u96 Z1238 96),Z5770,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2136,(R (R Z6838 u25 25) u89 89),Z2136,Z2136⟩,⟨Z2959,Z7530,Z2959,Z2959⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨Z160,Z4733,Z160,Z160⟩,⟨Z1360,Z5833,Z1360,Z1360⟩,⟨Z2176,(R Z6919 u75 75),Z2176,Z2176⟩,⟨Z3015,Z7569,Z3015,Z3015⟩⟩,⟨⟨(R u9 Z469 9),Z4992,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u32 Z1573 32),Z6092,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2338,Z7161,Z2338,Z2338⟩,⟨(R u118 Z3193 118),(R (R Z7698 u25 25) u89 89),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5226,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1819,Z6362,Z1819,Z1819⟩,⟨(R u112 Z2485 112),(R (R (R Z7296 u25 25) u75 75) u89 89),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3488⟩,⟨⟨Z1096,Z5564,Z1096,Z1096⟩,⟨Z2016,Z6652,Z2016,Z2016⟩,⟨(R u118 Z2772 118),Z7425,(R u118 Z2772 118),(R u118 Z2772 118)⟩,Z3713⟩⟩,⟨⟨⟨Z263,Z4776,Z263,Z263⟩,⟨(R u32 Z1419 32),Z5864,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2212,Z6965,Z2212,Z2212⟩,⟨Z3056,Z7598,Z3056,Z3056⟩⟩,⟨⟨(R u9 Z515 9),Z5038,(R u9 Z515 9),(R u9 Z515 9)⟩,⟨(R u32 Z1636 32),(R Z6172 u75 75),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2375 112),Z7203,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7722 u25 25) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u66 Z926 66),Z5309,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨Z1851,(R (R Z6449 u25 25) u89 89),Z1851,Z1851⟩,⟨(R u113 Z2557 113),(R Z7326 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3521⟩,⟨⟨Z1159,Z5668,Z1159,Z1159⟩,⟨(R u48 Z2047 48),(R Z6769 u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2830 119),Z7478,(R u119 Z2830 119),(R u119 Z2830 119)⟩,Z3769⟩⟩,⟨⟨⟨Z320,Z4862,Z320,Z320⟩,⟨Z1486,(R Z5968 u75 75),Z1486,Z1486⟩,⟨(R u48 Z2248 48),Z7008,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3106,(R (R Z7640 u25 25) u89 89),Z3106,Z3106⟩⟩,⟨⟨Z617,Z5078,Z617,Z617⟩,⟨(R u96 Z1655 96),Z6224,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2410 48),Z7225,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3351,Z7779,Z3351,Z3351⟩⟩,⟨⟨Z992,Z5376,Z992,Z992⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6502 u25 25) u89 89),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2615 113),(R (R (R Z7347 u25 25) u75 75) u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3617⟩,⟨⟨Z1201,Z5733,Z1201,Z1201⟩,⟨Z2089,Z6819,Z2089,Z2089⟩,⟨(R u118 Z2879 118),(R (R Z7513 u25 25) u89 89),(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3839⟩⟩,⟨⟨⟨Z378,Z4915,Z378,Z378⟩,⟨(R u32 Z1522 32),(R Z6038 u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R (R Z7096 u25 25) u89 89),Z2295,Z2295⟩,⟨Z3135,Z7665,Z3135,Z3135⟩⟩,⟨⟨Z695,Z5155,Z695,Z695⟩,⟨(R u66 Z1756 66),(R Z6270 u75 75),(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u48 Z2465 48),Z7248,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3397,Z7841,Z3397,Z3397⟩⟩,⟨⟨Z1038,Z5413,Z1038,Z1038⟩,⟨(R u118 Z1960 118),Z6564,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R Z2652 u50 50),(R Z7395 u75 75),(R Z2652 u50 50),(R Z2652 u50 50)⟩,Z3653⟩,⟨⟨(R u96 Z1245 96),Z5775,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2150,Z6849,Z2150,Z2150⟩,⟨(R Z2968 u50 50),Z7537,(R Z2968 u50 50),(R Z2968 u50 50)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3872,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1327,Z5784,Z1327,Z1327⟩,⟨Z2161,Z6861,Z2161,Z2161⟩,⟨Z2989,Z7546,Z2989,Z2989⟩⟩,⟨⟨Z405,Z4930,Z405,Z405⟩,⟨(R u32 Z1534 32),Z6050,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2320,(R (R Z7107 u25 25) u89 89),Z2320,Z2320⟩,⟨(R (R Z3156 u117 117) u121 121),Z7677,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z720,Z5174,Z720,Z720⟩,⟨(R (R Z1788 u3 3) u33 33),(R (R Z6305 u25 25) u89 89),(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u112 Z2474 112),Z7264,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3434⟩,⟨⟨Z1044,Z5430,Z1044,Z1044⟩,⟨Z1978,Z6596,Z1978,Z1978⟩,⟨Z2671,Z7405,Z2671,Z2671⟩,Z3661⟩⟩,⟨⟨⟨(R u66 Z180 66),Z4745,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨(R Z1383 u25 25),Z5841,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2185,(R Z6931 u75 75),Z2185,Z2185⟩,⟨Z3030,(R (R Z7580 u25 25) u89 89),Z3030,Z3030⟩⟩,⟨⟨Z497,Z5013,Z497,Z497⟩,⟨(R u32 Z1582 32),Z6116,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2343,(R (R (R Z7177 u25 25) u75 75) u89 89),Z2343,Z2343⟩,⟨Z3234,(R (R Z7705 u25 25) u89 89),Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5256,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1832,Z6392,Z1832,Z1832⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R Z7308 u75 75),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,Z3496⟩,⟨⟨(R u118 Z1125 118),Z5586,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z2021,Z6708,Z2021,Z2021⟩,⟨(R u118 Z2779 118),(R (R Z7436 u25 25) u89 89),(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3733⟩⟩,⟨⟨⟨(R u66 Z285 66),Z4797,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨(R u32 Z1431 32),Z5870,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2227,Z6975,Z2227,Z2227⟩,⟨Z3080,Z7611,Z3080,Z3080⟩⟩,⟨⟨(R u9 Z524 9),Z5052,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1644 96),(R (R Z6189 u25 25) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2386 112),Z7209,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3318,Z7740,Z3318,Z3318⟩⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z5359,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1865,Z6460,Z1865,Z1865⟩,⟨(R u49 Z2579 49),(R Z7333 u75 75),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3564⟩,⟨⟨Z1180,Z5697,Z1180,Z1180⟩,⟨(R u112 Z2064 112),(R (R Z6782 u25 25) u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7495,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩,Z3794⟩⟩,⟨⟨⟨Z335,Z4885,Z335,Z335⟩,⟨Z1506,Z5984,Z1506,Z1506⟩,⟨(R u48 Z2259 48),Z7025,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3112,Z7645,Z3112,Z3112⟩⟩,⟨⟨(R u9 Z625 9),Z5096,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1723,(R Z6247 u75 75),Z1723,Z1723⟩,⟨(R u112 Z2431 112),Z7231,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3373,Z7800,Z3373,Z3373⟩⟩,⟨⟨Z1018,Z5389,Z1018,Z1018⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R Z6507 u25 25) u89 89),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z2635,(R Z7356 u75 75),Z2635,Z2635⟩,Z3635⟩,⟨⟨(R u32 Z1212 32),Z5750,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u9 Z2102 9),(R (R Z6829 u25 25) u89 89),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R u49 Z2907 49),(R (R Z7520 u25 25) u89 89),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z3876,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1353,Z5788,Z1353,Z1353⟩,⟨Z2166,Z6868,Z2166,Z2166⟩,⟨(R Z2994 u121 121),Z7554,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4942,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u96 Z1548 96),(R (R Z6059 u25 25) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2330,(R (R Z7120 u25 25) u89 89),Z2330,Z2330⟩,⟨Z3177,(R (R Z7689 u25 25) u89 89),Z3177,Z3177⟩⟩,⟨⟨Z742,Z5188,Z742,Z742⟩,⟨Z1799,Z6310,Z1799,Z1799⟩,⟨(R u112 Z2478 112),Z7280,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3451⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5508,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1995,Z6620,Z1995,Z1995⟩,⟨Z2678,Z7414,Z2678,Z2678⟩,Z3670⟩⟩,⟨⟨⟨Z185,Z4758,Z185,Z185⟩,⟨(R Z1408 u89 89),Z5848,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2202,Z6938,Z2202,Z2202⟩,⟨Z3045,(R (R Z7586 u25 25) u89 89),Z3045,Z3045⟩⟩,⟨⟨Z501,Z5018,Z501,Z501⟩,⟨(R u96 Z1602 96),(R (R Z6127 u25 25) u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2352 48),(R Z7187 u75 75),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u119 Z3251 119),(R (R Z7711 u25 25) u89 89),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5277,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1843,Z6410,Z1843,Z1843⟩,⟨(R u113 Z2550 113),(R Z7318 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3503⟩,⟨⟨(R u118 Z1137 118),Z5624,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u48 Z2032 48),(R Z6748 u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R (R Z7442 u25 25) u89 89),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z3760⟩⟩,⟨⟨⟨(R u66 Z290 66),Z4816,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨(R u96 Z1446 96),Z5954,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2238 u75 75),(R (R Z6984 u25 25) u89 89),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3093,Z7617,Z3093,Z3093⟩⟩,⟨⟨Z567,Z5058,Z567,Z567⟩,⟨(R u96 Z1648 96),Z6194,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2390 112),(R (R Z7216 u25 25) u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3328,Z7752,Z3328,Z3328⟩⟩,⟨⟨(R Z984 u81 81),Z5368,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1869,Z6472,Z1869,Z1869⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z7337 u75 75),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,Z3579⟩,⟨⟨Z1188,Z5706,Z1188,Z1188⟩,⟨(R u112 Z2071 112),Z6794,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2861 u54 54) u55 55),Z7504,(R (R Z2861 u54 54) u55 55),(R (R Z2861 u54 54) u55 55)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4902,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R Z1513 u89 89),Z6004,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u112 Z2274 112),(R Z7056 u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3118,Z7652,Z3118,Z3118⟩⟩,⟨⟨Z660,Z5128,Z660,Z660⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z6252 u25 25) u75 75) u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2435 112),(R (R Z7239 u25 25) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3384,Z7815,Z3384,Z3384⟩⟩,⟨⟨Z1023,Z5401,Z1023,Z1023⟩,⟨Z1929,(R (R Z6528 u25 25) u89 89),Z1929,Z1929⟩,⟨Z2645,(R Z7364 u75 75),Z2645,Z2645⟩,Z3642⟩,⟨⟨(R u32 Z1221 32),Z5764,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R Z6833 u25 25) u89 89),(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2950,Z7525,Z2950,Z2950⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨(R Z1357 u89 89),Z5816,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2170,Z6910,Z2170,Z2170⟩,⟨Z2999,Z7566,Z2999,Z2999⟩⟩,⟨⟨Z459,Z4970,Z459,Z459⟩,⟨(R u96 Z1559 96),Z6068,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2335,(R (R Z7126 u25 25) u89 89),Z2335,Z2335⟩,⟨(R Z3184 u54 54),(R (R Z7695 u25 25) u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R Z772 u75 75),Z5198,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R (R Z1815 u67 67) u97 97),Z6352,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u112 Z2482 112),Z7292,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3456⟩,⟨⟨(R (R (R Z1093 u69 69) u81 81) u117 117),Z5547,(R (R (R Z1093 u69 69) u81 81) u117 117),(R (R (R Z1093 u69 69) u81 81) u117 117)⟩,⟨Z2010,Z6645,Z2010,Z2010⟩,⟨(R u49 Z2699 49),Z7422,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3707⟩⟩,⟨⟨⟨Z247,Z4770,Z247,Z247⟩,⟨(R (R Z1412 u75 75) u89 89),Z5858,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2206,Z6952,Z2206,Z2206⟩,⟨(R Z3051 u121 121),Z7594,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u66 Z505 66),Z5030,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨(R u96 Z1606 96),Z6160,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2362 48),Z7193,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7717 u25 25) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z920,Z5292,Z920,Z920⟩,⟨Z1847,Z6440,Z1847,Z1847⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7323 u75 75),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3512⟩,⟨⟨Z1148,Z5650,Z1148,Z1148⟩,⟨(R u48 Z2041 48),Z6755,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2819 119),Z7458,(R u119 Z2819 119),(R u119 Z2819 119)⟩,Z3764⟩⟩,⟨⟨⟨Z308,Z4848,Z308,Z308⟩,⟨(R u96 Z1458 96),Z5962,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2242,(R (R Z6990 u25 25) u89 89),Z2242,Z2242⟩,⟨Z3103,(R (R Z7635 u25 25) u89 89),Z3103,Z3103⟩⟩,⟨⟨(R Z613 u75 75),Z5064,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨(R u96 Z1652 96),Z6208,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2406 48),Z7220,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3337,Z7769,Z3337,Z3337⟩⟩,⟨⟨Z989,Z5372,Z989,Z989⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z6494 u25 25) u89 89),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u119 (R u113 Z2612 113) 119),(R (R (R Z7344 u25 25) u75 75) u89 89),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3614⟩,⟨⟨(R u119 Z1192 119),Z5714,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2083,Z6799,Z2083,Z2083⟩,⟨(R u119 (R u118 Z2867 118) 119),Z7510,(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩,Z3830⟩⟩,⟨⟨⟨Z354,Z4911,Z354,Z354⟩,⟨(R Z1518 u89 89),Z6032,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u112 Z2281 112),Z7073,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3130,Z7659,Z3130,Z3130⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5150,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u66 Z1751 66),(R Z6262 u75 75),(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u48 Z2458 48),(R (R Z7245 u25 25) u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3392,Z7830,Z3392,Z3392⟩⟩,⟨⟨Z1035,Z5410,Z1035,Z1035⟩,⟨(R u118 Z1953 118),Z6544,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R Z2649 u50 50),(R Z7382 u75 75),(R Z2649 u50 50),(R Z2649 u50 50)⟩,Z3649⟩,⟨⟨(R u96 Z1241 96),Z5771,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2144,Z6840,Z2144,Z2144⟩,⟨Z2962,Z7531,Z2962,Z2962⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨Z161,Z4737,Z161,Z161⟩,⟨Z1368,Z5834,Z1368,Z1368⟩,⟨Z2179,(R Z6920 u75 75),Z2179,Z2179⟩,⟨Z3020,Z7571,Z3020,Z3020⟩⟩,⟨⟨Z471,Z4993,Z471,Z471⟩,⟨(R u32 Z1577 32),Z6096,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2339,(R Z7173 u75 75),Z2339,Z2339⟩,⟨(R u118 Z3202 118),(R (R Z7699 u25 25) u89 89),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5246,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1820,Z6364,Z1820,Z1820⟩,⟨(R u112 Z2487 112),(R Z7297 u75 75),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3489⟩,⟨⟨Z1100,Z5566,Z1100,Z1100⟩,⟨(R u119 Z2017 119),Z6664,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u118 Z2773 118),Z7428,(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3715⟩⟩,⟨⟨⟨Z267,Z4783,Z267,Z267⟩,⟨(R u32 Z1420 32),Z5865,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2217,Z6969,Z2217,Z2217⟩,⟨Z3074,Z7599,Z3074,Z3074⟩⟩,⟨⟨(R u9 Z516 9),Z5040,(R u9 Z516 9),(R u9 Z516 9)⟩,⟨(R u32 Z1638 32),Z6182,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2376 112),(R (R Z7204 u25 25) u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7730 u25 25) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z927,Z5311,Z927,Z927⟩,⟨Z1852,(R (R Z6450 u25 25) u89 89),Z1852,Z1852⟩,⟨(R u113 Z2558 113),(R Z7329 u75 75),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3524⟩,⟨⟨Z1160,Z5669,Z1160,Z1160⟩,⟨(R u48 Z2048 48),(R Z6770 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2832 119),(R (R Z7490 u25 25) u89 89),(R u119 Z2832 119),(R u119 Z2832 119)⟩,Z3771⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z4863,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R Z1489 u25 25),Z5970,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u48 Z2249 48),Z7009,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3107,(R (R Z7641 u25 25) u89 89),Z3107,Z3107⟩⟩,⟨⟨Z618,Z5080,Z618,Z618⟩,⟨(R u96 Z1656 96),(R Z6238 u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2411 48),Z7226,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3352,Z7780,Z3352,Z3352⟩⟩,⟨⟨Z993,Z5378,Z993,Z993⟩,⟨Z1899,(R (R Z6503 u25 25) u89 89),Z1899,Z1899⟩,⟨(R u113 Z2616 113),(R (R (R Z7350 u25 25) u75 75) u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3619⟩,⟨⟨(R u32 Z1203 32),Z5743,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u9 Z2090 9),Z6820,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R u49 Z2895 49),(R (R Z7514 u25 25) u89 89),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3842⟩⟩,⟨⟨⟨Z379,Z4923,Z379,Z379⟩,⟨(R u32 Z1530 32),(R Z6040 u75 75),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2312,Z7099,Z2312,Z2312⟩,⟨Z3141,Z7667,Z3141,Z3141⟩⟩,⟨⟨Z697,Z5164,Z697,Z697⟩,⟨(R u66 Z1758 66),(R Z6272 u75 75),(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨(R u48 Z2469 48),Z7251,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3399,Z7852,Z3399,Z3399⟩⟩,⟨⟨Z1039,Z5414,Z1039,Z1039⟩,⟨(R u118 Z1962 118),Z6568,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2659,(R Z7396 u75 75),Z2659,Z2659⟩,Z3654⟩,⟨⟨(R u96 Z1247 96),Z5777,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2153,Z6850,Z2153,Z2153⟩,⟨(R Z2970 u50 50),Z7538,(R Z2970 u50 50),(R Z2970 u50 50)⟩,Z3867⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28140 ok28140)
