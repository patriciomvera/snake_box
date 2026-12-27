import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s40780 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 115457138711704186634747966) (lf 91268994875406) (lf 57349)) (node (lf 1302559) (lf 8043492064049366286352) (lf 1302559) (lf 1302559)) (node (lf 4094009373) (lf 8043735266125826129950) (lf 4094009373) (lf 4094009373)) (node (lf 138003542139035) (lf 909815644944941070) (lf 138003542139035) (lf 138003542139035))) (node (node (lf 92919001391241) (lf 3244315) (lf 16778215446) (lf 92919001391241)) (node (lf 10920724719606218145800) (lf 8043537104443686584344) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1468220762355195910) (lf 9371864818334892130348) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1056857) (lf 1157555957124677668) (lf 1056857) (lf 1056857))) (node (node (lf 783713206245908614) (lf 3375437) (lf 137449960325156) (lf 783713206245908614)) (node (lf 11879702697) (lf 6198817663272125448220) (lf 11879702697) (lf 11879702697)) (node (lf 131405666967695) (lf 9371900852629469298742) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735759) (lf 1157540566243360838) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 30238650327059) (lf 3383707) (lf 134153975529546) (lf 30238650327059)) (node (lf 105015642841255) (lf 9372026939125384740892) (lf 105015642841255) (lf 105015642841255)) (node (lf 1761367) (lf 9298276023513268551766) (lf 1761367) (lf 1761367)) (node (lf 135805995245751) (lf 134149546344456) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 2483101701) (lf 1056889) (lf 135249460641806) (lf 2483101701)) (node (lf 855771900802187406) (lf 7896026197850478526480) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4228341791) (lf 7379481348182792060968) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956382669815962) (lf 91270269943830) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 1155085) (lf 3260711) (lf 7453223280784909303834) (lf 1155085)) (node (lf 12416524425) (lf 7895990173451506008088) (lf 12416524425) (lf 12416524425)) (node (lf 1646665) (lf 7896107279136445759534) (lf 1646665) (lf 1646665)) (node (lf 1712289) (lf 91270270517286) (lf 1712289) (lf 1712289))) (node (node (lf 97316511015053) (lf 3318163) (lf 9224471005331995918372) (lf 97316511015053)) (node (lf 102816619602099) (lf 6346436651858344083484) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436465229) (lf 9150485882748046737466) (lf 5436465229) (lf 5436465229)) (node (lf 16175194289) (lf 1126010968322555978) (lf 16175194289) (lf 16175194289))) (node (node (lf 1269787) (lf 878294296783290396) (lf 137455329034356) (lf 1269787)) (node (lf 8120639541) (lf 6862963501421172195358) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415303) (lf 88519813021704) (lf 135804250415303) (lf 135804250415303)) (node (lf 113643749955258445950812216) (lf 6125057699778824273932) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 84669643309078) (lf 2617434119)) (node (lf 29139809902597) (lf 6715317487938654404632) (lf 29139809902597) (lf 29139809902597)) (node (lf 17114325167) (lf 9150404808059149271080) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 141303619682326) (lf 14832803997) (lf 14832803997))) (node (node (lf 112711552835717) (lf 3309875) (lf 115459056353306) (lf 112711552835717)) (node (lf 103915460010125) (lf 9150404799263056248856) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410416455883) (lf 9372062977818008420398) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911015) (lf 945853789087875122) (lf 16040911015) (lf 16040911015))) (node (node (lf 5570453523) (lf 3375473) (lf 8781559997477323096102) (lf 5570453523)) (node (lf 12416622771) (lf 8043564128240474112028) (lf 12416622771) (lf 12416622771)) (node (lf 16174948553) (lf 9371927876426256826426) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867061) (lf 1157562559160598638) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 102815008792731) (lf 981891933365026870) (lf 1098993765584830546) (lf 102815008792731)) (node (lf 67624059232283) (lf 7527091324072197799966) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901717) (lf 1157515273583230988) (lf 8120901717) (lf 8120901717)) (node (lf 1702428837122097210) (lf 9396125708) (lf 1702428837122097210) (lf 1702428837122097210)))) (node (node (node (lf 40134925950981) (lf 3440913) (lf 11945787414) (lf 40134925950981)) (node (lf 10846928735012546469894) (lf 7895918115857467949080) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1548465) (lf 7896134297435675148328) (lf 1548465) (lf 1548465)) (node (lf 14967070927) (lf 1157540563290570778) (lf 14967070927) (lf 14967070927))) (node (node (lf 43432789794827) (lf 3547567) (lf 7305658340891777351716) (lf 43432789794827)) (node (lf 16040452263) (lf 9371864807339775852568) (lf 16040452263) (lf 16040452263)) (node (lf 120960239378572) (lf 8043618185729653817398) (lf 120960239378572) (lf 120960239378572)) (node (lf 8389533805) (lf 884769) (lf 8389533805) (lf 8389533805))) (node (node (lf 14295441541) (lf 3473785) (lf 9076707909254282559538) (lf 14295441541)) (node (lf 31339772698647) (lf 9150422815860589019164) (lf 31339772698647) (lf 31339772698647)) (node (lf 8929206032956583854226) (lf 9298122896727891165262) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135041812513849524) (lf 801715503818260488) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 51129237069837) (lf 1144046259834699888) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325083) (lf 7527172388865490616350) (lf 12819325083) (lf 12819325083)) (node (lf 51133398278171) (lf 1125988426924900364) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727732019261) (lf 801718802353143822) (lf 68727732019261) (lf 68727732019261))))) (node (node (node (node (lf 155655) (lf 140204578889967) (lf 97866064740366) (lf 155655)) (node (lf 34636696870927) (lf 9371657637358869921808) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107373) (lf 9371909846634584522782) (lf 12685107373) (lf 12685107373)) (node (lf 138003676356811) (lf 88520216379406) (lf 138003676356811) (lf 138003676356811))) (node (node (lf 6198790635083801870468) (lf 3375389) (lf 1107994367903711254) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 9371702677753190219800) (lf 92919941079177) (lf 92919941079177)) (node (lf 113812943986823) (lf 9372080991117006307372) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827033) (lf 1125990077601628196) (lf 1827033) (lf 1827033))) (node (node (lf 927837191354310790) (lf 3359055) (lf 9076689887159191650340) (lf 927837191354310790)) (node (lf 11879686289) (lf 6715326497336932417564) (lf 11879686289) (lf 11879686289)) (node (lf 131406606491851) (lf 9298122883533751631926) (lf 131406606491851) (lf 131406606491851)) (node (lf 140203773452463) (lf 1157559257941311558) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 84023517438318590189256710) (lf 3539327) (lf 130855977467986) (lf 84023517438318590189256710)) (node (lf 855785096552530086) (lf 6641584558137745408030) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 52232641470535) (lf 9372063002007264231514) (lf 52232641470535) (lf 52232641470535)) (node (lf 135805189939383) (lf 9076707886164538376200) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 11074084997) (lf 2105593) (lf 945833994321805326) (lf 11074084997)) (node (lf 999903581619609742) (lf 7896107262643771342864) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8523341879) (lf 7379508369780556333096) (lf 8523341879) (lf 8523341879)) (node (lf 6241869853) (lf 1318934) (lf 6241869853) (lf 6241869853))) (node (node (lf 42332338626565) (lf 3457321) (lf 9224110711864247484442) (lf 42332338626565)) (node (lf 1425580) (lf 9371729699350954491928) (lf 1425580) (lf 1425580)) (node (lf 14564270279) (lf 7896134300734210031662) (lf 14564270279) (lf 14564270279)) (node (lf 1990851) (lf 1098969579348983846) (lf 1990851) (lf 1990851))) (node (node (lf 97316510998665) (lf 3473761) (lf 7748434242956652068902) (lf 97316510998665)) (node (lf 133603213598867) (lf 6862945485923151052828) (lf 133603213598867) (lf 133603213598867)) (node (lf 7583965261) (lf 7896134307331279798330) (lf 7583965261) (lf 7583965261)) (node (lf 16443662547) (lf 1157559258746617938) (lf 16443662547) (lf 16443662547))) (node (node (lf 32437539397643) (lf 981891931620196380) (lf 9224281872839343685702) (lf 32437539397643)) (node (lf 12416639157) (lf 6862972508620426952734) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571270) (lf 17248092168) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130777) (lf 738667311950757900) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 11006148630) (lf 11208302727)) (node (lf 3557072901) (lf 7895909108658213191704) (lf 3557072901) (lf 3557072901)) (node (lf 516145) (lf 7822257249148155150376) (lf 516145) (lf 516145)) (node (lf 1826911) (lf 141304022384662) (lf 1826911) (lf 1826911))) (node (node (lf 918828891648401540) (lf 3359031) (lf 135250265948186) (lf 918828891648401540)) (node (lf 34637770711055) (lf 7600896311467144855576) (lf 34637770711055) (lf 34637770711055)) (node (lf 119860593516738) (lf 8043618184630142189620) (lf 119860593516738) (lf 119860593516738)) (node (lf 16175128777) (lf 1157559256599134258) (lf 16175128777) (lf 16175128777))) (node (node (lf 12013756563) (lf 3482023) (lf 9076743931454231822374) (lf 12013756563)) (node (lf 12148170917) (lf 7600878299267658596380) (lf 12148170917) (lf 12148170917)) (node (lf 50033618231379) (lf 9372026963314640552008) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389566517) (lf 1157562559697469558) (lf 8389566517) (lf 8389566517))) (node (node (lf 120409073885339) (lf 981896882039767116) (lf 1108019656671527020) (lf 120409073885339)) (node (lf 11585104751533025091634) (lf 9150404802561591132190) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8120901657) (lf 17248124940) (lf 8120901657) (lf 8120901657)) (node (lf 140204578660539) (lf 137448349712396) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 40134926082057) (lf 3211543) (lf 97863783038998) (lf 40134926082057)) (node (lf 100617059377319) (lf 9297870665461944008728) (lf 100617059377319) (lf 100617059377319)) (node (lf 1515681) (lf 9150548923247225389096) (lf 1515681) (lf 1515681)) (node (lf 17114587351) (lf 1107974029354909722) (lf 17114587351) (lf 17114587351))) (node (node (lf 81605370651179753903570950) (lf 3260743) (lf 97867541135396) (lf 81605370651179753903570950)) (node (lf 105015105872015) (lf 9150512885654113337368) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104534087) (lf 7896107283534492270646) (lf 52232104534087) (lf 52232104534087)) (node (lf 8389501005) (lf 15973228654) (lf 8389501005) (lf 8389501005))) (node (node (lf 14295670941) (lf 3219847) (lf 1098976173398786098) (lf 14295670941)) (node (lf 30239992635415) (lf 8043681221830785957916) (lf 30239992635415) (lf 30239992635415)) (node (lf 1531274456747122770) (lf 9298140911126400680014) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 69827109511223) (lf 6051225685288554807304) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85837127663781805736280076) (lf 5829873768000938803216) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16845856947) (lf 8043681222930297585694) (lf 16845856947) (lf 16845856947)) (node (lf 67626072694859) (lf 725164211931660302) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672121417788) (lf 1107963581577740302) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1204357) (lf 140204310257855) (lf 9002812826777043746830) (lf 1204357)) (node (lf 52228882882575) (lf 7895990169053459496976) (lf 52228882882575) (lf 52228882882575)) (node (lf 12685058205) (lf 9371927861033094037534) (lf 12685058205) (lf 12685058205)) (node (lf 120410684874907) (lf 1157559254183215118) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 7379454317793767399558) (lf 3490077) (lf 1098993765584617494) (lf 7379454317793767399558)) (node (lf 101716168335497) (lf 7895981166252251250712) (lf 101716168335497) (lf 101716168335497)) (node (lf 118211393151111) (lf 9150404811357684154414) (lf 118211393151111) (lf 118211393151111)) (node (lf 1810649) (lf 11141390374) (lf 1810649) (lf 1810649))) (node (node (lf 26939175854089) (lf 3293523) (lf 9224281854147646013476) (lf 26939175854089)) (node (lf 16174686353) (lf 7600770212876601507868) (lf 16174686353) (lf 16174686353)) (node (lf 131406606491791) (lf 9298239977124063477814) (lf 131406606491791) (lf 131406606491791)) (node (lf 1080995317645164718) (lf 1157562556476244038) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 31337759301641) (lf 878297595049787416) (lf 15972810860) (lf 31337759301641)) (node (lf 1107989974287311014) (lf 7527028273677414498334) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65426781003799) (lf 88520216551438) (lf 65426781003799) (lf 65426781003799)) (node (lf 9150697582724241866934) (lf 78074720927756) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1105927) (lf 3219847) (lf 1098956382189486094) (lf 1105927)) (node (lf 270361) (lf 9150512881256066826256) (lf 270361) (lf 270361)) (node (lf 12819325111) (lf 8043591156435308150824) (lf 12819325111) (lf 12819325111)) (node (lf 8389369933) (lf 111061479538710) (lf 8389369933) (lf 8389369933))) (node (node (lf 42333143932933) (lf 3391789) (lf 7748380193164053757978) (lf 42333143932933)) (node (lf 59926403915789) (lf 7896017195049270280216) (lf 59926403915789) (lf 59926403915789)) (node (lf 972891882211819656) (lf 9371873826633658515502) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 958501) (lf 1125991177113255974) (lf 958501) (lf 958501))) (node (node (lf 7674638256168252850312) (lf 3391845) (lf 11140956198) (lf 7674638256168252850312)) (node (lf 1089973376620322962) (lf 8043537106642709839900) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 7583965201) (lf 8043735281518988918842) (lf 7583965201) (lf 7583965201)) (node (lf 16577880243) (lf 141303216980076) (lf 16577880243) (lf 16577880243))) (node (node (lf 50029859659787) (lf 981891931754414110) (lf 9076870049835984470086) (lf 50029859659787)) (node (lf 12416622761) (lf 8043564129339985739806) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568621101254) (lf 1157559253780561928) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 9445854497302812229816) (lf 91268860657676) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 13356032135) (lf 3293449) (lf 90167201529878) (lf 13356032135)) (node (lf 99517413499013) (lf 6420178589958019465240) (lf 99517413499013) (lf 99517413499013)) (node (lf 466993) (lf 7600959370658021179432) (lf 466993) (lf 466993)) (node (lf 6376087583) (lf 10805788698) (lf 6376087583) (lf 6376087583))) (node (node (lf 1171471) (lf 3506491) (lf 9076689881661633511450) (lf 1171471)) (node (lf 11142328850567662002190) (lf 7822320290746845429784) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 12249124504285802504204) (lf 9371864822732938641460) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 16712081577) (lf 13288874054) (lf 16712081577) (lf 16712081577))) (node (node (lf 12147957907) (lf 3252619) (lf 115460666966066) (lf 12147957907)) (node (lf 134702591025317) (lf 9371765730346996776988) (lf 134702591025317) (lf 134702591025317)) (node (lf 1522266157846519826) (lf 8855419052257054507084) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 139104664576181) (lf 6124958618387998687240) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 120409073868947) (lf 1135020368882270286) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399648923) (lf 7527109338470707314718) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384921) (lf 945844441829752844) (lf 14564384921) (lf 14564384921)) (node (lf 1144052860663316666) (lf 9224281840953506480140) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 92918464454791) (lf 3326231) (lf 1125997771565187094) (lf 92918464454791)) (node (lf 100617059360903) (lf 6641584554839210524696) (lf 100617059360903) (lf 100617059360903)) (node (lf 2105505) (lf 9372080988917983051816) (lf 2105505) (lf 2105505)) (node (lf 17114587295) (lf 11006148641) (lf 17114587295) (lf 17114587295))) (node (node (lf 96216999387271) (lf 3457353) (lf 9224173767756588924964) (lf 96216999387271)) (node (lf 3288719377) (lf 8043744270026546003992) (lf 3288719377) (lf 3288719377)) (node (lf 61028197523471) (lf 7600977392753112088630) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574799) (lf 17248977012) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 954862087519273106) (lf 3342715) (lf 13288439878) (lf 954862087519273106)) (node (lf 65425170161703) (lf 9371864809538799108124) (lf 65425170161703) (lf 65425170161703)) (node (lf 134704738771155) (lf 9372081009808703979598) (lf 134704738771155) (lf 134704738771155)) (node (lf 1684412239320891446) (lf 91268592222216) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 14832345243) (lf 6346391609265000529936) (lf 14832345243) (lf 14832345243)) (node (lf 1548349) (lf 8043699237328807100446) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961290) (lf 747686058359308302) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445872513900345000124) (lf 90169483231246) (lf 9445872513900345000124) (lf 9445872513900345000124))))) (node (node (node (node (lf 1597587) (lf 9445881518900173848766) (lf 115458251046926) (lf 1597587)) (node (lf 86441664369572614550765582) (lf 9297942718657935556624) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16980091037) (lf 7379472340983537303592) (lf 16980091037) (lf 16980091037)) (node (lf 8191345281055680184474) (lf 1157562552718147598) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 5033271307) (lf 3522847) (lf 1108019656671526934) (lf 5033271307)) (node (lf 11879653541) (lf 7379481339386699038744) (lf 11879653541) (lf 11879653541)) (node (lf 7896134315035445444742) (lf 9371783754641110941742) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1777873) (lf 909818394999078950) (lf 1777873) (lf 1777873))) (node (node (lf 82209907429036952849072140) (lf 3359063) (lf 9224317882944665042980) (lf 82209907429036952849072140)) (node (lf 1378133375436881971) (lf 8855148809891132719132) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 8781650092566125297806) (lf 9372080996614564446262) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380161132323242064) (lf 141300801044554) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12416393353) (lf 927848735823216664) (lf 134156391448686) (lf 12416393353)) (node (lf 3825655833) (lf 8043537107742221467678) (lf 3825655833) (lf 3825655833)) (node (lf 103367511432038939215151126) (lf 137449759055994) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440393817) (lf 6051225687487578062860) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 747682203089190934) (lf 4764803079)) (node (lf 1319065) (lf 9372080975723843518480) (lf 1319065) (lf 1319065)) (node (lf 12819292335) (lf 7600878305864728363048) (lf 12819292335) (lf 12819292335)) (node (lf 16980353243) (lf 10805411862) (lf 16980353243) (lf 16980353243))) (node (node (lf 95118293082253) (lf 3359023) (lf 8781451904489196240922) (lf 95118293082253)) (node (lf 11879686285) (lf 7600878297068635340824) (lf 11879686285) (lf 11879686285)) (node (lf 12175256455500821782538) (lf 8855419035764380090414) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1892551) (lf 891810593559330866) (lf 1892551) (lf 1892551))) (node (node (lf 3422740499) (lf 3260783) (lf 137450094542886) (lf 3422740499)) (node (lf 64324987412517) (lf 7379472334386467536924) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448465) (lf 9371909862027747311674) (lf 14027448465) (lf 14027448465)) (node (lf 9224480056519836713138) (lf 137449758998636) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85232590831888008332066826) (lf 900827139535339566) (lf 1126010965705195594) (lf 85232590831888008332066826)) (node (lf 16711622825) (lf 9371729702649489375262) (lf 16711622825) (lf 16711622825)) (node (lf 5973401673) (lf 88520081457164) (lf 5973401673) (lf 5973401673)) (node (lf 68727731871803) (lf 9076599801972504543244) (lf 68727731871803) (lf 68727731871803)))) (node (node (node (lf 13745036271621) (lf 3244303) (lf 11140382742) (lf 13745036271621)) (node (lf 98967322140804) (lf 7379409281792660979736) (lf 98967322140804) (lf 98967322140804)) (node (lf 1564849) (lf 9150485872852442087464) (lf 1564849) (lf 1564849)) (node (lf 8523604047) (lf 1157533966220705818) (lf 8523604047) (lf 8523604047))) (node (node (lf 25840603766799) (lf 3440961) (lf 9076743924857162055706) (lf 25840603766799)) (node (lf 131403519221927) (lf 9150485864056349065240) (lf 131403519221927) (lf 131403519221927)) (node (lf 990906280989769868) (lf 9372026952319524274228) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136355549855912) (lf 13557047370) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 14295670931) (lf 3375481) (lf 135251876560946) (lf 14295670931)) (node (lf 16443154597) (lf 7822257242551085383708) (lf 16443154597) (lf 16443154597)) (node (lf 133605361344659) (lf 9372081008709192351820) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104664330421) (lf 9002650693891923230728) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 981886983818403986) (lf 1117012567442522202) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 138001394393243) (lf 8855274911780210950174) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885001) (lf 1157555955514064908) (lf 16711885001) (lf 16711885001)) (node (lf 68727732084845) (lf 9224443970540092112908) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 110512261111943) (lf 3473689) (lf 884758) (lf 110512261111943)) (node (lf 1035927981128999046) (lf 7527028270378879615000) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1728707) (lf 7822320301741961707564) (lf 1728707) (lf 1728707)) (node (lf 761945) (lf 1157533966891794468) (lf 761945) (lf 761945))) (node (node (lf 96217938911367) (lf 3244363) (lf 11006738468) (lf 96217938911367)) (node (lf 3288670225) (lf 9298140881439586730008) (lf 3288670225) (lf 3288670225)) (node (lf 131405666967755) (lf 8043708257722201391158) (lf 131405666967755) (lf 131405666967755)) (node (lf 1648379043718479918) (lf 17249026170) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 17044108140563) (lf 3473789) (lf 137452242026566) (lf 17044108140563)) (node (lf 93696104730989123407757334) (lf 8855419025868775440412) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16443416787) (lf 9298140915524447191126) (lf 16443416787) (lf 16443416787)) (node (lf 140204444672215) (lf 111059801817096) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12684861581) (lf 6862900443329807499280) (lf 12684861581) (lf 12684861581)) (node (lf 8389107771) (lf 8855364983772758523934) (lf 8389107771) (lf 8389107771)) (node (lf 138003542139091) (lf 10805690382) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827243729007) (lf 8781388847497343172622) (lf 69827243729007) (lf 69827243729007)))))) (node (node (node (node (node (lf 90117) (lf 115457138711704186634616894) (lf 7305658328797149446158) (lf 90117)) (node (lf 17044242358287) (lf 8855148803294062952464) (lf 17044242358287) (lf 17044242358287)) (node (lf 8389107757) (lf 8043744273325080887326) (lf 8389107757) (lf 8389107757)) (node (lf 122610245066955) (lf 1157536164438687758) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 110511187435657) (lf 3277083) (lf 909835981346619414) (lf 110511187435657)) (node (lf 10920724719606218129416) (lf 8855193843688383250456) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1468220762757849094) (lf 9371873825534146887724) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 729121) (lf 1157559255659610148) (lf 729121) (lf 729121))) (node (node (lf 927828394321764486) (lf 3391821) (lf 7453376408669798318116) (lf 927828394321764486)) (node (lf 11879702673) (lf 6346391615862070296604) (lf 11879702673) (lf 11879702673)) (node (lf 122609439695047) (lf 8043744286519220420662) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203907735727) (lf 108862456561734) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47830836371475) (lf 3441023) (lf 135253487173706) (lf 47830836371475)) (node (lf 135802505322675) (lf 9372080982320913285148) (lf 135802505322675) (lf 135802505322675)) (node (lf 48934106587207) (lf 9372062999808240975958) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310323415) (lf 135249057988616) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 2483134469) (lf 1056881) (lf 137448483930126) (lf 2483134469)) (node (lf 999887088878043278) (lf 9150404794865009737744) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 8523341883) (lf 7600842277067709333544) (lf 8523341883) (lf 8523341883)) (node (lf 1810525) (lf 141298384551958) (lf 1810525) (lf 1810525))) (node (node (lf 15944059559947) (lf 3309863) (lf 7748371185964799000602) (lf 15944059559947)) (node (lf 6789194545579406164104) (lf 8043564126041450856472) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12101460473106039095304) (lf 8043681231726390607918) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 9445732885817342951584) (lf 141298385125414) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 114908697059469) (lf 3375457) (lf 9224480012531250675748) (lf 114908697059469)) (node (lf 133602945179827) (lf 6420223628153316507676) (lf 133602945179827) (lf 133602945179827)) (node (lf 5436465225) (lf 9298059835337991585850) (lf 5436465225) (lf 5436465225)) (node (lf 1153054011731607728) (lf 1157562556744679498) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 17044376608779) (lf 878297595318222876) (lf 137455463252086) (lf 17044376608779)) (node (lf 3825541145) (lf 7379472335485979164702) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631495) (lf 141296371154952) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872528070710259286072) (lf 6567779557548658819084) (lf 13872528070710259286072) (lf 13872528070710259286072)))) (node (node (node (lf 4764917767) (lf 3416479) (lf 1071941381091704854) (lf 4764917767)) (node (lf 3557105701) (lf 6862891440528599253016) (lf 3557105701) (lf 3557105701)) (node (lf 17114325151) (lf 9371765736944066543656) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 135250735710230) (lf 16980353229) (lf 16980353229))) (node (node (lf 112711552966797) (lf 3326259) (lf 10335649818) (lf 112711552966797)) (node (lf 846773498580074636) (lf 9297978751853001097240) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 981897982156300482) (lf 9372080992216517935150) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16577781959) (lf 1157540564901183538) (lf 16577781959) (lf 16577781959))) (node (node (lf 1269907) (lf 3408241) (lf 9002920926362240368678) (lf 1269907)) (node (lf 134702591025331) (lf 6863008536317934354460) (lf 134702591025331) (lf 134702591025331)) (node (lf 14027399313) (lf 9372026955618059157562) (lf 14027399313) (lf 14027399313)) (node (lf 8121131093) (lf 1157560360539963508) (lf 8121131093) (lf 8121131093))) (node (node (lf 120407194837147) (lf 1144021519950659638) (lf 9003083080138081812562) (lf 120407194837147)) (node (lf 67624193450011) (lf 7600878300367170224158) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973385241) (lf 747686058225090572) (lf 5973385241) (lf 5973385241)) (node (lf 1702429936633724986) (lf 130851279847436) (lf 1702429936633724986) (lf 1702429936633724986)))) (node (node (node (lf 22541666230281) (lf 3457297) (lf 891810587452260374) (lf 22541666230281)) (node (lf 1324083581899038726) (lf 8043492068447412797464) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1548449) (lf 9150512894450206359592) (lf 1548449) (lf 1548449)) (node (lf 17114587355) (lf 141297579819034) (lf 17114587355) (lf 17114587355))) (node (node (lf 43433863536651) (lf 3162439) (lf 7453232293481722200100) (lf 43433863536651)) (node (lf 12819226767) (lf 7822347312344609701912) (lf 12819226767) (lf 12819226767)) (node (lf 1695823) (lf 9150422830154240180278) (lf 1695823) (lf 1695823)) (node (lf 68727060930637) (lf 1319020) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14295670937) (lf 3506553) (lf 945853785531105330) (lf 14295670937)) (node (lf 65424767508519) (lf 9297996768450533867548) (lf 65424767508519) (lf 65424767508519)) (node (lf 8929206034056095482002) (lf 9371909873022863589454) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982617780) (lf 9126985736) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10478020867438799962124) (lf 1144052856904466556) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 16845889723) (lf 7600959365160463040542) (lf 16845889723) (lf 16845889723)) (node (lf 67626206978075) (lf 1157562552583929868) (lf 67626206978075) (lf 67626206978075)) (node (lf 68727329366109) (lf 9529638926) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 155659) (lf 140204578889919) (lf 7748434229762512535566) (lf 155659)) (node (lf 52228882915343) (lf 7895963147455695224848) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107357) (lf 8855419026968287068190) (lf 12685107357) (lf 12685107357)) (node (lf 122610245001371) (lf 141296774512654) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 7379382255801213173892) (lf 3391773) (lf 1098989367538040854) (lf 7379382255801213173892)) (node (lf 11342766245) (lf 6420241640352802766872) (lf 11342766245) (lf 11342766245)) (node (lf 118210990497927) (lf 7379508373079091216430) (lf 118210990497927) (lf 118210990497927)) (node (lf 1827025) (lf 1157562554194542628) (lf 1827025) (lf 1827025))) (node (node (lf 1187857) (lf 3195219) (lf 7748542328248197529636) (lf 1187857)) (node (lf 16174686381) (lf 6862900449926877265948) (lf 16174686381) (lf 16174686381)) (node (lf 131405532717199) (lf 9371909859828724056118) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773255855) (lf 1107994370789785670) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 84023517546404981246148614) (lf 1135014318145765392) (lf 134154512400466) (lf 84023517546404981246148614)) (node (lf 9076653869361651925158) (lf 6715371534432717832222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641470487) (lf 9372063014101892137072) (lf 52232641470487) (lf 52232641470487)) (node (lf 9372063017957968363734) (lf 9076743914961557405704) (lf 9372063017957968363734) (lf 9372063017957968363734)))) (node (node (node (lf 1155205) (lf 2105585) (lf 8781596013080202592270) (lf 1155205)) (node (lf 1318945) (lf 9371864802941729341456) (lf 1318945) (lf 1318945)) (node (lf 4228243487) (lf 7600869298665473605672) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 2105366) (lf 6241820749) (lf 6241820749))) (node (node (lf 24740957921293) (lf 3506473) (lf 6567788572444494970906) (lf 24740957921293)) (node (lf 1523884) (lf 6715425574329711493144) (lf 1523884) (lf 1523884)) (node (lf 119310502125705) (lf 8043708253324154880046) (lf 119310502125705) (lf 119310502125705)) (node (lf 16242229442) (lf 1157559255793827878) (lf 16242229442) (lf 16242229442))) (node (node (lf 114908697043081) (lf 3490145) (lf 108862791794726) (lf 114908697043081)) (node (lf 837769598330101906) (lf 7379454319987958022172) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 5436448785) (lf 8043708259921224646714) (lf 5436448785) (lf 5436448785)) (node (lf 16443662515) (lf 1108000967859552338) (lf 16443662515) (lf 16443662515))) (node (node (lf 50031738724379) (lf 878294296917508126) (lf 9002956972751445442630) (lf 50031738724379)) (node (lf 12416639145) (lf 7379481342685233922078) (lf 12416639145) (lf 12416639145)) (node (lf 999917878962176198) (lf 1157533965012746248) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16712130745) (lf 9002749775282748817420) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 891802890870751254) (lf 13355786375)) (node (lf 99517413531813) (lf 8043483061248158040088) (lf 99517413531813) (lf 99517413531813)) (node (lf 499769) (lf 7896044225443127574568) (lf 499769) (lf 499769)) (node (lf 6376087639) (lf 747686059164614682) (lf 6376087639) (lf 6376087639))) (node (node (lf 918828892453732493) (lf 3424567) (lf 137449289236506) (lf 918828892453732493)) (node (lf 61026049777679) (lf 7896044216647034552344) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 7822320306140008218676) (lf 1679437) (lf 1679437)) (node (lf 16711999657) (lf 1107983375673507890) (lf 16711999657) (lf 16711999657))) (node (node (lf 14161240211) (lf 3506545) (lf 9224317884044176670758) (lf 14161240211)) (node (lf 134702322573477) (lf 7896026204447548293148) (lf 134702322573477) (lf 134702322573477)) (node (lf 1522266157846528083) (lf 9372062992111659581512) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727329169461) (lf 76974940848136) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 102815008776339) (lf 1144026468625399884) (lf 9224471046013926146158) (lf 102815008776339)) (node (lf 94905178124558541550665754) (lf 9297978755151535980574) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384981) (lf 891801246301208588) (lf 14564384981) (lf 14564384981)) (node (lf 138005018534075) (lf 891789699281633292) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 79790579942186610048679940) (lf 3227927) (lf 1071954575231434774) (lf 79790579942186610048679940)) (node (lf 96218610196615) (lf 9371657641756916432920) (lf 96218610196615) (lf 96218610196615)) (node (lf 2105529) (lf 9371909852132142661672) (lf 2105529) (lf 2105529)) (node (lf 14967038111) (lf 1157560354500165658) (lf 14967038111) (lf 14967038111))) (node (node (lf 81605370723237347941498886) (lf 3293511) (lf 7453286336677250744356) (lf 81605370723237347941498886)) (node (lf 131403384938639) (lf 9298086838244058185752) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197556295) (lf 8043681236124437119030) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792233005) (lf 15972966510) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14295670917) (lf 3244411) (lf 9076870038840868192306) (lf 14295670917)) (node (lf 65424633258023) (lf 9150485866255372320796) (lf 65424633258023) (lf 65424633258023)) (node (lf 12544308438262711230546) (lf 9371927887421373104206) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 66528440148023) (lf 84671522357256) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10478164998020239958028) (lf 6715317483540607893520) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 138001260109979) (lf 9150485867354883948574) (lf 138001260109979) (lf 138001260109979)) (node (lf 50033349713947) (lf 1157509776159227918) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792886373586534460) (lf 6051225688587089690638) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 1597573) (lf 9445881521099734106334) (lf 9076599803072016171022) (lf 1597573)) (node (lf 52231030431767) (lf 8043564121643404345360) (lf 52231030431767) (lf 52231030431767)) (node (lf 16980091061) (lf 9372026940224896368670) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855771) (lf 1107974028549603342) (lf 138003407855771) (lf 138003407855771))) (node (node (lf 7379454317793767399556) (lf 3359007) (lf 1108000964973576214) (lf 7379454317793767399556)) (node (lf 12416524455) (lf 6641611576436974796824) (lf 12416524455) (lf 12416524455)) (node (lf 127007486173319) (lf 9371765740242601426990) (lf 127007486173319) (lf 127007486173319)) (node (lf 1810641) (lf 17248337958) (lf 1810641) (lf 1810641))) (node (node (lf 44531361898505) (lf 3342675) (lf 8781596025174830497828) (lf 44531361898505)) (node (lf 1466419) (lf 7822131141761518780444) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297862) (lf 9372026953419035902006) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144046262788145326) (lf 945866983227408458) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 10330573028833030774806) (lf 878300893584719896) (lf 16375513196) (lf 10330573028833030774806)) (node (lf 1107989974220161190) (lf 7600815249972386922526) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 65427317907479) (lf 17247862817) (lf 65427317907479) (lf 65427317907479)) (node (lf 9372063017957162926262) (lf 7453124193896525578252) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1006706695) (lf 3227907) (lf 1107963581578444814) (lf 1006706695)) (node (lf 270353) (lf 9371873810140984098832) (lf 270353) (lf 270353)) (node (lf 12819325103) (lf 9150395800859894513704) (lf 12819325103) (lf 12819325103)) (node (lf 8389369885) (lf 141300800765974) (lf 8389369885) (lf 8389369885))) (node (node (lf 42334217805837) (lf 3440941) (lf 8781397861293667696666) (lf 42334217805837)) (node (lf 11068316686594672459788) (lf 6863008534118911098904) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1663051) (lf 9371900848231422787630) (lf 1663051) (lf 1663051)) (node (lf 195720855257124) (lf 1157562554328760358) (lf 195720855257124) (lf 195720855257124))) (node (node (lf 7674638256168252833928) (lf 3178861) (lf 130853024677926) (lf 7674638256168252833928)) (node (lf 1482805) (lf 9150341751067296202780) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 8043744288718243676218) (lf 14027448525) (lf 14027448525)) (node (lf 16846315731) (lf 134151224066156) (lf 16846315731) (lf 16846315731))) (node (node (lf 50031738740763) (lf 900827139132686376) (lf 9224480031222948347974) (lf 50031738740763)) (node (lf 12416622745) (lf 8855220868584682405918) (lf 12416622745) (lf 12416622745)) (node (lf 1108007568553951430) (lf 1125988426656464904) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056315) (lf 9076545758776975998988) (lf 2056315) (lf 2056315)))) (node (node (node (lf 891803995215036551) (lf 3195149) (lf 1071946878649925654) (lf 891803995215036551)) (node (lf 810742502202318980) (lf 6641539518842936737816) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 96718788214909369626001440) (lf 7822320299542938452008) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054863) (lf 10335821850) (lf 6376054863) (lf 6376054863))) (node (node (lf 17043571204107) (lf 3350935) (lf 9224263834251578359834) (lf 17043571204107)) (node (lf 11879702695) (lf 7896107267041817853976) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082829) (lf 9298086853637220974644) (lf 114912724082829) (lf 114912724082829)) (node (lf 16174882985) (lf 17248600134) (lf 16174882985) (lf 16174882985))) (node (node (lf 14295441555) (lf 3277175) (lf 11946262578) (lf 14295441555)) (node (lf 16443187381) (lf 7379535384781250838556) (lf 16443187381) (lf 16443187381)) (node (lf 120410953392339) (lf 9298140910026889052236) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028053) (lf 78074452492296) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 837756402579759250) (lf 1144027568137027662) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 138001394393267) (lf 7600896314765679738910) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564368585) (lf 1157540562351046668) (lf 14564368585) (lf 14564368585)) (node (lf 1135045111048782010) (lf 8781596011980690964492) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 110510650499207) (lf 3375385) (lf 13288128534) (lf 110510650499207)) (node (lf 127005875364007) (lf 6715371531134182948888) (lf 127005875364007) (lf 127005875364007)) (node (lf 9445588753034933305504) (lf 9371765739143089799212) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 778333) (lf 11007172644) (lf 778333) (lf 778333))) (node (node (lf 113809185431687) (lf 3490121) (lf 108862657576996) (lf 113809185431687)) (node (lf 7583703087) (lf 8855401009271242670104) (lf 7583703087) (lf 7583703087)) (node (lf 61029271330831) (lf 7896125297933001785398) (lf 61029271330831) (lf 61029271330831)) (node (lf 69826572574767) (lf 16510099574) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954862087250788484) (lf 3391869) (lf 130855172161606) (lf 954862087250788484)) (node (lf 65425170161687) (lf 8043708243428550230044) (lf 65425170161687) (lf 65425170161687)) (node (lf 14564368595) (lf 9372026969911710318676) (lf 14564368595) (lf 14564368595)) (node (lf 1684415537855774774) (lf 97865662087176) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 103914386186381) (lf 6420178585559972954128) (lf 103914386186381) (lf 103914386186381)) (node (lf 4094124085) (lf 9371864810638310735902) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357961242) (lf 1157516373229092878) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609606779068) (lf 7453223274187839537166) (lf 1153060609606779068) (lf 1153060609606779068))))) (node (node (node (node (lf 106662426886276) (lf 2105473) (lf 9530343438) (lf 106662426886276)) (node (lf 105014032031887) (lf 9371729694952907980816) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564735) (lf 7600833269868454576168) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675162) (lf 88521021014038) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 1812062219) (lf 3162407) (lf 1126035154961088534) (lf 1812062219)) (node (lf 101716168319113) (lf 7527055291976643887128) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486430125394151096454) (lf 7527172397661583638574) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2105561) (lf 1157536166049300518) (lf 2105561) (lf 2105561))) (node (node (lf 82209907429036952849072136) (lf 3424599) (lf 1125990074984267812) (lf 82209907429036952849072136)) (node (lf 1378131176279400466) (lf 9150296715071022415900) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 8781650092566125265038) (lf 7822320309438543102010) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577380161132323012656) (lf 1157555959674814538) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14563877001) (lf 963877532842246168) (lf 135255903092846) (lf 14563877001)) (node (lf 8120639543) (lf 9150341752166807830558) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215052822) (lf 725156514947497992) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528440393785) (lf 6125012663782550487052) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 1543626759) (lf 3293443) (lf 801725399422943254) (lf 1543626759)) (node (lf 1319057) (lf 5829873772398985314328) (lf 1319057) (lf 1319057)) (node (lf 12819292319) (lf 7822239234749645635624) (lf 12819292319) (lf 12819292319)) (node (lf 14832853149) (lf 17247862806) (lf 14832853149) (lf 14832853149))) (node (node (lf 112710479126669) (lf 3195187) (lf 9224173762259030786074) (lf 112710479126669)) (node (lf 12684992677) (lf 7822239225953552613400) (lf 12684992677) (lf 12684992677)) (node (lf 1486230763086635018) (lf 9371927869829187059758) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1892519) (lf 1157533967831318578) (lf 1892519) (lf 1892519))) (node (node (lf 5570224147) (lf 3285391) (lf 7453376409769309945894) (lf 5570224147)) (node (lf 11363464596172608782372) (lf 8043555121041219354652) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027432137) (lf 8855419042361449857082) (lf 14027432137) (lf 14027432137)) (node (lf 2007157) (lf 141304022384748) (lf 2007157) (lf 2007157))) (node (node (lf 85232590957988797898440714) (lf 981891932828155950) (lf 9076870052035007725642) (lf 85232590957988797898440714)) (node (lf 16711622809) (lf 7379508364282998194206) (lf 16711622809) (lf 16711622809)) (node (lf 8120901719) (lf 725164211797442572) (lf 8120901719) (lf 8120901719)) (node (lf 69827243499579) (lf 108861046964236) (lf 69827243499579) (lf 69827243499579)))) (node (node (node (lf 22541129293829) (lf 3293455) (lf 909818389160312854) (lf 22541129293829)) (node (lf 98967590576260) (lf 7526983234382605828120) (lf 98967590576260) (lf 98967590576260)) (node (lf 1564833) (lf 9298059825442386935848) (lf 1564833) (lf 1564833)) (node (lf 6375989279) (lf 909815645750247450) (lf 6375989279) (lf 6375989279))) (node (node (lf 43432789811215) (lf 3473729) (lf 1107970178648211482) (lf 43432789811215)) (node (lf 131403519221903) (lf 9298059816646293913624) (lf 131403519221903) (lf 131403519221903)) (node (lf 114362968260748) (lf 9372080995515052818484) (lf 114362968260748) (lf 114362968260748)) (node (lf 131956832010408) (lf 17248632906) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 12147990681) (lf 3408249) (lf 137450899849266) (lf 12147990681)) (node (lf 9002857885867424759972) (lf 7896044218846057807900) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8929206034056162730178) (lf 8043744299713359953998) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1135043461982863572) (lf 9076437670186895654920) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 981886983952621714) (lf 1135026965952036954) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325107) (lf 9150422816960100646942) (lf 12819325107) (lf 12819325107)) (node (lf 14564270233) (lf 1157559254048997388) (lf 14564270233) (lf 14564270233)) (node (lf 68727732084829) (lf 9224479999337111142412) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 92918464454789) (lf 3490073) (lf 15972810774) (lf 92918464454789)) (node (lf 1035927981531652230) (lf 7600815246673852039192) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1630279) (lf 7896107278036934131756) (lf 1630279) (lf 1630279)) (node (lf 761937) (lf 909817295487451172) (lf 761937) (lf 761937))) (node (node (lf 113810124955783) (lf 3260747) (lf 130852890460196) (lf 113810124955783)) (node (lf 7583703081) (lf 9372026936926361485336) (lf 7583703081) (lf 7583703081)) (node (lf 114912858300559) (lf 8855364996966898057270) (lf 114912858300559) (lf 114912858300559)) (node (lf 13503584177088541343790) (lf 909835987185123398) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 30238650343447) (lf 3506557) (lf 115462277578826) (lf 30238650343447)) (node (lf 101717107957927) (lf 9150566931048665137180) (lf 101717107957927) (lf 101717107957927)) (node (lf 16443449557) (lf 9371927891819419615318) (lf 16443449557) (lf 16443449557)) (node (lf 140204444672183) (lf 115457848393736) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14832345229) (lf 7526983229984559317008) (lf 14832345229) (lf 14832345229)) (node (lf 4094074925) (lf 9150512888952648220702) (lf 4094074925) (lf 4094074925)) (node (lf 121510733439131) (lf 17248141326) (lf 121510733439131) (lf 121510733439131)) (node (lf 69827243728959) (lf 9002749776382260445198) (lf 69827243728959) (lf 69827243728959)))))) (node (node (node (node (node (lf 155653) (lf 115457138711704186097745982) (lf 7453232281387094294542) (lf 155653)) (node (lf 34636696870935) (lf 9150296708473952649232) (lf 34636696870935) (lf 34636696870935)) (node (lf 8389107741) (lf 8855401012569777553438) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356819) (lf 945844441963970574) (lf 138003676356819) (lf 138003676356819))) (node (node (lf 110512261177481) (lf 3293467) (lf 945864778902454294) (lf 110512261177481)) (node (lf 97318121824421) (lf 9150341748868272947224) (lf 97318121824421) (lf 97318121824421)) (node (lf 118211393167559) (lf 9298140892434703007788) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194915959185433296928) (lf 1107975679092113444) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 927837190414786694) (lf 3457357) (lf 7748524313849688014884) (lf 927837190414786694)) (node (lf 16174686383) (lf 6420178592157042720796) (lf 16174686383) (lf 16174686383)) (node (lf 131405532717255) (lf 8855401025763917086774) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507191861423) (lf 141300532609094) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 47832447049751) (lf 3473791) (lf 137452510462026) (lf 47832447049751)) (node (lf 135801968418983) (lf 6346436652957855711262) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106587159) (lf 9372081014206750490710) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310323383) (lf 137448081276936) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 9463472261) (lf 2105599) (lf 7748524301755060109326) (lf 9463472261)) (node (lf 999903581619609754) (lf 9371765723749927010320) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 4228309039) (lf 7895990182247599030312) (lf 4228309039) (lf 4228309039)) (node (lf 6241869909) (lf 97867339808790) (lf 6241869909) (lf 6241869909))) (node (node (lf 42333143932939) (lf 3326247) (lf 8781388854094412939290) (lf 42333143932939)) (node (lf 12550791341) (lf 9150368770466037219352) (lf 12550791341) (lf 12550791341)) (node (lf 1477229061658451976) (lf 9150485876150976970798) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1990887) (lf 1071947981584711718) (lf 1990887) (lf 1990887))) (node (node (lf 97316511015049) (lf 3408225) (lf 97867675353126) (lf 97316511015049)) (node (lf 102816619585683) (lf 6641584557038233780252) (lf 102816619585683) (lf 102816619585683)) (node (lf 7583965263) (lf 8043699252721969889338) (lf 7583965263) (lf 7583965263)) (node (lf 16577896691) (lf 141301337915474) (lf 16577896691) (lf 16577896691))) (node (node (lf 32437673631771) (lf 878301993364799516) (lf 7748542346939895201862) (lf 32437673631771)) (node (lf 8120639529) (lf 7527046288075924013086) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068499) (lf 747686057956655112) (lf 135804653068499) (lf 135804653068499)) (node (lf 13872528070710125068344) (lf 90169349013516) (lf 13872528070710125068344) (lf 13872528070710125068344)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 747687700647411734) (lf 4765048839)) (node (lf 2751766533) (lf 7379400274593406222360) (lf 2751766533) (lf 2751766533)) (node (lf 9371806279240076607646) (lf 7379535391378320605224) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832738461) (lf 141303753916438) (lf 14832738461) (lf 14832738461))) (node (node (lf 774704907479523460) (lf 3391797) (lf 130852219371546) (lf 774704907479523460)) (node (lf 1433647) (lf 9371765728147973521432) (lf 1433647) (lf 1433647)) (node (lf 113263389532354) (lf 7379517383576880857140) (lf 113263389532354) (lf 113263389532354)) (node (lf 16577781927) (lf 141299190431794) (lf 16577781927) (lf 16577781927))) (node (node (lf 1466515) (lf 3441009) (lf 9076707902657212792870) (lf 1466515)) (node (lf 12685058227) (lf 7379517370382741323804) (lf 12685058227) (lf 12685058227)) (node (lf 16174948497) (lf 9150539933640156676168) (lf 16174948497) (lf 16174948497)) (node (lf 8121131061) (lf 1157562559563251828) (lf 8121131061) (lf 8121131061))) (node (node (lf 102814874558611) (lf 981891933633462330) (lf 1099009158747635820) (lf 102814874558611)) (node (lf 67623924949019) (lf 7896026205547059920926) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901705) (lf 801729253753634828) (lf 8120901705) (lf 8120901705)) (node (lf 140204713140411) (lf 134149814779916) (lf 140204713140411) (lf 140204713140411)))) (node (node (node (lf 40133852274697) (lf 3490065) (lf 909824986230177814) (lf 40133852274697)) (node (lf 1324087979945549830) (lf 8855148807692109463576) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 2105533) (lf 7896161319033439420456) (lf 2105533) (lf 2105533)) (node (lf 14967070879) (lf 1157555956453589018) (lf 14967070879) (lf 14967070879))) (node (node (lf 43433863667727) (lf 3211591) (lf 7748380198661611896868) (lf 43433863667727)) (node (lf 16040583343) (lf 7896134288639582126104) (lf 16040583343) (lf 16040583343)) (node (lf 44535523139655) (lf 9297996782744185028662) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930605) (lf 1056876) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12147990661) (lf 3539321) (lf 9002956961756329164850) (lf 12147990661)) (node (lf 34638307680295) (lf 9371783744745506291740) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 8855419053356566134862) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 909801896485765128) (lf 2023543) (lf 2023543))) (node (node (lf 10478164982626875817996) (lf 6715299469142098378768) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 138001528610971) (lf 7822320294045380313118) (lf 138001528610971) (lf 138001528610971)) (node (lf 52232909905947) (lf 88520215674894) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727329366077) (lf 891790796242731022) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1161938600137375748) (lf 140204578824383) (lf 801718806245687310) (lf 1161938600137375748)) (node (lf 52231030431771) (lf 8043555114444149587984) (lf 52231030431771) (lf 52231030431771)) (node (lf 16980091067) (lf 9150566932148176764958) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356763) (lf 1157555955648282638) (lf 138003676356763) (lf 138003676356763))) (node (node (lf 7379454313395251101828) (lf 3440925) (lf 1107996566926999574) (lf 7379454313395251101828)) (node (lf 97318121824393) (lf 7379472332187444281368) (lf 97318121824393) (lf 97318121824393)) (node (lf 127007083520135) (lf 7600878309163263246382) (lf 127007083520135) (lf 127007083520135)) (node (lf 2105567) (lf 801732003941990438) (lf 2105567) (lf 2105567))) (node (node (lf 9346855575561) (lf 3227987) (lf 8781559996377811468324) (lf 9346855575561)) (node (lf 11879653521) (lf 7379409283991684235292) (lf 11879653521) (lf 11879653521)) (node (lf 122609439662223) (lf 9298140897932261146678) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144046262788341966) (lf 1157560357452955718) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 84023517546408279781031942) (lf 878288798956634136) (lf 135254024044626) (lf 84023517546408279781031942)) (node (lf 1107989974287311026) (lf 6862945487022662680606) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 65426781003847) (lf 9372081028500401651824) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372063017957968363702) (lf 1107960283043561480) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 9002956941965119864846) (lf 11074117765)) (node (lf 270367) (lf 7896134284241535614992) (lf 270367) (lf 270367)) (node (lf 8523341871) (lf 7822230227550390878248) (lf 8523341871) (lf 8523341871)) (node (lf 8389369941) (lf 108862456250390) (lf 8389369941) (lf 8389369941))) (node (node (lf 42333143965709) (lf 3522857) (lf 91269800181786) (lf 42333143965709)) (node (lf 1523886) (lf 7379508360984463310872) (lf 1523886) (lf 1523886)) (node (lf 13490512009) (lf 9150512897748741242926) (lf 13490512009) (lf 13490512009)) (node (lf 958573) (lf 1107976778603741222) (lf 958573) (lf 958573))) (node (node (lf 6493974569610265067656) (lf 3514795) (lf 111061815083046) (lf 6493974569610265067656)) (node (lf 1089971177462849682) (lf 7600815248872875294748) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 7583965257) (lf 9298086856935755857978) (lf 7583965257) (lf 7583965257)) (node (lf 16846348531) (lf 1157560358258262098) (lf 16846348531) (lf 16846348531))) (node (node (lf 50029859659795) (lf 878304192522305566) (lf 9224317901636362715206) (lf 50029859659795)) (node (lf 12416639129) (lf 7527055295275178770462) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568621101266) (lf 1157540562082611208) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16712114393) (lf 9076536751577721241612) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 909817289648668694) (lf 11208351879)) (node (lf 95119098552453) (lf 6198817661073102192664) (lf 95119098552453) (lf 95119098552453)) (node (lf 499761) (lf 8043618178033072422952) (lf 499761) (lf 499761)) (node (lf 6376087631) (lf 1157516374034399258) (lf 6376087631) (lf 6376087631))) (node (node (lf 918828892453707908) (lf 3522871) (lf 7453376403172240179226) (lf 918828892453707908)) (node (lf 11142112670088899641358) (lf 8043618169236979400728) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 59928551710733) (lf 7896107282434980642868) (lf 59928551710733) (lf 59928551710733)) (node (lf 15503794345) (lf 1157560356110778418) (lf 15503794345) (lf 15503794345))) (node (node (lf 14161436819) (lf 3539313) (lf 108863597101106) (lf 14161436819)) (node (lf 16443154611) (lf 8043600157037493141532) (lf 16443154611) (lf 16443154611)) (node (lf 1522263958689046546) (lf 9372081006510169096264) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 7852433461) (lf 639585915353808904) (lf 7852433461) (lf 7852433461))) (node (node (lf 120407194820755) (lf 963883583041880142) (lf 9224480053213180903534) (lf 120407194820755)) (node (lf 11585104751533025091610) (lf 9371765731446508404766) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384969) (lf 1157533965281181708) (lf 14564384969) (lf 14564384969)) (node (lf 1144052860663513306) (lf 7748542315054057996300) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 79791760605869319544422404) (lf 3277079) (lf 1098976173398310934) (lf 79791760605869319544422404)) (node (lf 100616656707719) (lf 6346436649659320827928) (lf 100616656707719) (lf 100616656707719)) (node (lf 1450145) (lf 9372026945722454507560) (lf 1450145) (lf 1450145)) (node (lf 17114587343) (lf 1157562553523453978) (lf 17114587343) (lf 17114587343))) (node (node (lf 81605370723245044522893318) (lf 3342663) (lf 7748434241857140441124) (lf 81605370723245044522893318)) (node (lf 8781505959783715618958) (lf 9371873814539030609944) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 43435743043599) (lf 9150485880549023481910) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788193594314162220) (lf 17248927854) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 810733705035399300) (lf 3277179) (lf 111063962566726) (lf 810733705035399300)) (node (lf 65424633258007) (lf 9371846795140289593372) (lf 65424633258007) (lf 65424633258007)) (node (lf 1531287651155091538) (lf 9372026966613175435342) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 69826975031351) (lf 90169080578056) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10537361549) (lf 6862891436130552741904) (lf 10537361549) (lf 10537361549)) (node (lf 16845856923) (lf 9298059819944828796958) (lf 16845856923) (lf 16845856923)) (node (lf 67626072694811) (lf 738678859104550926) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245757) (lf 84671925010446) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 1204359) (lf 9445881521099733975230) (lf 108861181181966) (lf 1204359)) (node (lf 86441664369572614550798358) (lf 8855220860888101011472) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12684992669) (lf 9372062969021915398174) (lf 12684992669) (lf 12684992669)) (node (lf 138003407790235) (lf 1157560353694859278) (lf 138003407790235) (lf 138003407790235))) (node (node (lf 1006739467) (lf 3440927) (lf 130849266565142) (lf 1006739467)) (node (lf 11342766217) (lf 6715398552731947221016) (lf 11342766217) (lf 11342766217)) (node (lf 127008023044231) (lf 8043618181331607306286) (lf 127008023044231) (lf 127008023044231)) (node (lf 2105565) (lf 891803996489564198) (lf 2105565) (lf 2105565))) (node (node (lf 44531361882121) (lf 3391829) (lf 9002956954059747770404) (lf 44531361882121)) (node (lf 32439284441139) (lf 7895918118056491204636) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191291231262545068174) (lf 9298276005921082507318) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1144045712428351662) (lf 1157540566511796298) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 84628054252200188107210760) (lf 878301993096364056) (lf 16509747308) (lf 84628054252200188107210760)) (node (lf 1515577) (lf 7822176178857304195102) (lf 1515577) (lf 1515577)) (node (lf 65426780905495) (lf 141303216980001) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372058511608756486326) (lf 639588120148426764) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1125977980356362254) (lf 1543577607)) (node (lf 1319071) (lf 9298122862643030704144) (lf 1319071) (lf 1319071)) (node (lf 12819325087) (lf 9371756729744811786280) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 115459526115350) (lf 14832853205) (lf 14832853205))) (node (node (lf 81000834017446539126980612) (lf 3457325) (lf 9224119719063502241818) (lf 81000834017446539126980612)) (node (lf 90673421238059478307602444) (lf 7379517368183718068248) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 50033081294923) (lf 9150548926545760272430) (lf 50033081294923) (lf 50033081294923)) (node (lf 1958119) (lf 11946696754) (lf 1958119) (lf 1958119))) (node (node (lf 1204243) (lf 3211631) (lf 134151559610406) (lf 1204243)) (node (lf 31339638579237) (lf 9297915703657241051164) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027448521) (lf 9150548933142830039098) (lf 14027448521) (lf 14027448521)) (node (lf 16846315699) (lf 141303619682412) (lf 16846315699) (lf 16846315699))) (node (node (lf 50031738707979) (lf 981891932425502760) (lf 1071967769371443274) (lf 50031738707979)) (node (lf 16711622837) (lf 9150368773764572102686) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 725157614727577612) (lf 1777753) (lf 1777753)) (node (lf 69827377979483) (lf 97865930522636) (lf 69827377979483) (lf 69827377979483)))) (node (node (node (lf 1122313) (lf 3244301) (lf 1107975676205760534) (lf 1122313)) (node (lf 98967590600869) (lf 6715326495137909162008) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564861) (lf 7896107275837910876200) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 17248239642) (lf 8523604055) (lf 8523604055))) (node (node (lf 25839664226315) (lf 3375425) (lf 945840591391571994) (lf 25839664226315)) (node (lf 11879702671) (lf 8043681219631762702360) (lf 11879702671) (lf 11879702671)) (node (lf 121509793849485) (lf 9298122882434240004148) (lf 121509793849485) (lf 121509793849485)) (node (lf 16711753897) (lf 13556596769) (lf 16711753897) (lf 16711753897))) (node (node (lf 12147990675) (lf 3309943) (lf 130853829984306) (lf 12147990675)) (node (lf 12685058213) (lf 7527109337371195686940) (lf 12685058213) (lf 12685058213)) (node (lf 120410819158163) (lf 9372026965513663807564) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104933028021) (lf 7305550239107557474312) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 981871590655615122) (lf 981902379597906006) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685107355) (lf 7896044219945569435678) (lf 12685107355) (lf 12685107355)) (node (lf 16711885013) (lf 141296640294924) (lf 16711885013) (lf 16711885013)) (node (lf 1144052310303523002) (lf 9224317869750525509644) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 92919001325703) (lf 3408153) (lf 13556596758) (lf 92919001325703)) (node (lf 1035927981531660455) (lf 6862945483724127797272) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1630403) (lf 7379535393577343860780) (lf 1630403) (lf 1630403)) (node (lf 778329) (lf 11006910500) (lf 778329) (lf 778329))) (node (node (lf 96217938927759) (lf 3539273) (lf 111061680865316) (lf 96217938927759)) (node (lf 3288702993) (lf 9150548914451132366872) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644900102929465414) (lf 9371864823832450269238) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856700463) (lf 17248993398) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 954862087519223940) (lf 3416479) (lf 134153707094086) (lf 954862087519223940)) (node (lf 65424633159703) (lf 9371873816738053865500) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206611) (lf 9372081013107238862932) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204444672243) (lf 7748434226463977652232) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 121506572230797) (lf 6641539514444890226704) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094124077) (lf 7896134291938117009438) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357895706) (lf 801729253887852558) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609204125884) (lf 7748371179367729233934) (lf 1153060609204125884) (lf 1153060609204125884))))) (node (node (node (node (lf 1089541) (lf 1056895) (lf 130851414065166) (lf 1089541)) (node (lf 122606218076303) (lf 7527091316375616405520) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341815) (lf 6641611585233067819048) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029609626) (lf 141297579147286) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 5033287691) (lf 3211559) (lf 6567779565245240213530) (lf 5033287691)) (node (lf 12416524453) (lf 7600842268271616311320) (lf 12416524453) (lf 12416524453)) (node (lf 8486466154191170060422) (lf 7600959373956556062766) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1777825) (lf 945847192018108454) (lf 1777825) (lf 1777825))) (node (node (lf 82209907429036952849055752) (lf 3539287) (lf 9076870031144286797860) (lf 82209907429036952849055752)) (node (lf 1378133375302656018) (lf 9297870667660967264284) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 8781650092016033906830) (lf 7896107285733515526202) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132188794928) (lf 1107996569813041226) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 14564139161) (lf 981891931351760920) (lf 137454926381166) (lf 14564139161)) (node (lf 3825639465) (lf 9297915704756752678942) (lf 3825639465) (lf 3825639465)) (node (lf 119311441748167) (lf 1157502079175065608) (lf 119311441748167) (lf 119311441748167)) (node (lf 13872528070710259515480) (lf 84671790792716) (lf 13872528070710259515480) (lf 13872528070710259515480)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 10334978070) (lf 2617368583)) (node (lf 1351717) (lf 6198808653873847435288) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 7896026211044618059816) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 141303216979990) (lf 14832804045) (lf 14832804045))) (node (node (lf 112711552868493) (lf 3227955) (lf 108861986488346) (lf 112711552868493)) (node (lf 11611185293) (lf 7896026202248525037592) (lf 11611185293) (lf 11611185293)) (node (lf 1486237360156401674) (lf 9150666020136072118318) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16577847527) (lf 909824992068845618) (lf 16577847527) (lf 16577847527))) (node (node (lf 3422773267) (lf 3309935) (lf 8781541983078813581350) (lf 3422773267)) (node (lf 11363716799950966136882) (lf 6715398554930970476572) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16174948557) (lf 9150566947541339553850) (lf 16174948557) (lf 16174948557)) (node (lf 8389599349) (lf 1157559260625666158) (lf 8389599349) (lf 8389599349))) (node (node (lf 85232590957989897410068490) (lf 981891933230809140) (lf 9224444004624952574026) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 8043591150937750011934) (lf 1531963) (lf 1531963)) (node (lf 5973401625) (lf 1157509776025010188) (lf 5973401625) (lf 5973401625)) (node (lf 1702429936701104218) (lf 111060070252556) (lf 1702429936701104218) (lf 1702429936701104218)))) (node (node (node (lf 40133315338245) (lf 3375377) (lf 945847186716147734) (lf 40133315338245)) (node (lf 1368103) (lf 7600770210677578252312) (lf 1368103) (lf 1368103)) (node (lf 2105535) (lf 9371864816135868874792) (lf 2105535) (lf 2105535)) (node (lf 8523603999) (lf 1157536165243994138) (lf 8523603999) (lf 8523603999))) (node (node (lf 43433863553039) (lf 3506497) (lf 6567788577942053109796) (lf 43433863553039)) (node (lf 12819226791) (lf 9371846792941266337816) (lf 12819226791) (lf 12819226791)) (node (lf 990906280989769868) (lf 7379535399074901999670) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136354878521512) (lf 14094180434) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 14295474329) (lf 3424633) (lf 7748524321546269409330) (lf 14295474329)) (node (lf 1499191) (lf 8043618171436002656284) (lf 1499191) (lf 1499191)) (node (lf 8043744303020015894674) (lf 8855401038958056620110) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135043461982863540) (lf 738665108095549448) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1286173) (lf 1144034165206794330) (lf 1286173) (lf 1286173)) (node (lf 105015911276699) (lf 9297996769550045495326) (lf 105015911276699) (lf 105015911276699)) (node (lf 16711884953) (lf 1107974028415385612) (lf 16711884953) (lf 16711884953)) (node (lf 68727732084797) (lf 738668406630432782) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 110510650499205) (lf 3522841) (lf 16375513110) (lf 110510650499205)) (node (lf 1384489) (lf 7822176175558769311768) (lf 1384489) (lf 1384489)) (node (lf 47834057990151) (lf 9150485875051465343020) (lf 47834057990151) (lf 47834057990151)) (node (lf 1056861) (lf 1157536165915082788) (lf 1056861) (lf 1056861))) (node (node (lf 113811198697607) (lf 3293515) (lf 134151425392676) (lf 113811198697607)) (node (lf 7583703057) (lf 9372062965723380514840) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967751) (lf 9150512902146787754038) (lf 131405666967751) (lf 131405666967751)) (node (lf 1648386740299874350) (lf 1157536168196784198) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 47830836387863) (lf 3539325) (lf 13556875338) (lf 47830836387863)) (node (lf 135802102669491) (lf 9298140883638609985564) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443482325) (lf 9150666042126304673878) (lf 16443482325) (lf 16443482325)) (node (lf 136905775308983) (lf 9127690248) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14832607389) (lf 7600770206279531741200) (lf 14832607389) (lf 14832607389)) (node (lf 4094074909) (lf 9298086841542593069086) (lf 4094074909) (lf 4094074909)) (node (lf 138003542139083) (lf 891801246435426318) (lf 138003542139083) (lf 138003542139083)) (node (lf 69827243663423) (lf 9076536752677232869390) (lf 69827243663423) (lf 69827243663423)))))) (node (node (node (node (node (lf 90119) (lf 115457138711701987074490430) (lf 8781397854696597929998) (lf 90119)) (node (lf 52228882915351) (lf 9297870661063897497616) (lf 52228882915351) (lf 52228882915351)) (node (lf 12685107381) (lf 9298122870339612098590) (lf 12685107381) (lf 12685107381)) (node (lf 122610245066907) (lf 1157540562485264398) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 110512261243017) (lf 3326235) (lf 1071965570347876374) (lf 110512261243017)) (node (lf 101716168335525) (lf 9297915701458217795608) (lf 101716168335525) (lf 101716168335525)) (node (lf 127007486189767) (lf 9372026947921477763116) (lf 127007486189767) (lf 127007486189767)) (node (lf 1827037) (lf 1157560355171254308) (lf 1827037) (lf 1827037))) (node (node (lf 927837191354318991) (lf 3490125) (lf 8781541981979301953572) (lf 927837191354318991)) (node (lf 11879686313) (lf 6641539521041959993372) (lf 11879686313) (lf 11879686313)) (node (lf 113813078204559) (lf 9150548930943806783542) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773452495) (lf 1157555959406379078) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 84022336846697872777953286) (lf 3506559) (lf 14093746258) (lf 84022336846697872777953286)) (node (lf 135802505322663) (lf 6420223629252828135454) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106488855) (lf 9372026973210245202010) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310192311) (lf 909801898767892488) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1122437) (lf 2105597) (lf 909805197302775822) (lf 1122437)) (node (lf 8191210140627843104910) (lf 8043618164838932889616) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228309023) (lf 6715425583125804515368) (lf 4228309023) (lf 4228309023)) (node (lf 8389369947) (lf 141299189956630) (lf 8389369947) (lf 8389369947))) (node (node (lf 15944059559941) (lf 3424553) (lf 9076536759274302636058) (lf 15944059559941)) (node (lf 12483674284) (lf 9297942723055982067736) (lf 12483674284) (lf 12483674284)) (node (lf 14027399367) (lf 7600977388355065577518) (lf 14027399367) (lf 14027399367)) (node (lf 1892547) (lf 1157555957258895398) (lf 1892547) (lf 1892547))) (node (node (lf 114908697059465) (lf 3440993) (lf 7453286337776762372134) (lf 114908697059465)) (node (lf 133603213631667) (lf 6715371533333206204444) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436465169) (lf 9371864826031473524794) (lf 5436465169) (lf 5436465169)) (node (lf 16846332147) (lf 1157555960211685458) (lf 16846332147) (lf 16846332147))) (node (node (lf 50029859676187) (lf 878304192388087836) (lf 9076707920249398837318) (lf 50029859676187)) (node (lf 8120639513) (lf 8043555122140730982430) (lf 8120639513) (lf 8120639513)) (node (lf 135804116164807) (lf 10805641224) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130805) (lf 7453223273088327909388) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 801730896981164054) (lf 9597689991)) (node (lf 3020201989) (lf 7600761203478323494936) (lf 3020201989) (lf 3020201989)) (node (lf 516153) (lf 7600896320263237877800) (lf 516153) (lf 516153)) (node (lf 16980353181) (lf 137449758998550) (lf 16980353181) (lf 16980353181))) (node (node (lf 918820095555379332) (lf 3424565) (lf 134150754304026) (lf 918820095555379332)) (node (lf 26941189316623) (lf 7379535382582227583000) (lf 26941189316623) (lf 26941189316623)) (node (lf 119860459299010) (lf 9371765743541136310324) (lf 119860459299010) (lf 119860459299010)) (node (lf 15503777959) (lf 1157555958064201778) (lf 15503777959) (lf 15503777959))) (node (node (lf 1728659) (lf 3457393) (lf 9224281855247157641254) (lf 1728659)) (node (lf 134702859460787) (lf 7527091322972686172188) (lf 134702859460787) (lf 134702859460787)) (node (lf 1728595) (lf 9150548940839411433544) (lf 1728595) (lf 1728595)) (node (lf 66528305913909) (lf 1126035157578367094) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 120407060603027) (lf 981894683016511560) (lf 1126030756914511980) (lf 120407060603027)) (node (lf 11584834534455804051482) (lf 8043600158137004769310) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 5973286937) (lf 10805673996) (lf 5973286937) (lf 5973286937)) (node (lf 140204578857147) (lf 135249326424076) (lf 140204578857147) (lf 140204578857147)))) (node (node (node (lf 40134926016521) (lf 3522833) (lf 945853783786012694) (lf 40134926016521)) (node (lf 1324087980348203014) (lf 9150296712871999160344) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1515697) (lf 8043744278822639026216) (lf 1515697) (lf 1515697)) (node (lf 14967038159) (lf 1157559254988521498) (lf 14967038159) (lf 14967038159))) (node (node (lf 81604190059559036492267526) (lf 3227975) (lf 9076545771971115532324) (lf 81604190059559036492267526)) (node (lf 16040452239) (lf 8043708241229526974488) (lf 16040452239) (lf 16040452239)) (node (lf 44535523106831) (lf 7822320307239519846454) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129722466349) (lf 2105452) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14295474309) (lf 3195259) (lf 9076743938051301589042) (lf 14295474309)) (node (lf 34638307680279) (lf 7896107269240841109532) (lf 34638307680279) (lf 34638307680279)) (node (lf 64327403610195) (lf 9150566958536455831630) (lf 64327403610195) (lf 64327403610195)) (node (lf 69827109511255) (lf 1071931485487022088) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10478164998020239958042) (lf 7895891089861657165840) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12550824091) (lf 7896107270340352737310) (lf 12550824091) (lf 12550824091)) (node (lf 67626341195803) (lf 141296773808142) (lf 67626341195803) (lf 67626341195803)) (node (lf 114852675792889672658288700) (lf 1071934784021905422) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1106053) (lf 140204310388927) (lf 8781451897892126474254) (lf 1106053)) (node (lf 34636696838159) (lf 7600842263873569800208) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058221) (lf 9298140884738121613342) (lf 12685058221) (lf 12685058221)) (node (lf 138003407855819) (lf 1098966829294845966) (lf 138003407855819) (lf 138003407855819))) (node (node (lf 7379454317793297612932) (lf 3473693) (lf 1071972167417741334) (lf 7379454317793297612932)) (node (lf 11879653543) (lf 7600833261072361553944) (lf 11879653543) (lf 11879653543)) (node (lf 127008023109831) (lf 7896026214343152943150) (lf 127008023109831) (lf 127008023109831)) (node (lf 1826977) (lf 1157522971909570598) (lf 1826977) (lf 1826977))) (node (node (lf 44531361898509) (lf 3277139) (lf 9076707901557701165092) (lf 44531361898509)) (node (lf 16174686377) (lf 7526983236581629083676) (lf 16174686377) (lf 16174686377)) (node (lf 131405532684431) (lf 9150666024534118629430) (lf 131405532684431) (lf 131405532684431)) (node (lf 1144046262788341934) (lf 1126008769299300422) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1253401) (lf 878294296514854936) (lf 137453047332946) (lf 1253401)) (node (lf 1107986675685277862) (lf 7379454321087469649950) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 47834326425623) (lf 9372081032898448162936) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372063017957968232630) (lf 6051171644292049518604) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 1351813) (lf 3195139) (lf 1071934784022609934) (lf 1351813)) (node (lf 270365) (lf 8043708236831480463376) (lf 270365) (lf 270365)) (node (lf 8523341855) (lf 7896017203845363302440) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 141300532297750) (lf 6241820701) (lf 6241820701))) (node (node (lf 42334217707533) (lf 3375405) (lf 7453232287984164061210) (lf 42334217707533)) (node (lf 1417261) (lf 7600869289869380583448) (lf 1417261) (lf 1417261)) (node (lf 14027399305) (lf 9298086850338686091310) (lf 14027399305) (lf 14027399305)) (node (lf 892965) (lf 1157560355305472038) (lf 892965) (lf 892965))) (node (node (lf 7674638256168252850316) (lf 3539297) (lf 115459861659686) (lf 7674638256168252850316)) (node (lf 1089973376486105234) (lf 7895963154052764991516) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 5436416017) (lf 9371873833230728282170) (lf 5436416017) (lf 5436416017)) (node (lf 16577880275) (lf 1157562557281550418) (lf 16577880275) (lf 16577880275))) (node (node (lf 32437673615371) (lf 900827138461597726) (lf 1126008766681940038) (lf 32437673615371)) (node (lf 16711622839) (lf 7600842271570151194654) (lf 16711622839) (lf 16711622839)) (node (lf 1108004270019068102) (lf 141296371859464) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16712114361) (lf 9224110704167666089996) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 13355835527) (lf 3211529) (lf 945846087204503574) (lf 13355835527)) (node (lf 99517145063557) (lf 6346391613663047041048) (lf 99517145063557) (lf 99517145063557)) (node (lf 1056829) (lf 7527172394363048755240) (lf 1056829) (lf 1056829)) (node (lf 8523604059) (lf 1157522971104264218) (lf 8523604059) (lf 8523604059))) (node (node (lf 7527046286980976582788) (lf 3359035) (lf 7748524308352129875994) (lf 7527046286980976582788)) (node (lf 11142328850567662002214) (lf 7600959361861928157208) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 12249052440094493458444) (lf 8043681235024925491252) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16712081609) (lf 1157562555134066738) (lf 16712081609) (lf 16712081609))) (node (node (lf 10537345171) (lf 3211639) (lf 111062620389426) (lf 10537345171)) (node (lf 12416622757) (lf 8855256896282189807644) (lf 12416622757) (lf 12416622757)) (node (lf 1522266157712302098) (lf 9371900864724097204300) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 139104664576213) (lf 6051171642093026263048) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 120409073901723) (lf 981897981551394894) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107379) (lf 7379535385880762466334) (lf 12685107379) (lf 12685107379)) (node (lf 16711885015) (lf 909815644810723340) (lf 16711885015) (lf 16711885015)) (node (lf 1144052860663513274) (lf 9076707888363561631756) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 84122371432583) (lf 3293463) (lf 1107983372787269654) (lf 84122371432583)) (node (lf 127004935774343) (lf 6420223625954293252120) (lf 127004935774343) (lf 127004935774343)) (node (lf 2105521) (lf 9372062974519473537064) (lf 2105521) (lf 2105521)) (node (lf 14966972575) (lf 747687708901818404) (lf 14966972575) (lf 14966972575))) (node (node (lf 87420906365063) (lf 3424585) (lf 9076599815166644076580) (lf 87420906365063)) (node (lf 3288719401) (lf 7896161310237346398232) (lf 3288719401) (lf 3288719401)) (node (lf 61028197556239) (lf 9371846809433940754486) (lf 61028197556239) (lf 61028197556239)) (node (lf 1957999) (lf 16375881844) (lf 1957999) (lf 1957999))) (node (node (lf 954848893111255172) (lf 3309947) (lf 115462009143366) (lf 954848893111255172)) (node (lf 34638307581975) (lf 8043699236229295472668) (lf 34638307581975) (lf 34638307581975)) (node (lf 1531287651155116117) (lf 9372062995410194464846) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 1684415537923153974) (lf 7748371176069194350600) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 12684861595) (lf 8043483056850111528976) (lf 12684861595) (lf 12684861595)) (node (lf 9224227824150620029082) (lf 7600977379558972555294) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626072629275) (lf 1157515273717448718) (lf 67626072629275) (lf 67626072629275)) (node (lf 1153060609606975676) (lf 6567779558648170446862) (lf 1153060609606975676) (lf 1153060609606975676))))) (node (node (node (node (lf 1597575) (lf 9445881521099197104318) (lf 111060204470286) (lf 1597575)) (node (lf 86441664369572614550798350) (lf 9150368766067990708240) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 16980091053) (lf 9372080983420424912926) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675210) (lf 1125988427059118094) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 1812045835) (lf 3490079) (lf 1108016358136594454) (lf 1812045835)) (node (lf 97318121808009) (lf 6862972505321892069400) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486466157489772093634) (lf 9297996778346138517550) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1810593) (lf 1157533967026012198) (lf 1810593) (lf 1810593))) (node (node (lf 44533509398537) (lf 3424597) (lf 9076743930354720194596) (lf 44533509398537)) (node (lf 11289668611578937106450) (lf 8043492070646436053020) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 8781587041621250719886) (lf 9372062982216054931510) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1974385) (lf 111061479817290) (lf 1974385) (lf 1974385))) (node (node (lf 10330573028833030774792) (lf 900827138058944536) (lf 16778215532) (lf 10330573028833030774792)) (node (lf 3825655861) (lf 7895963155152276619294) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151174) (lf 141303619682337) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039929) (lf 9395421196) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2617319431) (lf 3260675) (lf 9076897040647423164430) (lf 2617319431)) (node (lf 1319069) (lf 9372026932528314974224) (lf 1319069) (lf 1319069)) (node (lf 17114325179) (lf 7379517376979811090472) (lf 17114325179) (lf 17114325179)) (node (lf 14832853197) (lf 141301337702422) (lf 14832853197) (lf 14832853197))) (node (node (lf 95117487743109) (lf 3506477) (lf 97866870046746) (lf 95117487743109)) (node (lf 11879686309) (lf 7527091320773662916632) (lf 11879686309) (lf 11879686309)) (node (lf 50033081278475) (lf 9371909855430677545006) (lf 50033081278475) (lf 50033081278475)) (node (lf 2023655) (lf 17248436274) (lf 2023655) (lf 2023655))) (node (node (lf 1812127763) (lf 3244399) (lf 135251071254566) (lf 1812127763)) (node (lf 33538661834789) (lf 6862963500321660567580) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948559) (lf 9298122885732774887482) (lf 16174948559) (lf 16174948559)) (node (lf 16309182643) (lf 141303753916524) (lf 16309182643) (lf 16309182643))) (node (node (lf 85231410240267290920763402) (lf 981891932693938220) (lf 1107996566927278154) (lf 85231410240267290920763402)) (node (lf 12416524441) (lf 9297942726354516951070) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 1157503178955145228) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979451) (lf 7748434228663000907788) (lf 69827377979451) (lf 69827377979451)))) (node (node (node (lf 13745036271623) (lf 3211535) (lf 1125990074983677974) (lf 13745036271623)) (node (lf 94569275629700) (lf 6862900447727854010392) (lf 94569275629700) (lf 94569275629700)) (node (lf 1564857) (lf 8043681228427855724584) (lf 1564857) (lf 1564857)) (node (lf 6376054815) (lf 891801247240732698) (lf 6376054815) (lf 6376054815))) (node (node (lf 43431850270731) (lf 3408193) (lf 8781596019677272358938) (lf 43431850270731)) (node (lf 16040468655) (lf 8855337958876459368472) (lf 16040468655) (lf 16040468655)) (node (lf 120960239378634) (lf 9298239976024551850036) (lf 120960239378634) (lf 120960239378634)) (node (lf 136355549855944) (lf 13557309514) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 14295474323) (lf 3342711) (lf 134152364916786) (lf 14295474323)) (node (lf 134702859460773) (lf 7600896313666168111132) (lf 134702859460773) (lf 134702859460773)) (node (lf 133605361377491) (lf 9372062994310682837068) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641074869) (lf 7748272096877392019464) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 981886983952629915) (lf 1080983770423492698) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16845873339) (lf 8043618172535514284062) (lf 16845873339) (lf 16845873339)) (node (lf 14564368537) (lf 1071945231396356108) (lf 14564368537) (lf 14564368537)) (node (lf 2072701) (lf 9076870017950147264524) (lf 2072701) (lf 2072701)))) (node (node (node (lf 110511187370119) (lf 3424537) (lf 14093533206) (lf 110511187370119)) (node (lf 1035923583082487942) (lf 7379454317788934766616) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1663171) (lf 8043618180232095678508) (lf 1663171) (lf 1663171)) (node (lf 778321) (lf 17248321572) (lf 778321) (lf 778321))) (node (node (lf 113811198713999) (lf 3195211) (lf 115459727441956) (lf 113811198713999)) (node (lf 7583703085) (lf 9371909843336049639448) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300615) (lf 7896134305132256542774) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826438094895) (lf 16778535034) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 954862087519273092) (lf 3441021) (lf 135253218738246) (lf 954862087519273092)) (node (lf 93696104730989123407855638) (lf 8043744272225569259548) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832804051) (lf 9150566962934502342742) (lf 14832804051) (lf 14832804051)) (node (lf 136905775538391) (lf 108860778528776) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 121508719730843) (lf 6715326490739862650896) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094124061) (lf 8043708244528061857822) (lf 4094124061) (lf 4094124061)) (node (lf 121510733439179) (lf 1157522970298957838) (lf 121510733439179) (lf 121510733439179)) (node (lf 2089087) (lf 738668411462385678) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 872488965) (lf 1056893) (lf 134149948997646) (lf 872488965)) (node (lf 122608365592731) (lf 7600878292670588829712) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228341807) (lf 6715398561528040243240) (lf 4228341807) (lf 4228341807)) (node (lf 9224362949183415074970) (lf 141298250317846) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 5033385995) (lf 3227943) (lf 90170288537626) (lf 5033385995)) (node (lf 11342749833) (lf 7822203197156533583896) (lf 11342749833) (lf 11342749833)) (node (lf 8486466157489704943750) (lf 7822320302841473335342) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2105553) (lf 1157540564095877158) (lf 2105553) (lf 2105553))) (node (node (lf 79724190736521) (lf 3359067) (lf 9224443983734231646244) (lf 79724190736521)) (node (lf 1378133375436873746) (lf 9371657643955939688476) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1712209) (lf 8043681238323460374586) (lf 1712209) (lf 1712209)) (node (lf 16175194321) (lf 1157560357721391178) (lf 16175194321) (lf 16175194321))) (node (node (lf 972878685320454280) (lf 878288799225069596) (lf 135256305746036) (lf 972878685320454280)) (node (lf 3825639449) (lf 9371702681051725103134) (lf 3825639449) (lf 3825639449)) (node (lf 135804250415315) (lf 1157503178686709768) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872528070710259515448) (lf 9076491715581447454732) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 4764852231) (lf 3326211) (lf 945840589646282774) (lf 4764852231)) (node (lf 29140078370853) (lf 6420169582758764707864) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819226783) (lf 8043600163634562908200) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 134151224066070) (lf 16980353237) (lf 16980353237))) (node (node (lf 95118293049477) (lf 3277107) (lf 111061009776666) (lf 95118293049477)) (node (lf 12684992653) (lf 8043600154838469885976) (lf 12684992653) (lf 12684992653)) (node (lf 1486237360290619402) (lf 9298276001523035996206) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16040911047) (lf 1157536166854606898) (lf 16040911047) (lf 16040911047))) (node (node (lf 5570256915) (lf 3342703) (lf 7748542329347709157414) (lf 5570256915)) (node (lf 11363716799950966136868) (lf 6862972507520915324956) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027432081) (lf 9298140900131284402234) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867093) (lf 1157560360137310318) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 87421711769747) (lf 963877534855512118) (lf 9224480033421971603530) (lf 87421711769747)) (node (lf 33539064487963) (lf 6863008537417445982238) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973385289) (lf 738678858970333196) (lf 5973385289) (lf 5973385289)) (node (lf 1702429936701104186) (lf 115458116829196) (lf 1702429936701104186) (lf 1702429936701104186)))) (node (node (node (lf 40133852209157) (lf 3408145) (lf 1071947978161569814) (lf 40133852209157)) (node (lf 30239724216359) (lf 7822131139562495524888) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548473) (lf 7822347321140702724136) (lf 1548473) (lf 1548473)) (node (lf 14967070935) (lf 945844442769276954) (lf 14967070935) (lf 14967070935))) (node (node (lf 25840603750411) (lf 3522881) (lf 91270471270436) (lf 25840603750411)) (node (lf 11745419407) (lf 7600977376260437671960) (lf 11745419407) (lf 11745419407)) (node (lf 120960038027404) (lf 7896044233139708969014) (lf 120960038027404) (lf 120960038027404)) (node (lf 136355549610152) (lf 17248698450) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 12147957893) (lf 3449251) (lf 9076689894855773044786) (lf 12147957893)) (node (lf 31339772796951) (lf 8855274910680699322396) (lf 31339772796951) (lf 31339772796951)) (node (lf 8929188018558074372242) (lf 9150548944137946316878) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1117027414004367540) (lf 747672307484508168) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 33537051025421) (lf 1135039060579942512) (lf 33537051025421) (lf 33537051025421)) (node (lf 138001528610995) (lf 9371783745845017919518) (lf 138001528610995) (lf 138001528610995)) (node (lf 1794139) (lf 1157560353560641548) (lf 1794139) (lf 1794139)) (node (lf 68727732019293) (lf 747675606019391502) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 110512261111941) (lf 3195163) (lf 16509747222) (lf 110512261111941)) (node (lf 22542605918217) (lf 7895963151853741735960) (lf 22542605918217) (lf 22542605918217)) (node (lf 1468216364308684806) (lf 8043699245025388494892) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 729169) (lf 141298250907684) (lf 729169) (lf 729169))) (node (node (lf 113811198828687) (lf 3342667) (lf 135250937036836) (lf 113811198828687)) (node (lf 11879702701) (lf 9372080980121890029592) (lf 11879702701) (lf 11879702701)) (node (lf 114912858267791) (lf 9298086854736732602422) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735783) (lf 945864784204152902) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 47832447000599) (lf 3359103) (lf 130855440597066) (lf 47832447000599)) (node (lf 135802102669479) (lf 9371927859933582409756) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269854716114) (lf 9372026971011221946454) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204310421719) (lf 130851011411976) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8117414157133615939724) (lf 7895918111459421437968) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8389107765) (lf 9371873817837565493278) (lf 8389107765) (lf 8389107765)) (node (lf 121510733373595) (lf 1157533965415399438) (lf 121510733373595) (lf 121510733373595)) (node (lf 69826975227999) (lf 9224110705267177717774) (lf 69826975227999) (lf 69826975227999)))))))
set_option maxRecDepth 524288 in
private def p40780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c441a8869121a4a140c44597800a00049508597031221a441889670f794a86002854f0f7a4a7e486896b92a225aa94ec00500062394418887f12ce06f43de83c8a5370074010810b018a0af487445f18ca613c42c784ed0b0e1a14491884d123e25fc2f888070f7d4a668ff887ea52f0af40625295830e21b441c88a104c94a4e1b0836f08a54a4639886aaa51f051400d528d93022462945d17722ea1e9c3988790a5130cac19887310e6a0d24891528786b2096a942c54f0b2d4a0e46288c71086211446b888d08a619f633e81eaa50300140008261030e49fe450927d927621b20e6c68d08e211740e68224a4f71a54346814d0292186a93cc02509c149de2f69250a4eb1a7c238846f017a04ba2aac72f0aa9124e4138825092649ce39a927187d21f3a90dd21b08fd49be49088ea908322942a88841122549b60238102a4d7003441ec83d107549a642088a4a4ab22942418e87908223b2249c49304ba3a1c39686bd0aa948fe09b8203037a03b4908c87f241f25a442b51dda422099a743c4931056209492a923f092620ac413882509c647743e887cd077a1a9439387330e1e474c16282a505ce49949348f2d1cd63c3470a8f430a0a00f404d8f1f0bd612fc47c8835106622f4006831d241e0074199825b1d0d49a61b591cf117620c444e8267007a38443568e0aa4cb011441588290dae1b64250827d08fe098c90dc8eb1242228a8eec4e3247e097422e846b0716124c2ef92650c1e142c28291d32436477477a52678d6a1b5a8eec045105620a4413882506d6499c41888bb063e0ef43e786a50e1e0b1413388a3107a23ac8ee847ea4cf01144158829113a2394132847f04fa128436f521ba3a6124c41588291e023c346ff836b007a486c8e788bb10621ad436c889d04fa099290dc827104a0ef43e78727055a3c24162921b04ce20e4450526589261a54346925b0c31497623f925391ca20c447b84bea47f124c41388250d2a1a347668e4f247e1c9c3e6925d24a61864931c47924b1494e27185df0c1e142c28292531d8549862a8925fa49e120a92ed2570925496e23c873324b31ad435552579056209492ac6b50e19494e6fb8ebb007a49462c6848323aa493e472923d92d2242a918c95111f1124e4138825092648f43e651cf86d60c7a249c6950d1a124c30c8477239e48c435587270e6a48fa923c7350d5548c641388250d4a1f3c1f49230a47f3b243568ec4a4633adc8e7c4930bbe209c41291d324621a943e783bd246e491c9268f29239e0dac35b8f2ca39f1a9441388290eba0ccc3ad8313239e22ec418889d11ca1adc91f4cfb8dee1bcc67d523f84ba11ac22e838b247d49363528829104e49342a8854f0aca1d6c35b8f430b1a1ae4784524d8d4a20a44138911107a230418f831d06d60ccc3ae86b71e85491e41488271e4e3cf43ad875d0aca0ccc923524b86d6163491652498e821cfc923c31d2456153a922c9211221490e0578dd4a48324ec487523f905620a441286b91e020114132826704fa1b7c250847f0dea1bdc6895231a46248f63939238a47720ac41488251a2e343c3788cfca4733bc491bc6ad1dcd48d60228264a43720a441388bf121e0c6c90d854ea4673d0c3568f36a463124c34a868d0c3248be23b86aaa3a705048e9522d8aa20c7c915c91112422302912c03d0596099a249c4790e66124c355521f92d222ea909cf3f09d63c322aac829104a11ac22e83890f19124e41388250e661f3c1f484931d8a1ab49068ec889271ccc773920d092604f43568e6689271ccc9068ee70aaa124c1998733104e20943e78ee7077a484c23c8147005e096400d827d0062485a90dc7470e96345290bc2652423227441888bb063d1256017817489271ccc3078827104a1f3c1f48ee72426124c24a455586d2155224ac4790d361a340a3802f0abe006c24a86b70b61329e1b48317117625a4020889d04c915563568e40892748347768ee704ba484c90884790aa61554910825d0d2a1a7c017846508e207fc1de8829104a1a34235845d0062489490b8257054a124c2899229008e0e243c7921a892700c4361804f0926329c1b5921f05961ab47085229905620a434f869b0d72489e25886dea44b1a6c238846b04b205b4911c075033d4886017801aa43f0c5c133921da3b622ea90dcca706d60c5c45d8831113a099c1658dfaa42f0ccc13e824b049e485c1545219807a01146ff4ca78d2a1a7c26e8f1f1c2a377c27782cb099a329a90bc3bd058a006c0188263113a20c445d831ca42b0da4722521188f21a7c34a84d72421484e90686ad0d5e3a0a908c46f08ba00b415e80c904b60aa406682ed01e2055400d520f86720c72906c829104e15e43ad520b927622fa904c4bd240f003447c920592a220ca901c0730261480608f8047020947fe8ed8262a3fb1adc79f51fb8eda33028fcc76b1add47de414882706961d7247ec92111f947d604f84bea3e7013c00d51f189d647be25f91ed8906479447b51e38d5a3cf265dd1e31e1132e64158825197232ec37884bea3d70d343ae51e9808e006a8f3c6af1ced47964b488e4a3c71ab478251e19ad61bcc6b251df8b561e2a8eec4a10dad476e4b4889ca3b313ac24151d790562094170870ea3ab04fc2a851d3827a39828e7d1cf062d47460228266a39f050409e85791cc1) (ReplayFast.packedGroup 6 0xecc1db83ad17122e2c95ac315083a4a0c19d52b38d8e1aaa958c2391fae1a6c2eb85db02ea2e3c957c40f060e11ca950c45b01a2088c21f86890cca19bc7eb8aa301ba2b9a94ec23504414a6e22d80d1044610d421f86890cde3f5c94ccac901ba2a5a94acb8d076e295a949c89108a6212446e528b8c861fd2940ca871fb2316a927d24f044211cc526869b1fad493e11a8239149947fe35d86aaa243014400d511b82da442424a4fdb97563f645284e7d86c2077410180590216007406280c705720afc15e8145004239f4395873522421ab488d4e7d8996008400e8005000600048ff835d030e21a441888f71fb639f425e85df22020fa43e9832f104e190c1a687f49fb711dc00d910121be09c427a4e7da1c639f473d8fdaa3ff0cc419683db07d23a2474591fea47b48f443451ff868211ca884c5d71fad441e1a4816c9fb70dec7ed51038d8209d27edc38108e53f6611c85db033d3f5e11c819e9fa708d421a822090af215c4b488f69fa31a9c36286c31f4f014c00d48419082098a279d23d11390d86279836100b60164101801f1f4e3ed27e6d23112193e9e0028001253913ce0a284f29137476c47b467da49e1542279c01d00aa008400f81dd00b60164101889b06c213cc12e80d11f9a19f416580dd1fa23e9c00d80531fa63f5c7eac6bf0d553f4e00f8fa70d861aaa7e8c0050006000425f867311ee0ef4418833110d20d740c3467d803a0154010801f03ba226c33e8fcd8e6237747d68349092a05b412c85d7076e067a7d3c4771f7919f6002800300024a041ae8331077a4a622cbc405255113ce1b0805b00b2080c44d85df09e617b42f7814504ba034400f8055003a000c000867d08ee0dbc00d84e300a614142cb82cb255d24ce0768909913e238e4a888588b2f3f5c2cb8fd28cfb3f3c2cb8fcc89e7177c1b0820301a213cc2f5801f028a016c02c889b04ba008402a801d0cfa0fa427a9289058a0d74940467d9fb6165c7ea44f3803e016c02c8203113619f447184f3058a13d2471cfd91fa23f6c403c4770ddb1cc443644f3840613cc02d800300024aba279c05900b6007c01084e301ba4a041ae84f28cfb016c02c801f0042000c00082cb04c64a0444f835d106a216407684e309e70dbc7e88fa70e6a0514471436f88ee13221b0c05b00b2080c44d81dd00ba0444119810b01a24a6c1b782c505960b2406e84f30dda242400f80050006000433984bf07ee23dc47d8831107221a44b68189030e0d8433e92a9109a1ef44bf881d0caa201a484c31300b208cc0018909097d162e2c585850d09242600f80050006000447b88fb106220e4434888312111bb62ef85eb0bde1bb2471c349065921b635e86aa8ddb016c02c889b04ba042c0108055003a1bb4062482d91ca20c447b84ba8ddb0af40a284f52232448c2cbc4790e5e006c02985a70ac513ce18981dd004200748ff84f3018a031c15784cb0b2e440c15e90ff21e61cc436184750d55165e00f80050006000447188e511d220b44188839126621fc43681bd030e0fdc1b085972552208c3765103800211fa484c1bd030e0fdc1e4867d12032604467489b800a00041ba929489e7177c12e81dd0042015400e80c509e611ec02982bd028a006c23b90f489e7031415e90f308ea43d427984c889eb0fa415644f38a0a43ea1b7c05b0406000c00092af03ba042c010801d23fe016c000836f126620b444d436f89c64a4c202844f09e606ac010801f0466044402d805904064a04950837506ba4a6c0ee810b003a0014000836f09de12d427685eb0bde1bb438b8263114220e443681890b0213d22f8c6b510121e5227ac0c5057a13d435c91070d7a442227ac4f52512005400c814d093e441227ac3e9054a1c4488f436f8c52008400f82330222016c02c928125420dbc1ba835d03ba000413184e30bbe016408881130466042c00f8021003a0014000889d114220c441c896710da06242c085f109ea031406384cb0dda1bc435687bf057a240435384c9221e1b0c8814901857a4a2c23a849f002a4a241f484c9222113d632684f512122134480894125621c6c376529389e618a4010801f0466044402d805904064a04950836f06c2077495481eb1116223c421884711ae2414949805b0406000c00092af1046016c089810b003e008400e92b1256620b449986ed23fd4ace000889b9136098a958c4b5099d13ce02d82030006000427992af81da4a1642c8835113e098a8ffc0c5057a43e2279c05b04060014001800109e60fdc94c449788ea125a279c05b04064a6c002800300024a6400f82330222016c02c92810cfa21344bf8919119e0d841b792a906ea0c4c0028001079247fc27984f104c6227445088311072242c4b3886d0f7a062440e845311ae210c44581eb0cf218bc94251ffa5020dbc1ba8001255a1ef48ff8966a55b207432c8806a5334a640de52ab903a201a33ec88911aa19f2954c81f0c66114c0f588d7254f25d444552a590461c6c951c453128e252446d52a188020acc45888b51086211c46b888f0cfb19f4949529b8406016402d800500024a6c94ec36925294a6e0ee929a8ce7001400181bd110620e447d84be8b2f007c1ba929311aa235c4268843119e24644bf888b03d619cc33c86290c5e18cc40380050006000494e847f0b2e0f240de887f1102)) (q (ReplayFast.packedGroup 6 0x28ec11b8a59149a042c00e8473060e0c3c1808a4f14ca3f6c1fd882301ba297496e92d103fe188c32086450c8e297c52d8a690e961bac15a87eb116a25244bc52d1846e07ec96852dd90460fec00f8021000a000c00086490cc219b43338a6314d6298421686f325ba061c434883110fe06dc3dd82b3100a4b5c45752dd872e1db496dc45325564b6646a92d7930225fa968c53514a61a8c2da85cd0bb2174c5308a6702e6297c1d081470e8e164c064862514c6130430c52c780420014001800110362094413882914d629a453383ff0e820e8419f88c51086235c2298423085206dc0c3887f257725a443452b790362094413882914d629a4533842d25430ffc1d0929b8e8226aa110c0550042007c11981130222016c02c805d0342080c1b08ba301a208d41108223086a10ec21f84432536106c344868b0cde2f845f6881d0b2e291c95492a114de037453d52a99532037456752a188b201547d182a30d9a3e8413d52838ed21db457a4fafa23217ac8884fa384960a9a2cbc3f3072e0c54229859706753a2e4ba88c497db2aa406e8aec97c32a5406e8ab8948f2a4c06e8aae947f28fc06e8a469747034411c8fd70b6a1a24348869b0bae176c2ee85d104462e3c5f38be517d62c34410815b17761d1c1d084250b2618ac3168be117da106423981ff0836030c5d183fb13570cfc2298597918a25d446b4593904215bc48a8843124a256c34285930f4110961838ba307f60cfc463884511660aca1b0c2030342016402d81110466034400f80210b2e1ecc1b0839508ae117c94e89ab149a0ec41d58a5314aa0ff495a929507de0c4c19d88c72506211421288b314a20acc6e0c2a5149d26ae22f8457072a0ecc1db83ad256e2e345c58b8907de0ff4189833b118e4a0c422842511662e1c159879d854a2e121b0c59706c2080c02e805900b6044c119810b003e008402a801d25421e7452689ab003e00846e04e7d837a2434440c951110126ae02a80592542080c02e801d0042007c08582330226016c2cb879d14b2293408889ab08b2106c0ee8e8b1cfa0a8c36986d514ca299c4118fa3028a056452f8faf018a1cec95f4faf8b8218bc2b78915122e210c422895b111a1e9422581ea9f4726340ee816f0ba6031c00d853b1f4301442584e8b931a0774529816d02ee0ff40a385d3018e4b1c31e857f0daa1d3c5338a6907424aa24d5c05500b24a8402d8a4d03ba042c010801d135639f40ee8e8b081e0312745c1dd1cee0c1c0624e779cee39cc2394e7d83ba4a5a4d5c05900b629340858021003a4a5c0b68145018a0c1c73b8e7321d211cc1e2840914ad1e763d981dd1fae3a2c2da86910d36175c2ed85dd0ba239f40ba8b8f17ce2f945f58455135618bc4108e891f421cec2b78915108624944ad86850b261e727d0c7f121fa1cfc5f64e89849603122cbc3610406068402c805b022208cc068801f004200742cb8e8908ae4a7495d8fa1149a3ec41438fa49f4300541d983b7075a4adc5c68b8b1f5e094c0a28fa11f464b4413c52bb83ba4aec1d983b7075a4adc5c68b8b1f5e094c7d24faf84b23ebc7d083e9054a3e8c13a92d186da1b147d64e898b2e0d84101805d00b2016c119801f0042015495092d11d163a2296ac2dd05594b4e3698a64a5a3007402a8021003e08cc089805b00b201741b085972542080c4d58e8887bf0f7c1c08735066126ae0ee8fd70b6a175c2ed85dd0ba205d45c78be717ca2fac317882125a22e8c20089aaa5a3092c7d252cf911e211c45a82b2a59b096c7d252b18daa299a744ca4d1b833e941458fb09b7f0c1c207824b1b8236fc2394e7d83ba3f5c95885b50bae176c2ee85d117462f9c5f28beb080218bc41089ab83d6222c4468843108a249448b858b0ad1165e0ee82030342017402c805b022208cc08580d1003e008402a801d1cfa26ac06280c71d120e5422b845f08d64a749668a4d07620eac5298a5507fa4ad494a82a514a210942cb928314d20cfc39d928aa56b0ff495a52cd872a0ecc1db83ad07764adc5c68b9b17162e2415283fd170e10940a99283172a1d1c19f4e898216077406380c5002a08cc06892a11d1211647458a4d057a0a8c16e86bb04f64b2e21882aca58f14ec0bb85d30962493e35c86aa9d173f5c96381510bb60ff45dd4e89803207740d082b9057e0af492782a30d764b2452c8e890d561ccc39392bf02ee174c31e857e9d133a247458472a59308e47eb869b08e54b1e7eb815102a6176c2ee8bbb17ca2fac1d0862f0e8e26be0f5833f111a257c46349ab9cfa077410181a100ba016402d81110216034400f802100aa007406280c7135e115c94e89ab25754b1639686aa935708cc1db92b7171a26ac5c782a50036176c29d8b8701ba2e4c960c489096126be0ee810b018a0af415f82b9018e068411980d125424b1c20d845b08ba26bc4c68a4d14b2006c15186d504da09bc5338a550736165c9628a68935f077406282bd05723f5c96085db135e2e3c00d82a304de1aaa963c1dd249e0a8c35d92b1131a296400d86d504da09ac5338a551fb60e6c212859714d2209c962c64325161fcc961c7270d554a860d080d1046a08840d0929b03564a82960c1dd1fae1a242eb85db044605d45c780c504964afc3939100a57f092c95ec40f06b54aee52692b9876205b295bc3f7072a) (q (ReplayFast.packedGroup 6 0xcec1b38c43085a307a43fcb2d01ba2c8a418cc1d01ba30aa159c2351fae16d434486910d36175c2ed85dd0ba2088c1148143083610d421d843f08860acc0e1815b0ad21d2c1b0881d1042352a1b0c8310c4a0d84666859719d120c6667859719d51d2e6a28ccb19ce20842cb45699a42208468d8d1d1a3e133e31283608567106c1598c4518b230dc59583f710420e6c225d29303c50ace0ba84590836112c5a28b6d16ce2dac5a9876b103a0e6c267824b16720fd422982b311ae25d445844cf85461aec3c990fe8897116420d844b03c6222c446888f1086211442388d7124a245c45a84cf04961d2c3178569056631ec63e88210b151d2e1598c78899f0a8c35d827b0f26014487990ff1cea16542298d47073633a2225c45908aa112c1fb84050802346c68e8d211a4631d4317859304961cec151835b07be1fc21b9c6230c7619045318a5f06c3192c97542218466044c088805b00b2080c1b0822101a2068422b929d06e629341dc8a670002001400180210762294c1d58a55104213440db887f106221a40c485bb147611ac22f8395099e0b3c39d87470e82297c53486410fe9134620e8596899f08cc089811100b6016402e820306c2088406881a108ae4a741b98a4d0772299c1d88a5314b228ec22f839500aa0074002800300020fec1f98a4f252a06dc2b6887f14b620c443481890b76113c52f87470c56164a227c98d01a2055c00d82a514a2037452e829311650dce22f839503420084002800300020ecc1db83ad07762c045c58b89173605745ca87470b820b3c1fd83f3170a06dc2b6887f172220c431588690b260622167c821067e231442188d712b6114c1b987a08443133c483845908aa080c02c80550042007c11981130222016c02e81a106c22e8c1108a3b046e2964526801d02d2297c3a58a4f059e296c2688403089e29a432381fe89a31344969444f82160b3c00e80550042007c02c805d0466044c088805b0342080c1b08ba3044228ec526890708b2133c3a580c8859f080c02c80550042007c11981130222016c02e81a106c22e8c110801d147629344838459099e1d2c527816914be055420d8a59131a034429d801b089e240c52e848911660974137826d04d63f6c48283bd088a0acc33688af0a36213437788b9059d241600280030002295c0db843710fe29ac418881d10d2062432a89050a76146c960c6d30e1d240e20d8a59046603747ed84390882295453586d30daa299453386f107364a92227c0550042007c11981130222016c02c805d0342080c1b08ba30442263451d84cf02aa00744838455046e191400d8a4d08b21d2c527816914be117452c80d1000a000c000844f07ea100c52b81b714d210c421b843310fe29545358fdb106203744348a5d031222cc2c0876d0caa09bc48189058cc2298c31292ea920714ec35185d90f264a2c1ac90fe8e9705541018a59131a092c15186cd0036014413590f31fb6037452e853509621734530858f0b2a1aac87b872f21fd15b611b8645018607fa267c0550042007c11981130222016c02c805d0342080c1b08ba3044229644838a5325c23f6c06e8a5d08ba115451d8237149a042c00e84cf149e0fec3698a6525ba4b440ff86410c8a297c2688a5a899f241c22a820300b20154010801f0466044c088805b00ba06841b08ba3044228ec11b92c114be4b940ff86230c7619143238a6314b629a4481881f0e964b8c3dc87e712ee25e44228847122e24142b685eb099d4b96101805904420154010801f0466044c088805b00ba06841b08ba32582297c52c890725c23f6c06e8a5d0a6a117451d8237000a000c00081fb0186296c315890325c60ef49728a6b088a20741ae818710d220c443f81b90c9e4bac53085cd0cce1a8a975c5b70a921a142b492e9924a4b9e4ba8914a5cb14d422e841b087a19b452a86a30b2e17644108a66a5c7106c00280030002295c0db8431086e21fc52a8a6b10620e5c40e886908a6062446e85b70caa24ae424892b0d094b8621992e114ad240e31589070836088402a8021003e08cc089811100b6016402e81a104060d845d180050006000422783f314ae06dc2188437086621fc52a8a6b1fb620c406e8869031216dc32a876d0d0a248c492884d108625fc4818803099e17bc33952c1920e1174101805900aa008400f82330226044402d805d03420d845d18221147608dc52c8a4d131a034400e86410ba6055c00d92c1077a4b847ed80dd14ba14d445986a304da19b422252e1883610e42208a5514d64b7e40e8596a5830154010801f0466044c088805b00b201740d0820306c22e8c1108a590ba6241c52b84331fb6037452e85352581241e101805900aa008400f82330226044402d805d03420d845d182211476241c208823714b229344c680d1003a05540b48a5f258e293c15a847306023f6c06e92cd14b9134631586e709a14b3600d828f1167122402942b5904e20a44158a6914ce299431684030e7e1704372856f056a245c4af88b2a58f1044183824b1ced241e101805900aa008400f82330226044402d805d03420d845d1822114760074963841503f24b3245bc5b50b9a17642e98a6114ce297c1d087470c5a164a268c2b509a222dc4968906a58f08cc088805904060d8402a8021003e044c02d805d03422e8c1108a53258e) (ReplayFast.packedGroup 6 0x1a6c11c810b0385087e119810b0b16087c20d843d086e09bc1b0c14303a509be84f8fd70ba217742ed85d70d321a441378f9d1ca6031c26b84c10ad20d843a5426f9d123e7210fcfd70bae1a6c344823904de050c0ba92af03aa074c15487c90e16205a0e1c1c3043d162e7eb85db0bae042c159830108824b24137814302ea123620381d285670acc06e80db17550ace5f180d9193909be13781c382a2070c18392c9213e0b047ce426f9fae175c34d8239043f05d495780c51f39079635d827a8387031412d8f98837f088402e805900b60444089823301a2007c0108055003a08d415981c3072a115c94e82290c921994335866f0ce207940e081bf043e2a245408a7f14ea207421187bb04de0ebc1d48a8514e21d9c1f983f590060d7e96c845284df2a2440e8a7f099e29f453984d102d229c210fc46708ae08cc06883b107560ee44818b23043e0d7c137801a86bf1a2c3448475096109be135805305da1234369870c843f08cc5238be109a24a620f2c0d1046a115c11486710cd61994343864908d6117c119821f147a2a245408a7f103a18a426781e514fa2224445884d1086247c49286850b1616ec2f98a850f661ed44828a86843f034422b929d02864ae20e1c2b3046a017402c805b01a2015400e8907087610fc1af81c314ee263c53780dd14f619bc29a8223037e2dac00d851b2206014a0e1c35f120e110c21f843b086a117422a841b056608d402e80590222044c11980d10042015400e821f0cde088c0df81c304de2b745638a99156a240c56a881d0f76193c0f88ad70d4616d42ea8ad90ed20e6c57c880312fe213446a895908a61e841fa873b257e2a322eac5d50b9e2b442678ad295af193c40e853715ae1bcc4028b2592fe21344a0871a84df14d45b585150a3611dc00d88b304de4b0210fc907088610fc21d82b30442017402c8be125522fb4592866b043e1b54941878f21912c9602c82b3120e10fc0108233022210d494c843b17c2110c5f6881d09a2291c02e92a900aa0d7c11a80d1003e007411181bf164a17342ec92830f1e07b47d18fac964b2fb45f080d10daa2db451f8769079528fe3c78fd10f1a1aa4397801b091616aa1e5c1ed1f8d0d7e4838443087e10ec21a845d08360acc11a822100ba016402d81110466007c51f8a77147a2a2453a8a7314de20741fb80dd03c629ec444888b0cde14d44268843119e235c229839b06be2a141e585d90f761edc3518a810c722a1a51fc907088610ec21a845d08aa106c15982350442017402c81110466034400f8b25183a28fc3378b85044528fe221843f087610d420d8a3e983b291456e8ac7156a20741fb81e31112222c4268843119e235c229839b06be2b641e587b30f761edc56a8adb0eaa18e43f84b85970a050c2e9801d02dd2e1629a8b850d452e46392878c970b00740a181d90c6a05ba51fc23317c24aa45f69299147e20741fb81e31116210c46b845307361b545b6cae901ba2a92592c907087e10ec21a82b300b20444068801f00422c943378b6c9207240c56e4b6d846a2d9c1114b6b88ea122400d4b67803a2ce60a1816c966b1c3c28d4b2584662f8494c8a3f148e0e5c95a4907856608d402e805900b60444089823301a2007c0108055003a4a7411486870d1a1994335866f0ce2241c0df81c1164a2cd45448a8114fe2074267816914f92cd6208847301a20c049548b390daa2d9c1c6838904da2cd45a24b6786462d141478390968b3f443c54b3986024a645f6841117c21b549418af903da2ce43c7c78f0d4a1e4a59ccfb91f5a0da41428fb295f30cc4944872b0e6a1eec3db87f115f12c961198b25131e29c45448a7b14ea006c40e80dd09a229bc539827107122cce1c88b2f8e620cba592cb2f04662c949548831166622ba592c2330daa2c941808a47253213445f08b33071a0e24362826d0f162cd6354801a96670cbc3548731003609b41c84b2583de11ca483c0d1046a08a4338866b0cca1a3434386490566088402c805b022608cc00f8907164a28f45448a8114fe207431484cf03ca29f4444888b109a210c48f89250d0a162c2dd85f3150a1ecc3dd87b50eae29d454384070fe12cbe40e8b230daa2b72592c021003e044402c82210566241c59280d1253a08d4114866502860762592c0d1046a08a4337868d0466101c2398307060228fc5928b2788024b3c0f14b2595160374547490781a24a740a18906964720744108afc9643212c4974907803a0acc0b649058ea61fc2481c81d106122be134838890632ad455684d1158d0ace11a82010442017402d8111022608cc068801f0042015400e82b3072a115c22f846b07660edc1d683bb253a08a432486870cca19ac3378671028622bc41881c102ba240c48284d1187e30f42678c3a920b312c62684cf1891240e6188c2d099e30ba418c05b115e20c40ec48af903a20846374831877a088402c805b0222044c119801f004220c4457890303c62cbc5928b27166616ec16787410e762cd41f687f092070084002800111162234421884511ae231c229890306760d9c0c3831f10d3487c4344903986a10a461348af915e2c941fd82a5164122d63d188b1908a2572457c3fd186230cc61786290b76223e0f2887f8d0a222c4ba8924906308cc418887f07fa078c445888d1086211446b88c708a6)))) (q (q (ReplayFast.packedGroup 6 0x6145608abb10420e8453a8747099e11cc2c98abf0c56241455b42c193322b9445b82c0906b264c52243738602291c41a85350daa28f41b9843904d222dc176839100321aa43858b44947b199c2428a3d08f216aa1b9c23706e62af457a882109a22b2c205843308e620943c78af70ed22a0a1b9c185158229d41b98825158a1e3c544c767150739ac0f68dde86e708dc239844108662b14559876706e62afc4bfc63b12fd29d61d0882107e210642298ac311ae1d044218a6d918a0cfa41ac301046e266445b8ab9072e29b436a8ae910421344564840b08e6209c41a8aea94db11042198aed25be2b22523c993155e28f4522cab1030a2aac45bc439116d28f633384850b5616c44dcc72f13571adc35543f581b208cc0688903152614d41fa85b50d2217342ec85d315422a9454f882107421d1c2678593154618ac54d84c109b2030c2f9825b0e97071c84f43f58a6a0364108820f04661b5455288210742165c550818504de1d2c1fa8827154e20d61ff929a87eb08dc1fa86a28e9718ec3208aa3099e2a7a1fac5bb07422084330866d15462aa43b38373152e223c1838a8b07f6114c45a88d886e70e8441083f48313007402a8021003e044c088805b00b201740df81c303c6088411980d1131a294c1b982c506024b8445b8a552562070c11b81bf00b204441198021000a000c0008821074213443a58a5701da102c42c8473106a209c4358a6903120ffc3a085bb059d22de1808269115e0bb437683908e970e84410823709a2295c2058473104a209c4158a6b14d22994214876907fe1bc41af92ac86e708cc08589031fb6294c95b82370daa299c1d083730b6a1a2434885cd0ba622dc530817314be29a40a18747083207fc2c992d10c5610962b68a5a86e708dc52992b70daa299c41085350b2e2984212874b06e61a8a3a5c3a110421924330866d14c629ac3b3842d0e96223c52b83f587e61eec1fa488f846e102c21884728e9710b41d08821060e0c3c5278a6507f61bcc96d45978a6a2a22212ca53046e4adc36a8a6710420e8429a8a610b76109452f87470b26133c311897f14c510965338a5514c21dac29a82370c821a8c33683678f1e0ace1e590c883c708cc7eb8fd902b605740a785b50d121a4434c85dd0ba2078c06c820f05660c042cb844b06ce10941cb83a119d9112e21c8269166622ba212c367084a112c4108d47030a33b22cbc40b08664b22225c5970e960fcc67687471355109666e81851a390d9e662818519990ace11982b3193e32844dc8c8b194a1d1c1d088210b26133c3158ca31936130414281ed09b10a16142861883c73f5c2e885dd02ba056c7ec81dd17ce2f945d18bbb17d61d1c0f783a11042109426792c917d2106c0e48bcf07e626aa0e1c1bf0442017402c805b022208cc00f81c3072a078c1b38a77171e2cac1d983bb041e30a45638c5886cf0e541d883b707722ab452c8a4515aa2b620f1c1c3072a06fc110805900b60444119801f0042015400e888f03c6293451e80d9041e29bc19d844b07ee100453a82a514d90cee4108823150a1b3c54141e3872a08cc2ed83b3075a0eec0f1820f01b60cec29a83670286291a1b3c259213d0cee6158c63158e2cb20f1cb0117122e6c5c583fd1042078c445888d1086211446b88c708a60d9c19d4ad5841e2b1e1fe88210895294606e80db14a1223e0e183b707620884010801d1672087e14e909e838706fc110805d00b2016c0898233003e01540e1821f14ee2e3c5958fd7042216d42eb85dd18a631643178821111d087e0e181bf0442016402d810b003e008402a801d1fb2293406c80db14de087c53d4a95886611ca10fcfd9149a087c54a8f9c843f3f645638a95043d2b1e29a843914e6061453f85cd15131214258421f843e0312483c63d09ad123615280c4843f0bfc10f41c3837e088402e8059022208cc085801f004200740e1848d120e296406c820f153229140a18b3915122b1c22a845d088210cc21c8c1c958f2c9c6df8a8c9513031415281d292ff198435149078386007424681bf120e015402c805d028605bc0e984331512240e481858a920f241c24681c3037e017402c810b0042015400e814312fe2b5456381d295af197c3514ac78602007c2038ac695ab240c2c58a9582862a540b74ac79b8e37242394a9d8d1a1a3c2394a9582862a2629a85d3148f2dac258497f818a0c1c125840f1ced241e24681c316cd2416330853508ba116c31b84c10d4612a428a490381ba036c7ed45f38a762dac33084c10a29175622084330872240a2c5ca5d01b22a722b4c8d708a51236110801f1f3a0074010810b0442123210fce55213e3e74728821e891b4a5c84f42c1830a2ae2137ca5501b22a5210fc2c108e5070e0df822100ba0444089810b01a2007c0108055003a3f5c34486990bae176c2ee85d1043e070c22c826f028605d42b481d503a60f74218848d0036162c3c78fb51f8e0db46768ce90ece33ba2c5c0c5018e092c26082a300a214522b4c143056610cc0e942858aba157c399861c84df427c08592971f39070e02a8fd70bae1a6c11c81bf0442016c085801f004200740e1814302ea4abc062826f03a60ef4142448d88ea11dc28a4285803e00847d28333003e001414283491f6a329c7d8426f9fae175c0a18175091a4b220e1cfd70bae) (q (ReplayFast.packedGroup 6 0x14d451e86a313362af457a866d0f1e2bdc3b4821e86cf2664572815706ce006a1b9c5d30c820ee41d5846b046e16040c28ab9132a2b0429a86a30cda1e3c5628767043f055c10f81ed1f5a2dac00d828700a509be1dc83ab07620e541198a5914a62954533882109a24a541378a5f0b821d1c16783fb1b8109be1dc8a67131a03440ab826f0b76006c530836789160d9a137c6410772299c1d58a550762294c235845f072a08cc10f844f149e0fec1f682cf0e761d043f88a6884230a9406441ef8756078c528826f0b1607bc06c818515322a842e6859683df078c528858b075609bc1dc83b108d6117c1ca823314b2294c533882109a24a540f78a5f0b821d1c16783fb149e08442e68a61099e164c531862b03921092108c5350b2e0dcc53084cf14c507be528858b0a6a0eac13783b908d608dc32085d30d46165c3368a6114d61e3c3b683cb0762429c227825a83c711ac1ca823307660edc1d683bb03c607bc10880db07e230a461b8c5910421344622815d18a617043a382cf07f60a9460c43f187760eb41db83b308d60e542ed815d07e214d41b984870b2e30bc6348c6518ce20842e087470c4a0e5a243c185187e309c61d8c410c4a17043a3859287e30e546318c2b1872317c41085c10e8e13441678c4707f60a9460d41ef87760eb41db83b3072a2e245c58b9b104213440ae9295172a17043a382cf07f61e720f1c1e3171e036461041e383c608cc2ed815d03de036460f81850b2e30920f7c53506e62e6c5ca8b990b2e20842678b9683c7078c06c80db1845078e5c380dd172506260e181bf0442017402c805b0222044c11980d1003e008402a801d0312078c5268a7701b2083c10880db14de29ec0f784871036209c4149281150a05a41f88a7c890f263c19d8169050a173453f818514e6055400d82c184e222ca0f7ca7103de206c413882925024a8454241ef94e229dc29a898f046e0cec0f78a7d050a16d434485cd0bb229fc5428185099e0e843a38a731502164c21c862d0c562a1c53c8419098211cc28a8519090e0b643558391056b1cc41c4428594fa14d41b985971502133c53f41ef94ee174c53b8535046e1904351866714fe0614539843903de11cc17f8253213e07b47d241ef882a094c0f7909e83c708dc11980d11fae3f640ad815d029e16d434486910d321a6c2ee85d1171e26cc6148c5318b2315406c80db0e8e20841d08185099e30846288593186e315c316862b0872316c6278419098211cc28c828505fe1c2c16c81ed04a60e441c48fab0e562d120c4c1c3046e06fc02e805900b60444089823301a2007c0108055003a078c0c4899714b20364107821101b62a645678301056a1044160847308722ad40c28ad302aa006c2eac49106cf09ac02942c19036209c4148adb15b205a41f88ad0856b0c0411b8aad0baa0acc239881b104e20a456d92a115b10ace205826d882a0aaa0c4c01d00aa008400f81130222016c02c805d037e070c0f182370442062420882b505821a6c2e685d904da0c04239844108721e3c1b38abd15ee4a0c1594367888210e43c78185158a2b043b382b284db0364068890313222a840c2826f02aa09b2160c0db0422083c11980d106ce0b0440d8827105205a445a8a3d15d22bac57183f18b820fc245ac829104a117445a8269116e0e4400c86a9168922d641488250f1e22d455e8af725062a0a45ac829104a06145628a89158120d655d818515dd0b061808411046e11cc220843308721b5459182c1147a2bb45648ab915d21da41cd816915c617044828ae70c76197c351853b15be18ac407c685116a249a160c411046e0c042398441086610e436a8b23058214d41b9816908362af457a8af715962bbc57885c12506241220dc1851576133c55f43678422036411989030b2e2a840b48a9f0b6e0d9c40d882710522a9c55283f18e7e18b41cbc68525d215ba1b3c53506e62a8c26788210daa2a9215ac411046e08cc068898d056a0c0445b8a55072e1a6c2e685d908e6298453384410ed60d9a1cbc98d116e295420d8a5d147a298436a8a670ed60fc41cb8a608837263445b8a550836206c4128829105629ac5338a650cb210a43b486f1164a4aaa20dc98d116e29541808411046e11cc20d8441086629ac52b8659106a1b54533876902d2297c2e0880f120a298c31d8ad6920b207431287bb07eb1a141fa8802906b104411b830108e61104535898d116e2954530876d0daa0d9a407c659103a14ec2a08a5b14ca18ac378844b8d0a4aac1fad2d712450ad64c682330216034448182b50d121a4434d85cd0bb2174c5308a6714be20842678a6302aa203c136815514ce29844c68a550ed60fd4225480f82aa26342088237259a11ca225c78f088a072486443f58a6a0fd45b583cb101e146a1fac535082208dc0ff828509822dac064851b0496203c85342b58a6a165c53086d514ce20840b48a5f099e298c1b9845d056a4b1c527426d96d6006c136805287e320943c78a82872f299c410853506e6298c267816914bd0dce11b897e8313007402a8021003e044c088805b00b201740df81c303c6088411980d10312083c10880db07ea0c041b985b50d3617342ec85d3106a0b041cb88b7111e00642254397860208dc4828abd15ea2bbc1cb88210e8e13441678acb07e22a52482c301046e) (ReplayFast.packedGroup 6 0x20ac3708d54921f0c4c235845d0d761adc7558f4311e30e2c45bc36b042521fe445897510e920c642389468e9701340984719804a0b0a067c1dd055e1b9405580cf1ba916ee4a488f0842720ac4148827104a206c68c8d131a2e16ec677852d0b8a20c45628231074e1c6463982f70dca1c744a2884510ee065c10980a1104a20c456285bb19de1a7c238846f00aa01940998a24842720944158d130b7633bc29688291a2e209c68c871918e61b9440d82f70e3a251c423892911b6251442288771286210c445874b1e6a1d046638831158a0e9c11888b70b8a05a40c9821316a11c664128831158a22dc4148d170b7633bc4138d1913861a7c238846f08d611944878741198e21fc67a897f058605640b581690e32006c063805500d204c4621804d038d25fe415882904961b7a38cc8251056344c4138d190dc636bc4148d170b7633bc4188ac5074e1714296881b08de11744bf871d0e320bcc17d82fd0dde324c6218a25052a047c176497f846225144228877032d21fe41288291a2e20c456283a7046216ec67785c51056344c296897f131a028406180bd16a2289417e887f10be21844318843108a211c445887711b624a41098194931b1a7c34a84e0921f20944188ac50e9620ac68988271a321a7c34a8f350dc633d44bf890f09c125fe4128831158a16ec677805500ca17545124831916e20944148d170b7633bc2e288271a32206c2378465131a25fc0b1815d198e2d441ff83a10f4a20c44ad82c3108608f4536497f916e20944148d17104e25fc68c498d8e9622dc412882b1a2620a468b88271a3231cc3728f3512ff1d040b18cc68e9722dc412882b1a2620a42dd8cef0a5a209c68c881b0e761b5c352875d0e9631cc17b86e508061c744a1884312e61fac319816916a11d2e4148827105616ec36b86a50eba1aec36f873b116e2094237846b08ca071c125805505861d2c487c0a1104a20ac68988291a2e16ec67785c50a5a206c1d387a512ba2114418823110c22d4405c8a2505fa0472418c0a1104a20ac68988291a2e16ec67785c5104e346440d8831121e1b8c51280bd19e922de41388251a3220a468b8d010e7e20ac68985bb13861a7c34d869508d622dc67a84e10142240c79a86e518e602f406080c3144a2d444bf83a5074e0e846218ac5198e4afc0a2801b00ea3f5a481c82b1052209c3ad86a50dad16ee412882b1a26209c68c85bb19ea22de3718ee68b77240c02a882b105217cc773890300aa20944148d171056344c4138d1913861a7c34d869508d61b9445b8c730baa289427084b1014203040618b5112fe34042dd890f0e82331c0ac9121038d16ee41288291a2e270c2dd85c91a162b1424581530035243e41388251a321014319882b1a2614c417e82331052345c40d8471121d25fe41388251a321014319882b1a2614c417e82331052345c40d84710e7e1704487c7a512b6257442188451116218449381e902321a140d0820b01a2042c5e64905890e006a109c827104a346440d868d08e2117431984050d0a07a42298213034208945e64903904a20ac68988271a321a7c34a8ee70dca1b8c6398cf509c2028405e80c3144a2d4411982fd0c66101443f885f1086222c0f548b7904a20a468b869b08d60e9c45b8fd7158921fe05080bd144a08cc43f48b7874a0e9c6218087158922d62ca8d0a90ff14c408e487d8bde3c5241ac2fd0a621c72418c4050c661e943f5895b0f3b25d44b9474b82c62b122eac69f08e211bc2ea45f3a4521b622eac0bd026516d639f85c10c5a1e942cbc56b25ce256a2c9c7292419162e36686aa89b3212c43e44d180fe006a267c63303d5121e34a847108ca050c0ff444f88ca117424983ee850b1ccc14244258e6a0fac0a483308837027425d43fb9e2213ac7a043f18e5647da1e5c14124590dce2a88367801a243c49d883686771afc0e242cf8286006a160c16703a90a1641388250f9a184c249426f9e0a3a8c022846f08d6119422e804701e238ec6d792c90d361a34235845d0eca16541ba85b107222af41338a2100ca08864528e870901087e1b491dc8423052c00d41ef8bd2153a0f1c8250cda1a8a0e3c30704960a8a0e2c475093d070e29d84b0837f21fc0f541898d1a209459a410b88ba1a34113405b80ba016402d8111022608cc068801f0042015400e8221037e070c0c4839508d6078c0858a4d14ee036406d8a6f14f60cec29a81c514fa0a142da86910b9a176453f8a85030a133c5398a81075229c43a385930c5629e426084d90186094c3a585f2838b14d44c7846b046e19042e986a30cce29fc0c28a730582055c00d410b83c6117c1ca8233021603441d883ab077207bc13780db038e265c55a8acf155a2b640c2882115a620c42ea81c5043e2b442e08747059e0fec1ff8a8d15b615b43238210843f199c23582370c82172c10885330d4507160e2801a8423117c11b821103fd071e1dc83ab07620e5410f81c706ce0dcc41a8abd15622bd42e08747059e0fec54883f3054a2b2a1b9c5cd14790d9e1dc83ab07620e545578ab915d22b8c41085c10e8e13441678ac907f60a9454741c78b02061441a8ab915562b042e087470b2614d441086230c56106c55b86610982146426c870b01861e3c56285f304b61d9c0e390a6843f0ee41d5846b046e19042e9837306ce))) (q (ReplayFast.packedGroup 6 0x1e840cb8a7d92c629ee496887a94f318cc3424a77880a07aa53ac82b104a14a42908d6c94e7051c2af49999d923aac235845d13323902538ceab1c8211ac22e83911e860dd4109499987122662537ca67124529b634f847108de03cc097486390ee257c4934847908e218a535c69b0d1a11c4235845d1fae011c1144a6980ee01d436f4a679302224a532c69b0d1a051c2d54743904e209479a88291b1e1d0c6ba4a5f832e21fc0f54a5d8ee6296e45d894f92d2253a52cc36d0425294e013801a94a311ac22e8388949f2284905831a949b3adc5268ef493373c14792858d1e6d240e41488270382266c481875d0e4a3bd44678213149b0db4715490388d611bc773846508ba0d643578e768dd720ac41388250dd6240c6c64a4782d6056400d49af88de119416186eb135d266e75b81c19052209c0e048b38036050c30d45f3826628da0aec829104e05740ad8762878f0f1c4cd88b3049e20a4412869f0d361a34238846b08ba217c2f984b109161c94395804f00a20e441148fd70426272c5238afd0ed62bda523c82b104a29346048d7f02f6291a526c82b105220943b5817f1b16291e3718e3a9167209c412869f0d361a34238846f08d61174523804f00a204c41148fd71472305c57f885f1166122c6b88d8501b605f46f34a478d3e1a6c258885e9337012c02483c7049e20ac41488250d361a34235845d0be61c94394872b0b520e444cd8213139628ac3718d8b148b1dac6bf4a2b9052209c4128d8f0ed636122f9c829104e1d740b4875a878f0f1c5158a3d104e209441585f31b1a0054007824f105211bc23286df00e601dc063816d05860d344cd89038dce32221e3ca2b147a011c0258049104e20942f98b8310563634007824f10521a7c346846f08ba0f1c03c86d7120628e435a80ad05da146c6ec8cc30dea35c251ec015001e0d640b6807504b128ae2f98015001e11ac5158359223528ae007824f1456031c4d74a2b905220ac34f869b08e211bc1e38131009e489a4d7c827104a20ac6c6869f08e211bc2328133058628e464480af0dce37522f9c015001e093c2f9816d145601d403780c7135d1bae41588250dd526be007882b1052209c412846f08ca1d7412c872b135d28ae237846b08ca117496449b388de11ac232845d00924b222f9c359069a26cc2f98051144b265c41588290d361a7c91345f3905620a4237846b054617ca4d9c00f049e20ac412846f08ca26cc4e18903135d272e76692151d5d270e41588290dbd26ce007824f10562094237846500e6031c4d7c99b05861bae37186eb190d0556414882702ae05543b149038d3e1a6c237846b078e031c42f80791f420a8a42fc82b1052209c48186d702d2217a4cbc82b10521a7c34d846f08d60a8c25886bb0dad233e235845d07191d2e1f782ac878f1a7c238846f08d601c43a582a285ef1d041ff833d0f4a23144ba895a849f20ac4128d55104e35643708ee683831cac8f540cf8382093c41289cb104e35644158d5510361a54346847108de119422e82c319020bdc37284031b26265c51580cf0a622dc438e81ff090e25044a581a10036213442488cf10ca26bc02a80471336046c71d822906260f9c5f98d27041e0f1a4d7c1c1049e20ac4128d55104e3564232846f0586320437289971456033c5b889cb090e006c6ea8e7f08d636bc0868e0b009a0a8c751827f18b9266e762846b08ba012475183891c7626661b48212932f093c41588251aaa209c6ac846508de0b0c64086e50382272c34f868d08e21174099812f008e006c2438b7102860514731822517e60694693844f1d461aec14a899585be09da0e0c24f104a209c6ac882b1aaa11bc23281c100560b0c64086e5004e36ba4c7c07b00fa1b7a267c84b10cd0706015805508d611bc1278825099e3174151800f104e35644158d550d3e1a542388465058604cc6408a2b0dca3754055810d16e2382c0ff82df054e070408044cf905209f402a882b0be5093e127802d099e095c15e824e90bf1a943ae44cf849e00b441288291aae209c6ac84cf0e821cfc6688d4f049605a406644cf849e00b4050823d105220946ab88271ab2133c515885f16e203343198405049633441d0822f135d217e127802d104a209c6ac882b1aaa02e464086e5250e3cd2267c825104e35644158d55099e092c64086e506b23cd2267c82b104a355429882fd0466093c050823d1052355c4138d59103633441ff83a1131e2b8419f88c5118e210c422885f11ae223408c8453132a133c5b8499581a220a4413882508e207b40ae810b0ec62fcc1048e669327206c4c8c95b0f49263e41488251aae17241d088271ab20ffc4158d550a620bf4119824f014208f440d868d08e2117419f88c51086217c43a88d70232064c22980d1041e08a45f9490f867e3a2c43a48f186b200bc12d424f905220946ab88271ab220ac6aa88f119a2263c487824b049e32045b886e51e6a05a439f8d4e921f20944148d57104e356439e882b10521b64412898f11e2334448783491d91263e41288f106b23342127c82511e233444138d591056355434f847108de092c127829f190204cc0678a2a92ff20ac41486bb05161b62478c829104a355c4138d59105611ac22e83330e8225fc79a83f10eba3b1435287250db23cdc14588f11d4525fe41288271ab2) (q (ReplayFast.packedGroup 6 0x20a46c5887502ae2bec2e483a70325055e412882b02ae33644ad88291b16209c235845d1516058c7208d73069a170442f839b04260e34392875a90bf11ac5458e4108ba2094414882b1b16206c3d08765071a084c2c98a4482af21d4412882b1052362c0ab8afb10be17042e28d731a92054c415882513c211bc235846508ba4b240b080770035217e412882b1052362c1d088271b1a1d044c941899afe1dac1094157874208bc2e4819282ab209c412882b1b1a20a46c580a114d22bec11885c9074e055c5498157104e20944158d8d1052362c54f8cd90e8200ac0c489e1003605547204157904e20944158d8d1052362c54f8cd90e822a3c6098a6915f60e9c2e480a1103611ac22e817b0426217c1c687650f42256c421888b067a2e040f68156867b08c43198a7682af2094414882b1b1629a457d83a70b92206c4138d8d153e33643a08a8f182605ec109846b08ba217c1c687650f42256c4218973118a0ffc015818913c2119419e801b02aa055c7338d730c5a1f9c3d983c51511217e415882514d22bec5478c1302fa35fc015885f0312278434d868d154216b40a6801a954320a441286c5070a1cc43c64a9f8056217c0c48825105627844bf8a9f14ea006a54fc34d153d22a64a488a894bf08c452f4a9f88d6240c42f846512fe0d6a54dc829104a2e42522c825105220ac6c5869b0d1a39142d68a449533257c43b4a9580560b3a547c189104a20ac4f0802b0036050c5474a93970218cc53b887f03252a4646c8452951f1a34238845d04492a261f78d429323210c4c8485f90be0624412882b14d22bec4f08e2b003620ac412868d08e211ac22e8143028a08941c48c1302f6084a53ac46b08ca05141ad485f905620a434f869b08de11ac01680250546270c25886b90db11e26414882b0d3e11c4237813100e601c436f4631905620a493345b590562094237845d04d61c34176452b802a003c415882510521a34238845d009e08a460986b9152a1b5c6bf8b6b02fa35b406d8de688070054007882b104a1a34238845d16d6013c6b68d9f0452036c60942f78d6a1b62107c7650f45062641288291056362c5348afb074e172405088271b1a11ac2328189089a10141ff84031702336464381ed0ada02e41278a370a56165c02a806318da071c1258051132d062641288291056362c5348afb074e172405088271b1a206c23881890cf618cc3168631170235cc12781ed02d2030c05d8cd9190e28dc3a082f505ee042c609820f0f49165e1188197023a12d643b895f10c1083e118895d12c62114424886111b221ec08c8453041e064a17bc827104a20ac6c688291b1605a466c874115f61a6c02780470386352442f80651b61062641288291056362c5348afb074e172440d8189009e013417b87a30f4a1d9439d820b15250bde41288291056362c5348afb074e172411880a1104e363440d869b0d1a11c4235845d12b6258c4218849111621ec53b8193170207b41128c1302fa05ec6bf82130b560e242a383130b6a0bdc1e3cd7302d23362105c82b104a1a6c346846b08ba16c41c881bf9afe05fc1094189904a20a44158d8b14d22bec2e482310142206c34f869b0d2a1a34238845d0452304c1058189078e05f46bf8a950a2a16ac2d88d6d0e5e48342cb85531b0e135c12784b514ea3c6470181bf0dd6036c5c080b9146d165e00a800f14d2209c412882b1b1a20a46c58d7302de1cfc0f68e67040638421e3c825105220ac6c58a6915f60e9c2e482310142209c6c6881b0d2a1a347198193152621d439d8843111625cc53b87e717021ecc0f6861d1c3a17bc6c34189904a20ac346845d08e208a460988291b1629a457d83a70b9208c44138d8d10360f1c0c48d7f02fa379c0c9887510ee210c4228a8911b22e040f680c3017638746438a3704120bd42294189904a20ac346845d08e208a460988291b1629a457d83a70b92206c34d8a950b5616c42a3876503121cec2bc87a10b2e35ca0c4c68d0d3620944158a6915f61174238822918262a542d887650b561cbc00a88291b160e9c2e482310142209c6c689e110361a7c549817b04262a3c3c4856106de0624138805300aa065c54088750e822a4254ac82b104a1a7c238846f0922012c2458d6d0262352451b806501b6367a1e3c82510561a3422e84710452304c5348afb13c20f1c549817d1afe2a542624a9789161b5a54ac825105627842488a8f098d2a4e41288291056362c5348afb074e172411880a1104e363472081930e7e1d0443a8d73152333644218169111629dc5c04a8f904a20ac346845d08e208a460988271b1a20a46c5869b0b56154c3088d730e7e399c70882031c81082e412882b0d1a117423882291826209c6c688291b161a7c34d86510cb6195c6c38d6d1afe12442d585150aa618442608d73078e1cfc733820b1c212a364f0801a9517209c412882b1b1a20a46c5873f0e8235cc0b18cd8919326044644a6988de11ac232845d25920094050882b104a27844148a8b14d2006a545c471104e20944158d8d1052362c40d86950d1a11740a1814702a605440a782251ae633643b18b81182618b439f83ff1b2e29dc7338891034e21246c3897b0c361ecc3f34a898d3e1a544458a77150f02842704a859e12390441588250d361a3479485ab1507163c6bf4a81874e) (ReplayFast.packedGroup 6 0x1cc5c088271b1a20a46c5873f0e820f1a067c82510561a7c237847102aa04cc51b80cf104e36344148d8b022a33643a089031de1033e12781551056209464386eb248501ce0aa8827104a20ac6c688291b161a7c238846f08d6119422e80cf02664b2451b8afb00e6093c0568d9d00c631b44818ddb0e82336408a81598dd6375208ac46f08ca092c16140738d3e0554039869509b9033e412882b00aa04546b9816115f6209c6c68633080a05644148d8b0b92033a0b0c15900e6209c412882b1b1a1014319822f02aa20a46c5881b0d3e1a5423784651516058c66c81e7111a22444228849118e25ec52287eb047a0b0c544415980e620ac41286950d1a11c422e81a1044a304c0d281a71a86361c30e86190f96231457d8a8b241a3bc208ac073104e20944158d8d080a18cc4148d8b10361a54346847108ba1cfc2e081150342089460981a71b0e187430c87b30a8e1f9c4bb884502c1045641288291056362c2e088271b1a1cfc2028633045e079c41c888c80e704540a18072819f08bc1d3819710fe079a039c825105220ac6c580cf1ae617044138d8d0e7e01cc08a81a1080a18cc11781dd13c2206c01381e7003605bc4458075108631b44ad83a50f49033e08a882b104a05e46c386110d361a545494073822a20ac41281791b0e185403989e108de11ac232845d25922bec067927b039a304c0bd817d042635fc1c6815910bd033e4158825022a06840b58d73019e20a46c5846f08ba1194235807325922bec1d385c902f2361c3088615104e36342028633045e206c34d868d03ce222c421895b0f4a1e8c39d87410eca336439c85ad064606fa0b5c825105220ac6c5846f08ba119423592c915f60e9c2e488271b1a206c39f89910735033e412882b08de1174232846b00e64b2457d869f08e205540998a37022a05e46c3861113c21a6c346816b00360c5c067806318da14ac36685ab041635fc0be8c12819f2094415869f08de11c40aa8133146e1a6c6ce8403015a070c0674317904a20ac237845d08ca11ac9648afb0d3e11c40aa8133146e1a6c3468d4900ca14ac6d685ab150636aa0b5c825105604540bc8d870c2220a4413869b0d2a15fc0b5875c82f3177c0bc420b8d1a11742388229105620a4412869b14d6013c0268afb0b561e2c1054179822a07740aa882b104a2784346847108de119422e836f0286075411480ff01f60aa400d802f05850566235845d07121b141c641158966055441588250d1a11c422e8225182605646c381a70ca236f40bc8afb104a20a44158d8b074e17244138d8d080a18cc117815510361a7c238846f03ce222c4218875124a065c3428055022a17ca0bcc825105611743468471044a304c32881a7104e36342028633045e119454581e71cce2224426891f0bea1ecc3dc8d4303820fba0acc825105605640bc8afb1516240c733417982b22094415845d0d1a01cc23882251826209c6c688291b161a6c34a817d02f635fc1098179062e35cc2a9861b0b5a1e043e74317874e17242028633045e20a4413881b08d611742b2873f1cce079c3b1834d111624541c6417980e62094415845d0d1a11c41128c1302f605f40bc88291b1617240ac85df104e36342028633045e0ef44628d730e7e399c0f38763069a22347278845245a058648b856a82b3209441589e102b2058418b801a918b2094415845d0d1a01cc23882251826278434d817d02f635fc1098553118a16b20acc82510561174346807308e2089460981a51a86209c6c684050c6620a46c5881b0d3611940a283ef0f66183c46b8d7302b2054c66c8afb0e820e842e4817d0fce35fc4b985ad122b210c3b2895b0f41235e41388251056363420286331052362c40d873f0b821f9c45fc9771073211448b856e82c32094415845d0d1a01cc23882251826081c10281611ae62094414882b1b1617044138d8d080a18cc117815510361a7c238846f08d6119422e802702664b241cd8a3715f6210c1d3887511ae24940cb8453022e1a120b0c825105611743468471044a304c41488270d361a540b0816b15f605f46bf85530c3616b42bf872d0eb90c5e412882b08ba1a340398471044a304c101815513c211bc2358465062e0ac412784c514da28dc0568db7008e01349648d9d0546264c57d431780e6080c0ee869b08d6245418b8fd7151628f47084317806220ac4128073026e068c34f846f08e205540978a37040636dc053800d106e20e445f8015001e06940ee8afb02da05ec1998349062e37da48ac82b104a2784237846b08ca1174023804f009a4b2457d817d02f6082c6bf8213118b1adc42fc7810d550ac60aa898c82af03ec085407382ae210c44588c51c762094415815508ca11bc03982c3190e0ac470f407382aa1a7c34a84e11386217c014815710861a6c34a824f122a2a3c03981471527240c2bf4a8f82ae210c44588c480e720ac41289e1015a28dc039801a922b209c412882b1b1a20a46c58d730e7e170448a86330add2a2626e8a698dd6093a4e1c85f053e270a522c74107420cfa4c9c06318d90e6e412882b0d3e11bc238815502660e6c51b48c5904a20ac4138d8d080a07ae31981ea90bf2094415869f08de11c40aa8133146e055c421839b9116209c6c684050c661a540f580ad09c2033a0f5c22f03d5055e412882b045e))))) (q (q (q (ReplayFast.packedGroup 6 0x240c34d86950d1a11ac232845d15fe0c5c6d4857f00c602ec638835b05462a8411485ad182e05e406c8d1904d2330a18bc827104a2bfc41288270d3e11bc2388079010612b40988a390d1a11ac22e8229182e036406d8cc31ae212146c2852902fa05e46d18d1900c60e441348c70817720944138cdb15fe01e404184ad0d3e11bc23881311472240c4148d8f10361a3422e8d750e8e36c418b810d1bb608a40158c1702e6080c0a18e6680eb14b441288270d3e11bc23880bb026228e4119802f00f211ec03a89e30d361a34235845d033e08a457f8c1700ca018c6a68c710b8212146b885f301b6379c0bd8d19251e22ba2e0c827104a20a46c785c9074e11ac22e8d8502fa195c0c98873130224642cd8765145634644bf83908a5b02ec6d445298e5e17d2251c0a1104e20944f1869f0d2a24142708b83015a3562135c3a5050502ee03c84ad010701e441588290d721b5a03cc4a310562094413869f08de11c40418131147201e4414826b0d761b6434d868d08d6146c2f98269017629940a2819f0f1e057c57f40bb904a209c05d807513c6006a251c07904d61aec8eb426b904a209c34f846f08e2020c0988a39105620a423584a305460bda03cc0bb104a209c238807513c61a3422e897f00360e6c11380788177020c0178a24810f129443388e111e9020e41388251052363c13585c104d618c42948825104e020c51c823300aa02ec4968865023614b44a688e1115a21ec4148d8f0cf631c40438aff0b92065a296c07310361c6c2968ed28cf709f441588290502097417b84a2817720944138083147209ac294863100aa20a46c78073103622ac4a5871b0dde128c12e829518e20e94140408384d618c402a80751206209c41288291b1e278c238869f08de01f40978085010602846388aff074a08c42e480bb0dd635d43738c8901722e0c00d867b032e0ff443d8cdb125a29d4455823d05051b9e41288271ab2240c03986e70e851bae41288271206278c34d86950afe19fe0a3801a8177209c41288291b1e1724050890313c61a6c34a80bd0176006c6448b83080219ec6ba81470afd19ee3178a5e8a53015441388251052363c03984710d3e11bc33f867b0a6214a451c8d59025e021404180bd017602846388aff19122e0c1d2840114bd18c60398827104a0bec17e8c71010a28e2296c827104a1a7c34686ef09e2146c6b844a38d3e1a34237845d0c6101e603c8c1684d7209c412868d08ba11c41148c1700ea278c4158829004e1b7c14a801b00f320a4412846b08ba051c0a28a6507121e3c2434075904e2094346845d08e209ac1148c17045a0124025805500e620a403c8d4d0a5a20ac40d869f08de1e2436f8a3900ea0bf457f84a30e361bbc318c51b05da17ca251c827104a20a46c783a70b8a01cc296881b0d361a344a3894b129224b44b0887911e61e8c0ca84a30eca1654375426b904e209403c8d4d08e21a7c34d868d08de11ac22e8131147209ac028819f04522bfc60b80651b3e036431882ed198509ae41288270d3e11bc2388131147201e441588290d1a117436f86310a3617cc13582ec8be7209c4128d7100e6330c37a884c80f317cc244887f0be6210c377848900e620944138845147214c417e82331052363c40d84710d361a3422e805500f201dc1148c7115fe305c1d285c90e36251c4a4896110f21e8c0ca87650e3921fe34f869b0961217e6d5810d1b99213641388251ae220ac661871301ba38322f9c827104a35c442685f3108a28e441584710d361a34235845d033e08a457f8c1701b6367c70680630e2631c436685b4909b17cc0398525104a209c4228a3905fa08cc40d84710d1a117402a8229182e036c38d811b1097252c424c92d10c92116238869f08de480a2f9c015001e209c412807310521a6c346846f08ba1bbc37a8cc305da26cc138804900a22bfc68c8a3f0be5210e34f868d0912146a41cc2fd0a6204623c0c4710d3e11bc0998047025d1c760be86eb8b6236122fac829104a1adc3c5415f904e2094235845d02bd17ce2d881788b830e941d38c71010e2bfa0afc38d02bd15ae0a4801a82bf05e468c415182a2057c00d452b8e4a26aa24fc82b10521a7c34685190a2a1ad424486d6890f209c41288291b1e1a6c346846b08ba16b41c68d8504261dac0c28e4488070b7c08443c78c6629dc15887ea82b305641274179904e209451581791b090e6e0a19220862f08c41d385c9032629f43d242b192f6082e4968890839b3b341e58f2c837f1c94355418988ea1ae424f417982fe391208ac11516fe2d940d98b1e822b04545ef81a71a8105ae394816388ea493a0b0c84b113105761d28155a5461c7208ac1ab034a3042067c6bf0e1901ce415882513c205540398b81090e033c01381150096006a08ac155104a20ac0398b81019e009c24389e100362094414882b1b1601cc5c0811502c2057457d8231019e015440d85c915021d9434d868d08d6117402483910b6206220b0c0cf022a1a540aa846508e220944158073170207fc243869f0d1a11bc22e8161008e0124025812f1c2226645428229146e304c06d8d6d0a2a0f9c30881da82c30554412882b00e62e040678027090e2a32067c2b1104a20ac34f846f08e205540998a37022a1a6c23589031b62033c63680631fae2bea08ac8251056) (ReplayFast.packedGroup 6 0x87a455c9c31056209c34d868d08d611741c586b5142a22ac2d489e311ae25741098d091a0a28943fc86f10de63acc445c0451115289622e846b0716084c50a869b0d1a16a44f18f491d5e3b347968045028228941098141105620a441382c50de60ab46888d0f077a1ed448c49e388ba11ac1c588271e823a9c79f8ec71e4e0dac2c682131a121edc3da83ca92e73a7c72687f90b1a17b46bd48ab942a1174235838b0d3e1a6c3468973058a278c0a585b111ae251c1098513139628dc3fc88ab1e4528de22e846b0716235c10988271e823a9c7638e3d0a4a011409c8d09144b1edc8ee49cb88ba11ac1c588d70426209c7a48f3f1d5e3b347228f1f008a04e427589cb0f6e33fa4f1c973058a285422e846b0716278c51288d70d4a20a441382130ff23acc7678e6d008a099c09e889d12d222ec18d83330eba28ae7a286ad1e75289646b8990942b1174235838b1e0e3c447868e97126a3aea509c68d0d3616c2463c8e70ff220ee4a889370df906a600e845d08d60e2c415821313221fe47598ecf1cda0114133813d118e228c49088eb1076120c00686f1012e06a46f180bf169d26467a48eaf1d9a39ac022899093c73d047538f3f1d8e399402289e186d6264609e83c523b925ce22e846b07161a9c352869f0d361a34237846505520ab41f7814b0b62235c4a385630a26073c0e4810702121e0402382bd017a0a8c0ae89730a4a3c1a4b9c69f0d1a144c109882b247633ec3b389728a4b3cfc2ca8e3c82bb084c4158829104e206c6848cf7191e341c6828bc5169633cc61e8525085a0bcc11684050dc605724c6c95d13223c324aec98d12b9270e35b89c2939720ac4e54891905620944488ca89397477467d82129387386435a894493670b148ee49af99ee26663b48d5e932720ac4148d7d0ed234124c8cf01131f1644717498d8b1a165471b49778b1e010c47a4973991a484c78f48d791ae388c4e5836d1d1d2576796858f1c89256e3e1929f0aa1252649089110aa1251e35386a50c22158a4a2c45d08d60e2c7068df31c2a37dc49ac7f9116d247e7a48f1110561a6c34685b11c9216541b68d04923349249264917808649da48ac0430b2a23d2482c98f026523d624188f3801a23944b4882e91af272c1b583751c4d231e7368f491d9e04f4462c36b23b922be78f8efd104a1a6c3468e330b62165465b48ad8ff21bf2455c3fb1d9e2266788869b0d1a16c4724859506da33da318c829104a18c2449c7f914b122466b186f31ab918c631888910ed21d9c6474891904a20a431882130ed632da446c9691269222e92a8266911335e43db8d7a90ff1a9443dc46b08ba0e441984877904e084c67087b519c921ce3dd87b900e9219e4328d6b0f6e35a2432c827104a34ac69787b51a59218e3788a1501b62eca42ecdd9099a3cc2426cc770f6e321237ac6f70dea01ca422ce650bde3d02421c7f11402039450947f181b603745d847e9905620945ff8bf90de62eba3a7c829104a01d439e8d6e8e87354c6a886e518fd055e09b8203007603b4006920510b1024e23881568123024c00780908e3b08bc1d181968dd71d3c35546e7861204ba33dc663103118c664891fb196917d60cc8172889b10643f941e9842e224c4c0885d1112046422681e88be714ec31b86a28947208c38d44878eb218fc3f84403904e0ed43aa87b082ef10143f4417182ee00440b8420f845a148407281798d0a29bc10c415f805e09620a9c22f103e29e20a8c72908f2051c2bc856081770e9c2e4868510c6064a03ac825104e057c57f80750176011c48188291b1e278c238868d08ba009c0a8801b19b6051c0a98145028635d41128747182e266424386c505be09dc040810082bf01d405d804700aa209c41288291b1e278c40d84710d1a117411883a70b92065c43d892d12c6009c00d8147028a050c1128c17041e121a05dc825104e1a7c237847102be04cc51c82331052363c34d846b033e2bfc1d385c90176257c43b81791a9a01940cb41798d361a7c414882b09621ae436c8825104e1a7c238815f08d61a6c0cf8aff09621ae403a804f1052363c40d85c9074e02ec4af895d0f461d944f1868d08ba100c4bf802f0722006c68c8179028e16b2201c04f0d3e11bc23881330d1a11ac232845d05460b7c13d8101071a08941f382cd85860a9a05dc825104e1a7c237847102be04cc51c80730a620bf4119807501a2206c34d869510c2251408d8839106a01940318d4d18e213842588d590176013c4d7824d0945057e03a8827104a20a46c789e3103611c434f869b0d1a11ac22e802b02be2a5400d8145028e067c1128da915fe305c11883a70b92121c3b282cd1a9a12c43d18963125a21ec0c9817b02fa34646c28389090a100a166c827104a20a46c785c9074e08c403a80d100e6206c235845d00d21e8c638895912c6260449688b910f6064c0bd8d19115e0e24661825d05e610ac166415f805601d44138825105620a4238869f0d361a34237846b009e0134258819f15fe1b7c15182bd0dae096c35b83490b62057a2e0c72d0f9d14b6414882b0db102ee41288271ab23224057815881070884132407985be0ab203ac07500f237bc48186b11c2101e603c84710d3611ac04184ad033e02ea18bc02b003502ee41288270d3e11bc2388079010612b40988a3900ea)) (q (ReplayFast.packedGroup 6 0x139c17d876900ea1cfc65942fb905620a44138cbd197e0bec3ee494790522094658876919591fa615685d50126034441588290d3e1a3435a86b90dbe146c25087e9128e3a5c753895d007e11fc472896911ee29d41f68eb30ff21d3c2c98eaa94eb024c3528827104a119422e83ef1c9a1f3453a809b0bbe12fc74d49478eca1174235838b105220ac36f84a10d721ad41de85d501261a94413803d050a0b2c2278a151d8e0dac4a38581090223944b488bb06320ccc3ae815f1e7a0ce47404947842617540a5868d0d3e024c068851b1052251c43e8cf714ef1d9c67e47e98d721a3434f809301a21ad428d82ad08e20f9c0858a771d4e257472687e914f3080c7114a7781261ad41658eec8fbb1f7495248459cca026c43e8f1b108a12fa53ac5d50d4a209c412860f0f9929be241877111d2254e49d895292db24ec4b645d58d721752536c4710d1a11741144a698c2a124a532c5ed1805175635d85d4947f3cfc763836d1c7926be4d78d62931f1a3434a861b0d3616a44158829104a0b1448c88ab10f6359c6b28d6b0ece1bcc79f4919912228fc7a045d58d6e024c068845d08de1ad4176868d0d3e146c2ea846b07161a6c2d48829104e209415683bd131e285451589e3142622ac27882cb0c6232c46568caf1d9a3cb43da81411231263e04980d108ba11bc35a82ed055a17541f6898f089e2572515c0d108ba11bc176868d0d3e146c34d85a9142a278c278889091573c444558f489427284c757498f8baa024c3528827104a1f341f685df089e3a5c4c78eae8bab1adc2ea495d9d2e13c4753487d92ba21f478345d58baa3c3404980d10d3e1a54346846f08ba25147a486b50a360bb415683e70c360dbc5154a3f904e209434a868d1ac6358426e87b70c360f9c6944a3d8eb63cf2509ce970b1a3a7a4c7ce9f1c9a00fc92849738ff21f6403a495d89de13c477e49458d4a209c4129270926f0dd471b92771c39241674b83751c5d23e651080d91789175604980d108de11742ea88c78d6a0bb2455c58d1e5d222675983751c911756235845d0722175243fc68d0d3e034428d8f411e0e3c6c43f84ed09b921fe783858d1e4d1756346869509ea0ab41f3861b0d3616a4049863110fe1bbc1658e970baa3aca43fc68d0d2a13d415683e70c36024c068869f0d6a146c7a08ea71e0e0dbc01e819f10fb13b478d40938d761ae4049487b90f621f4730487b8bda17a472e41599e4e3cfc753869b0d1a11ac22e83910b5a056471e48778296185a42ec9451c311e0643b8873104e084c43b87b71a19024e04986b7104a1a9441387cf07d20fb42498e8f1c9a3a5c3e685df077a3abc35a87811d4e3a3c09e8e971d3613ac04f84bf11f2254445e88d7063d1e063078e9f0b1a235c1e54093915628f435b80928ed71bcc378888a8e8704fc8ea809f06cd137641388251ac2358c3da8d5a84df011490d91d0849f209c412888910e634e43da8d36849b231c24141c192a224da0aec5eb1ab5024e0a2809282b30dd42c88d028127024c1f3887e8127024c173869b0d1a21ec2d488250d2a186c0ac8f071e223c347808e590ff217b44c78d7a82b31a3434a887b0c36024c353869f02b20dbc26380fd14ca13820acc87b01260b9c509868d0d2a186c162869b0b521a7c289815d10fe0a940ac8a6504de070453691e282b32094238869f0d2a11940ff84dd0e8621743fc84eb19062dd40ac80b3049d057679f8f1f1e5a13ac2f4895d1ab5024e34d868d10f616a43528829104e209434a82ad07ce186c35a80931e0e3c447868f011cb21fe42f680751af636243b5821306421d7439e8f08812721ec15683e70d6a1a3434a861b05521a6c2d486a7142605741b784e301261754022819f0ff20934352882508d61174023839112ba0cb43188213038e097c63545d5904a25cc753419f9e4e49dc732409386de11c434d846b08ba39ac79685ed14de011c049839112ba39140cf8c031a0605ec578415d8d361a342d486a508e21a7c235845d0a2628ac4828047072208944ae832d0c62041c0e38781017217540ae8a3f1d4e1bd44484a3f84be0dd463086f51c792416353882b105211c434f846f003629944828104945720ac4128f3f1e3e3cb427585e9147d284e34686950c361a9441488271d663d247978e6d008a163409f8a1306de138c24188e512d2242c2a685651455284e50983fb1e45291e90384be922f388c74f89171c99284e7598f491e5e39b479180450bd6494243dc6a70d4a1a54346814d1426157c2b18a6910f60f9c30e882b0d4e1a94414869b08de11ac22e8a47008e03f41c884c5065a070c36f8349054529b616287f900ea29c43ec826e948f1a9c352846b08ba0e44523487b8d4a053443d4a69829a29b45344a6f8d4e093600d8a65049929b6352814d055211ac22e804707220cb40e3922894d71fe43e14a6994ca1a9c535485d9e3e3c643fc8a688e871a54346861d1056209c7988f1b108a21743a14a6b80360aa4126c46f08ca0b0c12680292451094612882c294cb1a9c00d846f08d6009401682a32451296606084e0948f291c1964a2b8eb628aa522c09f0bde12fa51ec6b7147928fe8f08caa9113209c41288891a6528f670c8e150d6a38343fc807500e61b8470548ab8d6e22aa51cc6ad1e512896133883d801a20f445149c3878a) (q (ReplayFast.packedGroup 6 0xb9c8eb83190d1a1a7c28a84770d561cac227452d80f61aac394844f9d461ab4755431982161a7c412807b10561c34346870f05ce145416284e323ae11ac22e9219089e0e2c2a588591bfe3c347888ebb06d6099c451889d124225a442d891111761cfc0a586110f020ef48ee8319001603b4075820102a214b40ea8f0903da0ce442f829f1cf11cfe1b582131052209c7808141239e21cc3db85510ece34522a5c827104a0fb453487d0889f01ec412882b0e1e0b9c90c810b0d3e1c34346851508ee0b1427188290d3617541f3814905561b64355926504fa1cac39b8f0d1e223c2478085a904c6228c452892111a624444ab844f06560d742a586ad1335152e413824f0ee2177c2a587470e7e3352227c24b0d6239e2085c69f104a01ec415870d0d1a1c3c173851508ee0b1427191d71052209c34a846508ba042c42285550a56113c7478e4d1d3e3aac8e988630e5a0fbc759861b078a245a227c829104e1a543468493089e186c42c8f111d7639647848f01078a474c48bc5ed1a7a492469f485980f64992422c07b104a20ac38782e70e1a0b1427191d7105221146f98e971c9a00fc04d86d7094211fc473895110b229e40764845821601ec412882b0e1e0b9c162870d09c648649328493108924162f6854e91d717b42a848c788ee218e03d86aa908b3c347888ebb13c23962049c45d08d60e2c46b8213089e124c41488271322024c3b385951a2a1edc724410b8d3e209403d882b0e1a1a3438782e70a2a11dc08588338e6e1aaa3eec93304cd1e7e490885a8d9b1654241410b80f620a4412869b0d1a042c2e2c73123bd042e412807b10561c3438782e70baa11c408582c509c6475c2e286cc8a5b01ec29645c58d361a342d486950c3626342e28f2d1e923914735820314c91b366ff8df31bd6381c70c8e15008a49da2eac827104a49ca2e2c98d08d611741c8869b0d1a16ac2e2803f050a245c75945c59cb238bc482820317890a1644589371111054e2f691d480f71ae435d807a81271174235838b10521a6c34688d70b62084c66f876719c501ee0a985d501260344353869f0d1a11bc22e86b50a360bb4156807b10fa25741b8844e80f7024c068845d08de1ad417682ad0d1a1a7c28d81530baa1a9c23886b70b8a052c1b883ed142a00fc142822900f50a1635b809301a2117423782ed050a09f44138825119a3abc78f8f49196232bc131809d0f6a229425f88d311fd01ee049803f08ba054c23586b70716034423782ed050a09f44158829104a11c434f83630fd2120c4758921114601ec14f81310d9901ee22e815308d61adc1c5809301a211bc1768363050a09f44158829104a0a8c03d86cd918e21143b48cfb04ca3a9a03dc28501260344353878900f6006a2e2c45d02a611ac35b838b0126034423786b505da0ab4346869f0a36113c74b8eaf007e29d43f491ec87432f1406d8a2082a71aec35c86b50d1a1a7c04980d10a36117423782ed0d4e11c423282a9055a0f9c08583a10f3e21f426292750ada054c35b87dd09e23c320a9c8290126034422e846f05da20cc14286a70d1a1a7c28d887d09921754352882b104e2094366815301b6286c50c88630ece28442a9873d1479054e41488331056209c412881b13e62ee45d98bb717562c1429882fd0cb2218c2e281530e3620c44944833976a036c50b479f8f3e1adc77a479f8742024c06886b508ba11bc176879e874311c404980d10d6a117423782ed055a0f9c08582a90d1a1a7c28d86a7105620a4413882508ca20cc43e895d01ba039437a84c505920b1c6ca8f0724ea15b42738a0713d2280c5048a05080a1f743b489f706424a941d089f49067024c35a88330d6e233675782cb1e7d20ce22e846b0eca0e4441948c797fe0364519484597f6036451848338126034435a845d08de0bb415486a70d1a1a7c28d89450d2a0ab41f3876510661874262927508e2042c34d85b10fd220a441288f91332358a419c5d5029a1a9c352869b0d1a16c42b147e9905220943f491f904251fa63b3876d19f91e7e346869f0126034428d846b08ba1d941c88362850b1aec142442990660032142c09301a211bc22e88c705090e9653b888a85f72f2406d8a22850b1ae417d88450fd20bec15685d501260344353882b1052209c412869f0d1a00f414283a5089e1ad428d837110fa32c465786b70dbe3c347a48f1f09421ed404e925c874b024c3f482fb055a03444158829104e209440d84710d3e1a3418983e702161ad428d86b70dbe1f747868e6b094213c46588cad195e308c5d7826f08520e941018377119a238439e89650f3d1fa617d87e9108b1adc75747e985f6024c16587dd8d6a47f217dc6b90fd21d9404980d1104a1a7c346846b08ba0bec35a851b1d4e257465883630ff20e2c4a28eb285f71fa43b282ad0baa024c06886a70d3e1a34235845d05f60e2c22786b50a360d8c43e83718c22132217dc7e90eca0ab4415882908d611741f386b50dbe12841c8868d0d3e024c068851b0baa0a1435386a51052209c412863105f60d8c43e84f109923c442a987f90eb601d46608cb30e7e3c221b1c94719190bee31885810d1a1a7c04980d10a361754142803d0d4e1a944148827104a36547838f41090223944758969124223dc451884504ce098c264837106c6154c3ad8f3d128e) (ReplayFast.packedGroup 6 0x1174235838b1396235c3f4821309d61fe4791407f923e01ce41388250d2a1a34039807f0e5a17043e683ed118e186203fc15d0d361a342d480730baa042c34f846b08ba0e2c03f8f071d763c3474b836b0926084c2a585130fd248ec3788767132501fe03f80730baa1174235838b0d361a342d4810b105620a4413898d11ae084c6838d091a0a02fc2ef8a690c2a3a9c7578e9f1c46393402186f124a102fe41388250fa21f341f6872709261cf4755407f80e617543d9807b105620a44ae80450dae1b64250827d131a235c0414073821620ac413869f0d1a11ac232807f1e0e3c4403985c51d7602fc4bf8e7902ca073428d84770a563c241ad8f0506721f6403a8cd70de2334a0e6c07f02ca37fc78080730b8a3aec0a08f1102163c1c41488270d3e1a5434685131dfa185c2f481cd10fa1d8c6b38d69077a49242958f0882cb059405fc0bf00e5073641588250f26277437889d680e701fc0858f111e0e3c343fc807300ea1b84782419f808a020a03fc07f02bb25fc03d882b1052057436c416592fe01ec16f804d04ee057614a899682b305042a6407f80fe02fe2e2831880ff042c34f868d08d6117403f851b017e05740ac838d02ca3d047678f491c3213c444c4165821625fc346869f0a36059434d85a908d611741c6898d113a22bc2788df71c2a224c6f341659d021abc79841598d1a1a7c085851b0d3616a4235845d02b224440b28f49071a1fa20b2c10b02b21a5434686170d3616a44c6887282bb02fc4bf868d0d3e042c03f851b08e21a54237846508ba057423b84c50992186c93d83e705560b0c061822903a50576346810b08e21a5422e861702b2218c0ae83e7029208a40ed41598d2a1a3430b869b0b523cfc43f8e0c817f1a34085807f0d3616a405f89e310ba28ac2788a130596216205fc07f0216117423782ed0d1a1a7c28d8695017e11dc264885b055902fe03f810b08ba11bc176868d0d3e146c34d85a9017e3d044558911112102fe127815880ff01ec238869f08de059423b807f05be0134432807910f60aa413b832507f60a5400d8101016e04ca03fc69b0d1a16a4085882b08d6117403f89e3071602fc7598ecf1e9222ac1b582130ed6341205fc07f02161a6c34685a913c61174235838b0d361a342d4882711ae26341098d090ff21edc3da81cc80ff059423b868d00f620ac414869508d6117405f84c90c3649ec1f382ab07221b5c36c832b038e011c03f88b2817f059434d868d0b52138c0cf80bf09ba22ac75980451e9220ac235845d0722222439f8284817f11dc235845d07ce052415682ab072202fc19544dd833e0594346869b0b52263442f847700f61aac39584dd0ff248ca26ec0750e7a29c20cfc10b00f63a9c7a08f3f008a067c1f382ad058a49920b2c10b0d3e1a34289816500f2266c43d83fb88e21a3422e89ae82cb1a5434686170d3e042c289869b0b5211ac22e816513c60e2c1fd83a59d663b3c7a4836b07490fee22e846b0716219c1fd84eb1e3e24d475f43fb8d361a342d4898d09b9059634a868d0c2e1a7c08585130d3616a40ac824f11563c8c0ae83fb07ce24644e68164849f1a5434686170d3e042c289869b0b52219c12789d109d61d8c1f3898e93a33c7c2c68f14931f1a7c085868d0a2601ec4c7926482b31a54346861702163d047938f1b0bd205624d7c3e70449266e16f804d0211266623b84c9039e04222e2c07b1052209434d868d0b89057634f868d0a263c8c1fd868d0d2a186434d85a91e463cbc455815d1cd9257634f810b0d1a144c03d869b08d611747538eaf1d363acc27585d507161fa42d4894788f2251639986aa8fd31fa44148825135d24de23c807b0ab21aaa48fc47900f620ca48bc03f23dd244643e84eb1c0522be41388251ac234a43db8d62914b155c355489d88ee1a6c34685a902161a7c1de887b0a3613242ef889d0ff23b347968e15028200fc2789260913b20946b184f11bee381c0a0895a90f701ec235845d071a2192439c69f02161a3428984dd10fa1bd42758e031e3e0b7c3fc88ae90cf1a5434687b30c2e1a6c2d48a131d3613ac26e4837906e0032432c2df009a09ea431c69b0d1a16a4085869f0a262634127c6950d1a1ecc30b882509ba093c27583e71e3e21ec3fc8d7a90bf1ecc4148827104a1a543468d811b061edc3da8d351aee216e1f3861a908b084c7a48e49123e16543b543a584263d0441588290d3e1a342898f2319f60fec1d245c1904e20942e0476390ca21cc3b14793904e20944e789d10f6a274a3b1c827104a219a128cec706d63cfa05fc46f08ca03f407f801b03a602fc1284165829211ac22e81db03b203e400d839102ca0caa39fc2130de63412227c10d01d5042e03d91d7104a20ac38782e70d3e1c343468515021611dc39f852b089d1cfe412807b10561c34271870f058a0b9c34f868d0a2a042c42c84770a5632ea296d1e511750c6603d8829104a1a6c346846b08ba0e242d5879282171a7c412807b10561c34346870f05ce145423b91d7063214b403d91d706323a5c412882b0e1e0b9c6f9803f02161a7c386868d0a2a11dc27188271d3e284c24188e512d222ec485873f1d1e05042a8854d0bbe15943b183ed0fa11d8e74f8e8f028201ec41488271d6621cc18e83330ec61ce4355473f904a01ec415870d0e1e)))) (q (q (ReplayFast.packedGroup 6 0x24d412b849b0616237250bc6130296239250ac36d142704e418f4a0989c61c52108c4790421281e41b876b03712816112810892bf16544af4a0386b209624fac40f05fe11ca4f9c02f04ad278e09c831a93c31afc24d491f8faa1f3c31c891e93a7374c6e8847293a30dac18d49cb89ae031a4d7c6ad1f89265e2668fb4932713347d84991861615724c7c33304b126364a988a092831aec4a0498186ba09924bac7e50c4e0a124b4c04104c9233609d859106ea23324afc3750ee52576356918a92a314dc24d4941851609da1afc35f100924ee1a5832c926f0a741a8c35104b124d614f84ad0db524c60a68330925f009400d492d89d61b32494d20b106d249e39985290ab616743024925826e0032491c7d30f9e10f433d49218faa1f34206851c923f104c28e491b875e137227ec4fd094e126a1c9c14d065d0e3e1c98457071d24660a385770a5124461ba836b1fc123be2ef858111c918162fc86050d45239639985248243048406248e1852609da416c4eb105a476246fc53d0ab9237629b855c91b712fc7e6854e91b31ab47fd48d58fee1dca469c0331fc521762f5885c91a30d9c2a648cd80820632465c3750082099a461c04f1fc522e61ba82669167242c457d2bb031922ae0f681d290332064229482f92a620ba453c81911a122960228480913b173c26e489980423dc244bc339063512ee01f84ed23da12ea449c03324d5224693588c1063522161d5838c87b30f6444248898e4e1f543e9880d0fda11ca443c53f026122161f28472910717740b9487f86aa096a43ec6c1248d21ee21d8228816b043405a487380861202438c14121d121be3fb871490cf12fc431c58109c6071242fc5eb09361274271858110bb12fc7e6883490b7105c28e48598066043400f84290ec602d242ac4750d7e4b0a107c42b041d21464958986909f1cd41f5884582920cba419c03f106520fe0a181ed03b120e626684ba906b17ac8ea483389da120a417c7730aa21fdc2ef87d483d308bc0f440bb846202ea1e3c22f078d1b3602186cc8e3b170c38e481b876e488a2fac0270be905de40f81768b6b01ec2da47a590421e923d1c8210f45079e11781e6900720744014805903a2012400c81d10011e8641087a0823b08cc08e4119846604620cbc231032d064e1188192832b08c40ca47e7903e1f9a3f5c81f0fd520664968896801b234c006481791a6230a40ac8d3110d204e46988708ff7248444247f5924221ba3f9c92110a11fbe4af891a8f63257c477479392be232a359c9750d651dae49d88828ec7254442a474f92d2213a359c9310d651a1649786848e9724a4342473f924e1a12391c9250d091c6e491868488a7237422946f591b6114a006c83f00191b9e417800c842b08b410a4217845a085a08dc2330235086611682188cf7209433d4487904e121a226c8270899175611d86e68b8b08cc41c45c1904620d22b6c47914e5070e2e981c2838f0ec40e34563805a4a5a2b0c8272515157e1d892be826708ec099412d847604b2098c23b026104be11d812e83ff08dc0ff44c588ee1312114c2350451089611a82248abb20ac391455b88f2157a2aac4790ab9152e23c855a893b11d424e449988ea126224dc475093514a623c85608a4b11e42b144c388ee130a263c477098d147641387f48a2f209440c44dd90521ec2111c2350445089e11a822689a3209440b44c9904a2052249c825102511c641387f287f7209c3f743a580f62a6a1b1c4150ad90c96140845311b20c664af88a6850b114c3428b2111bd094646a8452849f114c47088de83531afc287815d809e0712064c11f0191055e2b285df0a9d024e08f8100801316342f48093000e0024085c4bf1f9a1542049c58d0bd2024c0059260812716342f491ee81070504925407f8a3a1a2c28b407382ba024c03f807b00e6155478286ad01063c2205fc09b02ad024e0ae882900fe01ec41280730e5e1e341ae85290b0220ac2aa86d70db2128413e819f1d461ab4755808387e2479a03fc07308f201ec4a2815d00e611e4085807b00fe20cc50a407f80e611e4085869f0d1a11bc232845d017e01fc041851b05da0dc43a54083817e01cc23c807b012613244528073017e01fc041809308f20dc4232845d07de0ab416288d708ba11ac1c58213247626443b387e90de2264a049c08308ba01fc05f807308f21194127861107de0ab415582c501fa24dc00d88d7035226442ca80931c45093e05f807308f2131c03f807b105620a434d846508ba093c1f7814b0dae1b640e1804709a1093e041807f08ba11ac1c588d70f023b3c4228eb28107042c753804500fe094403d882b10521b5c36c84a104fa149404141cd8fd21bd431840bf8d3e042c346851300e611e403d846f08ba02fc176807f10ba21f40e6824f114a042c34f868d0a26117423580bf00fe0e2c42e887d0509093e01f845d08d60e2c4138825049e09441428581090623944b488f706323c7c466809d196232e43da8cae863311e403d83630ff20b2c3a78eab05e71ca4355428580f61fa475788cd24c909461288ea6849f209c1098cff0f6a33e20e6c45d08d60e2c1d240bf8d3e042c34685130d3601fc2d880bf1e363cfc7a0845d08d60e2c753825104261fec068881b0fd228dc29284e513260bcc38d82d1128205964c088b8817f) (q (ReplayFast.packedGroup 6 0x1441568adb84ee0aa42188ad987562a2a56bc2ad15160aa256ac43b15a719ac1144aa189de215e25f885701d92a3617086c1151a27d454bc43504512a3633786710e292a2e1838409039929b61d581cc94b317bc3e14a5185161aec36e4a29809a28a2524c23b047201240148a48949b08d411b83e703a529261448088947f08ec11a8a28945b00bc11b8239028a441a514c2df020128462c7926085f708ec516823513fe03945088a3902f60e8402a869d08d21a8422d839104d209c413982fb038a01a42588a28947308ec11a823915ca279c06d8a6094331cdc2ad4a0b8d8e126a4fac2e105592616335822292ff0634241881311d925ce2e589278cce1192481c6bd10121e2a47cc60f098d235e39a832e919f10d433281cf0449231e1b48139116f20f4132488f86060aa2444c77d123520ae35a92c28d0719e434086830f6e108c50c48298cd210f43c384c8904f0ab4154840906120b0a412c41708e11b2623886c90f034b0c28e476d805605b23a8c7510d551d9e35386d88e1b1cb443646a3855210cc155469f8c6e18f4294469b819a031c184813083f71a440fd85770d2b05d40b783b31fad1a36149837f04f101ce03989f48c0b01cc44445f380e6249a2abc0730c090f6603983d888e701cc2f9446f80e6223a232c0730d450736039847280f70ef48ee4073a46e01cc03d81cd08ee1aac3938ef088bb1db437e432984060db45e24327807e11fa03ac5df09c60dba039c825039a01ec41588290d2a1a34237845d00e61c3403a83270e6e119417682a9055a2a0c194861b06de1e042634465904a0c9c39b81cd00e611dc34a868d0a0e013c1b784c524f6186c00d83e7118e0aaa193cee700ea0c9c2a388250d3e1ce445b80730e1a3bb2193c0730e1a209477c83271d8e3b0c394872f1d9225cc766432780e601ec0e683270a0e20940278557038a1a6c34685ad0e4a28e2193c07500e61c340e6847700f620ac414846f08ca117417682a9055a0ef41f783270ece0dc455a8781918e2dac36b476788de117403a80730e1a0bb415683bd1d3e3c9c703803d05961d9c8ee81391c6d1d9e1b48e36864f04d40a58e9f1e4e381c71b82b580820da416591dc80eb01cc028807b00ea09ec41282ad064e233c392923880eb3b9c41280750e560ad203ac0751dce1a7e4128725056901d6039805100ea1d9c0e6882508ee006c39c81cd0d3e1a54237846508ba00bc01582c309c20aac55a83ee8ecf01cc38689031dda2a2c4124075828a01d2235cacf181d01d603a87670a8e3be434a868d08d6119422e814307de186c1c68a4d0f011d9e77388250e4a209c77c87d90ecd209e4128725154201d491b81431d92151c77c88270d2a1a34232845d07de399c30d85ed078a34fa03ac2df1dce01cc41280750e4a1cbc51c4559834e2d8a03ac075028e3cb203aca6d0e1a209477c882708d6117403a8e0d1e4e1cdc0a585591c7a28fc1c68e650fb2080c5e540759df21fe403a87d91dbe15664128ef908d6119422e87290e6e15640a58ec91c820e341f7836d0f01231e34f869514b1209646381cc8fd3325c64c87b519291e264c284a28ecf1abc546470d8e1a0732389c50706dd07360e68ee700f601cc23a86ab0e4e0ad21fac65d085e0fd20e6c1cd1df118c658a817b149116d6584817d1481164e5b78bf1034a349224fc14b0c260752245cb03174e06ac5d04489823e022a1f8c3ed05550e964bd820b03cd07360e691e71dcd073677381cd056b1ab477841cd8b261a543d9868d0c2e25fc1f88a51074a073446b8780839b0fc403987b308ea0734232845d07360fba109c5ef24a50736039807b105620a402881cd152e0ad20e6c07b105620a454b807b105620a436c81cd00a23abc235845d0722013c6f98edb1056209424f87e90b6a13bc3898ea6839b3b6c03d882b1052097436c86d700e6013c244848b0f1216d415a8ef508d6117412e82b5072220ac41287130d1a08a43f48631039a38f47068375042623e217dcb9718c2036c5054213842620a427782fb0ece495c79f4ad182720da418d42b580f620a4412846b08ba1e3c15a878a959f34fc0d28b7c959705240ed40c9804a0322564c05104f12b1e0f680cc958b00ac0f6814302e92b0e10082c502112b063fc895a957f011c1084abb8092006a55cc09b007648fa55ac611098d05fe5ea8bbf02fe295a559c4e1098d2ac63f28284955f014424e485f813e217a556c2bd005a095a554c02915512aae1b5888a95530a2412b498f84fa263a553c20301d9155e0e2855706dd1c3603d882b104a14143864aa5871a09e2551c8c1063d2a7e165803d04c5294e0258a52953705342924a938f3a1c8a547c145065d2a364bf8e82916f1c943958a8b116e3bd2545c7270e4a3be43fc8ef4916f3a4c235845d071622dc75b4a8987da0ab2542c4c10c2d02d604a80b490b3025442c4a8387ce0ab24c2c83113092a061448a7d809209da53cc70b0a2d1146119874b0e7e211c54c811b08a2065a208c1ff082205ca53bc40b03fd29d631a861c94e71cd40a28349065d0c16182855c94e3014413d4a69887e089a532c5d30b96125a51ecdf91bf61a8a51bc03700823d8a519c7330c26052c2944a3189421b6a515c3030265288e3cb8770943714b418d49d18282274250cc7e70f3a15a249ac29f095a) (ReplayFast.packedGroup 6 0x2884032818a97db16342c78e4293a7038c34e846909ba08ec11b856317da08ec11b85630d3a11a411a86a108da304c45a8a2913a612c4151855d0dbd038e23b852b0d6e038c3554bed8d2e118c06585470d3a15fc3478469046e1a8411c8a3d013639445268a3881c7177c06587310d2e1a3c2a3872d0c36038c2a3869d0d2e08ec11b857f08c611a411c856314730d6c0b849fd9dde1ac473940e381c6304c6e380950d3a1a3c35086971479038e39885470d3a1a3c11a82370016038c4cd8c11043e16ac51c80951bca163c2a88913102e27f45efc23b046a08dc11c8bec9473087c6da8db90a8e1a74347823b046a08e4005858f0b56154451c8913102e2f7c5d1817b01ae2fd25efc235046e002c4fec9fd063d087e6e580951bf9038e398823b046a08dc005800701c6372c74a8eb9012a37f40838103058a00540e98e2d077a087a071c7310a8e1a74347823b046a08dc11c80e31b863a3404a8df1020600540e985ab1c420ef42c78bed0795038e3988235046e2f7c07189fd877a0d82071c7311822305c06a8de501bf163c1b483ca81ab08ec11a80df01c603544fe4c178e623044005800723ba0da46dc80951bc930466e280951be92fe6250827d0db92f7e2a3869d0d1e08ec11a82370472002c0838103058a003c00a81d30b562f7c5f0858f0aa2242c8ed91d117db18c40518ba297c338fc3568e38916b08ec11a926c819722d435b80cb08ee2f8c76e49d3847608d45f648b597d6032c3478469047608d4231846d08b62f8404d80971b6a274c6098a290c1e378426488b51bae2fb6173850b020d22d66e18dcb1bba1a74347846908b61fe46dc83910b620dd445a4be197d6032c11d823517c202545f68c13145230443088e4b1cae39a434e868f08d208ec11b845b072216c470d837517f1304672f8eff149a3b04795846908b63a741c5836b1821304e11d8235009e141c0814c119e561a74347823b046e11ec2d48e3517f316545f9ca2101462d2a5f6ce050c2237a21d0c3a119ed29360a48a4c97d708ec11b85631ce61abc7714be188d2118c236845b13a618446dd40cb819608ec11b8be11c0202545f64be18196026404e8db5047608dc2b18ded0d5e38225e5c02b018d032e234823b046a08dc231846d08b6002c2ef8c1101960b9c1568101020e0ef40078015009a013c27180c71796026404f8dcb1b72370c4e98dbb149a3ad41b4831f11762f9c8f286cd1bb92f2e11d82350202005415683bd1e262fcc5448a4d17c1032e608868f047608d411b86a10016001c0658513020e040c4cd82c5001e00540638bcb1d32373c718809717f2396a5e5c235046e026404f8dbb03a629345ef40cb982211a411d8235046e118c236845b0016001c0278101147e0b145f58099013e032c6e189d31b76052c6dc81d3149a0ef45e540cb847608d411b80cb018e0a9400881d31ca13046350869709ad2fae1628235046e002c0038f131d3238c45f58dcf012e396c0a58bf983a629341de821f1d792fae11d823717d52fce11d82371cb6025c5f6cdcf17d7158c73d86af1e2d2f7e1de823b046e0b1415280c517bd2f9e00b8be58d7a2f8e39786aa97c3116c234804d0712013c347823b046a1a8400580071d323bec7188f211d7a0da48ee831f058a22ec45e810723ca25ac271851309061b343e185811e3a1fdc35e872f0f292f7e00580071b72370c5e5c21f1b892f2654c8a90977f10143f34bbb8f4e1b725dcc72b06592ede494831e976b138c0814bb3875a09e25d7c3b1075209e25d5c34902bd2e9e256804b09352e8e4ff817b13cd2e8601f84ed11e92e6e04780890b9a150c23245b385fa14c425144b5874e17240ca84b5023516be2d986890b5d2e5e06c842b04311e861d387a0972b19c41144227829a1cdc1138fd30661089e39b814d08762b5411386650a49241609f89049727174c2e5849c890f104c2434b918a0e13125c7c6c525892e2e28584c49713163c2a64b878a8604c25c2c6610a352e0e13c8439075201ca5c0c2bd05552dfe2218671044d2dd631c847096df0adc5b74b7185560ab415d82b705ba073257fc6bb05160ed41d78aff04b12dbe15d86bb05160a944a08275001e10c412c83a90399209615e882496db0ebc0e64b2d8d6e4b12412c2a905561a8c59646438c8620925b5c68709c12d9e220843705592d9621c92ca96a3110453c4b4f8fa21f54393851c904b2094238840d05552d16336843d09912ce6262836f09360714572c65f15c92cb601682bd155a2c94596825a91b717a446d4a9395261f9a599c00f05560aa412b825b1656101c59949358d7200a414f804b126a095c04684fd0a1e1752596c40716592cd61f681d8966710cc596c30103992cae12d83b104ad2c9e014829b04b12c9615e802d155a0ec412d4b23802a239429485cb0b61282e0288a0a964300a41448b2085d7013436082eb04f52c8612b840f04b12c7e14586bb04ae2bfe007827895fb01440e244df8bd2154226dc4df0d26136a57dc66d09a129e63368a7894e31b1c538410b8bd2042a56dc2df009a1b0456d807895f3163442e4af58d764b0a578c60f11c92bbe156840905512bb6169830b05512bae14a8a7c95d31b0438a4ae78a8a0c442ae4ae58b9a11ca571c4ef097d2b861f6814303b52b7e1708a8887af0f5c1554add8d8e))) (q (ReplayFast.packedGroup 6 0x289c69f8b5d159a1974319817d03220bd417e82f905e2213469d8c4d0fd2264436886d30e0a34f468f8d2b0b92019429780db08a1064611b8b5d0d2e118c3d984711a7e18cc202823517ae19742178239159a08ec513881d0456064412789650dea34ec39e8d3d0d9e347c29785c705091cf634b84630f6611c469f8239159a172439e87a48deb08ac127894d047616cc5134191846a2f5c32e8239159a08ec513881d04560e8c1d38c4d1a7a1b4469d85310daa128c68f894b0b8e24aa0bec69708c61ecc2388235046e045423587b516ba34fc319840517ae19742178239159a08ec513881d0d1e08ac350846d0dde157469d86f305fa14c437887e91a5605f4289851901a21bd43a5871b050a211c533811b0322086237ac5bd0b8e34cc2428d1e864b046c42386f482fb1a5c23187b308e211ac3da86a108da1bbc2ae8d3b0de208ec51382fd0de61fe411a8bd7046e2d7469f84050cba10bc11c8acd103a08ac22d817d05da09741928c4d04d233840bd839904a223241bc432585fa018c1d1832482fb1bbc11d8a270d4211b42ae8d3b05fa08dc5ae840504722b3411a8bd70456034460982df10321b847818ea1111605f471c481982f60e6440c821888d708d411b87bb0f6e11aa3dac235046e1ed42acc55917b9308600c86aa983f0ea41c84c1d9726119260cc4410e120bb43628516982f0bfc16143d182920f441974c118cbe16aa602d21101cd2fce31d81fe97bf13244158516979719ac1124bc3861204ca5c8c09b027a003257bc2e705592bce0a0837286770cec57289e095b30114006485d813e217255bc09d09de12fc4f388f700b6483c0754a6d89de0b2c42b4a3d893a14d40e248eb91d617b473e4a11898e14cc1b749e7806613bc52349d391fe12fa4b9c3e7005e0d241958a830556096417f8439057629b245cc3e7055522d633884c8914f00a48f4437188ee0dc2420c2e305aa073234fc149065e0ea419843cd8862096c56c82588427027c275821323b10d8629987330d3e1ccc47289730a51087e01291e8842f153c94f87c083d311541f18b67169d032e21083cd114e085a003c697046e08d434780cb0a8e001c30c861707da0d82071c011018d0356133831f01a70b14052c3bd0559001e06980a509c6032c00580070bbe284471440a588ee02940f482fb043e038c028839b01a916d6145827881ab032c05281e905f6038c5268c1108ee151c34e8235046e1a5c11c800b0bbe050c0e983bd0b6a05c42b2857f0a9e244c40b852b01aa377450a8db88b6b038c11b823503a60ef45268c1108d2118c005833306b60c7446092450aa214ac06a8ddd0b2236e217dc23b046a28a20f4c0d309820e82052c0d3098208ec11b82fb172202946f880951796370a052c0d309822e44236845b0a0a0bb40658469047608d411b82390bbe0e840718a4d055a30441de838903d236d46f28369079621042da817d014a028c4fd4841846e08e455b80a5148107a604a81e91bad0bee06984c105f60e8611d823717950bee74a80d30982032c234823b046a08dc22d82390bbe372c04b8e57149a3ae41d081d3077a0e2417d8e2c8743372c04b81431cad0bee1b483cb0b6a02940518a1c83d3002c0038095059647741b48db881c7038c04a809b1b75038e6da80971bd1035e1de831c81ab025417d40d388ee032c2a3869d0d1e116c00585df01c6035477985ad01ae034c35d86b90d6a145c71485910aa2242c8f281e907421b3467b83751d290e86350846d0aba16441d086f11dd10e8611a82391a0a30140bd8af283d308d411c8d0b181205ec57b40d388ee038c06a80d70d3a1a3c06585470b5a177c1d08ef30d2e116c96186ab0992186c3958e290342028411a8237001616442a88913102e034c76881c5002a074c1de8a151d69034e00585910aa2244c40b890b23ca118c34b8471047608d411b800724c212042918eb506da28540698a21178a2d2c6858d090846196c31981e88b5316441e540d788d2116c1c683910e5647fa069c23b046a035c50f80d31785035e11d823501ae03844fb43a1819608ec11a85df1082032c2a3869d0d1e11a411d823508b616a404a809b1bba36ec5268dc50b5a0e346dc859106da0e822d4c0cb1b6a0bee04b8de9149a37d470985470d3a1a3c234823b046e116c2d68de5071a16441b68bf281ab08ec11a82fb058a03540838e0f0d5a382217dc0e313a611dc17d86b918261aac45c8dc685f7177c06580e313a611dc11d82350b521aec35588b505f6013408142fb8d3a1a3c06585470b5a177c0058007043e2fb493088b91b3636e46da80d705f522e60658547012e02546f48615149a1ce245ac69d0d1e1a8434b88b51b8e025451e45a9847608e400580070b52305c45a8bed0aa2242c8f291db09021284048827d04c6370c04a8df0908328a460988b5020e0b142d4cc1717da116c23483910a8e1a7434785a90016001c4208551121647948ed88b91d5a37747218bdf04cd22e611d8239000e120445c8da100ce01a44f348b98476001c45c8dc31b4a2f7c0338a20982f116c23483910a8e1a7434785a9047608dc6e58f0b1c5a3a542c8837517e521062a3869d0d1e16a40058007182e3c2c7168e950b22210260bc45b08d20e4411d800b000e2fb42a8890b23ca4aec8ed82631b8638846d28bdf0902) (q (ReplayFast.packedGroup 6 0x8f429886e5023a31dc05082c2864b05941fb83c903220c921fbc9c5046a2f5c11b842f084e04542f38ce0879308dc0b28b5d046a2f5c231869707fa10146648659159d0c9611c8acd0476289c115845305f21b5468f42f994f6171c21042518e761d4c56786330fcd064611d8a2705f20bf462686d11a75059608b823b046a08ac11b846b02ca06941fb89b11402064433a86810cf2170c2de85c70b9230046018be9181a094417a8115064a0f2412782f905fa2e643698c0a879308d41d186d517310c9634e8469046a26244be88030eca137439d875307910bd634e868f08d2116c3bc826b97be1372128c235136208dc20e8423178e179c08a4191846a05940d2823b140226c41fb846b045608dc1288b9900c60be41d182f5022a0c9460588230a62064420e8bc70bce30342cb83a305f2018c11a823708c611b405080ab0916065c1618879047a22a4135419187460642192c23b046a280411586a108da1574380855f17ee041c5d885270fe2107c6c8832485eb11ac1d1823b046a069450083f704562074211819084a308d40b281a5047628044d8846b022e08ac11b84630d2e0bd4128844707320e9c1cf8bc7181a2ef43688c0b0a62179c08a84030eca1df460186551006261c49586f50cb31d5428e4403846a08dc0d289b10bce045411d8a010a620fdc34e822b0806246c37a8c0f0fa21cec7a387e712f225ec418892b0ffe16ca2f3c69d0d1e116c3bd8bdf123509460b281a5046a26c408b823704a2107c20e842317622f1c08a82690abe302c2f18c0f0b26179c1c5c68f08d2116c264838b0e6a1f4a2f3c8090dc23ce22c9c68f08b6164a2f1c4630d2e16660be851c8b27145c268872d0fa5157e350846d0e061572128c165034a0bd411d82351402045c115823708c61a8434b846d04a20bc417e8bb11816157436986ef0e0a1c0c5f48bf7022a2d3c297865908e2201437a885084a305940d282f5047608d450083f708d608ac5488a9908422fa412886d518190f263f38c0e84a305940d2823508d608ec500822b05ea0fdc5488a9908422fa43698c0b04a22404127897d12ca118c34b83c90a3a1cec3d243c982ca0fdc0d28117046a08dc37a8c0f02ee1f9c3a086e50e762ef4245855f06260f22210c065032d0bd611a88231042302c3688c0c85a31d543a981708323018c17c8bc9032d059611b816516fa08dc34b846308e2147439389a90faa05f6347845b0a562f7a0b2c235046e2c5c210823b13de11ac35087d707f205f45bd83a70b9206443e8816505ea0bc417e8b3b16822de4381899082cb1f5c3e885c9074e207c11b823b13de08d458b868f0456116c127825112ca25340b287a30eca145c37787b5254a2de4380870316e62d0406d82d0832308dc11a81170d1e116c79c81910992045411a8237162e197440f823b13de08ac2c98b7905fa14c4127828512ca1f8c3d24593846a08dc58b865d103e08ec4f7822b0d4211b42ae86ef100a260c4c389891162093c3d282f10fc62d0449587050a4e2dca0c8c81f046e08ec4f78117046a08ac35087650f4625644b292d7049e0bd417882fd16762d045bc89910e061bbc400811482fb1f5c235817d0fa2045c79c8237047627bc11a8b1703222de437186e50b262cec0ca8db300ca018c5b486d51661065611d86a10d2e08e40ca85990daa49e404445998476118c23682390122022c14f8718832b011c70b82031c8d064611b823b13de08e436886cf166205fe04880631b6505f63eb869d0d1e11a422d817d0992137439387d282fb1f5c11a8237162e11ac08b87750ef62d340bd87d31c8d045e347823708b61ecc0be84c909a21af40c887750ef61de408b817f032a06944d486aa832b08d44d886aa82ff08d434b84630f6611c45eb8d3f1a6633840c28e390fb21e9c71f41178f661a3c22d84c90eca134434b846308e208d411582390bc617b42f3873d0f0e156440f8117034e1f6c0bf8bd50b7a1cfc3f78598822f207c11a823b045608dc58589ed16862d6c0bd8399084e16f42cc8e39123a4a343f084d904a21c6c08b81948e7b08d411b87b8832305f434b84630f6611c411a823703221cf43dcc1b303561ee458e473d8f661a3c22d84c90eca134411d82370fbe1cf43ed81a713da14c42938b5f0e022d5a39ec73d0f0d1fa611d823513f20bf45ec47df846a08dc5ed81a716c1156611a82370ab11f6e11d823513f214c42938bd90e022f4a3c3c235046e08e452181a714ad1cf62f385e306ef08ac22841918f661a3c22d817d09921d94268869708c611c411a823703220f141e083c30e7a0ddc5bd81a518190dde2358765047608ac11b8821074e17243d1895912c225944648831049e1f6c22887df034a196c32b820713de2dcc5bb837705e21c2c3c38b3c8fbf1bbc11d8235140216cc1788c0b0e062ec23edc6ef047608d43da81a5140216cc2938c0b0e022fda3dac6ef047608dc4f785b30a4e2de43808b728e7b1a5c23187b308e208d411b86f513522df43ed87df0a563cca37ac1a50c66303a235c235046e08e453181a51495114641083a70b92203a0c8c6ef047608d4115823704722f5c5138d3f16ba2b3469e881f0c660e9c2e487a312c2258c41885b31a761c04695865b0a4e24aa0bec69708c61ecc238823b046a08dc3508239022a207423587b517ae) (ReplayFast.packedGroup 6 0x1b4c5c6411981761e1c02c87df0b9208ac11a823700ae2c2c31480fd01b60454327892b1296258c1d3823b13f22f643d286ad0b81036e05d878700b21f7c11a823700ae2c2c314868f0456116c06d81190a2e1d94228411981fa02ec3c380590fbe172411a823700ae2c2c314822b01b61a14267823b13f2069c5e981950abe2ea417880dd02f604620cac23500ae1bbc07e80bb0f0e01643ef85c9046e2c2c314822b01b624ac4a58194834f1bbc07e80bb0f0e01643ef85c9046a08dc02b8b0b0c5208ac06d892b129603040cacbd90fd2128a0c2c4d9032d05fe28b878302f31dfc35540db80ae08d405d864d17a603043258bd5135a1a3c231869708b6036c28b84d10efe14ac28e87d281b7015c11a8bd9017608dc5858629047627e44d681170dde05f42d985591296250c105879d02ee1b8c06d8bd081831a8423687010ab9016607e823500ae26b405d823702f2030402c864b0c9e2f5417a811481fb08d402b89ad046e118c34b881d103e04542cc8bdc818308d402b8237135a02ec3c381170b7a171c5ea8bcf05ea04540bd86cf0fd208d45ec89ad05ea05e411d89f90d1e118c350869708da116c11c86d5171a018c1d1811d10c2212418c894b05020a0c251825d047a1bbc37986f117522f4c176848501fa144c1558b4f098e0b0c6d980c1011105ee11a823b13f208dc58586a10d2e028405684e117a105e611a823b13f214c42978bd90d9e2f3a02cc0bb046a08dc02b8b0b0c5208ec4fc8787045624ac391868512f64a9c26c805917b21b443678b8d179e0e8c2104059817608d411b8057161618a43c3811708c61a8434b80590e7614742ac81770dc62f44543833c81b708d411b8b0b080a036c05081ea81b71a8434b84e080b308d411b8b0b08c61a5c11c8bbf17ba0b4428e405780b21a5c2318057169e11c202bc23b046e02ec0d389ed01b62d7c29882fd046a016408a881d00ae19443c38117045615643e886271e721b943718b3716aa05e43ef83a70b920a1449587e512c61e920bcc23b046e27b40ca8db300ca018c5a986d5165105963c4880481b708d411b8059022a207402b823b0176069c4f689a70ca21e1c08b86a108da08e42ae86ef02fa20142ac87d11306261c4c486271e7222c406d87df0da21b3c0bf8b2881b708ec11b89ed04560e9c2e487a512561f94293824f16ae0bc43828b3e80b3015c11d82370176069c4f689a70ca2045c34e8469046a08ac350846d00b22d7c2ae855f0dfe1c040be8b3f16ae041c0e3855905e203642938e091c2e207c404882b1c26137470787df0f321e6c5584059846e02ec0d389a70f0e045c34e868f08d2116c06d80590fbe179c5a1817b1c8e202413540598dde08ec11b81a713da14c417e88230ca21e1c11585c900b208dc4d3862702fa2d8a06dc0bb034e08dc06d8b3f00ae08ec4f686510f0e1a3c231869708b6145c0b287650fbe17240bc862716c6147439d81c70f421e0c3c2895916b62d0c5338185172d036e02b80bb0ca2069c3c3868f046e118c34b846d08b6036c28b876502ca1f7c2e481790c4e2d8c28e873b038e1e843c18c190f0a25645ad80d11686299c0c2821882f302ec3c3823b046e069c4f685310ca20dda0b2c68f08b6145c11d8237034e27b429882fd1046269c32887870456118c34b85e705ea2d0c5ad817b073238e42de87a70a3a38fc4ba855881b708ec11b81a713da14c441189a70ca21e1c11586ef0e121c2c5ab80db038e05943ef85e705ea2d0c5ad817b0b7a05e20b2c5c902c9071e11b89a708c61a5c313862516c62d640c8c6eb0a39059611d823713da14c417e882304560166495894b0945015e11d82370176069c4f689a7035a06c43c38117046a11242178209040a10ac2138115167e2d0c2af85e716be1f7c29884b500ae018c02c926b1652228c2f1826904c2164c7588809071502ee11a823702ca2f5c05d8d3b032210bc21581150abe32520c8c23702ca2d7411a8bd7138a1a8423680bb1a7615740be8acf080a18cc3778239159a064469e85c9074e094411d8a27022e08ac0e381150cba20144c389891256093c29382f11a561c1464a41c78d4211b42ae823b144e08d45eb822b0abe1c0464a8d2b05e2196c293828482fb118c34b84711056147205dc23902ca2b340c88d3d0b920e9c12889c5046e2d7411d8a27046a2f5c11584630d2e0bf429880bb159e11c428e872702fa07841fe840103be332463b859700aa018c62691ff038d05f64e2823517ae08dc217817d02290786103853105fa0a1422981e1109229ec2e282030325081e17e820681770bf42e483a7080a02ec103c20d040e114c53d819281771014319853105fa17241d38285040a02ea0c8c25102ca271411c8acd046e2d7411d8a27046a2f5c08b869d08d208ac2318697079206441d18399073e31346708cc90da2179c69d81150a62197417c851d09ba1b5456787651a3e18cc2e383f485f308e4566823716ba08d45eb822b0e761d5c3aa8d31159e18bc2e18a9284a305944e2823517ae045c11b84630d421a5c2368823103a207c6cc8d3b022a2b3c2ae86ff0f0106460b283f70792064411c8acd046e2d7411d8a27046a2f5c08b822b08c61a5c23684530ad22a444248a7b05f21e7418c8d1f064a3134031871d1a62094428e8acf0d9e18cc0bb82831a76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4c31e869a8ea30dbc262865f0c6e186a3a0c503099d1cfe062888701991cf61d987238ba23f5a0eec1dd03751c7620382808e3304ec384c58f0086498207ec04301f91c1e14982748e030e1413a440f881e101c15546ff8fb21f0237ad22b0a991bce21c807283f300ac0fc82bf01891bc622c8467051e2a92375c4d70d351b96220878c8dc310c40e644cf89a6133a368c36f1422249a342c1cd06fe1a12364c8090f991a3602482788d0b0a4413c46838cca088a340c43f045119e618181308cef167425482f08ceb0b84577464b829a192a32cc5eb0979195617082768c9f04ec5c4464d828a192e1c2832c8c5314141b7833b0989189e02085e280eb475403a84828c430534196461f8afe175c0b646058c6a18f426345f186720db44f145e786722b422f1c09f1249171630185b08b870ce44e845c1805605ca2dec48300ea15422ccc3e904d5165e30788f906c20dba2c9c3a307ae2db41cc456f809612b424e455f8bd6027c904455987ce2112297c147062d149e1f687d489fb0c7c06991d087af0afc1eb44d9878a17b41e544cf89aa119225dc60f11f2135449044b59fae3f64251c5d1092d122e0b6910902e91226282831888d70ae416b82a888a70d9c2a7423380662ada0aac23302a9114604e8ba0889b013c59144498082231a223c04312fd10be49a8318885b027c57c4427827e23aa0fdc02b03f5108e04e84ba8843015c30243c7880a0f1a20ec14912e502d600f80b488072b745384401804a122205dc6b70175024635b809087f318cc5df43f7809a26521fac73715350f260158ac685d72b6c17543a78d6e1a321d1c72d0be10e66396890287270b84574438b808a098a1bbc3e715950d7e35f84fc867b08e440d41778c6605da0efc43703bd0c963638afc86331ae45d342f9888622d217ac44317290bc63638aae85a3173c4444283829a2862140c737126109ae39b839284d3191c2264261882e094631f8470849f11d4959422b89e20b2c445420d88b2119c1c4420b879e2102103c6210d0e187a102c595090107ae0e0889e83c31cac3af41df8f92198c26841c78ade4b9c43a415585fa14c40aa41ab813e17ac57941a78b1e21720cfc6c50d5506563e987d10e5a29e20c8c23b046e28340568b3a830b08ec11a8bf7145e0364655417f8076291a0bec6bd037d05ee39785a70a490596285836e8233051419841178ff21dca08ac72b069a2a3a07ec13924d5036e14f808881830a7c12b4057846a08dc0eb80571ca102ee3d386d681231e9c36c40598b1a2aaa02bc23b046a08dc08b80bb00ae06cc0d589e900b22c6417e85310122030437780db022a108c0b240db81821bbc04882370176015c0d9823b046a06ac4f48059163214c4411899f0456118c34b80db0d6a16cc4a5892b0c4e189458e81911625030611a82370176015c0d981ab133e1a3c22d80fd018214ac28b40c181fa1cec0608091046e02ec02b81b3047608d40d589e900b22c6429882fd104608e451d81170456118c34b8115169e108c2388b1d0c4e0fe43f3897b12fa1aec35c892b049e3ac478785bd0b8e0e8c1cc819e81fb030404882370176015c0d9823b046a06ac4f48059163214c417e8823047228ec08b869d08d2118c34b851d01fa2c7408a862707f2108c08c85c90d6e137458d40c1812208dc05d8057036608ec11a81ab13d2016458c853105fa208c4cf82391476045c34e846908c61a5c060851d163a189c1fc80fd022a108c08c85bd0b922c5458d84dd0eee1aaa08cc235047208dc51d869d04561c6c14292d707320e9c4018b0916361d9448d40fd8d2e118c28e859281b708dc11a899f047228ec2de85c9162a0bd458d40c1812208dc05d8057036608ec11a81ab13d2016458c853105fa208c4cf82391476045c115873b01822c7431383f90fce25ec49585c30b7a17245898b1516361d5c17a8b07022a0e7c34140c18176015c0d981ab046e08d434b846308e21c9c4cf86aa812302ec02b81b3046e08d40d5899f0d1e116c325864f162a04540bf82370176015c0d581b3046a1934588864f022a267c23186970e0e02441fc83f3163a2c1c3a8851c8123015c05d81b3035608d411b864f022a1934588870b160a107c37782391476267c3258b1505ea2c6c1d3823b13d2016458c853105fa08ac95240598176015c0d581b3046a08dc350846d0aba0164327864d022a1c0458840598176015c0d981ab0182016411a8237133e1a84236855d02fa2c741fc8627103e08ec4f482391476045c34e8469045624ac342897b09b21f9c39d80db161a019407e8b1b0da213740488db310121f4207ec235047208dc51d83a7032d036e0608235046e08ec4f4823914761b3c3698b1b16020e9c0318196818308d411c82371476171c2e48b0d0d9e2c6a02cc057046a02ec0d981ab046e267c350846d0aba05f458e83f9103e1bbc11d89e9047228ec08b822b0cee149c2978b11161a030438286cf022a2c1458d842305e20e9c1af40578176045c11d8235045608dc23186a10d2e11b43c38057135a2c2c4fc80fd00b21f7c1d380db0cee14c4293852f17b22f4c5e7855d01821c1436486ef022a2ea42ac842d05e210141af40db81761e1c02c87df0b920e9c07e8235046e015c5858629047627e411580db022a193c34284d9023210840c28bcf00c6) (ReplayFast.packedGroup 6 0x5041b48a5b0f6a06d40d887e894b70da4021858f028220dc5798a5b15b92da6199818f02e52d8e2f18958955305045544b6188ee2bd2346c6bb052a1a32583c591028201045848b07118228545b081b52576242c8ea4b618282010446681af160d2d7e025831694a711d45294b5d9fae1a440ff4b5b804e47a24d3c041134d08c61fb82df04622b5a5acc7a707312d5e1ac8b55853e057a0aec50702b925ce027897296a700f47f24b51828a418a5a6c4eb085928c602291e523b611fc518838a967f43440a4915e94b749f40d9818c921f010c59f47b58086163c3da91d48f2f1d843ad83330f2e0c6c52d8770862b05148af42e98b1a0ba42a6890b1226476c40b831513a1065e487819696871dc425087970db91bd61b4831b063e0c56199831504b209f491a42e98b1a1bd48e74231870e0ba413d4187845a08c40c347bf903a207c3df4b418bd213ac384430f8dba0c3c2ae4b3f813e0d9c4804ac18b1a2b0259ec0190a552cee392922e90df21bc3e149418d76250259bc5650faf482c4b6831d0fae1f020cfc725033d16a61b685a896631cc4594c6b7245d2c8e2f691a88a4f149c5444b2191462a7a584c041161249aa3dec7f90f792c462c88b10963b17ac8fa4b1b8406109a58cc2cb06ea16444658b17931a045a58ac30d02612c4e334849292871c943d3894296230dd44ba4b0d8e561aaa4bcc97905551e8e3d187c2961724a48e74a3184fa28c2584c5910fea491446681b10aa12c1e2c8836d106e2bcc93e920b031a06cc50a4b05807a026c580c83d24492bf68ed922495f31fd41584ae986d648924bac5e9022e25d42a84ae58516095a570c20303792b760208369176d250e36189428b374a342cd4adb8d8600649624ad18bd2279e04e89e6959f17ac8a34acd91460992565c66909a12b1e30a8ae0956f0da41b69148933f051c4cf4ab1828e050c86c4aaf828e423a555c14721252a3e04d803b04062a3c41b4aa98bda0f144bdc09b0076080c4bd88369297252c3c54aa58f4e02ec36e830f11b92a760a2906e953705148354a99828a45aa549c98f13a12a460ff8170951f49f40c641fd881e07f4302817090ff0aec43f4a818d261a2c29d861b098529e604c8f9a85132924144498985c2100a10cc72514f10586955821902c2262253dc5df098d29e63d3875e94cf0af44784a63828a050c85d4a5d857a096a52bc7a70f15292e2f784bc885f0a7c2568aad085d290e3d3825b04c31d7c130875c9477129c2ae4a39839a21041f082a6945f0064961428996422a041448aa904f2096417f8439175e0732513c50f063125064a0828b04b22e0c12b4a2586ea0992511cbaf00e5250e3c8878b1286071250cc4370a2d28260198b908faf1f5c5044a0d94461d7a504c3330ec128060208369144927be36192c493db0abc1f849e3a082052483449d384721a5c231823708d21a742bf8a3893670ef418f49ada4d60ac24d3c3691121072e15e8979170106a60e581a8933f050c86b454b88ca155c2ba854a933320f454f450d8a1a13fc232484990920c7a4acc5eb122623fc41a8581038a138c8fa42b1808225620bbc2b102ed265630a84c68d0b0b4c34246fb8fee1bea4c3c23908c608dc2348a388a4f2d4430a852692ff025c7c9468585ba1a120a7c533029d25f608f80c68bfb1d0430485fd099d1f7e01d87de92f71dac0de41cb802a2bdc173850f039604224bcc2a9077a26ca4bad24512a91d061b78741098d25ce2838c13167125661b4895892cb00ec5c8496386d248924b0c36f098213124acc13501ab228c46080d4835300542878af703520b9c084843517952536069826692971e444a1c43d15f513062608a0b15ca0c9249ac36d022d168625485a1093924c60a290608cb3027c32c492b813e13b43f389d2924f202450448af828e22ba48bc4ed122d24961f182ac9243080c7f8491d828e41da481c14321591fa63f4831e9203163c41a48eb8286394a08ec20301da03a4163811c91931544463c18d03660c7a454c147115111f623e8834916b051c82748b1877a2bda40cc203103122be0a290669153050c81f48898cde0892443c8090fa921e604a8fea90eb1fbc3ca487395ee0b9c285899890c3228c460813509f9214604a926a909b051c0a29150909306f43fd88c0908f183c1b747898f120dba422c59506da111a418c2c509c602fa40dc36923a120662ca818c901f483c0734805858a098a401c61506dd20062b8854a8fe300fc04d926a86530ca489b47ef8fee1bf203ac36900e91fa645788ba80eb063493e92bb11d2242c03a47e7807e1f7a3f2c14520d91f8e08f80c484a70a6c1a782528fc3497c2a647df813600323edc00d0f091f261bf827a8f0b23b448980748cfb163c33e87848f73233c08447b592160f2c95d81af03191e961b68a5c829f004409587a5029e031a3d2c015002204ac29a808a8f47205c4b8479980861e623d0c3e90555114e2f5809f08a51e7634386930a251e2600a87888ac315843e94789823e1e2433281028f1300543c4479b8b1e010c24147998b1e497c3274789823e48040818787887e08923c2c58f10e51e0e170827a8f031634241477f8d0e1a442d5477d85720aaa3bdc1cd153a1a742d547798cc229d23bbc58106491dd60f6816e899f133c23284f709891d5629984d68ea7)) (q (ReplayFast.packedGroup 6 0x144a02ecda71da200e411d823514521a7434785b100ba228c46089550146018c08c8c471d1a0db47564119847608d4514846908b60e4408c40638072028c11d8235145211a422d83910f66018c08cc73507d20462031c23b046a28a4234845b072200e4068823700c60ef41568af7058a099c7468ead1d4a04e42ca877306362f145a587ff07e60694065406388d2116c1c8806314263b2a031c039047608e42ca8a1514422af4746806304c9028e11d82351452390c71080a323a20b1427a82ad151238941de8e1b027a473a051c23b046a28a4234845b072227dc4f28a4d0e6a0fa423f8e1b00ae0cc46208e350bbe00545da926080bb08ec11a8a2908d2116c1c88da7007249bc22689f7090612042718103002a01744f280678e6a01961f4833080bb00e4234823b046a08dc2368239174618c402e806500ce298453f8181054649ac2b180070146068c62a8dba93ef11a422d8391148211fc4f28595188a3ab24f2ce431c420dac712447f87d20a02226d26f047608d4514846908b60e4411b847f1482113424f89f7026e310409e83e91c4911fe01c823b0472288455e806509011136937823b046a28a4234845b072200e434782371482127c4fb89e508fe138c081844d000e49ac63085951c5129065f68c4b1c6927de70d85951cd1279601c823b046a08dc11c89f713ca290452a805d034649aa4fbc039047608d411b805f00ca49ac4f581a313ed31a623b8b2c8a271a3c11d82350d42040c289810098cf163c48b4c658d623aa2631ca2d1ce5318611d8237003e00846ee85631d0908868e88045044120f6022883d0715317e2718b1c98bb13bc58e451385ce144a5f7c6b5248d037635b929081b3036406e8bee98b71aec9174c59803e369a62bc73308f247fa62ac235046e0752629d28501d526ce0a08af324d6177c46089b300ad314604b87a0989f39442f58ed6925324a418e4c4d8d1e08d411b8697003211e430b81d49897163c2ca8f2a8b6b01442da4c4985161aec13a45b58d8e16d2623c36906ea3b2a421c68f0d2e116c4218056988b0da47654843979e1862071c23b046e038a0c2c23b046a210c0c2458b8116162c0444c438d1e08d411b869703aa074c1f6861692f704dc4bd4c41826e04f409f8e25050238d2364c72d0d912e5609d8b94987f11dc8f449a78272269a61ed24511fa005409a886790ce15425d8c731065924ee395893a83c30d2c0f0471d8e6e053421a8bb08adf0e1438e856e9877198c1fa47018d8a1c0261cc6c5070a30d261bc3fb0a3a17e431f8704986b09e4180827a98670fec5ba8c1d08e119ee28b867b0cd20fd22ebc5d10bae156a326c7310c9930c6145815e985f401480384eb2005092e1258760985b172c31f846487a70f4c46b4b23985a433459191a4985b30b48d685ef219d30b62f585e921a530a61808088984f009c55d4c258e521d82611c431072102e620a80b918461a4c0ff4c23817217525d3c90901cd06e62f581b8852f0adc14b8256959b00f43238acc90a31cac1a58ba68c8f00f442844198c8e106428e4c1f86420534382816903b130762ba869a8e470eb439146e187521b823d0c13f24d51bce1d487a10de613d249cc8ad0ff224e260cc37d06820cb2607c5790d361ca42ad82190cbe220c2d84c0d82da05cc32081fe835306a400d4c0b8e560cba600c6350cc611925f4c2d9051e09d2570c09b026e2b8216bc2e505ad2f765ee8bdf97be17ac2f6918497bf463c2f7917a97bb432c86085e9217d2bb63608aed0e1d2f6e5ec90a9214617a48504bd99f5e17bc2f6910a97af307428d4bd587b64b52567cacf229642c42f7913e959f2b3c2f685e9215d2b3e56790b48e0b1cdc0a685288da3181436845378a6e1c14182496d8696095249cc7c312da24e25e4cbc9040d2f4e0128aba97a31cc41c286c50f292f3e1408c1f04d509b613681d2979716bc2d685cd09352f2630d863709892f1e18480b905852efe35a8714977b05240e98bb188760cc2444c10111120412310c7370c410a9e1f382a697570adc16982a897530054007872b06960cb45d3c3cd065d1a6e394852881e7031c29c80f30d352e8635284c70a52149431e86d18b961b42441c8830ebd09a6134817497330ea41d7875c8cb320d47e6865892a3129c4a886d6972f19940ec4b958bda25ea5c6c2c515052e2604a8b008bb70bfc2ed444f91c6113a552c29f1755149e293880295031b0c0df4a6d8c8a13824a2c6b912e5245e47689130b791a1635b8aa48cb71b14342454b8e66152a107c65b041d14d629a8a809047027448b46f18d761bc20aac82302a921fe04e8a6c889b1ccc226481f88ee25123c1c477248d0a26024828889771ccc25d41fb828e07ea1e3c81f078d1d06017887e8c971b043c145a18d721682129c02f04a515be397864a8803011c20042fb8d7215ba175c2fb05d5176e0ed843f05d9133e267860b0e81128e2ed84a2970712a42394b8187660d6a5bec5df03b5133e3a085ff099d2da60c58b6906352dee23b801a96f3013400d86a711091f6e021858f0fb52dde23a91f296e70b843608276910b21941fb8079046210c44424a3f88ee2e3a3e4c47725890b5e16b81cc84631b1402682df147e1f241184b6d88ea2cb252dc4ad0db91fa6020883d06d2253456e47b58a8226420d8c0430b1e) (q (ReplayFast.packedGroup 6 0x17f2236c0070b2d11a6003859288cb001c314433b800e0cea105c00704151076003841c88c7001c5b8445b800e2e6a201c00710810f3600383cc87d7001c5b74361800e0d821ecc00715ad0f2e0038a8a8743001c599423b800e2ce211cc007080501ce0038072846f001c2f94235800e155a0f1c00707b107360038472834b001c0f1412f800e1192071c0070399036e4668ac311950366212873507d60d7446a87d4817b02f45e140d3813a13b401f88f3064d02be2c68422815b04bc2ea888e81571b14948406b84fa01aa054d26b11822852045c4eb148901760a18a5280af1cdc2bc81a4800f1a5c3508007150e2fac6e340079c5208ec11b800700ae2654728805d1bf2022c6e384c7018e13142ef801d0155022e02b8a7b1c52001c02b89951ca201746fc820308d208d422d808b1d6a02b4011801f1ce6369c5248e9107120da40548bc0815b01746fc800700ae26547288e29098a02ae27180ae811701740038057132a038c04583bd028a28b405688d680bb015c06d80071c52304c26284c711f23b4427185df0e123b7202bc05d000e0fa402b80ab00ba001c34786970c32166451680ad869a27f2055ca4d00bb001c0568007015601746fc82af0742371c7148eb502721a3c11d82350d42394410180d313f621646d3823900ae2fc41528c4f175a3b7406c814714a6145211cceb51ca238a400380ab00ba37e411d8203046a034c4fd83a11b8e08dc58780a712ca23fc157813910b2369c76b80990d1e1a5c2ef86190972051c2768a531da1034e76b83a11b8e133477140ab8742371c05580071c5201741f88df904063942056c143015902ce2c788f4815f25ec06980be815b08d411b849f188502ae056823b046a08dc0578b0f015627ea057c23b046a08dc05980af13d1030601480c0832317bc4bd40b18b1e0dca03dc6b70f29001e05880070d1e1a5c5268beb1b8e038c0c884c7098a177c30d84e3149a394404b80e31c5204dc11d8235011628a46098ed100f623d42c08283145a15e44fe41919ca2025c71481371dee1a3c11d82350d2e3b5c30e85ef00ae022c5148e910082003421488ff110212fc25e81bb09c602cc08382a5032106162c88372815b08ec11a8237174a2c0c05689f081c7008c63140db9c5204ec09b8edd01b63942058c3bd000e28b41d0846308da0b0c155407b9c5201040218e9480c700ec1018a06800f018c7148469047608dc22d8eb5027201ec76b818507123a441b4800701c60ef456e801d018e371c0548a1d014e2d1a054c23b046e02c405489ea81c71a3c11a82370d2e015c43b81d2800f08d411b8007013207540718dc6830b3bdc03d8ed700c6313475a8e2902721a3c11d82350d4228a46fc8185058a0b8428c8ee909de08e476883cb02963b742f48708879708ec11a8a291bf20b8477482c51c5231542ef8233184e369a11cc23b046a28a46fc84ef013a08dc3638051038a16040858edd0296169c62a81d31de6177c1de8938830b01ec76b823b046a28a46fc809d1dee018c6268eb51c5204e434784690d2e116c0c286c700a229c41ae838d0472310c30b8edd00ae17a41de8c3d154508e6714803b013a052c2d38c55003607142ef801d03a3138c52341859c5208ec11a8a291bf200ec03d8ed7013a3bdc0318c4d1d6a04e434782370d42145476884ed030a3b740a58c550bbe12fc47f800d003a031c55d8c591b8d061634786970a8e17a430b818480f73ad4714813900c611a411d8235046e118c236845b0472131c26286110bbe001c2718edd107237e401d807b058a0ab41de81d109a23a442d6877b1da2163c1b983cb003a18c45d180c7014e371a2d6c2ad077a01445388b7b06ba00745db44d19c52037c1658ed10a0a3ba203dce291d6a04e426385df098a138c03186111dba20e46fc803b08da116c3b0850509a23a44176836900f60ab2268c4c500c638a475a81391dee131c30885df1dba1d842828ee908b61a3c26884770d3a11a402888430736274c295838d0b5a3bcc2c887f91a15113e2278428908713140318e291d6a04e426386110bbe1d84363805108ee0d741b682791de614ac14589fc8ec338a476e84e30ec120e67148c130ec1018e714868f047608d4231869708b60fbc02b85df0c3a131415684e3058a3ad47288ef702720f1455c8df91452304c748836900c647723b0c7091da1162e17082a88a2700fc935444d869a16620d2c34d0ec1068e1658a0e8233138c1b840db8296184462a408b9ca237e44bd8e2880c701140208e2c80bb022c031805d0232036c35587351d69017602e80470116018c0d1411980ba011c045851300c61a743478733128e046435b80110b622bc206dc05d008e022c03180db03471a940138119847608e42c540db8116018c961831300ba011c34e823b0d2e08e42bf802701b6261a045c23900ba08ec02384ad004e022a02ec23b046a28a46d3805d08ea013c609810302020b1435c92c317c211d408c84e303463b5c5968369006e099c45188a111fa482c7798a15077a015c2ef8007097d068e23a8b2d1d6a29341f4884282331ae423a81191d1a29341f492911085046674c8e21006a11d435c823b046e04647378563165a370c756894701320db474e8591003e26ca08cc4750d724b0c63240a3813220e202ec063165a0172031c477002e) (ReplayFast.packedGroup 6 0xf761ee8bbc90ff00f443f4a3b82820c6a3b6c1430ed9112e2258a3a944b01045124171828e05c2571c02b15c50cae0a4832a94471c945114bb7828a2952148c14905211bce1ac86f2976b051460c4aed85a62bb25cdc6bb17d10a5e0148296851300a41444aeb8d822e6a1e5c3ab0795278628789e0958705145614a4d8e5e293251dc63714752a3635d8aea85d70bac546411d80820472463c13d118d1bd609c86f485d305041744849827a212256ec13915b92c563d387250eb6104c10c46698f2219a43c640858a86021458a4baf809600a45bd4bada0361abc7f84ba9a2622e9635790de9747454c35790e897430db489b422582860dbc3328683119e089417182ac8cd71e543c6877f15ae19ac2e7812e9737005432582e10b1609dc47083cb05592e1e357901a97070054008912d0b2e43d25b8c05b01cd2dbe00a80110b2d2da626680990bd24822351c3030d460bb25a5c6670cd21c525a3c36b06da417a1c5c04507152d0622d83b102e50fe68af858f22cd0e961fc8633074923361b5837511992ce6849836b20cd28662ef91f08e371abc8db4235846a23922cdc59b0e35277e3589198931719a450c479786da04e43cb411b93be046c4c54b358c6e197c0974abf8d86169c24b4a778c0e04ba03dc73700f5274e32f85b10d221872314c47f0c5216624c3c3e71506261c155473d827e17ac4f3437f870e0dfc07145c18e7a156a1a1c027157d07261a1834701c505c61a68c0b13a615e40a881710b82072431d8a7690730b2c41c47a38f4628520c2c13b03092cce361847717c52cae0278464961f1cbc292449586b212524f0c04f13c10cae1f3832a9607011c08f888893d7117c15f89ea95e300e400f926a95c707b40624ad395a604f409c904295a741ac09b90b8950b0dac13248938b2a0dd4115478782061e1c082481d8b1a49822a2c0211125059e23c816707da2a2400d81db01f210fc569444b8d121a44542442b903a112a0b0c42b02c10c462a283110d6a157256bc68b0d3216aa565c13b16810816021820495931e443c68437159509ee61a827b175e23e2561c34507a51db60f6876c8393154c0e48170884b0e142124abd8d4a1d7a27dc4fb098908b633780ff0d0106e6117822d037114e607984c481ef14e407b454d8b1a1532551c58105f5286e1a68bb88e8f05042c68a6f09061f843a38a1a952f0d2419783cd06592a462ef8822951710c421d81d2950f23e421f81d294ff05140034a7b88ea01449104a7186b215e4394875f0bba05ca530c3750ef5108e266842294af027457148b386da04f42c888b323a9288639a8a2094ab1cc460c80490c9a1b141c28c39066223e413d4a4d8022003c524c6c30b4e2906292855b038a28f43308635172604ba2f9c4070be528ee3308533025d28e62ec84dc94671ae436e8a3b0db10c06180846708b20f62516c13b0dcd252e09c927d24162da2342c7a70e4a1adc4a584850d0928a63198a5e94471adc52b465d8d7a1972193c4ed064d28861f48323865e0c8c198452d8d9a14b450a459f8e5e14a42ad85f70b3e04ba50ec09b0406163c21346978cde0dc207bc0f70cf10c8e1d482ad05562d94039432186420c8c4914273805e1d0412c825b060e038a138c27104e61a5a509c6c71591280e0178a02941f2cac16b82a8940f14dc36f49fd83aa2a5c0ec49fb8e22132406741679466184c1f6816703b127ae15582a907c20f544f549f787da2bda4f8c615166903ce00780f293d70b4c07149e98bf62462208c41102dd1cf639e816e81e707b407941a5838a28f40d249e58b822a424e9c7290af2156a4d9c3f50cb61c124c4c6cd0b2a23a44a9893492ef04ec4bb498782920cbc34f807292cb1cd421286290ab114c61818b868887110c298465d90121c3a268c04909a1058632e80e50dee0582151c3b705450bc634c85cf05e2146a4b0c3ef08660aa20bfc4ef013a05fa264c4410991212e2e6812e879710c41e5461f881a038a009c4790032004c30f81748b6711e423b86630c2d046e2d9884b0235001e003893a92831024499c3e301c519c639485790ad916ee2dd84a48bbb0eec2ee8fd68a6319c4112407780ee3f6205ec53f0179032601280c9082a031a08dc5310235169639785a50a4923e6203843301c51a5e21c8696832b200c544861507da0652479c3750b2a062a46bc13f06e521e604b88788f4b1e9450a48d589e20b2c62948cda0c61634833488f8d6240da443c5e901bd21de2d1812e90a310240ec484f82820c7217ec01f0c8d079e40b895882ef05dc0f3411b85fa046a421c613084a307c42747df826e1f7a420c66103110c963638325147a19840974839807a232c10189328ef701043bd4825808204e41b4877b84ce49fc0c6429187ce0cc2136c3d504d90a36146829101c51de639688868ec31abc86147098ab61de4292408d895a012c04646f3805e0f32370c45f07623032368c6af213d1a860a0809d09da042a1c5d2550715001e00388508d3b001c5d44697800e288a16bc00705ad1a3e0038c2c8cb7001c3684631800e2e82314c0070de517f60038c008be7001c37045d5800e2f5a2d6c0071705133e00384ce8b2f001c4a04593800e26222abc0071471152e00388248983001c260450d800e2582268c0070cb512e6003854a893f001c2864473800e)))) (q (q (ReplayFast.packedGroup 6 0x39e36890c280c704ec1e083c3098200840068a2d00c6244c907822f120a039c3178111022610ac14288211829130660c90fe8947130410184a2898342b4864909f1662008456e90b6894725ec570805b1809109e7b58f850406109c2c88f8316621e3c7b9835d078a2122213c427180e1edc60441798a0a1afc23b836f098a17fc25184e10a7a14ec06784c102f2125a30dc6af2091128e5f983630d7e14142678a6509461dd22d6d0c70d5a430a29ac33b0a8e05bc28286bf092e14d41b784c50c6e1382264c331080e0cb2260c16f0a0a1afc38880cf1882132219dc4c10675130e3018bbc867741dc19d84c18a0a131428286bf0982125c1b786030b5913060b785050d7e169c2d1859d06de2cd429e89fa867714141b785050f960cec0258f7b098244bc0b7918f1656406430d85df0996461c1b186bf08ee130c100880f22a204e437f83bd0556074c15781ed10b23efa407c60b0c6e05bc1b1850508ee1bb454183e70992074c06781ed0a7a138237fc13906d20c7c45d88bd23b625ac3e186ff0fee462c38a852b058a232c8c644c38a0a0cec0258f7b098244bc305803106c61afc595880f077a0f9c8a8813906d20c7c45d92bb09860632407d01909960aac15682af058a0b9411481d303da3efc04a80b5021a203c429461b8a0a1f2c19d804b0c6e13042ef816f0d7e2cac3a886830c36125c3458663019e1b4c860901909c2463c8978f7b0406190c55690f7004209fc5ce8b9f0f6e25ea3e5c505098905be1b1816e8987160426144b586ea12d4465460586ea289425ac98d0ee512261ba8a8e88cb1ab435790fc86c70054232416f8a0a05bc26242b38566008c00f8f6c85673e940108f4a82df141440186bf0566122425a8bf30c0a05bc1b1850506de1afc15587cb245d130e2d68496896b0ecc25a42b397e6130c30282b302e9181635f850514ca11dc30244c397e6141435f847709862994302c46d0c0a20ac2bf4bf3801e1192261c505100605cc0ba84a308e607fc5f986450985310e254812e98831414331836e859b10e4218845908aa0b32064c11f019130e604a810d11a9308e395834b03c224ec19782190f5e308a3f6c34d18151d7639387ed0eb905de3198176986f0f6c0714c3586d60352616c58d10652f4689c85e9225d0b5616a82e300e623e41554bc581c6100c023812511112e2e16983cf01c52a5e0178a96864b01441924b458aa62f4453e81de9523027493543d3829a30dc20983d294fb0e1437680170c9529864148b450389253609d810a87a30d141e8493989da0022484c141116923ce1018a60916b163448b48618b022a42423c2cb12c6242455347bd8b1e06323b8c61503b5018e09b80628e9300945bd427b84f60cb230fc4330c3d1bde04083b702621a647eb4685857e0aaa20bc417182d17361d98072877f40d48d784ed23710a362e685aa820f05945c5850b15ee0b9c46780bd855202f408341af851a29f2079c0f31529065e1ed8bb501c50566156836f077a177c570405f82b204d402f90f3032e1ad435b804521f643fc2c68917102649a40d7801509c613c47f880db209106be241926f035e051487441af86d6218202fc1470e92017c0a386bb21c9065e35d90de80bf056402f81472209017e09a804500be065c1b58267058a051c35a911301aa0ab493783bd116a165434286cc80bf017c0cbc6b70f79017e0ae86b5026a228490591cf078a228c93788b50d9a017c2719113108e447a02fc8a12416473c1df836b0636254c45187f524de011410288f30b2a1b342e3839f0ee61dc40c686f7035e28043a2805f032d21a61b5894d239d1ef60a391168e93051487646858dee1e9210bc6d700f2138c1de852c82b305640a390f682b305640aec143213d0566259801902b243f45e286b9145e44042f6815d09c6141c7f8821721fe2c3487483c512720b14165823921bd085e35c8a2f002a1194342415d8d72005411d415982ba1ae44348217096604d45e287490f7a44043c1897321d23fc482485910076080c0ac923d17d11ef62f68905253e1ef210bc86902ba1ae409a90ff0f9244042f68c190e92085a60cc3c5166243a2434c74d02bb1ae40a2904921d221a488083c50bda213c46087fb248a2b848ea8ff10b020572434c1350f9225cc87f8ff106da00ec10188691475304e27180e8981f138c5534c018a1204ba553c09b00762a9a5f8cbf117db01045f64bf197e23f7c01b8f4c97e300f401d8bf0880317442004bb3876e2eca5f8c0331ebd2fb601d80351ea121a64348be897d7080c4594be98b220db40c6477b84061dea5f1c2c504712f860108f62978b00545e2487586ba21d25d0c36917412f5e21a8100978b43ec23290f493371e7c46046d786de266c4678078861f0c3c36b4bc192c20aaa2e0c5c102e92ef62fb812e8c9b1b0c028864d070a09ee13d83308bfb174c2fe4b93855a0f5c20143258c6a2e4c19245f586a617d2543c459150d147631c851c80c7026c0314819808620625c4c147181d220e2bd8882940304e45004839807a2e220b3c61302cd176604d883885e317641784aa1813a2a8246ac04511a923ce02088f28353013c0d44a8f826e2a3a33ec13b0cf9157e09f855e88a704fc229446988d611a21d2c405074906e604f81b89497027c525432580a20c925dcc47702f9) (q (ReplayFast.packedGroup 6 0x322c824820312c62094451804b0f3e2dc47b64c8b8596026c5009048904b018c87d82cb0406211c41284e30b2208ec36190fe9913025c04d8f8e98f74914937858d0b7931de04690e90e6a288402fc05f184115268c5852b23190236625808d0a2f1abc8c341b58d5e41e2046c08d0a9211dc0da851718f506d6046854908ee06d463d454998a6321a28bc0450a2e31dc1b588170a91321e3579152990b205c4b48549848228ea0eec13f0aca15240ee478988ee1e2410f4c83905631f2464c9170fea491440b88c8836b04fc02284bb027e011428b858d06d630d440b831f248a06d42a84c81828a2d6a03ac0450b1e080c03a4c7f8d62462a63ec6b1233d31ee5968c798d5e465263bc045150a49a4022851698eb1abc80648d7965a45623c1c6af1f2912262ca84888a2f16343c240ad8b1a235a046c749128a02343a4851704ba11dc35c92c30f062fc423980ad170d11ce010889c811b023423987488d471a8c154408d8e922514046489d8d5e3df2046c08d113a31ce01b803d1ea522763a4808d0566018c28b8477078604fc4ef882104fe26645c347c98d861f22056c063013602b43d088c1233245542f3907a815b026c09f8b211ec61fa47b9408d8e9225143a48517011a00f45c3408d80c611dc35c92c3063213dc05689df011a00746398c6c811b0c6427b84ad05f611dc35c92c300c6023415087c9113a0c3a639c13f133209f4013808c98e3010401e8fe29333026c4cc4c6f812e12ea410c6b11f0111ce23984a90d721a64031882105f531b6358901e98d700dc7aa4c6580562dea630c02318c1318e35b86b5236131863578fca98b301040c24c53828a2882626c09b1641200604d88008e931abc8b845178e921ae428b4801807a12ea352cbc508062492304c5030c120dba2b0c6af2051145e625916e897749ac61a44b98c1e11cc25d84c70d12145a247c6a50c1e15841b78a11091e140c25c45618b3a200228bc51708aa10dc2b04c4b828e11b25e5c6b122e91d2623b8c4d2586207c62587830f9225cc3a4801518a611cc3488689045e2f2c271891d203217648c64c53826a314c80c8fbf231a008c1b5883898a704d48058fb722ce008c41c8375115d1d264b984770f061f249618c5318c21d24632813d18b11d26025874898a7318c6298c658d6240b2629c13d01362c8462988a315d2294c7c54c63a016026c5298f75164204dc8334c53807a314a630c6b122c9316604d8f7b164309fc2a28b2098ab1abc8b14c53a4d6008c7df4c4fa43a225a626c4772586207c62680630d62470a626c4772586312e35891aa988f0b9c1544ab181323e7a417c375119622843529241105d1fb6558892d115110360a6805702a21fb42068b74988b0b2c4564a1982a228643384c4381323e72620c28314321c1260cc2e10c962384965838c982b137448d83b5065930260a08139207d28662c08a18980f164426f4c05806a0612600c72d049d2fe62f48a468eef291c3bb83728a6f0a5454684ad063214dc36d456f827617a40bf428f80760612140c14d070a15bc53e8281173a0f6c3d580e317160a3c3804bf38bbe2c3a477c8f511de291a5e8c38500cd2986530870e923317e448c4a5b852a296a5dec16b13fd0f4e0108f6a86430f4c2cc832108fd2e7e09784a7093502c602180b0973b1cc456483309713050409d903a968b00ac5bb4b3585420222595c35d10c52c9e23c8b2c960313ac0044a65929e1b9a51ec8a3119528ae35790d4940b090c44842f985f2042224dc04f093612724ffc6b1218d27ee01e8a90931b15944a543cd86660f34327477789c61dda1c5c4f105960e2a4c5c36b112249ac19988a304b209f454243cd8aca08620efc02f06920f3203dc3f505060a0403d866303be202453a48c5870a2d141404863808a47948ed88a517f20992429c4af0e3e1b7a425c27d140520862e7830e901f0d340138b888ea300f4580449b8ea2126a1e6c621079a09aa3e6c72f02f11f2e1a78b26860b09dc18280908f1f218c1b9478786d60da484642f595aa0bd43c547818cbe212a081c21d02051d462ce849e8dff2f4489646d18cda124a13cc04524aa48d2032c3850e6209e400a806484f30e1436282791efa1abc1458f6c8d9f01142c8801523ca4aec8ed848309c6036a2fec03f0f010696361872f0f1617f40d2467988c20bb22cfc72f0b3e180c294464989f23002128c40d04a10c761e2831c8c631cdc0a682848c5f080c1b488488c37131426384f909850696361872f161e1e2c00a81a488271a9455e84130eb517fe31b863d0aa9161639b814d064514d629f86788a631fe43d1450586ba1a32209c41308e1130616588c4819f052c06744a38fa6262c3e6442b876a22720eec1dd02e9109e60b82ac82671e1c0998a2b08b228121e1c6b925850f068ad87f922a90d8e40b8a14864b0bd433542858d8e156c1928524845f1ae451e8c43093905e6362817b0b4e0c942ad416f8b1e208a067c6110c61018e0bc833b0a8e05bc1b18bf30a0a1afc5958b7b0b2613141b78bc90ea200c402585df0d06192433184970a6a1c5406785310c861b3c2a580e7175a018c089c61b20f1018e04d813b0a96109c03183730042016c84f820313fd018e2a582c50dde16142c884a3077a1a1416b839500c604468cb86af2201018e073820300c5) (ReplayFast.packedGroup 6 0x228c19d803d003204d406e914f0e1a2a148c1433b80322fbc8bf414f828a0cec01180191ef245b47de831905f6053c333851910560d8219dcf7922da453c17d858100ea41d2193c4eb11dd021e0438b86846b0dac6278a84835b0544430867082e711e450c882b1efd021e0b9808708e505ce0438173046a04f40d6832706761ccc13f811d087a496c8aa443d8b320d34358851e8677017c11a813d0be90c9e09e86291ee506b611a808702e6017c09b832704fe0cec0d6925b20f506b604d803d059613bc0d68a9e867715348b64327826e0c9c92d8f66864f04f409b8f611eca026c01e82cb09de0c9c0d6c8a30f3e23f407681ad14ad0c9e19d9224846b021c0b98327046a026c01e805f087a09fc22485c320e9147e92d9198887b00f404d805f0a3d08d6193809b010e05cc11a854d007a1b9c8ed827f150a2c846318946864f021c0b9805f087a026c01e86e723b6156c19385c3229d156e04d803d0a3f170c3be443d82e6021c11a843d0a9a453221ec03d01361b9c8ed832784fe1c2a11ac54d1eed047654f838b1146160447e85250bbe295a06ecf79164245fa043c17301ba10f42f28023027a015404d8733101e13b4429891904060da422385810b0e156c2b982350a3e09144b488a324de1e7c193808702392466593907e91af1ac483e485389da12240da4847a4d2205c434480f94a61d222f2c17301ba10f404d813d007a170c4078a530e66251c35b85e518c5203e04d813d007a1d2e37391db06d628145424489827a122222ec4ed06d604f404d803d059647743ee845d036623dc52b474789de211a30cc5df02f5179604d813d007a1b9c8ed8ae912c6058c84445c389da23ba21ec17300be015423c899520ea10f45969182887b224c2e140dd82e603742f28619087a0014276847920c2080c2f088d6887b18640b980dd0bca10f4364c13720c1186602f85f5a29e179631481728bc316541ba84468b87496c8bf443d89da026c01e88ee81bb05cc399816302e64534399847904ba16641f48067101e247c21e80dd179d16ee09b817e8acf13bc2ec454d8d72251a28ec733123109062c68241106905ce0b98b8689e713cc51244e7a0221ab4806417382e6145a244c20310891206358909082e7122402f8a2b00460014000817309da17ac40f871924c249442c0907b20fe0e641d183af1f2e0f5c23482d7124905ce5188b5f0902460c0b985df1012008c7de83d70342139c28e83bd01be41d2273c47b1446197c3bf861882e7202439680231f7a11ac1eb80211ef21de436483e308d2038c0cc86bd003a001400087ab05421e34429835d0be625e40b982a516961a3a240c0231f7a11ac1eb80211ef23b5476c8005000216341b582410a9a47542b285df0bca17842fa91810b861d1c2b388bb09ce47943a585bb090117d62fa893308412d7e8bf84f1108e41d2518ca21190d28ae2448a21145628c43a486bf08ea17ac0108b5f17764b145298f829777008412091d50b02164417d8f6296bf294c7b94b2b85ae2bce49280e28483244c40b890b23b60004542824113a11476404872d0ef214743e74a318912008402f899494571224010805f091e207c4f8cf7f14a645ca4cad16d14a63de244ac04b095a1ae442f481f98ba23dc8ed8245153d1226244851688bb0b2c27691e523b62234419845d24491c6e35b8bba89132254244805f027e222c04f8ad911fe244c38d8b1d09d61ac43578835206240bc2c08b588e37222c04f80450bd602b435790328df70ae4071448980be22544c08a210912453c0d886b12115122609f804501361b9c39384890d6e1e9c37d881f10120e643c685811655122609f80450fe2230445184890e2f21a438d4489a2c2122483246fb8d6e1fc449e804501361b9c27882cb160a23d4518835d0b021c5c37d8794930304fc2f5892a912b22548b7847512ff0f0c63f4895912a405423a83c318d9225609f809b007a003447f805f112a11d44bf8c5d14420f0c357813f0f42230445186b122d24714434870d239125fe23a805f07860d8246cc47516bd225609f809b007a003447f87a11182228c8b685eb18ba28848a6886915e616045e5917316b245da445c6af204d207e35791b48efb1abc7c3470b9302019a30ac6af1f8113563589192897313342af448f8d5e45f21b0c6b123010cee1ae8066811b027c04d897e80eb0da4547405f811a01d4399805f08d901d603a808d21ed075e0238106811b01d40468615132a200c0eb851683d3207c399833b0f92123c25c408d811a01d46258a2a83af052c1b040ff8d72207a03ac8d900ea2654401861503d20fb454483f101fe030c0eb41e984ba07a2059c13b016507a64ca84d50c2a200c1eb83ed151207a43be8b4f0e160bb23d8c99513e2030c1f84075911601d2252d0bd00c6431210ac215094a1ec444a48d9832a23625b5cb6b0a35236646c807580ea427a46cc19511171abc03a90c28fa33e5c20bc3690b1e222a0cac61507da2a241f88417032a11043e848c980ba0aca255c369107101d603a8c77011a011409f904906d2163c46480d480eb01d4046894521e5073625581cc904b23647fb4427855a0aac17f82ed08aa109a03ac82518ee02347f88c8b027a023403a8c6920a9322e09e804516e331ec61a482598ee02347f890f3013600f403190fb0596))) (q (ReplayFast.packedGroup 6 0xc540b984810b72176e073814909cd17362e6831582e60064596848100ea20ac2ed83150a8a12de2c780410bd6027c8f88a990d9e242c48043158bb605cc00c83c3145e2cb4240813500ea0c540738b3f07da12dc5444315802a170c18a45e58b8645da2edc17300320f0c596848116a201142ed86af13c5176e00c882b0bd62a7454d84eb24a117360b986b10fc916e62dc86b90b9a189c0108145112a3dca2e6c01512b1170e2c8883510ba242c27192bb23b6036a2dcc145229912de2c884b68a8b050c07344b7858a20ba0b9c5c300ea05cc2a28a8907da2bdc0768481096e145c16286af232213ac20b90788a8b05cc4b28c8681231c6c3da8090895b1ae42d18b9e8937112412189a686cb20ac8aa4279804e07b44be42378c1a08740ea417380ea08dc00e805f04f20d9423c91e90042008c001800109363de40b984a39f021ab47be43658042008c7df83651ef5126e23c8545043e3eec35c84ad0a3a126a11bc05f01ce08dc2518a210b7204f436445b9808a123c04f83270d5e16e22e1c6af09a916e692d919089ff1c841614237846e1ae44a384a384f2145a11bc23701ce120404f84a308f228847bb914d006e09fc09e86b124d645d4451852b150a45da251c27922dd08de13c80750e9211d45138319095a0bec4bf84ff0d721ccc24d85a7046e17e431f84a28b0f3054187427984f2008444e8279004601d41b286148a8b00745bb8f7684f309e40738481013e17ac2a28045035602b435785810ac213545ac91948ac304fc04f8ad911fe11742adc6af2321151624080e700ea12dc2a286b10a33027c09f91751f02013c35c85188a8b1ac444a91748a33256401b800c896f1c9c0b187488903017c24744278e4e058a1f8c58d0b1e41fa13cc07504f2008c0108a211f6a3dcc1b2c04707ae00ac08f86a503322cd213cc05f01ce04fc03a8365013e17ac51083f1229a011456c80ad11fe117413c43f188ea0f0c27343659442453a13cd15522b22c7417386b5124d085601b8a4681670f5c4998b9280eb01d407381430165059e04e80951f79055e00c8b2d026a49ac35888a3118221a48bb83c3233d02ce5c3807501ce02cc0768516816702cc0ab80d30046017c03a80e706763ef454484ed058a1f420abc0d300ea039c3a4833b1191043e91a8279114612dc4a440d3970e017c03a80e701a602cc24780ed0a2e0fc454483ed013a00f40a0800d122600ac41f88ab021e177c21f854f0b9a15943ba410f958a055c41f40dd84022df2069c0b300be01d407380d315120b14076803d1f7a3efc0a089fb0d62228c21385191f76206c7cb40d38166034c0a0813901b903b60b38a1681bb01d4073825d01ba41da069c03d0166017c03a80e70c8e228c24086af1512109c01e80950d620b1432388a30dce483c28c917109da114406991d1140203ac07685b906ca043c32b82148a3311d452983c31f01120604a8a89058a280483a442784fe201454440dd8c26496c24040b380be01d407380b301ba109a19dc3ed151220fc19d88aa884f00840118003000240248a78f731f6a23648a684ed07da2a2441f88ab058a177c10088568677183434040b380ea039c19d80dd084e151428c8c7518aa1abc022809d09da02cc834454587da11e4399861310561f4c20c81d88a334534357847510561462213c07501ce09741f68a8907e2109c17f82ed087e22aa28cc6b122d1139e358915689030fb454485db07e10cee02f914f01bb01d44b280e6810f22849058249147501d60438147010e017c03a80dd067612042b084e7048214641b489011216244c8ed8c848a3300645968fe889cf17ac04f80450032139c2a2851917de1c348094545808a00648f8858f165a2a72273c5eb013e00642c691f10a3220ac5f784e68a3305148074481867603742b08135008a027c00688ff003217ac05686af08ba40bc415870d111d11762758b1c887b13ac523433b81ba405a0a7cb09147903760a280dd029e13b419d843d08ba122400c8b2d2319117600c845d155e20ac240445d803211745968aaa887b0cec2768019026a22bc10185e1165a459a19dc4ed008a00642f5881f02de494419d882b0e1a1ac484c433b80322cb484b414fa2f605148a78045026a41d4101858f06d22be40c640dd81ba260428b40dd808a026c09a926b1182228c0a28019165a1c5c8a74075810e017c06e8075067600840a7433b813e005409a814f006e003480a86b912b240620a7d015203222547a94075810e017c06e809f0032005409a803d029e10f413f802116421514451833b0d7214645428075038a138c2ad91890e1a46322adc135007a027c28fc00d11fe2c7228cc09f003245448aa85eb0e1a45640c28930867700f409a8021067510f60a7803d010e017c06e8019026a10f428c851f0ab63dec48e82fb04061d1c1b485812312063441592bb231622ec2f3455b807a00642f5881f112a3dfc3868f6317d63e0a28fcf73112a454228cc43d229a00f400c916f0bd6207c8b990730e1a080c4599176887b00f404f8019026a003447f843d0d72146403a82fb0d624b0c7c04075807a160403a81ab20ed14667b9915118be0c6221ec135007a0cee00c833a883713bc20d433b813e003447f916f18ba1ac48b9882b22e9053e0a2808681bb405c09a809b029e015413f8b210a8a) (q (ReplayFast.packedGroup 6 0x15d405a870d828e0e3438646f1828e0e3437847179f06007c7e3470d8de2128a385c6ad1f011bc600f85639f8a1ab47e041d18aea0744142913883a315d4217857503a23e0c05a8475003e44dc7e3814700a20c5a0e8c0b500060db40bc81d1050a3dc20e8c0b5003e1c2c378814703a229ec85641d183a207b402882bd0d46158a385c70b016a00740a38475062e014485681ed08d60af439f470b816a007c378c2851f611afe002800106d609141248a4f15091ace1b48005048a09245278a248a8b0144025889882f3080c1e28178858f008c7e341798bde212205ac0b51fc615d40ef80b502f204e48044179816a40240bc80b50aea0b1c04c83690082072c7c842c7858e02d4164d01b0d5a407a163c1790aea0b1c05a9008858f212c22440b58a9a15140b580b50301060e8cf86ad2329060683e86ad20f102d60c186bf02f202d4163813502f6177c0c09154858f1cbc2d386c3013a00f4548893d22aa13bc16588750ea1060e05a81790aea293404e844904fa096419989a6816b05e435f8183013a05e401e8575047a04e41b48add134e10a4373875106660fcc3b192bb030e1bc439d8449140209f41ce82c70592096412a8029005a0abc7758f7f1f8615a405a84cd0d651bc60bc8139013a0da43a891990d5a464235fc1790de21afc17986f7a2ae1ab48a9415f869e057a378c09d0bc116e60a687370c0e16e2370cc7921fd1a766438fee830702748ac906122aa0f041ba84ef059612d43a881830dc116d623a8fd48aeb05ac232418194ae21fc47b818115f915c646b90488a77139c87444d598da2092117c6910d12167411744978bfe135c29d8533092d119623284d521f10b6607182d9035d0b361f382cd179e1c742fd42cd883a1cdc1f38291059a2f3a0f8c5bb22010746016821082f305e40ef8179050a07c40e8438d805e29c21afc14d0e6e1ae434e8c230aea15c4520835f10ed07460bc81df224a05e40e8828580a200bc2cb427780a216d435c828b04ee10e4378838d075e0b8451941d18d72251c82c828506261bdc800809d03a11bde89886f7013a400237bc179085e2fb4800814b08ea4884217800f08521d8c7b88ba111220ccc12d82af057a264c05a8fb0850b44e48008285215905e62a681788dd704f440046e1807a1f72369c7251485053e09d814e8677050c19d46cf807a2662364c13b16210a0635d8280832f0f3c0cb468f82762fa233bc145152d02c609d80b08caf115c54343b7876e1b8232ac1371031150634385408c9b050c3ba4177880a05da320c2dd171518fe0a2864c85e31a2417846298cbe2102313c72f149107a62a381e88c2704f4604460d827e2e2229bc6bb0a6d0bce23c82f28bf7050c455430d861a1bda0dcc13f037117e620a8bc68beb051450d45e58e622ed203ac23d00e9178609c87e88b83051c2e04531828e294a18ac729062a2904256c59d0959147e04f85ef148d07462d382fb17e2052c58785df0c0e147c0f881d1157d05e62a2817902d6143c86f451f894e12a41e141f1a24a04e482c417983e205e4073419180a21ae417086550c961b4c53041798bc2147c0bc81911fde3f747ff8ffd1ff20f142f7853082f31cbc0bc41918bc2147c35c85370322440228fc51f170d178602886b915d61f3460c45db8d72296a2ddc6b12341147e35c85370a3d05e60a381788a3f0644160c6af232d06462f782c1078a04f40c88f6313ce41ea160d1550b764182142c3c5032107c60a58593031207c47f887cd21d243ec88085db21fd07c60f88b868313052c3e6867700a21ae40c441f182961f3433b80510d720a140c4c7290a3e254423c814b003607c42d18607031219bc1608554850b052c3e68677050a168c0f884a70bc2282c28f84e302a2177c04e8c87036a00ec09c8a468bc3014435c89508bb7027414290490b0200ec09c8a6512691736148898708722a0a2dcc3e70ab20a440b4887b03a5158635791308a8b1cdc0b145418c721a3c38241f1829604bc2fd81f08a3f137448d8293142514664698f62862b052c18a41f183e227f2287c6b122690f0e1e1812e890315cc2aa43c3829617ec2aa864113f90c562fd8c1c83531a2c37540b7813e04fc28f407d8d7e11d40d4850f13c20b9c0278711020a0aa42a0807d016e2f0a120c2030bc105ce0a38b5a81db052c07641578276243a043c3ed01cd01d60b98075028e145a03ac315090205cc03a8087056249144808544810f01d418a815702e6006459684810a8a090483f4075862a055c000848102e601d41e183690a32039c54482c5010e099a28cc00300322cb42f580150bca0ac425bc6b918790f0e0ab848102e6151401084b682af05cc18a84810786055c2b08519115115860ab83c302e600645968315090201d41b4856101ce0fb45448af7058a4744451926f0fda267a2b0c045026a027c4d64519808a00645968135013e1b9c93591db118221a4555415782e615141e18173062a120404f891d0082055a1e1c3c302e6006459684810a8a011404f85eb015a320c2b043c3862a05cc24080750a8a006404f8157006e1ac435785b91eee0f0c28c45b9912a45c225bd073112a3d8a18ac173028e12dc18a8c54896f05140b94315890205cc03a83150b9a16e42ed8019165a17ac25b86b505ce2bdc35587c70e2a138c38c45b98b9a) (ReplayFast.packedGroup 6 0x138c2c0804b06de131424c86030399088e09e83c5044644dc15a907e84470f1409e87f90446416401e84c084470f140d0806304062e843d185df06de140c3688223179909de89c91a32102456c01e8375026e034c0e585310ec503fe07f80b483a302340e88276846b2dfc94e843b0f290746526808d00a2165a0e0cbb31fad04c61f48a72816b02d40989016815304f41e280a882630744098808d050a02d40e0835f03d107060e0808d085e02d47bc914f0a96059c7de801f0bc104c60e8808d03be07040468285085e02d401e8f79229e04e41b481cb0de204c20f4d17d0d5a46020e0c08d050a02d489640f38c2226ca069c09b01a50236079808d0e6e062635c922e82f713dc2538a0a82332c4c61d849281a704dc1ba8750815300f4585408d811a018c05a90f5016a0234031848e811b02a434e808d01520624823408d81524554054808d0022003c069846d031243c40bd90dd0232038484e41898152321a08cc0cf03110386363800f003a103411d40d3815202d48a740a98152034c80e40a981a602345268011001e0074070911d20a602d4886846d223e02a48528611156a033c08c823a8313184455a850d02332844281818881c3156c069c0d31fe22e1c069c08d01a6412400880e108da070408c91008383038486f86c7245e03a6394846481c302d487a40d3836a03a4165803d011a007400880d304ba293409c896306d228041c7889f03820b048ee83bd12f20ab417f82ed087e110463c87f9115a03845e640e9836a03a42b0418993fa19142ea812f0b3a1552074c08d01d2007436384ab031248ba046c23522aa08d434e823503d203cc04683c321e24374823814702f70b2c18c909d0c2205ec87787f9096a14ec2c087290a490c6609b8b3321de0dd42ec8b0509c60c643e843c3990e08d60f480f3011a08d487d83d3078644022a2c681055902a609c809b078a02a21e1d0df20920466165803d0272258c1b4889f23ba070459983c521fe427c08c88ac846b07a4079808d0786051c80e82352339124604d8481878a2b7211ad133007a12048628611019e2dec0bd804b233641ec7bf813904fe08d491787292331120683d847b0a8a00844f843c3828e0f0c1e9c16b09a90f0e07983d316f618441b78a110922140c24083c287a7169c0f480f307a62dec025862720b240f42f38f628c4f15145de461982d6431a2a2c13901360f1456e80a912f6186489b43d387a62dec025816887a700140008b7b009615141e982cb1385169e0f480f3011a169a2f3c13d1899169e89c908112c6228490585e72342169c865861102a1169e1b48139160a125c0258b7a8acf28e436c454d8d62472a0f4c1e901e512ae02886c7245e08e411d8729058a138c05f89fe83d3051c0f4440d906208e20f4c05116f5074605a9074826304e48bf8fbd095644b2079c0b521ea03a605a848e815300ec054408d81fe051c05a80e9059a074409880ed01ce023405a82cd08ea27bc0f4803b026e49ac451854d01e61604206454da1d6438c4b1910c881b07a401d926b1182034c8a291270ce217c48a142cd9f7a008c87a40e9828e03a20f4d00500ea3fca098d04d01a6416a079c137151e03cc8a2836d224d03a605a81e901d244b403a90f481e701d4886910f209a0b2c47940e988ea448205ac0f30262053405a80e914a60aca0c6c2030bde21fa074c0e902621cdc2da40e981d203ce0ef813081d303a42d38131029a02d42ba86b3031a05ec07985df01ce0b3401081690a9a3dfa166d0490a9a43ea0c6c0b50262169c0748575031a0b34073418d8d6605c40c6802111ae3e0c2b38f7e831b412487d856721fd05c6226840c81d3169c098814d0e6e02d400e800500021b1c028863104f619dc108858106ba1c8c2ba80e702d205c4101818d10d6238c07488211ed903a600180010042016c87d84ef01d1187635691308b4f04c4025814d08ea24ba2a6c20310fd150e0a38626841b261434188e483a31ccc12741a5a1be008c7d841799ee6016c3ba912502f20b1415e82a882f3000c0008ba7119504c62a6813082d32f84824413183a2169c17d84b303a21cbc2d380b50a8604c438e81470ada07ec079817b0e1215cc30e8abf0d16069436a8aac8263150c25981d10d861cbc2d380b5003a051c2b687cd02f615dc2b9870d0e1229d455f868b0cc606943ca86d5041a09640988169139607442d3872f0d86051c0bd856d09661c3453a86630f2a0d7405a80030efa1d8c3ba81790fb91c360e880f3016a1c342a1c0b50aea02d424b87d105660744361872f0b4e000c259814703f619c40bd80f301ce1874331879506ba05e42b84497a20200847c240f3828e1cbc2d3856d0ae605ec05a801d096611d40f686070786125c07980c70a862afa24bc5a7028e1b0c24b47dd9ed6007c7ce47d39ee2007c7d847d1a1d200847b946b39132437a0e8c1d11fc61acc21786b303a2051c1c682c88e3b3e4400f8f528d67074405a871d20023fc481086b320111c7629b81d1016a15d67a980211fe107460e890610aea10bc0e88575016a1c743e8907f000a00041b581ca8fa307443e3c575050a41623becf97003e3d8a0e8c575085e07442ba8547109a0e3437b47759ee6007c7da41d18aea10bc0e847639f0a007c7e441d183a215d405a871d06d2001400081ca8e3b))))) (q (q (q (ReplayFast.packedGroup 6 0x43f4560852b21fd06ce60b82c3055a11641f740cb8626032c82480430272105c87b8ff10b1e13c424188ed24d2258c86f81b321ea2b2c26f809d08a21364880909f06760aca0d9cff1008613c42c7848311da49a44b190df0d8a23a4905927d027249842ef847b06de284428d86670cde19b40d991010e5a06543ca909f06ba231a0d9c4770bbe13c42f6909f033e076c87e83bd0365105e82480cb21ee163c27b90f509d62b2c42e9101213e2a2411882c5082e437a27bc58f0272010c48b823124d2205c86f836909f9113e34886890c2d111e22a846105da2bba0d9c141122e1f8440b874d109d037604a844e8197412427b85d5019643fc87a84eb01b9032e3d981390086445c885836d0b2a13ac4968a6f088e14b447388e9077a48c4905895306361dcc3a283f30fee1ffc88a87270faa177c8fa8a570195037609c8719108a14b40d983bd01ce04e438c80dd1089175609c85d90b1e17541b6910112ea43d22ecd119222e442c27589888bab448c565910e89ef412409c804309ee017c0ca85d50b1e245c40990ff21be427c34782171241175688b90e52146085c7fa84f1091113de8248139008643dc27b90ff2202169e49a8c7b12a9168e35d8884832b1ec40ca4587808a161a2cec5ed078a2b022c3c14116e1069e0d3815c8aab017c2a9cb8f21bd15262f591f081ff165407f44a5878a2b820f5cae903d6129220dcc4108f612cc03f84eb0232106c7fe85951ac6154c0a884d48a8741248749101131243fa2a0c57908c9149627189890ae1141632d852489b313ac82490e90086163c4bb879b0f3223a42b2850509b114c601f84f111e90c3e258830e8a3343b409c904e8a1b21c487b424d89ee093487f44f7a1ee163487f44df8bd605ba26cc01d1295130657180ef0bf5113e00f844e83cb0b140f2436786ce241225ac7ad061d12b62c6811689572cdc48244a78f4e2b22252c4f11889127e27885fc893b1cdc0a685d70ae60d044f244998ae6167a236c3db1789106e7ff87f91ff907be10581e781c6071e15c82a8838b3d4c01d85188327079c099406d80da013c23682b5028212cc18982fd0932064c7c1902120fe09fc04e84488327013c0188075028212cc18982fd094a09fc54288a3248a27ec4618c07204501b62368075056a0504259831305fa11d424c806d1f06468c01b85e90d72121404f80990836039a036c4b306260bf415a814108da126403a84750d72129c13f80370d622a1445188a10fe649144fd926b2416027c04c89d101ce0cd425584ad03de137c2db85810b2212740e284a10952127c0368623038e064a256ca951f9112ae54a8f90894f11b403a82b509660c4c17e8f85094a01f47bf86c91ec512960a08c731ea602741e944998002000c01083d31f05124e04e8033090b1e3c523446d8ac210362c982b50282103401084330d5e11b435786b918f246448cb901b10ca0d744ba859120f111b604e80330eee17a48cb4433884e119220dca951f8d1036259831305fa22721e9c6bf0e950f1e04684750a9106ee3e083c703750f0e3fc85910c090f0623a852a871b05041b68591007620dc4c688d086bf2ba444d841a85fb017417e431988060ab217ec2fd085e039a17ec2fd0632453a18ec03d159a263c4484319863a0c6417e835f08ea1b0c962918520ea0da41c6435f85fa0c6418e918306be0dac03a9185071b2a8c26c435f885e43d218ec2fd0a6e44b218cc2fd011a45ea18ac6370c7625f217ec895085e0ad604682858a2e43da117c81724d22a4c5424159956e2ce482e4133827a0c72046c08d009e150c23a81590e6e1ae4046807d009e053452084ad0d2615042d1822f062e015c4f48c81026612142c34277813e310a0fbc48f21e906de0fb81d882f32c342324159811a056423a817882b32e8c0ac8475011a05e6027817882d7027c55841598dc20234027847502f20a1413b808d00fa06dc35c857120ea251c0ac908101ce04f41e2816b239d0a1613b87c682d722f44b588c111fa292c2f7816b0f821ba484a4277811a013c23a817908ca1ca404686710af205442c084ad0c721e5a016c02d14b9088e00e867e83a33e9404c90f4839b051c1c641b7928a02320bcc147244105ae3fc8a5882b3052c046804f0629029e1498a32811b02340ef80a702d60b2207fc7f90f4902d653689fc814f074405380b51666018c046847b01fe44cc83d9155094a466c5a3803d0272052c5d781cb186a3dfc17e8fc281ff074405380b51666023407f90c920fe44dc8ac814b175e0da409c854b0e2e20e47e340ff814e02d407f903d019e0bcc0c040ff82b21fe405a8b3303a20e3c05380ff224a42dc16588cb06e2227c271883a81ff1fe405a8b33174203fc09c803b0ff20b2c5748847114224fc4ab920b115a1dbc18d84e30e8a0dc430c40ff816a2ccc07f8063215a44c455a80cf06e2190c17986d11a321f6489a415983a2029c05a8b3301fe018c04690cb2272468c840915b233a052c5d783750272152c3b188391f91029e05a8b33014d034e15482ab086619e44b040a783a2026c0d080ff016a018c04680d3233a44cc83d915515a6466c01e83750dd630d40e58203078a47743cf87fb1f860b140db8159014e304a069c1d1071e03fc05a8063011a09dc111915920c244941e082030596034c2ec84b502f2) (ReplayFast.packedGroup 6 0x8ec2718239058a07ba168c08d1ede3d3c7b485ed078a2ae47ae41fd814e00cc88041dd805619345c08ac4838b1ca42bc85c083830b845b9864b0b160f2c15641938e52141434d417b855a20fc2fd860b0d01038604d8429110217b407081dd06e5052e0ea869713f9030e1188ab50c220bac2c580c303a903f63088a11156a052c11884e105d619140ea40a78e92029c64340e181360d9a053cb87014e0bf402886c700660ad40a080e102f600840c980fd0b2645fa0c9c475081a14ac2dd417b8b263dfa070c0a7056a050417e803301c200841608ad1091d042e2c8893481c31bbc0a080510d8e3de47c2806d013a13bc2f485a111b6042c0e281c10aca16043bb8943003a0acc7c0864d0672064c07340a7811a00cc0318537014e4624046853709fa0144363918f1ef608ec5f184e301c23efc0d790c114121ac449f88ad078d0386046853701c204e483b40a78066050403180510d8e023411c823b05ba0b4c07b80e10d5e48bc0bd87391f8207e407187af014d05ee36380510476140c11c82d305ba05ec2d083a7038204bc0fe80e2835f08e416982dd0d8e014411d806313d6133c07184a905e20a4c50340e18d8e014411d84e304720b1406e889c806700cc8a6841b006700cc07090f30032005404686c721ee3fc45758b8f047243fc16281432092427c01d8203035e1a3c87a886b0476238c60741af8bd6080c4598aa12239038601980e100322bd45e540e180322e3c363806d25860d841688b870d8e005411d84e300322e3c11c82dd0c120b149618143035e0e3435880e0871b008405f88d6835f3e0c7c08f631ed62a9c4cd85f081c3431c1148ac6806700cc21990f28067315c2ce803308ea014418b8f911f2e06bc0ca8b7b01c23e720d7c4750b463ef2019c1af22de40547bb8fbb004200ac839833b217a026c358838d22ea45dc0198b6122d900ce01981ab0e7a16048b983a3070e11a20d7c049004e2dec80a916f22da3eec18b83d70d4e41cc19d803b01ce17ac10188b3035e45da2cecc570b3a050415a916e8b3b16742d38a530baa2e1c36380510476138c11c82c50d6203745b08f808bab1ac421391808b4f45b43588b6122e916762ce87488b472e3c036459d980201b22b3c0231f2d15560118fc88aa719c4232454989d6008401c88ee8a873e148ce8039143114ee23c872923fd078e3608946836f18040f181b68a37006443e44fd80423dea27dc0211ef113de5b08464881b4614206915a89a71d2487944d185be168a257c2b321ea41247b690ff220207442f48c04893b41d483d8b0120fd05d609d87bc802705d431a801287ef087430b418d8f3a06321c0c637018d0b7e35d82df009a21941fb88e107020f621c1c11f004a0222102c595168608121a3c5670db50c1623282950e3612bc18242fb962e099a127c735049d0a9e0708b7a83930f9c0a48731165e0a4434f83830391058e395816283930d1c0e4840305720a9a168c5db05f62d84168868c8837109c29d4417809e141c38986291791084e3618b3a83df3db47d280dd806603720c6c6610c2d03f62f48492811718ec30b407b8e6e0f9c1488559183e17ec303887a800343ec03c80fd029a288420b84b303de134c001800100f203f424e84d101ce4404045821311ee16048ed8a19031a01ec1ae90df244a13520c6c07909a6000c20b800103de03f424e84d101ce440450c821309ee15c40c6841a89ef41142ca90e689a3000c0008c410e6e13da24ec00300023104880849d01ce084c2c083f5118a41242ca90fe893b00740a6847907ce2aec15985b9107d105e03c80fd029a288426841ef89a6000c0008079082e01e423c80fd029a00748f4873721ea26cc2c285f70b9a0f6c1e782b301fe130c24e81ee89a701e407e814d1442134a27bc2910ab216e460f44d389a2440426980e7011623fc82480430bc5134e07e80790e6e1732268d0f501fa2cc403c80fd09a21b842c283bd1366177c88087f914d6259c4a7904912be437a268d0f500f203f4158c73718b503f607e90fa842f165449a40ff89a613ea07ec07901fa03fc874821721ea000c000841681fb01e407f80ed08f243a484f813d042e43d4275809f2092010c07e8915064e0ac42a990fe842f03b484f84790c1e017c1b7904921be138c2aa90ff042e12247f840ff80f203fc23284790a5503fe07f84eb0a85105e50c846481ff43d403c80ff0e5e2ca2118c14b0c220dc455a8a110a361a1c34b81d503da138207fc07921ea43a4118910121fe427c82483c501fd08c61b884e30a8506be26882ad07c606ba0d3cc8910f23e62065c4c706de28445b540ab8282167203cd0fb019602ac87b90e92092163c0a48043213e093487a80791fe213c43cd88e711d2238c9208aa702a60b1427a910080f343a40d3910107d2017c03c90de834f43a40d38230849b027c2a440ab819643dc87480ab21ea288420b91008157032c87490f708ee28848809049008608c40d38ff109e21c642f680ab213e2e341264231a1d2437c1188b3121fd08c609d804306ea31ec4aa84ac834f4124021823105be1b5c87f8a8309c649dc84f415d8e561732065c0cb21ee057487a84eb034e41220aec15d2202017c86f90f90d5a2d8487e415d82ba43da26cc58f0086169a20bcacb2091057687c815d003204d42f686ad078a)) (q (ReplayFast.packedGroup 6 0x1cc43628bd518422e745d88331076a19041ec870082f705ec0078145004211dc613889c838304fc09d903c82f702c435d8477001e2c341f881c113fe0f9c0bd41c1807e07043c2417b82f6003c0a483e711722a0c60b840f04da10541958b9710f5070609f87e6832b164458d40eb8e6a0f7c561827b06f60b62070c13b180d035e3328228816302c43a440bf807628b405f888d218a432c45690c88163003c363847502f100ce28d8a20801f003c8748033001e3fc2019c0d70066003c00082e1016243d427681c1055a41241de852d17ce43fa058c033001e000417080d701c211ec0e082ad0cea0ef405883ef16ce0e4c2718be721fe14b482440b195d602c206bc00f01c200cc880850d21ee035c87a86a10b1e412206bc033001e0384880800103820b8402482ad20923db41de8a1d213e163c0008477220200fc36082e10cea162c15683bd07c203ac87f852b032a035c87e8fa515da2e6c184810d07f643e441487d9146903ae1b188b4818700fc06140e18066003c00081e3001e43dc019800f09ee43d400080e109be4122070cadf01cd003e5c38c8701c203ac00780330446091e02481c08447088c276847b00fe0822111c049038211ec03f917f09e208261248247048a0a543468c1b151a09c461541fd8b1e054a0fcc6c500920c120f7c4ed0bd64982070c0eb001e03840248477044503ae0758b8683cb454409f90b6835f45fc24f918281fb026c04a8f9c814713b405140eb81d61ac4357853b232503ae64380e1006600fc0078049091e145c232809d09da26040a08295148e039c2898b730bbe17a449e80eb058103860078049038212cc01980fd0a2e11940a080e0833f027c47e92450f4211f458e400f88e6003c64341958d820b8433a846b055a0f8406bc37f0e0e038a007c00f170d033e04c8f90801f119401980d7035a119406b8729001e123c067922e82ab1e9c394875b162a30ca07ec4f7091d035e35780d70282461a06bc517006600fc232800f01ae02742768a91148e24f42ef85e905822a2417080eb8e4e2a241f687d5058a1fbc2ad40d7801e119401980d7091e070400b819f07e20b8415683e1077a1b0401f8917102e0c7c1ae827505260f6206bc033001e119406b848f01c311dc0cf86e10ab60b0426c81b481af1c9c24781950a4e1b1461040c3813a13b45fc40b1818603f2007c00f190d02ae1b2915a814f11dc36086aa807313c44bb400f88e62e1c3b080b1007200cc007853b027a1fc446086b123320b8415683bd063e15c41b68be7233d003e01c8031027a026c41b876b0162005c01980ab001e029c36082e125860ab45ee83bd12562b8483a40a7a2fe462426f907a801f02ac39d813d00622e4404d8017002a003c0cf81af05c2029c4158333014a07f4070851681570ce40188b91002e1ac48cc82e1055a0ef463f857101562e540fe40b1807200cc3b0813d013614c42c08553027a026c29884f1002e1ac4058819f07e2463424490768163462c4bb907c81572e3c0aa40a7906e482c17080d7055900e623980e70072029c04d809f1115029e01c81c10136407423b8039012e026c053852f0f05029e01984770072026c05384d5203202ac0cf9020814f13545b09022807300cc0538039170e0f1409e85130fce230447f8133063e03dc19a833706ba192c075917e8073029c01981c103ca00e4358853b203d00e60198039205617b40588fe6807311dc09e80330d6207bc01c8f571eb202ac2958f5a83df11dc006901f033e0b420f2c1c1078a04f428986b1118204cc18f8335066e0d740f2832701d700fc373920f0a2603aa0f2c13d0a2623040998335038209740f29189027a0f1428988c1063e00fc41b876b0fce244c4b785ed1552054c4848589037a08241bc879313064aac3e141e5827a0f1428988c1063e0d740998337066a00fc373920f01d724f435781e501d5029e0fc902303f207bc09e8033014e051c16981e320390b4e44585491ea5029e05381c12039029e09e90171ea600e4053901883f307bc09e80330a2623040fc82d305e20d84179854323790bce36082f286c31534325835d112e4682178d1851302463a169c13d0a621604169803f027a4614053918e83f300cc0fc82f086730d844c08c7e85e3070435882f1064f14ec8cc42f18382462401f917f09da02da0fcc0330d6204f42988581007e07e40a38671064e46020fcc13d0fce23fc28b845d091d07be09e803303f2408c62581ef00723d4a0f7c477171e1ac400681ee85a34064484902083f3070401986b103f21abc8e3813d0fce14c42c082d105a719c40f842d1807e07f623b91a1231e067c48491a283f304f401f86b10fce11dc6258b8f03df2d840aac6af02a906be8c48909233505568e08909239103de2768a4481d700fc27886f90dfa03ac3fe8154814f027c2f5843c80b71f9c476809b106614c48dd4033814e43cc05390e90a6e07bc0288475152a029c7f8805b014e00cc0468bdb0d8e039c15a81fd00a243d48248959102a129202dc1ef035e029c02881ef1fe21b1c11d850309c608e416281fd00660b4453486c700a208ec11c80f705ba02340fc90f720920fbc84f8aa904060f1402d89f883df14dc04680a703de050428c41ef83fa029c02886c703de0ad42f482b31eda124c7f841ef814e43d47f886c700a2) (q (ReplayFast.packedGroup 6 0x89e1de886e84470f143eb4213809e0b3a106c0d50b1e02c2104caad057a0a642ab41f981322bc20f7c04518d506de45188c10de906a616b8a0f055a0adc0d3c3e101c5065e00f8b68832b026c0ca4191826e09020c4c45f036d05fe046841682fb1a6425a40138032004a054c09b01510566189815882f731f487f41798aaa44020b4c55b21f5057e398819682330b7c5bc410f808e0e0a036c23d00d903ce012831481d700ac32640e989660bf2053c29d02bd019e268800e8017002c08740518e52498a002cff1000a014487b40338d0e06a2002c00f21be00cc8798433000901661e28066800b119402c80a721f60b2c01e910101d21194002821321e903a6874904921fe0da42c882fa800b119402c80a709660bf4074800521f6440416585e9209208cc7b640e9813a00f487d82cb09de03a44388bf881d302748788a0120ad029e053872b031243d2053c1150bea0f9c1ae80e721f6021e912889b18b90166232885500b2018c87a405980c611d4232803d00a2021c17e8059000a1f448809049014e05f487f40a7908e244c0704059810e027423a803d0a56143402c40878e5616d202cd0e9097643fa024c985046900ce028803321ed00fe23b86b5161900ce019800f21bd00ce232805100660124043803f00b243bc1f4811480b313b421680e712ca43a201fc14109da00fc02c881d21fd01662f580e715120b1402c90fe810f00040288465006601240438809104616045114049809203a4053872b01d6173409f80e681d713b4259803f21fe24e440e90f102ba2f6a074c0490e4a12cc07490f10b9a2f6c0b7905681d317a40b79048809303a487f8141007e012461640e980021af439287a72202050404e84ed007e1a842f48581097e1e4447e80d88067119401980e921ea000435a8477161a43a2074d0f50b0e1b82019c033000103661ae80d4817f0f5434240b1a48a49bc2de40878bbe17ac0438778814f43c449c90ee80a3023402890f280f3496c0004067813618ba02dc5730821014607480388093211c4764039a4c60002019c465177243d2007c0391fe200e401990f7001e00e404690f2801f01240198039001e43dc87f8001209216540a68737014e43d441185df0a8214a2024c049001e0e14019803900a211fc14040518e6218fc8824049801e00e453e8000806700e400780330e62151c53e80790c7e43ca019c0391fe200e487f85470092003c13a85470066019c024803901ce02c4360805b209a01440c8885e816300e403380e700662f6c024859123aa24344408ae1077a27d2019c0330091019e02484770d8205e4007405ba096415c49c904c8093012401c8ff0809300e400090f30a6e00e400090f30092003c1f3811508c9012601c90f7007201240288475001e093c0a28317095d01260288039001e051463281a705660514127805b0e5615c402490a30d8e014411d84e304720b1405f405b8d8e48ba01ccb8700b6003c075803880b706d401c800f00b605345e8828080b702c4007803902d203cc02d80670b020a0c2dc83f480cf03648c1405b80720234079807f02d202c4007822701ce080c04d803f029a11e4033811900b6160414183f50bbe05fc0118021234605ec276867317fe0ef43db826b090e2ff20bfc119040604dc3ef897b11fe0ef4135848702fe03dc8dd84f117fe1edc5fe417fa37e05fc8e6405b8406023423c805b004600848d1817b09da17bc5fa89d317ed05ee7c48bd31f9d016e09b805a80cf1cdc0a680670b320fa449183212336460c3ac8c4081e700e400780f302d2003c01c814d08f226cc2c285df077a1abc86d897b003a008455d8f8c82d302c401c808d001e16540b484b309da20cc03f88e924fa05ec08c81ef01b31cdc14880d9104507be2ca808d001e089c07382030caa2ffc5fa835d0ed2274c3108bfb0e0a1d5c215417b811a01fc2ca800f029a11e442183df041a039c33d82030caa2ffc5fa835d0ed218845fd8af5085505a6357917d001e0ac401c41578d5e02348b840eb8d821cdc23c86aa81b3177c1fa8ad506ed01965418377045a0dba024c051054d00e628b817b0162003c01c9017009240840328a7d203901967f1858f00862b2c1269023084a3fb2024d0170092407403282470ae901960078fe302ae31b40ae8fec806700cc0074049801e13ac580842d204625947f64039809200e453e800e8073003c024817b01620c4c01c806501b203ac4988a5502d103ae27680030626163c26f894d14c6295424b40d9976e13ea032c021001e07e40324039801e0e14398829101ce026c4c0917f007241d2024c0b102f6012406c847b001e0bac13a85af07e22f7407382071806080c14940d98092088c0bd80b108f6003c03f8271000611ec2c785af04f613b44a68209092d01261118021000a02c401f817b001e07bc1f880eb09da0124616881d11d2177c2f5895301b2039a024c51b0d8201247c140eb8a361b0427d8049809203aa0f7c0b108f605ec03f8223000a00fc007896501ce16bc1f881ef04f713ec8bf82cd009213c40a289cd062d088e058817b044609ec149d07f210224e483a427b8276163c228848e84eb0b845414271893a4202111c00f0066003c4b280e707e2070404d84510a6245fa0bdc51702f62e1a0f1c0971fd905ee007817b100e003c0bd8a3f070a) (ReplayFast.packedGroup 6 0x9f41198265114649142a8858f021906560098141146e060c1b4833306b228ec0f48563118209dc47e8195097a007c2668f7c835f084c0354183a0f241d48408f63032e3e5a07ec06b0426183407e8fb50eea453485b824120c103f651b84b3002603a4501813104fa03f41068233021b42f41e2917881fb098c83940e983020834140406b8e82004c0178c73030603f407491512032463c7bd8fbf218204f4086801f078a12443738929123a1d3c1998c0d04b2063c03540e9846a060c639801301d206bc7b9915b1f6a0794127d14f032e454a0cac33306b2269c0c040e98966065430686f70eea402407490b7140609f4367419581fa31cc0098141032908d60c180fd18e6004c0d7915b0eea40248a690b703ca17b406180ad229e456423b89ab0e4a1bda0d7c141030603f46398013032b0a9c09882b10ec61f743be871d0e2e0f140ca4183805e060c8a890191ef63efc04a9077027208d20c1c013030606bc37b8fb50eea40248308a03026204ec13e915906ea2b320d7c02f18e6004c0a081af054e280c098827d0526033c12787630efa038438b424f940609f40178449049e41fa0d7c14108ea0e6c639801300c60a9c501813104fa0b2c0d782b10ec61df438b80d50466164430292450f761542165d0211186408c1e1901c835f02547e18fc91f2e2c647e34183805e050c3a0801304ba014c5bd839b0d520b2c0a082a706b223c4501813104c209f41dc81a9035e060a153cc7303020a9c06a42cf89da13bc8b942cb805e1d0437b8f731f6a40248a68a03021a0254053827d11aa06a48aa42a78592158c323801f09450a760a280ae84f7025c2404275814642fa0ffc7410f9607fa057c02f069200b420e8741043202ba137c2d70345093e0a0898a84670da490b40af815e303210cc02f069e0edc12c4121857a00bc0f681210e822c942ab42138e82029c0ff41db85760f54155408b888a076c0e98811011503561b480d483ff100c0d1c24f01c60f8415641778f2a076c3d48c1082630d6401786d2825b46843569196823b0ffc45f87ea81c313cc07040af96ba122a030d14d20c240242c7838a8027004c625801303be004c0468061229a004c04680610a9611e492d827b165a060a030c061002603b42a5851d0e8207fc37b80ab828e15e424a4061802609ec05582c9002602bc92d827b08f22cb4098836b09da1d0405380ab049e038c046807f0a3a03b42a581ff028e1ecc017825d00c2030426d885b03020e3c6788cff03222d24374817680c3152c076812d094613b413b80450e66068c7e18f9d0596047409e826f00c223ba0d1c233021a04f450f90c50872068a098c0ed2192466c3a3907e815f004c23c925b04f62cb48bf90172306224c83a40ab8e6611e42bc8a0306b21d7c36586aa802704c4055801322a102ae09880ab0026109c37b40ab802602bc8a780ab20121bdc3a088f11406029c14c82728157004c8a684770f66152c7da86f7140609f414f80ab18723dca057c013229a02bc804854b0e82011437b8359042642dc1f680a70631084e8a98fb509722d543ba40af8a9645348a98997015e1bdc10c915883c711d4109414f843617ea074d14f00c64552009c0e90026461c213895c81d3004c0a7854b16da0c4c074814103c609d47a580990bc23d8a13ac475005e00dc13a804f059e09dc1584275819e0a748ca901b04ea3f0214ec0cf0d5a109c8cf8fc504ea0b220f1cb6d062603a423a802f0e2e078c7a58f7d099a0a741af8f53009e1df416785c30fb90a767bf88550e15078e00f8fc1084e26ba067c4b302ce033a0a7c14f002503f607e81e31f21053e2a5842f0d72029c14e89730f921d0412780e307c60ab4162843f052209745f88141054e0ac407e8fe31fda053c81042a7854e1c72158c5e1097641fa153c1410efa1c5c3ee83690b221dea14ec42f028211d40178b2d04f60a4e149829582ce405a149d0171f7a3de48c1801f04eb0dac18e427392820c62131d07f0b0e41d2106c141008a0832117c741052e1f2c07141ef8e2e49ac09e814121b1004e3a0854b014e004c39388f114060d6410c82b7128209f414f8273063208bc0f7827516ce0ab491787d5058a1b2c55e85df04c61594451924522de05042a7427584ea060a117c0a70e82152c00988f1056e250418c835904e6280c14f827d04321c9c017822f08ee20ac0d7422f8e4e152c13a81af808a0a5454288a112a60a4c8c490191f7e30e47bd401380260a020c1d01522da45c48bb91731f7613341af4013814e1d0412780e3002606bc0c18587050506be0538741049e038c009827b0a9600bc13a81af20fe07a48108fc7232a46342c78422835f0a0c022822f11da0b241418c2d035d0a568108fc7233630e47c1401387c600bc3968b2d10161f5448f87cf0832004a149c36b05d216342b28a0c8433280c14c829f06b21c9c05386b704321e9c149857b073220243c686f318221082149c6b704321e9c2bd875d01c6202c5118ad7061d0a460a18770850725748c34281a2ea1ab48b8427587c61ad440682e50e1e09d438f85150d0e19845a7420d86d2083213dc741014e093c2018af284eb0b5c38a42718b6217fa127c2b7053227ca123c04500822d4a120c0970fb508ee16a82a884730f843b6819901c507be01e81ee846b0da4119c01f0639)))) (q (q (ReplayFast.packedGroup 6 0x143a125c1a321bd090621c843b020108ee00c8477004a07644be86370ea908d635485cc83471a9c0d1403b80760104800423387fa297a118c06305f908be34c84dd14a108b6275851e844b004c5d642158be60952109c561000907fe00980750009075e27081d683fb0f3c1a2826a83df019c2c582e107d60ab205ac14706e2184455a84f9016907a609e8c6e83cb011c173850b104e04120f1c2a904160aaa0d4c38f0652400202fc01300bd068e14480668197004c1b480051476090c91a40798346032c009807500f1032e03a8013000200141738a8901ce04f406580130002001457b83bd21ee17ac04190fe819701d400980010d6a001457b83e305ce2bbc62380450e5a202432e87150e42138c1618b2b08d21eac2c0878d0196120a0d1c01300ea001418984b303c60ad417e81a301ce06a45bb801d002600145a2801321f23db47d28037097106a60098075000a013c15a8adb0352170c82441a38286004c03a800515120b14027847516ee00740d18a951f5202645009050834701d435684270345078e3d9801321e601d48bc416585ce2bdc083850b02ca011c3dc41e183c204f40a090b083c342ac09f912883bf200c1f68a89045a0a420e6c1470b3e12642bb81cd025d075e2638b850989073626185a48397158411e8066838b010c633417388f205ca0dccfb1012a40020afc807091d0496235812480e711ac2f2815f05560ab459782e500e504966238af7057e30da052c0a5024a1d240dbc731008a173425980750a8e081c00980e70bd6027c35886af10da11940db80b706e6157c214845309ca13a42c188810c5606e47728396836f09240d7c34d1379049605286af01b6461a052c6bd0e62004c00281af014a173462382e715ee102427a83bd024a11ac1ed80e306fa1eac3c8878d0b021fdc0db854722222f6c4ad41258026001435e81cb0a1643d2052c1af0a8e004c00286bd0e6212cc05285cd08d6311c1738af701ce0afc27a83bd07b62f64071837d0f561e443c685810fee256c88040a58966151c00980050d7a1cc42e68c4705ce2bdc073840909ea0ef45ec809f0396138c58e88fb0ed6029410081c5008e040409282c2838b027c00982b3042a07120e5c4ff0e2107160098f6c836f142c3c48106835f004c398926321ed06a600990fe8347004c87e414b83da18440a5419b83da00ac1a181c4832b03bc0918a7703a9060e581920104f22b14280890683031adc253416b8bea3e02079c01301cd036610380f301b2185a0b3c40b0fc505262f580ac8263004c232412d878a17b40a092410955040e21c86e481b3047c0238511020500a601480d8824f1ca492c410d81ee03f615b830104ad036614b80d901ef03dc15d827281ef08ec12d40d985360d42065d26f01b103060eb887280e3084403880c48177005451040a58bd606f2048c09106961cac49d8c0b07b60f3c0718b990f5e09440f040a387ce05240ec4091856e0a644b640598d6a0bdc36e871f096100f614f80910181004e01e81df00b2004c01e808d00d60a0202cc01300b200f403586f680b3152c05287cb007a051c23c8013005e01648f4806b030206dc47e82c9002600f403580a303d202ec07b812c8147059c009803d00d61d040a3808d005e06a40f481810ac60b3c0db926f11fa1b3441980a3097e16045f9919480b302943e5803d028e0234009802f187e08bc3a0806b01fa2d9c02d810d0196177c0c082c90b5a0164096412191ba237c262410d811a036c16b8bbf0c361424138864880b7066c02d40fd835202aa02dc1470d22016a074c57906b2309206dc47917c9029601e81cd0dee029401e814708f200bc00d8031039a06043a080a702720da420181cb0ac6128c00f81a30bc2025c2d640bba18609d47ce40ab811a08c2052c03d04ba00bc0a3808d08f23e9a035c57911e2280c0a880ab0e52092c20a8b7480c311e44dc403d80d62a94035803d057a030201ec06b007a07fc030907722a243048c3804101f90186035803d0e821f2c20180a503fe011c0098297045e01848ad90b720c245342f687190cfa07f427184a11216042408292bb23b610d409380db0dee2bdc2ae80bb22b102960238a5305fa141c112810880c301ac01e81ff0c1a004c0748bdd16ae01841b481e90ac62d5413b83331476230447e9245097a1544266858f22e101865ab818080bb0104119403d80c240648a8806b007a0174052916e807b461c80c803d218241dc07ec013231e0f1409e823310962572052c013231e461c03587cb0e8200bc0d4918903d625748c683590da5018607e806b00c210bc8a640618026456c03090b70bda40241179061143a1c6405284f105ca4552030c7cb0e8200bc02e81a922aa018413e8a030ded03f6035810d05fa03f2086c42f01d32d5c07440fd96ae004c0f482c9030204b42f4816f050101ae14e806b14ce04340908a370dee184c07e410d80d6299c639828314ce1bdc0a080fd94ce072c1b4818080d701ac0d78fbf1ef6007c009918f22a2430413d907680d700bc035801301fa078c0bf8b77026a28dc0f28013026a28dc0c18bdd005e06541b4825904fa099445192450aa21644086813103de05ac8c1410d83d209dc25b40fd802603f40d78bdd146e043430681e59ee6456c1278fb4821b28dc009802f0282060c1b4819504b2) (q (ReplayFast.packedGroup 6 0x18d42bf40898102022403f4085809211e40d180b908ee1bfc042408987621db2042c08100fe0e5405c80a100aa06644ce876d01d607b41da8487135227644ed85c9080a28a2040c07f08be115c05c80a507de2bdc02481a3042501fe02481a308ea024c235847508f2068c02480c9012602e423b8acf040e039c01280a100aa01fc15f8aef01120aac30f80050816101c4ed80c5135226f411f8633010a02044e3899d0b8e0e7c11940938396022a03fc01705ae01fc4d88093034640041019058819302fc06480cd81c604a415c8ae281930f8406482ac817301240d180b90425032621f85fa817302e40cc82a1021d02e60b381c70165022e00090e08113117c0b38aee80ff2bbc156843501c5012605281a3002e1aa435380250092115c233845f00fe022c0ff87ab01920ea41d683ab019a022405c878b020203640688766820311e423b876d040d03660ff8019055a0aa41f785f903a9034638182ec8173005c024802500fe022c06483ad0756023c250808902561eac1d4835d08ea07fc23c86a70b021dfc22d80b90db208841628b4b15cd033635486a705e902e623a800508f2006423b877f0f021db40b68b23017208fa064c7ab08f2005c00c86a908ea1a9c3c886690efe16ac2e885cb1681022e23c86a908ea1a9c04582550f2219a42d5828d0801022e1dc83bb021d01fe0528479034611d42d7838f00fe032403f8479034602941c7907708f211d42d780cc80ff41fc23c81a3014a0e3c23a85af00fe040c8af836901a226fa03fc479231901260528479034611d402485af071e01fc045810120fe4634052847908ea11dc082915f2366469c1b485e9138203640b3818d2401041605281038b1e26fc1b491588203029423c804903460e3c23a85af0192040c066d0730b1a26fc1b59060819311e423a8375137e16542c8916e8117029423c804900fe068c1c784750b5e001406489bf0202022c06685950b224572066c47908ea11dc7f09065019a419a080c475048e11dc06886bf0202040c0a0858d0e96420c04e8fe4820711e483b41018d7e11e423a84770b2a164409c91a5204a02743a540d188f241fc8c684750b1e45da064c47908ea11dc06480d106d61e1c1b4815921123fa4350909a81a311e423a847722b20dd44888b3920ca0336831893920e1032623c8475119a022c1b4907e811711e423a83f920dd01fe0ff807f0116059c581408b80fe07fc22a86a480ff07fc03f83e5029d01fe0ff811f002e01fc0b3810480ff07fc03f853304f101fe0ff847508ee022c03f879d09ae09e2045c01908ee1184064818909ad01fe37781ff00fe068408f80d10f66068c0528049071e11dc353805501c60b6c183830b0e1e07b40c1823b06b61f1439d811b074a268c4d0825f134901fe08f8ae28093029423c81a3002e1aa423a86a700fe01240458005023e4804080821b071219ac54481a3014a0e2408f8019004a040c066408b809201fc05284790346005c00c86a908ea1a9c01280750116047c900810104360e24081866b019b056c57d846b01c5022e02480a503460064045838903da2a2a045c075009201fc23c86a908ea1a9c0128325011603340f34103820607d41c0410388f21aa423b86a70205033623c80190d5211dc35381f303a6075420480cd0c6e040e30b85b30cbe1e52045c4790d5211d4353832500ea012403f801908ee0f84045404980fe040c00281ff0091040e23c80170d5211d4353811f1606040412084430cd50126052807f0206039c35486a7009211d423b8479040e1d940c882ad15de0fbc21b878d0f2a173c2d5866717be26ec4d889c113ba273c1b4816082071a9c3548191055a2bbc1f784370f1a1e9c273407f814a068c012816703fe01fc05f82d702061a8c571410388f2006435484750d4e0bfc15280e3087210fc220810282cf009420182bf02ce0aaa03fc47708f2081c35380e70d5211d40bb82ff054a0afc07182d70872110403f879515ae1dfc2ae847109ae06dc4e289db139e275c4ee89c90f6e1b8c1df417785562f042058407018a001423b8479040e05dc07341b788f211dc5ef417788f2006423b816d061a0962081c1770205056e0f988510fc502960d18017046a092c127815b014a047c1208889026f006435482d504160cba052c0e7026e2d9423a847903fe11dc591820706ba4a741c889b1014a080c80a40a588f211d423b8fe5210a420c043813f014a421a09bc35d026d06461568aef055210c437d413783fe001423b80e708f2006409b90771fc6420483a8087127241ec039907e826f11e40ff847717ba081c35486a7026e40648bd84ed040606444d88049231904de09b847903fe11dc5ee820708ea091c2c789d5130a16bc4d88203202e027c8f881b72039056e12786a900320cc4264832d002e00941ed80e302520ae406282a902b630a2127c34108ce092c23b823501ce11e400c86a9065a0cbc1d583af04a200140ff8207049e09665ef823f937a26d411f89b6849f07fc354826108c9092e11a80e70496068c800847708ea11e482c912f225a137c895424b849608d4127845908c2119c2018b02849f0064354824f065a09461288255875a0eac08742518862009423780e308121f8a127c11f002e101c12788f917ae038a127c3b30762043a120c0170481092e12581a3022a) (ReplayFast.packedGroup 6 0x648568041016644c2020cba914ce005a00cc00f20023dc401a808d225e04ec8988fb1032e264c89c89ed10b1005600884750ac2488486f4011817a01042b0806308f6005402080bd01160314068858f01ae151c0a2913100321adc2a5838f174216bc008912d09b6264c6794011818a018c23d80d10a8e16bc05e8041226e00542c780432266035c0a28011026a071426c88130c3a44e4347913501fa077c100893701ee06a48564019808202f40688063002a031489980d7003204d403b8b83245e187489a8727037e44e426c913680ef02f4068801500c603142c78043008244cc126890280c7010405e80d1028a44ac0319139226201dc4814063817a010489586b9145e005a00ac143008202f45d480bd0082034400a912b215a035c008823d014e018c5c18741141e44c415b807b165644e2031c0c501a202f402080152256163c05190ac802b010406880bd215a1ad40628145002a018c118912d1ee2256401a85e30d6601a62a587d28083010493480690026034400a808f000a43cc35c8143213e25644b990f4811f01d40a182c101ae04d402080c506d22284905831f078a1d82020c143008201a400980d1002a04d4047800521e6427c35c897321ea17ac04f80c8811f035c062836901a225a400982450ec22c1c066404181a2035c0628369026a230418f8a3b07e60104009826712d20bbc20f839d048639d473885691d160cfc39d846480d3035c06283690026034409a80d923a248d403488c114760c7c0658243077a2bdc000406984fa0b1406280d10b1e035c1b48041002a004409a926f0fea22943cd817503161284271820101ca063c0348109011e3d4a06cc0c501a2163c06b8369008204d445188a124de1fd4922920b114a1e6c0c381750c9e154451d88c70b7e148c32886250e9a23ac1cb40d7828a2e8c05e8013028a4492068c1470a2e034405e912e81a3004c87b40cd8dc22cf423240c78e4a04b2062c0150022044c009859720b102fe1ba8595022d02f65b78066812344c4357861d21be024489a40b39f621f4c25c40a58b1a028e32c854b0103264c8984007800e44c203dc0d1078a11dc2f6813f00f644cc0b29001143a416203dcac10a5644da03bd125078a17b4356913508ea2a0489b85a920b1001e00e80d1000e2e92038c14d089a15e402b834d04d101be5d5828b03de04840378b1f042a0aaa037c6bb05161b641f58aff08c500ce57f86d8804b04e40a09076802f187489a400f801e01c40f6802b004a03ac3b6801706762a241eb83ed080620fc2fd83530c0203d42bf80c70d32135a00bc02501d6005c31e857d01460f2200bc00f00de003c01280eb002e02941f083d50eda0af415c80bd01c5005e00b802501d6003c03881ed0056050c3a9803301b101be1e4807b09ad005e012876d01d6003c03881ed0286005c042892f017e01bc1f08077020215fc1a980cc80ef1a1c31a89fc804b003c038814300ee005c042892f004a066419d80bf010201ba03bc00f00e207b4015814300ee0cec01989fd0c2e113c3a98694814b01c441f85fb0c6a0fda03bc14301ae01dc06282b9054617740f680ef07da08dc05980a50bf503be0a18b4501ae01dc06282b90546003c03881ed005603bc22786950c6a185c34584d701f2031a077c14301ae01dc06282b905460afc2ee81ed107e07541f0821d01c602961d9819d158a2d1401580ef018e02940e1812f0a7a1b7a077cb45024603bc25880f1062d03e62ee8071089e12c436f83110db9031600781ed0056050c1e4807b018903c635386dc81af003c0f6802b02860af41e4807b004a031626b80a58d2218f434a407783da00ac0a1806702322eac15e80250e7d003e0f6814300ee003c41f81d506de10d43378228801f01dc305800f039e1512007c5fb07c2050c136807718ca029415482bd0572003c07180c500a6133c0ce80eb0af61192062c5fb07c2050c13680a505520ae407182bd047202f61a98464814b17ec1f0814304da01dc1528ae307920c0c29a80e304720d4c129846480ef050c3d88c6500e207b40158c3f0a7201dc22580a50bf602f4078848c814b03e446782ac80e307b40158143042201c4308814b00ef075407d836e80e300ac0f68143042201dc2bb857300e20654062857901470af4232407180ee150405181ed00560af40388256814701dc2b98577005607b4019812f00f60af42a0807681030ae40d3407b95c614fc1e440778056084403d854b01ae0204075867102a2050c39485d7067a2b141d980770cbe023438d85b080f701ec0f6814307ce028c05285fb0cca0ab463280f90d010406348868901b3185c4fe406f83da00ac0a1883f0bf6199430b86910c6a18dc07580c700de1a52052c1ed028625941f380a30bf6199430b86350c6e03ac56283c907660d1415c80e30cae2a0a03dc73703da0f7423c8a95014a01ea06bcac501d60ecc23c8a950336077495e8407098103463569134804b050c571806f004902060ee814303da2b1422a84070101032647e924510cd02e604f8a78814b0f442ac83e706821bec260408981c60ae40f14085802e087a012c025002e006a040c1d901ae074a00bc54b002d01fe03f913b09de44f203fc4f109da450200bc049034611d4049807f03320214040807f002e0094044808f08f21db407583530ba6))) (q (ReplayFast.packedGroup 6 0x1ea017c07f02f1009e00782b2802b00bc00a847920fa049c017801520fa001c0188045004e004c83d8a19013e0264073800f1f2d00be358802e802b001c0098465002a05c4643802e802b0054003802f004e004c24d809f0132039c017800f0c29005600e8479007201dc0178027000e004c00a8b87035a119200ac007005e01d401384b3011a31845e5800f0e5215e405e8014807311cc017c02f0e52001c0098039008100be017800700260014020800115ee0ef402280db00860da409c805d01aa0c7c13e926f1176253c0bd86b50409010e0038013209100be0038013005e43a2020c08d000e004c879402f800e004c046802f00670004879402f88f21cdc92c4027800e004c0188033005e00140138000805f00cc003805f002600bc0fe80af00ae1192017cc8708f2005c2958007006600bc00b80c50c2219c4028858100be00c401e86bf170e0dac020822b2339010605481eb218900f6003803b80261b82017c313006611e401780bb007a03fc00b803303f60734003805f018a19c42bc80cd0f0200ea01ec03308f20c4c01780bb000e017c0188045007a031433886110b02010486590c51ed614ac13f90c906d62c5c5424041806600f406285df062600bc2bc8729006211e405d800700260acc020827f0c2a04f4003805f008a07a404b8837116e20f4111835d058a468c03182ac808311e405d800700260acc01880451e9614ac0f48f82807b11e405d800700260acc01e80070062011435880611f8a07a48cf403d800e00cc189802f00be00c400986b103e2277c03090c7233e14941b84033891e00ca01dc69102fa1eb42094033800e004c87a4031800e004c046815721e500be003805f0026311c57b82e70182142c0838409240206ca016c163002d00a61e783db0111005e0988006802b15b44e980a2800f001c00b8c31002e0d641a78007005e2eac1aa80e305ba00540f78006802b2b9462483870029005e0338006802b005414586bb068e1ed41178990802b00cc57f87b514a1001e5d4803b005200b40358017000e005489680a1006201048999131132620b42c6803d226d01060218006806302843e98029005a01ac0038015225a44cc275897720b100a601481db008100b60178015225a026404e9001002e00a449b8fb100a600b2014d0ad175200bc0358007002a44b40148981200200c489c8ba90a96032c0864029802a44b40358017175200c489c854b000e1f4c014808a8063001c01880730087010c82c4031802a44b4003806b00de00c40018093002e029c03480a50f66081c2f4805b010a01fc040405ba25a17a423d805b097e01c447d406980d2024a053c0170126152c01880150f66081c896806b0bd2001c05291370e4a21b4040c4db01022722052c0a52159024e07386b3034a01ac0038015225a01fc045d00109be4162039c06f006207840358007002a44b4061900100e6027c05c80e7057a311c8598acb207101ce035806f0062078400a912d000e17a400b883706e61634038d125215a031c89b406f802e2ea40178a7e80d700c48974007802a001c8954041814e09ba018c08d225600c423c8127002d00c60468093006203b430e804080a70d5c10440318c3a44d40299133215a0054896809f08f22864018807a80a702340494027820e01fc0f2401580a60054625802700de041c30e913500d6084a037c053002a312c04685610c3a022c020c06b2269009e03980151896014c0b9806f0082009c05580d2804f0054029802700e2005a055c0151896014c0b98041088e02bc039806f036603a402980168083005406d8053002a01cc02080cd002d01be0b980ab00de02d2020c173011a1a4434c8689008202d40eb40cd811a03142e2867080e70054029854b00e605cc109407380a600542a5808d00e6041c049407380a6152c1094011802201ca065c011043103260088b76818b00440c940bd8022055205dc01116b502ce0088322815f004461940a380221a6a048c0111105023e0088a52810b0044453407f8022021203dc011244101de00891e88037004400d4015802a014c897406f8d0e1a2c3058ab2802b014c00a4033850e1aec019405380de019a00ac011002a28840484015a24a004403d8077028211dc00a912b00fe006c30e913507420aec15b852b126e44dc0718909102e41645d08a1506360ef419982ad16aa0b8c029407f805e01da03dc01100ee00c423b922080ef15840028165002a022a032c09f0291018e392818080b701fc617404983fe408a020c02700b500d600982cc8033004c0244015802202348978007002a177c1b784c70e26138c2659001003244940e5814121be2ebc7b8803505520b1406e803b8a963ec201ac2af057a21647d840198022177c51091390bda019485640158082004435c897320022ea45d787d3037202348978015226e0a3c82c401588ea2a0400b40078d724164008912d011a11d400a800711b2491c89c86ff006a00645a29000806b004405786b28033004404e808d225e23647b8803508ea06142b791370dda44ca003c0111f6244b423a801900c63dc401391e90ad600ec8568007011a2d8c8974063802244b404c808d225e04ec01a801f14421bfc2424019a25a3ec4046912f027600c405d804b22723dc40cb9130802b44b4046912f05fa3dc401a8015009e) (q (ReplayFast.packedGroup 6 0x54005800700ea000c5ef86af001e005c004917d05823b8477283c5002200c401d82fd1ef9000e0018017001e002c003800d007606c40da400d8016003404d800700ea06840bf8b86801b1abc3588003000e01d400b800b001e04fc0d0801f007605fc01583d30f420034460896f1226006c48280190b6e054a00dc477000e01d4009801a803f11dc35786b10006001c03a800f002e002c09f8013008a161c56c87a1122625c43c288c10b06006400dd1a30a5607c200cc00f002e002c2f683c5120a04cc3e0862d0239004600b800b078a003c2f68007000606c4022813f013e114c0d5855f016e067c41b89290b6e18ac4b7876b04861efc0de820f1079000e00380750026004400184968023010c011800700ea005c007800b00063f2403f80492102004410691848007005c005800f027e0f1435885ed0046000c35782490266230445e87fb12d606ea00bc009000e004c5d1400f802a00bc003400b8016008400c400b802e006c003800b003e00ec35b87a7001e0da42c788631176242c1e68a3a801f002c35b8725245e01440078007003e00ec022801b0282006403a90810ace41d47cb8b6920f1007e1e0800a8037006c00cc0070026002c84f8015000e004c87b800921d20504002800f003e00ec047804f00321b0c7b68973006e43d40e88079090a17a4880401f802a0024003801321d243dc002800113ee2bdc0b29101077a43d444390488017005400480070026002c00290f7213e43fc874800f003e43d403c91010bd2009401d80011162020a012c015000e004c87b800921fe007c87a90e900f244042f481d100323164824401f802a0024003801321d243dc0028587128a00ea005c00b00370024643400b807a006c0288015000e0dac004825d003e00ec00580bb071e16bc4df858d0b2a41da005c015000e003c00f803b00520114005827f1ef63d2c7bc814101320f4a005c00f003e00ec0148015000e011454288a12416228c03a802507a6473c1de8af700163dfc8bf81f91f85002e0038045150a22844a9836b004e1634256800b2309009e00a8027231d00a600a80070b0e145a013c21720ed007e036894500fa023c003807500260ad48c28f7922fe00dc13f8a851142254c0859074803700f400d803b011e1d840078015000e31cc013800707a61abc80d80950c29006e00f803d00a2001c022800f00360f4c0148587052900a600a9019012a3efa013c1410a2d007e003803d00da014401d800f008a033c1e9801b82820082004c02d0011006623a801d004e012c00d401189be4202004c007002600240028b87002a00e400f800718a6005c39585cd17ba0144008803b008a026c00c8981015a460a00cc01f002e00a435a8007007e006401a403f802a00e400f800718a6005c39580290b9a2f7402886b50022004c004800500760114276925100320b1a01cc0150022007c00b872b00521734028813f000e314c1038bdd00260024002803b02be00e44958249035e14aa01cc225000d00a600f8011001200ec62980292046405c80e8acb1fc500a600a801f0022005c003803b18a605740288bdd005217d41ae9075010e41ea014c71902de13c48bf401f8022005c395800700260024002803b18a611dc0ae80b3077a007c2fa835d0a5600a48118fed204240742f6813f158100a6003803d0b1a08ac2ad401f807e005a008c0150012001c009851700090026004803b002200a4003801308ca005400f8007008a004c395804121ee43d487c85cd0071010600a8517000e09fc00f8007008a04542fa83e706ba014491a8c51114500a60048011003e001c01d804500260594000827f0052005c0ae85f506ba48d44518c510ec100a6003801302ca0004010c0150a2d004600a803b000e004c00881650002145c003801302ca000430a8165001e070401087310bca00a2010c0070026000402283f1008202c463c8169036a255405f40118012015401d800700260044010804700021ad487c86ad003243f2008c015000e004c1428009000e00ec022801300220104026800121ea43fc57b806507ce03ca026c00704fe31e424780e1036900460038045002601042f2804d0c2a119424781c9002201440b481c1045901360038013000204947d24041800e314c009811080130c4c00480410099014607980068083010405d404d809a001a014c02901650136009889d1ed9011e00982b280831794020813715de11b41564043811e00ee02180068063027c09f8037004202dc22987430abe0f4c56e85210b6e194c315859a8013001c0048015005f004c1424009802600c40fb803b0026010c017800921d201d48ad40098f66002458084e31ee6455402386b505ce0be438a402f8b1a01140098c53009a03cc2f58b4d24a2475401784e3121a25ac0b486b515ee0b9c113404d98a6004c1f38af700020b0458083e715ee01047bf402f808a004c032802f1f09010e00984d2808308d464040398972039a018c031007211dc021804d008202ec7bb404d802a11dc05d8f7a808711dc05d8f7280831634022805f002611dc0b2800119023e147bf8041016204ec7b1404192aa12b4358835d02d500c623b80bb08ee3dc40188066807311dc05d8f82805731c4003401988d600ac39585f5069a0454586809108620f3c00c80e30f5e0eac02c4031809a) (ReplayFast.packedGroup 2 0xe004c00580170006001400490f500f2027c88083c5001a000401d80c9003a2b74824400d802e002c00180070026002487a807922020f1400785eb000a01f401d80df2091002600380130006001400581a100be05940bf80328007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40780 : (runProg 6 (evenMask 217) (s40780,get4 s40780 0) p40780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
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
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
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
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h34 h50 h69 h74 h75 h85 h98 h116 h117 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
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
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s40780 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3233,(R (R Z7097 u34 34) u98 98),(R u1 Z3 1)⟩,⟨Z724,Z4779,Z724,Z724⟩,⟨(R u32 Z1533 32),Z5293,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2331,Z6138,Z2331,Z2331⟩⟩,⟨⟨Z184,Z3445,(R (R (R Z7361 u34 34) u75 75) u98 98),Z184⟩,⟨(R Z1014 u52 52),Z4947,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5480,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u48 Z2466 48),Z6388,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨(R Z347 u69 69),Z3671,(R (R Z7530 u34 34) u98 98),(R Z347 u69 69)⟩,⟨(R u96 Z1232 96),Z5057,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2013,Z5692,Z2013,Z2013⟩,⟨Z2821,Z6576,Z2821,Z2821⟩⟩,⟨⟨Z524,Z3881,(R (R Z7745 u34 34) u98 98),Z524⟩,⟨Z1397,Z5189,Z1397,Z1397⟩,⟨Z2189,Z5860,Z2189,Z2189⟩,⟨Z3041,(R (R Z6845 u34 34) u98 98),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u48 (R u32 Z3283 32) 48),(R (R Z7135 u34 34) u98 98),(R u1 Z38 1)⟩,⟨(R Z771 u75 75),Z4843,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u32 Z1575 32),Z5330,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2347,(R Z6242 u75 75),Z2347,Z2347⟩⟩,⟨⟨Z247,Z3503,Z7403,Z247⟩,⟨(R u116 Z1035 116),Z4973,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1818,Z5545,Z1818,Z1818⟩,⟨(R u112 Z2485 112),(R Z6430 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z382,Z3756,Z7565,Z382⟩,⟨Z1281,Z5073,Z1281,Z1281⟩,⟨(R u48 Z2032 48),Z5714,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u116 Z2873 116),Z6626,(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z618,Z4128,(R (R Z7767 u34 34) u98 98),Z618⟩,⟨(R u32 Z1426 32),Z5211,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2223,(R Z5966 u75 75),Z2223,Z2223⟩,⟨Z3075,Z6946,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3328,(R (R Z7302 u75 75) u118 118),(R u1 Z102 1)⟩,⟨Z897,Z4909,Z897,Z897⟩,⟨(R u96 Z1607 96),Z5360,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2387 112),(R Z6284 u75 75),(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z292,Z3560,(R (R Z7446 u34 34) u98 98),Z292⟩,⟨Z1138,Z4999,Z1138,Z1138⟩,⟨Z1899,Z5585,Z1899,Z1899⟩,⟨(R u113 Z2614 113),Z6506,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3826,Z7608,(R u1 Z426 1)⟩,⟨(R u74 Z1336 74),Z5110,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2073 112),Z5746,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2959,Z6700,Z2959,Z2959⟩⟩,⟨⟨Z647,Z4496,(R Z7824 u118 118),Z647⟩,⟨Z1476,Z5249,Z1476,Z1476⟩,⟨(R u48 Z2254 48),Z6048,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R (R Z6996 u34 34) u98 98) u118 118),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z157,Z3394,(R (R (R Z7343 u34 34) u75 75) u98 98),Z157⟩,⟨(R Z957 u17 17),Z4931,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u96 Z1649 96),Z5391,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2429 112),Z6324,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z315,Z3620,Z7492,Z315⟩,⟨(R u85 Z1187 85),Z5028,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R Z1976 u98 98) u118 118),Z5658,(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,⟨(R u50 Z2745 50),(R (R (R Z6549 u34 34) u98 98) u118 118),(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨(R u74 Z500 74),Z3862,Z7710,(R u74 Z500 74)⟩,⟨Z1368,Z5145,Z1368,Z1368⟩,⟨Z2134,Z5826,Z2134,Z2134⟩,⟨(R Z2997 u114 114),(R Z6768 u75 75),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z680,Z4720,Z680,Z680⟩,⟨(R u85 Z1506 85),Z5268,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2302,Z6098,Z2302,Z2302⟩,⟨Z3167,(R Z7057 u75 75),Z3167,Z3167⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3248,(R (R Z7118 u34 34) u98 98),(R u1 Z9 1)⟩,⟨Z738,Z4783,Z738,Z738⟩,⟨(R u96 Z1547 96),Z5302,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2335,(R Z6150 u118 118),Z2335,Z2335⟩⟩,⟨⟨Z188,Z3451,(R Z7368 u75 75),Z188⟩,⟨Z1018,Z4951,Z1018,Z1018⟩,⟨Z1798,Z5508,Z1798,Z1798⟩,⟨(R u112 Z2473 112),Z6398,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z352 u69 69),Z3680,Z7537,(R Z352 u69 69)⟩,⟨(R u96 Z1241 96),Z5061,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2017,Z5696,Z2017,Z2017⟩,⟨Z2831,Z6592,Z2831,Z2831⟩⟩,⟨⟨Z534,Z3886,(R (R Z7750 u34 34) u98 98),Z534⟩,⟨(R Z1407 u75 75),Z5195,(R Z1407 u75 75),(R Z1407 u75 75)⟩,⟨Z2200,Z5867,Z2200,Z2200⟩,⟨Z3045,Z6861,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u112 (R u96 Z3309 96) 112),(R Z7153 u118 118),(R u65 Z64 65)⟩,⟨(R Z775 u75 75),Z4862,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1579 32),Z5342,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2352 48),(R (R (R Z6254 u34 34) u75 75) u98 98),(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z260,Z3512,Z7410,Z260⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4978,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u116 Z1852 116),Z5560,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2518 113),Z6438,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z391,Z3761,Z7581,Z391⟩,⟨Z1299,Z5077,Z1299,Z1299⟩,⟨(R u48 Z2044 48),Z5726,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2927 113),Z6644,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z626,Z4172,Z7775,Z626⟩,⟨(R u96 Z1440 96),Z5224,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2236,(R (R Z5992 u34 34) u98 98),Z2236,Z2236⟩,⟨(R u116 Z3086 116),(R Z6954 u118 118),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3337,(R (R (R Z7310 u34 34) u75 75) u98 98),(R u65 Z117 65)⟩,⟨(R u50 Z903 50),Z4915,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u32 Z1629 32),Z5366,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2401,(R Z6292 u75 75),Z2401,Z2401⟩⟩,⟨⟨(R Z296 u69 69),Z3572,(R (R Z7451 u34 34) u98 98),(R Z296 u69 69)⟩,⟨Z1165,Z5004,Z1165,Z1165⟩,⟨(R (R Z1923 u69 69) u117 117),Z5603,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u116 Z2660 116),Z6524,(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨(R u65 Z449 65),Z3830,Z7616,(R u65 Z449 65)⟩,⟨(R u74 Z1341 74),Z5130,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2084,Z5785,Z2084,Z2084⟩,⟨(R u50 Z2964 50),Z6712,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z654,Z4604,(R Z7846 u118 118),Z654⟩,⟨(R Z1488 u21 21),Z5255,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2261 48),(R (R Z6064 u34 34) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3147,(R (R Z7000 u34 34) u98 98),Z3147,Z3147⟩⟩⟩,⟨⟨⟨Z161,Z3424,(R (R Z7348 u75 75) u118 118),Z161⟩,⟨Z967,Z4935,Z967,Z967⟩,⟨(R u96 Z1653 96),Z5405,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2433 112),Z6342,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z322,Z3647,(R (R Z7512 u34 34) u98 98),Z322⟩,⟨Z1191,Z5033,Z1191,Z1191⟩,⟨Z1988,Z5666,Z1988,Z1988⟩,⟨(R u50 Z2751 50),(R (R Z6554 u34 34) u98 98),(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨(R u74 Z504 74),Z3868,(R Z7724 u118 118),(R u74 Z504 74)⟩,⟨Z1374,Z5152,Z1374,Z1374⟩,⟨(R (R Z2158 u10 10) u34 34),Z5830,(R (R Z2158 u10 10) u34 34),(R (R Z2158 u10 10) u34 34)⟩,⟨Z3006,Z6779,Z3006,Z3006⟩⟩,⟨⟨Z695,Z4751,Z695,Z695⟩,⟨(R u85 Z1510 85),Z5272,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2312,Z6110,Z2312,Z2312⟩,⟨Z3182,(R Z7066 u75 75),Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3256,Z7125,(R u65 Z21 65)⟩,⟨Z742,Z4820,Z742,Z742⟩,⟨(R u96 Z1557 96),Z5306,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2339,Z6160,Z2339,Z2339⟩⟩,⟨⟨Z192,Z3456,(R Z7380 u75 75),Z192⟩,⟨Z1023,Z4960,Z1023,Z1023⟩,⟨Z1809,Z5529,Z1809,Z1809⟩,⟨(R u112 Z2477 112),(R (R Z6410 u34 34) u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z359,Z3704,Z7545,Z359⟩,⟨(R u96 Z1247 96),Z5065,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2023,Z5703,Z2023,Z2023⟩,⟨(R Z2836 u117 117),Z6600,(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z573,Z4068,(R (R (R Z7759 u34 34) u98 98) u118 118),Z573⟩,⟨(R Z1411 u75 75),Z5199,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2205,Z5883,Z2205,Z2205⟩,⟨Z3049,(R (R Z6891 u34 34) u98 98),Z3049,Z3049⟩⟩⟩,⟨⟨⟨Z88,Z3320,(R Z7164 u118 118),Z88⟩,⟨(R u48 (R u32 Z796 32) 48),Z4880,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1599 96),Z5347,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2362 48),(R Z6262 u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z265,Z3528,Z7416,Z265⟩,⟨Z1114,Z4985,Z1114,Z1114⟩,⟨(R Z1866 u98 98),Z5565,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6446,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z404,Z3776,(R (R (R Z7592 u34 34) u98 98) u118 118),Z404⟩,⟨(R Z1306 u81 81),Z5083,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u48 Z2050 48),Z5733,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2934 113),(R Z6676 u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z633,Z4236,Z7792,Z633⟩,⟨(R u96 Z1450 96),Z5230,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2240 u75 75),Z6020,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3101,(R (R Z6961 u34 34) u98 98),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3357,(R (R Z7315 u75 75) u118 118),(R u65 Z130 65)⟩,⟨Z926,Z4923,Z926,Z926⟩,⟨(R u32 Z1636 32),Z5374,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2405 48),(R (R Z6310 u34 34) u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z300,Z3595,Z7459,Z300⟩,⟨(R Z1172 u21 21),Z5014,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R Z1950 u34 34),Z5624,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u116 Z2672 116),(R (R Z6534 u34 34) u98 98),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R u74 Z488 74),Z3854,(R (R Z7690 u34 34) u98 98),(R u74 Z488 74)⟩,⟨Z1348,Z5137,Z1348,Z1348⟩,⟨(R (R Z2109 u33 33) u57 57),Z5807,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z2979,Z6735,Z2979,Z2979⟩⟩,⟨⟨Z663,Z4644,Z663,Z663⟩,⟨Z1498,Z5259,Z1498,Z1498⟩,⟨(R u112 Z2275 112),Z6074,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3155 u117 117),Z7015,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨Z173,Z3430,(R Z7352 u75 75),Z173⟩,⟨Z979,Z4939,Z979,Z979⟩,⟨(R u96 Z1657 96),Z5417,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2437 112),(R (R Z6361 u34 34) u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z332,Z3656,Z7521,Z332⟩,⟨(R u32 Z1209 32),Z5042,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1996,Z5672,Z1996,Z1996⟩,⟨Z2795,(R (R Z6560 u34 34) u98 98),Z2795,Z2795⟩⟩,⟨⟨(R u74 Z508 74),Z3872,(R (R (R Z7736 u34 34) u98 98) u118 118),(R u74 Z508 74)⟩,⟨Z1378,Z5164,Z1378,Z1378⟩,⟨Z2165,Z5837,Z2165,Z2165⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z6808 u34 34) u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4769,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1519,Z5280,Z1519,Z1519⟩,⟨Z2316,Z6118,Z2316,Z2316⟩,⟨Z3207,(R (R Z7085 u34 34) u98 98),Z3207,Z3207⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3262,(R (R Z7130 u34 34) u98 98),(R u65 Z32 65)⟩,⟨Z749,Z4824,Z749,Z749⟩,⟨(R u96 Z1561 96),Z5317,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2343,Z6168,Z2343,Z2343⟩⟩,⟨⟨(R u1 Z201 1),Z3467,(R Z7395 u75 75),(R u1 Z201 1)⟩,⟨(R u116 Z1028 116),Z4969,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1813,Z5541,Z1813,Z1813⟩,⟨(R u112 Z2481 112),Z6418,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z377,Z3716,Z7551,Z377⟩,⟨(R (R Z1276 u17 17) u57 57),Z5069,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2027,Z5707,Z2027,Z2027⟩,⟨(R Z2861 u52 52),(R Z6612 u118 118),(R Z2861 u52 52),(R Z2861 u52 52)⟩⟩,⟨⟨(R u74 Z605 74),Z4092,(R (R Z7763 u34 34) u98 98),(R u74 Z605 74)⟩,⟨(R u32 Z1419 32),Z5203,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2212,Z5951,Z2212,Z2212⟩,⟨Z3055,Z6932,Z3055,Z3055⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3324,(R Z7294 u75 75),(R u1 Z92 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4903,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1603 96),Z5355,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2377 112),(R (R Z6274 u75 75) u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z287,Z3536,Z7440,Z287⟩,⟨(R u85 Z1124 85),Z4994,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1893 u33 33),Z5577,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6498,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨(R u1 Z420 1),Z3822,(R (R Z7596 u34 34) u98 98),(R u1 Z420 1)⟩,⟨Z1316,Z5092,Z1316,Z1316⟩,⟨(R u112 Z2065 112),Z5742,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2942,(R Z6686 u118 118),Z2942,Z2942⟩⟩,⟨⟨Z640,Z4384,(R Z7811 u118 118),Z640⟩,⟨(R u96 Z1457 96),Z5234,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2247 48),(R Z6038 u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3115,Z6990,Z3115,Z3115⟩⟩⟩,⟨⟨⟨Z152,Z3385,(R (R (R Z7322 u34 34) u75 75) u98 98),Z152⟩,⟨(R (R Z933 u81 81) u114 114),Z4927,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1645 96),Z5379,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2409 48),Z6316,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z308,Z3616,Z7472,Z308⟩,⟨Z1181,Z5018,Z1181,Z1181⟩,⟨(R Z1972 u98 98),Z5649,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R (R Z6539 u34 34) u98 98),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨(R u74 Z495 74),Z3858,(R (R Z7695 u34 34) u98 98),(R u74 Z495 74)⟩,⟨(R u74 Z1353 74),Z5141,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2128,Z5816,Z2128,Z2128⟩,⟨Z2991,Z6745,Z2991,Z2991⟩⟩,⟨⟨(R Z669 u69 69),Z4700,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1502,Z5264,Z1502,Z1502⟩,⟨(R u112 Z2285 112),Z6088,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3163,Z7033,Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z177,Z3436,(R (R (R (R Z7357 u34 34) u75 75) u98 98) u118 118),Z177⟩,⟨(R Z986 u81 81),Z4943,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5466,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2461 48),Z6368,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z343,Z3665,(R (R (R Z7526 u34 34) u98 98) u118 118),Z343⟩,⟨(R u32 Z1218 32),Z5049,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2006,Z5682,Z2006,Z2006⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6568 u34 34) u98 98),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z513,Z3877,(R (R Z7740 u34 34) u98 98),Z513⟩,⟨Z1385,Z5183,Z1385,Z1385⟩,⟨(R u74 Z2172 74),Z5855,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3031,(R (R Z6840 u34 34) u98 98),Z3031,Z3031⟩⟩,⟨⟨(R u74 Z714 74),Z4773,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1523 32),Z5288,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2327,(R (R Z6130 u34 34) u98 98),Z2327,Z2327⟩,⟨Z3222,Z7091,Z3222,Z3222⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3234,Z7098,(R u1 Z4 1)⟩,⟨Z735,Z4780,Z735,Z735⟩,⟨(R u32 Z1534 32),Z5298,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2332,Z6140,Z2332,Z2332⟩⟩,⟨⟨Z185,Z3446,(R Z7362 u75 75),Z185⟩,⟨(R Z1015 u52 52),Z4948,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R (R Z1791 u33 33) u51 51),Z5487,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u48 Z2467 48),Z6392,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z348 u69 69),Z3672,Z7531,(R Z348 u69 69)⟩,⟨(R u96 Z1235 96),Z5058,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2014,Z5693,Z2014,Z2014⟩,⟨Z2822,(R Z6582 u118 118),Z2822,Z2822⟩⟩,⟨⟨Z525,Z3883,(R (R Z7746 u34 34) u98 98),Z525⟩,⟨Z1399,Z5192,Z1399,Z1399⟩,⟨Z2191,Z5861,Z2191,Z2191⟩,⟨Z3042,(R (R Z6846 u34 34) u98 98),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u48 (R u32 Z3284 32) 48),(R (R Z7136 u34 34) u98 98),(R u1 Z41 1)⟩,⟨(R Z772 u75 75),Z4846,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u32 Z1576 32),Z5332,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2348,(R Z6244 u75 75),Z2348,Z2348⟩⟩,⟨⟨Z249,Z3505,Z7404,Z249⟩,⟨Z1036,Z4974,Z1036,Z1036⟩,⟨(R Z1843 u52 52),Z5546,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2487 112),(R Z6432 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z383,Z3758,Z7566,Z383⟩,⟨Z1284,Z5074,Z1284,Z1284⟩,⟨(R u48 Z2035 48),Z5715,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2890 u118 118),Z6628,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z620,Z4136,(R (R Z7768 u34 34) u98 98),Z620⟩,⟨(R u32 Z1430 32),Z5212,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2226,(R Z5968 u75 75),Z2226,Z2226⟩,⟨(R Z3077 u52 52),Z6948,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3331,(R Z7303 u75 75),(R u1 Z103 1)⟩,⟨(R u50 Z898 50),Z4910,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1608 96),Z5362,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2388 112),(R Z6286 u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z293,Z3561,(R (R (R Z7448 u34 34) u98 98) u118 118),Z293⟩,⟨(R Z1147 u118 118),Z5000,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1919 u69 69),Z5586,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u113 Z2615 113),Z6508,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3827,Z7609,(R u74 (R u65 Z437 65) 74)⟩,⟨Z1337,Z5127,Z1337,Z1337⟩,⟨(R u112 Z2074 112),Z5749,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u50 Z2960 50),Z6704,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨Z648,Z4512,Z7827,Z648⟩,⟨Z1482,Z5250,Z1482,Z1482⟩,⟨(R u48 Z2255 48),Z6050,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z6997 u34 34) u98 98),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z158,Z3395,(R Z7344 u75 75),Z158⟩,⟨(R (R Z959 u17 17) u51 51),Z4932,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u96 Z1650 96),Z5394,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2430 112),(R Z6332 u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z316,Z3642,Z7493,Z316⟩,⟨(R u85 Z1188 85),Z5029,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1977,Z5660,Z1977,Z1977⟩,⟨Z2748,(R (R (R Z6550 u34 34) u98 98) u118 118),Z2748,Z2748⟩⟩,⟨⟨(R u74 Z501 74),Z3863,(R Z7713 u118 118),(R u74 Z501 74)⟩,⟨Z1369,Z5146,Z1369,Z1369⟩,⟨Z2135,Z5827,Z2135,Z2135⟩,⟨(R Z2998 u114 114),(R (R (R Z6769 u34 34) u75 75) u98 98),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z692 u10 10),Z4732,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u85 Z1507 85),Z5269,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2305,Z6100,Z2305,Z2305⟩,⟨Z3175,(R (R (R Z7058 u34 34) u75 75) u98 98),Z3175,Z3175⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3250,Z7121,(R u1 Z12 1)⟩,⟨Z739,Z4793,Z739,Z739⟩,⟨(R u96 Z1548 96),Z5303,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2336,(R Z6152 u118 118),Z2336,Z2336⟩⟩,⟨⟨Z189,Z3452,(R Z7374 u75 75),Z189⟩,⟨(R u116 Z1019 116),Z4952,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1800,Z5511,Z1800,Z1800⟩,⟨(R u112 Z2474 112),Z6400,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z353,Z3699,Z7539,Z353⟩,⟨(R u96 Z1242 96),Z5062,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2019,Z5697,Z2019,Z2019⟩,⟨Z2833,Z6594,Z2833,Z2833⟩⟩,⟨⟨Z536,Z4044,(R (R Z7751 u34 34) u98 98),Z536⟩,⟨Z1408,Z5196,Z1408,Z1408⟩,⟨Z2202,Z5870,Z2202,Z2202⟩,⟨Z3046,Z6867,Z3046,Z3046⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R u112 (R u96 Z3310 96) 112),Z7154,(R u74 (R u65 Z66 65) 74)⟩,⟨Z777,Z4875,Z777,Z777⟩,⟨(R u32 Z1580 32),Z5344,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2359 48),(R (R (R Z6256 u34 34) u75 75) u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z261,Z3514,Z7412,Z261⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4979,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1853,Z5561,Z1853,Z1853⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),Z6440,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117)⟩⟩,⟨⟨Z392,Z3762,(R (R Z7588 u34 34) u98 98),Z392⟩,⟨(R Z1301 u81 81),Z5078,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u48 Z2045 48),Z5727,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2928 113),Z6646,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z628,Z4192,Z7779,Z628⟩,⟨(R u96 Z1444 96),Z5225,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2237 u75 75),Z5996,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u116 Z3087 116),Z6956,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3339,(R Z7311 u75 75),(R u65 Z118 65)⟩,⟨Z920,Z4916,Z920,Z920⟩,⟨(R u32 Z1632 32),Z5367,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2402 48),Z6298,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨(R Z297 u69 69),Z3575,(R (R Z7452 u34 34) u98 98),(R Z297 u69 69)⟩,⟨Z1167,Z5006,Z1167,Z1167⟩,⟨Z1924,Z5610,Z1924,Z1924⟩,⟨(R u116 Z2663 116),Z6526,(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3831,Z7617,(R u65 Z450 65)⟩,⟨Z1342,Z5132,Z1342,Z1342⟩,⟨(R (R Z2104 u33 33) u57 57),Z5787,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2965,(R (R Z6721 u34 34) u98 98),Z2965,Z2965⟩⟩,⟨⟨Z656,Z4620,Z7850,Z656⟩,⟨Z1489,Z5256,Z1489,Z1489⟩,⟨(R u112 Z2269 112),Z6066,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3150,(R Z7004 u118 118),Z3150,Z3150⟩⟩⟩,⟨⟨⟨Z162,Z3425,(R Z7349 u75 75),Z162⟩,⟨Z968,Z4936,Z968,Z968⟩,⟨(R u96 Z1654 96),Z5407,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2434 112),Z6344,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z323,Z3649,Z7514,Z323⟩,⟨Z1193,Z5034,Z1193,Z1193⟩,⟨Z1989,Z5667,Z1989,Z1989⟩,⟨Z2754,(R (R Z6555 u34 34) u98 98),Z2754,Z2754⟩⟩,⟨⟨(R u74 Z505 74),Z3869,Z7728,(R u74 Z505 74)⟩,⟨Z1375,Z5154,Z1375,Z1375⟩,⟨(R Z2159 u10 10),Z5831,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3009,(R (R Z6783 u34 34) u98 98),Z3009,Z3009⟩⟩,⟨⟨(R Z697 u10 10),Z4756,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1511,Z5274,Z1511,Z1511⟩,⟨Z2313,Z6112,Z2313,Z2313⟩,⟨Z3184,Z7068,Z3184,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3258,Z7126,(R u65 Z23 65)⟩,⟨Z743,Z4821,Z743,Z743⟩,⟨(R u96 Z1558 96),Z5309,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2340,Z6162,Z2340,Z2340⟩⟩,⟨⟨Z193,Z3460,(R Z7381 u75 75),Z193⟩,⟨(R u116 Z1024 116),Z4966,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1810,Z5531,Z1810,Z1810⟩,⟨(R u112 Z2478 112),(R (R Z6412 u34 34) u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z360,Z3706,Z7548,Z360⟩,⟨Z1254,Z5066,Z1254,Z1254⟩,⟨Z2024,Z5704,Z2024,Z2024⟩,⟨(R Z2837 u117 117),Z6602,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R Z588 u10 10),Z4072,(R (R (R Z7760 u34 34) u98 98) u118 118),(R Z588 u10 10)⟩,⟨(R Z1412 u75 75),Z5200,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2208,(R Z5934 u118 118),Z2208,Z2208⟩,⟨Z3050,Z6893,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3321,(R Z7165 u118 118),(R u1 Z89 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4882,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1600 96),Z5349,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2364 48),(R Z6264 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z267,Z3530,Z7419,Z267⟩,⟨(R Z1116 u21 21),Z4991,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1871,Z5571,Z1871,Z1871⟩,⟨(R (R u50 (R Z2548 u34 34) 50) u52 52),Z6448,(R (R u50 (R Z2548 u34 34) 50) u52 52),(R (R u50 (R Z2548 u34 34) 50) u52 52)⟩⟩,⟨⟨Z405,Z3810,(R (R Z7593 u34 34) u98 98),Z405⟩,⟨Z1307,Z5085,Z1307,Z1307⟩,⟨(R u112 Z2058 112),Z5738,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2936 113),(R Z6678 u118 118),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z634,Z4276,Z7796,Z634⟩,⟨(R u96 Z1451 96),Z5231,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2241 u75 75),Z6026,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3105,Z6969,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3373,(R Z7316 u75 75),(R Z139 u75 75)⟩,⟨(R Z930 u81 81),Z4924,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u32 Z1642 32),Z5375,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2406 48),(R (R Z6311 u34 34) u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z302,Z3613,Z7460,Z302⟩,⟨(R u85 Z1175 85),Z5015,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1954,Z5630,Z1954,Z1954⟩,⟨(R u116 Z2673 116),(R (R Z6536 u34 34) u98 98),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R u74 Z489 74),Z3855,(R (R (R Z7692 u34 34) u98 98) u118 118),(R u74 Z489 74)⟩,⟨(R u74 Z1349 74),Z5138,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2110,Z5809,Z2110,Z2110⟩,⟨Z2984,(R (R Z6738 u34 34) u98 98),Z2984,Z2984⟩⟩,⟨⟨(R Z665 u69 69),Z4648,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1499,Z5260,Z1499,Z1499⟩,⟨(R u112 Z2279 112),Z6076,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3156 u117 117),Z7018,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨Z174,Z3432,(R (R (R Z7353 u34 34) u75 75) u98 98),Z174⟩,⟨Z980,Z4940,Z980,Z980⟩,⟨(R u96 Z1658 96),Z5453,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2456 48),(R (R Z6362 u34 34) u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z333,Z3658,(R (R Z7522 u34 34) u98 98),Z333⟩,⟨(R u32 Z1210 32),Z5043,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1997,Z5674,Z1997,Z1997⟩,⟨Z2796,(R (R Z6562 u34 34) u98 98),Z2796,Z2796⟩⟩,⟨⟨(R u74 Z509 74),Z3874,(R (R Z7737 u34 34) u98 98),(R u74 Z509 74)⟩,⟨Z1379,Z5167,Z1379,Z1379⟩,⟨(R u74 Z2166 74),Z5849,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z3025 u51 51) u57 57),(R (R Z6829 u34 34) u98 98),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z705,Z4770,Z705,Z705⟩,⟨(R u32 Z1520 32),Z5284,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2318,Z6120,Z2318,Z2318⟩,⟨(R Z3208 u118 118),Z7087,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3264,(R (R (R Z7132 u34 34) u98 98) u118 118),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z764,Z4825,Z764,Z764⟩,⟨Z1572,Z5319,Z1572,Z1572⟩,⟨Z2344,(R Z6234 u75 75),Z2344,Z2344⟩⟩,⟨⟨(R u1 Z205 1),Z3498,(R Z7397 u75 75),(R u1 Z205 1)⟩,⟨Z1029,Z4970,Z1029,Z1029⟩,⟨Z1814,Z5542,Z1814,Z1814⟩,⟨(R u112 Z2482 112),Z6420,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z378,Z3719,(R Z7560 u118 118),Z378⟩,⟨(R (R Z1278 u17 17) u57 57),Z5070,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2028,Z5710,Z2028,Z2028⟩,⟨(R Z2865 u52 52),Z6616,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R u74 Z606 74),Z4100,(R (R Z7764 u34 34) u98 98),(R u74 Z606 74)⟩,⟨(R u32 Z1420 32),Z5205,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2214,Z5954,Z2214,Z2214⟩,⟨Z3056,Z6933,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3325,(R Z7296 u75 75),(R u1 Z99 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4904,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1604 96),Z5356,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2378 112),(R (R Z6276 u75 75) u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨Z288,Z3555,Z7443,Z288⟩,⟨(R u85 Z1126 85),Z4995,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5580,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6500,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨(R u1 Z421 1),Z3823,Z7597,(R u1 Z421 1)⟩,⟨(R Z1328 u10 10),Z5097,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2067 112),Z5743,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2946,(R Z6688 u118 118),Z2946,Z2946⟩⟩,⟨⟨Z643,Z4404,Z7813,Z643⟩,⟨(R u96 Z1458 96),Z5237,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2248 48),Z6042,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3121,(R (R Z6992 u34 34) u98 98),Z3121,Z3121⟩⟩⟩,⟨⟨⟨Z153,Z3388,(R Z7324 u75 75),Z153⟩,⟨(R (R Z934 u81 81) u114 114),Z4928,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1646 96),Z5380,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2410 48),Z6318,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z309,Z3617,(R Z7481 u118 118),Z309⟩,⟨Z1184,Z5019,Z1184,Z1184⟩,⟨(R (R Z1973 u98 98) u118 118),Z5652,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R (R Z6540 u34 34) u98 98),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨(R u74 Z497 74),Z3859,(R (R Z7696 u34 34) u98 98),(R u74 Z497 74)⟩,⟨Z1355,Z5142,Z1355,Z1355⟩,⟨Z2130,Z5823,Z2130,Z2130⟩,⟨(R Z2993 u114 114),Z6746,(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z670 u69 69),Z4704,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u85 Z1503 85),Z5265,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2286 112),Z6092,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3164,Z7036,Z3164,Z3164⟩⟩⟩,⟨⟨⟨Z179,Z3437,(R (R (R Z7358 u34 34) u75 75) u98 98),Z179⟩,⟨(R Z988 u81 81),Z4944,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1765,Z5467,Z1765,Z1765⟩,⟨(R u48 Z2462 48),Z6370,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z344,Z3666,(R (R Z7527 u34 34) u98 98),Z344⟩,⟨(R u32 Z1219 32),Z5053,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2007,Z5683,Z2007,Z2007⟩,⟨(R Z2812 u51 51),Z6570,(R Z2812 u51 51),(R Z2812 u51 51)⟩⟩,⟨⟨Z518,Z3878,(R (R Z7741 u34 34) u98 98),Z518⟩,⟨Z1388,Z5184,Z1388,Z1388⟩,⟨(R u74 Z2178 74),Z5856,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3032,(R (R Z6841 u34 34) u98 98),Z3032,Z3032⟩⟩,⟨⟨(R u74 Z715 74),Z4775,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1530 32),Z5289,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2328,(R (R Z6132 u34 34) u98 98),Z2328,Z2328⟩,⟨Z3224,Z7092,Z3224,Z3224⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3235,Z7099,(R u1 Z5 1)⟩,⟨Z736,Z4781,Z736,Z736⟩,⟨(R u32 Z1535 32),Z5299,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2333,Z6142,Z2333,Z2333⟩⟩,⟨⟨Z186,Z3447,(R Z7363 u75 75),Z186⟩,⟨Z1016,Z4949,Z1016,Z1016⟩,⟨Z1796,Z5501,Z1796,Z1796⟩,⟨(R u48 Z2471 48),Z6394,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z349 u69 69),Z3675,Z7532,(R Z349 u69 69)⟩,⟨(R u96 Z1236 96),Z5059,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2015,Z5694,Z2015,Z2015⟩,⟨Z2823,(R Z6584 u118 118),Z2823,Z2823⟩⟩,⟨⟨Z531,Z3884,(R (R Z7747 u34 34) u98 98),Z531⟩,⟨Z1401,Z5193,Z1401,Z1401⟩,⟨Z2193,Z5862,Z2193,Z2193⟩,⟨Z3043,(R (R Z6847 u34 34) u98 98),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u112 (R u96 Z3300 96) 112),Z7138,(R u65 Z62 65)⟩,⟨(R Z773 u75 75),Z4848,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u32 Z1577 32),Z5334,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2349 48),(R Z6250 u75 75),(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z256,Z3506,Z7407,Z256⟩,⟨(R u85 Z1070 85),Z4976,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1844 u34 34) u52 52),Z5548,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u113 Z2512 113),Z6434,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z385,Z3759,(R (R Z7578 u34 34) u98 98),Z385⟩,⟨Z1292,Z5075,Z1292,Z1292⟩,⟨(R u48 Z2038 48),Z5720,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2921 113),(R Z6636 u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z621,Z4144,Z7769,Z621⟩,⟨(R u32 Z1431 32),Z5213,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2227,Z5978,Z2227,Z2227⟩,⟨(R Z3078 u52 52),(R (R Z6949 u34 34) u98 98),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3333,(R Z7307 u75 75),(R u1 Z104 1)⟩,⟨(R u50 Z899 50),Z4911,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨Z1624,Z5363,Z1624,Z1624⟩,⟨(R u112 Z2389 112),(R Z6288 u75 75),(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3564,(R (R Z7449 u34 34) u98 98),(R Z294 u69 69)⟩,⟨Z1148,Z5001,Z1148,Z1148⟩,⟨(R (R Z1920 u69 69) u117 117),Z5588,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u113 Z2616 113),(R Z6516 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3828,Z7610,(R u74 (R u65 Z440 65) 74)⟩,⟨(R u74 Z1339 74),Z5128,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u112 Z2076 112),Z5771,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u50 Z2961 50),Z6708,(R u50 Z2961 50),(R u50 Z2961 50)⟩⟩,⟨⟨Z650,Z4536,(R Z7843 u118 118),Z650⟩,⟨Z1485,Z5252,Z1485,Z1485⟩,⟨(R u48 Z2259 48),Z6058,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3135,(R (R Z6998 u34 34) u98 98),Z3135,Z3135⟩⟩⟩,⟨⟨⟨Z159,Z3397,(R Z7345 u75 75),Z159⟩,⟨(R (R Z960 u17 17) u51 51),Z4933,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u96 Z1651 96),Z5397,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2431 112),Z6336,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z320,Z3644,Z7494,Z320⟩,⟨(R u85 Z1189 85),Z5030,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z1978,Z5661,Z1978,Z1978⟩,⟨Z2749,(R (R (R Z6551 u34 34) u98 98) u118 118),Z2749,Z2749⟩⟩,⟨⟨(R u74 Z502 74),Z3864,Z7715,(R u74 Z502 74)⟩,⟨Z1371,Z5147,Z1371,Z1371⟩,⟨Z2136,Z5828,Z2136,Z2136⟩,⟨Z2999,(R Z6771 u75 75),Z2999,Z2999⟩⟩,⟨⟨(R Z693 u10 10),Z4739,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1508,Z5270,Z1508,Z1508⟩,⟨Z2308,(R Z6106 u75 75),Z2308,Z2308⟩,⟨Z3176,(R Z7059 u75 75),Z3176,Z3176⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3252,(R Z7123 u118 118),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z740,Z4808,Z740,Z740⟩,⟨(R u96 Z1549 96),Z5304,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2337,Z6156,Z2337,Z2337⟩⟩,⟨⟨Z190,Z3454,(R Z7375 u75 75),Z190⟩,⟨Z1021,Z4956,Z1021,Z1021⟩,⟨Z1801,Z5524,Z1801,Z1801⟩,⟨(R u112 Z2475 112),Z6406,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z354,Z3701,Z7542,Z354⟩,⟨(R u96 Z1244 96),Z5063,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2021,Z5700,Z2021,Z2021⟩,⟨(R Z2834 u117 117),Z6596,(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z538,Z4056,(R (R Z7752 u34 34) u98 98),Z538⟩,⟨(R Z1409 u75 75),Z5197,(R Z1409 u75 75),(R Z1409 u75 75)⟩,⟨Z2203,Z5871,Z2203,Z2203⟩,⟨Z3047,(R Z6876 u118 118),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3318,Z7155,(R u65 Z67 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4877,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1581 32),Z5345,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2360 48),(R Z6258 u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z262,Z3515,(R (R Z7413 u34 34) u98 98),Z262⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4981,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u116 Z1854 116),Z5563,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u50 (R u49 Z2527 49) 50),Z6442,(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩⟩,⟨⟨Z400,Z3763,(R (R Z7589 u34 34) u98 98),Z400⟩,⟨(R Z1304 u81 81),Z5080,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u48 Z2047 48),Z5730,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2930 113),Z6648,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z631,Z4212,Z7781,Z631⟩,⟨(R u96 Z1445 96),Z5226,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2238 u75 75),Z6004,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u116 Z3092 116),Z6957,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3341,(R Z7312 u75 75),(R u65 Z126 65)⟩,⟨Z921,Z4921,Z921,Z921⟩,⟨(R u32 Z1633 32),Z5368,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2403 48),Z6300,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨(R Z298 u69 69),Z3579,Z7453,(R Z298 u69 69)⟩,⟨(R Z1169 u21 21),Z5007,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1934,Z5611,Z1934,Z1934⟩,⟨(R u116 Z2664 116),Z6528,(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨(R u65 Z452 65),Z3832,(R (R Z7688 u34 34) u98 98),(R u65 Z452 65)⟩,⟨(R u74 Z1343 74),Z5133,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R (R Z2107 u33 33) u57 57),Z5788,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨(R u50 Z2966 50),(R Z6732 u75 75),(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z657,Z4628,Z7851,Z657⟩,⟨(R Z1490 u21 21),Z5257,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2273 112),Z6068,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3152 u117 117),Z7009,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨Z165,Z3427,(R Z7350 u75 75),Z165⟩,⟨Z970,Z4937,Z970,Z970⟩,⟨(R u96 Z1655 96),Z5414,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2435 112),Z6348,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z326,Z3651,Z7515,Z326⟩,⟨Z1199,Z5035,Z1199,Z1199⟩,⟨Z1990,Z5669,Z1990,Z1990⟩,⟨(R Z2758 u53 53),(R (R Z6556 u34 34) u98 98),(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨(R u74 Z506 74),Z3870,(R (R Z7733 u34 34) u98 98),(R u74 Z506 74)⟩,⟨Z1376,Z5156,Z1376,Z1376⟩,⟨(R (R Z2161 u10 10) u34 34),Z5834,(R (R Z2161 u10 10) u34 34),(R (R Z2161 u10 10) u34 34)⟩,⟨Z3018,(R (R Z6796 u34 34) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u74 Z702 74),Z4757,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u85 Z1512 85),Z5275,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2314,Z6114,Z2314,Z2314⟩,⟨Z3191,(R (R Z7072 u34 34) u98 98),Z3191,Z3191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3260,(R (R Z7128 u34 34) u98 98),(R u65 Z25 65)⟩,⟨Z747,Z4822,Z747,Z747⟩,⟨(R u96 Z1559 96),Z5311,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2341,Z6164,Z2341,Z2341⟩⟩,⟨⟨(R u1 Z195 1),Z3463,(R (R Z7388 u75 75) u118 118),(R u1 Z195 1)⟩,⟨(R u116 Z1025 116),Z4967,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1811,Z5537,Z1811,Z1811⟩,⟨(R u112 Z2479 112),Z6414,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z366,Z3708,Z7549,Z366⟩,⟨Z1255,Z5067,Z1255,Z1255⟩,⟨Z2025,Z5705,Z2025,Z2025⟩,⟨(R Z2839 u117 117),Z6604,(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z590,Z4076,(R (R (R Z7761 u34 34) u98 98) u118 118),Z590⟩,⟨Z1413,Z5201,Z1413,Z1413⟩,⟨Z2209,Z5938,Z2209,Z2209⟩,⟨Z3051,(R Z6896 u118 118),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3322,(R Z7166 u118 118),(R u1 Z90 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4892,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1601 96),Z5351,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2375 112),(R Z6266 u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z270,Z3531,Z7422,Z270⟩,⟨Z1121,Z4992,Z1121,Z1121⟩,⟨Z1873,Z5574,Z1873,Z1873⟩,⟨(R u116 (R u113 Z2602 113) 116),(R (R Z6494 u34 34) u98 98),(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩⟩,⟨⟨Z406,Z3820,(R (R Z7594 u34 34) u98 98),Z406⟩,⟨Z1309,Z5086,Z1309,Z1309⟩,⟨(R u112 Z2061 112),Z5740,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2937 113),(R Z6680 u118 118),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z638,Z4296,(R Z7808 u118 118),Z638⟩,⟨(R u96 Z1452 96),Z5232,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2242,Z6030,Z2242,Z2242⟩,⟨Z3108,(R (R Z6982 u34 34) u98 98),Z3108,Z3108⟩⟩⟩,⟨⟨⟨Z141,Z3375,(R Z7318 u75 75),Z141⟩,⟨(R (R Z931 u81 81) u114 114),Z4925,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1643 96),Z5376,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2407 48),(R (R Z6312 u34 34) u98 98),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z303,Z3614,(R Z7469 u118 118),Z303⟩,⟨(R u85 Z1177 85),Z5016,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1959,Z5641,Z1959,Z1959⟩,⟨(R u116 Z2674 116),(R (R Z6537 u34 34) u98 98),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u74 Z491 74),Z3856,(R (R Z7693 u34 34) u98 98),(R u74 Z491 74)⟩,⟨(R u74 Z1350 74),Z5139,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2116,Z5813,Z2116,Z2116⟩,⟨Z2985,Z6739,Z2985,Z2985⟩⟩,⟨⟨(R Z666 u69 69),Z4676,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u85 Z1500 85),Z5262,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u112 Z2280 112),(R Z6084 u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3157 u117 117),Z7021,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨Z175,Z3433,(R (R (R Z7354 u34 34) u75 75) u98 98),Z175⟩,⟨(R Z984 u81 81),Z4941,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5454,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2457 48),(R (R Z6363 u34 34) u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z334,Z3660,(R (R Z7523 u34 34) u98 98),Z334⟩,⟨(R u32 Z1215 32),Z5044,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1998,Z5679,Z1998,Z1998⟩,⟨Z2797,(R (R Z6564 u34 34) u98 98),Z2797,Z2797⟩⟩,⟨⟨(R u74 Z510 74),Z3875,(R (R Z7738 u34 34) u98 98),(R u74 Z510 74)⟩,⟨Z1380,Z5171,Z1380,Z1380⟩,⟨Z2168,Z5852,Z2168,Z2168⟩,⟨Z3026,Z6832,Z3026,Z3026⟩⟩,⟨⟨Z706,Z4771,Z706,Z706⟩,⟨(R u32 Z1521 32),Z5286,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2319,Z6126,Z2319,Z2319⟩,⟨(R Z3210 u118 118),Z7088,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u48 (R u32 Z3274 32) 48),(R (R Z7133 u34 34) u98 98),Z35⟩,⟨Z765,Z4840,Z765,Z765⟩,⟨(R u32 Z1573 32),Z5327,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2345,(R Z6236 u75 75),Z2345,Z2345⟩⟩,⟨⟨(R u1 Z207 1),Z3500,Z7400,(R u1 Z207 1)⟩,⟨(R u116 Z1030 116),Z4971,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1815,Z5543,Z1815,Z1815⟩,⟨(R u112 Z2483 112),Z6422,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z379,Z3724,Z7562,Z379⟩,⟨(R (R Z1279 u17 17) u57 57),Z5071,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2029,Z5711,Z2029,Z2029⟩,⟨(R Z2866 u52 52),Z6622,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R u74 Z607 74),Z4104,(R (R Z7765 u34 34) u98 98),(R u74 Z607 74)⟩,⟨(R u32 Z1424 32),Z5206,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2217,Z5956,Z2217,Z2217⟩,⟨(R Z3073 u52 52),(R (R Z6936 u34 34) u98 98),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3326,(R (R (R Z7297 u34 34) u75 75) u98 98),(R u1 Z100 1)⟩,⟨Z883,Z4905,Z883,Z883⟩,⟨(R u96 Z1605 96),Z5357,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2385 112),(R Z6280 u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z289,Z3557,(R (R Z7444 u34 34) u98 98),Z289⟩,⟨(R u85 Z1127 85),Z4996,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5581,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2612 113),Z6502,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3824,Z7601,(R u1 Z423 1)⟩,⟨(R Z1330 u10 10),Z5103,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2070 112),Z5744,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u50 Z2957 50),Z6692,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z644,Z4452,Z7814,Z644⟩,⟨Z1466,Z5242,Z1466,Z1466⟩,⟨(R u48 Z2249 48),Z6044,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3126 u53 53) u57 57),(R (R Z6993 u34 34) u98 98),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z154,Z3392,(R Z7325 u75 75),Z154⟩,⟨Z936,Z4929,Z936,Z936⟩,⟨(R u96 Z1647 96),Z5389,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2411 48),Z6320,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z310,Z3618,Z7490,Z310⟩,⟨(R u85 Z1185 85),Z5020,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z1974 u118 118),Z5653,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R (R Z6542 u34 34) u98 98),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨(R u74 Z498 74),Z3860,Z7698,(R u74 Z498 74)⟩,⟨Z1360,Z5143,Z1360,Z1360⟩,⟨Z2131,Z5824,Z2131,Z2131⟩,⟨(R Z2994 u114 114),(R Z6765 u75 75),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z671,Z4708,Z671,Z671⟩,⟨Z1504,Z5266,Z1504,Z1504⟩,⟨(R u112 Z2287 112),Z6094,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3165,(R Z7054 u75 75),Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z180,Z3439,(R (R (R Z7359 u34 34) u75 75) u98 98),Z180⟩,⟨Z989,Z4945,Z989,Z989⟩,⟨Z1783,Z5470,Z1783,Z1783⟩,⟨(R u48 Z2463 48),Z6372,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z345,Z3668,(R (R Z7528 u34 34) u98 98),Z345⟩,⟨(R u32 Z1221 32),Z5055,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2009,Z5684,Z2009,Z2009⟩,⟨(R (R Z2813 u51 51) u53 53),Z6572,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z519,Z3879,(R (R (R Z7743 u34 34) u98 98) u118 118),Z519⟩,⟨Z1390,Z5185,Z1390,Z1390⟩,⟨(R u74 Z2181 74),Z5857,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3035,(R (R (R Z6843 u34 34) u98 98) u118 118),Z3035,Z3035⟩⟩,⟨⟨(R u74 Z716 74),Z4776,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u32 Z1531 32),Z5290,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2329,Z6134,Z2329,Z2329⟩,⟨Z3226,Z7093,Z3226,Z3226⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3236,Z7103,(R u1 Z8 1)⟩,⟨Z737,Z4782,Z737,Z737⟩,⟨(R u96 Z1546 96),Z5301,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2334,Z6144,Z2334,Z2334⟩⟩,⟨⟨Z187,Z3449,(R Z7366 u75 75),Z187⟩,⟨Z1017,Z4950,Z1017,Z1017⟩,⟨Z1797,Z5505,Z1797,Z1797⟩,⟨(R u112 Z2472 112),Z6396,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z350 u69 69),Z3677,Z7535,(R Z350 u69 69)⟩,⟨(R u96 Z1238 96),Z5060,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2016,Z5695,Z2016,Z2016⟩,⟨Z2830,Z6588,Z2830,Z2830⟩⟩,⟨⟨Z533,Z3885,(R (R (R Z7749 u34 34) u98 98) u118 118),Z533⟩,⟨Z1404,Z5194,Z1404,Z1404⟩,⟨Z2198,Z5865,Z2198,Z2198⟩,⟨Z3044,(R Z6858 u118 118),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R u112 (R u96 Z3306 96) 112),(R Z7147 u118 118),(R u74 (R u65 Z63 65) 74)⟩,⟨Z774,Z4854,Z774,Z774⟩,⟨(R u32 Z1578 32),Z5340,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2351 48),(R Z6252 u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z258,Z3510,Z7409,Z258⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4977,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u116 Z1850 116),Z5551,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2513 113),Z6436,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z386,Z3760,Z7580,Z386⟩,⟨Z1293,Z5076,Z1293,Z1293⟩,⟨(R u48 Z2039 48),Z5724,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2924 113),Z6640,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z622,Z4148,Z7774,Z622⟩,⟨(R u32 Z1432 32),Z5217,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2229,(R (R Z5990 u34 34) u98 98),Z2229,Z2229⟩,⟨(R u116 Z3080 116),Z6951,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3335,(R Z7309 u75 75),(R u65 Z115 65)⟩,⟨(R u50 Z902 50),Z4913,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u32 Z1628 32),Z5365,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2390 112),(R Z6290 u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3566,(R (R Z7450 u34 34) u98 98),(R Z295 u69 69)⟩,⟨Z1154,Z5002,Z1154,Z1154⟩,⟨(R (R Z1922 u69 69) u117 117),Z5597,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u113 Z2617 113),Z6520,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3829,Z7611,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1340,Z5129,Z1340,Z1340⟩,⟨Z2083,Z5776,Z2083,Z2083⟩,⟨Z2962,Z6710,Z2962,Z2962⟩⟩,⟨⟨Z651,Z4572,(R Z7845 u118 118),Z651⟩,⟨(R Z1487 u21 21),Z5253,(R Z1487 u21 21),(R Z1487 u21 21)⟩,⟨(R u48 Z2260 48),(R (R Z6062 u34 34) u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3144,(R (R Z6999 u34 34) u98 98),Z3144,Z3144⟩⟩⟩,⟨⟨⟨Z160,Z3399,(R Z7346 u75 75),Z160⟩,⟨(R (R Z962 u17 17) u51 51),Z4934,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u96 Z1652 96),Z5403,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2432 112),Z6340,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z321,Z3645,Z7499,Z321⟩,⟨(R u85 Z1190 85),Z5031,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z1984,Z5665,Z1984,Z1984⟩,⟨Z2750,(R (R (R Z6552 u34 34) u98 98) u118 118),Z2750,Z2750⟩⟩,⟨⟨(R u74 Z503 74),Z3867,Z7716,(R u74 Z503 74)⟩,⟨Z1372,Z5151,Z1372,Z1372⟩,⟨Z2139,Z5829,Z2139,Z2139⟩,⟨Z3005,(R Z6775 u75 75),Z3005,Z3005⟩⟩,⟨⟨(R Z694 u10 10),Z4745,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u85 Z1509 85),Z5271,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨Z2311,(R Z6108 u75 75),Z2311,Z2311⟩,⟨Z3181,(R Z7064 u75 75),Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3255,Z7124,(R u65 Z19 65)⟩,⟨Z741,Z4818,Z741,Z741⟩,⟨(R u96 Z1556 96),Z5305,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2338,Z6158,Z2338,Z2338⟩⟩,⟨⟨Z191,Z3455,(R Z7379 u75 75),Z191⟩,⟨(R u116 Z1022 116),Z4958,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1808,Z5526,Z1808,Z1808⟩,⟨(R u112 Z2476 112),Z6408,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z357,Z3703,Z7544,Z357⟩,⟨(R u96 Z1245 96),Z5064,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2022,Z5702,Z2022,Z2022⟩,⟨(R Z2835 u117 117),Z6598,(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z565,Z4060,(R (R Z7753 u34 34) u98 98),Z565⟩,⟨(R Z1410 u75 75),Z5198,(R Z1410 u75 75),(R Z1410 u75 75)⟩,⟨Z2204,Z5872,Z2204,Z2204⟩,⟨Z3048,Z6887,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3319,(R Z7163 u118 118),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4878,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1582 32),Z5346,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2361 48),(R Z6260 u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z263,Z3527,Z7415,Z263⟩,⟨Z1095,Z4983,Z1095,Z1095⟩,⟨(R u116 Z1863 116),Z5564,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u50 (R u49 Z2529 49) 50),Z6444,(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩⟩,⟨⟨Z403,Z3764,(R (R Z7590 u34 34) u98 98),Z403⟩,⟨(R Z1305 u81 81),Z5082,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u48 Z2048 48),Z5731,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2933 113),Z6652,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z632,Z4216,(R Z7790 u118 118),Z632⟩,⟨(R u96 Z1446 96),Z5227,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2239 u75 75),(R Z6012 u118 118),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u116 Z3093 116),Z6958,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3352,(R Z7313 u75 75),(R u65 Z127 65)⟩,⟨Z923,Z4922,Z923,Z923⟩,⟨(R u32 Z1635 32),Z5373,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2404 48),Z6308,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z299,Z3589,Z7454,Z299⟩,⟨(R Z1170 u21 21),Z5013,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z1946 u34 34),Z5612,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u116 Z2671 116),Z6532,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R u74 Z486 74),Z3852,(R (R Z7689 u34 34) u98 98),(R u74 Z486 74)⟩,⟨(R u74 Z1347 74),Z5134,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R Z2108 u33 33) u57 57),Z5801,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z2978,Z6734,Z2978,Z2978⟩⟩,⟨⟨Z660,Z4632,Z660,Z660⟩,⟨(R u85 Z1497 85),Z5258,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2274 112),Z6070,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3153 u117 117),Z7014,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨Z172,Z3428,(R Z7351 u75 75),Z172⟩,⟨Z972,Z4938,Z972,Z972⟩,⟨(R u96 Z1656 96),Z5416,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2436 112),Z6350,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z331,Z3654,Z7520,Z331⟩,⟨(R u32 Z1206 32),Z5036,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1993,Z5671,Z1993,Z1993⟩,⟨Z2787,(R (R Z6558 u34 34) u98 98),Z2787,Z2787⟩⟩,⟨⟨(R u74 Z507 74),Z3871,(R (R Z7734 u34 34) u98 98),(R u74 Z507 74)⟩,⟨Z1377,Z5160,Z1377,Z1377⟩,⟨(R (R Z2162 u10 10) u34 34),Z5836,(R (R Z2162 u10 10) u34 34),(R (R Z2162 u10 10) u34 34)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6799,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4763,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1515,Z5277,Z1515,Z1515⟩,⟨Z2315,Z6116,Z2315,Z2315⟩,⟨(R Z3206 u118 118),Z7084,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3261,(R (R Z7129 u34 34) u98 98),(R u65 Z27 65)⟩,⟨Z748,Z4823,Z748,Z748⟩,⟨(R u96 Z1560 96),Z5312,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2342,Z6166,Z2342,Z2342⟩⟩,⟨⟨(R u1 Z199 1),Z3465,(R Z7393 u75 75),(R u1 Z199 1)⟩,⟨Z1027,Z4968,Z1027,Z1027⟩,⟨Z1812,Z5540,Z1812,Z1812⟩,⟨(R u112 Z2480 112),Z6416,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z372,Z3710,Z7550,Z372⟩,⟨(R Z1275 u17 17),Z5068,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z2026,Z5706,Z2026,Z2026⟩,⟨Z2840,(R Z6610 u118 118),Z2840,Z2840⟩⟩,⟨⟨(R Z591 u10 10),Z4084,(R (R (R Z7762 u34 34) u98 98) u118 118),(R Z591 u10 10)⟩,⟨(R u32 Z1414 32),Z5202,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2210,Z5942,Z2210,Z2210⟩,⟨Z3052,(R (R (R Z6922 u34 34) u75 75) u98 98),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3323,Z7170,(R u1 Z91 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4900,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1602 96),Z5353,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2376 112),(R Z6268 u75 75),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z285,Z3533,(R (R Z7434 u34 34) u98 98),Z285⟩,⟨(R u85 Z1122 85),Z4993,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1886,Z5576,Z1886,Z1886⟩,⟨(R u116 (R u113 Z2603 113) 116),(R (R Z6496 u34 34) u98 98),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3821,(R (R Z7595 u34 34) u98 98),(R u1 Z417 1)⟩,⟨Z1312,Z5091,Z1312,Z1312⟩,⟨(R u112 Z2064 112),Z5741,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2939 113),(R Z6684 u118 118),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z639,Z4352,(R Z7810 u118 118),Z639⟩,⟨(R u96 Z1456 96),Z5233,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),Z6032,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3109,Z6985,Z3109,Z3109⟩⟩⟩,⟨⟨⟨Z146,Z3384,(R Z7319 u75 75),Z146⟩,⟨(R (R Z932 u81 81) u114 114),Z4926,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1644 96),Z5377,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2408 48),Z6314,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z304,Z3615,Z7470,Z304⟩,⟨(R u85 Z1178 85),Z5017,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R Z1971 u98 98) u118 118),Z5648,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R (R Z6538 u34 34) u98 98),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨(R u74 Z492 74),Z3857,(R (R Z7694 u34 34) u98 98),(R u74 Z492 74)⟩,⟨Z1351,Z5140,Z1351,Z1351⟩,⟨Z2121,Z5815,Z2121,Z2121⟩,⟨Z2988,Z6741,Z2988,Z2988⟩⟩,⟨⟨(R Z668 u69 69),Z4696,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1501 85),Z5263,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2281 112),Z6086,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3158,Z7032,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z176,Z3434,(R (R (R Z7355 u34 34) u75 75) u98 98),Z176⟩,⟨(R Z985 u81 81),Z4942,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5459,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2458 48),(R (R Z6364 u34 34) u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z336,Z3663,(R (R Z7524 u34 34) u98 98),Z336⟩,⟨(R u32 Z1216 32),Z5046,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2004,Z5681,Z2004,Z2004⟩,⟨Z2807,(R (R Z6566 u34 34) u98 98),Z2807,Z2807⟩⟩,⟨⟨(R u74 Z511 74),Z3876,(R (R Z7739 u34 34) u98 98),(R u74 Z511 74)⟩,⟨Z1383,Z5178,Z1383,Z1383⟩,⟨(R u74 Z2169 74),Z5854,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3028,(R (R Z6839 u34 34) u98 98),Z3028,Z3028⟩⟩,⟨⟨Z707,Z4772,Z707,Z707⟩,⟨(R u32 Z1522 32),Z5287,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2326,Z6128,Z2326,Z2326⟩,⟨Z3211,(R Z7090 u118 118),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R u48 (R u32 Z3280 32) 48),(R (R Z7134 u34 34) u98 98),(R u1 Z36 1)⟩,⟨Z766,Z4841,Z766,Z766⟩,⟨(R u32 Z1574 32),Z5328,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2346,(R Z6240 u75 75),Z2346,Z2346⟩⟩,⟨⟨(R u1 Z212 1),Z3501,(R (R Z7401 u34 34) u98 98),(R u1 Z212 1)⟩,⟨(R u116 Z1031 116),Z4972,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1817,Z5544,Z1817,Z1817⟩,⟨(R u112 Z2484 112),Z6424,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z380,Z3733,Z7563,Z380⟩,⟨(R (R Z1280 u17 17) u57 57),Z5072,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2030,Z5712,Z2030,Z2030⟩,⟨(R u116 Z2872 116),Z6624,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R Z616 u75 75),Z4124,(R (R Z7766 u34 34) u98 98),(R Z616 u75 75)⟩,⟨(R u32 Z1425 32),Z5207,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2218,Z5960,Z2218,Z2218⟩,⟨(R Z3074 u52 52),Z6944,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3327,(R Z7300 u75 75),(R u1 Z101 1)⟩,⟨Z894,Z4907,Z894,Z894⟩,⟨(R u96 Z1606 96),Z5358,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2386 112),(R Z6282 u75 75),(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z290,Z3559,(R (R Z7445 u34 34) u98 98),Z290⟩,⟨(R u85 Z1129 85),Z4997,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5584,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2613 113),Z6504,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3825,Z7605,(R u1 Z424 1)⟩,⟨(R Z1333 u10 10),Z5104,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2071 112),Z5745,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2958,Z6696,Z2958,Z2958⟩⟩,⟨⟨Z645,Z4492,Z7817,Z645⟩,⟨Z1472,Z5247,Z1472,Z1472⟩,⟨(R u48 Z2253 48),Z6046,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z6994 u34 34) u98 98),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩⟩,⟨⟨⟨Z156,Z3393,(R Z7328 u75 75),Z156⟩,⟨Z941,Z4930,Z941,Z941⟩,⟨(R u96 Z1648 96),Z5390,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2428 112),Z6322,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z314,Z3619,(R (R Z7491 u34 34) u98 98),Z314⟩,⟨(R u85 Z1186 85),Z5021,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z1975 u98 98) u118 118),Z5657,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R Z6544 u34 34) u98 98),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨(R u74 Z499 74),Z3861,Z7703,(R u74 Z499 74)⟩,⟨Z1363,Z5144,Z1363,Z1363⟩,⟨Z2133,Z5825,Z2133,Z2133⟩,⟨(R Z2996 u114 114),(R Z6766 u75 75),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z679,Z4716,Z679,Z679⟩,⟨Z1505,Z5267,Z1505,Z1505⟩,⟨Z2295,Z6096,Z2295,Z2295⟩,⟨Z3166,(R Z7055 u75 75),Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z183,Z3443,(R (R (R Z7360 u34 34) u75 75) u98 98),Z183⟩,⟨Z992,Z4946,Z992,Z992⟩,⟨(R (R Z1788 u33 33) u51 51),Z5476,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u48 Z2465 48),(R Z6384 u118 118),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z346,Z3670,(R (R Z7529 u34 34) u98 98),Z346⟩,⟨(R u96 Z1229 96),Z5056,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2010,Z5685,Z2010,Z2010⟩,⟨Z2818,Z6574,Z2818,Z2818⟩⟩,⟨⟨Z522,Z3880,(R (R Z7744 u34 34) u98 98),Z522⟩,⟨Z1395,Z5186,Z1395,Z1395⟩,⟨(R Z2183 u98 98),Z5859,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3037,(R (R Z6844 u34 34) u98 98),Z3037,Z3037⟩⟩,⟨⟨Z721,Z4778,Z721,Z721⟩,⟨(R u32 Z1532 32),Z5291,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2330,Z6136,Z2330,Z2330⟩,⟨Z3228,Z7094,Z3228,Z3228⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40780 ok40780)
