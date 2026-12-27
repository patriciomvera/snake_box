import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s22407 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 639588116256112652) (lf 57349) (lf 57349)) (node (lf 130304812884139) (lf 1126008766681628722) (lf 130304812884139) (lf 130304812884139)) (lf 131405532717255) (lf 1056893)) (node (node (lf 81605370651179753903570950) (lf 8781532962685419290638) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 65424633159703) (lf 137447141703762) (lf 65424633159703) (lf 65424633159703)) (lf 14564384981) (lf 3277107)) (node (node (lf 963870386017198226) (lf 909809593067388950) (lf 963870386017198226) (lf 963870386017198226)) (lf 12819292319) (lf 1712289) (lf 900827137522073616)) (node (node (lf 8191210140627843104918) (lf 891803990382493734) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 114912455614601) (lf 1974385) (lf 88520619098132))) (node (node (node (lf 1543626759) (lf 7453250294686092181516) (lf 1543626759) (lf 1543626759)) (node (lf 97318524510351) (lf 127551134302258) (lf 97318524510351) (lf 97318524510351)) (lf 14027448525) (lf 3482023)) (node (node (lf 79724190736521) (lf 6272640663966070390804) (lf 79724190736521) (lf 79724190736521)) (lf 16711622839) (lf 67626072694811) (lf 3211591)) (node (node (lf 7969822190145161576596) (lf 747682203894595610) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1515697) (lf 1621357445551554600) (lf 878301994572759086)) (node (node (lf 15302295720) (lf 9076689888258703278118) (lf 15302295720) (lf 15302295720)) (lf 1486237360156401674) (lf 1007735) (lf 130849266352161))) (node (node (node (lf 109961364504713) (lf 909804098328018956) (lf 109961364504713) (lf 109961364504713)) (node (lf 8781505959783715651750) (lf 1126007667170099268) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 46734814781461) (lf 3457297)) (node (node (lf 10182981059645284720644) (lf 1071938082557018132) (lf 10182981059645284720644) (lf 10182981059645284720644)) (lf 138001394393259) (lf 14832853205) (lf 3318163)) (node (node (lf 981886983818403986) (lf 891797393312727066) (lf 981886983818403986) (lf 981886983818403986)) (lf 117111747322053) (lf 16846250187) (lf 1144024269602144328)) (node (node (lf 11879653543) (lf 909820588183666730) (lf 11879653543) (lf 11879653543)) (lf 114912724082885) (lf 139654554370230) (lf 675614714251886600))) (node (node (node (lf 24740957921293) (lf 6272640660667535507470) (lf 24740957921293) (lf 24740957921293)) (node (lf 16174686381) (lf 1126010965704982602) (lf 16174686381) (lf 16174686381)) (lf 47834326425623) (lf 3522847)) (node (node (lf 30238650343447) (lf 1062930883705405460) (lf 30238650343447) (lf 30238650343447)) (lf 16980091067) (lf 14967038159) (lf 3309935)) (node (node (lf 1302559) (lf 1062934181703204890) (lf 1302559) (lf 1302559)) (lf 113263121064130) (lf 9298226494919463764140) (lf 9298113859841822457880)) (node (node (lf 102816082665643) (lf 93466273660970) (lf 102816082665643) (lf 102816082665643)) (lf 8707854109071898132620) (lf 2072701) (lf 1062924286098292744)))) (node (node (node (node (lf 1597587) (lf 666609716167868428) (lf 1597587) (lf 1597587)) (node (lf 12684992653) (lf 1071967769371164722) (lf 12684992653) (lf 12684992653)) (lf 131405532717199) (lf 2105597)) (node (node (lf 113810124972175) (lf 78073110872078) (lf 113810124972175) (lf 113810124972175)) (lf 135802505322647) (lf 14564368585) (lf 3350935)) (node (node (lf 13745439023113) (lf 1071939182068645910) (lf 13745439023113) (lf 13745439023113)) (lf 17114325151) (lf 1925315) (lf 878297595049787416)) (node (node (lf 270365) (lf 1071947978161668134) (lf 270365) (lf 270365)) (lf 128107132035269) (lf 111225898279994892218925104) (lf 93469293559850))) (node (node (node (lf 4764917767) (lf 76971317280780) (lf 4764917767) (lf 4764917767)) (node (lf 131403519221903) (lf 130849669234738) (lf 131403519221903) (lf 131403519221903)) (lf 14027432137) (lf 3260681)) (node (node (lf 97316510998665) (lf 747678907507195924) (lf 97316510998665) (lf 97316510998665)) (lf 12416524441) (lf 138003542139035) (lf 3342663)) (node (node (lf 10404224882845128286218) (lf 747682206042079258) (lf 10404224882845128286218) (lf 10404224882845128286218)) (lf 1614019) (lf 136904835670185) (lf 981891932828155950)) (node (node (lf 1324087979945549830) (lf 909818391979180070) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 8634058124478226456770) (lf 1007667) (lf 17247928402))) (node (node (node (lf 1006739467) (lf 1107962482066604044) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 1044943972181098566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 51132995510293) (lf 3277079)) (node (node (lf 99516339626131) (lf 8707745989688981749780) (lf 99516339626131) (lf 99516339626131)) (lf 138001528610971) (lf 14832804045) (lf 3539297)) (node (node (lf 85837127663781805736230924) (lf 1062934181702942746) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1026937276964839618) (lf 1941613) (lf 981896882039767116)) (node (node (lf 97318121824393) (lf 1071950177184923690) (lf 97318121824393) (lf 97318121824393)) (lf 112713566560397) (lf 1153058410315186360) (lf 7305604282303086018568))) (node (node (node (lf 112711552868493) (lf 747675611254013966) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959857203) (lf 1071984262045827154) (lf 3959857203) (lf 3959857203)) (lf 135804250415303) (lf 3309863)) (node (node (lf 10256777044238889312262) (lf 693636809342795798) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 12684992669) (lf 14966972575) (lf 3482023)) (node (node (lf 86441664369572614550798358) (lf 1044919783730774042) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 57729259987013) (lf 1648386740367253550) (lf 8855355976573503766558)) (node (node (lf 128655344107691) (lf 107757643006002) (lf 128655344107691) (lf 128655344107691)) (lf 44535523139655) (lf 1153060609606779068) (lf 882780299258789896)))) (node (node (node (node (lf 4630585349) (lf 7453160222693544607756) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 127550328815666) (lf 1433647) (lf 1433647)) (lf 8781650092566125297862) (lf 3195139)) (node (node (lf 113260302041231) (lf 6124994653782087483412) (lf 113260302041231) (lf 113260302041231)) (lf 1515577) (lf 14564270233) (lf 3522881)) (node (node (lf 84628054252200188107194376) (lf 882787995840184342) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 96718788214909369626001440) (lf 1908965) (lf 954870333855924252)) (node (node (lf 1319069) (lf 7453367402570055188518) (lf 1319069) (lf 1319069)) (lf 8560262142083443769540) (lf 9445818464107210014896) (lf 17247928370))) (node (node (node (lf 40134926016521) (lf 76973598982156) (lf 40134926016521) (lf 40134926016521)) (node (lf 105015105904783) (lf 1126035154961088562) (lf 105015105904783) (lf 105015105904783)) (lf 14027399313) (lf 3244301)) (node (node (lf 7674638256168252833928) (lf 765693303869227028) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 33539064487979) (lf 1126021967399051466) (lf 3260747)) (node (node (lf 102814874558611) (lf 9224119719063502241818) (lf 102814874558611) (lf 102814874558611)) (lf 46734412161093) (lf 1117020815994978472) (lf 900827140340645946)) (node (node (lf 11678318759) (lf 1071947978161930278) (lf 11678318759) (lf 11678318759)) (lf 1053962173398212802) (lf 8523817079) (lf 630578717978099720))) (node (node (node (lf 1812062219) (lf 1125976880844800012) (lf 1812062219) (lf 1812062219)) (node (lf 7583703085) (lf 1126008766681727046) (lf 7583703085) (lf 7583703085)) (lf 120960776315076) (lf 3424537)) (node (node (lf 117110136316053) (lf 909808496374530068) (lf 117110136316053) (lf 117110136316053)) (lf 1548349) (lf 14832738461) (lf 3342697)) (node (node (lf 121508719730843) (lf 1125984577425653786) (lf 121508719730843) (lf 121508719730843)) (lf 47833655336967) (lf 1639371844329504812) (lf 1117005970372755534)) (node (node (lf 12416524425) (lf 8781532978078582079530) (lf 12416524425) (lf 12416524425)) (lf 130306155323533) (lf 8523849851) (lf 747672310437429256))) (node (node (node (lf 112161729937549) (lf 882783596854001678) (lf 112161729937549) (lf 112161729937549)) (node (lf 12416622741) (lf 1071986461069115474) (lf 12416622741) (lf 12416622741)) (lf 135804116066455) (lf 3162411)) (node (node (lf 118207768879251) (lf 7305658333195195957270) (lf 118207768879251) (lf 118207768879251)) (lf 4228341807) (lf 1827033) (lf 3449251)) (node (node (lf 122606218076311) (lf 7305676356389798494246) (lf 122606218076311) (lf 122606218076311)) (lf 57729796874309) (lf 140203907735759) (lf 8855392030659290234956)) (node (node (lf 59926403964941) (lf 107759924707378) (lf 59926403964941) (lf 59926403964941)) (lf 52232104534031) (lf 140204578889967) (lf 8781559980984648679432)))) (node (node (node (node (lf 1006706695) (lf 693631313932140556) (lf 1006706695) (lf 1006706695)) (node (lf 61026049810447) (lf 135247849734194) (lf 61026049810447) (lf 61026049810447)) (lf 8781650092566125265038) (lf 3318163)) (node (node (lf 9346855575561) (lf 6125012668180596998164) (lf 9346855575561) (lf 9346855575561)) (lf 8120639513) (lf 51133398212635) (lf 3260741)) (node (node (lf 119307280507017) (lf 1071939182068908054) (lf 119307280507017) (lf 119307280507017)) (lf 1564833) (lf 1908841) (lf 963877533244899358)) (node (node (lf 15369347241) (lf 7453376409769309945894) (lf 15369347241) (lf 15369347241)) (lf 8560262142083443753096) (lf 974965) (lf 1071967772794011722))) (node (node (node (lf 110511187435657) (lf 891789697536802828) (lf 110511187435657) (lf 110511187435657)) (node (lf 131404458746023) (lf 1062957271447388228) (lf 131404458746023) (lf 131404458746023)) (lf 6107619411) (lf 3244303)) (node (node (lf 84672462880915) (lf 909808493555761172) (lf 84672462880915) (lf 84672462880915)) (lf 67623924949019) (lf 1126021967331803290) (lf 3227987)) (node (node (lf 120409073868947) (lf 765696604551594010) (lf 120409073868947) (lf 120409073868947)) (lf 1459212463857270853) (lf 15906726059) (lf 927851487487967304)) (node (node (lf 26940786663433) (lf 9076870032243798425638) (lf 26940786663433) (lf 26940786663433)) (lf 59928551710733) (lf 139654621749462) (lf 9224011622776840503304))) (node (node (node (lf 5033385995) (lf 675618014934253582) (lf 5033385995) (lf 5033385995)) (node (lf 11879702673) (lf 1062960569982271562) (lf 11879702673) (lf 11879702673)) (lf 120960574849172) (lf 3244315)) (node (node (lf 954862087519248530) (lf 81371645755412) (lf 954862087519248530) (lf 954862087519248530)) (lf 8389107741) (lf 14967070935) (lf 3342701)) (node (node (lf 8117288054694580748428) (lf 9224263834251578359834) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1468216364308684806) (lf 139104396091565) (lf 1117009268907638868)) (node (node (lf 32438747504683) (lf 909820591002435626) (lf 32438747504683) (lf 32438747504683)) (lf 130306960629901) (lf 1144052860663447738) (lf 891787497708077064))) (node (node (node (lf 43432789811215) (lf 1044913185855258638) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339772796967) (lf 130849669234770) (lf 31339772796967) (lf 31339772796967)) (lf 1108004270018969750) (lf 3326251)) (node (node (lf 118209782145171) (lf 765694403380854806) (lf 118209782145171) (lf 118209782145171)) (lf 12819325103) (lf 1810641) (lf 3416479)) (node (node (lf 122608365592727) (lf 765703203903062054) (lf 122608365592727) (lf 122608365592727)) (lf 119310502125765) (lf 1144046262788374702) (lf 88520081948684)) (node (node (lf 12684992683) (lf 108857154650162) (lf 12684992683) (lf 12684992683)) (lf 131405666967755) (lf 140204310257855) (lf 1071931485487513608))))) (node (node (node (node (node (lf 90117) (lf 639588118403596300) (lf 90117) (lf 90117)) (node (lf 130303739125901) (lf 111056177938482) (lf 130303739125901) (lf 130303739125901)) (lf 113813078204559) (lf 1056889)) (node (node (lf 81605370723237347941498886) (lf 909805195557945358) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 93696104730989123407757334) (lf 1126035154961088594) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14564384969) (lf 3309875)) (node (node (lf 963870386419859607) (lf 82468875419670) (lf 963870386419859607) (lf 963870386419859607)) (lf 17114325175) (lf 9445732885817342951584) (lf 927848735286345744)) (node (node (lf 8191210140627843104910) (lf 909818389160411174) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 128107668906183) (lf 62129856946281) (lf 88520753037334))) (node (node (node (lf 2617368583) (lf 765688907970199564) (lf 2617368583) (lf 2617368583)) (node (lf 131403519221931) (lf 1071986461069115442) (lf 131403519221931) (lf 131403519221931)) (lf 14027448521) (lf 3547567)) (node (node (lf 97316511015053) (lf 747678905359712276) (lf 97316511015053) (lf 97316511015053)) (lf 12416622761) (lf 67626072629275) (lf 3227975)) (node (node (lf 7969822190145161576584) (lf 7231871359099246788634) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515681) (lf 1621361843598065704) (lf 927848737299611694)) (node (node (lf 15302295724) (lf 909818389697478694) (lf 15302295724) (lf 15302295724)) (lf 1486237360290619402) (lf 974931) (lf 130852689133650))) (node (node (node (lf 109962438246537) (lf 1044912086343893004) (lf 109962438246537) (lf 109962438246537)) (node (lf 8781442908838841073806) (lf 1062957271984472132) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 64327135158293) (lf 3277077)) (node (node (lf 10182981059645553156100) (lf 81371645493268) (lf 10182981059645553156100) (lf 10182981059645553156100)) (lf 138001394393243) (lf 14832853197) (lf 3408225)) (node (node (lf 981886983952621714) (lf 909811792090644506) (lf 981886983952621714) (lf 981886983952621714)) (lf 954875284611965122) (lf 16846250155) (lf 927853686511222860)) (node (node (lf 12416524455) (lf 93463991697450) (lf 12416524455) (lf 12416524455)) (lf 114912724082829) (lf 2039929) (lf 675614716399370248))) (node (node (node (lf 81000834017446539126980612) (lf 7231871352502177021966) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879653521) (lf 1044946172009840714) (lf 11879653521) (lf 11879653521)) (lf 65426781003799) (lf 3162407)) (node (node (lf 47830836387863) (lf 1071938082960162836) (lf 47830836387863) (lf 47830836387863)) (lf 12685058221) (lf 17114587351) (lf 3342703)) (node (node (lf 17044242358287) (lf 1071941381092163610) (lf 17044242358287) (lf 17044242358287)) (lf 117661167575234) (lf 9298240007367613317292) (lf 8855274910680699322396)) (node (node (lf 102266259734699) (lf 1125993373518938154) (lf 102266259734699) (lf 102266259734699)) (lf 8707854107422429315212) (lf 68727732084845) (lf 1071931485487251464)))) (node (node (node (node (lf 1589394) (lf 666609718449569804) (lf 1589394) (lf 1589394)) (node (lf 15906349229) (lf 111058459639858) (lf 15906349229) (lf 15906349229)) (lf 131406606491847) (lf 2105593)) (node (node (lf 113811198713999) (lf 1107963581578231822) (lf 113811198713999) (lf 113811198713999)) (lf 135801968320663) (lf 16711885013) (lf 3408193)) (node (node (lf 31337759301641) (lf 82471157121046) (lf 31337759301641) (lf 31337759301641)) (lf 9371806279240076607646) (lf 15705342146) (lf 927848735823216664)) (node (node (lf 270361) (lf 91267250143270) (lf 270361) (lf 270361)) (lf 114912455598217) (lf 132507192107241) (lf 10805198898))) (node (node (node (lf 4765048839) (lf 1044912086343630860) (lf 4765048839) (lf 4765048839)) (node (lf 105015105904807) (lf 1126030756914511922) (lf 105015105904807) (lf 105015105904807)) (lf 16174948557) (lf 3293449)) (node (node (lf 114908697043081) (lf 8707610881700160389140) (lf 114908697043081) (lf 114908697043081)) (lf 16711622825) (lf 138003676356811) (lf 3162443)) (node (node (lf 10404368998033204142090) (lf 8560036932408750424090) (lf 10404368998033204142090) (lf 10404368998033204142090)) (lf 1630403) (lf 1117024664621449416) (lf 927848737836482614)) (node (node (lf 1324087980348203014) (lf 9224281855247157641254) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 981897982156300482) (lf 679987) (lf 135250735710290))) (node (node (node (lf 1812045835) (lf 1125976880844521484) (lf 1812045835) (lf 1812045835)) (node (lf 3288719405) (lf 1062958370959016006) (lf 3288719405) (lf 3288719405)) (lf 64327135043605) (lf 3293463)) (node (node (lf 117108525670547) (lf 882786898610257940) (lf 117108525670547) (lf 117108525670547)) (lf 138001260044443) (lf 16980353237) (lf 3178857)) (node (node (lf 86322065875085) (lf 1071941381091901466) (lf 86322065875085) (lf 86322065875085)) (lf 1630279) (lf 68727060930605) (lf 954876383787122766)) (node (node (lf 101716168335497) (lf 93466273398826) (lf 101716168335497) (lf 101716168335497)) (lf 121509793849485) (lf 1153058410315055288) (lf 693629114908885000))) (node (node (node (lf 112711552966797) (lf 7231889366900686536718) (lf 112711552966797) (lf 112711552966797)) (node (lf 3959873587) (lf 127551134302290) (lf 3959873587) (lf 3959873587)) (lf 135804653068487) (lf 3326247)) (node (node (lf 10256777044239291965446) (lf 693636811490279446) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 16980091053) (lf 17114587295) (lf 3424627)) (node (node (lf 86441664369572614550798350) (lf 1071941381495046170) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 40136939708425) (lf 1648379043718479918) (lf 9150512897748741242926)) (node (node (lf 128655344124075) (lf 1044942872669356082) (lf 128655344124075) (lf 128655344124075)) (lf 44535523139599) (lf 1153060608667254972) (lf 8560172030501967134728)))) (node (node (node (node (lf 1409392645) (lf 675616915422625804) (lf 1409392645) (lf 1409392645)) (node (lf 26941189349415) (lf 129749620506674) (lf 26941189349415) (lf 26941189349415)) (lf 8191291231262545068174) (lf 3227907)) (node (node (lf 113261375783055) (lf 675621311321653268) (lf 113261375783055) (lf 113261375783055)) (lf 3825655833) (lf 16711884953) (lf 3178821)) (node (node (lf 84122774184073) (lf 909809593604456470) (lf 84122774184073) (lf 84122774184073)) (lf 1564861) (lf 15906676933) (lf 878297595452440606)) (node (node (lf 1319065) (lf 882796791933206566) (lf 1319065) (lf 1319065)) (lf 8560226109437932765320) (lf 9445818464107209818288) (lf 111056177938465))) (node (node (node (lf 79791760605864921497911300) (lf 1125976880844259340) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 131404458746027) (lf 891820483862380612) (lf 131404458746027) (lf 131404458746027)) (lf 16174948497) (lf 3293453)) (node (node (lf 10134659219) (lf 765693306016710676) (lf 10134659219) (lf 10134659219)) (lf 34638576115755) (lf 999920078253801626) (lf 3293515)) (node (node (lf 120407060603027) (lf 765696602404110362) (lf 120407060603027) (lf 120407060603027)) (lf 42336097181701) (lf 16040960235) (lf 927848738104918074)) (node (node (lf 12215189671) (lf 91267250405414) (lf 12215189671) (lf 12215189671)) (lf 1679437) (lf 69827109511223) (lf 630578720125583368))) (node (node (node (lf 2885804043) (lf 666610815679496206) (lf 2885804043) (lf 2885804043)) (node (lf 7583703057) (lf 1107994367904088134) (lf 7583703057) (lf 7583703057)) (lf 990910679573102740) (lf 3473689)) (node (node (lf 810733705035423890) (lf 1044916484390404116) (lf 810733705035423890) (lf 810733705035423890)) (lf 4094124085) (lf 6376054863) (lf 3178861)) (node (node (lf 103914386137229) (lf 882790194863439898) (lf 103914386137229) (lf 103914386137229)) (lf 47834057990151) (lf 13429788193594314162220) (lf 1144027568137027662)) (node (node (lf 15637881001) (lf 9224254835848416624682) (lf 15637881001) (lf 15637881001)) (lf 130306960629957) (lf 68727731871803) (lf 765686706799460360))) (node (node (node (lf 112161730035853) (lf 891790796242960398) (lf 112161730035853) (lf 112161730035853)) (node (lf 12685058197) (lf 129750157590610) (lf 12685058197) (lf 12685058197)) (lf 1108007568621101254) (lf 3195179)) (node (node (lf 118208171548823) (lf 747680007018823702) (lf 118208171548823) (lf 118208171548823)) (lf 4228341791) (lf 1827025) (lf 3187075)) (node (node (lf 105014032031887) (lf 7453250308979743342630) (lf 105014032031887) (lf 105014032031887)) (lf 57730333745221) (lf 132507191861423) (lf 74770146402312)) (node (node (lf 11068532865974057410572) (lf 1107993268392067122) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 61028197556239) (lf 140204578889919) (lf 9224281838754483224584)))) (node (node (node (node (lf 1543577607) (lf 693631316213841932) (lf 1543577607) (lf 1543577607)) (node (lf 61026049777679) (lf 137447141425202) (lf 61026049777679) (lf 61026049777679)) (lf 8781650092016033906830) (lf 3326211)) (node (node (lf 82208726765350394861289480) (lf 693635709831168020) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 12416639157) (lf 52232909905995) (lf 3293509)) (node (node (lf 101715094446217) (lf 82471157383190) (lf 101715094446217) (lf 101715094446217)) (lf 1548473) (lf 66528037642313) (lf 981891931754414110)) (node (node (lf 12081004712) (lf 891803991187963942) (lf 12081004712) (lf 12081004712)) (lf 1663051) (lf 1007733) (lf 127550328815649))) (node (node (node (lf 110512261177481) (lf 891789699818504204) (lf 110512261177481) (lf 110512261177481)) (node (lf 131403384938639) (lf 1071964470836346948) (lf 131403384938639) (lf 131403384938639)) (lf 1522266157846528083) (lf 3293455)) (node (node (lf 1220629) (lf 81369363791892) (lf 1220629) (lf 1220629)) (lf 67623924883483) (lf 6241820749) (lf 3277139)) (node (node (lf 837756402579759250) (lf 8707628899397204787226) (lf 837756402579759250) (lf 837756402579759250)) (lf 1459208065542299652) (lf 16846282987) (lf 963880284506996808)) (node (node (lf 31338833174537) (lf 9224443984833743274022) (lf 31338833174537) (lf 31338833174537)) (lf 59928820162629) (lf 139654621749430) (lf 666607514997129224))) (node (node (node (lf 5033517067) (lf 693632411296284686) (lf 5033517067) (lf 5033517067)) (node (lf 16174686383) (lf 1071967769371230282) (lf 16174686383) (lf 16174686383)) (lf 1761367) (lf 3277083)) (node (node (lf 954862087519273109) (lf 1107966880113115156) (lf 954862087519273109) (lf 954862087519273109)) (lf 12685107381) (lf 14967070927) (lf 3211631)) (node (node (lf 8117414157133615939732) (lf 909811792627712026) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1468220762355195910) (lf 9298240007368016167084) (lf 981902379597906006)) (node (node (lf 1342097980676988938) (lf 1044928579018309674) (lf 1342097980676988938) (lf 1342097980676988938)) (lf 8707854109071898132676) (lf 1144052860663316666) (lf 909801896485994504))) (node (node (node (lf 43433863553039) (lf 1071934784022134798) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772796951) (lf 1108016358136594514) (lf 31339772796951) (lf 31339772796951)) (lf 1108007568553853078) (lf 3391789)) (node (node (lf 118209782210711) (lf 765694405528338454) (lf 118209782210711) (lf 118209782210711)) (lf 12819325087) (lf 1810593) (lf 3441021)) (node (node (lf 122608365592719) (lf 9076563787469136674854) (lf 122608365592719) (lf 122608365592719)) (lf 128106595147973) (lf 1080995317913600174) (lf 141296640081932)) (node (node (lf 11611234445) (lf 1044943972181000242) (lf 11611234445) (lf 11611234445)) (lf 114912858300559) (lf 9445881521099733975230) (lf 74774575988744))))) (node (node (node (node (node (lf 90119) (lf 666609714020384780) (lf 90119) (lf 90119)) (node (lf 11879686285) (lf 1044946171204288562) (lf 11879686285) (lf 11879686285)) (lf 131406606491851) (lf 1056881)) (node (node (lf 81605370723245044522893318) (lf 1044913185855520782) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 135802102669479) (lf 1126027458379677800) (lf 135802102669479) (lf 135802102669479)) (lf 16711885015) (lf 3359031)) (node (node (lf 963870386419851410) (lf 1044917583901769750) (lf 963870386419851410) (lf 963870386419851410)) (lf 12819226783) (lf 1925349) (lf 963877532305375248)) (node (node (lf 8191210140627843072142) (lf 91264968441894) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 119310502125705) (lf 62129722695729) (lf 88521021472794))) (node (node (node (lf 4764852231) (lf 882782497342373900) (lf 4764852231) (lf 4764852231)) (node (lf 97318524477583) (lf 129750157590578) (lf 97318524477583) (lf 97318524477583)) (lf 16174948559) (lf 3178761)) (node (node (lf 114908697059469) (lf 7231871355800711905300) (lf 114908697059469) (lf 114908697059469)) (lf 12416622745) (lf 138003542139083) (lf 3260743)) (node (node (lf 7969822190145161560200) (lf 7305658335394219212826) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1450145) (lf 136905372803241) (lf 954870335063883822)) (node (node (lf 1368103) (lf 8560199068592405823526) (lf 1368103) (lf 1368103)) (lf 120410416455883) (lf 974899) (lf 130850541650002))) (node (node (node (lf 109962438312073) (lf 1071933684510769164) (lf 109962438312073) (lf 109962438312073)) (node (lf 8781505959783715651726) (lf 1126007667170377796) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 64327403610181) (lf 3326229)) (node (node (lf 86321931657363) (lf 1125981278890770452) (lf 86321931657363) (lf 86321931657363)) (lf 105015911211163) (lf 16980353243) (lf 3440993)) (node (node (lf 1286173) (lf 84667898675226) (lf 1286173) (lf 1286173)) (lf 1026932878649893058) (lf 15772246187) (lf 954875284275494988)) (node (node (lf 11342766217) (lf 1044928579018047530) (lf 11342766217) (lf 11342766217)) (lf 121509793849541) (lf 113643749955258445950812216) (lf 675614718681071624))) (node (node (node (lf 81000834017453136196747268) (lf 7453232281387094294542) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16174686377) (lf 1071967769774112842) (lf 16174686377) (lf 16174686377)) (lf 65426780905495) (lf 3211559)) (node (node (lf 10256632915856673923078) (lf 1125981278891311124) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 12685058205) (lf 14967038111) (lf 3408241)) (node (node (lf 34636696870935) (lf 84670180638746) (lf 34636696870935) (lf 34636696870935)) (lf 117661570228418) (lf 1957999) (lf 7822320292945868685340)) (node (node (lf 1053944579064430763) (lf 891820483057057842) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 8707854109071898083468) (lf 114852675792889672658288700) (lf 74774575726600)))) (node (node (node (node (lf 872488965) (lf 9224038646573628030988) (lf 872488965) (lf 872488965)) (node (lf 15906218125) (lf 1107996566926999602) (lf 15906218125) (lf 15906218125)) (lf 122609439662223) (lf 2105585)) (node (node (lf 113811198828687) (lf 1125977980356149262) (lf 113811198828687) (lf 113811198828687)) (lf 855785096552431766) (lf 14564368537) (lf 3440961)) (node (node (lf 48929945346057) (lf 1107967979624480790) (lf 48929945346057) (lf 48929945346057)) (lf 499761) (lf 15906709733) (lf 954870333587488792)) (node (node (lf 270353) (lf 1125991174495420454) (lf 270353) (lf 270353)) (lf 119310502109321) (lf 132507192074417) (lf 17247649842))) (node (node (node (lf 1122313) (lf 1062926485121548300) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 135247850012722) (lf 96218744414351) (lf 96218744414351)) (lf 14027432081) (lf 3326217)) (node (node (lf 7674638256168252850316) (lf 8781397857995132813332) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16711622809) (lf 138003676356763) (lf 3195211)) (node (node (lf 10404369013426366930954) (lf 8707610884998695272474) (lf 10404369013426366930954) (lf 10404369013426366930954)) (lf 1663171) (lf 1117024664621449384) (lf 954870335600754742)) (node (node (lf 100617059377319) (lf 1044926379995054118) (lf 100617059377319) (lf 100617059377319)) (lf 1053955576194228418) (lf 13651140118578578735154) (lf 137447141425185))) (node (node (node (lf 2885787659) (lf 1044912087149379596) (lf 2885787659) (lf 2885787659)) (node (lf 3288719401) (lf 1071965570347974726) (lf 3288719401) (lf 3288719401)) (lf 119311307415701) (lf 3375385)) (node (node (lf 117110136283283) (lf 891794097865015316) (lf 117110136283283) (lf 117110136283283)) (lf 855787295844155546) (lf 14832803997) (lf 3211625)) (node (node (lf 103914386186381) (lf 84670180376602) (lf 103914386186381) (lf 103914386186381)) (lf 47834058006599) (lf 62129722466349) (lf 963883583041880142)) (node (node (lf 11879653513) (lf 1125993373518676010) (lf 11879653513) (lf 11879653513)) (lf 130305886871693) (lf 1153058409375531192) (lf 8559982879317617229832))) (node (node (node (lf 94568470151309) (lf 7453250295785603809294) (lf 94568470151309) (lf 94568470151309)) (node (lf 1378133375436881971) (lf 1108013059601662034) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 122609976533143) (lf 3457321)) (node (node (lf 87421443301523) (lf 693636813771980822) (lf 87421443301523) (lf 87421443301523)) (lf 16980091037) (lf 106390194915959185433296928) (lf 3252619)) (node (node (lf 87421577519247) (lf 765703199473877030) (lf 87421577519247) (lf 87421577519247)) (lf 44535120453641) (lf 1648386740299874350) (lf 9298086850338686091310)) (node (node (lf 1417261) (lf 1062957271447273522) (lf 1417261) (lf 1417261)) (lf 61028197556295) (lf 2089087) (lf 891787498513547272)))) (node (node (node (node (lf 4630618117) (lf 6272586616372495335436) (lf 4630618117) (lf 4630618117)) (node (lf 25841409253391) (lf 130849266352178) (lf 25841409253391) (lf 25841409253391)) (lf 8781587041621250719886) (lf 3260675)) (node (node (lf 113261375897743) (lf 675621313469136916) (lf 113261375897743) (lf 113261375897743)) (lf 3825639449) (lf 1794139) (lf 3195205)) (node (node (lf 101715094462613) (lf 909809595886157846) (lf 101715094462613) (lf 101715094462613)) (lf 1564857) (lf 1941733) (lf 900827138461597726)) (node (node (lf 1319057) (lf 8781532975879558823974) (lf 1319057) (lf 1319057)) (lf 8560262138234951729288) (lf 9445818464106941382832) (lf 111061479604298))) (node (node (node (lf 79791760605869319544422404) (lf 882782498282045452) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 131403384971407) (lf 8781541999571487998020) (lf 131403384971407) (lf 131403384971407)) (lf 5839167571) (lf 3326221)) (node (node (lf 10403094675) (lf 882786895388885012) (lf 10403094675) (lf 10403094675)) (lf 32439015923739) (lf 1126021967399051418) (lf 3342667)) (node (node (lf 102815008776339) (lf 7231889373497756303386) (lf 102815008776339) (lf 102815008776339)) (lf 46734143692805) (lf 16846266603) (lf 954870335869190202)) (node (node (lf 12215238823) (lf 1107976775717765158) (lf 12215238823) (lf 12215238823)) (lf 59928551710789) (lf 69826975031351) (lf 8559919828922833928200))) (node (node (node (lf 5033287691) (lf 666610817961197582) (lf 5033287691) (lf 5033287691)) (node (lf 11879702701) (lf 1126008766682005574) (lf 11879702701) (lf 11879702701)) (lf 120960776315028) (lf 3490073)) (node (node (lf 954848893111279762) (lf 1062930883168321556) (lf 954848893111279762) (lf 954848893111279762)) (lf 4094124061) (lf 6376054815) (lf 3244397)) (node (node (lf 121506572181645) (lf 9224254827052323602458) (lf 121506572181645) (lf 121506572181645)) (lf 1468220762757857351) (lf 1639378441399271468) (lf 963886881576763476)) (node (node (lf 15637749897) (lf 9224263843047671382058) (lf 15637749897) (lf 15637749897)) (lf 121509793800333) (lf 139105067032763) (lf 765686708946944008))) (node (node (node (lf 1171471) (lf 909805195020877838) (lf 1171471) (lf 1171471)) (node (lf 103366442524820) (lf 1108015258624950354) (lf 103366442524820) (lf 103366442524820)) (lf 999917878962077846) (lf 3244331)) (node (node (lf 118209782161559) (lf 747680009300525078) (lf 118209782161559) (lf 118209782161559)) (lf 4228309039) (lf 1826977) (lf 3219847)) (node (node (lf 122606218076303) (lf 765703201621360678) (lf 122606218076303) (lf 122606218076303)) (lf 57729259970569) (lf 140203773255855) (lf 74775448141832)) (node (node (lf 11879686315) (lf 1126007667169984562) (lf 11879686315) (lf 11879686315)) (lf 61028197523471) (lf 140204578824383) (lf 1044909887320637448)))) (node (node (node (node (lf 2617319431) (lf 747674509460684812) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122137102) (lf 1062977062656868402) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1712209) (lf 3350935)) (node (node (lf 82209907429036952849072140) (lf 693635711978651668) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12416639145) (lf 67626072694859) (lf 3342661)) (node (node (lf 119307280490633) (lf 1125982378402660374) (lf 119307280490633) (lf 119307280490633)) (lf 1548465) (lf 62129453998121) (lf 954870334661230632)) (node (node (lf 125356406571176) (lf 8707755006783841157158) (lf 125356406571176) (lf 125356406571176)) (lf 1486237360290627659) (lf 958547) (lf 127554154201170))) (node (node (node (lf 110512261243017) (lf 909804096046317580) (lf 110512261243017) (lf 110512261243017)) (node (lf 131404458745999) (lf 107759924822084) (lf 131404458745999) (lf 131404458745999)) (lf 1744981) (lf 3375377)) (node (node (lf 15944596496389) (lf 1044916484390141972) (lf 15944596496389) (lf 15944596496389)) (lf 94905178124558541550665770) (lf 6241755165) (lf 3342675)) (node (node (lf 981871590655615122) (lf 765696606833295386) (lf 981871590655615122) (lf 981871590655615122)) (lf 1459212463588810756) (lf 16040943819) (lf 981894683016511560)) (node (node (lf 57727112241161) (lf 882798990016790570) (lf 57727112241161) (lf 57727112241161)) (lf 59929625468997) (lf 1144050661371592886) (lf 666607517144612872))) (node (node (node (lf 1155085) (lf 693632413443768334) (lf 1155085) (lf 1155085)) (node (lf 11879686313) (lf 111058459705418) (lf 11879686313) (lf 11879686313)) (lf 48934106587207) (lf 3391773)) (node (node (lf 1237015) (lf 1125981278891032596) (lf 1237015) (lf 1237015)) (lf 12685107373) (lf 17114587355) (lf 3244399)) (node (node (lf 8117414157133615939724) (lf 909811794909413402) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1468220762757849094) (lf 8855504637150434525356) (lf 7822320286348798918672)) (node (node (lf 1342104577746755594) (lf 1062942977796227114) (lf 1342104577746755594) (lf 1342104577746755594)) (lf 8117504253868195217548) (lf 1135045110511911098) (lf 74772294025224))) (node (node (node (lf 43433863667727) (lf 78073110609934) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339772698647) (lf 1126030756914511954) (lf 31339772698647) (lf 31339772698647)) (lf 1777753) (lf 3359023)) (node (node (lf 819742003801809042) (lf 882787994900512790) (lf 819742003801809042) (lf 819742003801809042)) (lf 17114325179) (lf 1777873) (lf 3383707)) (node (node (lf 7010483411371519295630) (lf 9224137740059081523238) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 110514274869385) (lf 1144046262788145326) (lf 88520216166414)) (node (node (lf 15906218155) (lf 1071965570347876402) (lf 15906218155) (lf 15906218155)) (lf 114912858267791) (lf 9445881521099197104318) (lf 1107960283043348488))))) (node (node (node (node (node (lf 141837671120900) (lf 7453151215494289850380) (lf 141837671120900) (lf 141837671120900)) (node (lf 15906250925) (lf 1062960569982206002) (lf 15906250925) (lf 15906250925)) (lf 122609439694991) (lf 2105599)) (node (node (lf 96217938927759) (lf 1071934784022396942) (lf 96217938927759) (lf 96217938927759)) (node (lf 135802505322663) (lf 1126030756914561134) (lf 135802505322663) (lf 135802505322663)) (lf 14564384921) (lf 3359035)) (node (node (lf 1253401) (lf 1062931982679687190) (lf 1253401) (lf 1253401)) (lf 17114325167) (lf 1876163) (lf 981891930814890000)) (node (node (lf 270367) (lf 1044926379994791974) (lf 270367) (lf 270367)) (lf 128106595147913) (lf 111225898279995991730552880) (lf 91270270304294))) (node (node (node (lf 2617434119) (lf 909804095509250060) (lf 2617434119) (lf 2617434119)) (node (lf 131403519221927) (lf 1126029657402867762) (lf 131403519221927) (lf 131403519221927)) (lf 14027448465) (lf 3211529)) (node (node (lf 97316511015049) (lf 7305658332095684329492) (lf 97316511015049) (lf 97316511015049)) (lf 16711622837) (lf 121510733373595) (lf 3293511)) (node (node (lf 1269787) (lf 7453232287984164061210) (lf 1269787) (lf 1269787)) (lf 9445588753034933305504) (lf 132506789159081) (lf 963877534318641198)) (node (node (lf 1324083581899038726) (lf 8781559997477323096102) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 129207314800843) (lf 1007699) (lf 10805477458))) (node (node (node (lf 900812294652559497) (lf 76973599244300) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8781505959783715618958) (lf 909835981883523142) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 48933972254741) (lf 3211543)) (node (node (lf 99516071190675) (lf 882786896328556564) (lf 99516071190675) (lf 99516071190675)) (lf 138001528610987) (lf 14832853149) (lf 3514795)) (node (node (lf 15944730714125) (lf 1044919782925025306) (lf 15944730714125) (lf 15944730714125)) (lf 1026937276696404162) (lf 9224444023324234301610) (lf 963882483530252364)) (node (node (lf 15637749927) (lf 1062942977795964970) (lf 15637749927) (lf 15637749927)) (lf 130305886871749) (lf 136905775456441) (lf 693629112761401352))) (node (node (node (lf 95118293082253) (lf 747675608972312590) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686353) (lf 1126010965705261130) (lf 16174686353) (lf 16174686353)) (lf 103367511432038939215151126) (lf 3227943)) (node (node (lf 10256777031044749778950) (lf 6125012669280108625942) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 16980091061) (lf 17114587343) (lf 3457393)) (node (node (lf 34636696838159) (lf 1125984577425915930) (lf 34636696838159) (lf 34636696838159)) (lf 1646665) (lf 1648386740367253582) (lf 8855220868584682405918)) (node (node (lf 128654538801323) (lf 909834881834975282) (lf 128654538801323) (lf 128654538801323)) (lf 1695823) (lf 139105067180221) (lf 1125974681821003784)))) (node (node (node (node (lf 1409359877) (lf 675616913275142156) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486540) (lf 1126010965704917042) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 131405532684431) (lf 3162371)) (node (node (lf 95668115996815) (lf 1125977980356427790) (lf 95668115996815) (lf 95668115996815)) (lf 1107989974287310998) (lf 16711885001) (lf 3473729)) (node (node (lf 84628054252200188107210760) (lf 1125982378402398230) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1056817) (lf 15638241477) (lf 963877532842246168)) (node (node (lf 1319071) (lf 7305793449980110340134) (lf 1319071) (lf 1319071)) (lf 128106595131529) (lf 9445818464107210014928) (lf 10805477426))) (node (node (node (lf 40133315338247) (lf 1071933684510507020) (lf 40133315338247) (lf 40133315338247)) (node (lf 131403384971431) (lf 137447141703730) (lf 131403384971431) (lf 131403384971431)) (lf 16174948553) (lf 3178765)) (node (node (lf 7674638256168252850312) (lf 747678909788897300) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1531963) (lf 138003407790235) (lf 3244363)) (node (node (lf 10404369013426501148682) (lf 747682208323780634) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 1613893) (lf 1080992018976014504) (lf 963877534855512118)) (node (node (lf 100067236446375) (lf 1062940778772971558) (lf 100067236446375) (lf 100067236446375)) (lf 1053962173263995074) (lf 2023543) (lf 137449758998610))) (node (node (node (lf 5033271307) (lf 1071933684913651724) (lf 5033271307) (lf 5033271307)) (node (lf 3288719377) (lf 108859436449862) (lf 3288719377) (lf 3288719377)) (lf 121510330671253) (lf 3408153)) (node (node (lf 117108525703317) (lf 909808494092828692) (lf 117108525703317) (lf 117108525703317)) (lf 1126004373065261226) (lf 16980353229) (lf 3309929)) (node (node (lf 121506572230797) (lf 1107970178647736346) (lf 121506572230797) (lf 121506572230797)) (lf 43435608825863) (lf 1639378441600868428) (lf 981897981551394894)) (node (node (lf 15637815465) (lf 882798990956462122) (lf 15637815465) (lf 15637815465)) (lf 114912724033677) (lf 2056315) (lf 747672308289945608))) (node (node (node (lf 112160656195725) (lf 765690007481827342) (lf 112160656195725) (lf 112160656195725)) (node (lf 1482805) (lf 1126027458379579474) (lf 1482805) (lf 1482805)) (lf 135804653068439) (lf 3506473)) (node (node (lf 100615582834835) (lf 747680004871340054) (lf 100615582834835) (lf 100615582834835)) (lf 1564735) (lf 1827037) (lf 3424633)) (node (node (lf 105014032031895) (lf 7231889380094826070054) (lf 105014032031895) (lf 105014032031895)) (lf 57729259986953) (lf 132507192090831) (lf 8855392028460266979400)) (node (node (lf 59927477723179) (lf 1071964470836232242) (lf 59927477723179) (lf 59927477723179)) (lf 43435743043599) (lf 115457138711704186634616894) (lf 909801897023062024)))) (node (node (node (node (lf 4630683653) (lf 693631311784656908) (lf 4630683653) (lf 4630683653)) (node (lf 61026049810471) (lf 7785300018) (lf 61026049810471) (lf 61026049810471)) (lf 8781650092566125297806) (lf 3293443)) (node (node (lf 1187857) (lf 675621315750838292) (lf 1187857) (lf 1187857)) (lf 3825541145) (lf 51133398278219) (lf 3227973)) (node (node (lf 119307280507029) (lf 1044917583902031894) (lf 119307280507029) (lf 119307280507029)) (lf 1564849) (lf 1876165) (lf 927848736225869854)) (node (node (lf 12148121769) (lf 882796794214907942) (lf 12148121769) (lf 12148121769)) (lf 8560262142083443769480) (lf 9445818463007429755056) (lf 111059332120650))) (node (node (node (lf 92919001391241) (lf 882782500563746828) (lf 92919001391241) (lf 92919001391241)) (node (lf 105015105872015) (lf 9224263857341322543172) (lf 105015105872015) (lf 105015105872015)) (lf 6107603027) (lf 3211535)) (node (node (lf 10403111059) (lf 891794094777843732) (lf 10403111059) (lf 10403111059)) (lf 67623924949035) (lf 1126020867820175514) (lf 3195219)) (node (node (lf 120407194820755) (lf 7305676349792728727578) (lf 120407194820755) (lf 120407194820755)) (lf 46734412128261) (lf 15906726091) (lf 981891933633462330)) (node (node (lf 1384489) (lf 1125991174495682598) (lf 1384489) (lf 1384489)) (lf 42336231399437) (lf 140204310192311) (lf 639585917232857096))) (node (node (node (lf 2885902347) (lf 675618012786769934) (lf 2885902347) (lf 2885902347)) (node (lf 11879702697) (lf 1044946171204354122) (lf 11879702697) (lf 11879702697)) (lf 118761551593620) (lf 3195163)) (node (node (lf 954862087250813074) (lf 1071938082557280276) (lf 954862087250813074) (lf 954862087250813074)) (lf 8389107757) (lf 8523603999) (lf 3309933)) (node (node (lf 6936696433977169445004) (lf 8560181047596826542106) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12027664488512367419398) (lf 139104396091597) (lf 981901280086278228)) (node (node (lf 1400875) (lf 909820588720734250) (lf 1400875) (lf 1400875)) (lf 130305886822541) (lf 1144052860663447770) (lf 882780298319118344))) (node (node (node (lf 25840603766799) (lf 78070828908558) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 1126029657402867794) (lf 1499191) (lf 1499191)) (lf 1108007568621101206) (lf 3309867)) (node (node (lf 118208171532435) (lf 9076545764274534137878) (lf 118208171532435) (lf 118208171532435)) (lf 12819325111) (lf 1810649) (lf 3391869)) (node (node (lf 105014031999119) (lf 8560054953404329705510) (lf 105014031999119) (lf 105014031999119)) (lf 114912455614661) (lf 1144046262788374734) (lf 88519813513224)) (node (node (lf 97318390292621) (lf 909835981346619442) (lf 97318390292621) (lf 97318390292621)) (lf 114912858300615) (lf 140204310388927) (lf 1062924286098554888)))) (node (node (node (node (lf 4764803079) (lf 765688905822715916) (lf 4764803079) (lf 4764803079)) (node (lf 97318524510375) (lf 1071984262045827122) (lf 97318524510375) (lf 97318524510375)) (lf 5436448785) (lf 3449251)) (node (node (lf 82209907429036952849055752) (lf 693635714260353044) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12416639129) (lf 50033349713947) (lf 3162439)) (node (node (lf 6789122479188201341064) (lf 6272640667264605274138) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1548449) (lf 1621361844068098088) (lf 954870334929666092)) (node (node (lf 15302230184) (lf 8781541983078813581350) (lf 15302230184) (lf 15302230184)) (lf 1486230763086635018) (lf 958515) (lf 127552006717522))) (node (node (node (lf 92369178460297) (lf 8560199054298754662412) (lf 92369178460297) (lf 92369178460297)) (node (lf 7010555477762724118670) (lf 1107993268392181828) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 64327135158341) (lf 3440913)) (node (node (lf 10182981046451145187332) (lf 1062930883168059412) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 103916399583387) (lf 8389369885) (lf 3424599)) (node (node (lf 981886983952629915) (lf 882790193923768346) (lf 981886983952629915) (lf 981886983952629915)) (lf 1459212463857246212) (lf 16040943787) (lf 1080973874818842696)) (node (node (lf 10920724719606218145800) (lf 891806189405749290) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 59928551661581) (lf 136356019486902) (lf 666607519426314248))) (node (node (node (lf 15944059559947) (lf 693632415725469710) (lf 15944059559947) (lf 15944059559947)) (node (lf 11879686289) (lf 1107996566927065162) (lf 11879686289) (lf 11879686289)) (lf 65426781003847) (lf 3473695)) (node (node (lf 17044108140551) (lf 1044916485195890708) (lf 17044108140551) (lf 17044108140551)) (lf 12685107357) (lf 14967070879) (lf 3285391)) (node (node (lf 8117414157133615890572) (lf 1044919782925287450) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 118211393167559) (lf 9298240007368015970476) (lf 8855355973274968883224)) (node (node (lf 1342104577880973322) (lf 1071950177185185834) (lf 1342104577880973322) (lf 1342104577880973322)) (lf 8707800064226900869260) (lf 1144052309766652090) (lf 1044909887320375304))) (node (node (node (lf 81604190059559036492267526) (lf 1125977980355887118) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 30239992635415) (lf 135247850012754) (lf 30239992635415) (lf 30239992635415)) (lf 8120901657) (lf 3195187)) (node (node (lf 963857191877664914) (lf 891795194289471510) (lf 963857191877664914) (lf 963857191877664914)) (lf 12819292335) (lf 1777825) (lf 3539327)) (node (node (lf 8191075032088930599054) (lf 882796790993535014) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 128107132035271) (lf 1144045712696787118) (lf 88520618819604)) (node (node (lf 103915460059277) (lf 108859436351538) (lf 103915460059277) (lf 103915460059277)) (lf 122609439695047) (lf 1056895) (lf 1125974681821265928))))))
set_option maxRecDepth 524288 in
private def p22407 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34309863100c51bbe16e820e8ddb145c1a446eb83e20ee42aa46df87ce0e7a36ac39f0d9b0d9c1d983448d971844549835a8d8302d40a581408d130ee41cf468589861a122ffc29d0ddd07ce30081f28bdf17fc2f7409b831a026a2e2c6030b8902760c6809c8223062c088410f8316043a2f2c6010bc9186e344861a8c8b1a2432246358d1218d2316c6890c59192e360864a8c671b04319462b8d8218aa2d6c6f10b591afe37886be8cb71b7c32d46438dbe190a362c6ed0da918c637686308d871bd436646278dea189a347c6f30d9516b637585ac89db1b14276460f8d8613b2188c68f0621001e30780068c37186c00346118c22001a0b4c18702d105ae0c3816a8c13136c58e44cb8c12132a056c19501591ba60ca86f88c1b0ca437441e185ba0782305c329163d181e1948b0a8163065405840af832a02ba0adc19102b50d16194834482b306440ac41578322055a1d6c32d075906160c781848303063c0c045958c1a16522c9c60d0b25164630685908b1f18342c7434386520d0a1a4c32906910d8e195836286c30cac1b043a9865a0ea21d8c32d076104960c981248243064c09043ab865a0eaa1d7c32d075d17ae30485ea8b9b182c2e645cb8c16172a2e4c60b0b9105fe0c7817e8307063c0c145fd8c0e17f22fdc6070bf517a630485e884a30ca412840f5832603d2364c4c716510576174815c8d230c4427686c90d212d560b6809096a7103c1b24b51814201c25a7c0b702da050a37ec5a10dfa28c42d58a828dfb169c350c5a9143116862d1841b8b4a168450d4415843608644b84249883613cc20a424384860c5c124463980a218e233ec6fd0cf919ae015866a8caf04bc35086f50cad2aa60128aa8969b14e410181e88c2b18540034b4b845a06d2598cb3106b1198619686608c771b0431d4b49837a06a25a3c0ef007d2d1636e86a2968700ac5648a888dbb1bb436e4b418356185e00386170cd12b4e02d8ad2967f0d7459ec0070d421bd430846db8dea1b6a59dc45b06b92abe02d8aae95730da419d463982c600840428007157218e2056c25f01592ce62b5839f166f1acc3704b3589c611ca1cac11b01ad0e4e1c984fd07292c762108b1c965710a426185028df310c405644cb899617a20afc19102bd07860f08b228d8f097c10742518a1e094207ac0f5053e1b1a374c51306891b9627784f307c119e624184e10846140a094c0070cf204a2363c487024119ae33581a88d1b08b40f546858c4212d233dc32b06fa0d12330c5450a150336066800a8c47188c330466d8a22142a1a3c517068d194e0df86530cbb1ba433641498316052232ac311021e1a34328c6f10ca118fe5958310813f062c088809f0ca21bc431f464f8dfa1a12320c6c70ca9188605a800a8b13028420945638c4219022a5c3290a260d220a4c1110ac60522128c38f068907ce128854b05ae07cc2c486e50cf5158e32e86f90c9d157e2b185050abd2cce05b800a96630cf4597c6930d3d1bde37c86f68d371b0434d4acb80aa0e7a312c6f30c4919ae3358acb06b52cb630384e70a052cae30f868c96530b940c880c90266056a582c60b16092c9e0c882df05ee0c9a377c2ff0ddd2c9628881a0964709541074b158652108c26d8b1f162a140c1d284890691165e306842f0b2d2c863068596963f13042618348963b0e94209468b8d160c4258dc5830ad52c662d5889a962b108c58a8502962f0ca41a34b1586f2104a364c6230d911bbe0d6828c8c3f187c3774b138a7a142a0aec19109a201ac0ae4b1189e2104a587c3a50965191e37a864686cb0cac1b246598dda1962586c2b913792c2e287834696130c4c13a4b078a6a1582582c5290b992c0e29a855c960314d4289850a95ff145428b83da823f064c08f417d831e05f257ec5350a1525e64b6859f12f12bee17b82cc95f30cac0054af784e2070c0d04af181a62bc406c4af58bba2bce30484cf0bd52bc62468aee955f0e7c55781dc8247064c248812295df064c0914aed8d5e1ae2575c08515c61a8a574c5430a152b9e194800a95cb14fc2854ae38dda18e2570c32d0a8a0ec2373c5f10b811a1e37e86868c0b14ec28545878c0a161c18886e70dd21a3a372c6f90dc92b7e0fd806c95bb19c4369c6f30da52b6e55b86728c931b7c3244ac995920d62353c6c10d4d2b6655d83a28c27184c0034ad780a608540ef46799572196230ec61d0cf12b5633b8619800e185e30c861695a70e8c5578a9495a32a9c1ac4acf8c3a19aa566c66b06ba2b2e30e86a88c6f1bd431b4ac98d4e1b0433446af8dda1aba563c32d07920d22096c04b028e04b235dc6df0d752b1601581a89587085c0ed4ac18166002a55fc36906b1030e0a38013018519fe13681ab0cca19fa317c6f30c5d1a0636f8680957b0e8455dc0070d5e2ae63768612956f19940d34ab580b60e82559c6b307452ac6551833a955f19dc359c6c10d652ab61da83a0955701641d14aa987460d74553ca930d592a961d0833f15471aac349c6f30d252a8600b833e953f02840494a9d83da076a54dc3ed0ad52a661da833e952f06ac3d481de952b015c0ef4a938dea1a8233ac6ed0ce92a4610b8a8d151f06ac3d4c6730ccb1bd4332479187da0d723c6c78d0b5616743c8478d8f52167c3c64a8d80ae085c0ef4a8b87da0e8a544c02b0355) (q (ReplayFast.packedGroup 6 0x21ce43d887307da21d265ac1fb1969335e2888ae8996b079c0f48c4d196933560fd81fd07c9334e27783e499a3123c24583469973145c2a28cb10346067c0f482db197117ee18185fa999f1514666ccc30759332e2bb8cc98afe331e12d8b20998b19e427083470902140a661c5170dda0ebc1a2848909b613042118502998315141d68ae1197f0d841b28b2b89b22caa65ec3b7067532d60fd8c19195632d40d1460f8c1e179265bc1e903ce067c0d18cb105b632da65ac2db196932ee16581409973151463c81e7196f0be465ac257064d057e268815e996713340af4cb183460a8c0cf4caf83a2067a656c1d1034132ae0fd8c190546068a654c42f0b29329e0e28ca0994b08ec0da49fb93f60dac4f54ca38992140a650c19f05c6068264fc471020132760e381b287c70b6c0d143df87c613e41ef4c9b85ca068a64ccadf00e6066c21681c5015d325e2dd85c1090a173264ac4e70bf918b6316869c99270dac19d4c91821200d2647cc670a45320e641868c991b07ac16e81e6991709940d84b2b89062caa150c2a10b9908061008c89858207a2643c6970d5e2b2a1eec4c307b932060d88c8103d532161e283790a05320e0d88c8183ce0bdc14e8c7698ff07ac63b81e698fb0c0407d84e5030931ee27484eb0afd31e62a281e898ef097416e832698eb112c19e4c73858a0c9a638c35f0825064e0ca8193038a00fa637c195031e08b40474c6d80a6186a635c2e70aae132c37645e98ab6157417384cf0bd131a61b4852106b2319e35386ce98cb10ac2ca4c63885e163a630c4e502fd317e2f885b8963f15e42bf8b1f036131761da8c0898b702845a8806f05d2056a62cc0b104b2079a582c2ab1609315e27183030b6e17ea5f9c3c717e5315624184910201314e249812098a311c41b2463383e22ecc3198bfe833b14440ce4c4f87ae0d12626c1e705f207a2625c07300de097c0574c4981b203541528aee988f008431b8647010a2c2c0754bcf850a06ca3c6c78d179d2da63c68b6896571e3459546798f1a19e258ac78d16292c9e3c68b268a071e3428143278f1a0c9a622c2e504e9310e012835898830ecc61fc3e7075930f62908b790aa130ee0e281b2987307c45574c378142010261ac543059607a2619c2bb03bd30c60db81a6985f1a6c19e4c078a86301a569c4a305762b4a1a1c45506852e460f88b90985b10fc19e4c2b829601ca614c5071581309e0a580b501b130963628550984718ec0424b9397260212610c0511735307e1e483ac983b0fbc0128ad11595306e29d86fc983307ec0cf4c17838a011232fcafb0bb5158e2b1865e982b07140cf467186761a4c3384b9180b62e42567cacf0da1304e1658b4c982314cc2854b9197220e7a607c5390a15303610d8023034d302e02886188def14e410181e68c1f1bdc3074ab3956619da604c05b073d301e16581ea8de301243784c058c5a1aa2601c1c50361300629b83cd07592ffe02681da97fb007c5f44bfb86d20cec5fccb2f06b12fde28a850a97eb14cc2bb4bf38a6e0eb25f8c08d17d92fbe174820e8b27096c2c94bed860a060a5f5c03d055204925f4cb3d06b12f9e1b3852e97cb02540488be384b202c258ec21116392f861f6839e97472e8c3514bdf87da2cfa5eec173046e0252345c6f70d15153636e86af0cea016c1f982190a9a076a5edcad503b92f660a380650c62184a5cbc51103aa0e1c5d8819f06c209845cb4bd78a3e2de60f68b7897ab0f9c2bf4bd380421b7a5e8c18101292f3e1718255064d2e96404844b108d1dee2ef85d9098a2e923bcc77b0ef20c9a5e3cbc703b52f3656a81da96bb06dc5ae4bbf8a2e2efc132834508562c825e5c4fb0a0206440ca83db00dd22be21f88ae9793001c3498a988dab009436a4bc783da067a3e6c36b0f992f16212836096e700745b94bc3838e06c25acc37516b12f0635783a096cb07b45b24bbf8a2e165c1328261033d2ef600b8b8315412eee13881a0977310b40564bb7881e0d842cb857a976b005c2258a98976707c40314bb18a2207541c3852e975f0d9c5d6c45b06c52e465c886b48a9b0e7c2a6856a975718743714ba98022006c30946df8c262e6c35786de974f177c2eb82e10bd52e9617385ea8dab0fbc36a4ba38cea077236ac6d506b117862f085ed0bad2e8615785de973f2e0c19f46df86ce1b7a5cec0a300d92e6e5c1833a9733006c0078614972f10942c94b958b0614825c9c63b0ced181e1c786068c6b18d434e428186ca0d8c1f3836715620e7a0d5c281004e06aa5c8c61d03b52e3e1bb8360971b0dec1b04b8b842a008c0d54a8f951e076a5c4c02b06b52e1e1bd8362970b0ca4287850a97071a4c0034b81842a076a5bfc5e10a9d2df61738af296f70dbc1ad4b79836e067a3e4c3750f912dde0e2819a96eb0424007801b01d2192430a45558bc215525b9c00f0c352dc60b6808e96df0a741474b6985862da25b6c51703452dae21680ae96d30b241934b6784e6068a5b2c2af03b92d8e1138b61838206c25afc51707aa0d225aec26f03352d6e180818496b30ed4008833a96af02640314b2980520d6a348c2b10d212c7e2128b1e8dbf1b7c1b04b1f84ca2c82550c3b508822a8258ec27703692c2e22d83e706c918ce31986768df308ec0d846f585d617aa379c2110b0215ea378c0190132) (ReplayFast.packedGroup 6 0x225a6f3c49f1ade345a6f2cc371aa3354402146cb88c21b2a6f1c4ef09f210426dfcdbf007d3786528859b149d309661286969bbf007c01487c28d431a845414ddd8b3629e26edc0a11b9e137c048462d84b20c9a2f0c5830bc100d600d810906ea354c31680349bb3009c6ec4cc98a0a17c4664857696ff160c2b385ed0a0a0ebc2eb83b316fd376610b8bcc9baf025c0384dd59a421b463688b949ba70e942528c5a9ba3354c00d8b828bc314141d783b3067e1a5434b86db0d8a159c2f0854e9b9f028454f80911b9b0c140c04dcb893e2a8402c83b517832f0434b4dc9893e10ec6b786bc9aab0f9c6aa8b9a9b8f06dc5ca4dc588820da4597c017067a2cbc5944dc387ce370a594c4611651370e1d88495087521a6433859d10d137060ad806b098e0eba6dfc11f024212440214dbd89de13dc23a4dbb80da01c4268815a9b7307dc0f44db787b2140a06ac14b01a936d66b4850307ee0eb26d9c3b50dbd36c600e8bc89b5f13e42648c4a9b5b0ec41d684d9098612d26d5c3ff1ad12dae0368b6b00e536a61c380449b270b941718d93063a0b9417180af00d9369e01486189b4b13e420c476185c60b6c63c45e38bc61d826d1c0ab00e11b2e01486ca9b43054c0ff806c9b3f21dc21f887c9b3b13f46cdc3db1895366618385ba9b2f0f6c0394d9583d236346c9c073085a01b26bdc5051af608bc6af81b503d6364617b83269ad30f0c6b44d65836a2dbc0d8485590aa35926c7c3810081362e17b8d8a9b1b0b7c0ad4d8b85f206d26c4c5f10bad361e34e833c9b0b137c0bf4d8380de0ba40384d81860a06126bfc259015d35f618385fc9af708bc6464d798be216ea6bbc49f074135d62008cbf876232fc1d64d738be22d326b8c4c109920eba6b7c0590c3535b61b48b8887f30fe41e183ac98bf170c62f4ba7870e0d8a22cc49f00b22af222bc45909ee115a365c0590d950d361a683a2969b0f345d345d5969a300437b82030ae617525d3c505174e0eba6b5c1ff097135a61e585029acf2cac1d84d6590a6112c4444d638a0e002a5d3c3cb174d215621f844110a935861d983671735357e0fb822303cd1b5602a86d4993307ec64c429983160a6267fc05519fd2e4e0298b928c6701343194d4d89923532374c1c50dd1175629a85d498af145c62b4c8586ee3212640cc8103692ece0268bb2868710841a14cfd853a33f2687c3c71a1d15c60128570991308ac0d84c599a56316210fc21f16c131160648c4483cb14e40f244bf8a26322216cc4bf05b1349629b8d248aef14ec2bb42018a8608026aec1f117fd356e01581a69ab315141d7464f8a2a193a07dc30101f5122e2458d2c88f7139c23d4d038a2a340a67bc30919ed2c162478b0499a30ca46684c4f8a26313a629c2ad18a52fae2488bea9aaf145c1a24d5587660eb26a9c01106ea0cf266cc1b3036a070c0e08cd89aa30aa40904d4f876a005c5fd4d4d88a613f41f24c89878e19ea296c58b0a5912e62a18c88868713e427e8423068512de25c84ef096d352e14581b49a93095411f464f841a067a141c10f0506193c3264d4788e20d8a32ac015173d0a6623f82990ca907960fe81e49a8b14cc2c58578879b14dc1e683ae9a8707b40364d41832a06440364d3f83aa067a69ec5430bb91afe2a0850a88cf13b435f84669a770f2460f83af198a2c541a24d399a3e00ac354835893fb346c4fe4b8180a62e0269bc4d908e9049615280d1091a049269ac22d036134ce10c856a81f703ec698c4e5030134be2a283ac9a5b0a9c2e64d2b84be02c2694c48d08a1349e028861a9a4b0f1c1d74d238a7e08d40f54d2180ae186a68fc02b0c3534761458ca49a370d8c211836497272e4c0ef4c6b875e10841d84bc980b62f222aec20d0a2a340c1eb855d18d6158268cc37d06c5324e0088c929a2f1ad41d140d9887a036268ac23104420c9a689c13100e534461e483aa974f15045d34cc3874e0e94661434786520d1a687cbf309b60eba08dc11b007d342e0e3852e8aef17c42bb431f863e16ac684c59d0f1d1de63538358863f343c191831f064a0c64684804b0ef134266848d0a831f06540c784030121343e6858d0f0efa01446844d0f9a1606540c781911a1e01ba684c785095e3422687c3a50121342e685879500b61e22685c7951a1634360ca819115bd342e0278323063e0c9418c87789a131ebc2cd87a685b30b642f24d078c4a001a2eac3cd0abe17541d74d0585460a6c0d94d03841a068a680c38706c102b601f8045086202b267fc02507de2cfa67ec32106360a6c0d0819b0a2a083a55fc045007e120c21885028ae30fd455f447b86560cb42b88425082111e623d84f108f133ee195832d09c2104c27e847299f30cac1968423082533de275818499eb12242408362882f13bc27c841699e7082c103832699e30814104832689970b9c2654cef8a6e2fda676c08f060206d2675c69b0d9d331620183ac98af0cac1af8cc5068a13241a3457d86ca15ec2be853b18ad2f162cb8bc516410e661b0836509060e62674c3b90741339e0d982ff05361e32672c5170341308e61186e08dd31ba4671c29f036533860fd81e88dd300fc3748c1693fb0e641b1487390e627f41f983f513ed27f650483ef13f9337e18484eb030533765bb829b1875336e0f481eb03f207d466cc22b064d))) (q (ReplayFast.packedGroup 6 0xf9c5bf8a7893a70da428286a70d361f161ac8c4115710fe62cf83f88caf0f0c6fb83ac87f30094288851501160204282800913c229ac02983690f8a005c46c86210166259448d82b502c62e4c53c83f90b4a393c53f8cc91ae60f9c32b47c5804a02042828b9b1c760ecc72789650edf12bc1d74761803e00a43e2467f816a23621e6c3cd00fd195e24a865706b110161d8821107ce18e21e6c097028a350a1e5c59f1479022e0458081027337ec51e408b8a2a0f340408505027207ec0f38c4d07960844202808b0b1e386c2ea8e570a22167c5088a15130a1f741b48583037a14845678d5a8bab07ec6a088df0142368468a458f8b1e0e4c123458f83f6096412b8adf0192066a1c9c1fb1a82087c0768b6b0192054c0cd81c3064d03b646f8b7704e60c9a045c1fb027214141e58ce11b1a01cc56f81e7079a36542c98457010210146268511069615c4050808b07260ec42cf8a131422285445d80ed0b06112c3b7457195be09640fd824716d6326466e876104e9101628281fb03ce084467082af1a82144453c8a7314d60da420280b3142e246c2ba89b3190622241fa8571168a2c6a2bac02904fe2a2433f866304de1a3c6e3819a880b144453583690a0a33840fd8d8d11b22b7c039801707660cec34a8a930d8615c45ca88891c3602844d981bd0ff504e61e6850503f633846a081e7189a04e415f8131076231ac56f808b04b202bc1238cdd064d0f3628285750b1e30041e685d5040610141e584b48b1f15d455f850503f6079c11a82111a82163c62680810a2233846af8c210166167c4a2887713a600443ee88df1be70c9c1608e5093a7384c0288e3b13a618441b3836b06d219a431b87f5122e26b40b18e40984314141e580811b1a01cc6f983b30a220204012859f128a284461088ba9cb70da400b8b9a957f15d428283f90102259472d851103f629ac0f38369042208d44448e3b002e23640598a171236397c13f8b430b4a0f9c6648a7e8aeb15d42828d5f03f633846a081e7189a0f2c09c82bf026208d419383b116d60744202819b054e0a9414d8abf0b7e1bf272fce4f142d39762cf89449cb71e9c2c789b29cb329cc72bc59f142539567278e53942e39462cd8a1a9c9f167c2d48a809c9b167c46c4e4b936639262cf8984972700a41fa821902c62e4a723c5831a65391625783b09c2700ac7094bf986d62fe2721c01f173539060128d5b00fe06dc04b80429c7f28442d48a6e9c7b0da471dc0250a0a014471b8c3f97361aa41d98c3f06b115d628284af0762141425785748103145c0404dd38cee2e026bdc6e31a6502062ce85ab010227c2605c5c30a450f2e1e583af098e01ca4e9c025181525564e98955056a27d22c7cd7b045e06d414e81b08adb17b42b640818696141419785150a22020405d80170882115c2d585a30b4e16747148369067a1a5434e8a930d862ca448580b7129a28b43c78a25145e38dc43e8dd307620eb425583c31ad233242c78a290b062e543b781b70726124471cc0a1007d374e1b4833d0d2e1b1434a86db07ce10245988a29003e2dfc6e987e49c6f00946934e358a0a2e7c6208b3e810302044764e338b3a381a718c0a100d938be0e286f89c5b357c6b58c4d064e237e0e8827103350e962ce88de810303742828009010238a41b48b290d3e1a4c1d283b1075a0ecc2ce833b0b5637bc00888c30fca18846ed43a59c520da459486a30dba1a7c369868f010214541f38e2d002216ac6f785a70b3a230c5128a2f0fca10240508a2916fe2e541d281b700de031401f4e2d87ce38a41b48b290d461b7435480810052145428280091662186c21f85ab1bde230c51284090c4228a44a68b1b00ae08444e581fb03cd38a628883578b56041e2ce8a20810300a423085110a2a14140048e29000600442d585a30b4e16744618a2d0fca28bc510862106d2253459481630d461a94571864901d6039c13b810701020f9c1fa83ad14520f0c664408180520d5c04280811316025c10d8041007e28a45828d789c5707ec61a4e298052144400485ab0b3a288446183690c422ca44a68d270d5123b644d80b311d9389e2ce890a913716ac2ce88c29127224c05b889a9c4b0ad40ee4e23817212bc4624de991da02dc58cc59d0b562532476c59d0b56242a44fc89f016602dc58c489f801237a431085ab11d1225e44b80b3016e227a44bc009112e18844764c2186d2005c6104e21850a06d258ec6370c8e2c721abc02506ae1a8c3528ae30c922c760428b1d01d515d660382cb0aea177a665c5051995387e4a580b71211387648280b31179228e47780b3114504de05988c081db0d9c1b583690fbe028454f8c37012204dc18284df01da060270dcc6f190714141168c831695386645f80b3120d385e2ce8c938b561f925fccbf9192538561168d4a9c2700a44794e118b3e1f72707c59f142138362cf89b29c171f74704c59f0ff527ce2d189f298cf0d646338b949bdb007c6f64e07918602cc4854e058b3e21da6fcc28b036537de0558df9018a01ba6e0cdf700e201bc1748dc09c07169c2d5887e9c03293c6ffc59f13f137f62d589fe9bf7167c4f44df98156108c0204137874a04dc0484df7875e04cc0374df59bde37ce43b8df18b3e22226f7c59d0b5621f26f2c0a11bc937b61b583589bd7112c5394de98b3a) (q (ReplayFast.packedGroup 6 0x15d62cf863488bb14444268575112e0ed42cf8969127a206c1b4804f002a30745cd885f0056117244bc84d12b915d62cf884d12ba0ed4288850512d224f41b481fb19c230740f382af10be084470d8235125e25ac01583ed0aea353c44b495d80be24562cf895c909b02d405b8c690b3e24541da85ab108e2afc4268d43809e1f1600a87c4922b017c288859f122931a62cf8c689a2707ec6898ce098d316ac4f08bd983f630d4727491594ba234448a8dc514c5205e0278b9e8f8b0da45cd464d8b56211a31ac05f017f16ac52e4081809a015c40b405f817e02045ec805f0c6a01340ab4635817e18d45ec859f0a2e27a231acbd9017e020431a801502ad18d602f80bf0c9a1f140148c69112a28740a385150a22284431a8a1295eb1a5c33a8d5c880b07c40ee41578b3e20a202fc0bf18d2270c28b8c69017e27a42028003017e31a443c85170a2214545ec80810a0a193402583f90176112c57a895f02ae0da459883e707620eb4261805e95eb02fc6348bd915ea3942202c0bf18d2145c6a189e88253058c30a81290cb60abc09581eb092a10126a1c0bf18d221e404087c51a83005441447c58a2231a405f87c51421274e1f389d298d3167c5ec484d8052213447d47c58c361f125ecc0bf142e02fc6418c3f157e02044238bd918d2246c02680b3016e18d446c814712c9320e28a8a728c6b00540f8863498d302fc55f8c3f0102211c00a8bd9123602dc4b2804b18d238f43224c698056347c3e24bd9810202fc4238c3f002a2afc01487c517b2013430d4c3f8a2e28f25ecc0bf13c200a455f8081108e1f1430d804b12ca2cee57a8e4e957f144453547c586d21414354869d0f8919fe33f8964943b240c05988ba8c6b0efc204863500c9216e42d891a91d7246c05988d8913b28942868a20912b240c05b894490f3009401589851c3621da42dc0b712c9216642c80b5016623aa42cc895016e2272426c02510b2386c709476580561912326c0bf01021934414475d89d20602343c3e7167519362cf80bf0102211a1fcc3f91175191644489b31c3627822b6c04b17b1117670d892e817f02fc1d2c5ab01850d562f885de85bf16ac169c59d13e1030e2ce851713e102fe2d580bf018602ec71940c3817e02d42d582d2817f14442d580c305be320c00a80bf0a0a168c2ce8357121604b451683691c7a0cf455f8def0d2a1a640158a930db61aec4c583551a3a352c145845b06a628a4108856d0b810b7e220843f1c0d030e05f85ab08c200a41d2804d002a0b7c0618e34874b144442642df8052118400b84411c690b4e6348511002a00a41ab836916521aa42ce861b0096253205fc511017d0af64e5887d1c36262a14ac3bf173d05662ce812d987e242a061c43f118502fe2d58505190600541d28e3308820b7c1b4833d0d2a1a5c34e86991526196432286bb02b20014012802b003e0d5405f875d016e1d9205fc439028e030c09680bf05a60a5415e43559b860d5215ec1470b4e117421c810f025604b432682f30d0e0af23b2c9211266386c42d475d91f223bc70d885682b316ac64183a51c66110400a808105be0da4197850516620f9c1d883ad0766130c5cf81590a2a017e6a683e5085210b43b2805f0eb90566099815885bf0b7c28a8a1c85bf009401589c505be21e266ec3bf00962e7a50ec015143a24141df80b7173e012c4a34c998096186a1d2c5ab074a2cbe5978369020d0e9606e80150b5614141d2836916521a7c2d3869315720ecc71183ae990716ac634c0810b3a20c2426c08118d22cbc1b4859d109931a6040859d10152cbe2208b2e987f02dc4a642df9c36261a0abc15705be0ba40f448998a0a226257ac5150a0a12bc61a82cb075e07e457a4c0184762c7a5c9c3bf00962e6a5bfcd551a712386220843f11c12d1e220843f1015226611781e7033206c232bc0b7113110261df8ab88103145c04043f9801218844a2408b8b3e2782040c3f9011602044f443f9811602041e5408b87f202041a5850500122e4c045800100222d1c31080b310ee1f7428a85110142195c5bf8a1314220f9c2048a150b0631a40db803f008604741c84b478116005c1fc8c0081170fe4045808100122d1c31080b31386251448180290a2228441b48abe968f2e4c1fc80810a22320c1b488bb142e112c64c8c3f0056007c05c8877130a1f740e281b301422d1a61fc08107f230fc2888c8306d2285c45d844b19322afc4a24c998a0a02dc48180291662166c1f38e451435320e0408a10987f0fe4045808113852e4e1fc808b010214140048a171726000c00b80111802188405989c3120625143ee81630a2a144432b8a1106d2308457583e707ea0ec41d68a15199613743428cc90b322862610c211042a300c4c24c01810222ea575c02515d60d625c9c5110102022c1fc80250a0a270c63686a90d3a28441b487c493a736141d843f98b3e0fe4288851501160204282800913c222245398a6b06d2274c0008017002223643fd86210166259415a8b7f07ce10241ac8a790d3e1a8c2c1868f0cea1b74290856b151a06dc10881b113652dfe6ed83b093a714440408a6b06d2145453989d312ca169453f8abf0056007c4d987fb038a06cc014828b12352afe02b85051a4230fa4e9c0810a0a02dc48d802913a61b5c37085a51c9e29fc25783b11ae6) (ReplayFast.packedGroup 6 0x1abc3698ba90fca0bb46cf83811452160c2a881ed03e220c40508b5100da03140aa8d8f15fd0e0620783610b4e0e042d18a2f199228b2176c5ab113602d44a68295141601644a486af17521f9435a861d0d62196c3568637093e0ed415e89cb17a615240b18685025e005415782bb106228bc09585a3131628b4176811a857b16ac44d8295016a2f4c15e8d678b3a282c6da894c857b359c0eb8295113602d42d580dd0a0a10fc6cf8a0b129a0af44a483b500b2009c3578459175200543f285d51061359e2ce8295113602d45e985ab0a0a282c4a68949076a016424f81630d621a1432d8015025e359c418429597a636ac6f7832f0a922f4c14a84ff113602d428885ab0b3a0084282894d14421e3c4e58a2900a22c760b18d94852b2f4c6d58def0a0a2f4c6d5889b065e15240c8858f016a16ac0108b1d0b3a2534418805105292c76010850517a636ac44d832f0a9206442c780b50a2216ac21f894d14421e3c4188a2900a2058c660801507ce1844611843504362c744c54db5876a127c48386ab0d621a4c35d8339175e10ea6d5c5051995365610c8c2307ce32fa6b3c2af19c134f61f389d38436308a14ac01505290f365a9840f08d6373a095c02702c62e0410a83cd02551d9e2c180dd00ea058c1218c2313a61d9a698c0a100dd15c62b8857b8af612ac2528db4979b008410c8bcc9847308c58d4bd38b56017c473c59d13fd15561658c351a7a07b42aa403b881e08ec37c809300760d822eac5d51b291e061088c46826b348c11a840f026a0252342c05517a50bb6288850511ce17c42ec84c505da12cc2798afe8b2f0ad4546457b876236ac1d7457188d20e141b144ff8a2214142008d7515be0d8418c8325031e165c11f857a85db1bd42f582ed00e5046e0c981c5180606cc17f84ff048a03b4050811b19e113fe0e2820504b22ddc063803e826307ec6708c4d03ce04c42b844f58a0a00242008d7507620eb41b28361064a13d427f87810d0a165c2bb84769997063c0614adf880235d428081930731163e0fd8c4d0b1e079a0cac403031e33020c8c4011aea0eb427d85010322065456f83e4872707ec6268392998b2d4c11d8ca5081e03ec04a4c9585722752488c40f1a462d4c11a809505f634c2474c02118d922761818c9490f3061409f43838706117623483628187331420183611ace0d9202fc45d0a2e017c4f4845d0a2e0b4c02fc0c30a22145422e805f113a225450e8a131406284450b8059076a0da42258df7067216642cd86970d5e2f841d08a15092a11740618895024e144428a88791432239c50d489d8186145422e8e33002e227448888e91541030e22e8517018627a422e80c30a2a284c66580171b860ed4014851108ba381c02c8df7173e112c5104e079996005c6e180c30052144422e8a171422112c6fb8bc9009e166c41489451bf7270c7158a1a9997370c1da80c300520374288851508ba28441fc8369024e016460e881b17360f9c1f68015002221dc50a882919961f726e1c05f08ba030c5014b2f837a069a556c059093e2ab2061c5110a2a117402f80c3165e35de2ce8a24965f2cbc083836916521a8c357859d1293230c50580b5076a2534483c0591aed0d4e34b869d0d321abc35d835291d31a5c34e86990d5e1aec0ac83538882016424f83530c3522766e1844108ba017c5038907016e252402c849f0b3a22741b4833d0d2e1a7434c86af0c361aec1a9c43b06a60e8a449c8e9112537de1da8e5a9bb7005c2258b9e9a2f01641f78e371a2d371e2ce8a0a9b8711747194901920202cc45c4da1920202dc4a148e9816a02cc47442a18b820a842dc4d9581422a7c04781eb09d235e617d818095532aa450548fd91fa02dc49f4d738b3a22526a6c8f9016e24ca482c905016e251a554c59d140524f61f78aa8922f250c05a88b89223167402f845d1415239e2f885050bbe175c17085eb059a2bec27b83150b9a35e222ec59f0b56117461f4891816e244242fc8f3016622a232bc85f0166195a42fc891016a239a42dc8a9016a24a233ec16101cd11762cf896b0b3e217c1b4845d10b60ad402b805f0cfa005c2d58a5d076a30745cd833b1a9a007c34b81f10cea1abc54a8c5d04220f9c44487fb153e211a33ec67d11d716ac47548d3922e02cc469485b8b3e19f42d5885a909b02ec6b9467d8cfa005c2d5802908ba167c49e805b076a213233ec59f1b29087633e821c9b2b11746ca8057024e217c1b485190b5600a406e854900be29741da8b9b1036307400a801107ce0fb42d288470ff622247278a7914fe373c2798cc89b2b16ac6c6c59f0cfd332e0508dcf012213cc2758cca92b7257c05a88d29227257c05b891689a7256c05b891288cf134c2334d8580ae38926b9c1270171355672680b31a9f167c48d4d4d80b6077455786770d3618641a7833a98d3233c059891295a3233c05a895a92d716ac641445d88ba16ac4b4c59f190525762cf885a927b017c52e492f8b3e297244bc5ab1c991d960148b3d1651117622e85758b56022a22ec45d0aea01641da87650002005400b80110b56167c55f8369183a206c1f387fb108e236444485d5153d206e568839e8ecb11742ba83b5103616ac2cf8765076a01645cd836910bf167c2d58abe909b2e6c1b48abe9037009469383ef0d6a2b2a31ac6b517c1)))) (q (q (ReplayFast.packedGroup 6 0xcbc07d86190c26280c3348ae309fe36ac50a887704322f34606839902c607b40db83e700fe066c1d8836106ca0eb46d680970d921294214806d07c9055e0ab80c50332017c664419982ae031402f89f882af03140ab896902ae14540628a1282af005c0618027018a03ec0ab827f03310f7e34186770cd20ad46c2826d03da2d740d441998332191430c41998cd2167c5c5893a82af030c013801701f603140ab80531441055e28880c5142e030c01380170c262b8c30c86770c361b8c34e80fb01760314225833f067a0ecc1df836706c20f9c0ab82151702020c0f68dd71051055e1b3836107ce0d8c06280dd0a0a166c2cc815708d20f7c201819906ea295a1efc88d1106200c3be857a8733085431c419988061fbc6f2883c82af14145368a5f0f5635d46d58a7b1c8e222a07dc05b1b6503d600880de81db0d8c58285be81bf0dd400d8b9a81870314612812f0186392c062851501da395c07685110a2a066402d80c5065e0ed454e80df0176005c225845715462a641f3869706ca0d8433a859f10ee055c6318a1101ea1fe41cc858308521dc207ac1c5180606cc10880f51aba00fc050882881bf016c54e80ed0a2206640628e0f0b3e0fe4093887702ae28542c187dd02ae0ed428885150736031419781c5180616440d9821116720f9c1b2836101f60244050803907be1da43af80df1a8236ca076c19900b603146418abf11120ed454e81570ff629e40e28c030b0606cc1088225046e2ce41f3836501da02ec00b80f5007e025c0508633108d03b63d38c830cfe23640768a1703da1e022c8c59118c6099c0e48042953b004400d8db28f03361432ccadd0aa1066606285150332395c0cc802100b6075c0628db3002a005c008859f07f21e2c45d88290fba058c0e28c031842046c3c08239044e19cc54e80ec8333008402d80c51906285c6d98017002219fc3fd8163056a07146018781042219cc0ef40c3825e309406285050332014c061864580a60e4e2cf893a833303140cc893b072603140cc893b1b5638120ccc0c5033219141c985110a2a008406285050cb2167c3c589451426284458e8a148cb3031428281270b3e1e2c1fc8a131422285465f80170b060f9c4748d7a8c8b14540cc81d7018a0cbc27f83938b3e280a0ccc021018a14146418abf0f4e29746ba8cbf14f20f9c10c85831a66308c37081630c32005c33f412f818a04bc1c980550c8a2b7c322865903310e4e0978c25018a0cbc2828393134625d428a8dab0322219c0248051103a2e844944393825e03141c98899833227821c9ce1b0726381470d85050092014444c859f140625145d088288727386c282864500920144423867f12ca02ec44c813114b904be1c9812f15bf03147244911826a2442097c393025e03140cc41578a2214542828b6304762eda097ce1b072604bc61280c51c0a386c062850515be005400b81571b1d2b7e28a8021018a36cc72b4393825e309406289e11366191470d80c519060ed42828d670d0904be61280c5065e14145ab812f002a005c0088393134625d440e88a90a2a36ac4a4c1910b1d0e4e062832f01ba141456f8e1b11322e4c4a4839310052b7e288850513ae208c45987d515be046a5c9c075018a037428288991292055e1c98156929302e44048131119d04be5ab80c51c922d5c61280c50a0a04bc4a486599c363812097c0c5025e06662cf89c2825f145401086130cb2184403a80c50a0a344c1c98d9502c61e040cc81e903ce0abc108812f0c7212541f3836107620d9c41e8b9314b1365605a8e5c9a27145401080c501ba141405c8d8f08962e7c1d98d131cae0bb40ab4d8f8b3e22ea5abc0c50c8a03144d989e10a0a01d45ab8d67802a005c423839311b12d5e010861315c618c43088075018a27846418c2501ba14146b389650172058c3c08a5d02520e4c0e288470ff601841df8b569acf278450b8b3b14b933262cf8a4e984b03145e9c05f1c012e8605a813087a30f446db4aa398ba2a8c54c4b4d80b2015c4e0431f9aea100418f83b080c307b403081e7042201fa3c0c1b3036209dc3c04b0b80b236ca206c46b081a0d92510ca031b5621da4a4c86f1996275a49dca5d1b562222061c78b1406030c43b40c58a2a03122f6c933016a22c22dbc0590b6d175605a88c28b6f016c49d440b88d6102c1b24569816a1752062c0c50b5635da1c0c5ab1b8d0a562ce8dfc818b031422080170b560a541c083b515421a5c33a86af0ad22f2455a8c5d004e006c24a849d07ce016c02f850511ce0d942d1859d145a262c51787e51806071410881b303be16dc5d045698b3a272a2aac04d104d0a561c083b5018a2a8434b86af0d321aec362859d0b4e110405d85ab01ba02e414a839d092a1554517439d873a2c2c21d43818b56371c2ce83810b5625246d5887c870316741978549070216ac06280bb002e110401082ed052a13fc28880dd0172272c5108a29106223a410c85830b4e1b8c2b48a2f0bda12bc5a649498b560a5244dc6191ba50e062ce8bd3018a11042d58505065e15240c88dab0176005c06e8505017204c443e883100420bb61df8049173d0bae612833e857b0bac2ec429580be27fa0aac5a7140103162d5889b052a02d45e98d67057a14442d5889b052a041c05a8bd30a9210fc505894d139625241da80590d56) (q (ReplayFast.packedGroup 6 0xd841f3839f0d5a1aac36186db0da6159c2a885b117ad037e02f80090a160ed400b80bb01be016402d804f00aa20a443b844905da160c276ca150a7e270a224c89501ba0d9c1ba836308d237943ee40df8b5e0ed416b8017050211c436f8903142a037c01380210fba261401d887685af0ed400b858305da0d9c1b083e7073e1ab435586db0d261b4c2b38a990aa2153c224844b05ae17442f285ad0df512e61368a02894b085c0138dd90c2207b43328c31033d1266574844594c2166c52e43f1842e009c13f8b4087bf18641ef426d84da09ee2d2859f14fd09b649783b50732167c00b826d0502016c4f0426d876a0e4c2d4859f00be0024238846904da1814540426d876a005c136812f11f6160c02d82ed06ce0dd41b087c307ce2ce41088217180623ca136c59f07e229e402d83b50b5216942cf801700be160c176836706e60d841f38c0915462ce435686ab0d62112436186d30d02153c2a882d703da07642f281a3033e1bec13781b70c3e09b428f827b0b890fc61da80170176277c2c182ed06ce0dd41b087d507ce0fc436f8b39004e0844601897487e3013c02a88231bca21ba176c05f05d90e4e00b80bb024e01641c9828087d7085c5468bab0ad50e662d4859f00be00245748a80872711c405c42ed86761a5434b86c30d8a30f214cc05b050101fe01182ec80bf017c14c807f070b239c4fc430f893e01641da8aa48533017c03f827d8b56332211ac5a30b3a28b20d5cc51018602346a541998b3a262a0c6c47116a504b66758b9481f7167447a40bf8046226a03fc0bf00fe03ec7198a1c81f703ec05f812d0a2a35da096c515142503ee05f807f01f6056444a40fb831a38a40c680fb088204b400b80bf0a0a168c2ce85a7141636ac6f78a2d0f1e28bc028847118a2351c6ba8d1b07ce0ffc1b38a290bc20cf4252869d0a06186c1c280190fc906360968017017e063450b844b017e166450c847118a2351c1b3833d0d2a1b6c0cc8a0300b20ed4140419987ce1e2c2828dab080221dc50a8583163634cc108821b138632044c2412d817e01fc426812d017e01fc6b9418d8a2228420abc603053102fe2d580be826311c42df40bf817e01fc4ae412f923202dc4b140bf8b3e04bc2cf896b002e02fc02c83b50502213423880fb0b4a29fa07dc4411b6902fe2d5859f190616ac09885ab0116049c05f80bb1b5601fc282859f0b4a246c3d380fb14fe32fc062c0c51a9502fe00b808b017e152419784ff0b3e278402b82b514f224ec546802315a904c603f8d5481870a2c23880c31a8d02fe2cf80bf025f01fc4754103881e08d45a980f7012902fe2cf80bf024e02ec05c80fb0b56169472787a714fe0a2c66c81f9097103ee2d589b281cf1e1c6ba89b0818b0a2c2388d4707fe2fb4061c1b317d6040a05fc59f0a0a0cbc2a4808b032202fc01185ab127502fe6d580170b5622243d38abf14f2349c0618cc08117167c05f407f80fe3092042c059004e058c1f989d280ff0214062896901f6021403f812f004e031406e850501ce022c2cf8e4f11b219fc3d38b0b002a004442387fb0ad207ec716858e81cf144428a80fb010a01fc0978027018a0374073859f0cfe2afc52e893b0f4e13d40288163198234f453c40fb810a03144b480fb010a037405d80b9002e01fc0978027018a36cc027808b0b3e2f6442340fb810a0314497808501ba02ec05c80c51676039e03f8085018a022a042c07f025e009c06280dd0a0a039c1fc851514260214501805916162a7400a89c311761e2c50b87dd105215a40fd8ce1189a163c46f8d5f1be5021606280e70a2a0fe403f812f004e14141978dab10ee014404286e10c3200544e188bb129220a2042cdab10ee14445088515142614144e1878b032233040428a1481cf031428a8a13002e02ec03f812f004e031406e8a1701ce280c6d9804f105202e42cd8dfa81cf031450b844b002e02ec03f812f004e03742828dab10ee0bb441480e7063e270c09880b881cf03146d58877142e112c00b80bb00fe04bc01385050c262e7c57183b3075a37041f38401012e020c10d8a1481871b8c042c3e704362c6a03fc0c517a601fc06289690186015c04240c380fe055c0628d8c810b02140088015018601fc13f8027018a037409382b507be1694359809f072631741f3859f108e1fec53f8889081a373a04fc21502c62b5c6238672810b030c03f827f02ae009c062861907be19fc6ca8d8e80ff031450b80c3018a055c28a8a13065e03ec00a80110332280c1da80dd00fe21dc1fc8057024e145450985110b3228444148a190fba10341e68dcf142a0f9c10b8583167101fe06281570a2a284c19780c301f60054008819914060ed41fc8057004e08540b181ab0c76192c34d86b3010a01fc1d083e707e20fac0c6849906c20d941b3845b067203ac073844504fa044404f8651061e13b20d5c5150cee2e040f68ad7055e08541fc8057186619a401385050356069c0db819b11761e2c4148a1b14321f7406388df04e61dec2f9803f01520c9a0ccc3f900ae049c28a8a130a22009c0d281d70a0a13fc6d58a1510ee08640b181990c7602141f383b106c20d941d68c6316561d9c3ce419987f2015c28286690cee06ac619878b1052286c50c85710fb903ee062815707f2015c09385151426030c01381d70a0a) (ReplayFast.packedGroup 6 0xeee4d686d3198a0064442431f94d21e8c32f89b0818b001409a8017010a031425283ad063e04ba1d6c4010ace0644680801d0eed0c7e05d81270172005c2a48a15172e1fe400e85e313be015c15a86190b4a19dc53d8ad718a2100c443416780aa008c36f40c5800a04d4042844902cd00161d68005026a02ec042805f018a0eec48940c580be002409380b90c3e0dfc3b885a5018a0c7a1d6c05f026a00141d68895001216a4285854112ce02dc48e43ad8a92159402f8017000a021430f8b9700120eb43ee85e3003a270c02b82170c3219dc2858c330a82286a1d6c01700be00242f182818b52142c2a082d70ffe015c15a801d0501001600281350176021402f86c902ce0eb41ddc769016e0c8c47943ad80be0dfc1c983838b4a0c7a1bfc78b0cbe261218fc9b50f56197a002c135010a059c2a48565172e005c002831f06fe0ed458586df00b615ea1bfc4d31406275c02b82b50503186433b8a8c800b001400e87ef0f861f741da828108e216943fe431f80be1d7a0dcc5a915d229820b3ca1114ae244c1c985a514d904d60428383026a12940b381b881cf039c29e89b08373005c05d805f0372159c0c8818f00421df20dcc3231361059e0428383026a129400b802702ce0646200853d063e0d846b083ac82cf064405d80dd017215243d18a15172e1fe44ef816700a60134443884508060d841b2837f0906129c23584f482cf042413f87a10f4a009c00b8b730c32001c3088b750d3a19dc312864708b603941b1836509aa0d9c2018b9b067a15f444383bb077a111c0dc81bb15ae059c3484191804e005c2a4805f065e15140c881950f4628545cb87f9110e32d413f8845077e01245cd8baf16e91296534879d0acd04d602f856f0d921d9c1da80dd002e02ec02f80b9024e0c8c4d88135094a016c36f80210036219c34087d08ecf017c2b780170da6006c24c456f802e009c24c844988921e0402f80090a1614ec2b782d70f0a16a450187670fb91e1653087670ffd1e062a48a5b172e1fe44ef8767876a016c34144ed94b617444b1444980be00240eb850b089216a4276449994d2295c1da86df00b601544ed810311090e0e04284990176017c00483830ece0c8c4c287718b52142c2a089b68ecf1264350c05f0c3d12964ba87890cbd0e0e0428499002e02ec02f861f0cc2037405c80090a16150437e838305ae1294029804d0ece16a43c588770d4220a23b3c3830f5e212c44686a1880610341b0837f094d187e00486bf1c7d178e02f8660893312642b280170176152402f87670d920ed43508b970646178c3e8861f12e91da63c2865f1251178e2a48565172e0ed406e80170176017c19780b906461e1c3e8801b02121b7c02a804f10ce207460c81fb1956073c0d18c35023e26dc37d82e708ae26cc22585e28d43017c4af879d135a1b4c00d86df00b6015402789db110a210c10f822d03f632ac3508c7303c51d9e00b80270dc60ed436f805b00be22643afc00915d2395237dc3271a2a0b140f146e3925e280a24cc0170aca152402f84990d922c2c00d86d3172e1b863bb865f0fa11b4e3ce89ad0d0a1fd2364ca570f2a197c4d1449980be00242e880df0932275a253cd690a06129c1d546a1857e07fc0f1469b98a614c2191c1c70cbe0684650832304e91a166538c03038a30540d981a104aa0bfc68283268d07004400e86de8adf34042b78bb08d03103c68043df80ae0f7a2d6c1c70b5919fe4d387990cbd19d60d08ca104e9197e5e181c70342339c0cf46519786071c1088bc68c8b21fc2cd887c8c3f006c02d86de8c1f34143c645e5838e06aa2f0c5bf0b7222741b245d1804e2c2a2d8c7cb016a1ef22d7c01b161516b60d8822f0355164629f8cb48afb006c648457b927202dc47d45719a1a32d22b4c40f047615f465241359252268c4d880b7026a0ed4479868510cd06ae0d0819f194206cc0d88d0504aa083c17f8bcb19e1040e0818910818b06ac0628c508187030c6a581ab18a213a45f645678a7a35d228fc05f09ff00242854393876a0e4a27ac5a514f5046e13d811a810b021402f80090a16150472a426d804e09b2176cddd14f90b5e4f1859b13c1037e02b84a4810b037c1768a0300be00242858085142a14ec7294085810a046e27a8a18810b160c16b8565143a0ed41fc805901ea152402f800908d622ec3ee8a170b36286c57489c3010a261408d8c03182a329c5914085943a0ed41fc805901ea1f742c1812701ba017c0428217094a21dc59c801507ce373c41444f58b32285a176c0df125e017c00482ed0972181472744b98b3e29e2224cae90a7e29f2176c5a50b3e29fc1768d8c883722cc05a89388733237405a896685db160c16b846908e2159402f80090a160ed42cf85190a920cbc09380b90732151c3d389e10f0207b40f881a31962067c42380c904e634b4039806d085a2bcc1ed826309860c9c2f9865f0b750b5e1da805f06c60d941b383e705da000c1cf86ad0d561b0c3698c3c84db0ad413f8a9081bf09b406f84b883df07bc30740df876a005c02f80090a16037c16b8059009e0154414887708360bb42c184488837225406e836706ea0d841b184e108ee121c61b87dc85af037c02f80090a160b5c27a853b08361a8227aca7b0b3229e2224cc1b14290b5e1da801700be160c16b82ed06ce))) (q (ReplayFast.packedGroup 6 0xd4030809f0252227c02f8323076a1524197801708822a8434a86970d321b0c35786bb073a12740f581ab036e071c1da805f001216ac136850b06fe24143e0853b06ea2e5470f41eb876a110455086970d5e1a6435d839d093a017c00485ab15d20dfa094c00501f2018401a8aad0d561a4c55088ec813f001407c8061076a00d404f865708822a8434b86990d5e1aec1ce849d0cae005c2d5826d11dd027e55686ab0d262a842d588a280c300d40f781eb00c216ac4804061824e02ec05c85ab0b46030c50640358a92017c1978035013e04a41b981ab038e017c1b98323076a01841dd80b50b561eec2f683ad11790eee02f8323076a16ac3e38933128e0eb602d80f480c3017c191859d00c2324a1b9c59d06e316ac4c54129813e00d4094805f06e200242d585a715d2063a1b8c05f0646002403085ab0b4e2ba43f3412980be00242d585a715d2263204fc0350a92017c1978129013e07bc1b883730b56245a1b9c05f064616ac3ed8a05169a00446e8843f14150dc62d6867e825300d404f81ef065e017c2a481ab038e06dc191805f001216ac09489170fb62814008801b06ea375204fc1d7013d0c8e0c98684825316ac2d3812883df16ac4c140358a92017c197844103de00d41da8aa10d2e1a6435786bb073a127419183730356071c0e081c5178a0ed42208aa10d2e1abc34c86bb073a127434e801700be00241b885690b56142c29d89cd11d2380a1b8c441002e16ac4e483710fc50dce02f800915ca0ed42208aa10d2e1abc34c86bb073a127402f80090b562ba4515432380be00241b98322870f016c02a886086e716ac285853b13190c8e2d58988806b07bc2a4844100be002419785ab0b3a169c285832306e606ac0db81c7038a298c01a87f10c0a1fca1b9c1d702510c8e4d3853b135507be1c383b508822a8434b86af0d321aec1ce849b092e127436286950d86005c05d854900be0cbc2d5859d075a0c8c1dd81ab036e07141da801703de27143ef837180362f220f7c583006a2e542a8854f0ee61dd43e9837106e607ba1ddc05f03ae04d21d6c05f0012263457483b50aca152402f896d15462f241f3801b06c21f3c1b38b97130e0e4e2c18c3c870f11042a4805f065e16ac2d3812b03ae260c0d581b7038e071450287db006b005c01a422f845e14fc64043838b56169c51543818c461bfa1bfc90f016e2542192c90f0166231218fc5ab0b4e273218cc057018b085c30c86690cee031207cc0f905330014140c05f001216ac2ce85a70a1615045174167829e312a07cc00501f2059c6f4426d816e017c00485ab0b4625444a78ae908e20a646a641eb8b5636820b3c0f9000a059c47641b98012181450441678b3a16ac00b8441061e282a07cc00501f2059c2d581918b3a17544a6418f918a02d44a8416787022a8434b86af076a110434c86bb073a127400b80271792017c2d5859d026b00244e58ae9145d04ae0048129941e2ba44e040f9800a03e409380dd00be00242d585a70a1604a450786fd1456127c03085d100b22ab429f87e7002a1ab435886b5139a20cc31b865b0c3a0f340958e028253017c004850b0b3a16ac07c853b1451040e00a8cdc81f316ac2ce85a7145e017c004850b0b3a16ac0138543169a282c55686ad0d6a199430e89cb01cf085c062c1db16f2069a04fc5a70b3a299c02f80090a1602162a189d880a3150c0f54005810a017c002805101ce027c06240e781ce234a04fc09f00a2021402f80dd0d42031c37080110036064408180f91309040e02f832f1786071c32f8211033e0c6419284fb0a02063c3be8639048a33541f38d2e81f3017c0048770813f0144002808500be1b2404f80c592b6216c3b480b50645027e0288005010a017c04f80c501cf217c32f877f01661e0a062c05f01ba018406386e0813f017c46986d300c300442d74051800a017c004809f00a20fe42d4850b0a820e62028c09f000a021402888d3018a10042b383ad1a020182062c549172e031446b80b31231031650e805f0012178c2d482810a1600442a087fe80a3017c06e861f018e009c073812701ba02e4062805081cf159c0c8806180221dda028c027142a1fe413f801100a20f7c4ef4051802215140ca858f110e2114028816302520efc3788ba915c60182062c05f001203143ee80110bc6037c4e140c58b5209b428586610a82278a04fc09f000a021402f885912b62b4406e83b5018a031c2d880110d06059c02d80e70206106a073c853016a2172063c1d5070e031c34d8da8818b0ed41fc854900be00245cb85b10b521a0c285839900b6150c20d409f800a02140628565013e1124469409f8aca112404f40c783aa2c940638da8813f009c06e8565024e017c5088a570f3a126413f8059002a004442187f50b22276c15a85a5013e29b41e68884818b00140428549018a234c6348b97076a016434187c301661ef2062c1270a92017c0628b9701ce13b400887f881cf017c00480e70ba200443ee85a904da1ffc57487d481cf0024501826d0372275a062c009142229a42d48a6f04da2ba44ed4005810a017c09a8005018a0c7c1bf84a501ce10042b381c706ca1e0c07c81b286ff017c0428135018a001418f8549065e0dfc48985ad0ed202dc479437f824e017c0428005018a0c7c00b86c907262c2c1dd838306fd) (q (ReplayFast.packedGroup 6 0x15ba32fc6a10cbd096e350825a8b271a842c944818d4212022f6c6a10bd9195e350865684bf1a8412f418b8d42062a078c6a101e10f4635083d0861f1a84187422f8d4208ba1cec6a107391bee35086fa8f2b1a8465f45678d42159a3c7c6a119b11e363508d3a8f171a8467847898d42336a3c3c6a119e51e163508d148f071a8466147818d422caa3bfc6a118ad1df63508c7e8eef1a8463b47758d4232e23b9c6a1199d1dc63508c848edf1a8466647698d421e323b3c6a116d119e635086788ebf1a8458a475d8d422cb2281c6a10a050c9e35083268dff0f1c2a546f180d234aa0bac17517c91a5e01286968dd30fbc56546e18d662f82369c36b1a711b2e0f68ba283bf2b540ef46c9876e2ad2344c04f0d111b161d98d568067341c01946bd87e6126235dc441173d1ae6006861a8d6f005c30d46a18d4234243c543bd8a220ef2306c3c70c191ac61f6881a8d43167c2d587a68d370edc6ed4699877208545c84697967a310a348c34506ce34e2346c53317ed1a1629a8bf683b72acc0ed4683842a356a340c05f001519fe02d8abb1811197e226844f0a050a0628882808cb73344582837b1a5a339232bc5110cad097e32881b5060a0c9a0e6c517039a097c0234659876e2a9232bcb2518ee068a328c1b304ae06d2119c48d0465191e13180b082ff144469f4101860204040bf462d85fe18b231cc517033d18de0d8828c8c4b14246dc462383ea187e0e6819e8c2f09745f7425f84be067a2f6c29b1b2110060118400834f085c0d345e5844a2d822f1c65903b502b608980ac8bab1674533423381a20482111c2330445164e2a28cda85330a644db89290946268a14cc299094212744934299853224c22b9c4250ae6164a2e8c54503cd16c628a855a8b5b16b425b45af8b5e264c4cb8443114916be2d788af115116be2258441136511de23c847709060d822d6c4b5098634ba2cac08f0eba024a219c4330b29096e17f825b064d1646084800f018104de28681368b1f14ec6c4458186de2ff2240c4c10902136428143a1809e0edc1d0457d829604f22b7cb17068a120465145518276137c0a0454f87920d1229ec9d1043625ba296c215043226c228fc40301bd134663584d107c900d6211803489eb015449e4409802a1022252c32d0d7d10ee007857c883722444a943b186421ba21cec51507390d4e286852c869f14dc687434d8142010a19bc14b027507ae005850903d50cd60508b53081e024454f84e51b9907ae5a58d350d1a07ac17b8b6e8447088c19341eb845a31bc71081ea861f144432f428183aa06820f5cd35045a061c63f4159865a002a09ac40306c904ae20d8134810b16ac042812b02b104de2c5852a8257129c02f85ab069a152414083350256075c02b8137002e1104187834f07620c8c502854f0fb504de253851f0a7604ac02b833505020d342a485ab010a017c1978901026e0ed455683ed0d5a1ad4332861d03d6000400a881b066e039c1b48bcb1146197c70e41eb869a0a042d5808512022ab435a861d0d561a4c1da812b00ae0cd4253805f0b022ae43288e1c82570cd4140834d0b56021425385cf00be147c2a181eb0256005c29e433585020d342d58085094a0cd46e589f686a32c6c5a28358869b16ac04284a700be15442b7858f06a2005c1a643518b9e002424d850a869b0d4c220849f00ae0d321a7c98309ea06e21a6c33d069a34841a7835109322bb421d458f80122bf470c434d8d7a1ad41a6843a8b03002448088a3093e347c30286b5151604da2bdc54309fd15462d58551094e017c0048afd138d1546004805f15d2129a224c05907da379a19bc8050166203a19ac8ff016622da0c8c5430ae104d60158a930cca0d642248d5a810b16ac09a8017010a06420c9cca70326071460a81f50aa104d604285ab050215bc2308029094e147c2a1853b026a245c2f6812900b62f7a09ac56f094e147c29a853b00521184140859d0b56173c02f8a0b026a2cfc5de83ed14450cce2a0876e81bf15047224085894e147c2a08085000215bc23085ab0b3a282c1998335066e2ca45538906810b15bc253851f0a6a14ec2a085430b3a116404280570eca0da4531805f14ca037c1d889a888b300a423084591b920cc43654085894e15040424333893e10ec35b86b915261abc1ad8333120d15be2ce85ab094a27fa0c5c1a10346070c6784187850e08dc0da40e5830e062c072455199120c9a2a7c01f1706354a253c5a70b56129a29ec3531541140600a8c9889f7347c6c344f580560c62276c02b1661135655b861089a7169c253c59d145d129602f837f0b4e0024285859d094a14d451744a5800a0dfc512449b893614d429b8a0e8937289c2a08a068933127c55540af84c602ba24bc58b0a5d11260db8be6883716042b544018c2e2e2a078c06115ee0c9a063c0c7174e07540788da887bf00745a443bd838e067a1cec53907390dfe02f83bd06fe0f362d58e4e877b16ac00283bb8b3e29ca1d8c05f065e17921cec1fd196d0dfe0048afc818702cc05b80c28533127c4d542358b5608d209ac05b026909b6004860483df016c6a641eb91f202cc45841ab88e2247205fc053017d04de09b89088253230405a894a800b0a6400240f9899a312a04fc541076101860fc8b66806b13e42798429096a0eaa002c0f9000a) (ReplayFast.packedGroup 6 0x3e428143a780be1e341d385628ffb00a41b48be8880f101c281477193b2017c1b087fd0ee2140c30583aa80bf145c02f49fd837a069a43ac05b00a621d23e7c7cf139527ee2ce8a12820f041c50847d18fa2230a0ccc199130927661bc845c8c7f0aa467144a39aee284a250c4a11436128c50144a1893e128450745c59bde21da2c2c5230a42180c2e285850c7d0eee2d583ba93a7167c2d28a5293a306dc1a648638b5638322c8c5a5147d017e431859100be28f235ec3f30d7a273659b8b1a90d702540c0857e8b23167c2c848638b561642169c2d313d1164602f89f10b3a017c4f4415d9732190c2c84125850a1e3a06dc0d701b602d40ae411f8a2e049408f827102462c5a29ec53d10d6218a29ec53d042a08644ca49b789c231c212cc25504b236ea4dac0511ad61e124d8c4c119ea1e8a3bbcd1906fa0d0c3bb836086870d0c5c749ad809e0edc07a4293816a2be2141c293050505ae008816a9357007c5fc417589e605d2200c053080126a60158bf88997132c5b6425b8536096a451c37d114526860618af893370cb4589454b8a2e152a48cc0b5123102262748088899f10ac26748a58a1e22924cbc01f16f50e8e02d83a2818f1444063498d881e0d8246fc4c311bd14fe29f8d5e81e3087c07844e38b7e138c2dd455f80b62b622a5cc4f07ae08343278d0305e62c0c265c6390a2e152c6ab84cb0abe158429982f2931717042dd8dbd123a13944c3c4850a0525ae00e8b2e893b0ee4027849d157925a61218259189a091a4b1c30505fe03f24afc4e109c615fa4aec2b503bd18ce1df863292b710942bf48818be2325a234c4e10a0611a4208486b90d62202493c485090e16ec07e847690d7085c43541db80b6076a2bbc02b0aed18de4938a2888cb11a42814433887e110c22589e884cf099c219446387de2fa21c0c38108c6268423089b488c7118c232899a8a5314a4303c90b0b3a240a294c5ab1a9d09ee2d5827a84cb0be43b441479052051c45d425b85b60bdc12d82650c6d137e26184db161d124e2498c53020a137c281438f871e181c14081d501a2011a098cd47051637e42948130850b0a1c142832692a70f1c289860d09120d221a7c513078e2fcc1a7895292af1ddc1b1495386920d14211865e84670a94119495183da05fa479c01f06d60fb45f440fb81f623ca4a7c2c7064d25260508594927b08545c0802315b524ee378864708620d12499c14b00d924be0d387a9113d226e1fa8c0d0436199c36e856a8d8b003c2c043f787fe0fdc32f889b07131dc41a4437b86f60e2219fc3670d8905160488dcd01250366317869300ca0cfc0a280d88aaf0b0c2ec408986560cb40448412899f133c2ab455984c21564590455180121542494c329065617ba2abc55707b51fae3f580850fe9249e2ce8a14887f22ec461843f1169247627984fd08e922be1b488ae922f0fdc5c7465185b6362c32889169233052c06949179a0a0c9a488c42308620242487c49f1a2d24260138d6e8713143c1b183610712143c3bb490789d202346c04905822603f2480cc0b0b7d228e68c88a306c1133626684508007000c000827f056a2a5a47fc1b3034206c4429819e91f3385c3ee48f591ea167447c48f195ee23c247dc2f7060204ea47cc8f50022384247bc239163e0c0c0da48f58022385c3fd48f1831623be13983268d03064428386808f7f005c00887bf0f7523b60e7819e8f7f004400b859f0f7d23ae47587e9001e231a475c01700221ef2204c40914d5239e4738a450b4e28f2473c59b0b3a2902470c4fd1621213635386b30da9158e1b28b8f109905ae1b58e42813b02742b1816a8bdb0b6c2f648df89b61084281477d84ae0c8418b85430ef91dde270856e853b0bdc0d181a1053a1dda464c51706452306189831d047d22de1aa8298915f005c63a48a5970e2e341bd88a389c2226a44fc21717fd227614282870f15226e1a28b170842197a448c36106c610843bf47cd98aa27f23e4c7c906d21f323e4c7c912ad222e022803f08620e42275c13d09d60502444c3b51839221e2578cba91070da4441488587ce037a441c3750fd9102653988470812293a43fc0a500dd1d761b28d1b0eb90606184818084cb099414e832690fb17c429d857890df00e4091486786260c7412248618b4e16ac4a8485f865a13742584817802a205a293c2dd064e0b1c10742f384ca149c654416b85e605aa275c2fb0309060627581808de310b437842ad89260ab42e5452d90ce14b44ba485d85b60be4193485b881e024a42cc1b10366339431c885385fe183a2c5c58b17e91bae2a284af059617722e9c1f10dd6174c0ee484d958e1204688481d87921dba407c05b151d143618e831303d2078c29f8246892f143424b47fd88d60d923f9c16d01f917be2f787d70fb20da43ef45ef93f60dbc1ba89e488bf1394239438191e223dc22f88f282d30acc26b82b5056e05a41c085ee8fe3197c58b4183884201c2080c10103051f462ce88ba8f9f16744e147c39192238446a47af8882285a3d5c31d064209d208fc2a5023d1e9e17f87688f470d9468d84db0a051e762a1853f0bf91e66059811301fd07260e481cb064d0d5629d8354871310841c483448d4315046654577959a356a217c423085e15da307c6a10c1d18b6350862c84471a84111456f8d42))))) (q (q (q (ReplayFast.packedGroup 6 0x123c063832b0d0a134a063c48f065625a416f848f065621c44f680c7074b0e944f78954818f031c4f586bd074a086c2fec32312fd123e16f832b13d221dc1e58515064626143428a1b091e171e3468a14891f0cac1f9821b15a6303c4e143cb8656001400542df8b560f2c1bf8af882730b7c09c411b846a046a150c48f05422c142e3867485430a842fe85cc955b00545564ab380b6015c2984ab180b62d342984659802a1962556c3b715620e822fec3150bf905f666f817d06021702555c63f15dd26561318b6a915b22b400b8994954f2a9c00780130f612a9e3dd800d1009176e2f585da954b061463e831304bd143e287819095471efc3eb800f116920ae3ef800d1055100e334867701cd02fe05f8b790805185e0d08617034528ae1388b24936f0ed44db42279452166c51541c9864e089c0e44a9d91de068a1d6c3b5075901ee34483b91aba01ec5d94a91944e166c51249b7990e0cea4abc3b51521031e0638af88373017c0dc469b809e1a6a219c32f086515de05a85769123004444848878092221a235c05f08d5096618e82588a27017c4ab407f802a01fa1a7c513069d035605a80d48327035c0c9481580b2205219bc0b5066d2416059890492bb108c4db49278a22342a3bbc2570eed0226213808891e713c449340d9802a0362249c96b0925205e1db8816911f015c4ae4857802223ca3e0c5a90b3e223a3dbc8570f6e00843e048578032006c42b4a9989e6366a54bc05b12290ce61db833895232ac460443fd87fa2e3a0d3c1a7159e2e52547c097012509b602f826c88ef2ccc23b47af926636fa3c0c32b182110fe1f68be10f020d620f7c05903dd10ce21f84330f5d2a361db86de951716ac7044899829634c2045c08b15511b264e58898897710dc364446795f227e2223c4bb088e119a410c05700962082540c4c307b527564ea8b28936b35ac4a789b494ff118467f4577859615dc60344018046077c13584008efb18143f145778d820cdc2568d80857b14ec2f882bd0ef9125e24b81b70aed29ee2d58df08af7017c2bd49ef8c0a27ba536c3f31595256e29d85f112b621f2533c2890dcd299621284128efb17c429d83550557176426285ea8403299453c4137892e04dc3be82ab04020c9c11185f51a89228e29d8b8486fb228c1be4a658b3e2852520c61b1481298e1db8441102d22164428b428b0300342c048878046003404c836f037a00ca035c333110e01ac61a489f83e2227a4e5c59d1395297e05a815894a7021457c416187ea086c5a18aeb04ee0582521cc5f0a4525a6042800a8ed3290c414475f9422167c53541e792d2079a1d5c3ab0a1f017c00543af8792307c1d7850f0ebe0d121a7c34f0ed1100e0118402814f029c3c28a45858e0142521c59f108d24561f68b3f08722b623c0c3b306ce1e0240ac04f00b62052430c8611229101e6a5828b0186314420384e917e1290635a83a0947311942f046878cca2a4c2f8853b00562b146ad827704221b9c343857e89bb13741504a0186de27f61f68c6693ab301421d46359a3e18d24dfc21707da04ae36d812a92870ca4580491592ce16a44a2489186ea00745cd4655876e350a2f4c3b70ca9157628b87870bd22db2299c54b0a66157242ec8911aad1bce14283271b3206d21bec37d08d70d8c1a1846b0add1abe18d8af089f7005c27d4531922a250a156c045055a14c2351c27119591a4e2f983268c970da4444438d87ce1bca1c5c38d071510d600e89fc8673016c3258b89086a10e45e083388c971a7c35186930d5e0ce421b8ab4835300740d486690c56192c42e49879aa2010207bc091028a03dc005496b89b2261a4acc4250af1250610881de8203040407f493780560dbc564896a800b0214002837f142521b62898b030995101e238810487f70fec20348659aae1bb4464830f09120e5a3d5c7ab043608644b947ab90ca085c436445589de13c422a478180be0d12377c42d1afd14862c1852085730ae44df8c95126d0ae637782b905762802377c941056e2562306c7ab05c6083a15cc2b9056a275212ec25d0ddd14de5908cc7191514864b58acf0a4111962358464878f0d243c08b1687170e2c28143a980be2c5a058c14501622f8c18b8bd086bf14dc37f83c7122e12041d4835f0c191e465f08aa70f2127ce67b898a81b7036c0d144f588c213d24aac5a713e924d600a8017101119c600a83bf0ce11bce4b586f30a411f0e4aa87c305760adc49f47c3961a24d2221c7c313e628e42218a4293e711046f546718ce23572307c60f1a91272e2d589ca8a4306f429045918b2227cc4f445918b561642260c4c108a128fe02f83271b26062a4a9c1c103860c9a42ec01b087604241b38bad01d11da61e389531a4a0d243058454846335c4244850284430884118876910ba07a2053c3270f0a029c2ca405580420152516c5b9120320c4419c5b90b3a20a23aec8310b3620ca02ac0550c31193622d89008b73167c3264463804a015423144cd8eba16e206bc05f1ac5034e06b80d319ea1332075c46101d528862838620941b0dac616416182c224123c6c32b08e91dde151885c8cf700dc07e450d83fe14322b1c069177113562418474839307240d8440380a6085426a43ab91461dda1d3c5e70ab503e602f83c9158e153c1d383ab0cf633d41bb840307fe) (q (ReplayFast.packedGroup 6 0x150c28b876f078a0f043ba809f03ea158c32f83470092036c13882210a4e014204fc4f1013d058602d80808257150440e40e7879e21fa068c05b009a20f2053c04d1081025e03086a3014d020e03081d30baa1e1452283268103145c01583ed08061a9c3598359067e2f82001c3350005011e102878b0ece008e0b78336800719d428b834b0652069400181910102046c36480230c0a129432b88730c6e041c1218217126e011c47c40238a2e06441948605094a008a040c6750a2e000c0c8805d00560d2c0d2851904a20ebc45182490a96090c36480230cae23e44398637042e100c09586a70ce60d6456180e706ce0db40f686671aae2db436e8b7d0ad607cc3b640238b3e16ac28b802b0d9229ec53c8a5d1566213420140038cea145c001854300c2008c351862302360c9c16385f30bbe1764305839d0bd5008e01186750a2e0ca4302808111f218dc10d8106810316e453d85ab1516167c4438a6a8007008c33a8517065206941f0811b0d9218141218003010218dc08380478b8a00ac33a851708061acc31d86a7042e0ca430286a30696173c3b883f50daa09cc1ac808306ce025c1a3848b01a2011c0e681b7064e0fe444d85f3055e160c28d849b0ed6177c3c18248800716e453d85ab0b3e01340c6821514d629e44b2800307ea0ad41f5891b07f214740b043e1804619d428b83290d92181416683e111f218dc10dc21b0b890b362dc804d05990f863c089c48047008c1b387d7102a0e5433a82510a2e00ac1a583290c0a250c36482cd10e60d6435384031412288c417869910f50b362dc8a7b151600340c640238cea145c1948afd068e113c2268d57102a074c28b83e10856008c2e5852a80470b3433a8d57068e113c40a83e108561b9425981d30a2e14bc0e7802304e61a4c2ed40238fae205419486750a2e18146ab83b3072a20843e787711bde008a410c5750ee229ea166c3470fae0ca43f882cd062e083c0668b6c902b19d428b83290d7d1fc6189827307351f5e33a832919ad047e06a811f184d17560fa88ec888b11142d385d48f9b169c3e647c1881a27641fe8502872b0e5440a8530804721dc50a802314051e063ef89471056287c00e831883bb2acc0ee4563878a0f041c587f0871f33442e6425184a205fc2b1838e8ee3145c0d18ce503da06dc49e46bb802e1aea00cc00d0031127e05b878082cf13f424f413189f2059a01ec03d0261195e0eb8ab08c8b245c3b8439b83a6195a061c7c10c8900f6061803c80770e6c01d41d383a628aa0b0c0b302c1174e02685d28f9b167454247b989de2a620becc6102f9176e4a185da87cb13cc1f2455f860e325a012c3ef004a31b42af86a908720d723d4c3b9187111c62ce8471121513462f884d08f2b28942a68a2884c7098c499455787de0dac4db43af8a820eba289c7fb06d628f2248c025003e1ee204cc5a914a2021451b404989220e5a00cc0190092026202ac053001a0152268c5350aad1236613848d1231026604c803287571504257833309a205021c4c7dd010a1f5a118c05f0a82245c3ca83ff0a2608c41c440f5877e03d2098c13107551e060b6813a8dff0fb420246e384222a3a27fc6750a82017c27f45578bce155a366cc650ac112ae1da816a813f12ac04f46af89b21702244c05715aa36121cac05910410c7e02d8826839718fc68281cb008a0e54244888a859f0b3c16d86ae85af0c7c16b46bd812e00ca346c4c309611a0e0508dbe8cff16ac1764675894e395232cc1551bc117f62d48a5082ab16ac0aa45e382862c9c09e44c7898e12c21afc35f1a4a26c437f44199ab22b846358cd3083115ee27b84f1096112d626d8da50969143e6158b650d8113d606f833307ce0ecc4d5449f885a237c5aa4471893e13d2236c61b0d521ad421f41df801e077a202c05b0cfe1b345f443fb809a10140068ad4813f0fec04f4405809a101221ec04d002610f2233c217151110f656a8d5c8803173464b84f11af90e36015836f071a0d621fccad70f521a0a10dc3f5043624da0b3c3d502cd0eae0618d4708e20a2c3e643a5879e197a19ac0b515cd0b7e15f81e285a70efc1d540c785be2aa401dc0c7074a0b7c01d8af900be100402d82d3010a001444a83f9004e005c30c8403066910062008085081f00141ce89c2880324fc4f488fd137a02d4013839d116a27b42008825002612742bd89f4880327a4195850f12a90eae10a81f10ce2178c28e893c874b031c16f83a515f2017c04285fc874b0b7c2478984866b1e0450a40c1887a030216fc0c705bd063610a840081ef09ac0ef40c9802a290202ac02111d2015400386b50cee18bc03d403d9a8e37e4145803d193d00ee07b803b1b8e032207bc5ab019300ec371402394da008c3598402807700ec063c32b075500ee16f80c90076294c2b2832b074900ee06380c9131a0d9c01d82df024e27a44c280f7002a134c34e89090236063448140f796a6103c1958829066a028423680f6819319d42338a5301911286195868488cf0cac005839d0009032616f8a150cea031c02c81270656270c247898508ce017c00280c91052005418c802712062b0425084330cb10326050820d1a062d4403683d905ca03240ad446785be0d2c23344a186561a142504499939a126233ac2df05a5134e00a8cbc891f035c19140c785be) (ReplayFast.packedGroup 6 0xb32157c5750b3e16ac28885150b72013410a869d081108a600182290cea0abc54587d30f621eec3ec832b0fba1df425284a1042e0e6c3f08af515410abe33a822900061efc00e831f01060abc4e184a5058d0abe252801d00060abc4028829104e11045e484a1105900c610b801d00610abe026801d042a186435a8677009a0cac00184a10c0a0ccc19c88b9055e281a19cc04d097617a2199ca13113e285218fc5750cea129418f859f0b5619d442380030f7e16ac00e832b000612843028333119e296452d821708790cce0268a8c863f08a404142af877e1aea018c1f10ce218cc018892e84c3200c28f881881ef00ac30c8669042e03dc2334229800619d418f822904c2382c3b4804d02d60edc045426193ae208c45987d5009e0dac1574229800619d418f87bf0666382c0158261045220a440c888f042e266c42242298a8201341148c4102d50cce41188b30faa13d41b5893900960aba18fc02b0f7e16ac25282c7063e0dac3d887bb0fb6013422085e8863f16ac1998441067a1a7468f81f3063d0cce2d588b906722012163c8b1103e298c4e0426181be098419942af89f6112c4f042938786368a132c19f19421b1c01f426187ce0ecc4d440a780b6029a114c0110da5088e1f783f3146907763c2832702ee077210dc30b028604ec2fc84c6840b13c426c84dc83bb0254047842718b1000e001867483a709cc10481a2834f16ac2cf85b914e629ac1df804d0f8903163e78083020e022c02d80c7067e224447c40b18b3e16ac53981390116020c53586c9076a031c02d88911515000e06b8002813f181431b40978c0a29e2001c4a5000501461958ae88007025c001808302720cac063860515d21b24045805b013e23e40288636813f000c09c85ab0b3e2a2c53c801d0022085c447829312c9025e04b81910006046c3648139013e069c554810706d203140588636834f027c0018139012e0644364811b0b56167c52e8a6b06d2031453c80b183ea06dc0d0819f0c9e09c410280b10bda2202062c05b0056100c1f68778813f000c09c809703221b2408d802b0696074c0ee8aa900b6086c31b853b034e17c406280b1055e1fc404f887d0afe16341f3832705ee16ec2e0852508b6067c365835c8437016c01589bf08060fb433986a7158637b40f6817f11f1077608d80030272025c0c886c900560d2c2d5859f14ba016c0ee8a790a76069c2f880c5016229cc157809f076a15fc1f3881b155e254428941dd80b626fc0f283ed0ce61ab41d985970746259424a850e812f086c1118543012e00ac00181391552041c1b48901009e0edc26986b10d2a18dc54986650d8607741c688f88437025c10d41cd8b3e16ac0e681388447025c015800302361b2409c821b1552041c11486370a7617c40fa81b70342067c13881ed110209dc407821110fa256c2ac82610bda176210dc003027200ac2d5859f039b16e452e865514d5025e0e9809700c2046c2ea8327073a086a04bc0030272046c3648097039a2aa41148636839b088c24a81cc812f074c1a585f1034e025c05887f1013e21f42c68767041e2bec0cf85250b75073608d80030272074c2d5859f0b72297400a804f076e0e84556818d03ca1ab435a85131bea29e430e828102fe031415e8265039908a602d802b07da100c0f286a70d660edc1ae83a3087220a2111c11b000604e42d5859f0b72297400a804f076e06346fa81e514f214ec2f88355018a0abc04f8a7317aa1ea20f2c02b0dc2100a0eec0610a861a8c1148223058e17d40f281dc8737031c3ed4385864e1d9c1b6c173066d0d660ac80c6867f0edc51642ab8f16067a128c2cb075508a603086230d460c9a10dc543058e17cc0ee4215803a1ae20fac3690be207d413b86e70b76116c2e18c8f1ad907d6562866b0cc6116c3478a4283e7013400a8d1e83bb0aac2ef41cf847a05dc04741cd8a2202c443e8687055e16340db8767033e07b40ee41a78a76074c28881a50c0a17c40d3858b1a8a0f9c108809f039a177c17f84db0dce33e422d8496839b14443c388ed047d069e29d81d30a2217c405887f1013e21f44ad857f0b1a104c3b384e115f61b9a062c1d30a22025c2fa8787033e068c0e788ee812f025c6a240b18be214ec3bd82bd0345027e0e9851105f20e6c3bb8265033d025e0e98511047a08a43c38a9c80a3007400880c48007000c33a83290a2e046c3028083012e1294063894315d21b2404f81070c6e2aa447c805b003a10d420186670d6602c46fa83fd0f821034310844f16be1bb41d98051073d02c631b87950a9a27ea04fc6750652145c08d800301062ba43648943094a031c04b86050b56167c5458a5d14d629cc53c801d037a10d40d3866706ce15341a38df5089e1f0204bc003114a020e13e838480a30f9c62880b0800719d419485170c0a000c0c884a50d92012431b8161155101262d5859f14f2058452e4003865219d428b8605000600ac1a580510d922b04041839d0092027c31b810715520fb40e688291426013c1dc85830d622ce41b78211012e23e20e6c59d10622894485804f077211843c8409f8b56167c2dc8a7914e629ac52e804f0772160c1f6858116722a2c1088097980e025a028c3290cea145c30280510c6e058435f8aa880a30ca428b86050b56167c2dc8a79009a020435f8a5c8093))) (q (ReplayFast.packedGroup 6 0x167c41480130b36286c375856d1289007600e803b00021a0433a403b800219d409c851703210076045808101ee011400e85b9009e00042d5813900a2025c1db826a803b000c4ff818d007600743f240458006020407b802b031a16e400180bf009e347c34e86b5005600042d581390cea0edc2f4833b039a18d4374885506ce144c28885d514f204dc0bf81d50502348c29382a5008906364f888310866205a07bc001031a06ac4198081031a167c02781390b3a128c5da80f7042a1a720d5c51500a10636040883300561a6c09c40818116000428b808100a10586000809f8a2e014204bca4f00761fea040c0810652000404b853917ed025e28b8329013e16e400981bb0b56025c33a409f80560ca450b8831144a004c24e81bb013e28ba040c0010a2e020402840f793f200ec3ee40518cea014404140818b3e020428b8329120219d40dd809e8103004c48040018102017c0ac800080ff2404251807f1be9020600084a50ce9000600086c8800f279c0428a028003022c06b80070102000402d8d030006193c151827505b60b9c0d580030b56167c33a827b0272128446c8a4f0a6a005c2ec80f70be229e2040c001000e016c00185ab0b3e19d413d8a7311b2020454580c7010600ac0b08139002e2f241da818d0c2203dc42a8b9b14f20d9c4e8868682c319d41948161012d020600188d90cea016c00e800f0c32100c04b832b0652020c2558138800f000400180071a06193c10682a304ea0b6c17380808357083429983d7160d020602d8675023614d42ec84a10ac217c404183b303ca18da003c0070102031c001805b094604e40418433076a00ac3e88017173d02060018aa3094604e447c84331b61001e194805b0006128c33a8081013e046c01d8af906f6085c47c846b020e0d9c29040018d92022c0008279018a001c0638901000604e40418433035509e600080070cea022c06280c70103145c194809f0102020a135c891157d084e2f98c96801b003410987bc84c3247426a856e84bb0cb4677422999a234b2109c00d00261eca0f9c173011d06ae01585e883532db412e8ce4834f145c30b82e50269057e22a86e5069104d6659815f0691019617c8031864e1e2c30f4001800e16ac2cf803113c2031c2cf85ab0002141461f884719062afc665804d05a637d2000c0c7065616a42d285ab0006019400081f3009206a41be84bf042e236c424843d14e9019606384a50ace16a42d285ab1506212c176804d07e206340d58135111900c636480310a2a144403240bf817e20dc00b880a817f005400988ca80cb167c2d5827d187e00ac0d340318b3e16ac001803111b2004c2dc40499096004c46e4031809200c40418065009a16e2032c3290b3e16ac07b80970451012601885a90b3e012405f82130026214419480648427084c194800311a2058430288e28427000c47240bf800620ec00988cc80cb21043028161109d012601883290b5216ac06880491072212c07b80be809300c42d580d100ca020c1948605009101960c683290b5216ac0018a61111a294446e821300563044309840514ee18c41f383b9087a1b8c5d940318b56000c01881f3010600ac19685a90b56098441a884b0a8202fc336821706320194421881904fe0da444242618106013407b832d0b5608a42a086050cda00ac51d8a6906d22dfa114c99b04f100c62d58003006207ce49a88c7002620d2018c0070b5603442cf80030b72022c09c808303e60edc07b869d157229e40188a6a83eb1b1c6df41a9817e004c0aac60511ad02fe302884480cb0cb40ac808510322ccc4094063810a04ba018c1d502fe0a04650860d04ea0a9c1a94007800e23e454580078062001c28b8138800f1b2401880650272000c55380bf000e19d403180c5009a1a8440040078006019455380310272001c031804d1201018e194801d0c32100c04f400780ca000c5538031027202fc194801d00061d74026861b000e186435a86d90c5e19dc20181a902aa169c1c18e03118a266c6088a0f144e10140f8843d07720f9c37180628353013450d8a15133630442228a130ba633a2032c1f500ca000c2d5800d0b3e06a44f041bd86ce0e4a006c00f001a20220d4c3290b56000c05f8675035218140de41a98352015c0268260837b16ac00e86190cd2100c422837b128606f453440658b3e16ac03289e08377013c0dd406583ea167c00180650452003c006880a8453129411441bd94e206f41ef42298b3e16ac194801d01a21864201809680cb07d42d4859f000601941148a8714aa09ac42842798b5216ac5288a7d109609ae02680f68453003c006880c8427294453e816114c101961948b13065216a42d58a611096016c006801d0c3219a4003862f0c361b6435a85650b52167c2d58a5114c2212c3d688dd1822019453b41f5806204e2032c1f107f610f413582b30562084c1ef8064837b09ac1fd41a980b601340d441bb87da18d41d9869083532be41ca880706f602dc41f8811037a09fc0d440c580b61552032c06504f206ec562406587721a2403283e90b0e154c300868b05b100c601880b19c2e382a018c6750452144428a80030f7e02c40fa834b018a1b2425189010ace00c431b41f592021f3c041811b0946041c01881bd03ea18da058c6750452144428a832f055e0d2c05886c90d42) (q (ReplayFast.packedGroup 6 0x120c02040bf99f60004013886900120cac284832d166a11cc26c80bf02ee01944af81cf85521c8c38180770e2d05de2ef8143053102fe3a7871b00f21c1a04ec009014205dc13e8105052e121c07e4013840a028400981cf011b141c3c5803104fe068a009c2050142141c0488013011e09040bb821c80270cb419582050122378c1f380a100ea141c28485710002009c004832900ba0844046801304fa0c1c17c8105120a11a433c841d084210941a68c5b16a207540938b4f03da125404e80bf04860da44c881db12dd090e4cc81db12e102fe4d281db12ed027639f87010e821cc438a825309ae0272009c5070a1215c401380128123028428385090ae22a7c04880bf060a08760e98030840b141c28485710002009c195832d10d20a8c102824904860aa413d87230b4e25f410c89ba840b0a8c283832d04b20a24155878b0062093c0ea81a305ca0874102868d00e50a261958509065a0a242fb85c10afe15e44af8a64849f141c3c583e30061087612c82a30002009c0048507065a08743c58031034609cc172824e843b142414485f70b820c2c2bf816f043909661518001004e141c284857100120cb4460806500620c1c18282890b822414237814f028609620a7c009065a12dc258814f02750a8e28482c70be20af403282a30bbd0af616385f10656141c284832d057a256c2bf83550b1e104c170895f14ce00c2163c0270a0e14242b882c680cb141c2848571004e230403242a38a0e14242b8802705460b1c15e88c1060a00c2163c32d000221a4195824904860b1a151c32d004e141c2848571000221a419582a3057a0b3612482c785820aa42d5827a85830cac196896d130626041f7898904321c8a15ec32b0a120cb42f8895b0afe136c20942a3804e141c28485710012090c46085f10062176400e828912c613144828493015610bc02181d5192d093e15181410531044e1818113020a046459a411386120c0c07e410180120cac1968413020213e4213842102250876195832d08de257420984f9084e1084020811380de360c089815a82fb05f41958509065a0a3418182f70af2109420984db116e1c6a0c6c02700120cac2f181050b8203ec09083810319026e195847907021c14397824f01360bd410e863c85670ca4284832d08f6133c2eb418382960cac19682b309b6060c055858883070cac037808f0c110236195832d060a022404684e91a92060c209425985320a8a120c32b065a09240508de3011e13a420884fd0842108c62d8b71130d02fe01380a1153e0244182824104b22d5405f42b3801215f20c0c0a1004e0cac284832d153e023c6f184e9082211d42108899047e06046bc84b30702177c14c875a856310544cf42af8f56269a154c2a913320fcc4cf42a987ea0fbc4d3422384860cac196824910d20ca44c8853d04461c8a151c3290b5e115c3ab429780120cac048810509c211ca140c32908ad095e19684b110be1aba11fc32b01422524047827d0302262a054c02704860a0411f8d490152095c3d7428180120cac17f85f7060a00742e08143090a34da13fc2e51c6109f617f8301011d09ee195832d049214b43914149914225c44b78dc512ed009e283832280430084013886882230a5c0a48111061a194a13cc63f1556048c22e426b8f4612041e342518a2a06c432781b3033e068467e87a6848f21640e081c310ba0bcc32d83770aba1e1c29c886d048a0f4c51c8d648473070c29a851512a61e1c1d341618a2a2bdc3c38161033d085e28a8af70f0e058431c40c9809e032210ac36f13a907f61da805b02d507be2c181f1077e005417541e5838a06820f0c5150342068c1058952839b014c1c3897282c314540b041c9854a0aa40d041bb816e1fca0d5c239178623da0c9c1c501ae064c0d083b1053608b40d74191843e06442c941958f120646160894e831b1cbc38780e10e3105864a9878716cd02b66018239038a06cc71781c904e62ddc3c582dd015a0af4147413783c218e43bb8b6c808b1dd43b981ed07660112081c5a312f503de18a82ff0abd02fe19082570d05027e4188829141a1ec204bcb47174902062228a97044d01fe4f68085142501464a28085127d00ee2d488dc805707bc005401d85fe3662009c78b0c3e0902001c8970fa1000600180130002230c2d580130006000446c40138b3a00042cf800311750006000801d0026151406b85708027000400e81a50026159c015851503fa0654028402b8056000400e80130102151401d85ab13e21104665807e8077007401d8a3c81030d2c04f40518ba231e417c824704ae067a015c59d003a004c015859f13d200ee00281588057004c1a58160802700041ce8083002616ac015803b0102004c000801d144a01444f880850882040c4a682510ce9014600e80010ee61dd41e283b303da1bd402280511299020601d85b9106100ee2ce8013800200742a2832d0cda00041ce803b003a211c5278a6b14e6004c0158081147a0da41df8b9b17f6012c1f3896501be19d2040c01d00021dcc3ba83c5076607b437a804512ca01463758674807700ec000801d0a22198201dce0f0076020c2258017003a00ac45783690d3a13b41f3859f1052014406f8e5280a314044a2403b807604e2022c0130ad900ee6ff801d00020d3c3ba8773078a1bd40f683b30056) (ReplayFast.packedGroup 6 0x740098065029602d40118203006e15dc3dc84eb096215ec6d78c48806f008c0fb8675059626d436082a509520102011c013004600dc032814b016a24cc6158c3500ba00e41ed86f70dde021c005813d04ae1bf201cc4f709923122011c14b016a07ac10f81fb00722daa009c0230026019c61480f08027008c00980650296035448c806903ee07fc1018327053606ec6d78d9d08a101a648c80d50026019405a89331856017426483db0dee14e4377822105361fca033c0230296045403382bf064e07dc29f8933173a079c284862080cf0454011814b016a127c28683270c4a002a011c2c50045019605a806b0ce90176499842d185501066138d29123100e605a801c806f052c05a88fb051a0a7c14d8918802300442ab402d83922bba013c01f17b500961b889b28027004c59940218dae1b3c3768347076606f200ec00b00270174016832d0a12141c1958329004e00042b88013062a0a440e881c9177632bc6568e39007e07b4033806908ae16bc14d82a70c1e21a438887250e5a1c343a2871d0eb207340c484bd05ea0934301847f037e0444337865d017a1904188810f05aa00845ed808c80270004013832b0a120cb40098039003a11e41c0802510d200dc67b83050082092427480e280830cac284832d0e9a15fc15440378002009c01288690656004c00e838108f200e407d80090652141c38c816300821d3403e80790e4e1c1403282ff0e5e0384387886f006e1cec0d0819f0466019c034875502761d1c19889228083009c000801301f60094434832b003a11e41c0871902c60ca419688e10082104c67c80ab0842010c4c3807100de0754106814b125624b449185310c962492020c32b065a00941248013003a11e4013800107021c644348039062e03ec00485070a1213cc26d84e70eb605dc03282f70e4e15e4397807701c21c14387886f006e193c1568b20804b0cac0098027000200741c0847900720024284832d004a08f4183830505f2024402084db02ee1d6a020c32b0026009c000801d070211e407d80a1007209f43978025060a1c64070870f047a02441968de305f20c1c28385090ae2104427e8911084204846988899019e12cc08c4025814200e413e80750656004c0138001003a0e0423c832d00ba00b454f808f0e4e05ec04d85650482060427e8410803b00e4009801d014200940478173047d009600e80a1007209f4195832d047a0c1c07b80910b8207546f186790699007601c80270002004c07d85070a1215c4004832b065a21a40128065060e0c1400e82ff0152170448e8dbd090a25ac3c685df02ee138439b871b0e9e0ae40b183ef0a610096000802710d200e4004832b065a00942fb85f30bf20c2417e830304920aa40a7821b05321d3a012c02700020cb428385090ae221a419582cd004a000401388690072004c07d85070a1215c4004832b065a15fc2bc84250826257c63d84db0b82060c17b817d0bbe05dc0b189310e6e247c15b8920804b000401388690072004c07d832b065a009402080bf0bee092404e40bf90d20cac284832d017e0924071c959082502fe1958509065a15fc04ec2a90e450106004832b0a120cb427885f902421c24020809d06021c4c07187271a6e05dc394409d865627cc185404185f60bdc38980e10e410096196832b0652009c00085070a1215c400980fb10d2023401c8219004a0bdc17e85bb0b82121423a895f055209ec15782b1115a29fa012c001004e0ca414085af065a0cac19480270002141c2848571002603ec434808d004200e439a8041041a00944c989a3115226bc00b8bc8804b21a4196832b0652023410c81cd0a1200944c7853d08c217dc2bf85790eaa238427084251b7a140a012c02106560cb40128999133a2ef4453402590d20ca41958509065a11843aa891d1b7a0f6c3a28025134e17dc2bf895f0825009601283b5002e22aa046c97512e225cc4b788a1002e29fa020c001004e0ca4195817f0e3e07640a489748073141c28485710002009c194878b0062093c04681a304e6230422b85af0e4a1cd438f81d912f1004e28385090ae200040138329005a0374009803905561e2c018824f011a07540d182d104e6230417285c908ae16bc03687250e6a1c7c3ac803705e2092c0ab870c8073004c28385090ae20004013832b065a00b4177809d10d200e40b78179060a0c041848041020215fc154827b0e461d4c395874d020616d410c89b8808321a406e832b0a120cb467d80f308be15fc23e848505521d443a9872b0e1616cc1414039802600241958113017e010400080270026027443485070a1215c4004832906560cb407f81050cf603f448288f3033e00e4239806900ce13bc26c813d08a60464032857f04460aa439c874306621d2a08cc0090652142419685df02ee1cdc3ab87490e7a0cc43e140ff865a21a418980dd0656142431682f70afe0aa413d82c10e2e1d4c39985a302d225ea05fc0410156004c04e83170a0e14242b88001004e0024194832b065a238467d8413020a03fc3cc84ef09b6139c17b80370072114c0c685df02ee193c39e87370eae0f6c3e183310e9101060008027002602744348009065614241968041020a0bfc18182f7017e09242bc84250826136c0bb87290e3601dc38340bf86561424196857f039d010600980bf0232)))) (q (q (ReplayFast.packedGroup 6 0x1c294807500fa286c1928a0f146223243f3801f001e243c0408d1d018501f603a80630a5202dc55982bb00fe169c50c8a1d0fba01f46a5407f80be0c8a03ac0630a52005c00385a9056a02dc55980b30b562a0c46e8d4b1192084403a87fe80fb084403ac01f03bd018e00b85a080af087c2a18194802f005c08d403380be071460a8ca704ca2c8c07781ae8057007c29480b71422251450e836f00b2003c5f44017800e14a4187805f001237e42528afd0c0a23240db8017005628445018a13142a015c3ee402b802e001c29488c90012017c5748605094a02dc019894b11261f1c298800f003e00ac48a4033802e14a46a58211000e2324004805f15d2181457e84a5061e018c01989c51382272405a89c680c71f6c3ef87e3016a1f82019c05f094a005c00485291bf206dc3028afd061e02cc00f803300fa018c45f8075144501f600f88bd143e01d6007844880c7007c2948df9036e0dbc4fe86368067007c29480b31172281450381b9001e34841b786d0802f14a46fc81b71a96084400388c90012017c574860515fa12942d58529061e02dc0198017122614c44b0812f0f96015e1b7801f13f900ce4ed87d513ba277c4eb836f003e0fb41a84017861e001c15a8a950ce61b6c00b87f50ff21fdc3f785831535005e15a8a950cee1acc3398a9300ae14a4059801f111e003c46b843f18d1001e29480b300be002400385ab002e239c2c8841b1a9626845748323042228cc4e787e911d6007c4474017800e017c00483cd15fa046c00b80070b5614a405980b700be00246fc84a50c0a2ba419181b711d6018c03e80750a62233c3cb879313ae00cc3f7407d800e16ac18789db00fa244a031c5290166018c4ef87f911ae1e943d0803280eb0da41f680750fee255c3ea407586d2007c42b89fd0b6d005e003837f0b5216ac294830f00be00244e98a4914a237e42528afd0c0a0c8c0db8a47149629343f68883025a2d62003c529016e001c042801713f20146203811a802f0d2c2948007010a287400b80b700a2017c00483230a160e2400f807f140601d42a089c30dfa286c02b8d4b0576250203fc01f010a28741878a11001201646fb88570b8e284a003c0b700a20c3c02f800913d227ac473859113de352c4d084a515fa08444f2800700fe02d61f6849880fb0dfc042830f11a61e7c3cd87eb0066292203ac069073a08bc05b805f0a8a15c403a81c31bf2046a03ac545043e064403a822d191a0772034c05f00fa064a01cc85d06ee028c42c80b5034e191c034813f0072241c6b240af816a017c51f81a702be21e2055c05f01b60d22050c859017202846c582bf12a5028606388590172028405181c3045e017c05584ef0262105c1b28aa5027e054409a40ab814621640e1885d06ee0de402f8503015204fc05581f903f604d2055c05f188a068a054c4e909ca0d92051c85d06ee0de402f860b04d502860e1821f00be08b405089530df600e40fd893a814307e416f409d84a20d0c0e181c113b2217400486850cb602841e987c10a0602742fc82468143217432d80090d0a132c10586f2813b1f042328247050e16f204dc05f194e017c60a81c503e9024610f8775011f07e4092403580be0f242a78865006200d421181331a21023602f891710ba19141fb877f07fe0a842f0407d838a306203cc05f12a60c9c0cf8255035d01de00d843b001e341a03ac545083212d469785ad09860f9202ec05d061e00041b98075000201dc4c2407580ba0c3c03a4077861e0176000805d0332017403ac00110c5017628a805d0235019e6ef859d0ec1017603a805d128614d457e8067065a082c2f382c3006d01d6103806a80df179c366406b8382067a02ec515002608343278d03182a01741de8cb103821d9c13a8313029a364c11c849f18ca3294268828e80d30cac0ba847706c9019e14281b30386254c032c287042500de01b85dc80bb004c29a85151a06158465885e704e9011e0008025804a00042ce8e4880830c4c180825e807308dc0f940378ac2156c21583dc8067005c02b801f06d61adc30880330d521a742d2862706760cf45f4835b0876107c223402d8cfe089a011c7cd1c7d004e0a580b5004600b409e817300261e2c138891901ae0722009c02d0d8202d40a58023027a05cc009801d02da0b3c161833518562e7401c832704e20102016c02d095a19d2016c02d095219d2016c0471856008c01b80a3005a297c2588503091a09c43b3836d0f15011e0118037014600b452f80b5003a130c57f86f10962074c6588384806f00b452f80b5003a052c036806f041a130c01b83da805b02d4011801d029613e427e80e7014a01bc0b3802c804719d405a801d0046052c05a806500ba13dc27e8c4b008e13ac25783db041a193c4ca893280bb0194033804780d2011c499805d015e28840cf4069822a09c448c40678046052c05a8c49098213aa032c023029602d427784f1095a04f40b8802d88a23122011c14b016a145c0e98675004604c401b84f1095a1b0409e82c902e200b448c82710f160c9c13182aa806f052c018865f0a06035408b811e80630f3c03784311aad008e28b81d30d4600c416486c1095212b41c58b17074a0d12009c0b515ce01940a580130046035433a8577180e304c16586c1066e12a4043845100de13f41ed4023816a) (q (ReplayFast.packedGroup 6 0x241ab800480130c3c00c4007800e002400d4007800a001c0428138800f00040028373000e128c4a18674800f008c08d800500be0c8c70b80050a3215240068bbf038206dc003859d0b4e168c230802906960dbc4cb82150d3e1a943478649172a148c2e1801704ee06b414280e901d60394168810d021616140b2818f10fa04a2011c02313960012011c001000a0dcc0138519000e037402f802b0646216442e80a3036e070c1b38377004602ec05c802d0a6e00c411880f90ace023402c81a7007204fc0548041030900c6003839b140e01dc21d88750c5615a43678b95141100b6003885d06ce21640db835f12860e6c29980c500ed00ae01389f700be129432c40278036009c14a8004804f016c42e8367000a21640db805f0646001c01180771c2d008e0028235000e037402f832310ba21640e1812306ee0de40e087d10cb61bcc03080628037000400cc3730009003e54986c30c9a0d6a006c05f11fd00160008e4b000a0026011811a800b0c3c3af80050106017c00481b711fd002608d830f0036017c364800d15ee001c1c7800f0052001400488c9002e0a1c10b86750c0a129401a4017800e037402f802c801f001c06e801b0d92003402f8af7066a00cc002830f0012285c2cc8a191192003c1a283a9019a11340d181a10b9a1bc400c81ad002e00aa00cc01b11921f7400380dd036a0a1c44e8595004e20a200bc1ad09c5003e00d88c9000e037402f8af7000a0c3c091800f069202ac214802104e608a41cb863900d60a144a98483036a0c1c2de400f803623243ee800701ba0cd40028341019621942798423006210c44148145003237d2006c05f0646001c06e80b9024e00cc0148045001e22ec00b8809001a01342d48be907320f9c02480df119d005e45d80330036001400b88cf0076012600380290036017c004894311aa27f40aa400f803600140d2800700ee003c02d804d1052005c5014045803606943ee800f0f7900ce00d81a506ce0dbc1d480450fba003c01987bc808b001c06e805f03ca08cc60b403380360ea402f8009019a0794545401b8036046c3648023861e017c004822f043e2ba4047819f034632c4011831305b6078c0f481ad192e1004271879c8047087c092401b80be0c8c019801b02720c3c022804900461fd4252885714ad011602f805b008a19d2024c1390066017c19188f5000e1ff433a801b00660fb402f8045894a022a019c139000a0c3c003805f0012292419187ed0cb21a142528a4b075a291a00dc05f0012006c50a86050ce9006e09c805f000a002400d8a4d0c0a026200dc05f0646002433a86850c0a129453887f903fa296a002c033000a0dfc09c400589fe001c02f83230066014400d830f13d228440258a03000a23d41ba81d700b626b436f825110520ecc0db820d0d7a01c2019c11b00be00cc2b384a5011900ce02f832310b206dc08d804510ba0d9c019804913861f740e0800701ba09e45018069042e254c4788a1300c220a43e0805510ed01a608d8859061e070c0328674808b001c06e805f01220284022828701e100ce33a811b13b221640e1830f0b9a070442e837700be0c8c00380dd04f2002430280330de6018c030889680c711942664061889e09cc055405990b207040d485ed0ca101463ee837f0fd1013e091848706c5012e20789e88093001c3ee88bb138601dc02d804d140603e4414404580be01843c74033800221640e081c3036e21741b380a301760d0c187800f000e037405c809d009208c43b380651516006c084843b0c5219240258953015e01143e0803300420b941ea80728097070c00380ed00f2116c23281510cfa04fa024c00701ba02ec04e805f001202342a3850a808b017c0d181c1036e232405d800701ba02e4143889d0bfe0a740f08bef1276011401984a5011a17f2022c00701ba017c00486050bfa102c42d80a316b604fa019c0bb000e2a2c2cf80830d92029c235836700ed003e019886309fe003c33a4021832e06cc42981b0801f017c007800712860c3c01480210236019446482ab036e00d62cf8a7914e629ac52e8a010ff5008602f83151a0a062a007c05f00122ba405d800701ba250c187800f01360034022803501a212e400380290c2a190c6d3805f08da296452b87ef07f60084084826901810116003802900be20f442286ff104500d6003802913ae277c027846c806709b433a402d89c600ae13085be800f000401580071c9500ae003800106e5001e0038529016e0142013c01910ed001e0038082802f04ac01a40078a5202dc00b800710c1003e02f83210636083c65840078056009c2948007002e0d2c0078035069e0c3c059805f00461bf42d485a71336352c6fc8a15028e024409b8bbf0b06069c16b82bb0ec500ae0138007001e0d3c00b85a91521009e2948007002e003c253834b006a0d3c05980b712ce237450d8a7710960124025802b13c600cc15a81f1004e1ffa015c34b006a212c0348045003e1ffa007c0170a520c3c059800f00c600ac2228059005a237453789e300d201d43ff83ed0d8900b616b822f005a1bf4034821f0166352c6fc8e150456070c2488a3f089216ac553402b802e111403f807d0b4e0fb418785a900561f7203ec00f002e0b5c03ac22f0059018e00b8529016e2182007c529016e005c4308063002e) (ReplayFast.packedGroup 5 0x15c17382e50b621584036826707b202242bf886b18f612cc6a585dd0bf5007e06b800b0042067c0d68013003a001428480951612015c17385b10ac2137c1598674803b0084016801f00ba007200fc651036a0124172806d010e009a00ec0d70042067c2f2802d035a011400e809317ba02944a982e500e62a0400d401d81ae002c010819f003a0b940368089004d00760058509000e00b44a98019001a06ac05280590055004e0e18bcf0235003e3df8097009e0cf2004c03b155100161878005002e0582002c0330b560094019800f005a00240628e270026020c06388f5000a1edc30c861b0c2619dc35a8631145a022c251807b1bdd001601680330012003c71380130106031c2f28005030e046a009c0290b3a20c40318a0a80130094016800f061e00cc0098ab300120f2c005801d01ae020c49488f500622bdc02a87650b46061c4864009802600b40078033003e23d401c8083011637bc0048b18803f004c016800f0066167400f80c70f6e022c2518b0b1299007e019859d005a003c041890b011611644a6400f801e0cb4560400f804a0c3c08d8d4b007a0a2c6fc8211010630ec0db88f50bde00fc5028a070fb619c400f882700262acc0078610807f020c019802500b635dc1da859d02d61f9201dc0830bde134c04f40358516046a00bc017023500ce01983cb0105005e00b867480670c3c01a802d0cea046c04580170bca018401980d711e100ce0128e59076a016c516803b03e20c9c13980330d562f841004035800200941a5830f0cea046c6fa80171cb200440e28c03187600d4056821110ce09143168255008600fc1b3811d111219c41c8808b052628b2008c02500a619d447a80b106d60044045854102d6310434b40578a2a015a02ec515041a32c40098d0300ba09d400582db05ca006c03985510af60f42012c6c9000300040124063819210dc40b40618a7617c437c8ca5047634740c38c0112a621f40f085e704b6176202fc1c703620d842b9892680630c6c1398153006100660248cec800b058401d8019064e09cc002403b834a009418d820f0075016626d841080af1e1c4a9819e80ab254c15540518f92134c298404f86d60da43da404b82b60ba464d4049844a08dc19340458bda0a72012c67501ae009402b81c31a0a0682020c16b016100ee0e18d050335001600280d2807300141ac4035800a072a019c00501b100c60028af0805b00140ac401d800a0072015c0050285009e002813a80470014573400b800a002a00dc005028100660278aee802f0c540324015802a18ca006c315008100262d58470800f2be4002c0070b560012003c001000e))) (q (ReplayFast.packedGroup 4 0x54017843c801301240da4001804a0004137800b000a123c516804d001210cc08d800301620a2c0ae8606801300141878001002609d416d848f001628b417382e3023602c433a828b001214d428a825d006d00361dd84a28003004c00081c7033a2f0c11b878703da002c1088005091e1efc0588a2d00320d9c1b5805f0105000601a800103461454002848f0016046c0128a2d016219d40308009094610cc31b81ef020d0026012804d0b56167c5358e5901ea246a000c0010026005c3c34001806a007c006800503da002c247802d000200941ca834b0f7e019c30d869d001e00242448050801b003416e82e9004e05b400d801d003f001c041401d892a002c247802d00ce28b4064808a803300945ff86710cee110c617400d8002002c2f2820e8017004c016800b000e035c284801d1a06068c0c58209046e00340d581871b1600640da8095014a0c0c20884db0bbe1bf200ec025000e020c005850901ae00b40098005091e00840cf801d1566007c01581ad0052254c00c800d0356029404a8de30096365a015c025005a004c00e8ab30042001c041848f036a0124014c2e500e60ecc020401f80160084284830f0026007c65281b500920b9c17285b104ce01b200fc013003a035c0058021033e1794284830f005a06b4022801f0602) (q (ReplayFast.packedGroup 1 0x4400640018272011c002848f0026002c0008c9d194a0024189831d036606d41088003016228b433a800f001a145411c87870a6a01ba007c0250ce2) (ReplayFast.packedGroup 0 0x1180470272000400380831bea001424787bf01620dac231808b04ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22407 : (runProg 6 (evenMask 217) (s22407,get4 s22407 0) p22407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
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
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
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
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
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
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h9 h50 h57 h66 h67 h69 h82 h89 h105 h115 h122
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s22407 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6890 u89 89),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1130,(R Z7704 u89 89),Z1130,Z1130⟩,Z2015,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z322,Z7133,Z322,Z322⟩,⟨Z1380,(R (R Z7831 u105 105) u122 122),Z1380,Z1380⟩,(R u112 Z2269 112),Z3559⟩,⟨⟨(R Z562 u67 67),(R Z7345 u89 89),(R Z562 u67 67),(R Z562 u67 67)⟩,(R u96 Z1604 96),(R u112 Z2485 112),Z4012⟩,⟨⟨Z773,(R Z7579 u89 89),Z773,Z773⟩,Z1851,Z2840,(R Z6222 u122 122)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6974,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1177,(R (R Z7720 u89 89) u122 122),Z1177,Z1177⟩,(R u112 Z2058 112),Z3335⟩,⟨⟨Z380,Z7215,Z380,Z380⟩,(R u96 Z1446 96),Z2314,Z3644⟩,⟨⟨Z614,(R Z7412 u89 89),Z614,Z614⟩,(R u96 Z1652 96),(R (R Z2651 u50 50) u51 51),Z4376⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z7603,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,(R (R Z1896 u33 33) u53 53),(R u57 (R u49 Z2904 49) 57),(R Z6637 u105 105)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z7013 u122 122),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1196,(R Z7753 u105 105),Z1196,Z1196⟩,Z2145,Z3395⟩,⟨⟨(R Z483 u9 9),(R Z7244 u89 89),(R Z483 u9 9),(R Z483 u9 9)⟩,Z1501,(R u112 Z2375 112),Z3756⟩,⟨⟨(R Z669 u69 69),(R Z7435 u89 89),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1749,(R u113 Z2724 113),Z4588⟩,⟨⟨(R u82 Z1016 82),(R Z7635 u89 89),(R u82 Z1016 82),(R u82 Z1016 82)⟩,Z1951,(R (R Z3051 u115 115) u121 121),(R Z6768 u89 89)⟩⟩,⟨⟨⟨Z261,Z7095,Z261,Z261⟩,⟨(R u96 Z1242 96),(R Z7802 u105 105),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2204,Z3467⟩,⟨⟨Z518,(R Z7284 u122 122),Z518,Z518⟩,(R u96 Z1549 96),(R u112 Z2432 112),Z3824⟩,⟨⟨Z724,(R Z7469 u105 105),Z724,Z724⟩,(R (R Z1814 u67 67) u115 115),Z2785,Z5040⟩,⟨⟨Z1070,(R (R Z7670 u105 105) u122 122),Z1070,Z1070⟩,Z1974,Z3158,(R Z6834 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6910 u105 105),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z1138 82),(R Z7708 u89 89),(R u82 Z1138 82),(R u82 Z1138 82)⟩,Z2019,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z335,(R (R Z7155 u105 105) u122 122),Z335,Z335⟩,Z1405,(R u112 Z2279 112),Z3613⟩,⟨⟨Z567,(R Z7349 u89 89),Z567,Z567⟩,(R u96 Z1608 96),(R u113 Z2516 113),Z4068⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7584 u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z1856,Z2866,(R Z6466 u105 105)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z6985 u89 89) u105 105),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1184,(R (R Z7727 u89 89) u122 122),Z1184,Z1184⟩,(R u112 Z2067 112),Z3355⟩,⟨⟨Z391,(R Z7220 u105 105),Z391,Z391⟩,(R u96 Z1456 96),Z2331,Z3651⟩,⟨⟨(R Z639 u9 9),(R Z7416 u105 105),(R Z639 u9 9),(R Z639 u9 9)⟩,(R u113 (R u65 Z1695 65) 113),Z2674,Z4404⟩,⟨⟨(R (R Z960 u17 17) u51 51),(R Z7609 u122 122),(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,Z1918,(R u57 (R u49 Z2911 49) 57),(R (R Z6644 u105 105) u122 122)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z7020 u105 105),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1200,(R Z7776 u105 105),Z1200,Z1200⟩,Z2154,Z3427⟩,⟨⟨Z491,Z7252,Z491,Z491⟩,Z1508,(R u112 Z2385 112),Z3764⟩,⟨⟨Z697,(R Z7439 u89 89),Z697,Z697⟩,(R Z1763 u66 66),Z2734,Z4604⟩,⟨⟨Z1021,(R Z7639 u89 89),Z1021,Z1021⟩,Z1957,(R Z3100 u122 122),Z6784⟩⟩,⟨⟨⟨Z289,(R Z7104 u122 122),Z289,Z289⟩,⟨(R u57 Z1261 57),(R Z7819 u105 105),(R u57 Z1261 57),(R u57 Z1261 57)⟩,Z2223,Z3505⟩,⟨⟨(R Z536 u9 9),(R Z7296 u89 89),(R Z536 u9 9),(R Z536 u9 9)⟩,(R u96 Z1559 96),(R u112 Z2436 112),Z3830⟩,⟨⟨Z747,(R Z7476 u122 122),Z747,Z747⟩,Z1821,(R (R Z2809 u51 51) u53 53),Z5281⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R (R Z7690 u89 89) u105 105),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,Z1978,(R Z3207 u122 122),(R Z6841 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6924,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,(R (R Z7712 u89 89) u105 105),Z1148,Z1148⟩,Z2024,Z3319⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z7175,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1413,(R u112 Z2286 112),Z3619⟩,⟨⟨Z591,(R Z7355 u105 105),Z591,Z591⟩,(R u32 Z1642 32),(R u113 (R u82 Z2552 82) 113),Z4164⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z7589,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1865,Z2888,(R (R Z6524 u89 89) u122 122)⟩⟩,⟨⟨⟨Z160,(R (R Z6989 u89 89) u122 122),Z160,Z160⟩,⟨Z1188,(R Z7732 u89 89),Z1188,Z1188⟩,(R u112 Z2074 112),Z3375⟩,⟨⟨Z405,(R Z7227 u89 89),Z405,Z405⟩,Z1471,(R Z2342 u105 105),Z3666⟩,⟨⟨Z650,Z7422,Z650,Z650⟩,Z1723,(R Z2678 u115 115),Z4516⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z7614 u105 105),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R Z1923 u69 69),(R u57 Z3000 57),(R Z6720 u89 89)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z7035 u122 122),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1216 32),(R Z7781 u105 105),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R (R Z2183 u105 105) u122 122),Z3434⟩,⟨⟨Z501,(R Z7269 u122 122),Z501,Z501⟩,Z1519,(R u112 Z2389 112),Z3800⟩,⟨⟨Z707,(R Z7443 u89 89),Z707,Z707⟩,Z1774,(R (R Z2757 u50 50) u53 53),Z4640⟩,⟨⟨(R u82 Z1029 82),Z7648,(R u82 Z1029 82),(R u82 Z1029 82)⟩,Z1966,(R u57 Z3106 57),(R Z6811 u105 105)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z7118 u89 89),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u82 Z1347 82),(R Z7823 u105 105),(R u82 Z1347 82),(R u82 Z1347 82)⟩,Z2235,Z3517⟩,⟨⟨Z542,Z7323,Z542,Z542⟩,(R u32 Z1574 32),(R u112 Z2473 112),Z3861⟩,⟨⟨Z763,Z7569,Z763,Z763⟩,Z1830,Z2821,Z5798⟩,⟨⟨Z1105,(R (R Z7694 u89 89) u122 122),Z1105,Z1105⟩,Z1992,Z3248,Z6859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z6939 u105 105),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1164,(R (R Z7716 u89 89) u105 105),Z1164,Z1164⟩,Z2028,Z3326⟩,⟨⟨Z354,Z7189,Z354,Z354⟩,(R u32 Z1432 32),Z2304,Z3637⟩,⟨⟨Z600,(R Z7379 u105 105),Z600,Z600⟩,(R u96 Z1646 96),Z2628,Z4232⟩,⟨⟨(R u82 Z922 82),Z7597,(R u82 Z922 82),(R u82 Z922 82)⟩,Z1870,(R u57 (R u49 Z2895 49) 57),Z6614⟩⟩,⟨⟨⟨Z185,(R Z7002 u105 105),Z185,Z185⟩,⟨Z1192,(R Z7749 u105 105),Z1192,Z1192⟩,(R u57 Z2095 57),Z3385⟩,⟨⟨(R (R Z455 u89 89) u105 105),(R Z7240 u89 89),(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1485,(R Z2347 u105 105),Z3701⟩,⟨⟨Z663,(R Z7427 u105 105),Z663,Z663⟩,(R (R Z1733 u33 33) u50 50),(R u113 Z2714 113),Z4560⟩,⟨⟨Z995,Z7628,Z995,Z995⟩,Z1934,(R (R Z3046 u115 115) u121 121),Z6747⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z7061 u105 105),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1235 96),(R Z7798 u105 105),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R (R Z2187 u105 105) u122 122),Z3445⟩,⟨⟨(R Z510 u66 66),(R (R Z7275 u105 105) u122 122),(R Z510 u66 66),(R Z510 u66 66)⟩,(R u32 Z1535 32),(R u112 Z2428 112),Z3817⟩,⟨⟨Z719,Z7460,Z719,Z719⟩,(R (R Z1788 u33 33) u51 51),Z2775,Z4664⟩,⟨⟨Z1044,(R Z7664 u122 122),Z1044,Z1044⟩,Z1970,(R Z3153 u121 121),(R Z6830 u89 89)⟩⟩,⟨⟨⟨Z309,(R Z7122 u89 89),Z309,Z309⟩,⟨Z1362,(R (R Z7827 u105 105) u122 122),Z1362,Z1362⟩,(R Z2239 u105 105),Z3525⟩,⟨⟨Z554,(R Z7332 u89 89),Z554,Z554⟩,(R u96 Z1600 96),(R u112 Z2478 112),Z3875⟩,⟨⟨Z769,(R Z7575 u122 122),Z769,Z769⟩,Z1846,(R Z2835 u115 115),(R Z6074 u105 105)⟩,⟨⟨(R u82 Z1126 82),(R (R Z7698 u89 89) u105 105),(R u82 Z1126 82),(R u82 Z1126 82)⟩,Z2006,Z3256,(R Z6865 u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6894 u105 105),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1131,(R (R Z7705 u89 89) u105 105),Z1131,Z1131⟩,Z2016,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z323,(R Z7145 u105 105),Z323,Z323⟩,⟨Z1385,(R Z7832 u105 105),Z1385,Z1385⟩,(R u112 Z2273 112),Z3560⟩,⟨⟨(R Z563 u67 67),(R (R Z7346 u89 89) u105 105),(R Z563 u67 67),(R Z563 u67 67)⟩,(R u96 Z1605 96),(R u112 Z2487 112),Z4020⟩,⟨⟨Z774,(R Z7580 u89 89),Z774,Z774⟩,Z1852,Z2841,(R Z6266 u105 105)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z6975 u105 105),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1178,(R Z7723 u89 89),Z1178,Z1178⟩,(R u112 Z2061 112),Z3339⟩,⟨⟨Z382,(R Z7216 u89 89),Z382,Z382⟩,(R u96 Z1450 96),Z2315,Z3645⟩,⟨⟨Z616,Z7413,Z616,Z616⟩,(R u96 Z1653 96),(R (R Z2652 u50 50) u51 51),Z4392⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),(R Z7605 u105 105),(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,(R (R Z1897 u33 33) u53 53),(R u57 (R u49 Z2907 49) 57),(R Z6638 u105 105)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z7016 u105 105),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1197,(R Z7760 u122 122),Z1197,Z1197⟩,Z2146,Z3417⟩,⟨⟨(R Z484 u9 9),(R (R Z7245 u89 89) u122 122),(R Z484 u9 9),(R Z484 u9 9)⟩,Z1502,(R u112 Z2376 112),Z3759⟩,⟨⟨(R Z670 u69 69),(R Z7436 u89 89),(R Z670 u69 69),(R Z670 u69 69)⟩,(R Z1760 u66 66),(R u113 Z2725 113),Z4592⟩,⟨⟨(R u82 Z1017 82),(R (R Z7636 u89 89) u105 105),(R u82 Z1017 82),(R u82 Z1017 82)⟩,Z1954,Z3052,(R Z6772 u105 105)⟩⟩,⟨⟨⟨Z270,Z7097,Z270,Z270⟩,⟨(R u96 Z1244 96),(R Z7805 u122 122),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2205,Z3498⟩,⟨⟨Z519,(R Z7287 u122 122),Z519,Z519⟩,(R u96 Z1556 96),(R u112 Z2433 112),Z3825⟩,⟨⟨Z735,(R Z7470 u105 105),Z735,Z735⟩,(R (R Z1815 u67 67) u115 115),Z2786,Z5144⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R Z7672 u105 105),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,Z1975,Z3163,(R Z6835 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),(R Z6914 u122 122),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81)⟩,⟨(R u82 Z1139 82),(R (R Z7709 u89 89) u122 122),(R u82 Z1139 82),(R u82 Z1139 82)⟩,Z2020,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z336,(R Z7156 u105 105),Z336,Z336⟩,Z1406,(R u112 Z2280 112),Z3615⟩,⟨⟨Z573,(R (R Z7350 u89 89) u122 122),Z573,Z573⟩,Z1624,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),Z4092⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z7585 u89 89) u122 122),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z1857,Z2867,(R (R Z6506 u89 89) u105 105)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6986 u89 89),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1185,(R Z7729 u89 89),Z1185,Z1185⟩,(R u112 Z2070 112),Z3357⟩,⟨⟨Z392,Z7222,Z392,Z392⟩,(R u96 Z1457 96),Z2335,Z3661⟩,⟨⟨(R Z640 u9 9),Z7417,(R Z640 u9 9),(R Z640 u9 9)⟩,(R u113 (R u65 Z1701 65) 113),(R Z2675 u115 115),Z4484⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z7611,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,(R Z1919 u69 69),(R u57 (R u49 Z2913 49) 57),(R Z6646 u105 105)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z7021 u105 105),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1203 32),(R Z7777 u105 105),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2156,Z3428⟩,⟨⟨Z492,(R Z7254 u122 122),Z492,Z492⟩,Z1512,(R u112 Z2386 112),Z3793⟩,⟨⟨Z702,(R Z7440 u89 89),Z702,Z702⟩,Z1765,Z2749,Z4624⟩,⟨⟨Z1023,(R (R Z7640 u89 89) u122 122),Z1023,Z1023⟩,Z1959,(R Z3101 u122 122),(R Z6786 u105 105)⟩⟩,⟨⟨⟨Z293,Z7108,Z293,Z293⟩,⟨(R u57 Z1267 57),(R (R Z7820 u105 105) u122 122),(R u57 Z1267 57),(R u57 Z1267 57)⟩,Z2232,Z3506⟩,⟨⟨(R Z538 u9 9),(R Z7300 u105 105),(R Z538 u9 9),(R Z538 u9 9)⟩,(R u96 Z1560 96),(R u112 Z2437 112),Z3837⟩,⟨⟨Z748,(R Z7483 u122 122),Z748,Z748⟩,Z1822,(R (R Z2810 u51 51) u53 53),Z5563⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R Z7691 u89 89),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,Z1981,(R Z3210 u122 122),Z6842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6925 u105 105),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1149,(R (R Z7713 u89 89) u105 105),Z1149,Z1149⟩,Z2025,Z3321⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R Z7177 u89 89),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u32 Z1419 32),(R u112 Z2287 112),Z3632⟩,⟨⟨Z593,(R Z7370 u105 105),Z593,Z593⟩,(R u96 Z1643 96),(R u113 Z2554 113),Z4200⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7590 u105 105),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1867,Z2890,(R Z6601 u105 105)⟩⟩,⟨⟨⟨Z164,(R Z6991 u89 89),Z164,Z164⟩,⟨Z1189,(R Z7734 u105 105),Z1189,Z1189⟩,(R u112 Z2076 112),Z3378⟩,⟨⟨(R u65 Z434 65),(R Z7231 u105 105),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1477,(R Z2343 u105 105),Z3668⟩,⟨⟨Z651,(R Z7423 u89 89),Z651,Z651⟩,Z1725,(R u113 Z2708 113),Z4524⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R Z7615 u105 105) u122 122),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z1924,Z3006,(R Z6724 u105 105)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z7046 u105 105),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u32 Z1221 32),(R Z7794 u122 122),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R Z2184 u105 105),Z3436⟩,⟨⟨(R Z506 u66 66),(R Z7272 u105 105),(R Z506 u66 66),(R Z506 u66 66)⟩,(R u32 Z1520 32),(R u48 Z2406 48),Z3810⟩,⟨⟨Z714,(R Z7446 u105 105),Z714,Z714⟩,Z1783,(R Z2758 u53 53),Z4648⟩,⟨⟨(R u82 Z1030 82),Z7651,(R u82 Z1030 82),(R u82 Z1030 82)⟩,Z1967,Z3115,(R Z6818 u89 89)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z7119 u89 89),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u82 Z1350 82),(R (R Z7824 u105 105) u122 122),(R u82 Z1350 82),(R u82 Z1350 82)⟩,(R Z2236 u105 105),Z3519⟩,⟨⟨Z545,(R Z7325 u105 105),Z545,Z545⟩,(R u32 Z1575 32),(R u112 Z2474 112),Z3866⟩,⟨⟨Z764,Z7570,Z764,Z764⟩,Z1832,Z2823,(R Z5985 u89 89)⟩,⟨⟨(R Z1121 u18 18),(R Z7695 u89 89),(R Z1121 u18 18),(R Z1121 u18 18)⟩,Z1993,Z3250,Z6862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z6943 u122 122),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,(R (R Z7717 u89 89) u105 105),Z1167,Z1167⟩,Z2029,Z3327⟩,⟨⟨Z374,(R Z7191 u89 89),Z374,Z374⟩,(R u96 Z1440 96),Z2306,Z3639⟩,⟨⟨Z605,(R (R Z7380 u105 105) u122 122),Z605,Z605⟩,(R u96 Z1648 96),Z2645,Z4236⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),(R Z7598 u105 105),(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,Z1871,(R u57 (R u49 Z2898 49) 57),(R Z6629 u105 105)⟩⟩,⟨⟨⟨Z186,(R Z7006 u122 122),Z186,Z186⟩,⟨Z1193,(R Z7750 u105 105),Z1193,Z1193⟩,(R (R Z2105 u9 9) u33 33),Z3388⟩,⟨⟨Z459,(R (R Z7241 u89 89) u105 105),Z459,Z459⟩,Z1486,(R u48 Z2359 48),Z3703⟩,⟨⟨(R Z665 u69 69),Z7429,(R Z665 u69 69),(R Z665 u69 69)⟩,(R (R Z1735 u33 33) u50 50),(R u113 Z2718 113),Z4568⟩,⟨⟨Z997,Z7629,Z997,Z997⟩,Z1936,(R (R Z3047 u115 115) u121 121),(R Z6753 u89 89)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z7071 u89 89),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u96 Z1236 96),(R Z7799 u105 105),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2189,Z3446⟩,⟨⟨(R Z511 u66 66),(R Z7276 u105 105),(R Z511 u66 66),(R Z511 u66 66)⟩,(R u96 Z1546 96),(R u112 Z2429 112),Z3820⟩,⟨⟨Z720,(R Z7461 u105 105),Z720,Z720⟩,(R (R Z1789 u33 33) u51 51),Z2782,Z4676⟩,⟨⟨(R (R Z1065 u17 17) u53 53),(R Z7667 u105 105),(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,Z1971,(R Z3154 u121 121),(R Z6831 u89 89)⟩⟩,⟨⟨⟨Z310,(R Z7124 u89 89),Z310,Z310⟩,⟨Z1363,(R Z7828 u105 105),Z1363,Z1363⟩,(R Z2241 u105 105),Z3528⟩,⟨⟨Z557,(R Z7336 u105 105),Z557,Z557⟩,(R u96 Z1601 96),(R u112 Z2480 112),Z3876⟩,⟨⟨Z770,Z7576,Z770,Z770⟩,Z1847,(R Z2836 u115 115),(R Z6076 u105 105)⟩,⟨⟨(R u82 Z1127 82),(R Z7699 u89 89),(R u82 Z1127 82),(R u82 Z1127 82)⟩,Z2007,Z3260,(R (R Z6866 u105 105) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6906 u89 89),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u82 Z1133 82),(R Z7706 u89 89),(R u82 Z1133 82),(R u82 Z1133 82)⟩,Z2017,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z326,(R Z7152 u105 105),Z326,Z326⟩,⟨Z1395,(R Z7841 u122 122),Z1395,Z1395⟩,(R u112 Z2274 112),Z3572⟩,⟨⟨(R Z564 u67 67),(R Z7347 u89 89),(R Z564 u67 67),(R Z564 u67 67)⟩,(R u96 Z1606 96),(R u113 Z2507 113),Z4028⟩,⟨⟨Z775,(R (R Z7581 u89 89) u105 105),Z775,Z775⟩,Z1853,Z2853,(R Z6322 u105 105)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z6982 u89 89),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1180,(R (R Z7724 u89 89) u122 122),Z1180,Z1180⟩,(R u112 Z2064 112),Z3351⟩,⟨⟨Z383,Z7217,Z383,Z383⟩,(R u96 Z1451 96),Z2329,Z3647⟩,⟨⟨Z617,Z7414,Z617,Z617⟩,(R u96 Z1655 96),Z2672,Z4396⟩,⟨⟨Z936,Z7606,Z936,Z936⟩,Z1899,(R u57 (R u49 Z2908 49) 57),(R Z6639 u105 105)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z7018 u105 105),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1198,(R Z7767 u122 122),Z1198,Z1198⟩,Z2150,Z3420⟩,⟨⟨Z486,(R Z7247 u89 89),Z486,Z486⟩,Z1506,(R u112 Z2377 112),Z3760⟩,⟨⟨Z671,(R (R Z7437 u89 89) u105 105),Z671,Z671⟩,(R Z1761 u66 66),(R u113 Z2726 113),Z4596⟩,⟨⟨(R u82 Z1018 82),(R Z7637 u89 89),(R u82 Z1018 82),(R u82 Z1018 82)⟩,Z1955,Z3075,(R Z6776 u122 122)⟩⟩,⟨⟨⟨Z272,Z7099,Z272,Z272⟩,⟨(R u96 Z1245 96),(R Z7812 u122 122),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2209,Z3500⟩,⟨⟨(R Z533 u9 9),(R Z7291 u122 122),(R Z533 u9 9),(R Z533 u9 9)⟩,(R u96 Z1557 96),(R u112 Z2434 112),Z3827⟩,⟨⟨Z736,(R (R Z7471 u105 105) u122 122),Z736,Z736⟩,(R (R Z1817 u67 67) u115 115),Z2787,Z5150⟩,⟨⟨(R Z1090 u81 81),(R Z7688 u89 89),(R Z1090 u81 81),(R Z1090 u81 81)⟩,Z1976,Z3181,(R (R Z6836 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6916,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1140 82),(R Z7710 u89 89),(R u82 Z1140 82),(R u82 Z1140 82)⟩,Z2021,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z346,(R Z7157 u105 105),Z346,Z346⟩,(R Z1407 u89 89),(R u112 Z2281 112),Z3616⟩,⟨⟨Z574,(R Z7351 u89 89),Z574,Z574⟩,(R u32 Z1633 32),(R u113 Z2549 113),Z4096⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7587 u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1859,Z2873,(R (R Z6508 u89 89) u105 105)⟩⟩,⟨⟨⟨Z141,(R Z6987 u89 89),Z141,Z141⟩,⟨Z1186,(R (R Z7730 u89 89) u122 122),Z1186,Z1186⟩,(R u112 Z2071 112),Z3359⟩,⟨⟨Z403,Z7223,Z403,Z403⟩,(R u96 Z1458 96),Z2337,Z3663⟩,⟨⟨(R Z643 u9 9),Z7418,(R Z643 u9 9),(R Z643 u9 9)⟩,(R u113 (R u65 Z1704 65) 113),(R Z2676 u115 115),Z4488⟩,⟨⟨Z967,(R Z7612 u105 105),Z967,Z967⟩,(R Z1920 u69 69),(R u57 Z2916 57),(R Z6649 u105 105)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7024 u122 122),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u32 Z1206 32),(R Z7778 u105 105),(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2177,Z3432⟩,⟨⟨Z495,(R Z7262 u122 122),Z495,Z495⟩,(R Z1513 u89 89),(R u112 Z2387 112),Z3794⟩,⟨⟨Z705,(R (R Z7441 u89 89) u122 122),Z705,Z705⟩,Z1770,Z2750,Z4628⟩,⟨⟨(R u82 Z1027 82),(R Z7642 u89 89),(R u82 Z1027 82),(R u82 Z1027 82)⟩,Z1960,(R Z3104 u122 122),Z6787⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z7110,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1275 u9 9) u17 17),(R Z7821 u105 105),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,Z2233,Z3512⟩,⟨⟨Z539,(R Z7304 u122 122),Z539,Z539⟩,(R u96 Z1561 96),(R u48 Z2471 48),Z3854⟩,⟨⟨Z761,(R Z7567 u89 89),Z761,Z761⟩,Z1825,(R (R Z2813 u51 51) u53 53),Z5564⟩,⟨⟨Z1095,(R Z7692 u89 89),Z1095,Z1095⟩,Z1989,Z3211,(R Z6849 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6934,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1160,(R (R Z7714 u89 89) u105 105),Z1160,Z1160⟩,Z2026,Z3323⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z7181 u105 105),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u32 Z1425 32),Z2295,Z3633⟩,⟨⟨Z594,(R Z7374 u122 122),Z594,Z594⟩,(R u96 Z1644 96),(R u113 (R u82 Z2555 82) 113),Z4216⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z7593,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1868,Z2891,(R Z6602 u105 105)⟩⟩,⟨⟨⟨Z165,(R Z6994 u105 105),Z165,Z165⟩,⟨Z1190,Z7737,Z1190,Z1190⟩,(R u57 Z2086 57),Z3380⟩,⟨⟨(R u65 Z437 65),(R Z7238 u89 89),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1483,(R Z2344 u105 105),Z3670⟩,⟨⟨Z656,Z7424,Z656,Z656⟩,Z1727,(R u113 Z2712 113),Z4528⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z7616 u105 105),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,Z1930,Z3018,Z6725⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z7050 u122 122),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1229 96),(R Z7795 u122 122),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R (R Z2185 u105 105) u122 122),Z3437⟩,⟨⟨(R Z507 u66 66),(R Z7273 u105 105),(R Z507 u66 66),(R Z507 u66 66)⟩,(R u32 Z1522 32),(R u48 Z2408 48),Z3813⟩,⟨⟨Z715,Z7452,Z715,Z715⟩,(R (R Z1786 u33 33) u51 51),(R (R Z2759 u50 50) u53 53),Z4652⟩,⟨⟨(R u82 Z1031 82),Z7659,(R u82 Z1031 82),(R u82 Z1031 82)⟩,Z1968,Z3141,(R Z6822 u105 105)⟩⟩,⟨⟨⟨Z300,(R Z7120 u89 89),Z300,Z300⟩,⟨(R (R Z1356 u89 89) u122 122),(R Z7825 u105 105),(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,(R Z2237 u105 105),Z3521⟩,⟨⟨Z548,(R Z7329 u122 122),Z548,Z548⟩,(R u32 Z1577 32),(R u112 Z2476 112),Z3868⟩,⟨⟨Z765,(R Z7571 u105 105),Z765,Z765⟩,Z1834,Z2833,(R Z5987 u89 89)⟩,⟨⟨(R u82 Z1122 82),(R Z7696 u89 89),(R u82 Z1122 82),(R u82 Z1122 82)⟩,Z1996,Z3252,(R Z6863 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z6964 u105 105),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1173,(R Z7718 u89 89),Z1173,Z1173⟩,Z2030,Z3328⟩,⟨⟨Z377,(R Z7195 u105 105),Z377,Z377⟩,(R u96 Z1444 96),Z2312,Z3641⟩,⟨⟨Z606,(R Z7382 u105 105),Z606,Z606⟩,(R u96 Z1649 96),Z2647,Z4288⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z7600,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,(R (R Z1892 u33 33) u53 53),(R u57 (R u49 Z2901 49) 57),(R Z6630 u105 105)⟩⟩,⟨⟨⟨Z187,(R Z7009 u105 105),Z187,Z187⟩,⟨Z1194,(R (R Z7751 u105 105) u122 122),Z1194,Z1194⟩,Z2136,Z3392⟩,⟨⟨Z470,(R Z7242 u89 89),Z470,Z470⟩,Z1488,(R u48 Z2363 48),Z3706⟩,⟨⟨(R Z666 u69 69),(R Z7431 u122 122),(R Z666 u69 69),(R Z666 u69 69)⟩,(R (R Z1736 u33 33) u50 50),(R u113 Z2719 113),Z4572⟩,⟨⟨Z999,(R Z7633 u89 89),Z999,Z999⟩,Z1941,(R Z3048 u121 121),(R Z6757 u105 105)⟩⟩,⟨⟨⟨Z247,(R Z7075 u105 105),Z247,Z247⟩,⟨(R u96 Z1238 96),(R (R Z7800 u105 105) u122 122),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2191,Z3452⟩,⟨⟨Z512,(R Z7277 u105 105),Z512,Z512⟩,(R u96 Z1547 96),(R u112 Z2430 112),Z3821⟩,⟨⟨Z721,(R Z7465 u122 122),Z721,Z721⟩,(R (R Z1791 u33 33) u51 51),Z2783,Z4861⟩,⟨⟨(R (R Z1067 u17 17) u53 53),(R Z7668 u105 105),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,Z1972,(R Z3156 u121 121),(R (R Z6832 u89 89) u105 105)⟩⟩,⟨⟨⟨Z320,(R (R Z7125 u89 89) u122 122),Z320,Z320⟩,⟨Z1368,(R Z7829 u105 105),Z1368,Z1368⟩,Z2242,Z3536⟩,⟨⟨(R Z559 u67 67),(R Z7343 u89 89),(R Z559 u67 67),(R Z559 u67 67)⟩,(R u96 Z1602 96),(R u112 Z2481 112),Z3881⟩,⟨⟨Z771,Z7577,Z771,Z771⟩,Z1848,(R Z2838 u115 115),(R Z6142 u105 105)⟩,⟨⟨(R u82 Z1128 82),(R Z7701 u89 89),(R u82 Z1128 82),(R u82 Z1128 82)⟩,Z2010,Z3261,(R Z6867 u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z6909,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u82 Z1134 82),(R Z7707 u89 89),(R u82 Z1134 82),(R u82 Z1134 82)⟩,Z2018,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z334,(R Z7154 u105 105),Z334,Z334⟩,⟨Z1404,(R Z7850 u122 122),Z1404,Z1404⟩,(R u112 Z2275 112),Z3589⟩,⟨⟨Z565,(R Z7348 u89 89),Z565,Z565⟩,(R u96 Z1607 96),(R u113 Z2509 113),Z4032⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7582 u89 89),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1854,Z2865,(R Z6422 u105 105)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z6984 u89 89),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1181,(R Z7726 u89 89),Z1181,Z1181⟩,(R u112 Z2065 112),Z3352⟩,⟨⟨Z385,Z7218,Z385,Z385⟩,(R u96 Z1452 96),Z2330,Z3649⟩,⟨⟨Z618,Z7415,Z618,Z618⟩,(R u96 Z1658 96),Z2673,Z4400⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z7608,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,Z1911,(R u57 (R u49 Z2910 49) 57),(R (R Z6642 u105 105) u122 122)⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R Z7019 u105 105) u122 122),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1199,(R Z7769 u105 105),Z1199,Z1199⟩,Z2151,Z3424⟩,⟨⟨Z488,(R Z7250 u105 105),Z488,Z488⟩,Z1507,(R u112 Z2378 112),Z3763⟩,⟨⟨Z676,(R Z7438 u89 89),Z676,Z676⟩,(R Z1762 u66 66),Z2731,Z4600⟩,⟨⟨(R u82 Z1019 82),(R Z7638 u89 89),(R u82 Z1019 82),(R u82 Z1019 82)⟩,Z1956,Z3087,(R Z6782 u89 89)⟩⟩,⟨⟨⟨Z287,(R Z7100 u105 105),Z287,Z287⟩,⟨(R u96 Z1247 96),(R Z7816 u122 122),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2212,Z3501⟩,⟨⟨(R Z534 u9 9),Z7294,(R Z534 u9 9),(R Z534 u9 9)⟩,(R u96 Z1558 96),(R u112 Z2435 112),Z3829⟩,⟨⟨Z741,(R Z7473 u105 105),Z741,Z741⟩,Z1818,(R (R Z2808 u51 51) u53 53),Z5231⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z7689 u89 89),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,Z1977,Z3193,(R Z6838 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6921 u89 89),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1145,(R Z7711 u89 89),Z1145,Z1145⟩,Z2022,Z3317⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R Z7171 u122 122),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R Z1409 u89 89),(R u112 Z2285 112),Z3617⟩,⟨⟨Z590,(R Z7352 u89 89),Z590,Z590⟩,(R u32 Z1640 32),(R u113 Z2551 113),Z4100⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z7588,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1860,Z2887,(R (R Z6522 u89 89) u122 122)⟩⟩,⟨⟨⟨Z148,(R Z6988 u89 89),Z148,Z148⟩,⟨Z1187,(R (R Z7731 u89 89) u122 122),Z1187,Z1187⟩,(R u112 Z2073 112),Z3372⟩,⟨⟨Z404,(R Z7224 u122 122),Z404,Z404⟩,Z1466,Z2341,Z3665⟩,⟨⟨(R Z644 u9 9),(R Z7420 u122 122),(R Z644 u9 9),(R Z644 u9 9)⟩,Z1712,(R Z2677 u115 115),Z4492⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z7613 u105 105),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R Z1922 u69 69),Z2999,(R Z6650 u105 105)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z7031 u122 122),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1209 32),(R (R Z7779 u105 105) u122 122),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2180,Z3433⟩,⟨⟨Z498,(R Z7265 u105 105),Z498,Z498⟩,(R Z1514 u89 89),(R u112 Z2388 112),Z3799⟩,⟨⟨Z706,(R Z7442 u89 89),Z706,Z706⟩,Z1772,(R (R Z2755 u50 50) u53 53),Z4632⟩,⟨⟨(R u82 Z1028 82),(R Z7645 u105 105),(R u82 Z1028 82),(R u82 Z1028 82)⟩,Z1963,Z3105,(R Z6807 u89 89)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z7111 u105 105),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1307,(R Z7822 u105 105),Z1307,Z1307⟩,Z2234,Z3514⟩,⟨⟨Z541,(R Z7321 u89 89),Z541,Z541⟩,Z1572,(R u112 Z2472 112),Z3860⟩,⟨⟨Z762,Z7568,Z762,Z762⟩,Z1828,Z2816,Z5770⟩,⟨⟨Z1104,(R Z7693 u89 89),Z1104,Z1104⟩,Z1990,Z3234,(R Z6856 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z6935 u89 89),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1161,(R (R (R Z7715 u89 89) u105 105) u122 122),Z1161,Z1161⟩,Z2027,Z3325⟩,⟨⟨Z353,(R Z7185 u122 122),Z353,Z353⟩,(R u32 Z1430 32),Z2300,Z3635⟩,⟨⟨Z595,(R Z7377 u105 105),Z595,Z595⟩,(R u96 Z1645 96),(R u113 (R u82 Z2558 82) 113),Z4224⟩,⟨⟨(R u82 Z920 82),(R Z7594 u122 122),(R u82 Z920 82),(R u82 Z920 82)⟩,Z1869,Z2892,(R Z6603 u105 105)⟩⟩,⟨⟨⟨Z184,(R Z6998 u122 122),Z184,Z184⟩,⟨Z1191,Z7740,Z1191,Z1191⟩,(R u57 Z2089 57),Z3384⟩,⟨⟨(R u65 Z443 65),(R Z7239 u89 89),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1484,(R Z2346 u105 105),Z3699⟩,⟨⟨Z657,Z7425,Z657,Z657⟩,Z1730,(R u113 Z2713 113),Z4536⟩,⟨⟨Z989,(R Z7617 u105 105),Z989,Z989⟩,Z1931,Z3044,(R Z6737 u89 89)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z7057 u89 89),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u96 Z1232 96),(R Z7797 u105 105),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R (R Z2186 u105 105) u122 122),Z3443⟩,⟨⟨(R Z509 u66 66),(R Z7274 u105 105),(R Z509 u66 66),(R Z509 u66 66)⟩,(R u32 Z1534 32),(R u48 Z2411 48),Z3816⟩,⟨⟨Z718,Z7455,Z718,Z718⟩,(R Z1787 u33 33),Z2774,Z4656⟩,⟨⟨Z1042,(R Z7660 u105 105),Z1042,Z1042⟩,Z1969,(R Z3152 u121 121),(R Z6829 u89 89)⟩⟩,⟨⟨⟨Z308,(R (R Z7121 u89 89) u105 105),Z308,Z308⟩,⟨Z1360,(R Z7826 u105 105),Z1360,Z1360⟩,(R Z2238 u105 105),Z3524⟩,⟨⟨Z551,Z7330,Z551,Z551⟩,(R u96 Z1599 96),(R u112 Z2477 112),Z3874⟩,⟨⟨Z767,Z7572,Z767,Z767⟩,Z1845,(R Z2834 u115 115),(R Z6002 u105 105)⟩,⟨⟨Z1124,(R Z7697 u89 89),Z1124,Z1124⟩,Z2004,Z3255,(R Z6864 u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z6971 u89 89),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1175,(R Z7719 u89 89),Z1175,Z1175⟩,(R u48 Z2045 48),Z3333⟩,⟨⟨Z379,(R Z7199 u122 122),Z379,Z379⟩,(R u96 Z1445 96),Z2313,Z3642⟩,⟨⟨Z612,Z7411,Z612,Z612⟩,(R u96 Z1650 96),(R (R Z2650 u50 50) u51 51),Z4344⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z7601,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,(R (R Z1894 u33 33) u53 53),(R u57 (R u49 Z2902 49) 57),(R Z6631 u105 105)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z7010,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1195,(R Z7752 u105 105),Z1195,Z1195⟩,Z2144,Z3394⟩,⟨⟨(R Z481 u9 9),(R Z7243 u89 89),(R Z481 u9 9),(R Z481 u9 9)⟩,Z1500,(R u48 Z2364 48),Z3719⟩,⟨⟨(R Z668 u69 69),(R Z7434 u89 89),(R Z668 u69 69),(R Z668 u69 69)⟩,(R (R Z1737 u33 33) u50 50),(R u113 Z2720 113),Z4576⟩,⟨⟨(R Z1010 u18 18),(R Z7634 u89 89),(R Z1010 u18 18),(R Z1010 u18 18)⟩,Z1943,(R (R Z3049 u115 115) u121 121),(R Z6761 u122 122)⟩⟩,⟨⟨⟨Z249,(R Z7079 u122 122),Z249,Z249⟩,⟨(R u96 Z1241 96),(R Z7801 u105 105),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2203,Z3464⟩,⟨⟨Z517,(R Z7280 u122 122),Z517,Z517⟩,(R u96 Z1548 96),(R u112 Z2431 112),Z3823⟩,⟨⟨Z723,(R Z7468 u105 105),Z723,Z723⟩,Z1796,Z2784,Z5025⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R Z7669 u105 105),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,Z1973,(R Z3157 u121 121),(R Z6833 u89 89)⟩⟩,⟨⟨⟨Z321,(R Z7127 u89 89),Z321,Z321⟩,⟨Z1374,(R (R Z7830 u105 105) u122 122),Z1374,Z1374⟩,(R u48 Z2261 48),Z3555⟩,⟨⟨(R Z560 u67 67),(R Z7344 u89 89),(R Z560 u67 67),(R Z560 u67 67)⟩,(R u96 Z1603 96),(R u112 Z2483 112),Z3886⟩,⟨⟨Z772,(R Z7578 u89 89),Z772,Z772⟩,Z1850,(R Z2839 u115 115),(R Z6206 u105 105)⟩,⟨⟨Z1129,(R (R Z7702 u89 89) u122 122),Z1129,Z1129⟩,Z2014,(R u48 (R u32 Z3274 32) 48),(R Z6868 u105 105)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22407 ok22407)
