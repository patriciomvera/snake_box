import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s40130 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375377) (lf 82472499068936) (lf 57349)) (node (lf 8117414157133615890572) (lf 837765197866582032) (lf 1126008766681628722) (lf 8117414157133615890572)) (node (lf 113812943986823) (lf 927843788423544862) (lf 113812943986823) (lf 113812943986823)) (node (lf 6375989279) (lf 9298239993616737894484) (lf 6375989279) (lf 6375989279))) (node (node (lf 900812294652502150) (lf 3522881) (lf 115458116829196) (lf 900812294652502150)) (node (lf 163830319906826) (lf 7600815246673852039192) (lf 163830319906826) (lf 163830319906826)) (node (lf 61028197556239) (lf 9371873823335123632168) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104396091565) (lf 1107974028549603342) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 113811198697611) (lf 3391869) (lf 1071986463216615438) (lf 113811198697611)) (node (lf 1387141674337476628) (lf 7896161310237346398232) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 48933972369429) (lf 7822239241346715402292) (lf 48933972369429) (lf 48933972369429)) (node (lf 1135041812513849524) (lf 891803996489564198) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 47830836387863) (lf 927851487487967304) (lf 1062960572800778262) (lf 47830836387863)) (node (lf 16980091067) (lf 954865386053599260) (lf 16980091067) (lf 16980091067)) (node (lf 14564384969) (lf 954876383183142990) (lf 14564384969) (lf 14564384969)) (node (lf 139105067245757) (lf 141303083483206) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1006706695) (lf 3424537) (lf 1071931485487251464) (lf 1006706695)) (node (lf 999887088878010510) (lf 7600959357463881646096) (lf 130855440597066) (lf 999887088878010510)) (node (lf 972891882211819656) (lf 9371846796239801221150) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 106390194915959185433296928) (lf 9127075848) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 111060205011083) (lf 3539279) (lf 7748299121773691174926) (lf 111060205011083)) (node (lf 3288719399) (lf 7822203197156533583896) (lf 3288719399) (lf 3288719399)) (node (lf 131405532717199) (lf 8855220876281263800364) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735783) (lf 747686058896179222) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 82209907429036952849072136) (lf 107214867136528) (lf 945837291111596052) (lf 82209907429036952849072136)) (node (lf 65424633159703) (lf 6346391615862070296604) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269854716052) (lf 9371864822732938641460) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 136905775308983) (lf 1056818) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118209782210711) (lf 1144030866671910996) (lf 13288128538) (lf 118209782210711)) (node (lf 12819325087) (lf 7896134290838605381660) (lf 12819325087) (lf 12819325087)) (node (lf 67626072694859) (lf 1135026965348057178) (lf 67626072694859) (lf 67626072694859)) (node (lf 140204578889951) (lf 134153975898186) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 13355835527) (lf 3522847) (lf 78074720927756) (lf 13355835527)) (node (lf 1409192) (lf 6715317487938654404632) (lf 16510779510) (lf 1409192)) (node (lf 129206509461643) (lf 9150368779262130241576) (lf 129206509461643) (lf 129206509461643)) (node (lf 1925351) (lf 141296639623180) (lf 1925351) (lf 1925351))) (node (node (lf 86321394720907) (lf 3375457) (lf 945833992576516110) (lf 86321394720907)) (node (lf 1071961176731410598) (lf 7527091320773662916632) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436448841) (lf 900822191733014574) (lf 5436448841) (lf 5436448841)) (node (lf 9372026984762365821102) (lf 141303619960854) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1220629) (lf 900827138327379996) (lf 82466727739414) (lf 1220629)) (node (lf 3825655833) (lf 7379454319987958022172) (lf 3825655833) (lf 3825655833)) (node (lf 119311441748167) (lf 927843790034157622) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905641107641) (lf 141304022384690) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 119307280507017) (lf 5829873768000938803216) (lf 111061815083046) (lf 119307280507017)) (node (lf 1056825) (lf 6641584558137745408030) (lf 1056825) (lf 1056825)) (node (lf 1126020867820241098) (lf 9150539933640156676168) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 2105597) (lf 141303754883190) (lf 2105597) (lf 2105597)))) (node (node (node (lf 79790579942186610048679940) (lf 3359023) (lf 7748308127873434304524) (lf 79790579942186610048679940)) (node (lf 100617059360903) (lf 7379409281792660979736) (lf 100617059360903) (lf 100617059360903)) (node (lf 121509793849485) (lf 1144016571208810536) (lf 121509793849485) (lf 121509793849485)) (node (lf 925737) (lf 88520215904270) (lf 925737) (lf 925737))) (node (node (lf 43433863553039) (lf 3277175) (lf 115458251046926) (lf 43433863553039)) (node (lf 11879702673) (lf 7822320290746845429784) (lf 11879702673) (lf 11879702673)) (node (lf 50033618231379) (lf 9371846805035894243374) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846348531) (lf 15839010842) (lf 16846348531) (lf 16846348531))) (node (node (lf 117108257235091) (lf 900827139535339566) (lf 134150485327894) (lf 117108257235091)) (node (lf 12752224443) (lf 6715425576528734748700) (lf 12752224443) (lf 12752224443)) (node (lf 8191327264458147414166) (lf 9371900852629469298742) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204578791643) (lf 15973228654) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 51129237069845) (lf 7379409277394614468624) (lf 9224317884044176670758) (lf 51129237069845)) (node (lf 1450145) (lf 8855220868584682405918) (lf 1450145) (lf 1450145)) (node (lf 14832853149) (lf 7896161339924160348238) (lf 14832853149) (lf 14832853149)) (node (lf 3449251) (lf 639585915622244360) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138823) (lf 3490065) (lf 9127018504) (lf 1138823)) (node (lf 52228882915351) (lf 7822203192758487072784) (lf 135255768875058) (lf 52228882915351)) (node (lf 8486466157489772093634) (lf 1080966175754420254) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 17114587355) (lf 9372081014206750490710) (lf 17114587355) (lf 17114587355))) (node (node (lf 1812045835) (lf 3260743) (lf 135249326424076) (lf 1812045835)) (node (lf 19998818314) (lf 8855193843688383250456) (lf 19998818314) (lf 19998818314)) (node (lf 100949364644900102929432590) (lf 9298113868637915480104) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135039063399415980) (lf 725162013311025172) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 7600842263877932630150) (lf 3506557) (lf 82473304375316) (lf 7600842263877932630150)) (node (lf 16443220149) (lf 9371900836136794882072) (lf 16443220149) (lf 16443220149)) (node (lf 12544200349672429731860) (lf 981886985428484148) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 69827109511223) (lf 1157536166049300518) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 47832447049751) (lf 1144024269602144328) (lf 1108019658819026966) (lf 47832447049751)) (node (lf 12684992669) (lf 1116994972639232028) (lf 12684992669) (lf 12684992669)) (node (lf 16711885013) (lf 1135020368278290510) (lf 16711885013) (lf 16711885013)) (node (lf 139104664527037) (lf 141303620354118) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1543626759) (lf 3244315) (lf 15838806024) (lf 1543626759)) (node (lf 1318945) (lf 7600977371862391160848) (lf 15839412306) (lf 1318945)) (node (lf 118761216090248) (lf 7822347315643144585246) (lf 118761216090248) (lf 118761216090248)) (node (lf 2105567) (lf 891801246032773128) (lf 2105567) (lf 2105567))) (node (node (lf 42332338626565) (lf 3277139) (lf 675618012786769934) (lf 42332338626565)) (node (lf 4228243471) (lf 9297942723055982067736) (lf 4228243471) (lf 4228243471)) (node (lf 131406606491791) (lf 1135009372222488620) (lf 131406606491791) (lf 131406606491791)) (node (lf 140203907735727) (lf 10805755926) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 97316511015049) (lf 981891930814890000) (lf 15838904340) (lf 97316511015049)) (node (lf 105015642742935) (lf 7379409283991684235292) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 9150539922645040398388) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310323383) (lf 141300532297778) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7896026202252887867526) (lf 1144034165206794330) (lf 15972810778) (lf 7896026202252887867526)) (node (lf 17114325175) (lf 7896161312436369653788) (lf 17114325175) (lf 17114325175)) (node (lf 104576584825608357357961290) (lf 1144046259230720112) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204310388959) (lf 1157562556744679498) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 7305658333200028598407) (lf 3260711) (lf 9076437672385918910476) (lf 7305658333200028598407)) (node (lf 30239724216359) (lf 7600761203478323494936) (lf 1099009164250562630) (lf 30239724216359)) (node (lf 8634058123378647646346) (lf 7379517376979811090472) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925315) (lf 9396297740) (lf 1925315) (lf 1925315))) (node (node (lf 112710479093899) (lf 3490145) (lf 91268994875406) (lf 112710479093899)) (node (lf 1071961176664227982) (lf 8043600154838469885976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14027448525) (lf 981886985025830958) (lf 14027448525) (lf 14027448525)) (node (lf 7583965233) (lf 91270269943834) (lf 7583965233) (lf 7583965233))) (node (node (lf 29138736029701) (lf 1144021518205829148) (lf 1107967979624284182) (lf 29138736029701)) (node (lf 3825541145) (lf 9297915703657241051164) (lf 3825541145) (lf 3825541145)) (node (lf 119311441649815) (lf 1080966177365033014) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410180837560) (lf 17248600134) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 7969822190145161576596) (lf 837755302261784592) (lf 16375922726) (lf 7969822190145161576596)) (node (lf 1564861) (lf 7527028273677414498334) (lf 1564861) (lf 1564861)) (node (lf 6241869901) (lf 9298239987019668127816) (lf 6241869901) (lf 6241869901)) (node (lf 3195139) (lf 1108016361022341230) (lf 3195139) (lf 3195139)))) (node (node (node (lf 84122371432583) (lf 3227955) (lf 9395453964) (lf 84122371432583)) (node (lf 1035923583082487942) (lf 7895918115857467949080) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1062970472298815690) (lf 7896107275837910876200) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 8121098281) (lf 891790796242821134) (lf 8121098281) (lf 8121098281))) (node (node (lf 81605370651179753903570950) (lf 3408249) (lf 135249460641806) (lf 81605370651179753903570950)) (node (lf 16174686381) (lf 9298059816646293913624) (lf 16174686381) (lf 16174686381)) (node (lf 120410953392339) (lf 9150512897748741242926) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028083) (lf 17248976922) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 99516339658901) (lf 981891932828155950) (lf 115458787917846) (lf 99516339658901)) (node (lf 16778756283) (lf 7822230220953321111580) (lf 16778756283) (lf 16778756283)) (node (lf 9076798001593970114710) (lf 9150666024534118629430) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372081034555501134010) (lf 1999009) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 85835946946058649289785356) (lf 9297870661063897497616) (lf 13556596786) (lf 85835946946058649289785356)) (node (lf 1630403) (lf 7896017198347805163550) (lf 1630403) (lf 1630403)) (node (lf 16980353229) (lf 8855401038958056620110) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 7305550239107557474312) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597579) (lf 3293461) (lf 1125974681820807176) (lf 1597579)) (node (lf 34636696838159) (lf 7379508356586416799760) (lf 115462009143366) (lf 34636696838159)) (node (lf 8486466157489704943750) (lf 7527172388865490616350) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 14967038111) (lf 137449759055994) (lf 14967038111) (lf 14967038111))) (node (node (lf 122891) (lf 3244363) (lf 1098993767195230220) (lf 122891)) (node (lf 1351112876781576204) (lf 7379472332187444281368) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 131405666967751) (lf 9150548923247225389096) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 10805739540) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 3408255) (lf 8781325800401094754324) (lf 1187857)) (node (lf 31339772698647) (lf 9298122867041077215256) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307530389) (lf 8043681235024925491252) (lf 119311307530389) (lf 119311307530389)) (node (lf 1684412239320891446) (lf 1157555957258895398) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10256777044239291965446) (lf 1144026468625399884) (lf 945847186716147738) (lf 10256777044239291965446)) (node (lf 4228309039) (lf 7822320292945868685340) (lf 4228309039) (lf 4228309039)) (node (lf 16711884953) (lf 1135023666813173844) (lf 16711884953) (lf 16711884953)) (node (lf 9445872510601273245884) (lf 1157562556476244038) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4764917767) (lf 3375389) (lf 137448081276936) (lf 4764917767)) (node (lf 270353) (lf 8855391997673941401616) (lf 137453047332946) (lf 270353)) (node (lf 1486237360156401674) (lf 9298113863140357341214) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 2105565) (lf 1157555955245629448) (lf 2105565) (lf 2105565))) (node (node (lf 24740957888517) (lf 3391829) (lf 7748308128972945932302) (lf 24740957888517)) (node (lf 97318524477583) (lf 7600869289869380583448) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125297806) (lf 9298122878036193493036) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131407411798191) (lf 909815645481811990) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 7674566190327676371080) (lf 878294296514854936) (lf 137448886583316) (lf 7674566190327676371080)) (node (lf 855785096552431766) (lf 7895918118056491204636) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 65426781003847) (lf 9298122882434240004148) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372063017957968363702) (lf 141301337702450) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 13745439023113) (lf 6420151563962208682000) (lf 129756465610778) (lf 13745439023113)) (node (lf 9371806279240076607646) (lf 9371900838335818137628) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 122610245066955) (lf 9371864833728054919240) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445881521099197104318) (lf 134154512769106) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 22541129293829) (lf 3244331) (lf 81373255860236) (lf 22541129293829)) (node (lf 1324087979945549830) (lf 9297861658262689251352) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 51132458688525) (lf 8855256902879259574312) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911047) (lf 1071945231396356108) (lf 16040911047) (lf 16040911047))) (node (node (lf 774704907479523466) (lf 3244399) (lf 9529868302) (lf 774704907479523466)) (node (lf 3288719377) (lf 900822190256619544) (lf 3288719377) (lf 3288719377)) (node (lf 14027432137) (lf 1144016571611463726) (lf 14027432137) (lf 14027432137)) (node (lf 132507191877809) (lf 2105370) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 46732801187861) (lf 900827138461597726) (lf 7748380190965030502422) (lf 46732801187861)) (node (lf 12416639129) (lf 9371720694350722990108) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164807) (lf 8855337975369133785142) (lf 135804116164807) (lf 135804116164807)) (node (lf 207816154374234) (lf 14093533217) (lf 207816154374234) (lf 207816154374234))) (node (node (lf 50029859659787) (lf 7895909104260166680592) (lf 7748524314949199642662) (lf 50029859659787)) (node (lf 2105535) (lf 9297915704756752678942) (lf 2105535) (lf 2105535)) (node (lf 8389369941) (lf 8043735291414593568844) (lf 8389369941) (lf 8389369941)) (node (lf 3260675) (lf 141304023384186) (lf 3260675) (lf 3260675)))) (node (node (node (lf 110512261111943) (lf 3391797) (lf 747674507313201164) (lf 110512261111943)) (node (lf 2751782921) (lf 9297870665461944008728) (lf 2751782921) (lf 2751782921)) (node (lf 1062970472097464460) (lf 9298059825442386935848) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16846266603) (lf 909815644944941070) (lf 16846266603) (lf 16846266603))) (node (node (lf 96216999387275) (lf 3539321) (lf 9076689875064563744782) (lf 96216999387275)) (node (lf 168228903354419) (lf 9298077831044803428376) (lf 168228903354419) (lf 168228903354419)) (node (lf 133605361377491) (lf 9371909855430677545006) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576181) (lf 141304022384666) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 810733705035423890) (lf 1144021519816441908) (lf 135249997512726) (lf 810733705035423890)) (node (lf 4094074909) (lf 837769596718465052) (lf 4094074909) (lf 4094074909)) (node (lf 8120901719) (lf 963880283903017032) (lf 8120901719) (lf 8120901719)) (node (lf 9372076526007534436538) (lf 17248993398) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 85837127663781805736230924) (lf 7379454313390888255504) (lf 1998898) (lf 85837127663781805736230924)) (node (lf 47834058006599) (lf 7379517371482252951582) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376087639) (lf 9298239990318203011150) (lf 6376087639) (lf 6376087639)) (node (lf 3326217) (lf 9076437670186895654920) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1409359877) (lf 3293463) (lf 8781397851398063046664) (lf 1409359877)) (node (lf 122606218043535) (lf 7822239221555506102288) (lf 135253218738246) (lf 122606218043535)) (node (lf 4899528713) (lf 8043681222930297585694) (lf 4899528713) (lf 4899528713)) (node (lf 778321) (lf 725162012505718792) (lf 778321) (lf 778321))) (node (node (lf 614411) (lf 3391821) (lf 666610813532012558) (lf 614411)) (node (lf 15906349229) (lf 837765198403452952) (lf 15906349229) (lf 15906349229)) (node (lf 131405532717255) (lf 9372080988917983051816) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826438094895) (lf 909815645347594260) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 26939175837705) (lf 3539327) (lf 91269397528596) (lf 26939175837705)) (node (lf 65424633258023) (lf 9298239960631389061144) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771093) (lf 7822338320538517733428) (lf 134704738771093) (lf 134704738771093)) (node (lf 140204444672231) (lf 1125991177113255974) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 118208171548823) (lf 1144027568137027662) (lf 111055640870938) (lf 118208171548823)) (node (lf 8523341871) (lf 7822338307344378200092) (lf 8523341871) (lf 8523341871)) (node (lf 51133398212635) (lf 1135024766324801622) (lf 51133398212635) (lf 51133398212635)) (node (lf 115457138711704186634616894) (lf 1071967769371164705) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11208302727) (lf 3490077) (lf 1062964969907830792) (lf 11208302727)) (node (lf 1319057) (lf 9298239956233342550032) (lf 16779149434) (lf 1319057)) (node (lf 120410282221707) (lf 7527055300772736909352) (lf 120410282221707) (lf 120410282221707)) (node (lf 1777825) (lf 666609719321985036) (lf 1777825) (lf 1777825))) (node (node (lf 80999653353768227677749252) (lf 3359063) (lf 78068681228302) (lf 80999653353768227677749252)) (node (lf 131404458746023) (lf 9297969744653746339864) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436465229) (lf 7896026214343152943150) (lf 5436465229) (lf 5436465229)) (node (lf 140203773255855) (lf 129753177833494) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10134659219) (lf 963877532842246168) (lf 9224281845351552991252) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 9297870667660967264284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65427317907479) (lf 9150666023434607001652) (lf 65427317907479) (lf 65427317907479)) (node (lf 9372058511608756486326) (lf 17248976946) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 84122774184073) (lf 7600743184681767469072) (lf 137454792163354) (lf 84122774184073)) (node (lf 499745) (lf 9371909845535072895004) (lf 499745) (lf 499745)) (node (lf 9224371956933029675210) (lf 9150512912042392404040) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056893) (lf 1157562557281550418) (lf 1056893) (lf 1056893)))) (node (node (node (lf 22541666230281) (lf 3391789) (lf 6124994649384040972300) (lf 22541666230281)) (node (lf 127005338443943) (lf 6420178589958019465240) (lf 127005338443943) (lf 127005338443943)) (node (lf 1495245659191222284) (lf 927843789094633512) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 15503777959) (lf 88520215707662) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828892453732493) (lf 3457393) (lf 1107963581577969678) (lf 918828892453732493)) (node (lf 7583703081) (lf 963872585039921176) (lf 7583703081) (lf 7583703081)) (node (lf 14027399313) (lf 7896107279136445759534) (lf 14027399313) (lf 14027399313)) (node (lf 1153054011597390000) (lf 111061479538714) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10182981059645284720644) (lf 981891931754414110) (lf 10066739222) (lf 10182981059645284720644)) (node (lf 16711622837) (lf 7895990175650529263644) (lf 16711622837) (lf 16711622837)) (node (lf 122609976533143) (lf 7896134305132256542774) (lf 122609976533143) (lf 122609976533143)) (node (lf 139105067163867) (lf 1933345) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 1270064574955216906) (lf 6346391609265000529936) (lf 8781559997477323096102) (lf 1270064574955216906)) (node (lf 2105533) (lf 7379481342685233922078) (lf 2105533) (lf 2105533)) (node (lf 8389369885) (lf 9298140910026889052236) (lf 8389369885) (lf 8389369885)) (node (lf 3326211) (lf 630578717978099720) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110512261243017) (lf 3375425) (lf 1071933684510507020) (lf 110512261243017)) (node (lf 97318121824393) (lf 6715371531134182948888) (lf 97318121824393) (lf 97318121824393)) (node (lf 61028331806795) (lf 7896134297435675148328) (lf 61028331806795) (lf 61028331806795)) (node (lf 16846250187) (lf 141303083024398) (lf 16846250187) (lf 16846250187))) (node (node (lf 96217938927759) (lf 3277179) (lf 1062964970310483982) (lf 96217938927759)) (node (lf 1482805) (lf 8855364980474223640600) (lf 1482805) (lf 1482805)) (node (lf 8929188018558074372242) (lf 9298239972726016966702) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664330421) (lf 11141390374) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 954862087519273109) (lf 1135014320695902262) (lf 1062958373777489942) (lf 954862087519273109)) (node (lf 8389107741) (lf 9297978754052024352796) (lf 8389107741) (lf 8389107741)) (node (lf 5973385241) (lf 1135017069743407176) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025499227422780) (lf 909835987185123398) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 846764701413179532) (lf 6420241635954756255760) (lf 129755660206130) (lf 846764701413179532)) (node (lf 1468220762355195910) (lf 7896026205547059920926) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 6376054863) (lf 9371909876321398472788) (lf 6376054863) (lf 6376054863)) (node (lf 3244303) (lf 81372987424776) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 90117) (lf 3408145) (lf 7305586267904576503816) (lf 90117)) (node (lf 1302559) (lf 7379481334988652527632) (lf 129755928674354) (lf 1302559)) (node (lf 127008023060679) (lf 954865386187816990) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523603999) (lf 9372081013107238862932) (lf 8523603999) (lf 8523603999))) (node (node (lf 900812294652559497) (lf 3547567) (lf 15838838796) (lf 900812294652559497)) (node (lf 19998818348) (lf 7822176175558769311768) (lf 19998818348) (lf 19998818348)) (node (lf 61028197523471) (lf 7896161319033439420456) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057627309) (lf 1157560353694859278) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113811198828687) (lf 3416479) (lf 1108015260235644942) (lf 113811198828687)) (node (lf 12416622741) (lf 8043735262827291246616) (lf 12416622741) (lf 12416622741)) (node (lf 51132995624981) (lf 7896026217641687826484) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982617780) (lf 1157533967026012198) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 47832447000599) (lf 954873085252239432) (lf 8781559988681230073878) (lf 47832447000599)) (node (lf 12685058221) (lf 963872585308356636) (lf 12685058221) (lf 12685058221)) (node (lf 16711885015) (lf 981897980947415118) (lf 16711885015) (lf 16711885015)) (node (lf 139105067180253) (lf 1071965570347876385) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1543577607) (lf 3490073) (lf 108860778528776) (lf 1543577607)) (node (lf 999903581619609750) (lf 7822320286348798918672) (lf 16376217674) (lf 999903581619609750)) (node (lf 114362699792520) (lf 7600977379558972555294) (lf 114362699792520) (lf 114362699792520)) (node (lf 1827037) (lf 10805641224) (lf 1827037) (lf 1827037))) (node (node (lf 1155085) (lf 3162451) (lf 9076464695083194810382) (lf 1155085)) (node (lf 4228243495) (lf 7895990173451506008088) (lf 4228243495) (lf 4228243495)) (node (lf 131406606491847) (lf 9371729710346070769708) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507192058063) (lf 1157516373765963798) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 82209907429036952849055752) (lf 900827137522073616) (lf 108861583835156) (lf 82209907429036952849055752)) (node (lf 93696104730989123407757334) (lf 6420178592157042720796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 7822347327737772490804) (lf 1761367) (lf 1761367)) (node (lf 140204310421687) (lf 2105394) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 6715326495144419672198) (lf 981902379597906006) (lf 13556596762) (lf 6715326495144419672198)) (node (lf 17114325179) (lf 8855364982673246896156) (lf 17114325179) (lf 17114325179)) (node (lf 50033349713947) (lf 1144034164602814554) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204578889919) (lf 141303620386890) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 11208417415) (lf 3162407) (lf 7305550241306580729868) (lf 11208417415)) (node (lf 1474728) (lf 837755302798655512) (lf 16779214970) (lf 1474728)) (node (lf 8634058124478226456770) (lf 9297942731852075089960) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990887) (lf 747686058225090572) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743115) (lf 3408225) (lf 1071934784021938190) (lf 95117487743115)) (node (lf 1071953480082833550) (lf 7600878297068635340824) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436448785) (lf 927843789497286702) (lf 5436448785) (lf 5436448785)) (node (lf 9372026984762097385646) (lf 1107974029086474262) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 15944596496389) (lf 918841536836894748) (lf 10066542614) (lf 15944596496389)) (node (lf 8120639543) (lf 7600815248872875294748) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415315) (lf 954865387798429750) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153058410315284664) (lf 13288128545) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715094446217) (lf 6198808649475800924176) (lf 115459861659686) (lf 101715094446217)) (node (lf 401441) (lf 6715371534432717832222) (lf 401441) (lf 401441)) (node (lf 1126021967331868874) (lf 9298113886230101524552) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2105593) (lf 137454792482938) (lf 2105593) (lf 2105593)))) (node (node (node (lf 79791760533807327459983364) (lf 3506479) (lf 8781325796003048243212) (lf 79791760533807327459983364)) (node (lf 127005875364007) (lf 7526983234382605828120) (lf 127005875364007) (lf 127005875364007)) (node (lf 130305886871693) (lf 7527172394363048755240) (lf 130305886871693) (lf 130305886871693)) (node (lf 991305) (lf 141296774037518) (lf 991305) (lf 991305))) (node (node (lf 43432789794827) (lf 3309943) (lf 15838855182) (lf 43432789794827)) (node (lf 16174686383) (lf 7896107267041817853976) (lf 16174686383) (lf 16174686383)) (node (lf 185823237144659) (lf 7822347324439237607470) (lf 185823237144659) (lf 185823237144659)) (node (lf 16577880275) (lf 17248911386) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626131) (lf 927848737299611694) (lf 1107967979624480790) (lf 99516339626131)) (node (lf 137451705696443) (lf 837768497206820892) (lf 137451705696443) (lf 137451705696443)) (node (lf 9076798002144061571222) (lf 8855401025763917086774) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140204578791611) (lf 15972966510) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 33537051025421) (lf 7526983229984559317008) (lf 9076870032243798425638) (lf 33537051025421)) (node (lf 2105521) (lf 6715425577628246376478) (lf 2105521) (lf 2105521)) (node (lf 14832804045) (lf 8855392031758801862734) (lf 14832804045) (lf 14832804045)) (node (lf 3482023) (lf 6124958618387998687240) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3522833) (lf 129751499096072) (lf 1204359)) (node (lf 34636696870927) (lf 7895990169053459496976) (lf 1108016358136594482) (lf 34636696870927)) (node (lf 7896134315035445444742) (lf 1116994972773449758) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 14967070879) (lf 9372081016405773746266) (lf 14967070879) (lf 14967070879))) (node (node (lf 106507) (lf 3293511) (lf 137448349712396) (lf 106507)) (node (lf 1417261) (lf 9150341748868272947224) (lf 1417261) (lf 1417261)) (node (lf 114912858300615) (lf 9371900844932887904296) (lf 114912858300615) (lf 114912858300615)) (node (lf 1080994218401956012) (lf 88520618360852) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7600842271574581174410) (lf 3539325) (lf 7305586274501646270484) (lf 7600842271574581174410)) (node (lf 16443154581) (lf 8043744270026546003992) (lf 16443154581) (lf 16443154581)) (node (lf 1531274456545771540) (lf 1135009372759359540) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 66528440148023) (lf 1157540564095877158) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10256632915856673923078) (lf 954875284275494988) (lf 91262820859930) (lf 10256632915856673923078)) (node (lf 16980091053) (lf 1135009371148746780) (lf 16980091053) (lf 16980091053)) (node (lf 14564368537) (lf 1144027567533047886) (lf 14564368537) (lf 14564368537)) (node (lf 9445872513900345131196) (lf 1107994370789785670) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2617368583) (lf 3277083) (lf 130851011411976) (lf 2617368583)) (node (lf 270367) (lf 9371864802941729341456) (lf 130855977467986) (lf 270367)) (node (lf 1663051) (lf 7896134291938117009438) (lf 1663051) (lf 1663051)) (node (lf 1826977) (lf 909815644542287880) (lf 1826977) (lf 1826977))) (node (node (lf 24740957921293) (lf 3293523) (lf 82472901722126) (lf 24740957921293)) (node (lf 7449468943) (lf 6715425574329711493144) (lf 7449468943) (lf 7449468943)) (node (lf 8781650092566125297862) (lf 9371864818334892130348) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507191861423) (lf 891795194289332246) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 114908697059465) (lf 1135014318145765392) (lf 130851816718356) (lf 114908697059465)) (node (lf 135802505322663) (lf 7526983236581629083676) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641470535) (lf 9298113875234985246772) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204310192311) (lf 111055640870945) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7896026205551489900678) (lf 1144052856904466556) (lf 1998874) (lf 7896026205551489900678)) (node (lf 12819226783) (lf 8043735265026314502172) (lf 12819226783) (lf 12819226783)) (node (lf 121510733439179) (lf 1135043458022473848) (lf 121510733439179) (lf 121510733439179)) (node (lf 140204310388927) (lf 141303083581522) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1122313) (lf 3309863) (lf 666609712409772044) (lf 1122313)) (node (lf 30239724199943) (lf 7822122132363240767512) (lf 1098993771355979850) (lf 30239724199943)) (node (lf 8634058124478159274122) (lf 7822239234749645635624) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990851) (lf 17248124940) (lf 1990851) (lf 1990851))) (node (node (lf 95118293082253) (lf 3514795) (lf 7305658328797149446158) (lf 95118293082253)) (node (lf 1450033) (lf 9150404799263056248856) (lf 1450033) (lf 1450033)) (node (lf 14027448521) (lf 1080966176828162094) (lf 14027448521) (lf 14027448521)) (node (lf 13577380161132323012656) (lf 141298384551962) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 46732801155093) (lf 878296495940796446) (lf 1125982378402201622) (lf 46732801155093)) (node (lf 8120639513) (lf 837764099160244252) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631495) (lf 1116994974384062518) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056315) (lf 13557309514) (lf 2056315) (lf 2056315))) (node (node (lf 7969822190145161576584) (lf 7379400270195359711248) (lf 135251071254566) (lf 7969822190145161576584)) (node (lf 1564857) (lf 7822176178857304195102) (lf 1564857) (lf 1564857)) (node (lf 8389369947) (lf 9372081006510169096264) (lf 8389369947) (lf 8389369947)) (node (lf 3219847) (lf 1157560360137310318) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92918464454791) (lf 3277107) (lf 891789696731136012) (lf 92918464454791)) (node (lf 1035927981128999046) (lf 8043492068447412797464) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 990906280989769868) (lf 8043681228427855724584) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7583899689) (lf 891801246435426318) (lf 7583899689) (lf 7583899689))) (node (node (lf 81605370723237347941498886) (lf 3424633) (lf 137448483930126) (lf 81605370723237347941498886)) (node (lf 11879653521) (lf 9371846792941266337816) (lf 11879653521) (lf 11879653521)) (node (lf 133605092925651) (lf 7896161322331974303790) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905641320661) (lf 135250735710234) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 117108525703317) (lf 900827139937992756) (lf 15838920726) (lf 117108525703317)) (node (lf 16778772667) (lf 7896017197248293535772) (lf 16778772667) (lf 16778772667)) (node (lf 1777753) (lf 9372026953419035902006) (lf 1777753) (lf 1777753)) (node (lf 9372081034555501002938) (lf 2105588) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 85837127537679366701088780) (lf 6420223621556246741008) (lf 14093533234) (lf 85837127537679366701088780)) (node (lf 1663171) (lf 8043591150937750011934) (lf 1663171) (lf 1663171)) (node (lf 14832738461) (lf 9150548944137946316878) (lf 14832738461) (lf 14832738461)) (node (lf 3178761) (lf 7453124191697502322696) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597587) (lf 3211543) (lf 747672308289945608) (lf 1597587)) (node (lf 52228882882575) (lf 8855247882485865283600) (lf 15839313990) (lf 52228882882575)) (node (lf 1646665) (lf 7600959365160463040542) (lf 1646665) (lf 1646665)) (node (lf 17114587343) (lf 725156514947497992) (lf 17114587343) (lf 17114587343))) (node (node (lf 5033287691) (lf 3260747) (lf 9076743917160580661260) (lf 5033287691)) (node (lf 11879686285) (lf 7895981166252251250712) (lf 11879686285) (lf 11879686285)) (node (lf 114912858267791) (lf 9298122875837170237480) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574799) (lf 9933168660) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9346855575561) (lf 3441023) (lf 9076473705580984451092) (lf 9346855575561)) (node (lf 65424767508503) (lf 9371909843336049639448) (lf 65424767508503) (lf 65424767508503)) (node (lf 134705007206611) (lf 8855337974269622157364) (lf 134705007206611) (lf 134705007206611)) (node (lf 1684415537855774774) (lf 141303620091942) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 100615582834835) (lf 963883583041880142) (lf 1125991174495322138) (lf 100615582834835)) (node (lf 4228309023) (lf 7896107269240841109532) (lf 4228309023) (lf 4228309023)) (node (lf 1794139) (lf 1144030866067931220) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 1157540566511796298) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4765048839) (lf 3391773) (lf 7453376393276635529224) (lf 4765048839)) (node (lf 1319071) (lf 9371900831738748370960) (lf 15973843054) (lf 1319071)) (node (lf 1486237360290619402) (lf 9298122870339612098590) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1810593) (lf 1107974028146950152) (lf 1810593) (lf 1810593))) (node (node (lf 42333143932933) (lf 3424597) (lf 8781325797102559870990) (lf 42333143932933)) (node (lf 131403519221927) (lf 7822230218754297856024) (lf 131403519221927) (lf 131403519221927)) (node (lf 8781650092566125265038) (lf 7379508373079091216430) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773452495) (lf 945838390623084566) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7674638256168252850316) (lf 878297595049787416) (lf 7453376399873705295892) (lf 7674638256168252850316)) (node (lf 1107989974287311014) (lf 8043492070646436053020) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 47834326425623) (lf 9371909858729212428340) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372063017957968232630) (lf 17248911410) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 84628054252200188107210772) (lf 6715299469142098378768) (lf 130857722298394) (lf 84628054252200188107210772)) (node (lf 516145) (lf 8043744272225569259548) (lf 516145) (lf 516145)) (node (lf 138003676356819) (lf 7822347338732888768584) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445881518900173848766) (lf 141303620452434) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 40133315338245) (lf 3260715) (lf 7305577262904345001996) (lf 40133315338245)) (node (lf 1324087980348203014) (lf 9371648634557661675544) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1495245659191222346) (lf 9150404808059149271080) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 16040911015) (lf 1157555955514064908) (lf 16040911015) (lf 16040911015))) (node (node (lf 918820095555379338) (lf 3285391) (lf 891790796242960398) (lf 918820095555379338)) (node (lf 3288702993) (lf 918836588766134296) (lf 3288702993) (lf 3288702993)) (node (lf 16174948557) (lf 7527172397661583638574) (lf 16174948557) (lf 16174948557)) (node (lf 1153054011731837136) (lf 108856349040666) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 46732801122309) (lf 927848736225869854) (lf 8781397859094644441110) (lf 46732801122309)) (node (lf 16711622839) (lf 837765198671888412) (lf 16711622839) (lf 16711622839)) (node (lf 118211661586583) (lf 9150485880549023481910) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204713140467) (lf 14094180434) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1270031589472165898) (lf 8043483056850111528976) (lf 8781541983078813581350) (lf 1270031589472165898)) (node (lf 1548473) (lf 7379472335485979164702) (lf 1548473) (lf 1548473)) (node (lf 6241820701) (lf 9298113888429124780108) (lf 6241820701) (lf 6241820701)) (node (lf 3285391) (lf 1157562559697469558) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92919001391241) (lf 3424565) (lf 91268860657676) (lf 92919001391241)) (node (lf 11879653543) (lf 9371657641756916432920) (lf 11879653543) (lf 11879653543)) (node (lf 1062970472298815628) (lf 9371846801737359360040) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 15906726091) (lf 1157536164438687758) (lf 15906726091) (lf 15906726091))) (node (node (lf 113809185431691) (lf 3187075) (lf 9224263827654508593166) (lf 113809185431691)) (node (lf 168228903354419) (lf 9371864807339775852568) (lf 168228903354419) (lf 168228903354419)) (node (lf 120410953375891) (lf 8855419035764380090414) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104933028053) (lf 91270270042150) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 954848893111279762) (lf 927848737836482614) (lf 137449020801046) (lf 954848893111279762)) (node (lf 8389107765) (lf 7527091322972686172188) (lf 8389107765) (lf 8389107765)) (node (lf 5973401625) (lf 981894682412531784) (lf 5973401625) (lf 5973401625)) (node (lf 2072701) (lf 16778535034) (lf 2072701) (lf 2072701))) (node (node (lf 103914386137229) (lf 7600815242275805528080) (lf 16509747250) (lf 103914386137229)) (node (lf 47834057990151) (lf 7527091324072197799966) (lf 47834057990151) (lf 47834057990151)) (node (lf 6376087631) (lf 8043744303011894837332) (lf 6376087631) (lf 6376087631)) (node (lf 3244301) (lf 9224011622776840503304) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1409392645) (lf 3326231) (lf 9127215112) (lf 1409392645)) (node (lf 122608365592727) (lf 7896026197850478526480) (lf 137452242026566) (lf 122608365592727)) (node (lf 114912455614601) (lf 8855337962174994251806) (lf 114912455614601) (lf 114912455614601)) (node (lf 778273) (lf 88519813054472) (lf 778273) (lf 778273))) (node (node (lf 9597722763) (lf 3490125) (lf 81373390077966) (lf 9597722763)) (node (lf 15906218125) (lf 7379481339386699038744) (lf 15906218125) (lf 15906218125)) (node (lf 113813078204559) (lf 837765199745630252) (lf 113813078204559) (lf 113813078204559)) (node (lf 1648379043718479918) (lf 1107974028952256532) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 44531361882121) (lf 878285499884830736) (lf 7453232284685629177876) (lf 44531361882121)) (node (lf 65424633258007) (lf 9372062965723380514840) (lf 65424633258007) (lf 65424633258007)) (node (lf 134705007206549) (lf 7896125296833490157620) (lf 134705007206549) (lf 134705007206549)) (node (lf 140204444672215) (lf 1157562554328760358) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118209782161559) (lf 963886881576763476) (lf 115454224252954) (lf 118209782161559)) (node (lf 8523341855) (lf 8043699236229295472668) (lf 8523341855) (lf 8523341855)) (node (lf 67626206978075) (lf 1144031965579558998) (lf 67626206978075) (lf 67626206978075)) (node (lf 115457138711704186097745982) (lf 1071967772794011722) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13355786375) (lf 3359007) (lf 1071986462813962248) (lf 13355786375)) (node (lf 12148121769) (lf 5829873772398985314328) (lf 16376512622) (lf 12148121769)) (node (lf 129206375243915) (lf 7822203205952626606120) (lf 129206375243915) (lf 129206375243915)) (node (lf 2105553) (lf 1157506477490077708) (lf 2105553) (lf 2105553))) (node (node (lf 81000833945388945089052676) (lf 3424599) (lf 9529671694) (lf 81000833945388945089052676)) (node (lf 131403384938639) (lf 9371756720948718764056) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465225) (lf 8855256906177794457646) (lf 5436465225) (lf 5436465225)) (node (lf 9372026984762366017742) (lf 141303083089942) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14161191059) (lf 1144021517937393688) (lf 1062964970713137172) (lf 14161191059)) (node (lf 1107989974220062870) (lf 9371657643955939688476) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 65426780905495) (lf 9298276004821570879540) (lf 65426780905495) (lf 65426780905495)) (node (lf 2039929) (lf 135250735710258) (lf 2039929) (lf 2039929))) (node (node (lf 101715094462613) (lf 7822104113566684741648) (lf 1126030756914511898) (lf 101715094462613)) (node (lf 1056829) (lf 9298239962830412316700) (lf 1056829) (lf 1056829)) (node (lf 999920078253867210) (lf 9371873840927309676616) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 1056889) (lf 130857722716270) (lf 1056889) (lf 1056889)))) (node (node (node (lf 40133852274697) (lf 3440941) (lf 675616913275142156) (lf 40133852274697)) (node (lf 100616656707719) (lf 6641539518842936737816) (lf 100616656707719) (lf 100616656707719)) (node (lf 130306155323595) (lf 981886984623177768) (lf 130306155323595) (lf 130306155323595)) (node (lf 1108016365720617126) (lf 141296773840910) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1171471) (lf 3482023) (lf 1125977980355887118) (lf 1171471)) (node (lf 7583703057) (lf 981886983549435928) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 8043681231726390607918) (lf 16174948497) (lf 16174948497)) (node (lf 16577896691) (lf 141300800765978) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981059645553156100) (lf 1135014319085289502) (lf 891795194289471510) (lf 10182981059645553156100)) (node (lf 12416524441) (lf 8855220867485170778140) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068439) (lf 8855364996966898057270) (lf 135804653068439) (lf 135804653068439)) (node (lf 139105067032763) (lf 1933473) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1286173) (lf 6641539514444890226704) (lf 9224281855247157641254) (lf 1286173)) (node (lf 1515697) (lf 7600842271570151194654) (lf 1515697) (lf 1515697)) (node (lf 14832853205) (lf 9372026965513663807564) (lf 14832853205) (lf 14832853205)) (node (lf 3350935) (lf 76974940848136) (lf 3350935) (lf 3350935)))) (node (node (node (lf 756688309946753158) (lf 3408193) (lf 1107962482066341900) (lf 756688309946753158)) (node (lf 11879653513) (lf 837761899868520472) (lf 11879653513) (lf 11879653513)) (node (lf 52232104534087) (lf 8855364989270316662824) (lf 52232104534087) (lf 52232104534087)) (node (lf 1126030764565946570) (lf 1071945231530573838) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 113810124972175) (lf 3309947) (lf 8781596013080202592270) (lf 113810124972175)) (node (lf 31339638579221) (lf 9150512885654113337368) (lf 31339638579221) (lf 31339638579221)) (node (lf 8929206032956583854226) (lf 9372062977818008420398) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135043461982863572) (lf 11141128230) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1237015) (lf 112163273785420) (lf 8781541974282720559126) (lf 1237015)) (node (lf 12685107381) (lf 900822190525055004) (lf 12685107381) (lf 12685107381)) (node (lf 5973286937) (lf 954875283671515212) (lf 5973286937) (lf 5973286937)) (node (lf 1711438235534327868) (lf 1157536168196784198) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 990879889489035404) (lf 837764098354937872) (lf 1071965570347876402) (lf 990879889489035404)) (node (lf 1468220762757849094) (lf 9297978755151535980574) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 8523604055) (lf 9298140914424935563348) (lf 8523604055) (lf 8523604055)) (node (lf 3260687) (lf 7305577260705321746440) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 90119) (lf 3440913) (lf 8781325793804024987656) (lf 90119)) (node (lf 17044242358287) (lf 7527055287578597376016) (lf 1107996566926999602) (lf 17044242358287)) (node (lf 118210990497927) (lf 963872585442574366) (lf 118210990497927) (lf 118210990497927)) (node (lf 14967070935) (lf 9298140915524447191126) (lf 14967070935) (lf 14967070935))) (node (node (lf 1138699) (lf 3211591) (lf 130851279847436) (lf 1138699)) (node (lf 163830319906826) (lf 7895963151853741735960) (lf 163830319906826) (lf 163830319906826)) (node (lf 100949364644900102929465414) (lf 8855392010868080934952) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127393965) (lf 1125988427059118094) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 6420178585566483398790) (lf 3441021) (lf 6124994653782087483412) (lf 6420178585566483398790)) (node (lf 16443187381) (lf 8855392002071987912728) (lf 16443187381) (lf 16443187381)) (node (lf 1531274456747122770) (lf 9371765743541136310324) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 2023543) (lf 909818389160312865) (lf 2023543) (lf 2023543))) (node (node (lf 30238650327047) (lf 963880284506996808) (lf 1098989369819742230) (lf 30238650327047)) (node (lf 12685058205) (lf 981886983817871388) (lf 12685058205) (lf 12685058205)) (node (lf 14564384921) (lf 1080977172749746254) (lf 14564384921) (lf 14564384921)) (node (lf 139105067180221) (lf 1071965573770756166) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2617319431) (lf 3522841) (lf 111059801817096) (lf 2617319431)) (node (lf 999903581619609742) (lf 7896107262643771342864) (lf 135253487173706) (lf 999903581619609742)) (node (lf 118760746303624) (lf 7896125284738862252062) (lf 118760746303624) (lf 118760746303624)) (node (lf 1827033) (lf 9127862280) (lf 1827033) (lf 1827033))) (node (node (lf 15944059559947) (lf 3195219) (lf 675618011176157198) (lf 15944059559947)) (node (lf 3154436111) (lf 8043564126041450856472) (lf 3154436111) (lf 3154436111)) (node (lf 122609439662223) (lf 918836590108311596) (lf 122609439662223) (lf 122609439662223)) (node (lf 132507192058031) (lf 88520752775190) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 79724190736521) (lf 927848735286345744) (lf 111060607123476) (lf 79724190736521)) (node (lf 101717107859607) (lf 6715326497336932417564) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106587207) (lf 7896161325630509187124) (lf 48934106587207) (lf 48934106587207)) (node (lf 135805995245751) (lf 108856349179937) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 7895918115861830975622) (lf 1135024766928781398) (lf 14093533210) (lf 7895918115861830975622)) (node (lf 12819292335) (lf 9298086840443081441308) (lf 12819292335) (lf 12819292335)) (node (lf 67626072694811) (lf 1117024661466447984) (lf 67626072694811) (lf 67626072694811)) (node (lf 140204578824415) (lf 1107996569813041226) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13355901063) (lf 3211559) (lf 7453124193896525578252) (lf 13355901063)) (node (lf 1474732) (lf 7379400274593406222360) (lf 137455463252086) (lf 1474732)) (node (lf 8043708269824413548682) (lf 7379508369780556333096) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1892547) (lf 9395511308) (lf 1892547) (lf 1892547))) (node (node (lf 112709673787531) (lf 3440993) (lf 1107963581577773070) (lf 112709673787531)) (node (lf 1071961176731410574) (lf 7822239225953552613400) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 5436416017) (lf 954865387261558830) (lf 5436416017) (lf 5436416017)) (node (lf 9372022478413690945710) (lf 1157560354231730198) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 29139004497941) (lf 963877533110681628) (lf 945838390623027222) (lf 29139004497941)) (node (lf 3825639449) (lf 7822176177757792567324) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748119) (lf 963872587053187126) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812229816) (lf 13288874054) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6789122479188201341064) (lf 6420169578360718196752) (lf 15839051814) (lf 6789122479188201341064)) (node (lf 1056817) (lf 837761900271173662) (lf 1056817) (lf 1056817)) (node (lf 1810525) (lf 8855401035659521736776) (lf 1810525) (lf 1810525)) (node (lf 2105585) (lf 141304023318650) (lf 2105585) (lf 2105585)))) (node (node (node (lf 79791760605864921497911300) (lf 3522863) (lf 747674506507796492) (lf 79791760605864921497911300)) (node (lf 819750800968704134) (lf 7600770210677578252312) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 130306155323533) (lf 7600959370658021179432) (lf 130306155323533) (lf 130306155323533)) (node (lf 991273) (lf 10805690382) (lf 991273) (lf 991273))) (node (node (lf 43433863667727) (lf 3342711) (lf 130851414065166) (lf 43433863667727)) (node (lf 11879686313) (lf 8855337958876459368472) (lf 11879686313) (lf 11879686313)) (node (lf 185823505580115) (lf 7896134300734210031662) (lf 185823505580115) (lf 185823505580115)) (node (lf 16846315731) (lf 141303216979994) (lf 16846315731) (lf 16846315731))) (node (node (lf 117108525670547) (lf 954870335063883822) (lf 108861718052886) (lf 117108525670547)) (node (lf 137451705696443) (lf 7379508363183486566428) (lf 137451705696443) (lf 137451705696443)) (node (lf 9076770979996205891734) (lf 9150548930943806783542) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204578660539) (lf 17248927854) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 51129237069837) (lf 7822131135164449013776) (lf 1108019659892768806) (lf 51129237069837)) (node (lf 2105505) (lf 837768497341038622) (lf 2105505) (lf 2105505)) (node (lf 16980353237) (lf 9298113889528636407886) (lf 16980353237) (lf 16980353237)) (node (lf 3514795) (lf 639585917232857096) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3178773) (lf 1071931485487054856) (lf 1597575)) (node (lf 52228882915343) (lf 8855220860888101011472) (lf 135256305745970) (lf 52228882915343)) (node (lf 8486430125394151096454) (lf 1135009371282964510) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 14967038159) (lf 9298276037806919712880) (lf 14967038159) (lf 14967038159))) (node (node (lf 5033271307) (lf 3342663) (lf 7453376395475658784780) (lf 5033271307)) (node (lf 3288702989) (lf 9297915701458217795608) (lf 3288702989) (lf 3288702989)) (node (lf 131405666967755) (lf 8043744278822639026216) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135037413930401964) (lf 141297176494100) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 7600842271574581174406) (lf 3359103) (lf 7453160227091591118868) (lf 7600842271574581174406)) (node (lf 1098981675520925844) (lf 8855401009271242670104) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1531274456747122708) (lf 7822320306140008218676) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 69826975031351) (lf 141303083221030) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10256777031044749778950) (lf 963882483530252364) (lf 11140382746) (lf 10256777031044749778950)) (node (lf 16980091037) (lf 1144016570403504156) (lf 16980091037) (lf 16980091037)) (node (lf 16711885001) (lf 963886880972783700) (lf 16711885001) (lf 16711885001)) (node (lf 9445872513900345000124) (lf 1157560357452955718) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4764852231) (lf 3293467) (lf 16375676936) (lf 4764852231)) (node (lf 270365) (lf 7822347307946563190800) (lf 16376283218) (lf 270365)) (node (lf 50033081294923) (lf 7896161313535881281566) (lf 50033081294923) (lf 50033081294923)) (node (lf 1810649) (lf 141303082975240) (lf 1810649) (lf 1810649))) (node (node (lf 42333143965709) (lf 3342675) (lf 7305586271203111387150) (lf 42333143965709)) (node (lf 61026049777679) (lf 7379508360984463310872) (lf 61026049777679) (lf 61026049777679)) (node (lf 8191291231262545068174) (lf 7822347323339725979692) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 891801246972297238) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 97316510998665) (lf 878287699444989976) (lf 16375775252) (lf 97316510998665)) (node (lf 135802505322647) (lf 7600770212876601507868) (lf 135802505322647) (lf 135802505322647)) (node (lf 65427317907539) (lf 9371900851529957670964) (lf 65427317907539) (lf 65427317907539)) (node (lf 135805189939383) (lf 111061479538738) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7896026205551422750854) (lf 5756068777307456864272) (lf 16509747226) (lf 7896026205551422750854)) (node (lf 17114325167) (lf 8855392004271011168284) (lf 17114325167) (lf 17114325167)) (node (lf 138003542139091) (lf 1144050657277231224) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445881521099734106334) (lf 1157555960211685458) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13745036271623) (lf 3326247) (lf 6124985642184786214924) (lf 13745036271623)) (node (lf 10846928735012546469894) (lf 7895909108658213191704) (lf 1108015264799047762) (lf 10846928735012546469894)) (node (lf 1679437) (lf 7896026211044618059816) (lf 1679437) (lf 1679437)) (node (lf 133056612319426) (lf 891801246301208588) (lf 133056612319426) (lf 133056612319426))) (node (node (lf 112711552868493) (lf 3539297) (lf 7453232281387094294542) (lf 112711552868493)) (node (lf 3288719405) (lf 9297978751853001097240) (lf 3288719405) (lf 3288719405)) (node (lf 16174948559) (lf 1116994973847191598) (lf 16174948559) (lf 16174948559)) (node (lf 132507192107217) (lf 10804936730) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 29139004465157) (lf 878297595452440606) (lf 91269531746326) (lf 29139004465157)) (node (lf 12416639157) (lf 7600833263271384809500) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068499) (lf 1135009372893577270) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827377979483) (lf 13557047370) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 7969822190145161560200) (lf 7600761199080276983824) (lf 137450094542886) (lf 7969822190145161560200)) (node (lf 1564849) (lf 7895963155152276619294) (lf 1564849) (lf 1564849)) (node (lf 6241869853) (lf 8855365009061525962828) (lf 6241869853) (lf 6241869853)) (node (lf 3227907) (lf 1157562559160598638) (lf 3227907) (lf 3227907)))) (node (node (node (lf 92919001325703) (lf 3309875) (lf 909804095509053452) (lf 92919001325703)) (node (lf 1035927981531652230) (lf 8855148807692109463576) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062963875027697804) (lf 8855337967672552390696) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8120770601) (lf 1157533965415399438) (lf 8120770601) (lf 8120770601))) (node (node (lf 81605370723245044522893318) (lf 3449251) (lf 7453376396575170412558) (lf 81605370723245044522893318)) (node (lf 16174686377) (lf 7896125281440327368728) (lf 16174686377) (lf 16174686377)) (node (lf 118211795902611) (lf 8855401021365870575662) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641320629) (lf 141303753916442) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 117110136316053) (lf 918841538447507508) (lf 130851950936086) (lf 117110136316053)) (node (lf 1548349) (lf 8043591149838238384156) (lf 1548349) (lf 1548349)) (node (lf 5973401685) (lf 9372062982216054931510) (lf 5973401685) (lf 5973401685)) (node (lf 9372081034554964132026) (lf 16510099574) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 85837127663781805736280084) (lf 6715371526736136437776) (lf 1933362) (lf 85837127663781805736280084)) (node (lf 1728707) (lf 9150395795362336374814) (lf 1728707) (lf 1728707)) (node (lf 16980353181) (lf 9371909873022863589454) (lf 16980353181) (lf 16980353181)) (node (lf 3211529) (lf 7748272096877392019464) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 106662426919046) (lf 3227927) (lf 91268592222216) (lf 106662426919046)) (node (lf 86441664369572614550765582) (lf 9371756716550672252944) (lf 130855172161606) (lf 86441664369572614550765582)) (node (lf 5973286983) (lf 7822320294045380313118) (lf 5973286983) (lf 5973286983)) (node (lf 14966972575) (lf 725157614459142152) (lf 14966972575) (lf 14966972575))) (node (node (lf 221195) (lf 3293515) (lf 134156257427468) (lf 221195)) (node (lf 15906250925) (lf 6641611576436974796824) (lf 15906250925) (lf 15906250925)) (node (lf 131405666967695) (lf 9371909852132142661672) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574767) (lf 17248190484) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 26939175854089) (lf 3473791) (lf 747678904554307604) (lf 26939175854089)) (node (lf 34638307680295) (lf 9298140881439586730008) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510330785941) (lf 9298059832039456702516) (lf 121510330785941) (lf 121510330785941)) (node (lf 140204444672243) (lf 1107976778603741222) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 118207768879251) (lf 981897981551394894) (lf 409626) (lf 118207768879251)) (node (lf 8523341879) (lf 8855337961075482624028) (lf 8523341879) (lf 8523341879)) (node (lf 51133398278219) (lf 981902378993926230) (lf 51133398278219) (lf 51133398278219)) (node (lf 69827243729007) (lf 129755929387082) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 9597689991) (lf 3440925) (lf 1062958372837965832) (lf 9597689991)) (node (lf 1319069) (lf 8043744265628499492880) (lf 1999084) (lf 1319069)) (node (lf 120410416455883) (lf 837765199477194792) (lf 120410416455883) (lf 120410416455883)) (node (lf 1777873) (lf 725157614727577612) (lf 1777873) (lf 1777873))) (node (node (lf 42334217674757) (lf 3490133) (lf 9076473702282449567758) (lf 42334217674757)) (node (lf 131403519221903) (lf 7896017195049270280216) (lf 131403519221903) (lf 131403519221903)) (node (lf 8781650092016033906830) (lf 837769597926424622) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452463) (lf 945844442500841494) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7674638256168252850312) (lf 107214867202072) (lf 7748542319452104507412) (lf 7674638256168252850312)) (node (lf 1107989974287310998) (lf 8855148809891132719132) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65426781003799) (lf 9150566944242804670516) (lf 65426781003799) (lf 65426781003799)) (node (lf 9150697582724241866934) (lf 130852689133618) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84628054252200188107210760) (lf 837753103238496272) (lf 16376496154) (lf 84628054252200188107210760)) (node (lf 516129) (lf 8855401011470265925660) (lf 516129) (lf 516129)) (node (lf 138003676356811) (lf 7896134315027861192776) (lf 138003676356811) (lf 138003676356811)) (node (lf 2105473) (lf 1108000967859552338) (lf 2105473) (lf 2105473)))) (node (node (node (lf 22541666164741) (lf 3309867) (lf 1062930885315297292) (lf 22541666164741)) (node (lf 100617059377319) (lf 6198817661073102192664) (lf 100617059377319) (lf 100617059377319)) (node (lf 12249052440094493458444) (lf 9297978760649094119464) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16577781959) (lf 725160913396727822) (lf 16577781959) (lf 16577781959))) (node (node (lf 918828891648401546) (lf 3309935) (lf 945833992576712718) (lf 918828891648401546)) (node (lf 7583703085) (lf 927843788020891672) (lf 7583703085) (lf 7583703085)) (node (lf 14027432081) (lf 7600959373956556062766) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464107209818288) (lf 108862456250394) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10182836931263069331460) (lf 954870333990141982) (lf 1098969578610147350) (lf 10182836931263069331460)) (node (lf 12416622761) (lf 7527055294175667142684) (lf 12416622761) (lf 12416622761)) (node (lf 135804116164759) (lf 9298077847537477845046) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204713140459) (lf 14093918290) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 10404368998033204142090) (lf 9371648630159615164432) (lf 9076689888258703278118) (lf 10404368998033204142090)) (node (lf 1548465) (lf 6715398556030482104350) (lf 1548465) (lf 1548465)) (node (lf 8389369933) (lf 9371900864724097204300) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 5460866824533992112136) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110511187435657) (lf 3359031) (lf 9395650572) (lf 110511187435657)) (node (lf 12416524455) (lf 6420223625954293252120) (lf 12416524455) (lf 12416524455)) (node (lf 1695823) (lf 9371864816135868874792) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 945844441963970574) (lf 16846282987) (lf 16846282987))) (node (node (lf 96216999387271) (lf 3219847) (lf 7748542316153569624078) (lf 96216999387271)) (node (lf 20535738419) (lf 7822347312344609701912) (lf 20535738419) (lf 20535738419)) (node (lf 8929206034056162730178) (lf 9371927869829187059758) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028021) (lf 141298384650278) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 954862087250813074) (lf 954870335600754742) (lf 7453376400973216923670) (lf 954862087250813074)) (node (lf 4094009373) (lf 7600878299267658596380) (lf 4094009373) (lf 4094009373)) (node (lf 5973385289) (lf 1080973874214862920) (lf 5973385289) (lf 5973385289)) (node (lf 1711438235534573660) (lf 17249026170) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 121506572181645) (lf 7895963147455695224848) (lf 16778215474) (lf 121506572181645)) (node (lf 1468220762757857351) (lf 7600878300367170224158) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8523604059) (lf 8855401042256591503444) (lf 8523604059) (lf 8523604059)) (node (lf 3293453) (lf 5534689829625983565832) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1170946899037978629) (lf 3375385) (lf 891787497708077064) (lf 1170946899037978629)) (node (lf 122608365592719) (lf 981886983012565008) (lf 115462277578826) (lf 122608365592719)) (node (lf 119310502125705) (lf 9150485867354883948574) (lf 119310502125705) (lf 119310502125705)) (node (lf 1056861) (lf 747686057956655112) (lf 1056861) (lf 1056861))) (node (node (lf 13624254603) (lf 3359055) (lf 7305577264003856629774) (lf 13624254603)) (node (lf 1062952877965025420) (lf 7527055291976643887128) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 131406606491851) (lf 7527055302971760164908) (lf 131406606491851) (lf 131406606491851)) (node (lf 1648386740299874350) (lf 1125988427461771284) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 82208726765350394861289480) (lf 878287698908119056) (lf 9932521492) (lf 82208726765350394861289480)) (node (lf 34638307581975) (lf 9372080980121890029592) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269854716114) (lf 8043699249423435006004) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 140204444672183) (lf 409633) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 100615985488019) (lf 981901280086278228) (lf 15838101530) (lf 100615985488019)) (node (lf 12819325111) (lf 9298077833243826683932) (lf 12819325111) (lf 12819325111)) (node (lf 52232909905947) (lf 1080983769819512922) (lf 52232909905947) (lf 52232909905947)) (node (lf 115457138711701987074490430) (lf 1157555959674814538) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 10134610055) (lf 3408159) (lf 5534662810227242549260) (lf 10134610055)) (node (lf 12081004712) (lf 6198808653873847435288) (lf 135255903092846) (lf 12081004712)) (node (lf 129207314800843) (lf 7895990182247599030312) (lf 129207314800843) (lf 129207314800843)) (node (lf 1712289) (lf 725162012774154252) (lf 1712289) (lf 1712289))) (node (node (lf 81000834017446539126980612) (lf 3359067) (lf 891790796242763790) (lf 81000834017446539126980612)) (node (lf 131404458745999) (lf 837769596450029592) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583965263) (lf 9150404811357684154414) (lf 7583965263) (lf 7583965263)) (node (lf 9372026984762366017710) (lf 1157555956185153558) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14161207443) (lf 878288799225069596) (lf 9076870022348193775636) (lf 14161207443)) (node (lf 1515577) (lf 6420223628153316507676) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151174) (lf 9372080995515052818484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13872528070710259286072) (lf 135248588226610) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 119307280507029) (lf 7895891089861657165840) (lf 11140481062) (lf 119307280507029)) (node (lf 466993) (lf 9372080982320913285148) (lf 466993) (lf 466993)) (node (lf 1126021967399051474) (lf 7896161336625625464904) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 1056881) (lf 141303218012270) (lf 1056881) (lf 1056881)))) (node (node (node (lf 40134926016521) (lf 3457325) (lf 82472767504396) (lf 40134926016521)) (node (lf 127005875314855) (lf 6715326495137909162008) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912724082829) (lf 1080966176425508904) (lf 114912724082829) (lf 114912724082829)) (node (lf 991345) (lf 747686058359308302) (lf 991345) (lf 991345))) (node (node (lf 25840603766799) (lf 3211639) (lf 108861181181966) (lf 25840603766799)) (node (lf 11879702701) (lf 1144016570135068696) (lf 11879702701) (lf 11879702701)) (node (lf 8855378520966094717072) (lf 8855337970971087274030) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16846332147) (lf 115454224113690) (lf 16846332147) (lf 16846332147))) (node (node (lf 86321931657363) (lf 900827139132686376) (lf 909809593067388950) (lf 86321931657363)) (node (lf 16711622825) (lf 9297942725255005323292) (lf 16711622825) (lf 16711622825)) (node (lf 135804116066455) (lf 9298086854736732602422) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204578857179) (lf 1933441) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 15944730714125) (lf 6715326490739862650896) (lf 1062964971921096742) (lf 15944730714125)) (node (lf 1515681) (lf 7822203200455068467230) (lf 1515681) (lf 1515681)) (node (lf 14832853197) (lf 9372062994310682837068) (lf 14832853197) (lf 14832853197)) (node (lf 3391749) (lf 7305541231908302716936) (lf 3391749) (lf 3391749)))) (node (node (node (lf 900803498022609030) (lf 3473729) (lf 108861046964236) (lf 900803498022609030)) (node (lf 12416524425) (lf 7379454317788934766616) (lf 12416524425) (lf 12416524425)) (node (lf 61028197556295) (lf 9150512894450206359592) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104396091627) (lf 1157555955648282638) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 96217938911371) (lf 3342715) (lf 9076743918260092289038) (lf 96217938911371)) (node (lf 33538661834773) (lf 9298086838244058185752) (lf 33538661834773) (lf 33538661834773)) (node (lf 8929206034056095482002) (lf 7379517383576880857140) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135043461982863540) (lf 17248337958) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 17044108140551) (lf 119859855179866) (lf 9076689879462610255894) (lf 17044108140551)) (node (lf 12685107373) (lf 918836589034569756) (lf 12685107373) (lf 12685107373)) (node (lf 8120901657) (lf 981896881435787340) (lf 8120901657) (lf 8120901657)) (node (lf 139105067245805) (lf 945864778902454305) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 990895282853224596) (lf 7600833256674315042832) (lf 134153706717234) (lf 990895282853224596)) (node (lf 118211393167559) (lf 900822190659272734) (lf 118211393167559) (lf 118211393167559)) (node (lf 6376054815) (lf 9371927890719907987540) (lf 6376054815) (lf 6376054815)) (node (lf 3293455) (lf 675614712641273864) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 141837671120900) (lf 3457297) (lf 74770146344968) (lf 141837671120900)) (node (lf 34636696870935) (lf 7600842263873569800208) (lf 16376496178) (lf 34636696870935)) (node (lf 127008023109831) (lf 981886983952089118) (lf 127008023109831) (lf 127008023109831)) (node (lf 14967070927) (lf 9298239994716249522262) (lf 14967070927) (lf 14967070927))) (node (node (lf 1006739467) (lf 3227975) (lf 16375709708) (lf 1006739467)) (node (lf 19998801930) (lf 8043537104443686584344) (lf 19998801930) (lf 19998801930)) (node (lf 100948774286038799349235726) (lf 9150539916047970631720) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135039063399416012) (lf 1157562552718147598) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 7600770206283894702214) (lf 3473789) (lf 675621311321653268) (lf 7600770206283894702214)) (node (lf 12685058197) (lf 9298113859841822457880) (lf 12685058197) (lf 12685058197)) (node (lf 12544200349672429731860) (lf 927843789899939892) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 69827109511255) (lf 909818394999078950) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47830836371463) (lf 1135017070347386952) (lf 9076707893861119770646) (lf 47830836371463)) (node (lf 16980091061) (lf 1080966175620202524) (lf 16980091061) (lf 16980091061)) (node (lf 14564368585) (lf 1117005969768775758) (lf 14564368585) (lf 14564368585)) (node (lf 139104664527069) (lf 1157555959406379078) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4764803079) (lf 3195163) (lf 115457848393736) (lf 4764803079)) (node (lf 8191210140627843072142) (lf 8855337954478412857360) (lf 137452510462026) (lf 8191210140627843072142)) (node (lf 972891882211819656) (lf 9371864810638310735902) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1827025) (lf 17248092168) (lf 1827025) (lf 1827025))) (node (node (lf 15944059559941) (lf 3227987) (lf 6124994650483552600078) (lf 15944059559941)) (node (lf 7449468967) (lf 9150368770466037219352) (lf 7449468967) (lf 7449468967)) (node (lf 131405532684431) (lf 981886984891613228) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735759) (lf 141297310908438) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 97316511015053) (lf 963877532305375248) (lf 115458653700116) (lf 97316511015053)) (node (lf 135802102669479) (lf 837756402578735132) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587159) (lf 8043735278220454035508) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310323415) (lf 108862456250418) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 7896026205551489900690) (lf 1144031966183538774) (lf 1933338) (lf 7896026205551489900690)) (node (lf 12819292319) (lf 9371873816738053865500) (lf 12819292319) (lf 12819292319)) (node (lf 67626072629275) (lf 1135039059975962736) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578824383) (lf 1157560357721391178) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13356032135) (lf 3227943) (lf 8781289767206029213708) (lf 13356032135)) (node (lf 1368103) (lf 7526974227183351070744) (lf 1062960576022003782) (lf 1368103)) (node (lf 8634004080183119200394) (lf 837769597523771432) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1990891) (lf 10805673996) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049483) (lf 3473761) (lf 747675606824828942) (lf 95118293049483)) (node (lf 8781505959783715618958) (lf 7896026202248525037592) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965201) (lf 963872586516316206) (lf 7583965201) (lf 7583965201)) (node (lf 1974385) (lf 1125988427595989014) (lf 1974385) (lf 1974385))) (node (node (lf 46731190542357) (lf 1135014318951071772) (lf 134150485131286) (lf 46731190542357)) (node (lf 8120639541) (lf 7895963154052764991516) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415303) (lf 981886985562701878) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153058410315055288) (lf 13288611910) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7969714099905612644488) (lf 6715317483540607893520) (lf 130853024677926) (lf 7969714099905612644488)) (node (lf 96718788214909369626001440) (lf 7379454321087469649950) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869909) (lf 9298122893429356281928) (lf 6241869909) (lf 6241869909)) (node (lf 3162371) (lf 141303620681838) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79791760605869319544422404) (lf 3195187) (lf 76969169600524) (lf 79791760605869319544422404)) (node (lf 1035927981531660455) (lf 7822131139562495524888) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 130306960629901) (lf 7822320299542938452008) (lf 130306960629901) (lf 130306960629901)) (node (lf 8121098313) (lf 17248141326) (lf 8121098313) (lf 8121098313))) (node (node (lf 81604190059559036492267526) (lf 3375481) (lf 16375726094) (lf 81604190059559036492267526)) (node (lf 11879686289) (lf 9150485864056349065240) (lf 11879686289) (lf 11879686289)) (node (lf 185823505596499) (lf 8855364992568851546158) (lf 185823505596499) (lf 185823505596499)) (node (lf 1126035163149394130) (lf 16374833178) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 117110136283283) (lf 963877534318641198) (lf 111060741341206) (lf 117110136283283)) (node (lf 137451705696443) (lf 7527082315773431414812) (lf 137451705696443) (lf 137451705696443)) (node (lf 9076798002144061472918) (lf 9371909859828724056118) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372081034555501134042) (lf 1998881) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 51131384569883) (lf 7895918111459421437968) (lf 13288128562) (lf 51131384569883)) (node (lf 9445588753034933305504) (lf 7379508364282998194206) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832803997) (lf 9371900865823608832078) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 78074452492296) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3277077) (lf 134149545607176) (lf 1204363)) (node (lf 52231030431771) (lf 9371729694952907980816) (lf 111063962566726) (lf 52231030431771)) (node (lf 8486466154191170060422) (lf 1144016570537721886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114587351) (lf 17248911393) (lf 17114587351) (lf 17114587351))) (node (node (lf 1812062219) (lf 3195211) (lf 8781596011980690964492) (lf 1812062219)) (node (lf 4094009357) (lf 9371702677753190219800) (lf 4094009357) (lf 4094009357)) (node (lf 114912858300559) (lf 8855401018067335692328) (lf 114912858300559) (lf 114912858300559)) (node (lf 1135039063399170220) (lf 88520618557460) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 7600842271574514024582) (lf 3383707) (lf 7748308132271480815636) (lf 7600842271574514024582)) (node (lf 1499191) (lf 9150548914451132366872) (lf 1499191) (lf 1499191)) (node (lf 134704738771155) (lf 7896107282434980642868) (lf 134704738771155) (lf 134704738771155)) (node (lf 1684415537923153974) (lf 1071947981584711718) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 10256777044238889312262) (lf 1135019269370642508) (lf 909818389160312858) (lf 10256777044238889312262)) (node (lf 1564735) (lf 7600959364060951412764) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 981901279482298452) (lf 14564270233) (lf 14564270233)) (node (lf 9445872513899808129212) (lf 1126008769299300422) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2617434119) (lf 3326235) (lf 135249057988616) (lf 2617434119)) (node (lf 270361) (lf 7896134284241535614992) (lf 135254024044626) (lf 270361)) (node (lf 1486230763086635018) (lf 8043735266125826129950) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1810641) (lf 1071945231127920648) (lf 1810641) (lf 1810641))) (node (node (lf 42334217707533) (lf 3375445) (lf 7453160223793056235534) (lf 42334217707533)) (node (lf 91277957943850287122137102) (lf 7527082313574408159256) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781587041621250719886) (lf 7896161321232462676012) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 140203773485231) (lf 1157533965952270358) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 114908697043081) (lf 878288798956634136) (lf 135249863294996) (lf 114908697043081)) (node (lf 135801968320663) (lf 7822131141761518780444) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641470487) (lf 8043744285419708792884) (lf 52232641470487) (lf 52232641470487)) (node (lf 9372063017957968363734) (lf 141300800766002) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1253401) (lf 5829855753602429288464) (lf 16778215450) (lf 1253401)) (node (lf 17114325151) (lf 9298113862040845713436) (lf 17114325151) (lf 17114325151)) (node (lf 138003542139083) (lf 1144052856300486780) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445881521099733975230) (lf 134154512121889) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 13745036271621) (lf 3195179) (lf 666609714020384780) (lf 13745036271621)) (node (lf 1324083581899038726) (lf 8043483061248158040088) (lf 135256306712694) (lf 1324083581899038726)) (node (lf 44535388921869) (lf 8043600163634562908200) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577847527) (lf 141303083008012) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552966797) (lf 3211631) (lf 8781397854696597929998) (lf 112711552966797)) (node (lf 3288719401) (lf 9371765728147973521432) (lf 3288719401) (lf 3288719401)) (node (lf 14027448465) (lf 1135009372356706350) (lf 14027448465) (lf 14027448465)) (node (lf 132507192107185) (lf 1318938) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46731190509573) (lf 107214867251230) (lf 7305658333195195957270) (lf 46731190509573)) (node (lf 12416639145) (lf 7895981168451274506268) (lf 12416639145) (lf 12416639145)) (node (lf 122609976631447) (lf 7896107283534492270646) (lf 122609976631447) (lf 122609976631447)) (node (lf 207816020156506) (lf 17248632906) (lf 207816020156506) (lf 207816020156506))) (node (node (lf 50029859676187) (lf 7822122127965194256400) (lf 7453376409769309945894) (lf 50029859676187)) (node (lf 1564833) (lf 9150341752166807830558) (lf 1564833) (lf 1564833)) (node (lf 6241820749) (lf 9298086866831360507980) (lf 6241820749) (lf 6241820749)) (node (lf 3252619) (lf 141303754948726) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110511187370119) (lf 3326259) (lf 134149814042636) (lf 110511187370119)) (node (lf 1384489) (lf 9150296712871999160344) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132620) (lf 9150485872852442087464) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040960235) (lf 909805195020738574) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365067) (lf 3506553) (lf 7748524301755060109326) (lf 87420906365067)) (node (lf 16174686353) (lf 8043699234030272217112) (lf 16174686353) (lf 16174686353)) (node (lf 120410819158163) (lf 9150548926545760272430) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664576213) (lf 137449758998554) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 117110136348821) (lf 1135014320561684532) (lf 16375791638) (lf 117110136348821)) (node (lf 4094074925) (lf 9371756723147742019612) (lf 4094074925) (lf 4094074925)) (node (lf 5973401673) (lf 954873084648259656) (lf 5973401673) (lf 5973401673)) (node (lf 9298289549712696230074) (lf 16509837430) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280076) (lf 837761899331649552) (lf 15972810802) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 837769596852682782) (lf 1630279) (lf 1630279)) (node (lf 1826911) (lf 9150666037728258162766) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 8781289765007005958152) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 872488965) (lf 3277079) (lf 7305658325498614562824) (lf 872488965)) (node (lf 105014031999119) (lf 7379517363785671557136) (lf 16376184902) (lf 105014031999119)) (node (lf 48933166964745) (lf 7896107270340352737310) (lf 48933166964745) (lf 48933166964745)) (node (lf 17114587295) (lf 725160912994074632) (lf 17114587295) (lf 17114587295))) (node (node (lf 5033385995) (lf 3342667) (lf 5534689832924518449166) (lf 5033385995)) (node (lf 12684992653) (lf 6715398552731947221016) (lf 12684992653) (lf 12684992653)) (node (lf 122609439695047) (lf 9298239969427482083368) (lf 122609439695047) (lf 122609439695047)) (node (lf 62129856700463) (lf 891801246838079508) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 44531361898505) (lf 3506559) (lf 9932324884) (lf 44531361898505)) (node (lf 30239992635415) (lf 9371927857734559154200) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470319253) (lf 9371846808334429126708) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775538359) (lf 1157560355305472038) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 100615985504407) (lf 1117005970372755534) (lf 108856349179930) (lf 100615985504407)) (node (lf 4228243487) (lf 9298059818845317169180) (lf 4228243487) (lf 4228243487)) (node (lf 51133398278171) (lf 1117010367815286870) (lf 51133398278171) (lf 51133398278171)) (node (lf 115457138711704186634747966) (lf 141303083515978) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 10134560903) (lf 3473693) (lf 8781541966586139164680) (lf 10134560903)) (node (lf 1319065) (lf 9298122862643030704144) (lf 16510713974) (lf 1319065)) (node (lf 113813212455051) (lf 7379481348182792060968) (lf 113813212455051) (lf 113813212455051)) (node (lf 2105561) (lf 725160913262510092) (lf 2105561) (lf 2105561))) (node (node (lf 42334217805837) (lf 3539285) (lf 747675606019424270) (lf 42334217805837)) (node (lf 105015105872015) (lf 8043591147639215128600) (lf 105015105872015) (lf 105015105872015)) (node (lf 1712209) (lf 7600878309163263246382) (lf 1712209) (lf 1712209)) (node (lf 131407143362735) (lf 1157540563022135318) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 7674638256168252833928) (lf 927848735823216664) (lf 9076707892761608142868) (lf 7674638256168252833928)) (node (lf 1107986675685179542) (lf 9150296715071022415900) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 52232641372183) (lf 9371927873127721943092) (lf 52232641372183) (lf 52232641372183)) (node (lf 9372063017957162926262) (lf 141303216980018) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 84628054252200188107194376) (lf 7379382255796850196496) (lf 135255768875034) (lf 84628054252200188107194376)) (node (lf 499769) (lf 9298122869240100470812) (lf 499769) (lf 499769)) (node (lf 138003407855819) (lf 8855365006862502707272) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056895) (lf 1157560358258262098) (lf 1056895) (lf 1056895)))) (node (node (node (lf 40133852209157) (lf 3326251) (lf 9224038646573628030988) (lf 40133852209157)) (node (lf 96218610196615) (lf 6346391613663047041048) (lf 96218610196615) (lf 96218610196615)) (node (lf 12249052440094493458444) (lf 900822191330361384) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16577781927) (lf 725162012908371982) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828892453707914) (lf 3342703) (lf 1071934784022134798) (lf 918828892453707914)) (node (lf 3288670225) (lf 954865385785163800) (lf 3288670225) (lf 3288670225)) (node (lf 16174948553) (lf 7822320302841473335342) (lf 16174948553) (lf 16174948553)) (node (lf 1153054011731607728) (lf 141300532297754) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10182981046451145187332) (lf 963877533244899358) (lf 9076545764274534137878) (lf 10182981046451145187332)) (node (lf 12416622745) (lf 7600842270470639566876) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068487) (lf 7822347328837284118582) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067229371) (lf 17248698450) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1270064574820999178) (lf 6198817656675055681552) (lf 7748542329347709157414) (lf 1270064574820999178)) (node (lf 1548449) (lf 837765198806106142) (lf 1548449) (lf 1548449)) (node (lf 6241755165) (lf 9298122895628379537484) (lf 6241755165) (lf 6241755165)) (node (lf 3318163) (lf 5534653800828964536328) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261177481) (lf 3350935) (lf 945832893065084940) (lf 110512261177481)) (node (lf 11342766217) (lf 6641584554839210524696) (lf 11342766217) (lf 11342766217)) (node (lf 44535523139655) (lf 7822347321140702724136) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943819) (lf 129753177767950) (lf 16040943819) (lf 16040943819))) (node (node (lf 113809185431687) (lf 3244411) (lf 1062960572263907342) (lf 113809185431687)) (node (lf 20535754803) (lf 7896134288639582126104) (lf 20535754803) (lf 20535754803)) (node (lf 8043744303020015894674) (lf 9150666020136072118318) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905641074869) (lf 11140382753) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 954862087519248530) (lf 963877534855512118) (lf 7748524306153106620438) (lf 954862087519248530)) (node (lf 8389107757) (lf 7896026204447548293148) (lf 8389107757) (lf 8389107757)) (node (lf 8120901717) (lf 1117002671233892424) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025499227422780) (lf 909835981346619425) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 121508719730837) (lf 9297915697060171284496) (lf 909835981346619442) (lf 121508719730837)) (node (lf 1468216364308684806) (lf 7822239229252087496734) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 6376087583) (lf 9298122900026426048596) (lf 6376087583) (lf 6376087583)) (node (lf 3211535) (lf 666607514997129224) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1105927) (lf 3408153) (lf 909801896485994504) (lf 1105927)) (node (lf 855771900802154638) (lf 1144016569598197776) (lf 15839346762) (lf 855771900802154638)) (node (lf 118761216090310) (lf 9298059819944828796958) (lf 118761216090310) (lf 118761216090310)) (node (lf 663585) (lf 88519813251080) (lf 663585) (lf 663585))) (node (node (lf 13624270987) (lf 3457359) (lf 7453151216593801478158) (lf 13624270987)) (node (lf 1433647) (lf 7600842268271616311320) (lf 1433647) (lf 1433647)) (node (lf 122609439694991) (lf 7600842279266732589100) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507192090831) (lf 141297310711830) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 82209907429036952849072140) (lf 878288798419763216) (lf 909808493555761172) (lf 82209907429036952849072140)) (node (lf 65425170161687) (lf 6198817663272125448220) (lf 65425170161687) (lf 65425170161687)) (node (lf 990910679573217428) (lf 9298077846437966217268) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 136905775440087) (lf 1318962) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 118209782145171) (lf 1135023667417153620) (lf 135247849472026) (lf 118209782145171)) (node (lf 12819325103) (lf 9371864809538799108124) (lf 12819325103) (lf 12819325103)) (node (lf 67626341195803) (lf 1117012566838542426) (lf 67626341195803) (lf 67626341195803)) (node (lf 140204578889967) (lf 134153975185441) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 11208351879) (lf 3490079) (lf 639588116256112652) (lf 11208351879)) (node (lf 12081004712) (lf 6420169582758764707864) (lf 137454926381166) (lf 12081004712)) (node (lf 120410416439435) (lf 8855220874082240544808) (lf 120410416439435) (lf 120410416439435)) (node (lf 9445732885817342951584) (lf 88520081489932) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 81000834017453136196747268) (lf 3318163) (lf 909805195020681230) (lf 81000834017453136196747268)) (node (lf 855780697969049742) (lf 7379517368183718068248) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465169) (lf 9371765740242601426990) (lf 5436465169) (lf 5436465169)) (node (lf 8855513644349823500462) (lf 134151224344598) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 115458788458643) (lf 107214867234844) (lf 1108019658684809236) (lf 115458788458643)) (node (lf 3825655861) (lf 837761900136955932) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151126) (lf 900822192269885494) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554777) (lf 141303753916466) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 101715094462601) (lf 9297843639466133225488) (lf 108862791794726) (lf 101715094462601)) (node (lf 466977) (lf 6346436652957855711262) (lf 466977) (lf 466977)) (node (lf 1126021967399051466) (lf 8855392028460266979400) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 2105599) (lf 17248977132) (lf 2105599) (lf 2105599)))) (node (node (node (lf 40134926082057) (lf 3506477) (lf 7453160222693544607756) (lf 40134926082057)) (node (lf 127004935774343) (lf 837756402310299672) (lf 127004935774343) (lf 127004935774343)) (node (lf 130306960629963) (lf 1116994973444538408) (lf 130306960629963) (lf 130306960629963)) (node (lf 925769) (lf 1157516373229092878) (lf 925769) (lf 925769))) (node (node (lf 43432789811215) (lf 3252619) (lf 111060204470286) (lf 43432789811215)) (node (lf 11879702697) (lf 7600959361861928157208) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 9150485876150976970798) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 141301337702426) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516071190675) (lf 954870334661230632) (lf 1071939182068645910) (lf 99516071190675)) (node (lf 16711622809) (lf 9371729701549977747484) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571270) (lf 7896161326730020814902) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578857147) (lf 2105580) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 33537051025429) (lf 837756401773428752) (lf 9076743931454231822374) (lf 33537051025429)) (node (lf 2105529) (lf 7895990176750040891422) (lf 2105529) (lf 2105529)) (node (lf 16980353243) (lf 9372081008709192351820) (lf 16980353243) (lf 16980353243)) (node (lf 3416479) (lf 5534662808028219293704) (lf 3416479) (lf 3416479)))) (node (node (node (lf 900812294115631238) (lf 3506497) (lf 111060070252556) (lf 900812294115631238)) (node (lf 828759099802173576) (lf 7527028270378879615000) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 43435743043599) (lf 9298086847040151207976) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104396091597) (lf 134151224279054) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 113810124955787) (lf 3375485) (lf 9224317870850037137422) (lf 113810124955787)) (node (lf 11363464596172608782356) (lf 9371873814539030609944) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1744981) (lf 7527091336166825705524) (lf 1744981) (lf 1744981)) (node (lf 1117027414004367540) (lf 891803990382395425) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 30238650343447) (lf 918844288233209928) (lf 7748542320551616135190) (lf 30238650343447)) (node (lf 12685107357) (lf 927843788289327132) (lf 12685107357) (lf 12685107357)) (node (lf 14564384981) (lf 1144026468021420108) (lf 14564384981) (lf 14564384981)) (node (lf 139105067245789) (lf 1157540566243360838) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 990895282853224588) (lf 9371720687753653223440) (lf 1107994367903711282) (lf 990895282853224588)) (node (lf 127007486189767) (lf 918836589168787486) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523604047) (lf 9150666041026793046100) (lf 8523604047) (lf 8523604047)) (node (lf 3326223) (lf 6124994647185017716744) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p40130 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x297a99cc60b0b754cde1ad8242a66b1ee42ec81f110721f944848778a66717a43c85331951a072c638532ba272087c1f38a550c6e4c4a89cc233046e295289bc7a70d7916a61458205000616a40ec9321050d446e02580db00a2013c029817b040a076c14b932a8b530a4c14b828b0622076c102817b00a6013c02880db0032012c00180010b52002404e932b2272447c88d8287109e1f2c409818d0316148c18d9137061e4cbe32b873904da0eb43cf82c4a6574cbc99583cb07ba0c0c10f817106b62f12997c36126220f2c98e823b0fef2f1c0e58a548b530c442d487f6a62b0e741b047f78b260a2c102801922623d341f5867922321fdc15593149e9b006489245a983b60a5c188820502f6014c027805101b6012c2d48369239a4cac13a83cb07ba087c5e245a98222076c069859305360a5c0bd8053009e014402585a907d6118422e867908963d34995876f0ee20f741ef83030f22184c0bb85190c7d3d361b083cb07a20e8c98e876706161e422d4c5cd05160c44102804f022e08c400180011e9a4704143884f0f96204c0c685f10b52483c996c3e9008e0052995d31d047629ec0e58c56a6530c0c993c27504854c760b8931d02ed4c965ec81cb14b14c8e32c826ca64320ac98fc8d310a54c5698a912aa63b162c989531b80064c662179317a5060a1a98ac6530c991fde00c80030002449489882810cf2213c22587cb08ea1fdc07641cb846e163c0e55313846e072a988c2330742087a987c7f711ea223a986c6450cae19540248014a5874b0c422530b9122229a984c82d260f22fc47d5305a4b2223a981c6510c994c061f5907ea5ff03b497ec84725f7237c3fc452f8f6e17ec3ce45278a5e149c31052f98c9e193297bc79f0c9e1ce297ac6750c9910261f48408a5e71edc2ff879ca5e31edc3ce52ef8f7217641e381f110f6240c41952ed8006076441587d3112610ca47bc8a7117b237c47b45a98a6614a42d48621117a243c46048b9921e22e2975c90f11394ba6941928686230c4402882a500060004973d2e105090c4608a82310032005c1ba8311106f07c441b87e310ba0a42970d289109d18761858244862308140278051054a4b84188831d06ea005c11881150c3a4b961e3887b0fbe216414852e390e221cc3ef87e110f620d41e3861d03e14b86000824d03164b7e424881791a6205a96ec6310c520f941e885bd027a088a62fc7c50f86317c62b866718b9222e45f888aa5b710cc9418288a5b302441528288a5af006c96ad2ab000e4a3441452d3802a00d413f47db8fb6215a968c8550faf001c3eac7d70fa94b3e219928324d149e693c83f6a5971f6c4264d678fb6223265dccbb0cea1f043df83d907a2359c37092b2a56f23d43fb529da53e094a794c553008a06b26b3c3d1197619d43e287c10f7e0f6495b83d1197619d43e087bf07b2359c23a8f29048e0f441ef8333197619d43e287c12596126421a86871f023dc418c929d0066211444282511ad20fda965c3d1197619d43e087bf0c6218a41ec92cb0b754b3644287cb111e10ca6b4c7c50f8619ac3368d68a58b4b141fd4f29997619d43e087bf07b20f447948f3125971b9495952b5827a0052794cf3f19764b2c95a84df0c6218a42c98f290b754b2e33a87c50f821efc1ec83d1256f4adc35d4f2988ea128424c8e631e5200ac964c531258f0fec27392c5910a4b0e47a88a4a56b32ec33a87c10f7e4ad26b3c3610ed9224646f889099771f043df8cbb1ace4ad693a876c9e730c6417b4d679ace32ec95a86dd1e714b0692a88510f9e229c27252bb8112077400d80be901b23cc4064d6799761f043df83d907a2359c95bc64325654aae0ee81d69ab71a6434a8d5a9ad719746b54fcf884e3f1e01b80149f130bd495784e4915722fc4554ec191a622a26b3d2ab19764adc36e86e11f66091c1e883df066618c431485bb07d6164c3e287c125763f3c7e38fbf0d0e10d46b38ec12561359e7e787c50f7e18dc314855f1f1214c46b18d670d263562760c5230a6a10440228ec0a57f00cc12852bd854e0a1295dc3191f9d4ae609c8014a56f32ec95ac7c10f7e4a9a959c3610ed14ac627382f7255f22ac45f886ca55b00ac1568252a55732ec954c7c10f7e1b94953d2750ed14a9647a8866a54713bc00a415b83ba006c0ad52a184a24a7e422929d8f96219c17b529b90ce23d4017884504a14a6601580331cd94a5e18b8ec4a52b058c00a529391a621aa948c431251f001c448928d91be1f32945c125006a026c0845289a4b2093a67dc70d19f54a1e04c8430a4a702649295285813649b2941c855250322fc44a527f812e10ca936c041002932ee3e087bf0c8e19c433c92750ed63e5c31886290b76164c12383d107c60b0432486470c823b8c7de8097054e32ec21988950fae21549364cbb848e1f143df83df07a211d4240847d1cf23e04020927708223f042a98ebb06720c8465d8693197d49f623e927b88660fec93cd265111d49de3e187bf0aa21cba93ac3d107b20d82679c7c50f7e33cc67a8693086549ce01e8014a4e3026c937c035002949b692a8fbca4d7026c00a5269812a0a22933c8550511499647a8884a4c7237c42852618aa613f292fc2a724aa4976129925b909e496647a8844a4af11f41fd5255812a0a9c144525388fa10ca928c03304a5) (ReplayFast.packedGroup 6 0x74c0c58be7904e2f4e47a8812906f1ed43df87c10f8629cc5388a6f0732149e1b983470a15087e02580190462045c08a8051009e014c1028167055205ec06d8233043e08841d586250c4e18542938a9b01c22b7a29cc7090e1a2c3a293c04b08510aa60bd80db046e0714989856b0c4a18b431b858b0b1e16442c28221178e305c60a8c1d16521eec0b48be7068e0aa418885cf0ba2304460f838d07ce07fc1c780cf17a60dbc285c301078e21c4481887a86231eec28688b10fbe230c47486210a721cf2154c2e505be2f4c992836f060221c43ef887b05520f1a0b3c20502f6013c02880db0a161d2c0b383cb07a630641b2911a82cf142c188820502f6014c0278051022a045c11880db0032005c02588370a4e29545fe816720a11fde2c6874682cf298400c801700961fdc82b81db0476295c0b381730b0e41cc52f8425073a0e7c89ec0472645415e3a581db02e205e409d8587210216942148a6b0c4e18bc2de47f780964cec02587f6a09b0764453882991be20a23fbc7f704892ff6025804f02f620dc1028053002e0064118811700a2142c2938bfd009e0f243a5836914bd38ee9ac80d297fb012c02788371c764d6c3a58bfc9c77013c3a58245052e2ff61b38a5e8b5318b4214452782f608dc98993570b1e16a41e4874b06d22ff2285c311040a05ec027805101b6005c2858527079630643ab8a5504ea41ca3abc357266d149e2858311040a05ec029804f00a2045408b82310032005c02588371c76149c9b08a550eae295c122905102cf0dd40b392e314cd1d5e11d820502f64d845308a5b0eae004c0ed813b02f2161c8459073209a109421486590c5e415632686dd0a3941361e683c90ce20a7271cc4d70db1149e0258017003208c408b8051009e014c188850b02f620dc71d83c9040a149c530904d14ae09141ba913d20ae38e4186905514ce174c9a55055a68a1be482a93358ce21a3289ec2450616421a826c04f009605ec41b820500a2005c00c8231022e014c28583111c76149c52a823b0096013c0bd8837040a005c00c8231022e0144029850b022a0c4471d852703b605c452d8757a0ae41348278205125e0f341e4817b053a19c452f839d073e1d5c52e93250c9a0c6c15586570ca644f2293c3cf03b605ec0e293130ad6162c2c785910b0a05dc5e38c17182a30742e987bb04762f4c1ba85269c7708140bd80db26be4d8452a8e3b26c208ec52d837126c60e2c99a8a70a6c7392c1728e4707cd4d8611b9356a6bf05ec2d48a550fee38ee122933b1c7638dc826827307ce4d6e1bd8a5ea6770c1c99551398ce21a2a2d4c1db02f64c4c99d856b0b16163c2c8858517a6305c60a8c1d06ea174c3dd852783e220cc41a87df0fc2230c45985270a0d142e102817b00a6013c02880db0032005c02585a9227204440ed800f01a6034411880db106e1fdc1e7935714aa29849ad813f09be08ec52d8371268a299c2e981f1106a1f84459850aa6b7076c9ad5357838a4c4c9ab815f0b1e0dc45f3535d846e4c4c31b83e6a6b708ec9acc4d102f2161c2145357846e0714989815f02c2163c2c88be7182a30741a385d326ab07c41808835269b23b443953498dc2193299ec40108414cee11b934d038920de06d82332676087a2d4c20502f6013c02880db227216a40ed820502f6014c0278051022a08c408880db0032005c025933d079e20dc99d8a5514c24d549ab80d901a2002404e9348a6af08ec52d875714bd4d463ae85be8eaf0dc41e4838f06d20e743ab8a5d14e20cfc977483783b6071498986250b16163c1108177178e30542e9823b17a60dd441b533d83b605ec60c935114aa29849aa87f726794d560b9817126a7161c997c23b265e03629a8c1db046e0714989934d0b16163c5e98c1506ea4b8e2e9883685ff4b8c17f534f8cb219329a6c237262618dc2c5858f02ee2f1c98dc38305ca0f9a3fbcc1926560df498d45a9840a05ec029804f00a2036c02585a90fee44e61e583d322711fde0ed811101a20274008800901b208140bd80db0fee4d2499e534b83e220d441c87e10fca22cc484850d0eee15dc53886f514dd4d261e6817b268e081406d933b14aa298452f84d1073a0e7c99280e114ca09fc13686590ca612ba9a3c23703894cf660c933d07ae071452f837b04891fde0ed87f6983308cc10f47f782f64c74183820501b64cac99d87f702f64c74183932b079a09fc60c817314c24d162c3932f89a210a260cc3cd02f605b4989858509f21894316858f0b76305c5fe8c1518320da41ce84e1265e2fc48f5831b245d4d0e338864ca6770f3c06d822107420eac312861526262a6656a80e115314cae1b0933b043e4c6e52f81cb17f916a6102817b009e014406d82970b520f2c89cc3dd06c2087c88dcbc506b6297a2d4d11b05260a5c102817b009e014406d804b0b5208ec89c932b038a29541d08a7a8b53090c2d4911b040a05ec98d533f8c821dc298dc297009e045411880db0032005c025933d071e0f3c0e2931b267e297c5318a5b073a0e8c2eb837114ba29cc0f8833f0f6e4d0641c83c70fca21fa99fc3cf04420e84305861515a62b6c2168ad4a637012c06d804f052e4cf4149828b0032113499f9131263611d4240912b0cea194c15c87a70d894cfe025827ea67b0d8499d821f038a297a99dc233046e)) (q (ReplayFast.packedGroup 6 0x4a940bb8a9917b11d6e0bd82310222036c3ad92a507464c4c2c2858f0c6a189498d80090022304c834531ba62616142c8858f0b1618d4316930d048a41a4069829b08d210d41dd530da0d24b8e11d80d0a54b4c4c2c2858f0b1618dc31a8625046e07140af8177263641a406880090022304e04e8c11895a12c4328840e8eb705ec989858f02222f641d6875a97b3304407080df17b1304660980dd19a91d6e0bd93130b1608dc0e2815f02ee1d6c54cc2df1531057e11b81c502be0914172935d052e41a23adc17b262616142c7858b0c6e18b43128237038a05dc98d906901a20024008809d08162a643ad84f726a213e254cc237038a0c1c9ae475b84e646948d0918d0a660a9466c4737a5c60f1a110c23302f6036c110873707560e843ad804f15312f3e39991ac97931ccc98687310c961b8c00a84050ac1088630a8220978308cc110440187d2100400a473782f6036c60c47338e66190c39b4bbf8caa1ce258dd057106123ae3db87bb1635217e3f388cc90bb0954198475b82f6036c025875b07963062409d2a51025209e3f088ea83d707ac3e5c6211066240c461475b846605ec989862504410eee6bb87bb1ade35c46b9831f8b8e11520b3d34103d103260bd8053009e014408a81170462036c00c8003000208140b380c907960f4c1ee8c19063e28ec52a835d14de1eec0e988270f96204c0c683bb03fa141e2e285e10bce29ac53384558be2141a1ddc231022e0454028804f00a608140b380c901b605ec1e58c19063e29541ae8a6f0002000c00c835514b60d3c52e81d3104e1f2c409818d0ae20cf410f8231022e0454028804f00a608140b380c901b605ec1e58c19063e29541ae8a6f06aa296c5308a3b07ba0f4c19e80190096000c000836f06e6295c53881d3267a17b44138a6303fe1f2c0638813031a15c40b28a670b9e0c420b2c92f07b60f2c06d858702ca00541dd933b14b10eee12b82be863f0f741e9833d02f60064025800300020d5c1ad835106be2c7c5e38bc317822f3c2c781c702d62f2c2bb821f06de2efc0e9933d104e2f243e585cf10260c440c6421f8f760c0443887df10f623a41e3831f0e7903260b3820500a6013c0288115022e08c400c801700960aa410f8a3b14aa08d442e83c908aa304422a885d07920814027804b002e00641188117022a014402981670552087c51d823514aa05bc533823b14ae0324531885f06ee0eec53885ed03fd0eee08880c90096013c02980190462045c08a8051040a059c154821f1476295442e84550476035404e81f502de299c53185cf14ae05ec001800107760ddc52f81d314e20e8c1cf882714e64c943e580e1102629940c685fb0a0e29ac303875b0b7d0326102804f009600641188117022a014402981670552087c51d8a5510ba0f2422a8163046a2984497817b0bd607fc064801526b22994200804b09a2108a9acc3cd01c24c9412b827ea67b08d42f580cf03fd115642e83c9040a013c02580190462045c08a805100a6059c154821f147608d452d933d03fa17142f385eb08aa299a99ec04b003208c408b811500a2013c029820502ce0aa410f8a5b048a21741e48205009e012c00c8231022e0454028805302ce0aa410f8a3b046a4cf4533935903fe17142f5845588aa298a9acc205009e087c02580190462045c08a805100a6059c154933d14ce217451d80cf14c6173c22ac45526b1141e2b684e10c42141c9adc8c31163240c4585359871e000c0008a5f03a60e741d1882714ba29cc3e5833f0f6e204c1e3818d10fe15b42fd88c98fca23243105357873e297a22ac5cf10ba0e3c10f804b002e00641188117022a01440278053040a059c154817b000600041dd8a5f03a60e741d1839f104e297453993250f960384409818d0ada17ec38686211182230c3f487df121a22643cc84552697169c976533d90ba0f24102804f009600641188117022a014402981670552087c51d8235125e179c0b281ff018e005402580190462045c08a8051009e014c10281670552087c530858710ba05ec52f839f264a4cee0708a6509964cf2608c1fd0bd617b411d8a6314e2295c44dc37711352176102804f009600641188117022a014402981670552087c42e80db1821217e2e7885ea65718942564c118096013c029817b14760e14995485b8f821f0c5388a6f0ba20ddc2bb850d052222cc476885a90bb012c00b80190462045c08a8051009e014c10281670552087c52a8a3b14b6304442e9337046a07f41f385eb0bda0b945318a7114ae0dcc44d485d840a013c02580190462045c08a805100a6059c154821f1476217499bc38904892ff62b585810b1a161c5348a6f14ce0d1c2e883109137175442fc29108b2217c465889a90bb08c408a804f040a059c02580170032045c02880530552087c52d8c11147608d45308a5502f604441f382e505da0b7c52b8a6d264a0dbc3de80e114ca2ff460f81ff0b8a17b453882910ef6217446d8906983f08d40fa8c1e97fb1ef41b78003000217bc309860d14e629a41cc869517fa0cfc3869323878e4bc4971c87920af243c4864c1f8996296c31f856b0b0216342c38a6914de05d45338347001e04ec18880d50b8e29ac60ec4350b75304600c800300021ed43df87c10f8629cc5388a6f06e60d1c18088710fbe21ec1e3839517fb) (q (ReplayFast.packedGroup 6 0x29ac285885b0eb708ec52b4401870a08d43ad425b8802005412d8048952b132c3e187490dee142c37a8a6714d629c43dc831e8eb7179c0b781fc8a1708d460f43bb8096006408b811500a2013c029822102be059c064823101b60eec10880df152a2a742b586370b0216342c38bbf156232cc16f82350a162b1c587833f043e2b641b6931a8a170b7c11a818915962b143dd83470a160c7c1f383111592173c3ad8ac095632bdc6598312953b0b7c5588bfd153a25846598abc99a70fb42b04abd846a2af45638b0f15b20dfc1cf83e70f7e1ccc58987091dd92af60c48acb0a162af43df8acf0e661c1c7764abd846a0f9c1cf8abc983f1784745450b868e1eec1b6850a97fb0b7c11a8cb315860cfc6698bfd15f61eec56a837f07ce1f0460f8afc99a70e7c56a4ab1956225845dfcab5031232cc5554a9d89960b7c3e1874917fa25843a384270db60eb41d28bbe952b03740bd823103d22a542658bc90ad618b42c0858d0b0e2a8c5538aa10f760d1c18f8311154a173c54e843508d6033c1224c1f86e6142a1ddc04b0032045c08a8051009e014c110815f02ce032452d83bb053e0b7c9ab8cb314ba307c5fe8a6e983f057c11a8221009e04541188019000600041a38c1f14be03b41bf87f907ce1f3c3e0881514e206341b98571043d32ce16f825504fd307e1a387bb046a297c1bf83e70f7e1f043e28a7314e229b41ca870906e61a4c39b92f297fb08d43e1933707cd0eee52d823502f608c408881e9264a0eec5e4862d17fa29c41c681fc9793132c2144a63921a243c47f4a3d86fe20de11a81fc8a0f0b9412243bb94b620dc11a83bb14de0d1c283856b0c4a18b42c0858717fa29a45338a71071a07fc1888c1f0b8b173c99e8a628a0f08d452d8837077629bc3dd84cb12c229a42e28a3d0a0e18fa51ec5ef0c2629cc3838a3d14be28fe11a837f073a0f9a51ec399068e1eec17282ed14ae29b41b7869526452586265906e8b8b296c11a8837077629bc3dd8347099629a42b8896114ce0c4418f85c51d1629aa4b0ca6f14ba29a438584cb046a179c31f8613179d0eee265858d0851059e11a817b0462071498981cb02d205ac0ae856b0c4a18b42c8858502ce03741dd82df147a258442ec3a510b928f61bf839f26b9258669f81891ae10eee1188bd919ae33644b08cb319be0d1c3dd8311063e173c66d8cd3055310d40f5d2a50b75059e0ed82a882bf08840648053009e014408a82310032005c0af833d02ce07ac53e8bc716820d5c1af8211188a0eec63741eb867a0d541ad835d155a29845228a3f15cd059e0af83db07960cf411080c902f6013c02881150462036c00c8017009607ac88a8a55147a037410880df14ea2a04997816706e229dc1a6835914f20afc16281890ca61ae4542826b0b0218341fe85670012002c5e4532f89960f7c1ed87b70f7a2a3c54486b90dad44561ab824285ff0f4c1e5836083d7057c11080c9009e045400c801703d60bfa51fc21107770dc43dd8166863b038406f8a5885ff0d6c1a7835507b60f2c19e823101b609d488a82bf054a2a5c51f8a95062e0c741b882fe83d7057c1ad83550192044400b804b02e205e4007934501a641a20afc221019205ec029804f00a2045c1188019002e012c0af83bb14fa2f1c5a09313042615ac2c5859118ce31bc2e987bb03d50eee0af8221019205ec0278051002e012c0e58a5501ba037c53a83bb15014c6e1cf83e6a61b1b7432643bb82f6072c1dd8a54a5c70b7414e43bb82f6072c1dd84cb074a29e40c48a850b0241be1fe8420877705ec0e583bb14f641961bd83608777091416e83baa09722141fc4e8b8c0e18fa0f4c1e91c7538e63e28e3895d718a431583e69063178c235475b8c0e132c21a875a8db31f1436c41e981c2037c992415f82be08840648053009e044400b81e9001e20c453080dd15364c341228a9105be0eea418c1e9001e03240888019002e20c457592e320952bae0f48831001e032400b8aeb02224b8a71dca6501ba2a7a418c0c9003220c488b4c1390f60f1a418c0c9002e41a40af81e90222003c0258e3a87773b448348ecf077507a60af822100a6013c0f4883114c2037454d8a91873e2b42418c0c90032445c0af88310192005c0258a9115d70c2c8374a9182e6161c088932e9063057c064801902e2445a3adc27f057212c2189c189158507a60af82210192014c02781150462036c00c80170eb6298452280dd0422084c06f8a9b15be0b7c60981e904762a420f4c2df06ea07a441888330fd21f7c486887b057e0b1412a86910d722afc57587b725e20c4c1e34c1382e23a2c746904b07ce304614b82448eb7057c11080c9009e006400b804b0eb6445c0bd811102e64d4c71f8e41060e0f9c83382df04e641941988317152f297406e8a968eb705c47458e8d2096091417283bb852e0f9a0afc221019205ec02981170032005c0258237038a4c4c312862d0c6a162c2c785910b0a1d6c0af80db07760024007801120d202748ca92a5234a304460952a589ee13e437285be877705ec1188111261a4c74122800b002604ec8ca9069234a034c14d8469182610d4952839d07754a9639991ad063614d46a74c1397b2102c1d291a10e6614cc54cd1ad0636353a0afc04b02f608840648053002e4c4c2c7858b046e071408880db02be) (ReplayFast.packedGroup 6 0x21e63e287c30f821bf43238686906720cc481881e90871f8c46c48258e961efc1ec83d106ce35fa3f5c1db051602ac06c8e4e8fa700d404047cf85361a22035c06b00291e7601f80148eb70f8c1ef92d285230ddc14846ed8d2e3ef2361c90312011b0647689048b8b1f9c41245778f7e1f0c6b687c51ad515c632387c30f820c2c37e453988d61a3a293c5d903e1100636186410d810eee049842e82bf3e4423e8fcc81eb3d940af80f51f2d057e3e287c10cde1a1a07acf6501ea18c43148fab01320eec200815e8a17005c283c4e70823001c45488d30fa110063e287c10f7e18c431486750d76190c2dd876687771f143e087bf0b2616847e286750d76190c3b3436f8c9e1aea0afcfc50b72057a1a1c651022d057e3a58e0f0f8a1f0c3df87b507b20f4477183670512368c6cf8d9d1afa214442985ff097a17543e787d3114e20ac27381d90e0e057c1cd8a950f390cf693188a685530194421825b91e61faa07ac3ed0f8a1f043df83e307a20d0c320864f0ca6194434386c11f820afc7868f8101ea32ec12d82a9002a04f475d40f59f023c3401983e307be0f641e8803d006a03d475d8e2d26ba0cf21a1c7c50f7e1aec3378f5e867b18dc31483df07a21c1429d83210ace0ce456382531436016c188c84d1ace0fe217fc5a71a8d0aa623f80311cf20aec7868f33062e4a7212dcfc50c6218a41f283e307b20f4404d80f11c9e0a740ff8ee306ce16fc2d38b85143a02ac653423d87c60f44021803d057d08862a98116843f011408b42138b4213920f4c7bf0c2618fa0e2c5e103fd05be1d0822482cf0e4419f83c682cb2d2c1bb8b8a82bf1eec2b885fb0c41045e1f48410822b134421040cf8a0e09fa064c3d10c520892029c053009e014408a811704620064025822102be032419e83df02ce059452a8a7d01ba037c53a8a81265e132c0b78a8304b615ac31685810b1a2a145458189063e29e4543834d0622173c53f843508d6033c11e416f89960f7c11a85e70b0e18fc3068a85031229e453d83d3262905960b280db07b60f2c13a82be82cb0d3c0b3831d152e38ec0b280dd03122a6c551858112c105960b3831d1c760d3c54b835d06aa0f7c1e9833d0462298452d8a6f0f76446c0b28a670aee087c1b78a5702de160453485c5062105be26589610a1629a418f8a6a82cb179c51e85e706aa0f4c11a81ff048a031c0b2416784620d6c0b3821301be05bc17f8c5682df0d7c1a8835b07be0cf411a817b0b1e071c0b5816f0996142c0e289611922320c64687bb0aee171c42d41c58312313c6258c530b8e15dc188416f85fe31620b3c2ff223503260af822102f6014c0278051022a045c118811101b6006402580c902ce295453e80dd0422084c06f8a75150207140f487b50f821f0c9988a8b02de21e4541416f82de3a520f4c385126208d40f484011506096c312862d0b022a140c4831f14f22a1c1d28a9d07ce0b7411a81eb03fe10fc21a80d4838b05ec53b81c50f6a1f043e193310a4e2a2a0e2ca7714fa132c11a817b03d20714541825b0ad618942c0858d150a2a2c0c4831f068e29e45438311074a17442e78a8d14fe0e3421a83e709620acc198425b9506132c2858961150e0c7c54241c594fa161c0e241e989961edc3de8a8f15121ae417186d6838b29f426582350bce18fc3068a85031229e41d281c507ce0b7411e41c5871208f20b3c23502f608c40e29313039605a40b5815d0ad6189431685910b0a2f1c4ae8c4518ce31bc63480df0f760d1c18f8c65062231ac2e782a918c503260af82210192014c0278051022a045c11880190096059c0f48a6101ba08441098a9b04b60d0c3da87c10f862ba45738e8d02de21e45704343870a0b7c11a8a9107cd096e16f8235155a2a4412d83e70f6a1f043e18ae90a4e2b9a12dc37f15a107a602580170032045c08a8051009e014c110815f02ce08d4064817b07760e141a186ed0c4a18b431b85810b1a161c0f482df07ce0eb41d2873304b62b1c58985392359096e1d683a50e6629720f4c0dd02f608c406d81e912662a8c5538aa103121eec54b831f154a2a7412d46ed81be084c118875b0dda1ed43e087c3121a29b44b08afb15fa2bd443cc57710f129b665987c30f7e1ccc5368ac7162614e47764a6d8f861efc52ec189159e2b2c38391ac921b05bc74646ed85be0e1411a83e7073e243437648eb8c42230c3ef889908b11bb61c2823505be0f9c1d6839f074a1bb44758ab10996142c2008ad903122b1418f8ac88ddb1bb4486c96115a91d6e10980dd02f608c40f4896115461004550856d0eb61ed43e08aa910f3174442dc62126b614323adc4cb0a162a9418f87b90f762aa455386f50e910d0e1c282350462216c16f8cb314ba0d0c31b85810b1a0f9c5348a6f075a1c2c5e7434386862f2453243439966297458787b50f7e1f043e187c514e629c45378a6d0bfe0e541a187090d264bc448687e910f20f1c1bb875a961f0b7c1c2823526ae0f9a560c621152a1e6255ec62125e22a5682b88c08ddb0b7c3a486ed0e8e09fc12c873890b708c408881e910b6189431685810b1a161c5348a6f14ce1eec18f8a9514d5096e12d843f03d52a5654e892f15292a761c2823502c607f254ac385046a07fc0f5809d086a08ec06a485b899625845348a9514de1eec2008a67063e)))) (q (q (ReplayFast.packedGroup 6 0xa74502c46b0d0d278e5028a2901ca278a65ec59d0cae32ae3ca8fa699231efc1f183d11cfa396c743847d0b4e39b432c8655058e3a0c3ca87cb0d2e33d2646c6410f8a1f043448fc498eb169c7684c6b8e9a373a631c6410c7618a462286510959318666a8dbb0d2a36da627c6590581312e5ec8a208ff3081401480ed000e4a343fc4c458f8a1efc1f183d108021aec32982be984f08b40a38349036d1bbe377864c983f0b9c0994bfd8d3610bc94088d4979f18243d94bc98c1e157a5dfccbd19f633ba5afc31904a62d4692d82828387070c0ba442589b60bbc09a4423884618d42124b0f89a2177431f4afb89b204ca573c2e705392b760d681a7006e0d5c0e64ad986f21de256ac66f0d892b2e01e8104959308ac25c80e512bb18844ae82148f6b0dcc3dc82cd02cf059c3da8ac58f7217443bd4aa98dbe0fb409d851709f52a6e04e8444951716140e44a878c7618c41f183d9053a11bc4ff43118622094250fc6550dc649da507c09d01a523661f280c89013232c404411f85b6131c08f489d8aa6069243dc8d909fe1bea41cc5d906f220e23f4c6db0c991ed6361887a8eef1f143e086410cb21a247864487a4ea121a2cecb8d0a73303c0e78da2890f18c429c83e90f861f0431484870b3a16f436f92a30df5167624386310a720fa43e187c10f7e18a436e87690cf21bec95185ba890f121c3e087bf0dba1daa243c63107b20f940ff87bf0c760f8c1e88aa51b46121c09980c9143e303c0e78e411cb602b406f80dd03fa362c55082c509322a2a243c7bf1b4618c41ec83e503fe2a9429c86370c520f7c1e884871de2167454d8edb0b423b7c40181c904463a7c56e8c0f02fe06042bb8a871b3516761f4863b0c62283a243c0db0f7e1f046d783790bb2368c1f787cb0f6a18a41f283d1039e303c111880315523ee43bb85a30b3a23fc7d487e9093622746c584bd090d2aa61f4863b0c62169c2d28f93141f126c222844b0ce611ca401c3e9027a1b7c9304539941e027c29c83d907a20d844018ab0954b1efc5c648418f821efc31886290b7e16ec33886e50ed11f9e3f388408a73283c04f86310f8a1f0431d85391ebd283e31883d907ca07fc3e287c10c760f8c0998aa9014227fc21b843b154a1a241f183d1058a18ec1f281330f7e393c73c8fbd0556283c5af80ab194527fe3e287c103fa1a3c4ff4ab18f961f0c3df8dad0cd23182401c63b0c6211ac401823b04012aa61f487c50f8218ec31b83e307b20f44050829d0ce61a1c21b8aa5058a2aa432c840d04d209dc2144aa987b20f8c1e88361053a028433987c50f821a1c21b8aa5058a29b45504aa78cb209a2552c7c50f7e2a8e32886ba95431efc66849ff8f7e0f8c1ec8e4f053a2a844ea80b713fd2a8605680af16a12a6e31d863108d6200a54bca9104c92a5611681b7106607b2548c3df07a20cc432b8334907320e40f64a8f920a1f863f088b30a192a2e31d863108d52a2605b8e4e926708bc4994a878aa20cd2541c6df0df52086476882094ff067400a4a77807e1d6a45ac22f036e048c402c82111da20123f2c7e5116907c611685d906f207c441cc8390fca24243bd4a6f85563c423e5c7bf0f8a0f641e887ca90eb243c43a47cb86c236a20f7c7cb03dd208e465882294db3d941538efc8f3b027c3ce419b83364c4a0f8c37903e1299e09d84f894bb389c20c8f4894571f143e0868892c3188408f87e3118d257641d88c0900f188441088ed11891f8e3f188069077243c41d46c18d8222ca499c1b7106607c2498c713121b219c46ec8f511b9240613b824291b31f0c3e087bf0db61cbc39886fd0a460c3c17c84e3255e0bca454c7c30f7e195439848798f861efc1ef83d106620ccc36d86550aba1cba439c251109221c694982f290b306e409c81a8906b1684958480390063d7a405c30b0485200e18588788fbf0c2c0bb45279e7e4a5c78b42918c7618dc20f42118fce202a0fec7c30f7e37743e28ddb11b21efc3e18ddd0f8a376c0fe86671b6108063e187c10c6e18c437e87030dbe147a0fec20101461efc3e08ddf0f8a376c0fe804b00ee28ac11882db098e048c40187df10b20844690823b052232aa108c7bf03fa01e45798077042228aa0fec20101461f0c3df8ddd0f82377c31d863707ca0f8c1ef8527145604d404d81fd173e035c2ec8379047634841a38825028205144804825845a4d520fec3e50402209431883d901963efc0fe82448a4f0804412863107ca0f640888527047603647df81fd861607f2293c7c50f7e376c26382db0462080405187c31bba1f046ef87b50c6e0f941ef8d2106e60d1c1088af3039a0504180887110e61f7c3f0880310f620d408f83c71152149c5cf48a981b61f0c3e087bf07ca05ac0648703184e082c77442118f7e18c41f283d9042205040a288a884231f0c3df8ddd0afa0d1c3e08ddf06e61f146ed84c705b608c410080a30f6a18a41f283d1060221c43ef8803103e21ec08f81b3078e036c0bd8211044e309a100c82507c60f6414e87bf0f8637743e28ddb0cce36c43348c75121a28ac412863107ca0f646558e4f1f7e02ac5cf861d0401243631d83e507c601dc09b4901839a2bca479c3190aed20963e187bf1bba1f146ed87c10d1e209411d88d98cd231d2412c7c10f8a21e43438671104a3f42454c1fd173d) (q (ReplayFast.packedGroup 6 0x26407a83d907a20d9c32087c50f820f8c7e286870d121134145828510aa22fc44a842f1ada313c0af40f58ca6193c32880f51db63c247d38f7b012a00cc144884f11ea211412983191e5d03d632087c50f82026429c80f50d0e1a24226828b050a215445f889518ea4a1a07ac6310c5216fc29c80990d220f641e883670f820a2442a88bf112a3b8c2d38cc9259e4a1c6d086b7089a03d229cc0990ca2193c32986410f8a1f0478d8f911fa600cc7e2868905160a1442788f5108a094c18c8f40887f0a7c1ec83d106ce19043e287c1087e1ddc04c85390d0e1a24226828b262e35b23bbc6310c5216fc7d48f9d054e35ac7848db10f9d14e621f86310c5216fc1ec83d106ce18ec29c8fc51f7a0a9c6b587cf0eee12aa3e7c7c10f7e360c6c5874d1b1114e604c843f053e18c431485bf07b20f441b3828b1f8a0a1c42a88bf112a35b404c85390f7e10b46d186991f7910fe32087c50f8210fc3e7865107b20f441b386310c5216fc31d8637083e3f147cb87c50f863b8c2d38d9d1b3e199c6b945398866169c771443f853e1f143df840118c618c432087c10c76281421f446f81324c6221fc63107b20f940ff86290b7e0f441b3863b07c60a74237843f0a721fac66d8f968fd72e145448d7c8a7318c431485bf0f82329c6548cdb0e9a3ea221fc63107b20f940ff86290b7e0f441b387bf150e2a9407d85391dc507f632186410f8a1f043df83e50c7618c431483e307b20f440fe80db19360b1450087690ece05bc514809d087e10e409981ff0d0e0a744ff87eb0f8a1f0432087bf0c8628043b38a2908721a1c64d8fbc9453280465d83e303fa036c1e88c9b058a28a404287c50f862d7c7ce8f09055619641448f7b109e00b424188f519ce33a4442866707ed28061f181fd01b60f4464d82c50c821f143e083e50c7618c431483d906ce32f43448d71013a04cc0ff8b4b096610dc21f865913fe3ef463582ab14012d2e1ec80db07c60f441b382c51f7a0aac6b347eb85562d2c5068a070fd62d5a506c693141a037c5f04b4b99421a4c64f49fb969602b44fd4d718c821f143e08cbd0d1228a47cb4cbd83fa036c32087c50f820f8c1ec8d7116be027421b8cbc9ae335c41ec83d106ce07f406d83e319360b146d78aa11b76359e6b38cc29b771f046488fcc9b5f326c0fe82ab1ec935c632087c50f8218c431483e307b216fc21c809d197b1a1c14e4c9b83fa036c32186410f8a1f043df83e50c7618c41f183d907a2194c6318c450d6e027421b843f026607fc3438767053a0d9c4ff8c6b1e1a0a94500cb530fd62802635cc6b054a326a635c7c11ae23c6a514c1fd01b610ac6318cbd010a190c32087c50f821efc5148cbb0ece164c6358433112a22fc42a828705120a2c15586891f7931ae240847f1e2219647c34a2987c6036c1e882c5085618c431483d906ce16fc5148cc31b060aac67d4a29885618c431485bf07ca036c064848119f6301c0728cc883fb19043e287c103fa32f46d7809f145231aa6d8c63b0c52194c32c84aa945336bc04f809b145136be0fe8cbd0c821f143e08e73086e1a1c73c4d71994e1d346544cbd88ea19043e287c10c7618a42158b5f013603cc6b884ab0cb232f26b8c6410f8a1f043298cbd997a1a246d74cdb9dc6169c7e24cbd810a19043e287c107c60f64145829d0d0e113498c4ca390aa0a1a5afc63b0c52318c25841fd8c821f143e081fd1cce027c5af8c6b8d123e5a5afc09f0c8619043e087bf07b20f441458b5f2566027c7ce8edb0c620f641f2809b03fe1efc31483e307a20d9c2df8fa918d60b0407e8cbc98d73ea431886290b7e1f0463587951f4e195c78482a7192333243a68cce98d71efc3e58aa10d2e362a5afc7c50f7e194c327865108023c247d38f7b053e00cc5af8f2e8ddb0c3c12941fd810a190c32087c50f821efc31d86310856336c3448c91013611bc6d88c6b19761d9c2c986ed03fa4a1c44a88bf10aa0a247de86990d2a3732376c63107b20f940ff86410f8a1f04344808507c60f447718fbd0dda0a7c16092cf0cb22d6e23e8f808ddb19043e287c10d123ef421580850dda328c6b892cf0d26393c05b8b5a9ae31f1434c869515122e8a651c6410f8a1f04344863b07ca0f8c54381371e1a323613b82408ddb1f141438855117e225421986ed0d261a6465046ed8f7e1f2c3768ca298d736c431883d9013619043e287c10d1218ec215846f0c520f441b385bf1b7635f467d8c6b1ace03c46b84c6b8c821f143e086890c7610ac318846f03fa31ac6464dbb885618c431485bf07b20f940ff87c50f7e3f1477185a71b0636745c28da3194e1a4c05b8e529b63026c32087c50f821a243df8653080203c46d7cd7119763c326b8c3d907a20d9c21586310c5216fc1ec83e503fe18ec2378fc51ae23b8c2d38b850fd628726b8c42b0c6218a42df8c75194d324632087c10c861efc1ec83d1256610ac63183d11cb618c431483d91921336e32186410f821efc1ec83d1256635c404d8e5b19b610ac318862907b20f44648c3670b7e3a1c64885a71b0535fe97482869ae310ac514c63b0c621f143e0864107c60f645144d6da50e10bc67d8d679ace35ae34c86970f95359e3e28aa10d26332a67dcee50b4e3f3267ac42b0141336e21586410f8a1f0431d863107c60f64631809b1453) (ReplayFast.packedGroup 6 0x23660cf86430c821f043df85b70ecd1fae46988e08eb7234c47c419f80e2036c32087c50f820f8c1e887eb0ca2196432a82c7033e148c537875b04de23643858f1700560244127884511ea213c142828b0d123f0246cc7eb0caa19641ef83d106651d6e03887eb0cb2194453780db07a20f8c163865507be1d6c199927516bd1d6e03887eb0cb2194453780db07a20f8c16383ff1869067e03880db0fd619641e883e30ca20b1c32a81fd0c8a18dc31483df07b229bc3ad827f0076005446c8bdf080e158c0cf836116bd2f7e03886590ca229bc06d83d107c60b1c5ef807101b619641e883e30ca20b1c53787c319de1f1467683ff0cce33623adc0710fd619643288a6f01b60f441f182c70eb6100c61a475b80e2036c32c83d107c61944163875a8fd701c406d863b0c6e18a41f183d1188a194c32b855f058a1fac65c82ab187e120c7c6870b04ba107c61a4c3f80e2311432986570fd632e415583e307a2036c16286290c7612cc31b841f13fd1fae31486310c82191431d807101b6311432984b303fa18dc32b855f07c60f4416287eb187e112c3df86430f8249d43b485bc8fd7195c32987c50f861efc6f48ded1bd61fac7e587090cd2356412e8c78997332e47e54c458c8619043e087bf07b20f4495983d907a20d8c0388c450c9e29bc06d83e3058e18a431d84b303fa191432086310b7a330c2258c3e986b1f0c61a4a298f8a1f0c5144c458cb60f4403880db0c8619043e087bf07c60afc6318c4524ea1da46728cbd19be0a940af4ce58f7e190c32087c124ea1da41e883df066618dc314855f19c92a1e3e287c3150d33963e187bf0c6218a42de8d9b1b2e351464d87091fa5316662c86691b0d32f67c88cbd1fa5337e66f8f16998307f432283e307be3f1c13f4cab83fa191431d86371f9d310678184831e212f7e06d87c50f860f9431d83e319ca33b46778bdf01be282c3ad8667026a01dc66c4c3f998232ac7c34c35986a30fc6208667186d29be1528a6e99bf3c0c2988f0a99b700b49644cd587a20f641b34ccd87f6332e932884e998312042418f7a997b14c47dc4cb99f0e14c47d64cab88fe3e72650c6310c5216fa64fc7c51b3923461fd869b11a2221a552caa5189d31863e287bf18c1326e3e087bf1b2a366c3a68d9891a3237c4684c91a51e10ca63ec7950ea131d604492aa954b19743308aa498df025c635c5a7086530d63e287c31869317612987d5800e1f544254c47988e31ac7c64c4798ba311a3f5c7c50f7e1fac6724c6b9efe14d47574c5d8a6214ec75b4c5381324b3a038c7bf0c8619043e092a700e131460188bbe96b71efc32186410f824a9a293cb5b1d46149c18d8ef4989f1f143e18c5f1b4a19b46ba4c479f6e14cc76246638cc61c4247bc75111ee139a3adc7c50f861d6a61fc6690cd6337a61ec1b114f930d667b8c3f0cda3372188c53309cd01c603886571eea0f641e8836706221f2c548c7951ee11f2e3e187bf0f9619746d6431186223d92467cfcb0c6e18a42b388ce8eb733bc61e866919d9199629d8bbe81eb1f143e18da50e12352412e866518b901c618880f50eb60f8c1e882c107b20d9c0fe86450f8a1f0c3e087bf0c6218a41ef8c47199e33346658cd10e9a19a43338cc9186a33042de827f00e20054279813d15221cca623c31114d928166b587c50f7e361434a8d8a8eb719541f183d105820f641b38ef11f9a3c6c5028f9100661f143e18ccd1996495433492e081eb0f8c1e8831105820f641b380f50f7e196c6238e870eb639f2623c1fd0c8a190424d80410896043c96e801490af215c3a8887711f92f861458286977f0fec442c007110a23d43e4415f87a20f7c19986410f8a1f043df8cd1199e32d43a68cc9086a1a1c0af4b5f8f8a1f0c3df8cc319a233346658cb50e121a4c7e5475b9cbe3a0c153879519a10c4607a875b06212a2647a904a90a31f143e18a891ad235443348d528eb7190432281fd0942112c32983d10c9e0f7c19983d906c61f143df8401053e190c3e187c10c6218a42de875b16be3b2c77a926910a2237c43482f505f21bf4789475b8ca607f432287c50f860f8c1ef8d491a9619a43338c471a7e1d6c13f807125ba01dc0834b5f8c9e194c0fe864516b600f495a4b5b8a4e0c641908ea696970c6494e43118ca619443278e5f1cda4a641884aa58cbe31ba544c7c50f863144629866718910c4672f8e830f8a1f0c1ef83d907a20d8c7318333063235246a585770cd2199c3838310950f358c62686691ac928a663d8c7d0cce3192502cfcd054e3c6a34ec7950d39280629d831b1ab11c2e3e187bf0e1527fe3e287c319d2339c3338cd4919f3e1c75e8f370a760c6c6a247eb9bda1a546f4470b977e1c2c384870719711c2e3df87c3177e15dc3858cf08f9f23d446747779a92352c3348c468a731c343a8443f8a460fea0afcf0d1f820c6479940f5887e18c431485bf07b20f441b387c101ea057c7d4853919222a8229ccf9d07c60f4416082590cae32ac558415f81ea0f641e883670c821f143e083e30132057c29c86870d121134145828510aa22fc44a842f250e35b467d85a7058211f432c8ed68a73057c07a86310c5216fc1ec83d106ce0f8c29c86590caa0b045508dbb0f2a3f0229cc15f01ea18c431485bf07b20f441b3863b09561f3c5ad8fbc82bf))) (q (ReplayFast.packedGroup 6 0x848554c4f8b46313a6d7c0e71b5b067c42a4da58822138a6d1c02f0321366e190802f04a51db63ed82848ed71db4323876a9b2f0aac1424d8b80820114855433d867a0a126c3cbd3032135de18c890e907f20fc1e34d7588ea080c0874d718b2610ca6b6c2a50056094a6b4d25d0509359e01983f89acb1c4433682509ac7006c3eb4d59854a0a126a9c41907f1354618589009a9709bc1204d4984ee08fa6a2c29f1a7f21541424cfb920209dc184826904d60e941f34cf783620064011818f102e1f42678c7d710da0bca677c34f066933b6182932699d3135409a4ce78b2205d2672c3070489337e3d286ba99b3194c1598cc184e609a265ec0190fad32ee01883f8995713346554cb98f261b12655c2ed0db1318e187826c98bf10cc62cc52308ea045a627c43326162332622d30b250d310615d8268987f02642d188cd114e4ac4931830f05120a7c1364c278dba1dfc3b740bd8042044c00b87cd0fe602f246fc09911bd307e137829f04d12fe6145824497bf19d41f4865126192b261cb8ac8979f06e40b949179192245a56cc28705ea2a261458a0d85f20912481c70707f123d600c88ed95121f22465c02d1195204e1798813031d237e2d1843311b70bdc469c86f112d23362d184e6919711fc1fd48c78d96210c46048c58d322832412c371104921761a7885c91870fb495248bf845a4bba0afc03102bd20e61168838863b0c7471d48838af2309a43bc7b915b107b611681ec8f331edc3cc479b8f6e1e6a3cbc7b70f2d0476118811c8e7b1eec39e41238462048a0dbc22f036d06ce11781b2836b08bc0da477b8f721dea3bac7b90ee91de63dc87788d971ef436548659106219241fc8cb107d1f6643b87d890df21dc437482f90ee20ba40dc87710351fc643b87f0905b22fc4164819917e2062408c8bf10211fd645f87f48fdf22fc3f7489f91b6227a45dc8ed117522ce47688b2803b240c00e489992062262415c8d31055203e469880e8fe7237c3f947ed91ea1fb2310c8cd0c412306463862090ff2314310487d918618823eec8c10c410f1e43f83c68f8f21f41e3401d8fba0072003c7c7000d1f663ec80068f931f240034bc58f8a01c43df86ba824308c40904215845608525afc7bf179d1fde3e187f696b708e460f4afb84722bea545c23715152a6e1f58a9a95630dcc562411f8462047a110c0450441299e1f68a66822b161c08a41c5846a07120b7c23302dd20c62688830952f1f049994137847204da098c239026104d611c8134826708e409941fb846a07ea0fcc23503f107fe11a81fe888f0fac22342278466089a111c23304451b5e3e286d68dab1f1436a46d38f8a1b4a27cc3ed09f113de1f684f689eb0fb427a440f87d2103a205c3e9081510361f4840c89f70fb427d44fd87da13f2221c3eb0885112e1f5844a839b08dc0e641c7846e071a0e4c237039111161f5844488930fac22447918f821e423a4c7c30e911ece3df87b28e8f1f0c3a347458f861d123a1c7c30e85089611982248f631efc3d847af8f7e1eba3d6c7bf0f591e3e3e0878e8f1b1f043c6478b8f821e2a212c23908492a1e2f08a9c94df0e2499e4859806e2162440c2f710d60a1a42fc3c70c42217c4404a05878e220c440490f85ee0a24435d31f10d5236632884a7119f010408b48958136049406a44af8a6216842578005086612d698584e6895f14c42d092c6859312d431384ae85870b0c1e682c88ff3023c3fc48618dbe1932428c90f10c12136372864c908b00b493d47ff8ea24c1c44a47fd805a120c96347d18fa2001a3bbc04303591c2e08980ea8e0f499443344038b4a139212fc8770ffd07f697f8252833f22fc3fe415f8a760fea064c5a509cd01c61f183df07b20f4403880db0192194432c8655058e1c2c199852714de0d8465a40c987b20f445ad83630c5218ec03880db02be194c25980c904ba096412f8657033e07f43228b5f140a4ad4467415f819209bc03880db0c7618a41f183d907a20afc5ad836302be12cc5378cc3188200ac201824e82bf2d6c38583d907a20d8c327870702bd1c2e064819f027a3302383c3d107be0ccc3e186370c52149c2b385771a8a1c1c6a543e5909a10cc43b889685232fe406f8a1a81eb00ec00a40c980e2036c1f183d10522194c16280c901ea2f7c61a40f587c60f4403880db0522194c162819f00162a5a064c3d907a22d6c1b182910cb218a431d807101b6194c25986570f860f940648a0515623f2c07a8c5901ca302c3348bc48807211447a884f07b20f441b383e501b6032453783e307a2036c15f8bd701c60a22148c3e307a201c406d82bf07be0f64201815f14de30d414883ff0caa3c5c1998cbb06c62d7a148c3e307a201c406d82bf0806057c53782911869057e1f183d100e2036c15f87c50f7e193c2008c631e2e49d446c82a502be3f4a201c3e307a201c406d82bf07be1c1419987770ca229bc61a84030e151dde38292750eee0f441ef83330f862ac45438cab10a2317c3848c4f0cd635da543cab10e0a0f441ef83330f8618dc31485270ace352c3838a868eef1c141e883df0666067c3e287c307b204f429383610eed1f363e68006952f04f454b4bdf8cb207f4322863b0c6e109c514c039002923e63e28a2911f219b43348db691f31f143e18def0cd636e2470c27104a1) (q (ReplayFast.packedGroup 6 0x4be2725c5dd0bc613ea6f6c0d701a60b9c09a41f58c5a07d428a817702e60d5c9894cfb8cee0274230844698b300a495b8bd301da31640c8407180e23b12587c07119f52a2e0388dec947f01c4587463f80e228fa1f3c0710c7d0dae03883e686d30da41e4836a832b06545454d6b870a20da679c03d038228aa66ac02d07ed333e01c8c8d04ee033403f4ca18b2611d42254c9f839e2e2a141cd4b0505326e6678cd10e9a3322623c49b08952b06301839b15812f9e1cd879a978b205c0c54aa58c060e6c42f4aa1966205fc5264a91964a06045204a2b824a01f250fc3171e9123e62d392cc91532f3463c80df13e921ee18b82f290f3157419948578aa613f2420c5a718a51f2e023826a8f8b024407547c3808609a23e0cbe703211efe3ca88f68edb36b4076463b980a2fbc0c18a5e8c6f1d346074631808e103a0f7c0ad03dd18a601c8277010101c60388f5e87bf19a46df43d981324b6a038c0710c520f6404c867107be0a7c3e287c10f7e1a24343828b089a0a1442a9281250e164c2d187670dba3ba21f1c09907c50f661ec8f748c530f647ba80710c523ecc33883df053e1f143e087bf0dba28ac3438767051611342c9928701321db2314c671255101c60388f4e8aef09bc75144878cde19321f1c76d085d0f663a58071194233541f18487193e19741ec44878f8a1f0c3e0874d1b4e19746d543e38e9633543e543d98f86367a1e8c20501d908f642b828884031d6c429407180e23dac3398201090e1b7c3a5823d0c6218a404f85bd089508f63398bc507be0f8c1e882c484030f7c1f183d10402126424d82c4840319cc3e087c50d0e10d43a583d907a2121c1b18a2b086e1b6c36f83eb07be1f0c31d86370c52157c20f8c9b188e08f41008aa480e319cc1f58f6b00e23dd2243c67307d615da038c07126190f7e1ef8673090d1a3e156802b049d121e24388f907d215de038864c87bf0f7c47c83e9090e01c432686711ee90f7e7d583df1ec915c625e85278d8621f21efc3df1ee21d2c47c86310c52287c2dc868e87bf1d2c1ec83d106c61c143ca8f6b090e23e41f480710f861f0437d83df10f215dc29385710c990f7e3e184870f821bec47c83e900e20f7c1e88f7f0c9a0cd42b8c6370c6215c442088030a3d1a3e24388f9143e01c43e187c10d1e3cbc7c9887b1f451a3e24388f9115201c43df87c30e5e148c1878a1f1f561f143e0809915223eb4798890f11020bdc6b5828b10da1a3c940844d11e52a4604c85a125623cdc27388a7112210cc6b58cf291e7026421744879c963dac24386db152223cc7b844879c962a846b588f900e2011c7bf830f0dbe1f143e086470d0e2a447918f57090e118c7a788df1da12a867258aa11ed62a4636e86db15223dd2550c3d907a23dac36e8363154123ce77e83df07a20ccc4798f229e9300bc94e40bd810e02f2100c23b002a04e41004c458b4231123f8c7f111193186421891494ef06741114a6d84ee30d252ed263051123e67a48a771c963d3c23e88f893ff19c498648f98c6e18ec20f8fab0c5229dc2558e4b18c2297447c89ff04ee29b2725cfab1ec93386339809d08c6111a53bca770c6e18ec20f86731f561f143e086890d0e118c67088f91ec930d601c826891f330d46b588f899c30a2c31b863b083e392c52e8f6518c31f143df8c611ad633743498ce09c9709dc1378fb698e7022c1424a7787d61f143e086730d121a1c23186290c763eac259809f18e629dc038828b04de3edc136830f1c963c8c7dcc08b11013ede7a48a6d1c963bf40458f1180664b9a53bc00b14ed38c60138f1a98e731cc03882690c6e18ec20f8fab14da30d2639c6370c76107c3148fab096600fc01a8a5d18e63bf471882a7186938c671882711e2131ce31b863b083e1f143df8c3718e631b434a8f649f5701c43e287bf0cde1af27d4c6b90f6523061a98746877b08c4460887f0fc6208409083bd036d3e9e004813302620bac0404f9d83f607fc1c281749f2f179c1bf81fe9f23176c2df4f8d82063dea7c3c09f00293e061c4829c9eff011c1364f7b875608927a0c07906b6073279fc5870afe1022733ce651cce18fa799c025005e400278dc88507ed3c5e17081369e271cec3884c63853e318a786c4290c4e158a785c47d085d3c2623e8bbe9e070904121828b05f238b277ac30b027d3bc62c281cc9ddb1b0c6094ee5a5a20a1a05fc1dd017e1fcc3e64ee3804632f276fc6e507da193276dc31b05ed3b5e30a82249a970a2c6a541d58fa220ac0ea48d391a60bd2765c223021d3b161c182dd07cd3af6328840c9d7719d415c91369d6f4b441424eaf86320bca753c4d30db13a8e17c82429d3f1fac4244e958b0a157a746c1b902e93a2e20c83f69d0f0a2c1204e83805e09426d1c5350642368a73ec5311acd39e6266840c9ce7091412081271cdb0d5413f4e6389fe139272fc5351cbd1db63b688969cbf0c6c67b4e5b8a461c4a729d2930fa1393e3b7876907522d7a720c7710ece0e043c84e3b870e1e42716c287067721ac17a433786760f2c19b4cb9853e32e2713c13b0a2a13ea707c5930a4637726f7c4d70b0e107a6f6c5ad0b6618fa6f5c76f0f220f243d94de9a3860a948704ddd8dca13f2622cc4509cd376e01180190fa1373e2198dcda61613926ddc7930e2536e601383f89b63) (ReplayFast.packedGroup 6 0x245e11a8b850c660f5c3a5878f1b4217641bc8233180e180c1cd87b7045218f41f08917140a2464978870519364fde36c8d9c993708a411b8adb0472287431c83dd098e217c2be87471b3d245e1198c070c060e6c11b8adb047228743db863907ba08a41a0834b068a351c6cf8d09107e3674263874727d21c143908d8f25e236542b68916907f18f41f086d88f8f18cc1eb874b0f1e08cc11a859d27ea2e146d08379180e180c1cd8239143a1edc31e83e10d221b546ce869505b6131c64d823715b608e450e8233180e08a41f083cf05820b1406d883f1a8e095462d8059069204843f187c6907f05fc1a0883f04294fd611982350e9a327e64f8c0c82c305840e452a98f3e1cc495492f6a7e70a9c6bb4c6b812e169c63587950ffd4fc61d686b5058e195c3d94c278bba309a99dd3d5267535660488d58a7df08b4118822b138201d459453ed8c0a15829f5c58b03991a6e155869aa7d30d6437b8748a7cf0b9c09b53e5811e1f629f1c8ad09cd4f861a1928f1d794f7e04a87d8a7bb00cc3ec53db865e4b729ecc02707f5313e04b8c4ea7af024c2408433279a223c02992b701d503b624082ad01d94f5620784cb022d1db63b68288a09b03242d2904ca7a71124264844aa7a319c436e877d0edd4f3e35184cd0dad21861f68860a79b00842408c90a797225c21953c990d2229c17a84e505f213fc0bb53c78c2e1eba9e2c6250c4e10a420552758cf239027e0c39d048a49d412148f9812e11f447c92569c9713243728e4b0dca37747e084faa78719dc22553c18c7a18cc234939ca77f104c62453bd8a6a1efa43cc3dd04660f3c11b8045034621e40d2436f8f3e0dba733c6390c5618f43198e66a77708e411983e1079e042c083803f05814ee629a92b0a76f068c0d380450abd30ae119823714ca060c6154b4b800a2d2a9dac03d020d4ece29885331d854ec6299831725614ebe44583f6a75b18e431e8237275700d49d4c41f00f94e9e11c8233274b010424d8106a747025476753a1847208d4068539f81320244738539d847208d4069489d846608dc09e889c9db3026404a8ed8a737193c371864ca73308e41198235021610d40695395a72a09aa9cbc28b01b14e5631c862b0cae19642b353939ca60bda624c239046e09bc02c80831c252f1e1198237178e05fc53e4a17847208dc6248abf00b2285a9c8c35104d54e3e1aa834d04d54e363238383070e1a32086c29b0489042e085800902194e2e03d808109b22d6a9c4c9e702fe26f29c3cf0706423ac29c2c02d08fe2efa9c1c34d04854e061f483eb0d4e13342554805869615f40da8569900a04822b2c5690c4a15929bfc3ed07d20fac30684ad0c6a157a9bec0dd072e08529bdc4c30b9e21fa9bcc625083d32ce1a78cb2a6ef0d2c39e53758c2e089a9b9c0370359405e0158021202d4dc698883a1044a153c30584fca6df161c2bf840ea6db196402385c10b7e181c2a58116a6d7188c31784b0a6d30a6414a836aa6cf0a4c14b836aa6cb3d7c08b5363813e126c2235361822e1afc20086750e5539e69778e790dad4d7e71c8e790db14d7632c80471fa6045c2c08428a6b70b8c82592ef1fa5310601f865318814d6697786d709b601fa9abc65726914d5633b84a1088d4d4e021832904d94d4629984e2a68b194c01c8277191a29b466c824305722bec0385341899e181c259533d899a1b4a88ac4630536035257dc039222a01ec57d8628a67710a42075337875e185c11253338bbe1e3a2d4c4d10b5211ca655c65319554cc630487650f5d3ea61d68fa8a65f1dac3b886dd0f214c9e309932587521eba991c6bb0d8a4c7e17186d8a51f1814947531b86a20cc298cc6111ef5373e2d08dcea62f149c3bc530b848a0d54120530784fa090297cc27d04853f4e0238fd2a5e7044c03252ef89ae1b5a974c27725b54b7601f8653057609b277ec3071df94b6e120838304854b4e2ae81a8a59f011c08b44718b42139a236c4710c5e11b2966c38504894ace03981cca5571cc439c92a98b061d22953c6130f613ea63098fa8a54b06c403352a38a62313a94cc5b71bb94a5e7e2818ea51f160451f528d890210ca93dc8c10e2e193293bc5dd08d549d61a7925c83430e9c0d08611044d03b6219930f01d9498630a86170d894976172837d06d544de2d38750a2370ff4256506f9c323ba611c8237007209dc03d4ed58caa3ba2517c51d0c3a147a505c0910fb1038e11c8a2f0466279c0728a0b20de05fc14880e3040a05ec01083dd079e0ce412a826104c622a408b805500be1f6444683f91da941be11c8233046e2bdc4de80df14d1412e26686ab05c61b5a7e9c65908193f46320868d0d12134c36b4fcf89ae1b4a7e6c61117813f2e0c883fb1f8b206c4464fc18afe3efe30683e699571af43628cab04d13ef62db84489f6f0e8430582229f670c5c7d6c7d504a13eae04d8125112a034c7d1c389106d3e4e04f867908913dfe2c187469eeb15fc27485629ee304f42aa86e309f13dae1ae87489ecb05142b981b28e57183c3954f5f821a3d5e30881a1074e088a395c3a90e561eba7a7c59106be07327a4c5910b0a1cca79bc5810b1e06a2798c59103913cbe35286d69e474c343c84efd83e605c2774c0450aba045a0d5c5910e91069e0d3800b03553b462db86e50892003c27d4ec58dc2))))) (q (q (q (ReplayFast.packedGroup 6 0xb04255825507fa1ce2402cd7312fa3da436d86390c7a193432a841e8f8f18f41f086db0c761b5a3aac62b079e1ec43d787190cde1fa2394c0970b46141a377c533189d1b5604e84488d97195c32646b9853e042a35ac029192119a632787e88c77193c24346378dc6154427e462189424f0a126c2390466093225ac3e1079e0afc32982c4878f18f41f08f2e85b70b6c36543b38cfa1932126c011001a041a108c2db098e231a107c7950e250836339820b813a118c2244209896a10c20f2c48105560f8a0f0c637180d01360268ece82430104082404d8c7a0f8436c8233009a07840908b8902fb1974604412182fa08cc02681e1046a079410481210be217d460294050b3905f6119804d0c7a0f843de817c841308cc0268235164e07849fd863907ba15e42b98c03180a50142ce883f27fe08243a3874927d21c843798be517de327c1b98145068a0e5445f4209846608e44ef8235164e18f431980a3015a11cc5ff41e5846608e44ef863d07c2131c0be412183c208cc11a804d164e173411488c910fa2424458812082fb1b64604412183c208cc11a804d164e17349fd863b046608d459383d70c6621dc60687910de6300c0a3850c809b07849fd8239046608a411a83d70c6608dc0e785f7139201342ce87b7107e2e1c26381210f1e1e44997867902fa2e2437986f517022d8c0bc85c70af2052c43e8e991162168c284417d846a07840e7883f0cba2e1a090c04d0c761f1a026c23503c2073c31e83e1009a1b645c3404d809a08d40f081cf27f618ec31c83dd046608dc0f2820b02422e249fe940516e2069c0bf8ec70f3e1d1a090c691047208d40e789c916a6037426382db0f7a07442fb93fb045215f410488c90fba1884431883b04220abc9be81210cd205fc0be8e83009e1f52104c2350c720f5c31e86330b962e2c3c7875504121944333841f16f5082e0f081cf046a07945a98239139217dc9fd862b079e1ecc3d8820b0e0a2e242be820d0b962e2c3aa820926ee1c9c39488e717062dc441d818926f9079602681e10bee073c9fd862b046a0f841e781e50f661ec4382820b171215f410685cb17161d5410493770e4e4fc439488e71706036c5b8883b03120852106c1e127f615f41a58239046a073c4e484c70f7a17dc9fc420b846a073c9fd8233046e4ff4a028b71034e3ae20f2c239046a073c4e484c70f7a17dc9fd82290d221abc35a86b916fe037c10481e517124ff4a028b71170605fc2b9895c83cb15f40f24209846a24fc1eb86330b96171c5c58b810dde1e420f2c239046a272426382db0f7a18e4114863d0fba188497582110912048433383ef0096109c5bd404d847208d40f081cf139207449fd863b04660ecc1cd820b040e0e5c1c9859d16a62dc447893fd170e2e242638805009a016402787d7167e212c12a824d1b2a3c643cf8fc283c318f41f081e127ed078e3018be683c308dc56d8c131b3e15f41a586d5046a2e1411c8a1d0466301c11482db098e078408f837106ea077c0f18d09194e22d402c823b18b5078611b8adb047228741198c070416081c1cb8393100a33246a3804b00b232cc62d411f8412131c16d885f078e07840f288091046047c10281b284130b6c107820d04120f1c40488231935304e36a823715b608d411c8a1d0466301c31d86392806304c1a48341068a316c6a38d09107e4ff46ce859d098e180c7b5823715b608d45c282290dee1bd46c78da10ba615e498b46d592fa08cc31d823507ae18f431983e10f7a1edc3dc8e111b3a16746d087550daa1a847914c13a81a500ca03823715b608d45c28239143a18ec31c83dd04520f1c60988230d86502c62d80591106363ca048748a8175034a0194070472287431d883f2816131c6ce540d8466301c11a839b072616749fe8d46a80708d45c283d70c660dc41bc8d0928063682a05c23715b608d45c28233180e18e411483c71826208c3618f6b2812363c2e98579028e217c10481b2a8131bcc6d085d90ef1501e11c8a1d05b620fc6ce54058c720f7438d8746a8071bd43c854018c720f743a353fd8c720f7438e87469f870f741e783329b2b0f841e782c091e318f41f086a90da922ee9a683008f8f1dac7e1463b8c560f3c3a587c70f5e23c438e871b0c7608cc11b863307ae1d2c3c78239045208d431e83e1180e28746d08b8515b636546a387b90bb20de42b985fd06820e4c36c8d9d05b6131c42f463b8e9618ac1e787af0e0a1ec431983d70f1e08cc11482370b3616942cf93fb193e1ee4a0081cf27fa18ec602857310ff21fc29fc8bb0a7d50061198237034e08d45938b711d7305fc75c48f18f8e23c43a5862b079e1ebc38287b1047208d45c4940127fa073c4e484c7097e2e1c3538b7ea8034fec2be834b0c660f5c3a5878f193e1ee42cf859b27f308a49fc53ff847208cc4ef82db18112e2611982351816073c5c44c9f846608d464f53fd847208cc4ef84c7097e30243538c00a7f708cc11a82371486073c52f53f9919223bc39e48f18e9618ac1e787c70f5e1c1431983d70f1e08e411982290c7a0f8411b86d9122e301c50e8da115b6367c6ce87b906f20d2c2be82db11e208442e28a050416081c64dc11f03ba06ca48bc235170923c6478873c8f8f18cc1eb874b0f1e08e411982350c7a0f842ce93f5143a1f1c48b82db27ed) (ReplayFast.packedGroup 6 0x342a01c27718814b1696284e2994322344568ca0a80314c41fc4931863624c29ffc86f11f928ae092800b14561d563aa807ea7fb188c31784aaa7f74f5c03d53f98016003c9fc4a97952e1dba9fcc12527ea182c08353f785c20daa9fac00b001e0494945810727e70eac11153f18b264b1a65dc53319754fa629883faa7af4d1c0e4858f00fd4f1e2bf851ea74f188c3168560a74b034406a85eb106d2bae1b58aeb0c7215829ccc46707cd4e163038f90a707148c4135381882611d47e9537d8aa6103a9bdc09d08c20f9c2458446a6ef125c2304ce981a233a406b537586b21d229b2c3570b0a4c4a9b0c1db03ad4d3e2bf8520a69b14cc01892c6a68b00c43eb4aa584562a92998c4d508d14abe95784e2a65f2a1c06b52f786560ae413652cf875a1cc2951c39d06d5118622e8460a523125c2a593c499df09b467782689a132d8c68481cf17c94456317936b26b93efe22593d31f7d43de1cf826ca17f188c312852097c71e7c3b34aab9a062f8c0c08aaaa17b182c5e0504ba17e430c23e90bc94b7296c5f4817f1569405e1a881c894b706240c18a5a9f97034c1c480d49eeb13e47ba84fc9f8f3c8c2904fc388fa43da7dec47d18d5124624886cd16f93ece11b823502e13dd62ed85209ecb168c2724f418b463e22798c5a308613cbe24c844b27c2111a791c5db0bc61122768c0970fb13b1e2c281749d8b0274246845d088d3aee0d780669d73151427c4ca187f632842734e4b8b6e22d4725844a9c6f168c04b92909c2315746cfc045081d365604c82869aff0bdc3a8830f0f261ce2230c46107cd35f62de804c9aef4a3c2254d73813a16dc45a820d08c249d2659d3130396329e2c28408993f18942de4c9b83b6318614580d698b7025456c4aa58f6e2a92627c02127ad07862bc81e0842308c41084c1381264e123b6c0910ed930160178fb297df00c47e54ac184562b025f3c0951aed2c3e01c8b0e971302549f94afb84ee2bea5c2c04126c92dfe04b92a296fb19449b04b539dd24d1259fc34f2705287604e9398939302646bf491782723f1a478c6751d8923be1a28f6490731ee441c459b8dea166a1a5c35d06950b6e26382da82c3162c0b048e9805a405a1b7c67506dd239e04f93a490af04f442b48c7813a445245fc6051ee922d633c8fbc916319e4768489d8dc24bda43bc033049d21d63298eba90c7176443b459f8086167a41fc045113920ee04f93a6904f196496748238c264e0240ec3af278d20261d793748c63196431848078b1a3daa0d5c35f035520161af8f308fc30e8c99847c78b1e3d023cdc5930a4613f23aac35b03911cf626781328d2b0e2c2f2878e8b870fa49a745c18b86188c2e046858a760fe22cfc657065e09b22cdc38706b21e34316874888af0b7415f434b8b121d22191c35702da0c32180c2ed279d0b4e14d824084170b7c1d28255057d079e0da832310ea20720f0c147036e1434458881e82cb201c0da411f8dc24d0a08dc5d90ef50136767804d047208cc1148235046e3da49e8811b02ca367c3dd820b12fa301c56d8a1d03c215f42ce8603023e0dd41b881e703be0de46538d091b421be43428d8f1afa1f849bd411f82ca08cc60382351d9e01347b493d112fa07842ce839b0236367c11b8adb069608e450e820b0f7608a408f8ca705a602ac972411f82ca08a47678233180e08e450e820b046e2b6c08d8d9f0f760d2c11a804d1ed24f444be81e10b3a0e6c2be811f1b3a180c34086831b4235f42ec877b0986149a105c165122d078631583cf0f621ebc0bec6db0c7505960268f6927a23dcc119823502fa2c9c2fb823913923b3c9fd811b171215f43dd82290b4e166c0b28b7d098621f444c845282cb3b3c2cd8233046a05f459385f7047227249fd811b171215f43dd804d0452078447488ef0d8623242638b870cfe1a0c64f81650ef507860be8ecf27f6046c5c4834b0afa01347b493d10c5608cc11a83cf0e7a1c1432e87af170e167433f93f482fb3b3c9fd811b171215f43dd804d047208cc11481cf0b9a277c0f08c9f0416169c2cf830117fe19fc0be4301898602b443e889908ad082e0268f6927a23dca0f0c23304723b3c0e789df0b9a4fec08d8b89069615f43dd804d1ed24f443158229046a18f41f083cf06f21dec47f89051212197482b882718121cf436b87050d221ebc2ce81e10bea1e6c4648399097e2f5c8258c00823701347b493d11d9e08cc11a82370d2a4fec10581cf0b9a253c3aa859d0236327c9fa83790eea24149a683011806051c74e830b02f10c0611986f717ca05141a28300823708cc11a8ecf009a4f4410581cf129e1d542ce85f50f6e08e44ef85cd27f608a411b86f30dea05e46018be50af2051c1a2811a84173b3c9fd804d27a208e41198229046a08dc49f89c9164e1d542fb859d0f6e1f1c37986f502f22e045b185c70af20d140a5811b9d3a169c2d28e990a1219cc10588b7116238dc2e2887d023606da3e3c233046a2c9c1cd85f70c720f7464f93f50b961dd447f90570f321c143a34695809a3da44be86951b3a1f1ca0046958c720f743a38239143a131c1198c07046a3b3c0268f6927a225f43aa859d0c06503438286db0c76198432f8c5b1ae6201432086730d2a4bc463082da8d2b08cc11a8ecf0b3a18ac31e83e1079e1a543498cc91b06)) (q (ReplayFast.packedGroup 6 0x1df43b3552f84e23012a96c4991d79055e4078156a4db027c1f5926caa5712641a1529b862e4a6aa94c317110103d61f480f4aa4f025c4875525a62618b40ff5479805e51e26bbc09f093601046bb479d87d61e72467c49b119d4cd63be9334aa470c646b655218b160202a8fc67126ad4cbe007932eaa3b1df4344551b860a4be2a8cc47d16fd53b636e94ecaa2f0504902c17b09be04fa6ddc8dd1b75361e6c38edaa0f748149048ce120f5243638086fb05f21cec179890d0e21545601982a705054abe29892af1e710a0e5a882f905ea219c434925924c60a0c1274b5184860914137828b16a2093aa89c243048a09d49b3551186560adc136418b845608bc0c546698cee19a23dfc5310f7d2c6e58d92f0993f18b464f550f8db65216949875b05ea52143a746cb8db61b2a9dcc31b27715436337868caa171df434341d1805e07443eb550985361872a83c62f1f5554162d1927ea65f0834231829b265e0432a81c2eb0269540630787ac9ebf129c46c92dd05763d7c2068581092210a2a7fc0251fc953f6321877d27a21da47e883cd16bd53ee3ca823ca9f30a7c93454f789b210a29ffd3ff0ea1539e37e92f929cd4a6e08682d305f209bc94d82f283a314d40e84da3875e1eca0e8c8191156368c0e884e6a9eb02549c947898f121c0aa58c013296153ce1559268a9e3004c4ff54ef87460d82a49c77d29264f42a76c77d0e0153ae10282ad17a953a633c930c98b3081462c54e78b121d1aa72c0230362063aa71c7d7109621b42bb825091c3009447054e18de21a22a6fc30905364e92a6ec5bb0099536e33987e8a9b3022c8224c5d805e0c5c1538c5ca9af0a6c9cc8894a9ab08140ec4dcd8b4637347985393805e0c5c9c9418585ee06140ec54d385560a22a68c7d90a0e225c62f54cf805e0c5ca2852a78caa4a9aa66c0992725532e34c8750a9930be408654c78ee61a32a61c5a3298649faa62c013023d51f6015809128f9092e1258288a987224c44b92930fb6316a6bec09908650d961e7863307ae0d946be4e118caa002c70853cd81264f328edc5a323b5530624d8ed49c2304e4708484d8cea213240bc08f0052081440b87d09aef10346bb811698a7024462954bf8b4a517e0478029040a517c3e8544fa89e1cbaa5ec1b72977171448c45778aee3abaa5cc1ff02f1205e40b8190a96f19e422554b5a4c60a2c8bf54a590aa5292a59c62f0c4e13442de8444a92f1f443eb949694db3ba453654b18cea4c32a57d2f10fcf08543f38918a95b0254a53c2a70fae212c42a94a6a69319e49a44d779076126c6bb9362a5cf0c2c973861ca957100ca45c8a7291622b2973c243051609bc97354a9854e529e1428d4b049d52964368c5aa947169c21854a190aa21b456c46958d2a1bf2a4fc6ff0dfa1dfc28f4a6da5d229b413b8c8d04d6090c16e83a5271e0daaa4ec4d126b9526e1908250a9334e3c0385497a526215462d52a78e6a1cbc9538116a92b081497654938ece52461d187b2a54b008c9524b7d894e0aec5be92dca91f0c24122548d8e021beca3fc3591efd4dde33c93769c2338442cf947f1daa18547bd4f2f8cee3cbaa45d263291321bc62d54858ee65212789cf130dfd521e33c884ca90b0be4380525f805e497aa41c28b0c39497e18b925ea90300bc18b8c5c961f323453682dd161d51fe76a8e110206167aa06c55d11b1314e015940c987f168c61f8523022e11d446f8c6318a551f696892d89c230cbc2ae8e1104d651ee3e381a6a8f30c5c67854778a460642a3ac40f100e1cd2a39c30f227951c62d38c06a73311949cc546f851650faa36c3e71516144c27a546b824a4e92a34c551022d124e252849307cd519e2ab84a5022d51963088106a837506c17b54638b4622b444b88cd0a46045ca30c47524fd41b6045906ca81b1f5ca06537b824a034a9bbd3770b6a16bc9bd4eb780520aac75b4f5f91b2129c15d92dd18823d7c03b840ca8bf20ac0ec537788964ddc224545d8a8e1074207545b857e1afaa2cc2a7121d515e005800f11b20aec96e84a71eae043aa2ac3172559514e225928f088d5146153929ca89f1cd4953c3a9254d4a3e21a8fd3251e209aa26d15902724472a25c031083206c4138806688d318b431a84691f5551268f5813b2239511e138824e9e63025c7985445a2b204f48f554438b761dc29e5c09708fe4f949e5435386a61d22a20c3a10445211623f8844a87f113444a543d829e075aa1dd43b027a04e4893543ba2d204ec8845439a34a04f48a15437a2ce04e48924d75853e35d2a1ac533119950ce3c88768a8634c44404877090a32144157517f812a0a1a89ad135027604e48bf5135a26a04f48864ca3812a328aa17c3f3119950b601888851975419e045809520cd50a60d79428a8571854111443f88ea10faa14c4130101509e3cf877099474d14651473d80fa0204175873ca84b417400d9108a847420c00d9128a843422c00d9130a83f0ba436c541d8b8a242aa08c4132821506e0ec882d10d95066013803120014fe600793f908952fbe29d831b17dd505e5368277053e09ac187890ea82b00c424182ab282708143b65411822201faa07c50f09e9503642a8d5891a30aac24188d0a81700b401990c8a80f00b4a035409863246b2a03c08f0fad361e6c38866a7cb00b49f25405824a) (q (ReplayFast.packedGroup 6 0x24f418780e700523aac0c980151da63c9404e95271eed039e0628231018208ac11689c100e6067404880e70ff620ac0e98ed2833b0a7c15282ab1dfe3e0c3298c3482df03140b4c3a7032e30620aec0c506a2030401d840b022e209c209865527de0e9c0cb8338818b0304117822d045628ec1d3815d183208bc11680c102ba08c44d6816909b2031409983d5262a290a062c22d045e08c406089ad02d201dc01b892d045628ec0ce815d002a02141d3830f018a027499b8225148e294c3058615149e29242168e6f02de243c795416f853e1a641528f991e0a194c3e14169806e08bc11680c1125a08ac51d819d02ba06845268015046226b4522808105d6290c0b786270c1618540998a4f1492102c062809d07e2291c2168f7682bb08b411780c1046226b41158a3b125a00d40778a7f2b2a08b411780c1045628ec1d38231135a03e401a885d06610306060815d02d20e9c0ce82230c4607fc1c2838907a627a20b4c0c102ba0e9c114891f069a0e141b581690252089431181fe82d356240b4822f046226d248fc169018224d44a58169045e08c41bf89b5123e05a4497815c929705a4060815d074e08bc118894b07aa0dfc4da81330c4e08924a5c169018224d655581f8925f03bc117893492371904343416982ba03041d38351032e088c31181fb03fe05a41c489e890bb09dcac941f381f2564a060c15d0182065c1d3822302ba03040cb8351074e08a43128615202e05a40f98c1906d64a2c16e82448183247c0ae83a7045e08c406081250136246c03d8015033a088c30a885d251503060ae892f2b12030448f83a7045e30640ce8935926a0052497c22f046256244da491fab32057231fc3a527ed0efe36f870082bb08c4115959f006a276c1df863f02ba247c092810513b20a7c16e83891299247eacf803513b60efc31f815d06a208ac0fc81fb071218b44a59591039105760ae8169123e01cc121463fab3e08bc118822b135e04a459f863f14bd0efe4ed959f006a08bc118822b05160efc1c28f97125e26bc092929503f13e5e1c281692aba07e42f58894877f276cacf8035045e08c411583bf024a26bc082891f06a2064c0ae885d27ad0efe4ed959f006a56741df81fb02ba3e5c48fc2310456247a1dfd59d2b0a07dc7cb83beab0b18b4ace835113b6567c01a8231045607240c98f97123f247c00a4f97851601cc11f4a5792aa00524f4cd490661276eacf822f045208c4115800f0136276c4d7812914be0dfc9518f9693b7295c145959f0136276c03989e92b4607e24f4ca5713b601cc14595a493b7567c04d8231045656a41dfc3bf077208c411581f903fe05040b4816b0bda276c4f289e911762ac252bc2310456295cad089d894af567c117822b0252295cac28b3f0c7e297c03981690485295e117822b14ae01cc120559fab3a567cad380732b4a5674ad3807300d2567c1a8822b2b560304096863f2b5a0f2441b862d0392064c4a7c94f002956b61a882292b460daa4a6c351045208ac41b836b0c5a0e940e4894d2b2156ae0fc81fb07aa18bc09955a986fe277aad3c231045656244ef55a582d208faad1c385047d567eacf95a1ab4208c411589deab430e2498a48bb91762412acfc3890196566c31781feab3b08ac117958914bd566e0658b5a9f2f07e47cb8174ab3300d401b83a71831565e97e80e6ab2b0d3497c559386620cd432b8268aab7136caad559183260052ac7c5911181563613d8240ab170e14aae4f8185ca3e02ac4c37f2629561e32c8a6cab0b0e2406381f8ab07144caac419b86a2066aac0c08b00361f22951c34d254555fe19d917eaafb0a9c1274cc185623302abdc77d0ce24f443b486090bb616ea6b2c8dd24b2499401985310632359473e55799e720254729557785724d4aabac03703724e2aab9c32f008609aa439c24504820be41378872955705c40ba85e703fd066e2c2819a94b7296c555557182da0722a6ac08f29a9476e8ed91e1a3c2168c2d29226a3c348c42d3921ca3b746bc8d285a12345475e02181a2a3270bb41205191a32647848c885a723ad464e8c985a50b42463a8c9d1db23253efe7918fbeaadf0114797556d911e55ae3e7869caad30d5c0d155678aca158c2c0840caacb1b642005563820a50aea158108aac3136c36b555f8bda07faaaec169106d24664328918aab70bbc09955598dbe13eaaabc2f310ce49943425555874a0b8c1b555538dba1c0437d858d06b21d1a66fc6510946337a0acc1b1003205627dfc57f1f7d2f8e33a8be29c63106471855518bb615fc30283e699cf339c37f554f89ae1a1aaa6c3a70665552e9e981e9089555262c8835f0e8d1c2e97d870aaa8f081407355458caa1fa2a36c6e528d92b263008ac8a967132ca59544b8032512a422c0931089234601688d083c3174c0f042118f7a0842076c09301d92b063db8ac0a90f0faca434a6d807229b2952c0192549392e33c8e4a9ae71b946b94afb87b62bea0fac13b03e907c63dc81f0aa23195ca8854678082519aa2ec65528b93b1633b8ec4aa87049401a807e994f163c653528587d24a12aa0c09d1e5d54fe41694a4a6930fac9a4553d854a243a7afc2a5143d2df6023865916fa31047af953b85da4d7aa9cc6dd0ce2170aa9bc2e507160a720c3c86d030e1f5aa9ac6250b7554ce1be8360aa63) (ReplayFast.packedGroup 6 0xf844e48287089a213c42a939d24b24a0414e843308ea042c14f83c724a2246c37c8ebf1b360c5c79d4c4188de205411c823307ae0f3c08281070d6e1ac442e862b0c662c7c76f85ba88df11bc7388f07054a4e7c145828508de39c478382a502423de401683cf08ae213c93292591ada21dc1378c4104e238aa620c239046608dc041807b082600dc1fc8eb10306062452c446f824218ac31e84ad079e115c732846f08fe3d12496c593113d11be145892d08de2cdc11b8233063a0a2c226939d015a390c72680331ab20a94427926524b20fdc9df8876966f08cc11a8b5701ba2cb2496c239140e0a9477c4865806e01f240ac92d053618ac31e812109564eec9cf83e1079e0b041458239046a20544328b371f0a3c3c73d8e5108fe0a946244b3790ca0f841e782c1047208d459b8c411cba38d41538c4996ae02b45034c4187c20f3c1608239046a08dc155828516ae2a7c503884f015a499492c8e431c9a21dc624841319a92056315863d09563de47838f9b1ce2120c1568963102924b61f083d7188121964328e6b03ca3e1241ac13d1189205611c8233046a08dc7bc8f071ce2120c1568c5316ae2a7c5038bdb102a050c027817f1d3238ac48b8eb082432c7c1f488c50dca048432892f4824320d40908fba906b2c7c09083e905160a6c46286e5268619543288f0f1e6a39447e483191f710ffe31583d70c660f3c1b185b900990ce641a8e8517be39fa090c8c506720f841e78691058208e4119883f07fe048462543ff907e0f3c3488c5f06720f84160828b047208cc11b8009010a32dc08583ff00fa1a444968ef9054e0094142884f24b232fe138957c996f39747308e57054e0c5c40a948098bf0ce41f083cf0d220b041f4862b047208cc1eb863306c201342df85bb0dca20fc9a1829d1896026c0904c4b9cba398472c925f1cad31069e0829c86730ce458f4763a6860a7219cc62b0c7a1a4406d84b106723b541ee83cf06621d8c2a888c48ec71b8432a83e90c720f7439c87350e924c343b1876100990ce631e869107c22a0c36b8338950720fc462c62b07ae18cc1e78a8286730f3c31586910f660aac31e80db09620f8416083dd046608dc19c88c5153e2f6c65b817f1d863a8418c8ea4918b0f741e78339047208cc24088c51f4a4e1c65f4c2b840a08cc6158bf4986b18e431e85c3084d2f8e11c8235001e034a59bc47d090239aa59ac6550c992c7e31586330b7e0d9a541c36129b929fe02186390c5608cc11b83e900260fb48eb81a5065e157a4f4c48307f5276e11c8233276927563708be293a70c2c7d949d180be26ea48ac239046624524dac5b710b9186e1f5861a929b0a9443b494b840a2f5a1b3c04d07ae0f3c1b3492fa5a245fa496ce1d1c5e386470d925f1c3d247e31c82350c6608dc7d981730616147248ec0472a5924565ec8915140603944f04915847208cc62548a18c5608e4119863d007e041408382bb0955227e1eb83cf10b921964328e7b1cba0a9c23e83e290cb11fc0f283e3054a3c3a42ec3610099205600180011ad11fee455928100161f0e62f84e68d3f0114969461f86ba0b9413f461b806a3e1a244c60d0ac508a6114826d07560daa236c19d039110b67e283f887e7162c0d343c3813e043a1dac7471efe162427c422984d60b7c13642278ce2393a0f9c78b2666560c3c741a18bca1d9a0cec5850b1613e20c9c58b2ae1062e175813682df4334867847d219505a611d870082c31b5c0be86d882bb02742df412d874e06a45e0412b870e1e32094c223044a03e601e81a881df2a0c18640e794c61de2062c03703450306264846b08da17a4344406f8bae174c4c5406980de0e9c0628351032e0cc4062806f032e0e9c034803506a2030403981f281830314037819706a208c411680c1074e01a401a80e701de00540b0830f139e03e49eb959302760a7c0818f57044627340ae89d10c16274c2708f7d1d663b741f9818b012a297440a40f9818a01bc0cb83a700d200d40778255285503be12380c500de065c1d38069006a036c1a880c10c3e0f0c1da861b045a08c407e80ff01de2714ac989cd1eae088c4e880790c2e272c4ea83f10d3203c624482af10ca2282073c0350c8a247403980f904d101be0348035018a030411682310456270449e93ef00e604a4095806f01e200540968c41045a08ac0738b1e825b064c1d2931a80df08ac11680c1018a01a49f78231138204ac0398b1f0cd62cd40948169165a04b40378b3b0e3a19b459b4169845a08ac49e866d02d104b6060822d04562c8c0628231138201cc58f806927de036c1a8861f076a186c34c806f0e0a4bc448a889f09120fc40ce8b3080df19b4ac78b3680d30314060822d046208ac034816f13824fbc039955b00de2c7a034c0c500d204b41d381970c2a089a096c069018a030411682310456270449e93ef00e604bc0968b1f0cd619b459a8169966e1b5c35185910d3e49ea036c09d002901a60628351018208b4118822b00d201b40398169163e2cc49f7819d8cda2cdc3908f7e81cf1b5c037c66b166901b64e081a113a101a606280c1045a08c4115852302ba039c004803900de01b403489c11396273406883a707e2115c734819d1389039e291815d018a0304116822b02de4fbc59683f11cd2031411880c1045608b44e08073033a)))) (q (q (ReplayFast.packedGroup 6 0x13c0288b1f0c723ba431e84270cae1c141ee8239046608d41eb863307c20f3c3a588f10cea1e7c1b7801307da29fc362931f123e147c0718aeb0d062604491894112a2260c4c4898500de12fc2b68ac0849b014477483390c5618f4255824d0c7218f421383e1079e0b1407189ec849b01440278657047208cc1eb83e1007e041c126809b163e047c14e433987ae0f3c1b0804d0672013c1ff805107d2195c1eb8633090e2c7c33a8bdf0f3e50ca19cc62b0c7a014402788c50aa2209c25884750b2612d49d18433112e1f6c1ff8047051608e41198b1f0672003c082829f050912d602784b507ff1b8c37083fe896b01441f4804f0cae2c7c9a18f94809f2c7c46286e507da0144027803f1dd218ac11c823307ae18f41f08237096a003c04d8339053a01549a18671095630d4085826304b2475c9ca80e31d5208cc11b869d157e29840c48ae28d3b1a746a7818117e11a760c1817f182d12d646286e507da0144027803f05160f7411c8233046a0f5c1f083cf1142041408383610cb220fc19c829f08ea01349a1864d066a13bc14e875904d6034c0b4844d07c63e8219cc03f07ae0f841f4865924d61d8a148c48105561a72071c9db1e8901563298486809f014402a804f14fe010c95a88c4809f2c7c02883dd07c20f3c19a804f0cb244f416286751881013e1e783dd066a2c7c9cf8051051618e4315863d07c212b42b38339053e0b1425a86751dbe2054027906f1cae3ac475a847f050a4ecc66593d8809f4e7c0288ee90062013c7968e1f1cc23cec23f853b01c6014c5df404fa73e0144774828b009e38cc7408fb5050a14cc071885500a64d12027c0311dd208e41198237063614ec5008a17158e286c14887c9009e385240ad39f1e4e3e2c40a8eac867301447748f450c7218f4213862b0ace0f3c1ee83350672395c70a8e611d020c6c29d84191a9d0ce619c847f136638aa19cc62b0c7a12b431c856713660f3c1ee83351c3e38645008e3280ab014477483dd079e015419c8a8320de0cd472b913d13663ab2541c8c500a20ce4315863d107e12b47a28ee9107e18e431e842713b627b648a8e6686732f1c02a83391ef22a0c7584339978e0f841e782c5053e27b402a800f00124e7c028828b046608dc1428bdb1cd6395c41f91d7034a39d4187852306712f6e42a84b507c20f3c1628055001e00249cf805107ba08cc11b8bdb066a082c0d28c2b04860f741eb830d02ba1b7436f83fe82bb00440ae4c2b8a4621544558011001e08d411b89d302e613fc2718fb109d605725edc233046e475c135906f047600847d98cbd1d112f1e14f8055273e01441458bc720de395c758802108fe0a1442792651d152f1e0078009046608dc0d28523053e01441458a17109e4e7c1424a179dd2499450b8e15153f009c6a94a1791963d2a4f6c055001e00249cf828b046608dc7968ea51cc2069429189ed053e0a1442792651506232c79349ed9cc2015475280511dd2387c4d98a831e4d26ce31c862b0c7a0fbc20c84ad084e245202ad39f00a23ba431c862b07ba18f41e7817b066a01547968e1f1cc23cec4d9913d095a159c7938427083211fc29d8db493673ba470f800f00120a2c14f84b5050a09ac42a823b1dc63ecc7474055a73e014477480551366003c00480511dd20a2c7198f8b0cb244f4135829f050a08ec42a8fb31dc63a6a4d9c31b051622021e3c01902431fb43e4405582f618e43158239046618f41f784ad0ace0154090847f1f4a0c6c29d8290824318e40bd862b07de159c6158a011dd5015631c817b0c560fbc2b3800f047208dc70a8e81063614ec5638a1b19ee016472a8c4d04763eca028c28b078e021402a80511de63a840908f15102b0c6c440412180aa01447508f0702423c044d98e5d08fe227c7648593292a4f2a02ac3c7001e00241ee8233079e08dc0d181a5066615544624051878e0484145862b0c7a0f3c0288eb11d5a3a9401980551d8626cc22b84ad1cae0a9423f8814936704843158239046618f41f083cf1366193c25582c10215015618c86b71cae026c7dc8e3c80a30f741e7833102420f1c004863907ba08e431e83e1046e014412193a904fd014602a808500120a2c11c823705f208ec03d89ed00a23a5c71480192a5d014618b8237001208e403d808500a2385c35b8e150136386c709801b1945014618b805093db18e431e8427046e3c9c70f8e8f083209c461e4055801e00241458639047218f411b8fb305f208ec03d8055084e3c9c70f841904e22f1c50b49b3878e00441eb83e101362c7c462829d0dca4d0a028c05128f105760ae864c80ab0c5c11b8009047201ec042947900a255fc70d4051847208dc02889ed009e29e2028c239046e015402889b2940f11344e449db8832388a40ac085001208e41198237050a2a7c5038bdb109e499466a83fb0826016c0c0807d1c311ade6ac846fa4b635b20aec0110c560f5c31983e1090e19d414e815d06cd0f1e40a8239046611bc1e38acb13b61adc3588b1f18833b7c46243c7902a0a2c1e38ea11de62c7c33a8ec9118a45fc1f686e510a61934949864f1db63c521e3c1211db20f1c756828b2a523c9a1e3cc41113e11bc01a800d001604847a58ed9102a18e431583dd0c660f8458f85bb0cea1b94326864f04fe159c12188c30b260a2c11c823307ae) (q (ReplayFast.packedGroup 6 0x3d140188ecf009a391c02893a3143a1f5c14f885524d101be02880db10f101460288e6500de3b3a028c051009a391c04d93a10152013a037c8a1040a029c0378e90814f036c119823507c20f3c11b80191c463ba415f8ef9054a2c8c0a18a5880df02947a98237046a04ec0b985171ed101360528f5300a2228403783dd047208cc11a863d0c660f3c051846b1d9e013400d80171d223c7c711813b0c363ba47328ef90662081418b8b25014e2772026c6330c7a0144051846b009a3d1441d8878809b18cc31e8051014611ac7678089114200c43eb88551d9e014411c823307ae0f3c1b0804d10f210d435c9268814b0144450863d0c660934051846b014a20ec7a280310a663b3c04485070c6618f4028824d014611ac052883b1e8a228400b8f1f1c463ba49d88ef8814b22847328ecf040a014422680a50516093405e8e23010e3c7c774941b062e3be2052c6330c7a014412680a308d6137c45080a5001e027c21c8ecf1cca08141b18338814b18cc31e8051049a028c23588a109be01bc31c862b047208cc11b843110763d142b080310a6622d44628e23014a041c08593a3007e0a7c3ec87c91df2223492c88351ace494402e9388814b22842998239046a11d421a8c511766029451a48c58c6618f4028824d014611ac41d8239275922d6319863d00a2028c235883b0c7208e411b80172756388a218c24d114239940148879002e3c7c7118ee91df20c5c439424d849a137c4624363846a08dc7d9817305f213fc7c48f1e849b09347234339846a08cc599823714d618e43198e910a3e051c617424d80a202a62318f5a80a30ce41b183d7079e09344508ecf00a23994102806f07ba08cc1e78f1f0862005c7118ee91df20cc418b80a917e510c643c805186720144450809f107626cc48f8f93116a3d1423a8593269a3d4a19cc04f0672391c7a58239046a0f5c1e7843106c227ec6524431811a3c7c1eb83cf1d9e0d84a52804d105a4a042c9843113b702dc0eb4339847208d419c49d98dc22cd24e9c18904a5271e2d3945e936b14cc28349b3813e4d5248fc09f2775245629a850691eb1f5c93341d58cde4c0a059c029040a0752054c239046a02cc05489c68e171c2c3e644ef85f20a2cabf405180a23da2057d53f18e901460578b1f00a20d8e11c8235141e391a028c05107ae0f3c1b18f1f1d9e2c7c02693a30b2622847b984ef11ea3d6c3a78673298d23d647d88fd105a1f6c43781d7050e0614058c0b10fad13be145917f13a62154748882d18e901460078b1f07ae0f3c1b1804d09e62f8c00586df07da0f84277864d0cee19cc21e829d2776045c16288f500a2399247ac8a11c7e394471a94151c9913be5f18e470276003c58f8641088e0f5c1e78363009a13cc4508233046a08dc2778e8f1d9a077447a44ef8c820134277813b17c6002c00786df2746164c450823904660f8448a948510a60a1c144828b053e04149e7868b284639dca2f8ee0922b4e8c2c988a128423bbc74e891525aa19640188f8e922b2284a108eef29ea3c6247aca43164e06045c148a180de3aa244fc02d0fad21e60378ecf1cca517c75448658a66328242ec0891ac520fe090806485530aa4128483580661f5443b481589025412396cc3713d6016c53a4697988631fc0728bd088df164c2834051847208cc11a805113c611bc64e80ab16a911be06e80e11845109e00d850687ff026c9d042c788de4b62037c06f1e3d038e1eb83cf136901be071806f107e3d12071c63d0c7201bc41f841f058e109c0218233046e038c29181a7061e0f741f0827f07fe219c75182f287ff496477c88e11c45038e31e863900de20fc20f82c7084e007c0718233046e0fe4444929307fe15540d384b5861e0bda1ffc427008601bc41f863d0c72107c16380e3113e4e8c09e83dd046608d41e7823706660ffc0d344278c7a18e4037883f083e0b1c071889f274604f41198235046e069429183ff89d205cc7118e91004e23d21b2c2a517cd0ce602780d8858f08e411b886480df3da4057833907de18e43158233046e01bc1638427276d0b1e057833907de18e431583dd0c7a0f841e7841f06ca0034021803d006e038c13f88f10dae12cc16389151cba39ec70a827118da30dc34b8c6486cb08cc11b80af00de068c0d2872d26922312037c63902720ce400586dd07de18ac1ee8239046618f411b841f00fa038c037855f0e8e069ca4f830f05f20bcc43392651ea6388c7b685311b7101be1f7800b047208dc31e8639083e01f407186330272147c1ee823507c201bc32b827f1d22388c77c8271168229f40a38c6686733da41ff80af1e8a0ce432a94f11eb50ce67a28f5306723da41ee8233079e08dc1b28333034e148c1b283dd015e1b7431c86330a3e3db47678ef9096a0be43a386fe896b0c64757886710da49644558bdf119a3d847a592ad107639921ffc3ff1e89109e31c862b07ba08cc1e782370abe0ccc02181a487ff3da443c8365815e54e47ad43398272274c7b4424d8b2621720aece5305e902be315836480df4d2441a4051847208cc028806f015e02dc4ec80e513f102be11c8233046a271407289c080df08cc11a80af01be02b4590405180a202b459b4051847208d44fe80b71399013e028804f0cae0ce4126806f11420ffc0ae406f867218ac31e84ad049a) (ReplayFast.packedGroup 6 0x1e3c37484869e2b189c31a85609e1f19e42214f0b8ce21df4a7887690e321bea783c6dd0ce254c2782c44313da045a766c0451d99187e185861d1016187c37f4f0180621a12768c09f1069061604492d6829b025c2d384331126225c4159293030a075c17a814d1da13bfe33b952b0ca200242048bcd088d3be614d846526693bce00780d12662035a323c6470dfd3bbe32186fe9dd7151c3184ee9891e111a244c40f09121032770c1b9018903a698780e89dbb178c1ee4ed98a62138a769cfef1fc23f7c92f8fe49d9f000c18b890e9d9b1574a954ec98cb21f2c134830f053e549a761c6431d7f09ac121826904c2090275ac38903893ace007861d0616145c06381769d63164c4224ead840a4d2a755cce91d5300fca884ea5856e4d4a751c0031c593a8606c8a3f0d19109621281351d3b13543454e998cde3a6274dc32114f93a6667084630536231c25084250d153a5e7488ff9002e4142748c01b00323f6a747d0270032449a745c08715053a2604c809520d93a1631a932a9d03024c9464e7f8c163dea73dc08900664b5273bc2030a4606b2623c09f188d39d632a85511ce313f4737c4f91cd7045c9ea86070bb64dbc1ee4e698c6a18b423541b38682060c0d94573845e15ca41dc09d1075278e1bd89e283df130c0f74833828a0dc4477883303d9399e30384c907b9299e5338643022d399604e88349cc30ac41324e5d87920f5415f4e1f8c9e387a66ac09129a51c1e23f8cd484673b8c119415f82be1c1c76d4e5b8dc613ec27c85ab0a860f7271fc5111d71332e04782050a664132639cd970906332c66a4c41854e31ca131ce3f049d0986130826318811f2e32c87ca9cb30c6447046d18f3e19d41b793230da23a9a72bc5eb02e539569c682448d6f0a2c35b4e538b5e1d741ee84d71545367e33c86dd0b8506f60228d9f14b206940de84289ca34d4c19483ab23ad393e01b81b9010201ec26c841e9c9b1afc7098aa29c9701142064e479f3a05ca721c58502e538fe07080649c7b045c9ea81e89c6b16dc27d4e338112005c3e84e2f8d8a045c3c98e5a978b2f143e84223875e088a53cc5fb14f10d3e176834f06d538ae1bc87b7045a0e3c714ca051216218a711c2ed02c23daa70fc79f0cea1af248cc60301ca1a64a5742afa5e224641574e1d827249ca70dc6350b0618c42594e1987920f541624e17a5c60b741e482c49c2b181c25846b58902024c35a4e13875a1eba6dcc3cd0f5d0f1632883e90c990f0605681451fa90ef61de83c1078a15a62b481b69b6b0d741b54d698dbe145c533411b86f2046a2ffc5ff09762322293c22d0bb2149c4314d678aea216a210c421094a4f125d5c03d027249aa5cdc60b044917362e68bab1732171c5cd4bab8b92173c5d545cd8ba6175c2e68dd09ac705fc1a081b49a9f08ac25f80df197921fe27085f110fd32f6300895c989b15649e242238c2e088a5e6c5e3178713441ee4745813622541c480d286bf16441af874494f31c343cc4a5594aa2f0c542818914f12f0e0bf8181189929565e68a5503062f0a65bc71b1efd3296558814b0ba22a3a592c3451649327621a846a98bf0e249664c538dc6153427e4c518a9604f4401860b0349312e3a4827f05ca1872624c37b073e0daa621c0470cb209a43e58243048231061d2804c987b11f415383d8986f02646b447fd8a621ff2498c9311db530d63a882890f260a7c56a4c2f8ca20882615c5a11b9e13944539263117a532c14444558b9608bc0a584549847163426583dc97e71dc48c84be38832479a5edc3170632444a5e8c6110abd2f1e8a791570a6245425d9c14715290c7e2708f55063d035626480d4825b04b41124b8386fa53ba5aad2230b4646aa59bc855166b20b40eb4b33a43e168c8d34b25829606da091c05d024515ce2b9887c963f0f541ed830c961f181c9e24aeb8cb2209c9ea860707b92b7600481b92aea030c03d4935801e06e40b880c7071224d2563c02b1b36081497f4a8b801e002408b864309f12a0e00d81dd016509360d281ad0b16093253fc04526f929f6017825325be064253ac4812ada10ca535c795054e08f252cc1390372069251fc5ed071a20da51ac6e10cea509a50ec4f9270a13f250dc3d306aa2aaa50bc6791aed283e007800b0211280626584d706dd25fe4bf864c809b0134a4c463f809a18fa4fec04d2aa927ee0268fbe93f30134aa549ed809a55424f1c04d25452776026956e84530134114492d809a544a48fc04d29ad23160269398916b013458748a1809a4a3a442c04d28a521e6026946c89270134249483b809a4dda41ac04d1c95118602684608d730134aa0463d809a3cba31cc04d27c118ce02693668c5701349b44621809a3f02218c04d24b901c6026807087ff013454543e7809a28fa1f0c04d15b907a602681e887bb01341f3436b809a0daa1ebc04d0082027c205955108950f3e04f862086cf03349f34363812611fc1a8c02d110a335219cc1a5049b0d440e64239874a042a037c06f081908de32a872e846b1f5c119c86d1db505565508b76828719e494c85b7001e112a071c6e509e902f613f82408153002403e40a788fa31ba052c551104d01be32a856280a34a04785404f9bb6203c0aa404d925a0134723806f1cca014402783fe80a302947a980e306ce22840378e651076))) (q (ReplayFast.packedGroup 6 0x18ec37086e30e2a1c5c2de81ef009603ec1c4836b071e032c0b284318b8e17442e78dd882cb039c0b2831f076e2ac447f890520ae20843cb92f10af21d341dcc5fb16150ede1db8ab5156e13847a881ec876f08bc1db861909824bc46878cfd1a22244c27081830a7d0ede3db8921157a17d4697431f863e4bc44898821076e08bc2bc8b25098234521dbcb1108aa2c542708f5112410c7e2fa85fb1c0905960b28e0b163a06d669e8dcb1c1208bc18f41658f72059455d8d371a66345c682822f0982060c43f416595622414410857916262c5c270922c81cf039c6908af3028a377a073c0e71a3e375c5788d551e4e15e2073c0e71a3a2bbc0a2c579283a2ac2073c5f50e9a4bc448889130d8620843bc8ab1076e346c5578cff030606d2065c38906d60e3c34880cb1ba237546e98d190b9617d43a692f106e6039a065c38906d60e3c0258691028a05942b780cb03fd05960b28df71be637e458087b90bea08bc55e4165877237f47018b091ac234b42f887b9045e0cfc0c18164877317ec49092f1045e0ee44888b03160e1b0c3a68778828b17242ea8dfa81f70bb436c86d70d0618b431285bd03de012c34885cd01f6051421883a1071e3d9c2ce8b9917522ec47958b908b3b24fc4a385fb12424bc448988210b3a13045b98a471ac62caa2ceca450af22d920a2c1451ece24fc4a38b8d16e22d9c2608b64828b05145258b9917522ec45c8822f1e5503ee17686d901f6130e1c7862a828b364c1ca8d4281f70bb436c862d0c4a16f436b8145021a2d6c31582bd15aa03ec1b483b083db2abc5568f2b157505160bc86830b9a0bb40f7804b0c4a1a440f6893b00fa08b42e6804b006e00d45e083691a1216746c6892b0bf60d140a294bd25e107b6337868305da07bc054844900961894145869104de07b403e803b007200dc01a91c91d0a2f043628369053e025468481511e22448a140d25b050107be337827f0c624b7431582b915aa09b47428009089107b64b581ef06e2054441c81ed0bf62c6a0f7c1ef104a20cc55741ef845a130c4908d371a7a28542f887b906f207ba41cc83906e205444a78b1c89871304261496b92d634c46818ab506f20d045d9496b90720dc40a88b11129f0d1454a494796d62edc6528a4c927f294c5b78ca5177924ee3d4892312762e645d48bb10ade248249dc7a9127e37dc6928b0106f224ea49fc9231a020dc4495893b868a051454a492b961226ec57084c51241248e118822d139d114e26084528987345c50884c3124120e60a88838924317ec5924833828e20e2412cd1f15e2375c5ce8d55030620ca3d4c7a9104a17442e98b9c904b1ea45cc85d91ba51ea62e785d50bae2eba2b7c4c10986288a22acaf109822ba21e0c5fb0c0629a45f48c2513ce2cc460b805b078101a617686d90dae1a441ae83b307d6192c1f682450d0601a438081ab0e861d24403856f0c5a18942b5858317b616ec00981751f461c1432587010b9a1ea44908f67104a269c4c489ab12e226444d4893b0f72130422a4825801a004c008882512464bc459289110d8624ac55889870982263a495c96b098225b2491c38f073610c44a74921801a004c00889831316267c4d0899d14ae13043a68ac0904b17d430189588f530e9c31545ef87d20fac07d84ac80d30fb4034835d0b121d1c17686d70766176c4ea83eb06d2476c4be456f86ba1eac315416b801a191497b406986ba0bb436b82450db216241f48def0e8e05ac1f6801307660f7428f814102e201a4039810d031501a6341866f06ba248c14c82ed06d601a44fe839f12f615bc4bc892b12de251c19f80ad0bae20922b7c921127e02b40f84069871e1ea42f787050c9619143488ad50c1a1ce41ce832b04fe01a44bd893f0982175c49080ad03e226944d5856f1649248e325864512fe250462b80ad124505ae1f6800d0c8a0e242f3836b07ba147c0b584a92b3601f497b827e8953003400884a9043a0af40874c57928207c44c34bdb8c9619149558742973f0034322839d21ed0ece4f783b3048927be17486810db1166e3d087a50e8e0f6c36b43b387660e1c1ac859b0dea27bc3a4862d0b0638ec34082410c4a18b41f6864b0c920fac17686d706d61e7c44e839d28852c963db8abc94f712749914a33872e2462369cbdb220d0ece36983b28fa71f4c09945798af22c92507c4c10b9e359a369ca0f0da627bc63c86d3141e27bc78f4a198bf217ec6404a0f8da627bc1768b9f0db127be1ac86f50e85274601b807e8253283c094405d80ba2744511405d80ba016457049e5946627944dd8a19073205fc48c478b879a0d82369c64f0dae0bb417482408cfb315c53d805b13dd0ece33e878b0dc23c641ea83db0da61d2431683b30f211b4e3c5867d0efa23c43694f198f1619f447886d68f1719f42cd8f190db61e2c5cfc68104892e365bd8b8d173e291c5b9814b1e492e362e784c1171a2dc63db85fb157a0e545b841b3828e06ca680cab31a322da46808d2d1a1a08bc2eb83951e571edc2fd84c115793c9ea5d852e9e4b14bca5d81b28a5f0e542974f199e320ecc3c5c6d907aa1e2a78cc59b0cfa1cfc0b08e2318f30ba411f46e98bf631e233ecf250e8e1d0c31686e90c9a19f436c86d307aa19d478c4f2587b60d641ae8f1f8db21a0411f431f8982052c18f4f198f1a) (q (ReplayFast.packedGroup 6 0x944424929305e2457423f915a81cf0e3c36980e7045605141bb831922ba456c23f90a886ef45f48c3847f216905161c78399174a2e9c5248b4d16ae1ee40a2834106ee0b3439b439987322bf457f886314c605121ccc147068237946f38ce3195a0b3471540e781ce299459681471851039e1cc8b2f16722cec5908a3b16521744386837701cd0e661cc8c31028e29c21ccc5f90f72218c29388ff0976415c53c8c208297052c0c4818314ca298451d837914e1052e54883990bfa06040a58abf15862b343db84bb0a4d0e665fa8bf117f60de62fc84bb0f72149a1bac5dd0b2616ec2318375245e14ec9084375978e45dc8879061228a509473d42cb89a6464c36b422da66a53b436e877d0df619c434484d306b208b2055d3350ce21df434484d30dba1beca768359015608b63a38e23048102ae99a86710efa1a2426986dd29da02ac1ea837b0dae1da4350864c815753b436e877d0df619c434485ed0bf627fc36e877d0df61cfc2c1858d0b2215ac99a85dd0ce21a2426994ed06b21d2c2dc8769147a02ac1b593cf13c6312436b83a10d220b2c6fb8df9195e33ac6de8b01175237846af8c2d06f20b342ec822c859717542e68123176e2ee45c98a4d169e2d645d08b7716620ddc166822d89760d045524123845a051c5718b1316222bdc3db87750bfe2422055c2cb05da0b8c17786190baa048c6e38cb11622324c51b8bb70692017c0558375028e24ca091c7b90eea2414483890b11661f8c2848123149a2d3c5a38b59045e0ddc1a48a0507322ee2091c14715c62a4c4de8a850156131409146199bee248c6fc8caf190633ac5808ba90f720ddc1a483991c5117ee1ac86710dba3c1c9e883a306f60dac367864d0e321d1c31294928be31c6432645ed861653b22eac5d30ba22eda2e6c50903c722bc3f2905712121dd461981e31c1117163c586d68b7319c43be86890fc21a84a7e459d8c0e16bc24583dc8af319542a884088ae701149ea456f8b464f32193c32b064e0daa29fca3f0bda2aa43c8453da7fe3b6a297c0410caa51a2296c6790b6e110a261c08f18b1121604f80410c79115666a82ab2ad6213a229c6e309f910c659b917e83270d5c0c9406b813a0b4c997806b118d0fc6313867714f50f0601a809b024a558a1dcc03303dd0ede1528d5900564b82027c0190362013a1d9c53b004606c420c92970d090dc60238aa68697009c00b87d6863f0244347925b1b2d07beabe925b188107b618c8250836b006471841ab820e4fcc084416587da1b8c31d414b959e062453940a998ce31dc0548c8281cf12ec1f885f9045e1ee42b987dd0d864bac45c877901ce14f43a5842b09be16e2034c06904890516386852e81cf0fc425d8484819706040c18bf681530fc48b2406980d20bb436b86d906ba032c054856b1ed605f43a340cb86ba1fdc0be880681530bb436c868300d21b5c1ae83b3019602a4073870129da1b6c3a38f7f0c5a55240a2814b0f5205946958d19156634346928b690f720de43bd822f0982242446485fb0bf234b43538d2282cb0bb436c86830dae059456b82ed0db21a0c3d48b811b2635ec6c68d911ade0dc43db85fb0ef61304361857282cb1ea435386a9103a2b5c6bd8d8d1b22300c6c08cc503021ee4564414b81ce53b41b440e786ba1bac2c4863b0e8d02a606582ed0db21a0c36b866f06ba0ecc27f870129da190c36d86df2a921d1c7bf862d0c4a02a40a2836909fe05e43d480e70356052c56981ab09fe05e43d4814b03da2bb40b28dd68297052c0b28d9902a208b40da8d7883db05442869127116e14d42e288ee836b13040da414b82a208b40a58455162206d6749885b0a5a449a0a5c151029506ae11684ff0f5206ac5578ab9155a2ad43dc811b0982241448488c9116614b428241ab89fe1ea40a381ab09fe05e40a58d3d103a4c940d38a5b221106ae0a3822d09fe1ea43db81ab1a3e345469885fb141d06ae0a3814b951e046a073c94701ce4c9449f85fb16c61edc521822f029605945ce8a0f172d05960a5834515620dcc45d40e7928e13fc0bc80e70e1a24fc353881d081203ec0d385b902ca290c0c1814b221614c488740e794822de46528b6081530d7417686d909860d7406583b305da1b6427f87010db61d1c312862d29da039c99280a9028b0e240da40a987660bb436c80cb09fe1c0436d835d1efe53b43a386250c5a1b7caa485bd0d061b5c33780a9028a06aa054c4ff02f210c4348842b1366112436a8fa70012003c054912f025a07b449f83c125e22444361889903de052c5588a5083df2d9c2298b6483db08b40a8814703da2ad2073c35d01960ecc17686d909fe1c0436d87470c4a18b47bf95490dbe190ca7686830dae19bc07387af0d4e0f2407d85b9028a0d743a3862d0c4a16e4aa481ab036b04340ff41ab89fe05e489781650296476c5274165a3b62db20a2c4ff03b605e48978151028e476c55b40fb8b7a110a073c6250c5a0bb436c86830dae16f434881ef009610c407380fb028a0c7c0da81aa828b05141db85f51562298c9784145835605140b28d3283572c4c0b2c4e1245d03ee21880e701f6059458b8ca51a6d05961db8ab111fe241482b882125e215e41dc40fb88620c7c70540cb85da1b6434180690dae1a441ae83b303561d0c3a4834b0e0a193c31686250b06) (ReplayFast.packedGroup 6 0x229445388dd10521c44a6a832106ea31d488e4375a07e00fc838434fa0ee077489041eb83d6466a167c31b121907ae9dc919483c3450c04a81e110da0bd48ac41e1a84a1f5a0d9c6dd29da1df437d8359015619c4343816f28fe1da4537954907060a2c17c81b307320dac4f183a1034e4524abf916283671df433886dd0ed21beca76835902de1d1ca3f95490d0e02ac1cc877d0ce21b743b48f0702f63edc31a94ed0156278c0aa829b1cd206cc185814306ce04cc09f861a83671df433886dd0ed253b437d835918923c1c7db810b13c60c2c897850d20920774862416f8efa19c4343844d03f253b405583830dba1bec1ac87050d961cfc0b781eb06d61e8c3b48f0713c631241d085930bba399c5378e1f047607842dd83e7118a0f747b885790ec61354185871f100a020c0a582cf1d2e08b4a2f911681cf244448986c310420d3c64980e7151a06cc62a431399162f2c61d8a3318ed0786a7686dd0efa1bec055838306b219c4343873f02de07ac1b587a30c4e0c4a065c34903c2032c616817f1abd0c4e05586dd0efa3c1c2ee816905a611aa167c10b034e0a2c14d814b1392427a0b7c45b08be0f742da87a11e0d052e085814b06ea0c741ca859b028e0b3c2ba414b821605540a5850d209605bc0ee9047208a30f4821414b82962bdc1898a648297052c0a38de08b370c741ca8147165a273406e8b568aeb2c8c06f89c48a1b0c740a38394859f0c741ca80e501c2051c4e041eb8dba1df437d86710d0e07e4167876f0ed2309c78586090e3607aa1bdc56d06010d3e2e8877486031ee42e8837a859f0e6405541f9a9da02ac1c186dd0efa1bec1ac86710c8a0fac1f483ed059e0c040fc8523069e0e661e69532869f0d6436e836b13c60e8c78387390e8e18b4a9a43018ce21dbc3b486090b7618b431785dd0e8e1a1c3cf82e90dad0b3e2cd84d12a9d07e605581f9055f0e84a9941f98dba1df4a7686fb06b202ac0068645070619c43a585ed053608ec2e281f90d0e1ea4174836b13c631241c783a3173e3c1c2c9834f1e9e5524402935900fe1c140bd869115aa556c23a80db055e14341cc82cf13560c044c442cf8c061f9c3cb42af934225d44aa896512be180c12482cf055d1436286893d128225244a1857509822b02286c3ed07d2053c28685cd03ba0fb41f49301210241f401987288b9b46948d08033258d143683981dd23190d3e00680130dba1df437d81a30a1a0d3c4cd8945028e24e22e2c35905360fb41f585c51e0e0e8c31545c58bba16ec313846a873325544ad8951060315d4180437b90fa1b0c3ba434f92ae26344d2899b130a269c11586030f72283a0d9c56d03650b8e1d68070844b1da43d387a303e31b5c31a874681571b743be8671266a02ac1f583ed03e20d3c30b82250ede309c2dd422583e24cd405583eb07da0d3c1d786170ce21df434488230dba1bec006801129da0d641bd836b05c60bbc0848224869f3c1c2ee933883e31b743be86fb266a19c434484d301560fa41f685c5001a004ca768359073207c41a7876907521c7419a434f86f60e744fe834f2b250e6626986710efa1b740d681a50b2217343b4837b0732278a2e6c71d118117162c185b91e0e1c6c5e445b98bba18141ee41f18dba1df437d80ab03e214361f683e90aca160c9f6871b1e0d07c60f8850c8b37163420f450d81560fb41f593350a1a17742dd450da66a19c43be868909a61b7437d94ed06b23c1c9e8837b07460dac1ccc6cf0b8907c60558645266a19c43be868909a61b7437d94ed06b218940f887390e8d0e561ca839918520374671439981be03845ee4395945a2794504431d863a26e44d780e513610dd685790b3214e30f4856415582aa2a440c48183147508b68889105221630f488640aba66a08b405586710efa1a2426986dd0df653b41ac874702c20f3483287688603174428686c10ee9039e5d28bbd16722d745bc8395123102ae99a822d29da1df433886dd0ed20dec05584df0d12134c37d83590b22160c07385c50d9e278c1b583a1034e3bd2165d143030a4172073c6dd0efa1bec39f80e7266a08b478394ed0ce21da405585830c4a17742c9837b09be19c4344835905f21d2c1ba8a3d04820b2c137830105da194c4f1836b04fe16ec1d093730c3610ac2318439002a007c1cc859b2282441c0c2905a8b37007c17a886724b245340f691708733160c2c685910ad605141bb839925623e2455081238baa048a1ccc399233e41ec86c906715050e6627388a524b2526c8de4377a25e4ee488e43758b2218942ee85bb08c6391a073d335045a3c1ca76877d0ce21b743b4837b0156137c0738688845b4cd4338877d0d12134c36e86fb29da08b42ee860907ba1cfc2dc89fe845b4cd4338877d0d12134c1ac86dd27a20dec1d1836b0d9e07c42f89492815719c436e80ab0c9907c6312859a81cf134c1b080e70b8a0e7c56a40ab8ce21df436e86fb01561dbc3b487190b7102ae2f680aa8297051c06541458ad616340a540e78bba181c60e40aba66a53b436e877d0df619c434485fb0bba28f43b2837b0156148c269835905f21d2c11686250ad616442c6873f05961a4436786a30ca61944352836b13c60e840d3824104de09fc1ba85b709f211ac9fa80a302964534073814515862dd46ae8d57028e07c20a2d0ab0056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x193c368459b8b1a386a2bac0310cc915a600d8e7a8a4f0d74625423d812a08f2286c09314e9142604a8a6a89b7023c56343d789360f5a180c6710601131e04b94a2878b19e41e244c5812231ca25bc04715d510e61f58668877b011462840ed805603b21cdd40316a506ce1cd81b280d70fac03543998c2a17ba1cbc02f29350e5601f8e6086f71b9471a43798122365a1bbc13b1c7d00de01b8a5886eb026414243678cea337a1b0c03f19810d662c38bcc869f194cabb43498c2e368a18fc65528cd0c7601d945c86271b74a4f43018dba524a03bc4d900ee540a177d35b06e10b9e152847f10ee4c1447942e38636472a16dcf1513d90b6604a809923310b3e04a8099231d0b2e39c8731274e3c5430882af8b060f72117c8a524ca009c2998d52845b0094a234225812a2cdc93442158c1a183c36241f99f8644020f8c1a30acd07ae2bf8e4283c7183430786ba83c3133436241b38c0608520b7c60d07ba151c255416189b63a720aac2a721c9052e2c084d907b9051e2bf8ec6828b160c2c287310346559a094c3190636454a091c3310e69042e177956081cf0abc3b440e58992133434340cb978e032c8ea853323bd032e29a853b23a102b618c91708157458418c918881530c849064083a4ca232a02fc59324f9016e048953c80b30e7c72e8360809302ac0fc805905d201249e789fe809353b4055805905d21b743be86fb06b207e41c1836b00be278c1d0805b0092136c0b0954904760a6c3e993e680b753b405583830dba1df437d835900b20ba41b5805f074619c402e955325de193c56a404981560164a7683830dba1df437d835905d20dac02f83a31e0e164c338805d0e96012408580ad15aa193c32986510e8e5524a3f823b0c5a15ac52a8083034e0c2c07280a9053628f4a12843902521cb402d80cb11521a5c07081e113e1032e84b90ad207a429c73d90a480b731944f9805b150102b636e877d0ce253b405583830df60d6402c82e906d60174024810b03f2017c1d1838f0d060a2c3a586d703e218bc25b87050d9608ec072864d0e3e0c2c14d8a3d028e29540d3831301ce032c05681230f2e1e6434c86e88247325464c8a1906f502b661c8b3d015a27aa065d063207a0c7c82c405f8ce21df436e822480bb0eb41cf8768809309bc05580590d0653b41c186dd0efa1bec1ac82e906d607e4338874b0216017c34887a70ed23c1c56a85930c9e194c32887472a9251fc316856b0106069c185829b147a1ea4065805d0296051402481e302460ddc284414b82aa164c0a5415584e244120a5d0ab11d20b2a065c26f0dba1df437d805900be53b4055838306b20ba41b587a715aa193caa480830e8e18b4783947f0ce21da4185829b1d2e28f40d385930e96400413786fb2a92020c085814501963fc41678fe480bf042c13780ab00b21a0ca7683830dba1df437d835905d20dac0fc86710c9a1b5c31786350e8e1c1436587a30caa1c7c3b48f070b260c2c14d8a3d028e020c0d38e9700be052c116909b019709bc041831d28be0554804405f834e09bc041810b0516111c042816f11d20c7406581b304e2017c8a78c7322a506ce7fe8fff295a4012065c31d034e042c137804902aa032a0b7d0c904e23b4a0aac05f0d3901261c1808302aa012454381c5018e00520a3c80513a23d3a099c60f2921046e01a83c281cb08ac11889d680e30e7c03840598efa19c434381f929da02ac1c186dd0df60d643a5816f0e8e5524a3f95530c6a18942b581b305c607ac1a7846314de039402c823b010610e408d86912926368c3d987650752069c52a830b0cfa04a67fe8fd703ba3fd202cca6f00b204a4117805f0cd604cc16d82d90bf212ec180814714710b665d182d91be1051e11785f906022eec67c85d3028e03841de42db976a381c16cc883283a218a099ca31175a38046fa8de3098a1ee4099412986ea13140948a4b160a2c1c5808af50f7a04ce2fc852682531314118866b16322c3416d8af880b329bc02c837515c22ba45718ae515be08c41bc40e585ce0d9c099836b006a027c1d7810e80b308bc53780e5072a016432686531b4503961178a6f072a01641d79337066604a202cc0591b7e288c6de8db31b86335c60a87bd0bb2039202cc5d3028e01645138dc51b9236dc66e8c1b0f7203961cb81811a9d01663de8059140628844f084bd072e0394512822f0bf206044ae405985b20d2402c8bd9098e15a21cac9cb172a2e3c5c98b9717220de626382db8bf20dea08dc439023627c46388c6918da31942ec839482370de41cc84c50f72046c293890710860b6c64785f918f50de64fa89f306f227da21ccb431682270c5a28b47169217e425d823106010e666448c9318fe325c2e9839483c317e40f043958bf208421bac9bd135a26e44db8379137d07ae3be816f29da1b7437d83590e8e19c434381eb0ede10d41a7c0ab053639a20f5c1b30dba1df437d94ed06b205bc3a3862503f20e8c3d986b3090d06ce36e877d0df653b41ac816f0e8e18d431686710d0e02ac783829b193a1b743be80ab0ce21da41cc81b283c312ec1bd41b383661b74a76877d0df60d6405586710d0e05bca3f87470ed23c1c14d8a6f0b2655240fc83830e760be43a5836b13c60e840d3830b1cd2050c21c813f002a007c0f0814502aa0b3c0f5834f09ce) (ReplayFast.packedGroup 6 0x3a5c82887c90fb2044c1389259115a26bc741818309cd0db60fb804522d618448b743678642366c74f871286bf023c48a43578ca218d426984d106de158c20441f78ca219dc1f5930d03ed0ba61ee84730c0a110a0fbc4990ca21034a9585810cee12141e282e9088613440fb845f07ba10a41b382150c1e19fc3b5958700b107de24c8677078a0ba40fb844285d31264328840d2a56160433b85b51ca507de24c8651081a1ae433b848509a216a40fb941f05d2561c3cc41f7848a19441e28499081a073c03b8677090a2c7c71c86bf15461e9c3ae81f7057e110c12082772939073e007800b0c7901de24c86510cee0fac03b8447088600242da85af081a54ac2c083dd09ae073c55141f7809a115a03bc49900ee33840fb4347a2d2438491791a5238637a43c841f78932194403b809d296e3b1433b83eb039e4c8a0e2d0d1054a46f203bc651093201dc0e281f706ae0d1c004835f296e16bc723435786ae32ca1a3c1f7038a01dc24c952b068e4d9472b8e4683ef071424c86511c9613443288e4b043e152421441c580ee1264328867700761ae4206952b0c721604268834706f607141ee845f0bd617140b981b90ac50716328862306ce08543078e4708e61b3c33f876b06ae312203bc4990ca207141e483d507a60db40ba8177194e0dfc1c681f700ee066c989803b081a18e4268876b0f4a0f720cdce4b043e15645e140778ca212646538677090a111c22180090b6a1034a9583dd09ae106c50086bf15464c4c0cd82bf0eba01dc3e5436d87a6126432886771e7e20ec1af840d2a560d1c29684431e0a176c500851d0fee1e021afc65109323cfc33b836c838b12643288677038a3cfc1af836d8012011441a94b7088e3c8c2da851d0b9a158c30885c486bf19440e284991e7e20eca95867707d60d1c29684430bb641521a3c651081a3cfc268863906b2178c2a5860f08e63c1c28e41c5893219dc0ba8177194e20ec0ff81c50bd6110a19fc4990cee078c304952b00124f0a174d2e3053a0ba435f42df854a08b216ac27304ea0daa12cc27304ea24b412bc30906d50956092874480ef0eb45af82bb0ec2182403b825704aa096432685c307da39fc8eb8e95035901de12c80130fc601dc3b081cf8eba193203bc6170fc61d2c09e8013001e0b7c1d6836b06da3ea412a8259296e1f1c312856b0f661abc15d86a9296219343af875307e60d7c25d80770be636046c18c011a0e35046c28d890b8e17dc19f83930ef24c5c3648eec80ef17cc00794b7097615ac3a5836d00ee172c30087b90ae2073c1a384bd05aa165c2cc924a868f317c5c342d58be60db498b8dab171635346d3834707120e4c42f82d5195115c66c78da11b3a17442b847b9848a0a648da45f38f7a1ee43dd8e0c8b97300c6038c0b181a30242e885f30f7615c225dc22b1f3e3b9c7d785a3180d01de3f287bb00ee12ec1158be489771f9c68585cb262d01de25e84bb097e344c03b8a128b9717442e58d268fcf18042f98bea8fcb34a469a8bed1a7634e42e885f304561ee42b8c5710ef10d7e65b835f034d0fce2bf83f28f8f1f1c30b87e3027204f400782df075a0dac7d4825704aa09643f2821f196e1e043f347e59792069c95981070e8e1e04916921721ce49045aa8cda8f031b743c086fc8f8f185c3f18139027a0eb412b825504b21f943e381a70c1e157c3d994b10fcf46ac911922d0bb247c230bc61706920aec7bd47e5827a3ea412b8259081a2f2409c800f05be0eb412a81a72566041c3f287b32962485c911847f21cd1f961d687a505891f8e09c83ad04aa1ebc40e86250c1e069c13b81cc85cb0b946da47e18e7e4cea3eec24104860a2c17c8ea2821f027c4d983cf0942177408782190b791f4e10282a514f91ede8de822d203512de02384b68f5300a41ca47999cba1afa1cac0930fad09e613c83948e571cac99381168f2f00b42418ccd19a90b1e18c82c68f23081474d478b8a6232823bbc5231d611dd6156945525fa0f423b2c3771c9d1d8e08880d883f707ec2f095828e9b16142dc473b89aa16e2087c03d021d1cde1f48cd280df18d4313806f1e2901ce03980c482631354098406d87d601b2396c091054a4a243e4472981a2034c1458a068e3f120415583d88e3b1e1434444c385563354261884e8e374f4c224845f07b9127e24f83dc8a87143c2a184f48e331bac9a34717812a022c8354715893a0f72368cdad0f890f46047802907a11b06368802f0d811b4636890a7004a3f7a368c02b00521b42388cfcd1782185408b46eb86b64e42374c3cd06691b4e155869c8da300847ff46c18052008c7f146a79f9e4cf420646a5810e1a8e00d87d08d3b00a4a0946978b260f3a347c13b23491a16a3982f685c70c5c171467d81320a22334d1c1238631148e646658016003c08b9465035518ee537817882ab18ec0aa90c88c770a9415591c68c3316ac1ee46118ca20fa436e84868c0700ec2ae8ed5006e06e430a812c8bff002400781a88bfb0e9c53b442181fe3b5a170c60d22350b7616e82e1274904561ac8115008210822fdc32f0eed12de2ed936f096d17e671e87388843189c21045f1813230aa154c025055102ce04780b2868355ec02441e78682079a2f7c0312aad17b628c8ce68bb3196461f45d581223ada2e6c4991dfd10c604a84308b8b)) (q (ReplayFast.packedGroup 6 0x19dc221848d891a1c520f4c4cb03d1123e247849e81f7189c07d4579827a3ca22b8c00f2531156632a86e308a61cbc0058e3c897712ec9b14339867206b22abc13d007a09322a3c3ff01c50e1e3218eef070e1bea28ec0410815142e01d840a897b311c25dc641119d0e1e1c3878e896f2c7c1c1c3830539118e27e84f70dbe42fa21ac03b0936125c21a8463057e1074207864309ea162c39e449989a2107a242c09f03061114230813688bf027c02081ab02961032204cc470e76239a202c8e3103253921f9cb8923810fc672081331bd50f169b0817686cf0a9c1b3434781620d1a09bc1ab026e3c5c1e68eca87270c843e9436fa4d24c84a6a436da3ea1e548f74359a04a06c489243478aa204ca19fc6050c1a110a10fc09f1dd107ae36f848683c74d8c2ee8c46839f1b941ee83ff0a9e13f20cdc8570aa6190c10f418d8cb213e425b84fc826318ec12240ef8cae18dc2a884b709f101de2998844801319dc328849900ee00240228e4b1d9a087c2ac80ef09ae04c4328935f1b724c8a098c4990ca2002410f85490ab2392c76680ef09ae0f7429189dd010a02c433b845f0886164c2ef84e7114e498c5f0868c8167426c00c8fe680131264004809d278633ec67080b109be04c2004c0b100ee073c24c86510cee121405993c308860024206952b0b021344291818d0336117c15f84290aae08540f1829f0d0607ac92291af21d6081474d82a9ab0e47320f5c4df0ca207dc85d906906b228bc120958704de01e48c6872d1c8e006c88b419b816219dc328849900ee02cc9e180092a56148c221840d09a2137c23986232ace10e492181f7235506368b981f7228502ce0f585230932063431c803b003e164c0588485033602440598e970a0d02ce24280b10b2612640c686390a46066c33b88a10bba00ec30282a9003e02cc0e785230b260cfc22d89ed061605d20cdd04101160d1a0c6c0b30162137c24c86510cee111c004840d2a56160430284390ac502ce2c980b100ee12643288677090a07ac29180b3035e46ac0cd84e721d645cc452820500522f4c0c6435f9ebe4652059c5930162137c03b81cf0932194433b84850a4618142de85e10bb605cc2738ec106be066c8459131284202ca1afd0bb20d2445c3528359a28600a485d40b38336077487580b322e50d5e3919324868f00ec00f850b1fcd0cfe048916b0a0e0ba483a8f5f20e50ba600b902885531944653931307ba0f2c1ed84d328b507de2d2819a83d702c426f80770932194433b952b0812002401d94b32786111c2ee80fb0b79066e06488f7114e1e4c93194f90d8903ee312860508521022077c0770932194433b86bf15460cfc70940b1816203bc07d84990ca23cfc1748009278616c427485cc81f701dc24c86510cee03ec313819b1d7a15e400481f7088d066e31380770932194433b84d109ae111c35f8aa31516154470940fb81f6126461781cf2ab245ba0c1c5b10c3103ee24c8c2f039e16c42d583dd0a8213e436f916e81df02c403b81cf0932194433b80ef088e110c0048085013a164c206952b0b02181407d862f0bc2176c914842922d248c484091a5179e449c0c18c7481df48a405884990ca2117c8b4821f0a92066a058c4990ca212140588ce101de438484081eb104e54ac20491c30076104c8138017022609c4154831723d507ae24280b101de0d5c24c845b02f6194429181eb057e16e42ab93c3001210341a39587085107ae24280b101de0d5c870849919c242040438029089a073c2c08547123a3af491791c300760c8481388e1002e044c138884b0fde1fd403080bb0362076c0f5912686af02c407780770932194433b8485088e110c0428593234a4384918820503b2060e415882d10a623ec61a40ef80ee1264328867701de1034a9585810aa2152c15f84430b56060c1ee42bf88be0d5a077c3590cee12646708077039e19442428009008e4f0c22385b10b56116c72d83dd0a82329c2048e470b1a0d7c3628aa30d9e1a0c33f82bf07920f2c077435f9c261ebc35f83c907961a0c33f80ef81de09121acc4990ca219dc79f82e900124f0c2238f230b620d5e22d83dc85d312643288677081a54ac2a584e906b2110a058d22900ee126432886770162111c2218009013a16c42d5840d2a5616042a882e90307135c72640b180ee073c24c86510cee02c4a958409001213449e185b106b2396c0c19322816301dc24c86510cee15442a5854101623af400493c30b7207de2698e4c8163152c2a084610aa205ec2428fcd00ee1014268863d08e602142f5836921c6469c91b908323da00a4102831b1db62c9c7dc80b110d9060e70987af0d7e0f34753413180ee19442de860907e101de0e784990cee121403b81f70012007c0238045007620d4a5b84470b2604c48b48357227640e400c818286af33848409127234a3a2c87041838b8a46c487c924d227647740478205064206c45e2413182620db424c81cf00ee07dc00494b70b2600ec00f848507d6060c670861121ce3a5c8d5808f1d1624544789088830704c41b6849903ee0024a5b8677088e164c01d801f090a1714814923721c6469c00c835e82630db424c81cf00ee07dc0048835008a1944a5b85af0b6a19dc223835707ba329c2c98485217a00ec023801f225244647fc909b222e338404782050262) (q (ReplayFast.packedGroup 6 0x8de02386590aa24f543188a6d046e150c21442378cb21b8c1f480470c9a03bc09d855127aa18c405284630d5a1ac411b880704d1118e2588e150a990a46072829108c643424a7c4751869118e873865914da1abc7f380470cb242ac01187ae85230a4401080e50cb2118c3578a6d205922c631284b088c700a432c8a6d12550eee2588e150c2a06f4231429181ca0e5446a83bb23e247cc8fa91ed03d60a448f743bb81ca011c32c87ae81cb432407283bb0caa0fa408f91c48777039432a86e30e2a22c48a640e5929e1b941dd801f005200844a88641239245342a9813d10ae1a0c80a85b30ab20f7420d91c508161df407249518f7a45321ddc94f01261f6444b91c917be47148e38e810776164c22693d11e0e2e0c99a494fa37a253c01491c90dbe45344a88714929f47244a789518ca2472c8e691c7090231ac8c6494f8d5e453417194cc9163473486489c723190d1e0048346904b1954a3a41fd805607f22fcc6550bf106f62b981bc80c3008c03041a1834222c22acc62510491536371854c881315442ac43d588124d8a16ec3d505b90d6e1ad8a1a8bb3011c2ec46038272180a2cbc0450b2d1c6e339871a822b161c08a453f871a14fa2cdc6250b3525263028b0e928f1b8c73a40b189be02c2359c6df0d65185e2ed861683d70fb40f5484d87da21324a2c1391dc1132e338951c85b713a416d42e189960b824a1c06b1d310e6626783989283195cab941458c4a051249fc6511c5d098e0158262837b04e40de422b845632f249ec0471d9124ee04a88f491b7236c63749398b4e3242499d02b225633dc8b6450d85561432496cc6f1082224c14f92930d0924ae6d8900091ef025c47b458b93b60a1a079c58b01e6102a254c4a90b75248e2348a2b09331264a83841e8497025c12582f080c306c40304921a0ea49c480d491d862e24662d180972a4e237c6ba941a922324448f749158c5a161c72349138dc21642301c60301e9244647891f2921b178c28f476f8f22073a39dc26f0e7504ce3b381330edd242e18782f2921314c429991708ebb1d7465d424984920a12418c671266a547422686c717f91a1e33880490efa20c43434907a7a204cc78349058d8e1a6a02ec6710dba1df402e473d88fa54120e8c1d10e7923fe8b88139225d23de3ec88972a090eee24083ba91e71b9402288570aa616cc27c85d1049a4fac1e58b9a8eef2aa43bb8d6883c319d43cf864f03c2387a477d16522e200ec73a48e9854a3b3a3bac4810ee9232632887bc91830fb447848bb80761b9442b8553037222e42d9812c9173154c01b47918dca1e42459d2c3072d1cde3068736915f08145f748a9910e498c1bc48a5865a2272450c1db24c64f220eac3e903a90d0636e83408f67183420384b28a8b005c71840b1a90e1b9404e80b110661fc43d94143828614b42a2854f057d220e8d08009235116f604885bc90ff19546bb43e7883a0f9a3ffc02504e21ffa270c15517ce43a21e2c4ff09c20f12431c6791941217e1f593f924e1042614f81088b7f193c2df485b89fe3b62421c5310a0d20e6012802b1fcd20ce32a9348904b00ec2a481c10ba11ffe04a87d7109655f21f8c49b0c4a0fc420e87fe904700947f44821804a408a396c02b0e5920669178b8924551ffe67993f4868f4a641a3854b0a820afa3d9c5b70cf220ec6b9820d0daa18943d947f18c8616dc359867908964f4c203849710f11ace2a0940e8cff4dc43b841a18b6e190c33c852d08861acc0d040598ee21d9c33f8059080115362a690bf09e91ece3d983c907462a5a1f8c03b00d90d1e1bd92990dca16dc33c86370a960fc42f2876f068e1d9a3f7c2ad0a191f9e8d0865123511f962c988568fc7145c02441cf827a073a02fcaa91ad2148c02f47d38b3e0cbc0218e111daa165c30a8f8c8f8f14d423847bd8dca1c523ddc5a119211ae664886b90a0d1ee635c84708f5f0264a668c6311e91e6623e92571c1e35f2304c5550c111e462d68e268ef30c6c67847618ffe35f23afc031136916fe92c92650f3e19d401992bf10ee0c3c14f889d087e1b122a1c6e30c5a18942df85428ebb1fc49524755a22e35a48d540fb8aa21b8c31b8a1d09f239ac7c8803b01f51d4e2988d65114a11c23a2c47d095d1cf64258d9a86cf1e541b346af8aa61aba206c041081a103a39dc4132a851c8e29188588e2b01142a98857027a39ba389c4ff0091068e0d1931903511b269498eda8d7f06a41378eba880b101410746b988ea4e0a34fc31929c5164632a855d008a1a7c99d85910e69182632b86e307da04f47b8832f08a61ce43048f910ec219322f7c31b0bdd182e305803680e309dc01c8c8d00e20992357c6df027a01147378802881b178420646a98ec208da077c6e301dd180e2ae8ed50c0603fc01b46a586064be2341c5ad2b0518f60128cbe8c771d5403e458b8b16161c03e4639899a01a230cc4c91db9185e27493c689ef154c09e84f68bef0c5c95045f388fe0f62157c605055d17ae18b91708bc3150424945df8c1a0f722eec4cd0d79149629289208ba304b40d245cd8dc613ec4fd84528b97184c1ab45c7874e2e6a0f5c65303d516f615588f48b733a2447a43019e0e184c18045a9805a4fa20e3c19d038d0d4e39783530e7116661c6955e8b2f15740d6449f8dc6396c2d884fa8887) (ReplayFast.packedGroup 6 0x4f5408b88f1027653141ff854726d607a420485210bf21bcc3b5931506fe0df4779417782ee006400d8fd882ef3fdc00b904e81eb03d40dd803b01f61b9486891f32b0e07148de919502ee1f94464915882ef0e4c26d852308ea12041a191ee81eb039407a8335131203ec3728177284a154c09e87bd10ae0634328859308361bb4842801b225505de07d86b101ca06ec07d86e502ed1986844801b225d106e88c801b20e50cd607d86b101ca03ec0dd95870dca05dc20d83352155106e072803b02aa1b9400180010aa604f442b85590b260ffc20d812f081601fc23a826f0866223c449889724b24a4c3ed824f18b6463219ac66122e105de01d817b2b0e0cdc1618155066a05dc35b4335a66e1c4485e9311267d03d607a897901ea06ec403958701f61ac409d86e512da0cd416190e7066e1ab43f2914c8d5b47cc8ca91ef237a0c84a7540f583761ab409d8cf501e91ab60dd88072b0e0cdc07d896d0d5a439a35bd0e9217605545f390c88d5b04ec19a86b10dca0b0c07281550d5a05de171854302ee4632356c13b07de23bc330c97f2299150e171820517a90cd67e690bd1bb90a4624086d2837703ec37280e507d206ec059898b0a8622e414886592686263c19a902f003244ba19ac0470cb20c6ca93893d09860a7c1398275227a4d7c91988750669150e09e88f2852322e44748858837703ec37283e902760a4486881bb0a8643220ddc1bb215642ec92f86b121c90a4607d81bb0dca03941f4829122b247cc8ca82050d5a196433046ada036014c8de81c500060004acb8d9a837704ec3728553031a06ea148c13b01f61b9407283e9052219640c6854d2686148c8b5923700020c6c8d582051b0d0a464c1813b05c605dc1718003000246348e582050521150e32c854d0d590a4676d941b10ce164c5e994771bb907f68438017205905de00086b681f705dc32a85510dc603ec01d811708ea07f487590d108c642ea0fec1770aa21b8c32a842b01f600ec08b83e90c9a4f542a187390e2a03944a384752b0e0c3c00184df0f520a448de9159232a08140e281fc8f53000c8b991cd235e081415281fc8523118ca1c8f5f231903ee21581770caa039414880fb01650a460bb86550dc61c542a880e500060a4445c895d1316263c3d48463062e11d40528858931f402400c91169317406c00c911c92bb40c400c91309173400400c910890b3405400c9118852310ac0bb865501f704ec07d417781ca000c000829102ee561c87490d121921abe18c83bb9102066e145887282ef0a440728177008a154c21580b321a243ac85d94a5250231bc23a819b14ce4f147c8429181ca05dc148958707761aba420c2a50505201eac385531172201c42c46afab0e47348c685a70e3e47248e386510d5d0a460bb8045027a154c4208659052218c2420c0e502ee25741ddc98f232a07141dd91f5131621024c7c96f058f0b1c8d6498da012005c834495d82ee46f44ae918d0b4e529438f9281238e31bc4c5c475185d261e80a801720e525be15280030002243c144830f10aa15e4416820303b21db40fac59308ea066a0bbc1f5215607d44b7958721924344072898721a22624000831710e605dc8734989a082006c84d496f83ea03944b790c9130a43444c3d29b21c5261682080171fcd25be07280b3027619642a690e683eb07d48ac81f512de561c4c1d14d058e45c24b7c1f501ca25bc8b8897f80020c6435b496f83ea039426f914d0cb2400400c943b221215348b747efa0ba005c80041f583ea25bcac391bd23ea1fbc8cf85a7054a0dba3f7d1950b4e1fbc8f791f112f71b7c0ea91ec92f347c44bac1770c3925be4b781f501ca406c00c911d23da25c6a8491f092df07d4072896ba036005c83a41f592d607d24b6c13b1d6603d24b5c8e901c91ade35b887282ef04ec28b8aa906163ad40bb4965a062005c845495f8dbe145c30f42a9a05e005c84441f583ea0aa44aec0e5239a40c432c8019226204ec2a6924283eb07d44ae958723952576072800306361ea4ac3918c83eb257481780e50856005c00c912f239642240fa8659008e1c448d6936d06d20814a38495d81ca000c18d87a92012039400c911701ca000c440828b0c3a46aa3d4c2050b4e506a072c09901c916ce18c887281cb1ea42d980e50dc6195438a90aa81cb1ea487487a912ba039412390d106320554487495d8f5225740ea86df21cd257632885b30f5248d435790aa92b7212c42a94a891770a6c43945b3813203949c987a921a106ee09e86e510ae16cc02285530ba213e445d81ba92ab05b406747e5a2b247bc3f286ec837705b40dd80cf819e090a4a8c7f923590eee21591ef0dda164c1dd88d58c86215a376c2ad00563a04076888f040649643768578900f2cfcaa647a9a8fa039235ac2431f020912358c6511099171e3ed92d88777154c09e8573077608822c7c2b905a9153636f88610a2e33b418583b50c8d13de2c785d085234cec2c78f3726de06942e384f681cb0394148854d0cb20fa4372934321c519869a191ec8a9b153432c83e90dca4d0c3de86b114da45ac0498029000e096c3d488d5246640a424086b50d36164c32f866115524a9489446b18cb20fa437286ada68648d22a6c65910990a46072842b046e0a422a1c6130d5a12c2231c5a718de224c949875b1afd)))) (q (q (ReplayFast.packedGroup 6 0x24b4a0b8475205e209c7e980230a8253dc3d7866524d60aa2072c0a50cb20d84058836900820394348865923ea47a41b685a7047a1d8414f84752b0e44f47e9935d09b22e12072c0950d22196418d890f1102505c14f828b227a39e4395831b05ee219c46e80e50f2a1c3c32e8da881cb40c411992430c3a44c2058c0e50dca0fa432c934323da0254ac386e507d219649a180a5008248d4a52921f01624a0408b933b08ea35c435940ed970a44f2072c3e90cb21b949a1923707d219643729343246a029402086e51ce2152c29186910d061a9c2f0840d029647b404a831b121e24c414f8b851ab502c637280a50a9613b4a46877f0bc210340a58664814b02c486880e5001202c4052813d008a251c35b80e5008a04f42a9865903d1029605880e50012029407690b721724294a6790c281db0394058800921ca03bc37186550aa20394076883306d2002405282c3016203d486390a9005e4954153884f17ae331c92c89d281eb02c405290ab24be4322077c0b121a202c405280e500121ada052c0b1217602c486880b101ca002407a80a521ca02c4ac380ef008e19643888191215603940588659030e19cc108418781ca002407a804725221eb40588985030d084643090e6830f0da404a91030f2a3b6c0fa8187181d07d63ca89308323039407a90ea81df439c02380e5252201b432c886101de209c99d843d0d6503be36f80e5265e02742a084f309da1184a468a9b0a7e122c6f640e9881616c41f340b181d202c407786550dc61c548a140ef816203bc8c682c7232903ee0158840816303bc07480b101ca00240aa80fb0caa1b8c38a914d22b200ac14140fb832207d48f791f3237a47d428480fb0b2623520fac1f5239625bca3e41f5811e0d948e681f5238d06468a6917106ca4562077c0e901ca00240c8813b027a561c45c80ef22d90646023865901d20394004806d0322154c0f4c573044229fcac38429092e13da0c8d58722da1fbc077c92b0b7903a605880e9014a03bc1af918c81df05ec07486550aa21b8c07680e5001202c4052820501dd05ce1e587b081df0b0c1b4815517ad03b699b8c19074e1ce2052c6e30aa219540728009008e029431892a727aa561c2cd842881d303a407691cb1ebe47ca076c0e901ca002405883ef02aa05ec19b82c306d208dc40e8fcd19a232d43868cc681d30394004958701d200a491e91ad205e02442de8cd5055608140298dae81d3039400480472b0e1964074802901da03bc04781e9068d03b64c5834301da263a077c335232903a60bd958701620394004804725221eb432c813b26521534036874301d2103c99d81cb122903a632c804702f604ec072871101620da4036932d2522148c2a080e3032208442758e4702e618bc0ed935d08ea46ac10280ef1816303c38480e88423011c32c800907d219347138673088210ec1ee91ab0d4e3f4c10284d91816303c6038c091802297c5ff89df0afa17d434985c904210d1e2de91ee832316ac2748e4681c71bac98940b181ca002437280f50cf202c42db8857106606441c99487068e003c09d8449296e4f4ca12840701c63c8c23984350d8245b48a68409a95a450a1c9c39301ca16dc0588679001203d40c89487068e003c09d8449296e4f4c23a840701c63c8c23984351d2e05544a843938dca03942db88570cf2002407a83ef0e0a0cdca188236868f16dc26f9299068e101c78742378586055438286ad0a86463411b8882832303942db80b10cf21b9400483e9261a1fc4007929906f6241c09986f9048654dc12240e5872603940c884090caa1b8c38a9166881310240729224832303942618190832f497c910412d832e04b2261cf5f23d1102607291e9032203941b291a2846f02444bf8c5c83770a7c34241918322039420491c101ca08dc9124191832203948e081bb01ca0ab60f5921e832303940c885532382196453682ac832306440dd42ad808e1964156882683770394911419181ca470407295870376148c8b391a3032247a20ddc0470cb2209c99d93d51c2a1aca0c8c20500521c1418d819117a6219c0dd4409881203948e044098dca03941f486592686487a1c9c0e521bd0dfe33985c283eb11540fa94fa86fb0d9491e40fba2b247cc07d8220866b02440f4c029046906ee76d922481f711d422a40f58cf21b942e140ef902e318c3fc40ed8636130a074c003000208143e081d281cb039407480ed1d2e03b407480fb01ea19543de80e507d204ec07786b1130a1fbc4c3811f12d606ec00b90690eea42120ddd0090eea40ea076c0f50aa2195407d86e508560fa401d831d128e103c9ea811711e204ec1ff854726d607a420485210bf21bdc37986210ed503a607a80fb01ca10ac0dd80e9131603a421580fb01ea06ec32a87bd027603bc31b86b1237a43442c982a522b203b462791ee81db4084803820501d903a621580fb01ea06ec07480e501f603d432a87bd085622e4059898f0d620cd442c8775068744ac00c902a866b154432a8047014a0ab69ea88b1267503a621580fb01ea06ec32a87bd0aa2039409d8d6901de18dc2c986b122de03a486490e524be42ea074c0e9231a40248d482ad189d03a6001820501d20c5ca0d40e9840a000c000833500a6471c24080e91d010cd614890188377154432a86e507d200ec18e8947081e) (q (ReplayFast.packedGroup 6 0x48a408f923108c603be36d922c81d301d41b290e081630da40aa82c3199102962408c6a80f3061c0244075816204f42a980a5008201e403a849b119e12ec2058643022a13e203ac07500f20634911407980ea03a48d180a5008202c409e894700f201d42a988d901d205cc8f440e98162154c0528041093612f407484ba80eb01d407980ef014a0104058813d128e154c46c91f323ea47bc8ca85a70a1101d603a842b031a46ac03a80a5008202c409e842b031a251c92080f300ea10ac0c680a50162154c46c8b89247501d603a91f1014a0104058813d128e154c03a924111b248ec079831902030a9c0724075814a02c42a98041027a251c0798247085603bc36f880309f228747c8840b04320ef42bc81bf00ea08e41994079816204f4052804107d2005405885530c62209c09e80a5008203fc08081a500f20dc2079c0f30856048c8e4818d81de02c409e8553014a010436f880309f225247c84123816204f42a980a500821964413933b094a18b49b788c281e702c409e80a5250a03bc02089472b0e026440391cd237a41cc88c918d294a07742d38b3481df03bc091922301e6048c8f840f382460294058813d0aa61b946ee8593031a01044a388d901e6065c1018099239246ac0e7c1d9105220ac43488531e72495491e4197814a0104058813d0aa61b9427c818d0aae15e40d28b3f12a903ce05280b1027a154c37284f90082251c1f48015100e3dd420e80f282e748941f99220824702c42a9813d1bba16b437284f90a1e073c05280410926102c3de864109ae1344a8591ed0162154c0528041027a37742d686e509f2143c0e78493081623643de864109ae1344a85818d128e471491b91a7171248ca058c0a5008202c432a85510dc60c7c29788d9081e092ca2781230b1a05ca091c0a5016219542a888cf04961b8c1f480410c9a236433d840f063e14bca278c230b1a048c8d1894709be144c99d84f52b0e247c2c991e92382065c89a918320be07741538224832f065c8e0424b81621b8c32a83e9014a19343388551119e048c8d188d90496480c8c092212b0e497c8e04123814a010405886550aa2103c46c852f0dc6048c125944f0b1a4cea125c6e30caa0fa405280410c9a1544207933b26de163435484f4824702c4371865507d20294020864d128e04ec29784750aa2233c46c831f063a124c091944f0cf605cc289878709ea1c0448f859305f202642198893112e4a4c3ed82cf05ba5094648824b228252148a5424b849649548af42dd8866225c3ed88932526223c92c802f192221ec16e82ff8036447216ed4a920f10b3eac3918d0dc61954052855111b20c7c18e852f0926513c0b9809908ea144c27a859308664a04ac3823da94a46f20b9c35302e61d22091c0b12b0e0294297831d09261b8c32a83e9008219344a3813b001e15449ea831f0ce2151c43c85e70c320d4c9bd87a3047a12dc9ba9307024508f697c82430662209211bc1dd009d08ce2d38c74826f04dc26a81aa8297009480040e58132243a058c14b22b2052c8f980e50012052c8f480b101ca052c35891bd06420cdc4bd80a511b2481c0ea84f106d246ac17f91f482970394119823d0296029446c8523001219442539171230a0c648a395271e720a7c433916b1b762b520a5c14b046649020a5c23d014a039446c85230ca2129c11b866f029508f611980e50162455405288d90a46129c02091e500120b3c328831b1db6219c46e890f11020a7c1458931127e09043c9866f2a761002119c0b101ca0fa436f8651090e08cc8b58237862e00bc8d38095077508ce1f486df0ca2121c052914d2396002416788d90a461944253804106362204487828b053e24c43c984012a7609020a5c317005e24c465c929c81db00bc0a540e581da456407691ef01da03948f84191813202548d140e5832203b40724221a4aa4652072c2a723e6039401780a50642366c92c91e9013230dc97387c9051644744c5824500360c2483a819b813651aa0c8c0b101da46f2094c2dd058103b6076916d01da45c4058914d1712450a076c0b101da48ec91e80e50252471c017922101320eea076c0ed0162533c8e4414b833630da077c0a5013e126c2db94b681db02c407781910295039607680e48323533c8c691c51db621a445e8191238247340f4c795226d064605280ed01e9061e45f890681df03bc0a5d1cb24be46b2077c31b01de00bca2840ef81de03b4167831b238a22043be828b0996090408bc2ed1fa103be1f489ff238903b632080a50082027c24d8c4703c6111c3f885b1035613540c185410a1e102c20e858d026e33841c340e58dbe029404f849b119e152c22f85ab0a2611142f4948c816302945be80b123de02945be80b122da02945be80b1247a02945be80b1247602c40528b7d2b0e40ac8d4831b012a2204119828b0c3a44aa058c0e50162450a072c0b1232a03b405880a50cb203d407280ee81eb19cc6bb40efa35a561c8d191af20121e5449880990a4608cc3aa40ed8162469a072c6e50162170c33891a68163039407780b122b245c40528659012a459c8b9892d0b4e29b423a94fb104e3f4c14f854129ee03b2077c0e501621b9432c83e9268645aa072c659014a010424d88cf0a82152c22f862f14da1212058c0b101ca47cc04a8659014a01041f49245244a) (ReplayFast.packedGroup 6 0x18600c80608a9b02442a645438062150a30cc42b014908c611889608bfb0fb433b939a8bf3028451445f5805a27a22f4c6270acd178636686ab26b9175e3a28fea888304f422045c98a76240c76d45ad8a660322233c097250222ac3eb942f2a09024e23f8093005a119a2d4c02d09060aac36883788b3b0fac32986770c99166e29983328b1b195c26a458b804e3f7a2c4c47f18dd15f601680271fe515e618094b68aef120c242457381d2155e2d0928111561ee4219440590564a4c202443d8dbe10f4aac45538086152a2a8c47509090ef604783bc8a9b0264a6c44059d821694064840505ed021e0108086880b10140ec454b827201b2201c403078a0322043c0870a950796338848105560244418828b06f20794427844d0f9e2414a85454b822620fa2a3c59d0e35150e01480231fd1150620686088a7f194ca58452f8ca62132290c5170dfd0aee15d879c824f049c9d245098a1247a2113c22704c914268f7951923e513ee2d1804909fe3734272844d114e52d499a43f38092146428d83350b6a0fca278c5a7098e113427844f78132397a279d43f250d13c6007809522fe326c0eb43c380621de215dc03f0576194c96e84a10cee0f0c93085fc89db025449744eb8696400226cc5c112f9135e29a81f481a303441c293a489ab0faca6d44d18a622a7a261c1dd0985132e2d2809529f5130e2d28430885b10b4a7244bd86121c021d8c329056e0ec225dc5a527790d9e29a836686df16941b744498ce6112225bc03900d9129e2d2848a880f04f420342ef808e196417782ed1cf1100601082ab080112969b78618892700842de448f9fa652cc9ae448b98ea4c2463e44878b4a53cc155885510a60894455929309ca054417a41a9865e06a2242c021080111e62c4872e88bb05440eb421f88ba087a233cc130f363242206c3ed027a10320d4c657008617ec0d486eb04511006043840088c711f447b44618b4a1efa22fc31b0a7624c40af8699121d053e0a7840288a714ec0fa44478dbe143c75c44458ce21b946ee84fb120e04cc2f2934e888315542cf84071cfe17ea21ec9fb09f910ee2418454886b00b42418bbe8823010c19786bf1281103e1f5840d813e49ca205c5a3004e026400b8e33069638dc41588550b15101e2aa8452880b0c3c73b4401802e1c2a1f9c09f091e52da1ecc01706650ef62088402872b169463a43938a661e5a1a8c48301220d421bec4830b510db6241869a86af02241ab435f81121a8a1abc5a51085098e019841904e2005c13183f6868f144424f4337a5b2496c4a6410988ea044408443358ce6027c24782bf088d0cce013841911d90cc62d094d086433f9c18ec02912550c56321948485bb0c6c29a8404859f024c01094d0858f1ed43a7424b80420e5211cc07507d24244849817d211d03969159169245e503487040a5814a03948ca422ba726022c110d21f253641fa072c0a501ca468a0e7c3e90caa047a076c317054e03b2080c02b2a4625fc3ea40e58442029401d8075234a026411591db235e06348a180e51daa11d46e78d7d235613fca87889281cb46b416383191e7242ec0728101234e219c14f91a90cde073a115c3e90456195408f91a684570fbc04c83e9235a0c648d391ab13fe51643f34221ab0e02948c641f78ff652820ddc29b05a609ec7e8417385c64532074c85510da06ec33e40b18b421ae2052c0a523d203a412380a5007601d41f48191294a20b490f9223031a459c0b98655063a180c0be811f224a17048f08c75016241fc18f891e82e7091c912817306320d9479c8be70cde437c433829f039f129c46e893e831b0c5c01783ba81d30294ac391c0814b02940c681cf094e236429180e90ca247b40ea866f23e21b740fb91f481d306340744219801e049414d810d112a03442338a9c839f063403a91eb23de561c8de85a3007647b48f881cf0caa47cc28491f5009213fc96041cf80ea47aca3187db044106360c681cf0ca208e20e7c0a5031a561c2d180db012e00ec10c82390caa08ac7b1923d291652940e78be706324ee427384e5105a4a0446f856d03ae3cc42e98ac88457168c04b925f2916073c1538b8909ce1394a9383d9044a3dbc2b6831508f2174c11542398076048a10cc5a3012e3bec8e381230caa522ca5291cb2392139c272882d250214d48e2856d09fe07640eb8f312a0a01242eb91cd159253ea0c6c0a5031a561c10c84a711b20fa432884870cde01d48e1922d17be05f42e091e106d248bc5f38319053e351c362821506ad08660c6958700ea470c03a922b07d2206492f94a50caa047c8b4928123c2518476a418d80ea48a2052c18d014a4344ac391bd043247bc328803b28c61f6c0e29268843300ac04b88152502256a0c6c0a501d301d48f540a5ab0e03a40c68219014902c608f80b0814b029411c90e90076092c328946310de3ce2125c6b70473029401d82390495069643792cb0349092e0798897102a0df2052c03b2192472c05291c70473194409140a58b46029440a91cd112647247608e6300910636074818d043300ec32a8122831b561c0c690e2834b15dc0f6419797be48d20c6d1c506ca48da0c3c935122d048ea3180f38fb65222074d58700ea470c03a90e107d203a491780f324560456914817d245903ce32a807507d21dd424091690aba))) (q (ReplayFast.packedGroup 6 0x14b41448475199902a60558317015107c6307933703e108969288a5d108d052e09d85170fbd03fe112824700b61b9407f83ed11e2052c03a9216844b03fc112824700b61b941f688f1029647c2112c05b0dca0fb44788191048e052c0e1c1972481052e09d85171ad20c2c37f861f03863dfa07fc0ff00b601d490987e3242d03fe02d813b0322052c11287e3247603fc91142258e2a48d20e8c09901fd052e0c8814b23d203fc8f7414b8322052c07f923d032f0c641dd414ba34648845c4922481ff00cc4ad888b25021e6202dc0ff00b647aa098c53121b103fe02d824703a203fc02d824723ce04c40a5822523de065c02d842b23e21e7c47886e10c3a202c185877d00923c1c14c86fd0a3612a41724225806602644ad92810e7a4652110d1e9001247ba07fc0ff00b6091c0e8d1ed039e065e3a291f081ff016c098814b01fe47a20a5c05b23d904c602d824723ce071402d90d1012200cc05640ff87e647c2056d2e723e101be8f390d12036098c83a405b81fe0b6c037861900b60fa49179027004a04c40a590e1175602b4914414b86ca4692098c05b05b6186481380252102005cabc91a4825b4b9c91640ff80b60b6c0e7922881db4874004922a80df016c16d806f243a48bc004922b17124692037c05b05b620cc90e405b85b6016c30c83e900de010407f8bab250a026c076812d2536052c056412da34e24748b540ed88560fa432a88f1032204b48a180ed235104b62d187fb294903fe16d806f00b618640a08247013203fc0988745205a0634012812d027223fc3f79579228504b68d58041044a04b4328923a82eb40ac8178b89201104c602d809905b601bc02091a70b46522ca528131119a20b4007813903b224640c4916a82630894379948b294a23344168523078a2364185923a825b1864a3194a5034a1c0207fc05b01320b6c03781cf01fe18641f488f1031a4004012916d0fde102207fc3e90272387476a847501fe165c18788df234d01be16d805b0c3220e40ba812d00de04c4056c29b253602b4439412d81321864037812d2726094a037c61907d2073c478806e82eb0b6c02d861907d2091c09c8045002a05d40988745026d04c60cb861900df20e404c806e825b02641548101130901be368923480b7088433c82db00b6091c037809d1076189409693630082126c1f881ab019a39ca096c24700120554419812d25363b3c8d381d1246d04b6140825280df088433c82db00b604b401d822b26c6311c43f849b0b2616d41f3850b00de0f5c291874d0262139c17c88ad10de0bcc75785ea8457091c004867902aa06f41158a1f04a504de07d90e6825b002433c812d26c6027c0208c47093616d409b412d825a08ae1f489d884430b6c052805b22ce4094115801704410a0604890aa84a745c408090aa825b04b40dec09101164102096c24702aa1b04096831910e6094c1458280825b45c41548c5d2479016e16d83e90272011400a812d250a027402d91a282eb04e437086551daa15742c881bd065a108202dc0a521be0d9402d9225061e244a0b8c633048104b616d83e90272011400a8085025a1bb483f412d85b60fa409c8045002a49b409686030ab205c417c830b24820c64757886724b235b48734171837204e449a817502e2179c517412d848e04e4936800902aa01141f48015010a20e409686230fae212c129831921d20b7c8174623931a0aa41b28984825b073c022813924da19e41f486e10caa15743f486230b2204b40de46ed814a40940128271002e1cb43eb90df109618f472c9221281a4892293c13906163a3430f42db848e1bb416d87450ec10e8600b902285b71cac90886e10e561bb433882470ec21874405830b0efa0124145829b05321bf427f851905ca149c3d18f070ed2164c31083a109ca251438b88a7115a0b6c931886f113a4af417b831722f5082e105872e8ec31cac90b474992863384463934104191cbe370872e8e571bb4123872b0e8a1d223aac31911751d263a482f9248248b47578d6510cd1d26121826f006649040f6884b1092222c3f5922d063200cc298866328011d1636e880b06161df402486fd0a32539c293472f8c9e4aa2395c72b06160be4397826f04821d0e145957f23551cbe181830b05f21b84a8a923b0c9e1e7c2df92ab10ce242a395c6e100661bb4338824704860914086826f05160a64395877d00921bf428c852705ca1e8c78387690b2618841d08b51128a0a9c9f6889d22da4ec4915472ba10e022c1dc923b0b7e213c14346eda42648d418586dd0e5648dc91480330dd91cae38a84392a2a48ca38ac0330c3a487c04c92e7053e0a9c919870f9c3e0784a0f470b9212139a1a9c79f0dc207843628e85095a18341a9470185521f5a37bc2bd042e0412379d48b1ec91bb618c92af0a62069427f88e51e251b46123815525cd089615385a324aa228411246bf806606943c546b9813e1e2a06bc8c501ad1ade04a83bb80660eea359d57504810bb6176827e8c471b8431185b50f4249d2358c8d3098d1ab632782150e651aa601580251fd51976015865c8d4f0c5c7dc46a3802e525a34dc5a124a51a4e045818c8d0b1684943408d811a0d2a32ec033104519061a594a4876f0914121828b04de0eda244c0750911172601885c8810f005c04343b1842e0ec231bc6712a15) (q (ReplayFast.packedGroup 6 0x9404587d710da0dcc0f686551e7248f21f9c3e90caa05f491f83312441039601287d710da01d4a3e839727263ce4072406780ce0c5c8f643c5812a022c83443bfa0ba533c842406f811623d4153923280cf0c5c03790750116479c017911d02ee009407c84df004a1f5c425800704b61f64446907500ce479a07cc7d9115a012427f877d0dba47ac76c91f3066e529c8f7406f862e47d418b90750116479c017911d02ee00943ec80070fae223412d884b077e019e0378be304e20f64a2588e100ce148ca229159061e06bc07c43bf811600943ec888d23ce0efc8f98be31cf90efe1cb91ef011600943eb88550fb223f4327843923d20ee62d0894f0f750e5e0458373804a1f5c425863c866f193c4ea879f0bb6185c23c851e862f0c5c012802f1d2e41447228e4905420a8e04a9068854323d40ae8ee505420a8c17d82fd25c90c5e00b808b004a08aa181ce691219070e045822a82970254a4b4137812a0572056c80f02b5016e0a58293062e1662017c0ad00b600bc03a8137062e485a09bc02f00ea25d490b40ad805e016c0568137062e47c209bc0ad12f200ba056c0ad005e04ec1f6805b026e49c418b81c30486090417c874283870cdc8734137826e02b4017813b07da0dcc1cb926f010a25d40c6916f005e04ec1f6926f010a016c18181c2872f00bc4ba90e686e7036c19b86b308050cde1378336826f02b4017813b0c3625d409b435b84824b6c573807a862f0d941858aa9052604349994303880e3dc42aa860b1f210a4e28b830b077d06961f6939a815b02b4123802f12be47c2056c02f048e257c91a80ad22de4a6c1f940ad848e00bc4af80ad027601d41f6840d17563a2490b81a5205a00cc06782f9210e005c0ae425181320632056c02f00ea1974123825121a2071404880ac84a300bc123895f026d089618586b50295087e23f8481242907be1128aaa834b0c0c1ad8242825b0fc4315402f834a00bc8f5842b028204b407694cf287649b407d90e0825b47ac02d923107d64844019812d013e38748b48317299e0bdc94e922b10d20a7c33b83cf0942063443988bd0b26022c3a890810f2603dc10f82932ac904b6019824721c237a4048812c83db002400b947d246603d4872402f834a10ac02d83c50c3a0c2c14581ed030e07bc8fa9159005e46545a8917f054e215411088ab0b5a479a0f7c61d061607b40c3880b04de0a2c0f7806b22d600bc18b8251108e498c1b3d17f234d07be30e830b03da061c405826f051607bc201809f084210240028319110107be30e830b030e100c04f880b04de0a2c21c844308425454017916522d6195407a41ed901609bc30e828b061610ac1f5805b048e07b48fa901b004a0edc868809f1c3a45640f7810d06e647cc1cb83670a6a4b2c8f782210cee32848f341efa036009483a896b011607bc3eb91ef109610e41cb91f283db202c137830b07d6016c12383b9013a04341db84a917563ccc1b9851106324a7c0f645118bee45c21b9c30b1016187436d83728953091c41c828302aa002433b843921ba1afc87443b9901609bc30e828b07d60ee404f8e1d1e66108614182a70886002433b843908421022221d16d0d4e4212210c1ed0d7e21243649164881345c43499088830f0fac0c343c5878a47c2201c1bd031a03ec85543c5878a0fcc8b7929b24690fce8b78693210d0f160d28139081e04da1dcc839037a03ec140c98504571f443e6929324c62b620d2c281045618740d2829b24510dce067861f06ba1a52140c22b0c3a069414d91ed00b6187414d921f0c3a0a6c145814104a648e20d2c1a523d608ac0d283c5013218741458287109e4964405826f0616420491482810d4a0294315921100660ee443b81ed24560a7c1f8922e8503420430e828b204e009400b8ee4834b0694115880b04de0f1430e828b01320c2c0a0825320ea47b414c83730d4a029431591e700660ee497391ef053e0fc48f98281289a45641ebc1b915550dce1e2809904561874145896b20360094497919484a7168404c82871c5a272442a885311561d6c27284710e9e173c2b68373151e1dea0d2c05b23ea08ac405826f078a1874145809900b6422c129803307724b9c91f829f07ae1a948ed803300b60c2c405861d247218ac1f892450a6206949f143f18cde1b6c32787ab15aa1af426689ef00d21bf21ebc05b0132422c8188253081646ba1e2d21d04560c2c02d814120fe47a4913808b031a50dc8d194a5291620b40c8840323450d961838c108457488c1158365246a043417c922d014647c41ddc5a101320bd4716886d10d24a0493188bd0d0a35f433e874f09720a8444d436580b6490a16dc55b118a1a32140c8b30f8d098e01586a9014a43b2115d1f10456488c90b90870132029481691ab004a1a8a129c05b243602948188965235e0094a4b422ba3e248b4911908700b6490c2d093b122de022c8d583bb2916102c064830f0e4640b2112d525263903fe0e891e881ef1d24997806d19c203dc46340a9813200cc4ad847d275d0146019805112b5016e02d80ff02763b4403a80a923ce02ae07d90dc815300cc02d80ff290e04ec41a808506f614442db8aa91da21e4403a82470156196c221843721ce48d4152814301520892055c835010a4a642918ed10b6e1b943278c530e4e05541ee927508b6) (ReplayFast.packedGroup 6 0xef610c83bc87ab07142f990d0877b0fb405189210812248a173c47f111a225c465879b1af905de23f817681db02a407691e6849318aca47824881db02a48f480a901d905de1738d4b07c503b60bb9075005e043c076417782ee0f9c8f74177821241d4033819f0dbe0fb40be803302ee1df4024919529ce13fc17c80ac821302a48f6406580661f243f6841904e238c4116810900c900ae01594fe82bb16941de808f0fa20574415845c817f006c04480be833f067c91a806b07a9110e35f922888130fb420442a38546408c00c822a833f067c911443fa4b2499401983f70e7621da204c13d06ab00f4935419f87aa00bc91a810d05a60a6c1378355061a0e1420480a5082a439c01582a5049e212c0cf9217054a00ac23f82e70f8a11343b144219072108401780fb016604da210c02f131e51f485d441581365012204c10d005e0b4c58f82471cd9086610c927087a300cc26f8099054e11f44ad819f288a43441e891948807006489643f38132529a090c019004a0484a2543f18ce23b7a1f3c099005e00cc4ad810f0fad0f5605491f083db07b491b41618032006c7ee406b80d605821dfcf4d20490ee600c9028872f168c0ec43138e8e0c4a1b9c7a325550d7e245902e839318d40e443379de206b2175ce6d05d64e920b0d32f01ee231c169829b0ce64a140b0950286330fac339864c862f3fec00b9052854700cc41042a181164232056c0ad06bd09261b5862b2b1908e61cf80f8834b459c8928ee32049035e14d80d682eb006481141278136049a096c3fb153e3f9c10f9024824f0dac319812681f30dac319958c81db02a48f380ed0066022c054802f23da03e48f840ed815200bc076810f85fe41d2076c0a920ea022c05480ed23ce02a48f580330fae256c9ee80a928fa043c8f790d123e619dc35c410f80661f5c4ad80a923e210e48f740ed815241d405491e7015200bc8f48177223902d6893801b210102be3be8337009102a6033802f0152029405783c5106602d400086af0cc102d603380a9015e0f1401780a510664e4c33c800900ea51f405a94a5105a03b4936849b188e4d8c09f85930b6a0f9c0ec850b040615241ea40ed848e138205ac0b5228502be0548067014a002430c802f015e0004001818d01f60a0ca1282a701da4212057c06701520294004861928fa02bc0769085208241a45c4823881db002403a802f011602d4a52882d01da2e240878ed5093643ac84d839521c103b603a923f01da0e54895410fa45e49141ca912e816b0fbc44190bb054e126c4878ed5281102be0048403054200249c9916d054e243c8b5831901ea19548b840a9821e00cc01780af015202540cb86b7294a545411582830cc20c3c4459423053e02d4842885d225502d63cf864f113a10fc56a40a9821e04b405a906880a300cc4ad92811116014423e80a924ae130421984150a56165447540b58066022c05a87d712b646a205ac01b016904b683480af0cea043c019802f0116445c00d91a723561b7434f877d009206948d6410fa0fa022c0179123015e4684a5281dd102220b40eb9213242e164c02493d11e0e13fc1d1815b2a66283205ac02f222d02be01780b5015e41f40199515210a0a8c087822a815f02d40578033011600bc1159515003644ac087d423032e059433040af811600bc90d9123003603ec9c990dd22ca10348d0920f0b4e02ba05ac067005e02d483e9081211600cca8a80fb05064214820829f054608ac0c687dd284a09f4087907f07761d4c17c8661048a421c0969422816b019c017808b02ea0004a10801b2246449c0c6951501f60a0ca12912b13120a7c0879423224a1d4c330912d04a6092405a82f911a61a120bac08b00ce05d416fc03304550926121824525f218ac15e83f082eb022c9c9802f2436448c908916528fa4374909921702ea4854153828910a64a4c17a82f9048a0a2c26191a082eb486c908802f2246022c0ba82f905ea21b4434882d24c60a2414f8249021e483a124c5a118ea46820bac243048a4be4145862b1f720af418c812d2431019e033901b05be019c0ba8075005e3a5c7ed8249204505d616f8067005e3a5c7ed90270492408c18b9025001220cc0ba4317811600bc7fc9009294a07742d18b348493022c0178ff9006656043eb885510da256c79c902b205e16fc137824304820be4145824919e10b7e033802f1d2e3f6c04582df00ea408c01987d711ea21b41538f39205240ac0b2902e85bf3f6c01790311ff2409c80485a5015d06960d2833680cf0c5c03342a181160efa0f6c8f12465019e03391f082ef47d48ca85a70ad101be3eb88550fb223f41dc406780ce01bc5ef802502ee00bc123911d20ea47bcac082a724b21eda0bbc06700de00945ef802f1d2e0f143eb895b0d3e48f40e7923280df019c037802f02ee47d488e907503da0e5c11041ed804a022c3ec88ad2b02496403a91eb08e20e5c29191ef11b20b7c86840e589021212037c02501ca420c0178e9728fa0a8474493931b1601d403792290ca207b2150c00900de420a11cd4c1211107b691c8331243d03960178e97004a07b474487d70d3e256c15080e504710a860178e9728fa3a249c98d8b0fae52944ad869f07e646b20f6c025005e002433981ed20a23914724908528fa0a9c1508b4b208221fc84441ed8012))))) (q (q (q (ReplayFast.packedGroup 6 0x126c092831f1daa06aa090c0a90242001c033806b031b54549094121800e067c21c80ed800e019c0359232804b0094003806700d603b2012c121000e067c21c806700d600640129233295a469a090c00700ce01ac8144109800e019c035822d246502a6033800700d647b2033c0a90242067c00383eb021219ccaa2802f00ce06340cd41bb899642e20cdc007001201d48f991ef23d647d415384cb232906360a783cd00760fac3399545001201d436e877d009227fc0bb8fd129ce16bc11d851f083a5482090c0a9024200bc88e41779e0e0e8c9e8414faa360922090c02f021e479c83a9195006652b48f78033232a217442a800725b215a434b90d0805701243be84d50ce616dc01585131e0e27e4393857080cb1694001882d1156053c0eb402b8db61cfc28786fa800f00bc003912502ee01d4090819b048e00bc0518007033e0194015818c82ef04840cd8247005e028c003819f00ca06340bb802b805e44c4015912682ef00bc003818d033605dc891419b815206360178007223905de04c819f0dbe0fb426f802f031a4424a1d83552136171c1734121800e03b6017912880570eec5448252800f05dc01780070056048407682d3014a091c1df819f021a0c1418482f907de39b41e691a3024e098c09b4177805647a2076c02b243d00d68f7817d23e500ae0768007014a067c017824700560214090810d05a60a6c01a402b81da001c052819f005e091c090810d05a60a6c98582f9061209bc73683cd024e00ac00380a5084100ae00380a5005e091c4c5802b0fae212c0e2824e8243001c052806681db02648f68007014a067c8148025003209c434f87d71f5a2154436830f01da048462d91b68243011436d86550aba1f8439a40ed84e230148b5403586120baa003c007241e00cc07681770536066c2d98007244a03b40cd803302ee0a6c0cf800710e60c3c0dd810d060a0c2401a80f902421b6c337864f0f561cc439c873f0dea0b6a01ac0ed000e05dc0cd802f0066043417c83bf00690486a8a812080cb02ac03241bba536459a0cdc00723d1065e1d292ce82ef001c90f4121800e4882080d51b0c66523c07c4035826e468a003c19f01da001c1238035020201949094101806a067c0768007005e091c90980ab8cea1df4024810d05360484028868d0bc60c24182851f01f218943d385bb1e0d0196338877d021a0b4c14d80af0d120c141764051909a19d43be804905363be4344850f0d420ffc7834035806a001c076819f00ca04040558051015f19c43be82d305363be4344827b0dad014604c80a3245248cc7ac8f5d00a102ae055803301f6067c36e802f21c602bc0cd40ab833e00bc0a980ab0132065c91b40ab805e067c0a9951b02ee11d424a80ab053e387c387958d0db105de94585c5056a0af412a836a8203019401a800701da00bc10c819f02ee06ec1f6809921c604040f681d1027a08b68d3925f22d506ee3be81bb07e105de1f688f1013200cc0cd810102ed066e874875521c505de0cf83ed11e21b74874847f054a46b434e92d922e21f6c09e82e681ff18ccac682c080cb0264019803501da001c07f817703361f5c4ad902b013200cc3e487ed0fae212c123944b045a45b40aa803d013601920cdc099014600bc00c83431d1e3884712805082ef0264019819f048e04841dc869f0f9240a413885bf246d048633a812081ff067c07f8177022f19c43be83f105a60a6c08b868882ef03fc04c8033077251f43e483f30fda43948158409289645b207fc19f048e19d407f81218efa0434169829b0d120c14367827e81ff0fb4478809900660ee434f947d205e43a4090840922e100d68f380ed000e028c04c803501fe05dc78e8f2123de01448f541778cea067c12391ed0efa0a6c0e290d10d1a11340bb40ff806a03b4003819b23de0f4407f419b8d220fb426f8033033e1b740178247038a4344488817708fe0edc8ca844d09b65114173868304be1f6c6b587c51ab204449cb4035833e03b401a802f02a647b2055c099087e213c447837528de10ba01ac035005e262ca3e90d0806b03b404d802f1316026480d8065024200f48ac4007833600d40558006833700d4076809b000e067c0178251024a066c909425181320a8a01ac007006a0944076825b014603ec87083bb2992438a128c03504a2001a12dc0fb21d5094604c80fb2a2a4394871819702ca43a20cdd4df021900d601780ed04a208640038035033e00bc91c8153821a0a6c184819a806b026401a8125013600cc051819f04560634141829f2516041423a825b0776054c6e7425baa3645a49148217021a0c2407c4251800e0b7c0768007077a0942032c0330f924964032425187aa006404d803301321f2492c825b04a10f5601980990456028c0178e8f20620eec17c810d20510ef600380ed04a2102416fc099077a006416f43bd806621047f3425184a200640198099045509461289000800f001c8f3421987da10240928035043211a424c863a800f03b40cf802f048e47d404c800723d616841de91ed021a0b4c14d830904de066c0e290d110ee11fc1f243bd806600bc4c5901b28fa1f5c3af90d11096456404d825b807a0192003c3d507da026401980ed005e51f400390d104b610248ac944b077a406a1eac3ed23ea03b40178247131600648ca85a707aa) (q (ReplayFast.packedGroup 6 0x49ec99d87250ac607b437383090f1104ae536935d008e01d414c823b02a627bc19386390dce1c0c9b784290911030602686530cde056c89e85c314da011c248935d09461a3406086310e4a19bc34685c300ea0fa411e82450ac64e34378862d0f190306023804d227a124433785c302b6194c53684290c5a0914378812a809b194c536866f009a03042f0868a8183002411386ab0181089ea4e8fd2838b09d49c7823e809b0ae40238653009a094a0adc07921c2056ca9c90e682b7071486e865314da056c87441c58cde194c9ab9349001a05ac66c8253271e18ac1b58241061207141a9415b9fce009c20c940121ce22240248ec110b502be86e82a702b501c636e877d015e053c01c827712022bec1e6805d00e2089a0add0e121d2439487385310dba1df402484ff056a437c0359041217606f427183d911463f9c40694e705f20c2c0ad909a856b11f45bf90ba854f19c49ab8657269229b4872842305923f9c86f841908fa2602152c7950b4a10143a88853291223f2151c27f21cd04b63e49265025a08ac869427fa17601d403c805b04fe04f405690d1016609640a540ad800e02b4864427f80f2016c00390c907da09fc1518901191a09dc01c8305002a060c06193fa854701d486e807900b609fc36f80750846071c03c909b1fce42ac20c81b106d22b42150c31b07650a0e29d831b085909fe86890bb00ea437403a827f0096108c141807900b6001c86480430882426c20c90e921c6001c86486df07da015487282a11f7a437a150c07900b601b40fd904103ba0da45bd428380f243aa13fc00721923f9c138c90109de323212fc31b102506fe04580170347008c115413388321d7203cc007219201e400f86e507da14bc0df86790b6e521c9ab8271027a0dec94c857f0266068c13b827504ba07c412f81cc83e304f4372807503e219fc8eb41a38bca090412192db0df238ec191815303460992138c1bf0cf216dc2978079003e01d412c8277191a24040fc809d0daa4f4ca5b8ccf26f212ca0fccafb2716060c0c9813b06f506fe03c81bf04e200c485541bf84fe3234145890104ee14bc03c801f000a1b9403a83ed027a28a43b2828305a6030c03d807f033a06fc209841f0c66189c1948265053e3dec1f08523050a213c932827103f20fd2141c3ed027a17e213fc07500f2437413dc0271fcd09c603a90dc84b3150c2c590ac80f301d486e825900f202b6646890105160be4868957f217501e603c80ad04e211f4872427184e202cc7f3841907ee22349ef90ba84e3438c3f190e684c7202c873407980f2437a12dc47d1c6102b6297825880f30964372859d00ea437412c807904b639941bd84ff2532148c0de85b7208242ec056825f213502b605683d905f224047f3425f9552439a12dc13d215501e612c825b00ea19e42db86e521d2521c03c800f02764f4ca5b847509661ecc309862509ea1d9c7e3877d02be47b203cc17b00ea19e42db86e51cca0dec94c857f0266159c2f28627067e11cc03c90e684b719e41f6935684b3001c86442558556120c3cb8cd50eda214c0c4887084a7090c122829905a9094627f80492391093e3228ea484931d5c0e64247869e07b40a092da847b07b402a82991ca908b624b8c4c83db010c66c834f06d60c940f6420b858a068c1e583ab066d07b6329834f05aa09aa0e8c34d2ad1072600c80172252152c84141c584ea082a0b8cced04b205c20d5c0a52401067e0479546831b04f42234183a7f64e2c0e48b5a82a72cfc194862a82830b543158ce480e3278c0384127a2ce4004090c47d013238c208dc62b0482091407dc30905a9000600380fb0ca6048409391c50282000401880272816453480a814f057a085c8c6811b2382119c11e41418ca6471409081270c9e472c29880fb0282250c839808b07b240540a781530116472c29884e70a0e229c00d926322322f8430e41538b2605dc8e685a52319050609386532382054c23b847b0281054e32991c1238a193c8e5812702424b242578593030647320a0c6530c9e03ec0908127239614c48e291c102a602640c68141258a066e23f90c882a744643a2861d239a0a2c12991bc828347140a0818d1b4a006c42c815320e506368e28ef71df613fc2808503009221f48e68669113216842138458830703ec327865300921df4783874501561a84181891a824f194432991be8237128408d41218ca6470a084c02d141503ee32980ed800e4722067c13b093e0d1c28a83dd0306314a066c4ab017b13247d540a98c9619141e583a507560eb40cb810725561ce439f8736808b1954022855d2675026e018886480cf48949228099066100ee092809b0b4e1ca40ed81d7086220ac145889309e500be04c82a0804b027c19a85ab0e35001e01280a9000e019c03580fa804b001c0cf806700d600bc012800901da00ec8149129234e0ee43ff403b89360494080928b0756239a012c007004a02a4033806b031a03b2012c025015200ec00380670cee02740359213088648da01dc007004a019c0cf802f048e102401d8109015100ee204803b0cee128442f403b88121b7c04e806b07d619dc76283cf094226cc32685b70b6216ac0c1850f070e1d0406783b50612002c09381ab079a033405e4025800e019c0128121007601ac05480fb81f6438a01dc03b013a) (ReplayFast.packedGroup 6 0x264c38682ab23c50336864817b07da0fa432483eb0c8a4dfc0cc8bd10d8a15ac2c1823d132e26644b989370e12079a03ec07307da004c1f481b9019a01f400383ed026601cc0558649001a004c32583e90c8a03749b981450abe181406f823901a9037e1f6864b0c920fac05e40dd87921924322863f01ab1b1410840cd80fa04bc03980ab0c92001c1f681330026192c1f483eb26fe12b49b986070c2603161ce80bd97e625f203ec00707da04cc03980ab2192004c32583e90c920fac322807d26e60e941d4839d017a0b2435e84cd095a181c5f9896912b2037449440bd87d219241f586450d8a031203ec073001a02f40e0858100f902f69bf800707da04cc864864b07d219241f586451792157c30280bd17e608e410a80c5847a258c49280dd12a502f64ca895901be24a2055c013024a085c0a09373039a16140624073801a0044039812501561bdc31980f902b60912055c073024a00340088107017a04140668217015502f61f583e900e6041c9fe81250266004c06a80ff02824dcc4a280bd02dd03fe09980fe820f049400680112516041c09483ab01570d9407c4073800e04cc1088073000e04cc055810182024722055c64b0c92191419687ab0e72047436240738156001c1f6813321921924009864b07d6191472e80f9079a0eb41d5832d0e72078408e91910d7626544ac80df125204bc03982d30db107861f683eb0b8102ae325864904f61e7c0f0823901561dc20f0c27b0f3e0fa432483eb0c8a098c0f086c5146a27542568381042a229407c427b800e04cc10842398266397411c40ab826602ac13d82631cba0eac07c427b800e0842055c133000e02ac108826387d219241f586450f3e07843628607095902ae2c983eb07da04cc3248007219202443258645053e0b0c72e879f01f21da40cb832d0e72251429192ab01561bd48ee824505160cf427341b9875206e49b981c1179106e61d783a90189034e006801307d200441f584ad0ba218bc26784c901a5047600683e900220fac2ad82e1095a18bc26784c900fa034e0698fcb037220da081c3ed07d21594065892712ee0b4408e839110a2200206ac3e900220fac1d583990206185422b80d5095903361f483eb059204949fe800d0022041430a80cc825304cc0068011024a4a2c08383ab0251088e09283ed0266003432583e9002219241f5928b020a4ff430a85610376088ca2085bb019608fe3b89191134508f611e91cf0902474a11ec48308fe4762108c2c307d20fac16490c92382055410f8962839b0fb4006801307d2004408393730c1a157a0ddc3ed001a192c1f480110c8a04941e081050282088c165415b870a10520a0c00d00220e941d3810482671914536413195f609dc01c8901191a29b41cd8e170706195c3748264825b013487140e3808e1bac07181cb1dd503a699d8f0d091102be7bf87f70c61013602682a3015d013603a90e121ce54e409890eb009a437c2ab80e921a102b688a80470cb24d74258862501590136035804c815b177c99d404d8cb2011c026812d026202b487384d5130a04cc82090d121ca3f9c87490bb045606fc152892a826702b432c804d130a439c26a8047025a04c41f4800f21a241048728fe721d208ac0df892b2572426c25390ba8263022c04c904100d6437a096c07521c102be05790dc8167155c2d088fb18f902be1f780ad21ce0134059865709aa02bc09690fb21fe3fb487a8027083211f41fb88871122029c860412da1ce02cc32b84d5025a02b402690eb21ca3f9c86f841908fa49e434d412d815a09ea059c3ef009a02bc05690e702660504035950902b602cc096822b21a904b61f7822b026204b20a0c3ef009a02bc0568141004e15f47f78fed1fe211847f04141815a04cc140814082d7005c115415b804e15f47f78fed0bae3fc20a0c3ef009a02bc05690db1fca435481f90d9004e005c1ab90b88267025485d406fa1b6435c86a81bb21b101a613a867105aa18ac38e404da1ce01bc1378069009a194c536866f03d6050417c830903da0b540ad816b039a43f47f890a3026642d20e6c1cd1fda428486a82a1216107367f390ab083217bc099909882d709648778fe9213a434c85690f10362051a0adc16b0d95051e29a825e8283013486e81eb0ca629b4034806f04de3f9c84d90e1026642ac1a7825282573d240e6406f80de194c095826705664b6c121836b060a439a095c06f25b6090459f829506d501be1698069009a194c536834f05720964133830f06560ea456a824308ea06f417c80b319e2437486c8575215101a606082630ca619bc108865314da04ac14d823b05720f2499482470cde01a435e83a9028d01a60269329048e04ac11d81410ca629b414d8985057209640ad86cd13de01a411e83a915aa11d411f8191056a43bc879806f21d90ad64c28f1b054f10647f3423f8632127437387030a32146c1ee423d82564ca4123823b05360ae41e4865314da051e136800b03dd050615c866f0ca60cac3d5826d15aa1af400586390d5a1ccc0a385608257187487340c1a65218ac0a08240809b439c337804d021a056c3298a6d008e336414d842505f20024a848ea1089a43ac86f90d10d6242ea026c04719b2002433785c300ea0fa40ad865314da01341b8913d09224d7425185cb0d7a04ac0608e69094a))) (q (ReplayFast.packedGroup 6 0x1762c98176806b023c09e8139001e01a48ca803523da47c48f591e70fa6561c32c9539012a47cc80d898b23ea169402e90d128ae06ec8f780b323d101760058021059e16f41104035811e01a409c805d2036262c013808f027a465400991ed23e247ac04a83330a6247cc01a865708c613548f4405d811e04f40349195001604e45368277191a194c32b828b23da47c4169814f02a6043c132829f056e017403781bd280e34fa034c08f027a032403480dd01ae01f407d943b243a4204a52882d245248b41199539246103ee03e808f00d2035c0c880c901ba029409c8e9701f602942ec822b204a008486f41298bb2488a07dc07d011e01a406b80c901ba196400580fb0246488a07dc13d0016196475283610fa604e467680af06d60c241298781025501f6034808f01920374052813901ae3a5c32c9069235633b403e90bb06c23a941b5830904a6469a03ed1a3014a402409e91a5001601f416791a923b618448d340d7811e032403480dd0cb2029409c800f01f646ac0b883c9069e3a9488a80ad106e189c31a80d7234d03ee04780c900d2037432c80a5294a04a409e8139204e3a3c90e824b21c203ec9164129a94a064432c80a5027217648128f4d0fae008491190df01f73a940b840dd827204f400791a1224648449078095294a522c2d18f65105a4a0463a81d71e6241f40ed8151089a3184abf40698192023c09e81390026003c03491a12246484404a94a5105a3c0c13b902300321f5c01090dd0576484c90b932f0ce61b2c83e8c750b2616942258301243501a6047813d001604e400780092b0e1964177822d037606e4621932f0ce60c640268275110a11d407d80690652037409486310a92151a094c3fd28f503ee32c813d2b0e1f4c09c86e702520a7c9a980fb04a506e6007808f027a561c0dd81b921c506ee32c849b142e123a0dcc0092b0e023c00592332052072424941a7a4521fec90f412ba3b6469c841921f2452518c4178c75225103260d381b9011e04f40dd8f0304ee5294445948b02562a7c813902d0192138c38990308257023c09e81bb1e0609dc13a94a5105a222ca458139002607048138531205e547c09590308383023c09e81bb1e0609dc1f78139004e106411583f71d1e006474b84030a6203dc0b888ff286e3aa423f909a8373023c0d381bb027206e4804898f017906ee0c8932f078906e60d3890104ee323417c82d305160f1471641a7811e469c04a94a51e0609dc09c9029004e1f5c00c9128825702542cf832f053e04ac100926882571694064875103b2148c3c982030256069a047d16b228645640479167012e001c8a681b91e0645bc13b88b92a121fba0dcc1b922b208ac781802704ee40020dcd165000e4534047807522b2459c8b485d92285065e44f94a082df3aa40264145828a0962047d143033205bc0cb81b9011e45648b2958704561fbc997916a8373036c01091652b0e0c820cbc16f2156459424d8659104e3f4c3328a6d0b0253da0b7c197004e00140b781b92002240464682f9051638b4a2241b9806645320ccc0072299065e0b7916b265e5114a1d905d10ba52920b7d15909be04fc003914d22de45aca84830b078a417448084eb2949058601183c72549055e8e28161239a10ac128815723790586a8c91bf07d2168c28684bb03d243246c588fb11fa49ac41692810fb613c20aec4fb2391056ea3191c082af470408682f91e8246320a2c0db005a150c01090028283016c91a412f805a008481141299d2e04a48189009204e3f6c8158ff9297e40043e985a506bd04a6010848520ea4204845906902ba4142092c5a7091504761b484d8811b4894817808d2111041e13982408207006c88c4101809a0f24ac395392272091417782f903da0ae489e830f063a07f467840ffa45a4904896902d1cbe45ba07cc6e10cae0cac1b940e582c20c5a06fc021002e4bca06ec3c9074e08a206ac68d0d12134c93b40d3805e0a24a428852819b3aa40b840cb8362055c6ed40c5811208da05ec027045502ae17a91e681534a0445587c2814f029c941917e80fb0aac0724011802249c2039c073190e32143338c6680e701cc6ff866b1b8101ce33683de802304cc00380112a364722008c00707da04cc1f4864907d61914039807d015215940658011219202f440483ab018a0b2430a80aa818b0fa432483eb0c8a264c362823c817b001c1f68133002243241f480730152032c2b2914d12ae08148c6401187d201cc1f68133000e02a4065856500fa192c32483eb00220af41d6839f020e02f4303823e817b0fa41f68133000e01f400882bd020e0fac9fe839f075a16ec06f4011824a01f40a080db07d201cc1f68133000e02a40658565001a00441f580a300964a2c0828967043a040c34882230c6a12aa054c073017a06ec05e812500fa01cc0068011015102f603e83ed0266001c03986490c960fa41f58645018a08e41d68197074a1ce478a93a7055e02f2062c00707da04cc864807d07d20fac06287ab0f460b2411e81e123222652062c133000e084400383ed026601f4324864b07d20fac32286c50d7a133425682150c0e031439c40ab8bba12b203ec00702660402039c007026604040398649000e04cc1f483eb0c8a012c1c780ab219201f410d83ab074e0ebc06680d30d8a08f44b1899912e6) (q (ReplayFast.packedGroup 6 0x522c2d640638076018404c81f680c3001c8de806123ce018c8f4822123da561c80d8659001e19cc99780f5110a41d486884750801018e01a8007237a01848f395872036008c04c91ed00c6262c4b8896a80c7196401d800b0fb2518c8ca4061a3e200d401d853300620fbc00391bd001e47b403091e90ce603dc04d907501160f643ec901b1aa20bfa030d1f1006a00ec2998007237a0264030901b045e23348ca4061806a00ec299803114da240413b8653061604ac78491ee809f00d4902803b800e02d4077804f0076018404480630172031420980350062002c039829f01ae194c536826d061e034481788dd0a76198a06bc0350172025409d817b04e240bc18d853b08be24ca040c2771e0501ce04a800b027600d40bd893b24d22154429882d25263b6c8178a6d04ee020406b807f0c86194c3ab8805032a13d408580730b2650f2068c84f10ce45fc54482f0818b02e401a80950b923c0c13b902e817300d4018865714da052c816865714da04ec01a90291d2207ac0668343282a09fa031c41900c5022603080b501de00ec02780350062022405c80c504860be48d680cb806a00c4005853b0bde50a412f40c584ee00d401880b9a012106414191ac8113018401d800b016a03bc0278035006204ec0bd865714da1c6405c874b06d20224807813b131e402c11584d50321022603a8089006902fe0058ebe817302d407780b90076018400986e30cae193453680bf202200640628673237103168d1819104b502fe32b8a6d0026547ca4391a3032211f40da900a817302d401d8013017202fc297951f236502fe8dd8165237102e605a80ef0076018432b8a6d017240340b2900a81731d2c1b4803502f6002c32b8a6d02761c6403a8089836210642118ad080c302d4030813b222d01860448061016a03bc01d804f012a1a4401a803102763c0c1158277225244c474b81172259022603080b501de00ec0278035006204ec0a587dd011209dc03a9129224a03dc74b4061807602d4077804f006a00c409d806102961f7413b834280c302d4077804f006a03cc4728061063614ec33185c880c302d401d813b225207ac0b2913e807702d401d8060811300c42d3847d11f24bb40c488da80c304ec88c403b809e02d403080ef0276463404491c1017202fc04b803510b2106c8e6814d0076066a05fc0b9231a470409d80350026405420d80bf219211fc34e815f02aa23c48e540bf80ea086205cd18d2382025c01a8031292d02260778089027601d420d80f7238902268c680350062052a031c019006a02546518d4b02c1018600c8035016a03bc018918d1df63bdc03190730112091405c8241022209bc03087ed012a1f2205cc13b001e0342044c28b1945018e00c804f006a02d40778031011203140ee87cd05f20bec17e80cb0fe6091412191c909fe0a2c13786df02d202fc05c81610dfe0e2c2e78119082e0b94282838f140a22da027c0b501de46f405a8075009e0b6483380f723d9013e05a813b0272262ca24813d016a01d45f18035036200c43e487ed0fa2203c3ec888d0f9a498c0058f0102c2018c13782d70482090c14582f9011e0a140ac804f0cae174c1fc8f1b233e3cf429b8529097e03840628230827b406c09cc0b5191a0a2c01a80311dca09dc09d812ba3da0b4c08740ef81de045603a91e681df03bc03a813b224503be07780fb80ea46fa077c0ef00ea4682077c0951e0609dc03a8035294a3b8c81140dd80ea484a05ac0b5000e470a06bc03502f624040c98628816b02d490e80d724561674077812a81af02d490e91eb01ae195c53680dd204d035e05a921d01ae03ec07b922881f748bc01a91eb01ae4844840808b08bd02d606b921123d600d404c8115245611f407d90810a8a409c53689010cae0be4917922d07860c2c05a411580260454095c0d7242200045369027083247ac01a85c9245d03ee07d827705a648a207dc0d7242211f404c8035006247ac81384191c620fdc747888d01e61a3a06bd1eb01f600d4ac390270046035c007921d2452310c0df809904e64204115829b021a3a3c0b18eab018103eeac3902723d603769148035265e06fc84040d7a45a561c01a817b00161964074862d26de33b405780bb027e0326185861d02f21bfc381838d0b321b7414d878e8177072c2c28630811f08ec135826104d1019620981af0c5100d6003808f027a019401a91c280cb001c01a808f027a46f409c9119231a019400580f301760024000815a8177529441680f30016471c05d91c10b46518c63a865520e6055c8e540bba38e5294416800f017619548e491c5265e41cc1ca8c75239a164c2bc40bb802602cc8648487239a53a48e440b381ea4712032c0c9006a02cc003918d01ae001c01a806501764cbc8e240bb81ba02ec01a90728177529441687f5012a00d4047800f0036077463a940703a6164c86482031f26113495d80bb051604441228acb05f20a7c17a886b24d1037601a808f02724462032c007006a023c09c911901ae001c01a91cd01e623f4a52882d012a1694a5580650ea21d3c0eb81d9280e06cc0ef883d0d862b1206bc007006a46f2064c007006a46f40598007006a47040c8918d000e00d404781390b465294a45882d08ce4464a1e84e4816700d403ec007237d01be1ed83d3053a4c2a034c34b2941) (ReplayFast.packedGroup 6 0x2cc1b490c902aa0b0c388894a801f1b6c8e44005800e000c00291c5000e000c01d803523921c1426f817b0e8a04fa002c005000e000c8e6400580c200d418d82f7006a018418d803b0a6a000c039800710ce21b446e88ab041e1f1c8e08009238d000e005803502f601cc32c8063009e33bc1e4913d074e00ec26f80bf04ea02bcac380610026003c074862d0c6a4dbc05d935d0052126c082818b0112032405682f9016a012404d8003000a02640338359028d026e04480730016196401d84df006a05ecac3806301d24dbc05a8049009e44f41878061002602fc13a80af19de0f243168635074e003c0148105031602b417c82f310da02ec064935d093606942ab809a816b018401d806300e600a426f8659017e09d4057800b006a05ecac380e90c5a4dbc31a8089017603249ae849b243e48dc81484f7225102b608686470e064c343c74089801600d40bd80730cb2018c01d84df2b0e03a431a802926ba126c0308129235500a6039803b09be561c01a817b0cb2002c03180e90c6a4d7423a80890052439c91d86d3235500a6030803b00c6022403980290016137c32c808f2b0e00d40bd80e90c6a02b417780bf04ea02ec9b7862d015e03246cf80b5246e48cc814923905ba44a205ac3190ce65382014c073009e00ec26f9587006a05ec32c800b00c603a431a8089015a02fc13a80bb26de18b467783c9015e018405a80c90e06367c3c7810d009a06f474b8029045502d601d84df00e6013cac3803502f61964005806301d218d404480ad017e09d405d936f0c5a33bc1e480b502f203140ff40b580e600ec26f9587006a05ec32c800b00c603a431a8089015a02e406281bc811300d40bd80730076137cac38659017e09d4005806301d202ec0278cef04e6002405a935f10ea022205cc0630076137c039958700c200d40bd80fe816b01cc00586590076137c01a817b2b0e018c074936f016a02e400480bf04ea02ec316804f19de0f24030810d0a9a52e407f40b9848a002c01a817b00e61964031804f19de44f41d480bf04ea02bc323870319561a0435e40b5801600ec26f80730cb2023c004803502f6561c05f827500c603a405d86350c5a013c677913d075209cc030800f153a33a40de808908d619d40808caa813744c48188e5f2489013e01d84df006a05ec09f809b061648d404d829f00c600ec26f80732b0e196401a817b001603a431a935d08ea013c18580c1056e013434e91aa813701cc32c80bf053e0914145809b05aa0adc05a810d009a018c01d84df00e6561c32c803502f6002c07481bd0c6a4d7423a803500521a741428855131a1f5a05ac03b09be01cc32c80bf01360b5415b800b048a0a2c14f80632b0e00d40bd80e9025a18d49ae847501220a1401a8029109e215495b87d701d6014c814409b8076137c122838907160a5c0398659017e09d403180af2b0e018401a817b001603a431a936f01764d74381817901fe06f424d8e8880c701cc031809b2279018e03180730cb202fc13983270612034204dc0630076137c03986592b0e00d4007829f013620cc0dd84d5247204b41b791a6813700ec26f806300e6196414f80d701361874145830b0d2206441428855016a073c59981a6816b01cc32c801300c61fa401a817b2b0e038c33d80b90111026e04d80630db601cc32c803b002644a4a8f837f0169035e04d80730cb200ec00980d72256002447880b481af035c0968091006a00a403180730cb205ecac380e30c3a0a2c142884f10aa4adc3eb80e1205646a4029819e81c301cc009800911e2022206bc09b00c601ccac3803516fa0334895902b210a1874011801723520a2c27640d1848a018c36d80730cb202fc139958700160c9c1c584bd0dfa4dbc390933a819705bc129406380e6561c030803500c640b40df9087018b4cbc91a406380e6018c0e7923480c701cc32c80c500c6488a062d2230076168492140b5a24a44c42d08062811301cc030803b09be00d40bd800b0b82476c1b4871115b6301c0bf8181256101ce03992130076137c0398007237e022490d8061006a05ec009951f243204fc29a831b01824ac402e9216811302240398061007600d405a92152426485c06284d724310316039803b00c200d432b84d514da483c81185a1037e1c7c83e80cd21b902e67548252816b001c03991be811301cc909800700e646fc337803b09be00040098a6d011214fc3f480730076018401a9023243648649dc81bf0b4241f407b920e8113485c039c089000e01ca04dc0352a2e00ea044c089013640b401a803b0a66018454f888d01e646aa04dc08900c229b448082770cae0be40659240811300ec01a8089013608bc804803b09be00d40bd8ef51201026e04480350062018405a809b14da240413b865705f20c2c16980cb0cc2070c844409b807600d4030935109fe012429984e707de004c0078423017240c423890250ce6026c365886f1db640ba05cc03b09be02e432b84d523b502e601a803b0a662a7c444929307de018426f817b0aca12d401a803b0a66018420c8a98816b469c044c061291600ec26f80350a66018400785ad09ce02248ed92390ce603cc04d4089807600d4030935109fe50d42998031001e012490f80f310c501ce01d8061006a46348e491c500e6522c8e6871326a101ce01d8061006a)))) (q (q (ReplayFast.packedGroup 6 0x323417c828b2afe46b2078c0310f9249949a288e30a760c6c3318f0081870044061803281c702bc02640c5807e005203fc011006601fc061c031045501fe00283ed010a005401f81bc802301d4008807f20f902267438ee480ff01fc03a806b242501fe008807520fa01d400283ed016a437407891a1000a00cc03a8291294a4854416852f29aa169c90d407b84ee00e476183ed019201d45368901191a195c061807f00f61d5c07180c502da107c2f4808881e301d490740cf85620adc1b540598a5e1b9413b8039191a546c405818301c64fec07c862906b6042c343401180220014045803300ea016490c80cf0102408a067c08b0046005c11a405980ea0fb4a8f921280230014008808b00ea29b41d081748023004401dc0752435004600286570ca6190c045803300ea00ec18d8edb1f7221b41458011191a40dc9248ee300b644aa01dc075243100460fa87950a46058c29e4005800e004401980fb000a00ec8e28059238e4634229867300625054864809f239604442c985b10b56058419a8635019d00962d8802480b310ac07890c9231a50548e3403b800a19dc00880fb085600cc03a83ed238a17f408480f1239a1b9407b85b7015a4d0c2bf856700761e9424e8058821300c43a582e305ee21b4839805f81161f5c0af81028023001403591c4800b061400391c92382026409b803300621b7c00281090062470404c91c7202a017c20d801121920a448c64137806600c400980ed000a026400381370096216402f91c6826f00c436f810982d2471a04dc0310a76097a019c09b22ce00cc08487ef00d645aa084c109215601d401981450b7a04dc8b64109815e0662019c09b0066042409b8005230904de8b780070dbe16748a64109a306001c8a980d104ee00e44808c8d027a48ec182830b030500ce03a9165000e453401981090136459a084c277027a5094405916e81e3470407c91cc806700cc85580e586a2042446b865f06d900ce04d80d12346039417c80f109da00cc48091c081e30a2c0038d4923810396abf8137051600cc64691c0816b00fc05a409b833245bc04c809b010210ac002916d024e506402f88b8813701d48b240738616148202ec609081a1102005c00701ca002c00380050dbe01d40bf81eb237a46fc88c918d031641cc20d809304fe01cc0a794a5105a08cc63a805d239901ce003809900ea46fc80a8073004e148c0b080f10b26026a0c5c00708120144a52827f239a4a042c4417f800e00140bf91c503130d3c0b8417f8016001c8e2839b1d2e01d48f6817f2052009c909417fa34e0644a4b417d877244a20baca6d00ea45940d19022827f05d48914005800e0014072c2ad2381002e36f83ed00b6145c185880b109a23c4777835d01710016002800b07da03940f592dd007e500c297830f016a016c74b916b006253348f640e583220014005800701ca4712078c007239a016c2d38161002221640a591bc81cb001c1f6817d229a001c01891cb0a7601cc0089073237a0c6c11588812906040a039c007202a0f6419990732a122162002c00700ea46fc039800b01b6001c348807507da07ac01f94030a5e02d402d8191234245e490d80e5000a008c81140058b4e16e43e887cd000a3b944158891059a07642638601040e12e40784073800e01d48e081eb248d002e00386df00ea01cc00581892382468c87691750ca614bc1028a6d06d2016c819813f02fe44ca0c4c00b0dbe01cc03a8099031207ac329852f14da051413f8a6d00b601d40ca83690316465c4c7822a83171b7c09f80750316448a0cac07522f1062e03a820514be06c481a41898016061603a807c82ff06c452f400b800e06440c2827f005a002c8e086530a5e29b402d83bf0455002e01686df0eee0624329852f14da002c4c787d902b1002e23f802d0dbe05fc4ae800b1171062623f8007231a4534457800b239a23048e54185800e06148c581eb2339061636f8073000e06148e086530a5e29b41b4805b203e04fc13f915d223e06c41028a5e830b0604329852f14da016c4c5827f2796169c8fa4181800e46f20bfd3df02b105ee4f1862082f31bec3818643011d05de192832906d505be174909480e73f3485e807282d311f46488bbf0a46058e2c9807282c341cc0c2911882bf016c8e44003800607420adc0030415056600182e682af000c1aa4151800607ba0a6c00307ad051e00184048127000c049413f8006071a09ec003096d04ee001843c8273000c207412b80061042094c0030351048e00184448233000c2ac411780061a0a088c0030b99041600183388203000c0fd406d800601b207fc0030bf503e60018ed081ef000c1bd40f380063942077c003265903a6001824c81c7000c23640e1800607ca06bc0031df90346001861a8193000c51440c58006067205fc003263902ee00185ec8173000c1da40b5800649aa059c003250902be001879c8023000c00840ad80064a6204dc0031bb9025e00188c28113000c27c4073800613f2033c00303590056001801480c7000c936405180a2045a030c3cb01f1013e32c80e280770684000403587d25512014d51b1169004e00391c080173ab44e34005812e24e2001c0070076000c8c68073000a472c32a80610016004c09191c08027001c001918d00e600148e58655006a05ec00580091066) (q (ReplayFast.packedGroup 6 0x24401b8013002200cc8718483055600c48f68005008601d4025803d210605c403683cd06520da4164815b198500f615585768077004491a4037810240a2019c3ed006202d400891ed2106022c0408069205100c60088025800e4712009d23300230044009818480230044009811480230044009802500ea00ec1f691a1241e485ca5285a700b607ac41692811afa448c63a821f006e41f2012c025009a0244040801300ea0094026806b20fa408c8d0812f002e052a012c06b0ce6001402e8013002200cc04f82bb00ea001402e921b242a486483e91232342122c2c9813b242d004e0088031000a004c02e8059009a00cc002803d0ce6027c01283ed016a0f140378e9700bd00f61f680b500de3a5c744803d00bf02f4816403d83d600f202cc031002601bc008805900e2017c08682f905ea219c436886f24ca4a0403d807f077e016c911407f82b2162436f91aa80f7489c81884190e0d017e002805d00de004474b80fb2652091c02f923a80e302440cb406f800a0fb40374059802600c400283ed00b201be13b87dd00050166009806b0062001402e8091005a004402c805f24760d3c0608e970455017e1558483205a12148458455211101660358091005a00c400880fb045500ce06083292652091c0218083042e019a012c18d0049000e0218277191a0324001828b02a602140268265113e3512009c031002601ec003806b2192001c048802d002241cc02f94a0802700c400380130066002c8e44033800e01fc0aa91c9219219f436f87db02b100c6018818123de07ac8f84031800e00c48de4025804a04ea018c3ed0066009c0168031009a406c8ac8051803a0322019c011006601ac028901b20ea01d421191f117c6016c88e8369020246540ee8b7a80a301ac83a808b002209dc8f8805b021e0222019d1e9002247d40198c8d0516029c8ca40338066406c4b5812080670fb414d80b5191a01348f887770dbe262c0194037816a0132015c5850491007613b8002802319c437283ed012e00aca8f803700b21f8c024877d00a2048c74b84e90b6e035400e804300220d24073401d80ea00748ac91e723de47a4018803280b300ac1f6951f00b200748f84059812e01d402c9217007a47c202cc3ed0056010c00a86710dca193404b8075006e108ca8f807900b201ac14d82d3021a0b24083930b04ba3f4421287830f0a0c341bb876f08ca137406c86c72b1617fc0f885230b26485c42288d12441016603a803700f204bc1f6802b008600540428671012e028405681430a46153c23a843709661334345828b050e213c93283fb242d00de015809707da09dc01c92e9120232341698015006e01640508afb03f22b74186405987da025c01580370072005413b82d3000601bc8f8403787da00e400a827705a6547c038800300b100ae04b86710dca0fb4326800700ea46fc8e3865b01da00ac8e081e5219200dc8de4097800e19c437283ed0c9a194c8de80070ce21b941f6864d0ca600148e48049022e143c005848d0285024e2268636807b00dc03f83ed000a055c01e8015081a0f1400182770146024c04b902b205e409463594a5205a40c494087e31ae2048a051c09b08fa41fc8d186412049026e8d490850c8240aa04bc02708320fdc44594a4812741a42a2900881070da4a8083b0800700f412092db0486054c13280cf01fa000a03fc007006e01d432d91c507e247341f6800502ae472c8e3907323921b7c02d831922324704092918c80f704e40024037800e01ec0028541080e164c2aa918d012a01fc839840d238211f42a2927f202a224c41581d918ea080c01b911880ff1024002407b800e00142a091c6806702640b44011820a03a43168625012d00160198011000a007432b83ed00f61b2c014817d00b62aa43ac829280f7004491a4033806602440614033802200141f6806f016a438a008c005002201bc08682f9003a05941f680b5009a01ac371803300620bd412a886f02b2488200ec3ed000a004403780b5006601ec00e807f0106043402682f90125020e0418033000a0044037807f00f60fb405a82a70b91020e002801100de00cc03d801d00fe020c04982f9048a0a2c91a85d50dbe1674919409381220f0a041c005002201bc03d801d00fe00cc29d8c13243d01fe002806f07da02d4874807f0dbe490203fc005002201bc03d801d012648dc039c06b244900761f68005002201bc05a803300620074035810d009a0be40399225205e11fc20c83f7111652948d640738a760c6c04d85ef05e6015c433808320490076008806f014600cc039853b063603e417c801d109e2fe41b3401d806249945e983f9031e015c1a281490af6007440f81b680e740bc00c8005249e1b7c676912f017201ca037c00500fe03dc08480e102de09dc01c806f12023234974813107064b8c1e6959304f1038636f8ced01720384085c2251d2d038613b803900b2240464692e906b6064c07081788213001432b8a6d01ee01fc74b8225246a03de002807f07da03dc32b811f14da03ec816800500fe0fb407b8657023e29b407d8017210d03ee02d8e9681ef0014008807f006603dc03280fb210e3a5c3f1805a81f703e417c8245051600cc18d8fb881f300cc008831b0a7617bc179886711ba198a032c90105f2026c03285ee81ef001403f82a91202) (ReplayFast.packedGroup 6 0x1496e922b234a47ac04c842b245e5294040888b204e48b40088013227a02cca9c829f23b653ec01a401188fa106401383f68007001c04c801b002201040228013004a46b429880f10666450c80481330005011600d80990ae617648d795392355010600d80452b0e176402040458022006c2158013004a46b402082770266032403282d3228601440504041931a263ca8491aa804b004c04c842b0b465294a45928109ce1c2c040873d0a62023491e81892481004600d80990cae29b40088041002600944c785a3294a522c41684e7286a0e5c29188b9040603fa020c01b0132073c2b985d9235d009632b8a6d00360264009804120121064718859b06c611f48a1804d27b646a2008c65714da006c04c932901820f24754804d00221b6ca84830b004a02ec0a88045048e004c072809a8023001432b842b00c2476c38f923b00220d3c009807722dd009636d9509061602ec0a8898d008a01a4009401b804a195c53691f10036262ca84896a803747c401291950b46195c536901b0132006c0098333279638c423e8533019647bc8ac830903d9006e01291f10db6195c53681cf0fa6075400d91f4804b47c401280c107924ca4215950906164654480901b12d60544123850923de004c2b786591d4a04b2012d1f119da046c00291950856009436e83412a722e7c00980550a11009600291950b4647cc21585c106d247d44be805913160094024915911f60d3c0f491ee80b3012c05282770192007416980a0809302642338557002500d6002923123ea46bc818908b0bb2017a00dc42b004a45648b6801b024e004a012c5a101321d7c00980b10ae6008c80d401f800a506411591eb2036166c8ac401b813215ca007cced04ad001e0128181000a001c007806b2382043417c91c305ea21a400d815d2319006e00291c1013247348c88034801f001400391c320e6022c00791c1003e46f405280132392053c1c7801b223218741458d9511022154429928111561d6c02484fb2319012600291c11dee470c8e691910d0a1a6c238805b0ea2114422785248037001400390732386006c8c6804188ce529200fc005000e40544c3800f238241cc04591c3237a08ac00f80270046004c8a6918d0b465294a458f65015220b427f864318ea47242939118806b00148e19263112222f414382890d0a10cc3a8874f0516113434c87732a1a471a007c00720e6022c8de80350026003c4c380bd2029003e00280350026001c8de907301160344a05822b020601048e380010632003c076861d06160a2c0c381731f71003e003800e808300140039073011646f48e1803500260344a05822b020643243cb91c90a66053c185914d0792053201ac005000e46f48e1867320e6022c00491c7008203447818155231a09f4487803323920be401a814f23960b8c1e484cb229a473402c81190625010600280070ce6470c8de8009238e261c80a84932192010424d9363188e078c43f845b0b2625241ee91cb277245348e485490a3a327c2c3804880d311fca61405f8816004a02dc4710b4214e202cc30b0299013e33980f5110a1544026402f849e02d2009c04f20fa479c009920f00b601f4009804f005e020402c405b800a484202cd21300b2485c27d91a080b3485c00292130026013c01780592436168402d82131b9e17c44538475242a498c45e80011869016e90d91e72046005c009804f005e13fc034890f01a623d418786430db6007c02f92dd04da486402d921480d3479c009804f005e01a47dc82f7016e21b441681d7234101a614f84ff2436479c81180170026013c017830f00d23b946ca801f10a60c541364069861e0a7c90d9023002e004c027802f0516187489180690fa2376c02f916525ba167c8d0921509164862034d21b1e864a4c3ad82c7015501668f38f431e8e486c2d086851392224c44b828d051e4a4c760875b0fb60bdc05584e50e9e059c33e404f800a4844009920f009e448c9099509242d013e02c8019009d0166909807d05a609dc811404fa3ce001404c807d002646842d1822b0042484c86e921709f6047405a4013a342479c027800700b2004c09f90230296017e01090dc802746fc02f91a1012a5294909902300d6004c83e405f8aa64ca486e9213048e408c83e9215002e124a02dc0052436484414f84cb2341016604f83eb018a46fa027c007237e3234480828b05f2479cabf91a0803b060402c804f00b640748fb803f04ee500c099809923f600548ff919723f2168c00e8c8d22b60a5429a84bb26b208240d5809323f9016e02791e900b2406ca01813300b6467c905847d0dde458c028920880b7500c8ca951923dd016600291ea809f02bc0688007202500ee0898021008e18c4413841308ea037c60f87c480630faca7440118fa6011c66c804f00620f2406b80108063011c66c8327227a163c3e540118182011c018801106d500de3e5826f227a0a7c2429381010d00ce19d828880630f4c14e81c48027005c3eb802312550046183800b8d6a02fa002c007000a00448e240058076001436f859d00150016002801101b900160098033006e01e4018803b00b2001402180e500b609dc646828b00bb16a4a0884c480b70fb402180150022016c759817c80b7004408540378022050401b4059802247b201bc03b006600c400891ed21c6))) (q (ReplayFast.packedGroup 5 0x242401240218022003c00e804d01220084122930b001a004c1868e190b3e48ec01e80250a6200ae0399088804b024420184348043012c14a8299004a010c0bb808f04da094c1d580f30056019a006c01d009a02440078021053207b400680258536004c0258e97003d0036010829903da0a6c0259329001a0c2c0a8400da652008414c81ed0536003c0098027009600440a8800501820ae414c81ed052a19bc000808f047600341338055065605ec1d486e712121af456a868108ea4fc43b54021803a01340078013048a090413780210616008c20c80868047488c035908680430904137801d009a003c009802108320244013804b010e008a010c01d009a024400780130096004403583bf0b3600841a7916680473a5c83a87d7294a41a200ec01d015e064200ec00f00260074035810d08320be48f48021005e3aa48b385ef244900860358171244500760078013004e0044057841920fe005ca1691670f9223b43f685230a6204ac912401b800a001c001800f0026004400d8a6d007209dc4808c8d0002195c17c828b003a55fc8d4805d009a02bc8d1401d802600748f791f3009a22a41be401ba036000c8128007001e0044071800507d6004c097801b2062547c81785310f2e40ac00080312059006e0358fdb011619cc1f5801b205608ac3ee8e9704ea091c8008ccb2011006e21d902f0d9640b2007c01107d21964ac3800f204a002407a902b009a0aac18c9009205a1b6c4ff902f099640c2007c0ef0022006cac38025077e47a48d1814b001e0084059804c801f004400d91e9188609cc32c802304a6003c91140258022006c8f48659018203bc0128023a0fe005c8d180a11d4a052c0119166804b5424911401bab0e011c32c83e900d603d40de804d0042006c99480c101de0f24012885510a61f5c949896b131a005c17a82f902a207f40a389ff2115006e32c80f5009a008403581bd0012561c74b87d710aa009400d85bd2109006e32c80f5009a00843e487ed0f9a4bec01d852308de006a012c65901ea01ac0de80090ce6561c14382ef05161a2c21b82268037148c32c80f5009a00dc18780090ce622140278449092e0aac15f854912650046002921d000a02bc026806b2102006c0089026803700148f58901191a0be4145957f2349004600291eb0116008400b87d7294a4692001c007000600148d291eb0132004402694a50102409c010824b245a3a3c00295090c3a4204145801709d9004600291a523d60264008830f294a02047818881204e09cc145922d048a1874184912702ee3b8c8b44011800a00fc06d91eb0132004432b80cb04da0be414f80328023) (q (ReplayFast.packedGroup 4 0x14c415d90e3005a02440008029084619dc0078189013a3b140b8916b003e159465083cd0636014c40d8135031e015c512400f87b2420a006d1ed246a487c0078011000a01b40238013001a48a2008c0150022004c8419029002e124c03190e2802b03440de80808023420c814800501160f649148531246d003e32b8029001e011c3e9806d22d6420c0df9028801f001432b8029002648a48148027001a420c045816a801b0fac03680b50086438c1c9916a8007001c001801b001e004c008800d002a03041e480210a4614c42998023003a24248b3865709aa45ba00ec0c107920074026800f002604a401e802a804748f4094916c8043001c001801b002a003400e804d001e004c010922100d62a7c842888d002e4f948d44021800e000c00d801d009a02440078013004e0aac24185f5110e4bec93180eb06f2044c145861d00450056006801d009a0244025800f0026004400a853100421ff421a85931d2e08341df402180960d0c1994015802a003401092210b1a48f2010c015003a0134048800f0026009c0258483007a00ac32b84d508320efc78d4015801a0074026800f0026004401086450cae48ec017803d004a010c2988015244a02748444021801a003c00e804d00260044010923b007a0094299905d00d6459a017c0132476) (ReplayFast.packedGroup 3 0x1c001800523da00440008009001a4ca48b592350c3a0c2c00580bf018e469c07785a329160c44009400d84ee202c91a4009801200340088001205248d491b861d05163654427926509a2003c009400da46a167c14f87d30026250413b80010c3a0a2c1ba884f10aa49940008099205210641a58707210603348714005800a000c006922880230014914400d800644a40038003000202648f6800d0032004405e8012802347b4000800f8bb2469a006d1ed2052002600080990101000691a91ed001a487c0029233000200a48148005245200240098439246e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40130 : (runProg 6 (evenMask 217) (s40130,get4 s40130 0) p40130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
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
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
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
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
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
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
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
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6527 := (m.poolC false [24, 58] [63] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 54] [63] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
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
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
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
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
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
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h9 h21 h29 h50 h52 h66 h77 h82 h85 h89 h98 h116
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u54 := (R u52 (R u50 (R u49 Z2523 49) 50) 52)
  have u58 := (R u52 (R u50 (R u49 Z2524 49) 50) 52)
  have u34 := (R u52 (R u50 (R u49 Z2525 49) 50) 52)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s40130 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3392,(R (R Z6769 u34 34) u98 98),(R u1 Z3 1)⟩,⟨Z723,(R Z4815 u29 29),(R Z7704 u89 89),Z723⟩,⟨Z1798,(R Z5260 u29 29),Z1798,Z1798⟩,⟨(R u48 Z2410 48),Z5848,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R Z191 u66 66),Z3619,(R (R Z6994 u34 34) u98 98),(R Z191 u66 66)⟩,⟨(R (R u21 (R Z1063 u17 17) 21) u29 29),Z4944,(R (R u21 (R Z1063 u17 17) 21) u29 29),(R (R u21 (R Z1063 u17 17) 21) u29 29)⟩,⟨Z1993,Z5396,Z1993,Z1993⟩,⟨Z2775,Z6162,Z2775,Z2775⟩⟩,⟨⟨Z342,Z3874,(R Z7163 u54 54),Z342⟩,⟨(R (R Z1333 u18 18) u58 58),Z5036,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨Z2140,Z5591,Z2140,Z2140⟩,⟨(R Z2997 u114 114),Z6414,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z519,Z4560,(R Z7372 u54 54),Z519⟩,⟨(R u96 Z1549 96),(R Z5141 u29 29),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2273 112),(R Z5725 u29 29),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3191,(R Z6584 u54 54),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3434,(R Z6835 u89 89),(R u1 Z89 1)⟩,⟨(R Z772 u77 77),Z4860,(R (R Z7744 u34 34) u98 98),(R Z772 u77 77)⟩,⟨(R Z1866 u98 98),Z5276,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u48 Z2471 48),(R (R Z5989 u34 34) u98 98),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R (R Z244 u77 77) u85 85),Z3688,Z7046,(R (R Z244 u77 77) u85 85)⟩,⟨(R u21 Z1149 21),Z4972,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2019,Z5427,Z2019,Z2019⟩,⟨Z2818,Z6242,Z2818,Z2818⟩⟩,⟨⟨Z378,(R Z4008 u29 29),(R Z7241 u89 89),Z378⟩,⟨Z1380,Z5058,Z1380,Z1380⟩,⟨(R Z2188 u98 98),Z5624,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3035,(R (R (R Z6495 u34 34) u89 89) u98 98),Z3035,Z3035⟩⟩,⟨⟨Z557,Z4672,(R (R (R Z7444 u34 34) u77 77) u98 98),Z557⟩,⟨(R u96 Z1601 96),Z5166,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2312,(R Z5745 u29 29),Z2312,Z2312⟩,⟨Z3249,(R Z6618 u58 58),Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3467,(R (R Z6891 u34 34) u98 98),(R u65 Z127 65)⟩,⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z4909,(R (R (R Z7766 u34 34) u58 58) u98 98),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1913,Z5337,Z1913,Z1913⟩,⟨(R u113 Z2511 113),(R Z6044 u77 77),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z275,Z3758,(R Z7075 u77 77),Z275⟩,⟨(R Z1196 u85 85),Z4993,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2041 48),(R Z5532 u29 29),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2837,(R Z6284 u58 58),Z2837,Z2837⟩⟩,⟨⟨Z459,Z4152,(R (R Z7296 u77 77) u89 89),Z459⟩,⟨(R u32 Z1419 32),Z5078,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2217,(R Z5655 u29 29),Z2217,Z2217⟩,⟨Z3094,(R Z6532 u89 89),Z3094,Z3094⟩⟩,⟨⟨Z600,Z4751,(R (R Z7589 u34 34) u98 98),Z600⟩,⟨(R u32 Z1638 32),Z5195,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R Z2346 u77 77),Z5771,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6684 u54 54),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z162,Z3536,Z6925,Z162⟩,⟨Z979,Z4927,Z979,Z979⟩,⟨Z1959,(R Z5372 u29 29),Z1959,Z1959⟩,⟨(R u52 (R u50 Z2641 50) 52),(R Z6126 u89 89),(R u52 (R u50 Z2641 50) 52),(R u52 (R u50 Z2641 50) 52)⟩⟩,⟨⟨Z310,Z3855,(R (R Z7130 u34 34) u98 98),Z310⟩,⟨(R u96 Z1235 96),Z5014,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2084,Z5550,Z2084,Z2084⟩,⟨(R u113 Z2930 113),(R (R Z6330 u54 54) u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z489,Z4384,(R (R Z7350 u58 58) u89 89),Z489⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5115,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨Z2237,Z5692,Z2237,Z2237⟩,⟨Z3145,(R (R Z6554 u34 34) u98 98),Z3145,Z3145⟩⟩,⟨⟨Z678,Z4774,Z7617,Z678⟩,⟨(R u96 Z1655 96),Z5231,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2378 112),Z5817,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3333,(R Z6733 u77 77),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3397,(R (R (R Z6783 u34 34) u77 77) u98 98),(R u65 Z24 65)⟩,⟨Z737,Z4819,(R (R Z7725 u54 54) u89 89),Z737⟩,⟨Z1812,(R Z5264 u29 29),Z1812,Z1812⟩,⟨(R u112 Z2430 112),Z5862,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R u1 Z199 1),Z3647,(R (R Z6999 u34 34) u98 98),(R u1 Z199 1)⟩,⟨(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53),Z4948,(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53)⟩,⟨Z2002,Z5401,Z2002,Z2002⟩,⟨(R Z2782 u114 114),Z6170,(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z349,Z3878,(R (R Z7178 u34 34) u98 98),Z349⟩,⟨(R u82 Z1351 82),Z5041,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R Z2159 u58 58),(R Z5603 u29 29),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3006,Z6420,Z3006,Z3006⟩⟩,⟨⟨Z531,Z4588,(R Z7395 u58 58),Z531⟩,⟨(R u96 Z1559 96),(R Z5145 u29 29),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2280 112),(R Z5730 u29 29),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3202,(R Z6592 u58 58),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3445,(R (R (R Z6843 u34 34) u54 54) u98 98),(R u1 Z99 1)⟩,⟨Z777,Z4868,(R (R (R Z7749 u34 34) u54 54) u98 98),Z777⟩,⟨(R (R Z1870 u98 98) u116 116),Z5285,(R (R Z1870 u98 98) u116 116),(R (R Z1870 u98 98) u116 116)⟩,⟨(R u112 Z2475 112),Z5994,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z260,Z3703,(R Z7057 u89 89),Z260⟩,⟨(R u21 Z1162 21),Z4977,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2023,(R Z5462 u29 29),Z2023,Z2023⟩,⟨Z2822,(R (R Z6254 u34 34) u98 98),Z2822,Z2822⟩⟩,⟨⟨Z385,Z4032,(R (R (R Z7252 u34 34) u54 54) u98 98),Z385⟩,⟨Z1403,Z5063,Z1403,Z1403⟩,⟨Z2198,Z5635,Z2198,Z2198⟩,⟨Z3043,(R Z6500 u89 89),Z3043,Z3043⟩⟩,⟨⟨Z562,Z4708,(R (R (R Z7449 u34 34) u77 77) u98 98),Z562⟩,⟨(R u96 Z1605 96),Z5172,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2316,(R Z5749 u29 29),Z2316,Z2316⟩,⟨Z3254,Z6628,Z3254,Z3254⟩⟩⟩,⟨⟨⟨Z139,Z3503,Z6899,Z139⟩,⟨Z941,Z4913,(R Z7791 u58 58),Z941⟩,⟨Z1922,Z5353,Z1922,Z1922⟩,⟨(R u113 Z2516 113),(R (R Z6063 u34 34) u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z282,Z3762,(R (R Z7097 u34 34) u98 98),Z282⟩,⟨(R Z1200 u85 85),Z4997,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u112 Z2058 112),(R Z5537 u29 29),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u52 Z2859 52),(R Z6298 u77 77),(R u52 Z2859 52),(R u52 Z2859 52)⟩⟩,⟨⟨Z473,Z4188,(R Z7305 u77 77),Z473⟩,⟨(R u32 Z1430 32),Z5086,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2224,(R Z5659 u29 29),Z2224,Z2224⟩,⟨(R Z3104 u116 116),(R (R Z6536 u34 34) u98 98),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z614,(R Z4757 u29 29),(R (R (R Z7594 u34 34) u58 58) u98 98),Z614⟩,⟨(R u96 Z1643 96),Z5199,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2350 48),Z5784,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3319,Z6694,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z172,Z3557,(R (R (R Z6936 u34 34) u77 77) u98 98),Z172⟩,⟨(R Z985 u81 81),Z4931,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1971 u98 98),Z5376,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u52 Z2646 52),Z6133,(R u52 Z2646 52),(R u52 Z2646 52)⟩⟩,⟨⟨Z322,Z3859,(R (R Z7135 u34 34) u98 98),Z322⟩,⟨(R u96 Z1242 96),Z5019,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2110,Z5563,Z2110,Z2110⟩,⟨Z2973,(R (R Z6340 u58 58) u77 77),Z2973,Z2973⟩⟩,⟨⟨Z497,Z4404,(R (R Z7355 u34 34) u98 98),Z497⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5120,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨Z2241,Z5702,Z2241,Z2241⟩,⟨Z3153,(R (R (R Z6558 u34 34) u58 58) u98 98),Z3153,Z3153⟩⟩,⟨⟨Z692,Z4782,(R (R (R Z7689 u34 34) u89 89) u98 98),Z692⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5241,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2388 112),Z5824,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3341,Z6739,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3418,(R Z6792 u77 77),(R u65 Z30 65)⟩,⟨Z741,Z4828,(R (R Z7734 u34 34) u98 98),Z741⟩,⟨Z1817,Z5268,Z1817,Z1817⟩,⟨(R u112 Z2434 112),Z5951,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u21 (R u1 Z206 1) 21),Z3665,(R Z7019 u58 58),(R u21 (R u1 Z206 1) 21)⟩,⟨(R (R Z1121 u18 18) u54 54),Z4956,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z2009,Z5405,Z2009,Z2009⟩,⟨Z2787,(R (R Z6194 u34 34) u98 98),Z2787,Z2787⟩⟩,⟨⟨Z353,Z3882,Z7184,Z353⟩,⟨Z1368,Z5045,Z1368,Z1368⟩,⟨Z2166,Z5612,Z2166,Z2166⟩,⟨(R (R Z3023 u51 51) u57 57),Z6436,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z538 u9 9),Z4620,(R Z7416 u77 77),(R Z538 u9 9)⟩,⟨(R u32 Z1577 32),Z5150,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2287 112),(R Z5736 u29 29),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3210,Z6600,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3451,(R (R Z6847 u34 34) u98 98),(R u1 Z103 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4885,(R (R Z7753 u34 34) u98 98),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5296,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u112 Z2479 112),Z6016,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z264,Z3708,Z7061,Z264⟩,⟨Z1180,Z4983,Z1180,Z1180⟩,⟨Z2027,Z5497,Z2027,Z2027⟩,⟨Z2829,Z6262,Z2829,Z2829⟩⟩,⟨⟨Z401,Z4060,(R (R Z7256 u34 34) u98 98),Z401⟩,⟨(R Z1407 u89 89),Z5067,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2203,Z5641,Z2203,Z2203⟩,⟨Z3047,(R Z6508 u89 89),Z3047,Z3047⟩⟩,⟨⟨Z567,Z4737,(R (R Z7469 u54 54) u77 77),Z567⟩,⟨Z1624,Z5177,Z1624,Z1624⟩,⟨Z2332,Z5760,Z2332,Z2332⟩,⟨Z3261,(R Z6642 u58 58),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z153,Z3521,(R (R Z6907 u34 34) u98 98),Z153⟩,⟨(R (R Z960 u17 17) u51 51),Z4919,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1933,Z5359,Z1933,Z1933⟩,⟨(R u113 Z2613 113),Z6086,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z294 u66 66),Z3821,(R (R (R Z7118 u34 34) u89 89) u98 98),(R Z294 u66 66)⟩,⟨(R u32 Z1209 32),(R Z5002 u29 29),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2067 112),(R Z5541 u29 29),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2876,(R (R (R Z6312 u34 34) u77 77) u98 98),Z2876,Z2876⟩⟩,⟨⟨Z478,Z4216,Z7325,Z478⟩,⟨(R u96 Z1445 96),Z5101,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2229,Z5668,Z2229,Z2229⟩,⟨(R (R (R Z3131 u29 29) u53 53) u57 57),(R (R Z6541 u34 34) u98 98),(R (R (R Z3131 u29 29) u53 53) u57 57),(R (R (R Z3131 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z633,Z4762,Z7598,Z633⟩,⟨(R u96 Z1647 96),Z5206,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2360 48),Z5797,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3323,(R Z6708 u58 58),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z177,Z3564,(R Z6960 u89 89),Z177⟩,⟨(R u52 Z999 52),Z4935,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R Z1975 u98 98),Z5380,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u113 Z2712 113),Z6138,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z329,Z3864,Z7143,Z329⟩,⟨(R (R (R Z1275 u9 9) u17 17) u29 29),Z5027,(R (R (R Z1275 u9 9) u17 17) u29 29),(R (R (R Z1275 u9 9) u17 17) u29 29)⟩,⟨Z2121,Z5576,Z2121,Z2121⟩,⟨Z2979,(R Z6348 u77 77),Z2979,Z2979⟩⟩,⟨⟨(R Z506 u66 66),Z4468,(R (R Z7360 u34 34) u98 98),(R Z506 u66 66)⟩,⟨(R u32 Z1531 32),(R Z5127 u29 29),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2248 48),(R Z5711 u29 29),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3157,(R (R Z6564 u34 34) u98 98),Z3157,Z3157⟩⟩,⟨⟨Z697,Z4789,(R (R (R (R Z7694 u34 34) u58 58) u89 89) u98 98),Z697⟩,⟨Z1770,Z5248,Z1770,Z1770⟩,⟨(R u48 Z2402 48),Z5833,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3359,Z6746,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3428,Z6814,(R u1 Z37 1)⟩,⟨Z768,Z4842,(R (R Z7739 u34 34) u98 98),Z768⟩,⟨(R u52 Z1828 52),Z5272,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u48 Z2458 48),Z5966,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R u21 (R u1 Z213 1) 21),Z3672,(R Z7042 u89 89),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u82 Z1139 82),(R Z4968 u29 29),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z2015,Z5417,Z2015,Z2015⟩,⟨Z2807,Z6202,Z2807,Z2807⟩⟩,⟨⟨Z365,Z3886,(R (R Z7217 u34 34) u98 98),Z365⟩,⟨Z1375,Z5052,Z1375,Z1375⟩,⟨Z2178,Z5618,Z2178,Z2178⟩,⟨Z3030,Z6446,Z3030,Z3030⟩⟩,⟨⟨Z545,Z4648,(R (R Z7436 u77 77) u89 89),Z545⟩,⟨(R u32 Z1581 32),Z5158,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2304,(R Z5741 u29 29),Z2304,Z2304⟩,⟨Z3234,Z6613,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3456,(R Z6864 u54 54),(R u65 Z117 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4899,(R (R (R Z7762 u34 34) u54 54) u98 98),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1906,Z5331,Z1906,Z1906⟩,⟨(R u112 Z2483 112),Z6035,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z268,Z3716,(R (R Z7071 u77 77) u89 89),Z268⟩,⟨Z1192,Z4989,Z1192,Z1192⟩,⟨(R u48 Z2032 48),Z5526,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2833,(R Z6274 u54 54),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z434 65),Z4100,Z7271,(R u65 Z434 65)⟩,⟨Z1411,Z5071,Z1411,Z1411⟩,⟨Z2208,Z5647,Z2208,Z2208⟩,⟨Z3051,(R (R Z6524 u58 58) u89 89),Z3051,Z3051⟩⟩,⟨⟨Z593,Z4743,(R (R Z7482 u54 54) u77 77),Z593⟩,⟨(R u32 Z1634 32),Z5182,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2342,Z5765,Z2342,Z2342⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6652,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z158,Z3528,Z6919,Z158⟩,⟨Z969,Z4923,Z969,Z969⟩,⟨(R (R Z1950 u34 34) u54 54),(R Z5365 u29 29),(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u113 Z2617 113),(R Z6110 u77 77),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z299 u66 66),Z3829,(R Z7126 u89 89),(R Z299 u66 66)⟩,⟨(R u32 Z1219 32),(R Z5006 u29 29),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2074 112),Z5545,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2892 u116 116),(R Z6318 u77 77),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨(R Z483 u9 9),Z4236,(R (R (R Z7343 u34 34) u89 89) u98 98),(R Z483 u9 9)⟩,⟨(R u96 Z1452 96),Z5109,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2233,Z5681,Z2233,Z2233⟩,⟨Z3139,(R (R (R Z6549 u34 34) u54 54) u98 98),Z3139,Z3139⟩⟩,⟨⟨(R (R Z644 u9 9) u29 29),Z4769,Z7608,(R (R Z644 u9 9) u29 29)⟩,⟨(R u96 Z1651 96),Z5225,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2364 48),Z5809,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3327,(R Z6720 u89 89),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z187,Z3614,(R Z6988 u89 89),Z187⟩,⟨Z1021,Z4940,Z1021,Z1021⟩,⟨Z1980,Z5391,Z1980,Z1980⟩,⟨(R u113 Z2724 113),(R Z6152 u54 54),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z334,Z3870,(R Z7153 u54 54),Z334⟩,⟨Z1307,Z5032,Z1307,Z1307⟩,⟨Z2133,Z5582,Z2133,Z2133⟩,⟨Z2991,(R (R Z6410 u34 34) u98 98),Z2991,Z2991⟩⟩,⟨⟨(R Z511 u66 66),Z4508,(R Z7365 u54 54),(R Z511 u66 66)⟩,⟨(R u32 Z1535 32),Z5136,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2255 48),(R Z5715 u29 29),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3182 u54 54),Z6570,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z718 u77 77),Z4799,(R (R Z7700 u54 54) u89 89),(R Z718 u77 77)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5252,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u48 Z2406 48),Z5842,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3385,(R (R Z6754 u34 34) u98 98),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3393,Z6770,(R u1 Z4 1)⟩,⟨Z724,Z4816,(R (R Z7707 u54 54) u89 89),Z724⟩,⟨Z1799,(R Z5261 u29 29),Z1799,Z1799⟩,⟨(R u48 Z2411 48),Z5852,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R Z193 u66 66),Z3620,(R (R (R Z6996 u34 34) u54 54) u98 98),(R Z193 u66 66)⟩,⟨(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),Z4945,(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53)⟩,⟨Z1996,Z5397,Z1996,Z1996⟩,⟨Z2776,Z6164,Z2776,Z2776⟩⟩,⟨⟨Z346,Z3875,(R Z7165 u54 54),Z346⟩,⟨(R u82 Z1347 82),Z5037,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2143,Z5592,Z2143,Z2143⟩,⟨(R Z2998 u114 114),Z6416,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z522,Z4564,Z7373,Z522⟩,⟨(R u96 Z1556 96),(R Z5142 u29 29),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2274 112),(R Z5727 u29 29),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3192,Z6585,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3437,(R (R Z6839 u34 34) u98 98),(R u1 Z90 1)⟩,⟨(R Z773 u77 77),Z4861,(R (R (R Z7745 u34 34) u58 58) u98 98),(R Z773 u77 77)⟩,⟨(R (R Z1867 u98 98) u116 116),Z5277,(R (R Z1867 u98 98) u116 116),(R (R Z1867 u98 98) u116 116)⟩,⟨(R u112 Z2472 112),(R (R Z5990 u34 34) u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z247,Z3697,Z7051,Z247⟩,⟨(R u21 Z1159 21),Z4973,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2020,Z5430,Z2020,Z2020⟩,⟨Z2819,Z6244,Z2819,Z2819⟩⟩,⟨⟨Z379,Z4012,(R (R Z7248 u34 34) u98 98),Z379⟩,⟨Z1385,Z5059,Z1385,Z1385⟩,⟨Z2189,Z5625,Z2189,Z2189⟩,⟨Z3038,(R (R (R Z6496 u34 34) u89 89) u98 98),Z3038,Z3038⟩⟩,⟨⟨Z559,Z4676,(R (R (R Z7445 u34 34) u77 77) u98 98),Z559⟩,⟨(R u96 Z1602 96),Z5168,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2313,(R Z5746 u29 29),Z2313,Z2313⟩,⟨Z3250,(R Z6620 u58 58),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3498,Z6892,(R u65 Z128 65)⟩,⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R Z4910 u29 29),(R (R (R Z7767 u34 34) u58 58) u98 98),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1918,Z5338,Z1918,Z1918⟩,⟨(R u113 Z2512 113),Z6050,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z276,Z3759,(R Z7078 u77 77),Z276⟩,⟨(R Z1197 u85 85),Z4994,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2045 48),(R Z5534 u29 29),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2838,Z6286,Z2838,Z2838⟩⟩,⟨⟨Z470,Z4156,(R (R (R Z7297 u34 34) u77 77) u98 98),Z470⟩,⟨(R u32 Z1420 32),Z5080,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2218,(R Z5656 u29 29),Z2218,Z2218⟩,⟨(R Z3100 u116 116),(R (R Z6533 u34 34) u98 98),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z605,Z4752,(R (R Z7590 u34 34) u98 98),Z605⟩,⟨(R u32 Z1639 32),Z5196,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R Z2347 u77 77),Z5772,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6686 u54 54),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z163,Z3542,Z6928,Z163⟩,⟨Z980,Z4928,Z980,Z980⟩,⟨Z1960,Z5373,Z1960,Z1960⟩,⟨(R u52 (R u50 Z2642 50) 52),(R Z6128 u89 89),(R u52 (R u50 Z2642 50) 52),(R u52 (R u50 Z2642 50) 52)⟩⟩,⟨⟨Z315,Z3856,(R (R (R Z7132 u34 34) u54 54) u98 98),Z315⟩,⟨(R u96 Z1236 96),Z5015,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5559,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2933 113),(R (R Z6332 u54 54) u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z491,Z4392,(R Z7351 u89 89),Z491⟩,⟨(R (R Z1514 u85 85) u89 89),(R Z5116 u29 29),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2238,Z5694,Z2238,Z2238⟩,⟨Z3146,(R (R Z6555 u34 34) u98 98),Z3146,Z3146⟩⟩,⟨⟨Z679,Z4775,Z7628,Z679⟩,⟨(R u96 Z1656 96),Z5235,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2385 112),Z5819,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3335,Z6735,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3399,(R (R Z6788 u54 54) u77 77),(R u65 Z25 65)⟩,⟨Z738,Z4820,(R Z7728 u89 89),Z738⟩,⟨Z1813,(R Z5265 u29 29),Z1813,Z1813⟩,⟨(R u112 Z2431 112),Z5868,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u21 (R u1 Z200 1) 21),Z3649,(R (R Z7000 u34 34) u98 98),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1095,Z4949,Z1095,Z1095⟩,⟨Z2004,Z5402,Z2004,Z2004⟩,⟨(R Z2783 u114 114),(R Z6174 u77 77),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z350,Z3879,Z7179,Z350⟩,⟨(R u82 Z1353 82),Z5042,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R (R Z2161 u34 34) u58 58),(R Z5606 u29 29),(R (R Z2161 u34 34) u58 58),(R (R Z2161 u34 34) u58 58)⟩,⟨Z3009,Z6424,Z3009,Z3009⟩⟩,⟨⟨(R Z533 u9 9),Z4596,(R (R Z7412 u77 77) u89 89),(R Z533 u9 9)⟩,⟨(R u96 Z1560 96),(R Z5146 u29 29),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2281 112),(R Z5731 u29 29),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3206,Z6594,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3446,(R (R Z6844 u34 34) u98 98),(R u1 Z100 1)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4875,(R (R Z7750 u34 34) u98 98),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1871,Z5286,Z1871,Z1871⟩,⟨(R u112 Z2476 112),Z5998,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z261,Z3704,(R (R Z7058 u34 34) u98 98),Z261⟩,⟨(R u21 Z1164 21),Z4979,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2024,Z5480,Z2024,Z2024⟩,⟨Z2823,Z6257,Z2823,Z2823⟩⟩,⟨⟨Z386,Z4044,(R (R Z7253 u34 34) u98 98),Z386⟩,⟨Z1404,Z5064,Z1404,Z1404⟩,⟨Z2200,Z5636,Z2200,Z2200⟩,⟨Z3044,(R Z6501 u89 89),Z3044,Z3044⟩⟩,⟨⟨Z563,Z4732,(R (R (R (R Z7450 u34 34) u58 58) u77 77) u98 98),Z563⟩,⟨(R u96 Z1606 96),Z5173,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2326,(R Z5750 u29 29),Z2326,Z2326⟩,⟨Z3255,(R Z6636 u54 54),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z141,Z3505,(R Z6902 u77 77),Z141⟩,⟨Z953,Z4914,(R Z7800 u58 58),Z953⟩,⟨Z1923,Z5356,Z1923,Z1923⟩,⟨(R u113 Z2518 113),(R (R Z6064 u34 34) u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z287,Z3763,Z7098,Z287⟩,⟨Z1201,Z4999,Z1201,Z1201⟩,⟨(R u112 Z2061 112),(R Z5538 u29 29),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2864 u54 54),(R Z6300 u77 77),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z475,Z4196,(R Z7306 u77 77),Z475⟩,⟨(R u32 Z1432 32),(R Z5091 u29 29),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2226,(R Z5660 u29 29),Z2226,Z2226⟩,⟨Z3105,(R (R Z6538 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z616,Z4758,(R (R Z7595 u34 34) u98 98),Z616⟩,⟨(R u96 Z1644 96),Z5201,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2351 48),Z5788,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3320,Z6696,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z173,Z3559,(R Z6937 u77 77),Z173⟩,⟨(R Z986 u81 81),Z4932,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1972 u98 98),Z5377,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u52 Z2647 52),Z6134,(R u52 Z2647 52),(R u52 Z2647 52)⟩⟩,⟨⟨Z323,Z3860,(R (R Z7136 u34 34) u98 98),Z323⟩,⟨(R u96 Z1244 96),Z5020,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2112,Z5566,Z2112,Z2112⟩,⟨Z2975,(R Z6342 u77 77),Z2975,Z2975⟩⟩,⟨⟨Z498,Z4432,(R (R (R Z7357 u34 34) u54 54) u98 98),Z498⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z5121,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨Z2242,Z5704,Z2242,Z2242⟩,⟨Z3154,(R (R (R Z6560 u34 34) u58 58) u98 98),Z3154,Z3154⟩⟩,⟨⟨Z693,Z4785,(R (R (R Z7690 u34 34) u89 89) u98 98),Z693⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5242,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2389 112),Z5825,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3351,Z6740,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3424,(R Z6807 u89 89),(R u65 Z32 65)⟩,⟨Z742,Z4834,(R (R (R Z7736 u34 34) u54 54) u98 98),Z742⟩,⟨Z1818,Z5269,Z1818,Z1818⟩,⟨(R u112 Z2435 112),Z5954,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u1 Z207 1),Z3666,Z7020,(R u1 Z207 1)⟩,⟨(R u82 Z1133 82),Z4960,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z2010,Z5406,Z2010,Z2010⟩,⟨Z2795,(R (R Z6195 u34 34) u98 98),Z2795,Z2795⟩⟩,⟨⟨Z354,Z3883,Z7186,Z354⟩,⟨Z1370,Z5046,Z1370,Z1370⟩,⟨Z2168,Z5613,Z2168,Z2168⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6440 u58 58),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z541,Z4628,(R Z7422 u77 77),Z541⟩,⟨(R u32 Z1578 32),Z5151,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2295,(R Z5737 u29 29),Z2295,Z2295⟩,⟨Z3211,Z6604,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3452,Z6848,(R u1 Z104 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4888,(R (R (R Z7759 u34 34) u54 54) u98 98),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5301,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u112 Z2480 112),Z6022,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z265,Z3710,Z7064,Z265⟩,⟨Z1181,Z4984,Z1181,Z1181⟩,⟨Z2028,Z5511,Z2028,Z2028⟩,⟨Z2830,Z6265,Z2830,Z2830⟩⟩,⟨⟨Z403,Z4068,Z7257,Z403⟩,⟨(R Z1408 u89 89),Z5068,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2204,Z5642,Z2204,Z2204⟩,⟨Z3048,(R (R Z6516 u54 54) u89 89),Z3048,Z3048⟩⟩,⟨⟨Z588,Z4739,(R (R Z7479 u54 54) u77 77),Z588⟩,⟨(R u32 Z1629 32),Z5178,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2333,Z5761,Z2333,Z2333⟩,⟨Z3262,(R Z6644 u58 58),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z154,Z3522,Z6908,Z154⟩,⟨(R (R Z962 u17 17) u51 51),Z4920,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R (R Z1945 u34 34) u54 54),Z5360,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u113 Z2614 113),Z6088,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z295 u66 66),Z3823,(R Z7119 u89 89),(R Z295 u66 66)⟩,⟨(R u32 Z1215 32),(R Z5003 u29 29),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2070 112),Z5542,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2887 u116 116),(R Z6313 u77 77),(R Z2887 u116 116),(R Z2887 u116 116)⟩⟩,⟨⟨Z479,Z4224,Z7328,Z479⟩,⟨(R u96 Z1446 96),(R Z5104 u29 29),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2230,Z5669,Z2230,Z2230⟩,⟨Z3132,(R (R Z6542 u34 34) u98 98),Z3132,Z3132⟩⟩,⟨⟨(R (R Z639 u9 9) u29 29),Z4763,Z7601,(R (R Z639 u9 9) u29 29)⟩,⟨(R u96 Z1648 96),Z5212,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2361 48),Z5800,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3324,Z6712,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z184,Z3566,(R (R Z6961 u34 34) u98 98),Z184⟩,⟨(R u82 Z1016 82),Z4936,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1976 u98 98),Z5381,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨(R u113 Z2713 113),Z6140,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z330,Z3866,Z7144,Z330⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5028,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2122,Z5577,Z2122,Z2122⟩,⟨Z2984,(R Z6406 u89 89),Z2984,Z2984⟩⟩,⟨⟨(R Z507 u66 66),Z4484,(R (R Z7361 u34 34) u98 98),(R Z507 u66 66)⟩,⟨(R u32 Z1532 32),Z5129,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2249 48),(R Z5712 u29 29),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3158,(R (R Z6566 u34 34) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z714,Z4791,(R (R (R Z7695 u34 34) u89 89) u98 98),Z714⟩,⟨Z1783,Z5249,Z1783,Z1783⟩,⟨(R u48 Z2403 48),Z5838,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3375,Z6747,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3430,(R (R (R Z6829 u34 34) u89 89) u98 98),(R u1 Z40 1)⟩,⟨Z769,Z4843,(R (R Z7740 u34 34) u98 98),Z769⟩,⟨Z1851,Z5273,Z1851,Z1851⟩,⟨(R u48 Z2460 48),(R Z5970 u77 77),(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R u65 Z221 65),Z3677,(R (R Z7043 u34 34) u98 98),(R u65 Z221 65)⟩,⟨(R u82 Z1140 82),Z4969,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z2016,(R Z5420 u29 29),Z2016,Z2016⟩,⟨(R (R Z2810 u51 51) u53 53),Z6226,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z366,Z3976,Z7219,Z366⟩,⟨Z1376,Z5055,Z1376,Z1376⟩,⟨Z2181,Z5619,Z2181,Z2181⟩,⟨Z3031,Z6448,Z3031,Z3031⟩⟩,⟨⟨Z548,Z4652,(R (R Z7437 u77 77) u89 89),Z548⟩,⟨(R u32 Z1582 32),Z5160,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2305,(R Z5742 u29 29),Z2305,Z2305⟩,⟨Z3235,Z6614,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,(R Z6874 u54 54),(R u65 Z118 65)⟩,⟨(R u82 Z920 82),Z4904,(R (R (R Z7763 u34 34) u58 58) u98 98),(R u82 Z920 82)⟩,⟨Z1907,Z5333,Z1907,Z1907⟩,⟨(R u112 Z2484 112),Z6036,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z269,Z3719,(R (R (R Z7072 u34 34) u77 77) u98 98),Z269⟩,⟨Z1193,Z4990,Z1193,Z1193⟩,⟨(R u48 Z2035 48),Z5528,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2834,(R Z6276 u54 54),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z441 65),Z4120,(R Z7273 u54 54),(R u65 Z441 65)⟩,⟨(R Z1412 u89 89),Z5072,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨Z2209,Z5650,Z2209,Z2209⟩,⟨Z3052,(R Z6526 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z594,Z4744,(R Z7485 u77 77),Z594⟩,⟨(R u32 Z1635 32),Z5188,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R Z2343 u77 77),Z5767,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6674 u54 54),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z159,Z3530,(R Z6921 u89 89),Z159⟩,⟨Z970,Z4924,Z970,Z970⟩,⟨Z1953,(R Z5368 u29 29),Z1953,Z1953⟩,⟨(R Z2626 u116 116),(R Z6112 u77 77),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z300,Z3830,(R Z7127 u89 89),Z300⟩,⟨(R u32 Z1221 32),(R Z5007 u29 29),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2076 112),Z5546,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2921 113),(R Z6320 u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z484 u9 9),Z4248,(R Z7344 u89 89),(R Z484 u9 9)⟩,⟨(R u96 Z1456 96),Z5111,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2234,Z5683,Z2234,Z2234⟩,⟨Z3141,(R (R (R Z6550 u34 34) u54 54) u98 98),Z3141,Z3141⟩⟩,⟨⟨Z671,Z4771,Z7611,Z671⟩,⟨(R u96 Z1652 96),Z5227,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2375 112),Z5813,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3328,(R (R Z6721 u34 34) u98 98),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3615,(R Z6990 u89 89),(R Z188 u66 66)⟩,⟨(R u82 Z1027 82),(R Z4941 u29 29),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1988,Z5393,Z1988,Z1988⟩,⟨(R Z2731 u85 85),Z6154,(R Z2731 u85 85),(R Z2731 u85 85)⟩⟩,⟨⟨Z335,Z3871,Z7154,Z335⟩,⟨Z1310,Z5033,Z1310,Z1310⟩,⟨Z2134,Z5585,Z2134,Z2134⟩,⟨(R Z2993 u114 114),(R (R Z6411 u34 34) u98 98),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z512,(R Z4520 u29 29),Z7366,Z512⟩,⟨(R u96 Z1546 96),(R Z5138 u29 29),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2260 48),(R Z5718 u29 29),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3184 u54 54) u58 58),Z6572,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R Z719 u77 77),(R Z4802 u29 29),(R Z7701 u89 89),(R Z719 u77 77)⟩,⟨(R (R Z1791 u33 33) u51 51),Z5256,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u48 Z2407 48),Z5845,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3386,Z6755,Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3394,Z6775,(R u1 Z8 1)⟩,⟨Z735,Z4817,(R Z7710 u89 89),Z735⟩,⟨Z1800,(R Z5262 u29 29),Z1800,Z1800⟩,⟨(R u112 Z2428 112),Z5855,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z194,Z3644,(R (R Z6997 u34 34) u98 98),Z194⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4946,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1998,Z5399,Z1998,Z1998⟩,⟨Z2780,Z6166,Z2780,Z2780⟩⟩,⟨⟨Z347,Z3876,Z7175,Z347⟩,⟨(R u82 Z1348 82),Z5038,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R (R Z2157 u34 34) u58 58),Z5597,(R (R Z2157 u34 34) u58 58),(R (R Z2157 u34 34) u58 58)⟩,⟨Z2999,Z6417,Z2999,Z2999⟩⟩,⟨⟨Z529,Z4568,(R Z7374 u58 58),Z529⟩,⟨(R u96 Z1557 96),(R Z5143 u29 29),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2275 112),(R Z5728 u29 29),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3193,Z6586,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3439,(R (R Z6840 u34 34) u98 98),(R u1 Z91 1)⟩,⟨(R Z774 u77 77),Z4862,(R (R Z7746 u34 34) u98 98),(R Z774 u77 77)⟩,⟨(R (R Z1868 u98 98) u116 116),Z5279,(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u112 Z2473 112),(R (R Z5991 u34 34) u98 98),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z249,Z3699,(R Z7053 u77 77),Z249⟩,⟨(R u21 Z1160 21),Z4974,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2021,(R Z5455 u29 29),Z2021,Z2021⟩,⟨Z2820,(R Z6250 u89 89),Z2820,Z2820⟩⟩,⟨⟨Z380,Z4020,(R (R Z7249 u34 34) u98 98),Z380⟩,⟨Z1394,Z5061,Z1394,Z1394⟩,⟨Z2191,Z5632,Z2191,Z2191⟩,⟨Z3041,(R Z6497 u89 89),Z3041,Z3041⟩⟩,⟨⟨Z560,Z4688,(R (R (R Z7446 u34 34) u77 77) u98 98),Z560⟩,⟨(R u96 Z1603 96),Z5170,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2314,(R Z5747 u29 29),Z2314,Z2314⟩,⟨Z3251,Z6622,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3500,Z6893,(R u65 Z129 65)⟩,⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4911,(R (R Z7768 u34 34) u98 98),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨Z1919,Z5342,Z1919,Z1919⟩,⟨(R u113 Z2513 113),(R (R Z6061 u34 34) u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z277,Z3760,(R Z7080 u77 77),Z277⟩,⟨(R Z1198 u85 85),Z4995,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2048 48),(R Z5535 u29 29),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2839,Z6288,Z2839,Z2839⟩⟩,⟨⟨Z471,Z4168,(R Z7300 u77 77),Z471⟩,⟨(R u32 Z1425 32),Z5081,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2219,(R Z5657 u29 29),Z2219,Z2219⟩,⟨Z3101,(R (R Z6534 u34 34) u98 98),Z3101,Z3101⟩⟩,⟨⟨Z612,Z4754,(R (R (R Z7592 u34 34) u54 54) u98 98),Z612⟩,⟨(R u32 Z1640 32),(R Z5197 u29 29),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2348,Z5775,Z2348,Z2348⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6688 u54 54),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z164,Z3543,(R Z6933 u77 77),Z164⟩,⟨(R Z983 u81 81),Z4929,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1966,Z5374,Z1966,Z1966⟩,⟨(R u52 (R u50 Z2643 50) 52),(R (R Z6130 u34 34) u98 98),(R u52 (R u50 Z2643 50) 52),(R u52 (R u50 Z2643 50) 52)⟩⟩,⟨⟨Z320,Z3857,(R (R Z7133 u34 34) u98 98),Z320⟩,⟨(R u96 Z1238 96),Z5017,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5560,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2936 113),(R Z6336 u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z492,Z4396,(R (R Z7353 u34 34) u98 98),Z492⟩,⟨(R (R Z1515 u77 77) u89 89),Z5117,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2239,Z5695,Z2239,Z2239⟩,⟨Z3147,(R (R Z6556 u34 34) u98 98),Z3147,Z3147⟩⟩,⟨⟨Z680,Z4777,(R Z7630 u58 58),Z680⟩,⟨(R u96 Z1657 96),(R Z5236 u29 29),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2386 112),Z5821,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3337,(R Z6737 u89 89),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3412,(R Z6789 u77 77),(R u65 Z27 65)⟩,⟨Z739,Z4822,(R (R Z7730 u58 58) u89 89),Z739⟩,⟨Z1814,(R Z5266 u29 29),Z1814,Z1814⟩,⟨(R u112 Z2432 112),Z5869,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u1 Z201 1),Z3651,Z7001,(R u1 Z201 1)⟩,⟨(R u21 Z1098 21),Z4950,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2006,Z5403,Z2006,Z2006⟩,⟨(R Z2785 u114 114),(R Z6176 u77 77),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z351,Z3880,Z7180,Z351⟩,⟨(R Z1356 u89 89),Z5043,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R (R Z2162 u34 34) u58 58),Z5610,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨Z3018,(R Z6432 u54 54),Z3018,Z3018⟩⟩,⟨⟨(R Z534 u9 9),Z4600,(R (R (R Z7413 u34 34) u77 77) u98 98),(R Z534 u9 9)⟩,⟨(R u96 Z1561 96),(R Z5147 u29 29),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2285 112),(R Z5732 u29 29),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3207,Z6596,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3447,(R (R (R Z6845 u34 34) u58 58) u98 98),(R u1 Z101 1)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4876,(R (R (R Z7751 u34 34) u58 58) u98 98),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1873,Z5292,Z1873,Z1873⟩,⟨(R u112 Z2477 112),(R Z6012 u54 54),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z262,Z3706,Z7059,Z262⟩,⟨Z1167,Z4981,Z1167,Z1167⟩,⟨Z2025,Z5481,Z2025,Z2025⟩,⟨Z2827,Z6258,Z2827,Z2827⟩⟩,⟨⟨Z391,Z4052,(R (R (R Z7254 u34 34) u58 58) u98 98),Z391⟩,⟨Z1405,Z5065,Z1405,Z1405⟩,⟨Z2201,Z5637,Z2201,Z2201⟩,⟨Z3045,(R Z6502 u89 89),Z3045,Z3045⟩⟩,⟨⟨Z564,Z4733,(R (R (R Z7451 u34 34) u77 77) u98 98),Z564⟩,⟨(R u96 Z1607 96),Z5174,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2327,(R Z5751 u29 29),Z2327,Z2327⟩,⟨Z3258,Z6640,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z146,Z3506,Z6904,Z146⟩,⟨(R Z957 u17 17),Z4915,(R Z7825 u54 54),(R Z957 u17 17)⟩,⟨Z1924,Z5357,Z1924,Z1924⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u114 114),Z6066,(R (R u113 (R Z2521 u81 81) 113) u114 114),(R (R u113 (R Z2521 u81 81) 113) u114 114)⟩⟩,⟨⟨Z289,Z3764,Z7099,Z289⟩,⟨(R u32 Z1203 32),Z5000,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2064 112),(R Z5539 u29 29),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2869,(R (R Z6306 u77 77) u89 89),Z2869,Z2869⟩⟩,⟨⟨Z476,Z4200,(R (R Z7322 u34 34) u98 98),Z476⟩,⟨(R u96 Z1440 96),Z5094,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2227,(R Z5661 u29 29),Z2227,Z2227⟩,⟨Z3108,(R (R Z6539 u34 34) u98 98),Z3108,Z3108⟩⟩,⟨⟨Z617,Z4760,(R (R Z7596 u34 34) u98 98),Z617⟩,⟨(R u96 Z1645 96),Z5202,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2352 48),Z5792,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3321,Z6700,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z175,Z3560,(R Z6938 u77 77),Z175⟩,⟨(R Z988 u81 81),Z4933,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1973 u98 98),Z5378,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u52 Z2648 52),Z6136,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z326,Z3861,Z7137,Z326⟩,⟨(R u96 Z1245 96),Z5023,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2113,Z5573,Z2113,Z2113⟩,⟨Z2976,(R Z6344 u77 77),Z2976,Z2976⟩⟩,⟨⟨Z501,Z4436,(R (R Z7358 u34 34) u98 98),Z501⟩,⟨Z1519,Z5122,Z1519,Z1519⟩,⟨(R u48 Z2243 48),Z5706,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3155,(R (R Z6562 u34 34) u98 98),Z3155,Z3155⟩⟩,⟨⟨Z694,Z4787,(R (R (R (R Z7692 u34 34) u54 54) u89 89) u98 98),Z694⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5244,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2390 112),Z5827,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3352,Z6741,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3425,(R (R Z6808 u34 34) u98 98),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z749,Z4837,(R (R Z7737 u34 34) u98 98),Z749⟩,⟨(R u52 Z1826 52),Z5270,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u112 Z2436 112),Z5958,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u21 (R u1 Z211 1) 21),Z3668,(R (R Z7028 u54 54) u58 58),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u82 Z1134 82),Z4966,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z2013,Z5407,Z2013,Z2013⟩,⟨Z2796,(R (R Z6196 u34 34) u98 98),Z2796,Z2796⟩⟩,⟨⟨Z359,Z3884,(R Z7189 u77 77),Z359⟩,⟨Z1371,Z5049,Z1371,Z1371⟩,⟨Z2169,Z5615,Z2169,Z2169⟩,⟨Z3026,Z6442,Z3026,Z3026⟩⟩,⟨⟨Z542,Z4632,(R (R (R (R Z7434 u34 34) u77 77) u89 89) u98 98),Z542⟩,⟨(R u32 Z1579 32),Z5153,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2300,(R Z5738 u29 29),Z2300,Z2300⟩,⟨Z3222,(R Z6610 u54 54),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3454,(R Z6851 u54 54),(R u65 Z115 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4889,(R (R (R (R Z7760 u34 34) u54 54) u58 58) u98 98),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1899,(R Z5329 u29 29),Z1899,Z1899⟩,⟨(R u112 Z2481 112),Z6030,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z266,Z3713,Z7066,Z266⟩,⟨Z1184,Z4985,Z1184,Z1184⟩,⟨Z2029,(R Z5521 u29 29),Z2029,Z2029⟩,⟨Z2831,Z6266,Z2831,Z2831⟩⟩,⟨⟨Z404,(R Z4080 u29 29),Z7265,Z404⟩,⟨(R Z1409 u89 89),Z5069,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2205,Z5644,Z2205,Z2205⟩,⟨Z3049,(R Z6518 u89 89),Z3049,Z3049⟩⟩,⟨⟨Z590,(R Z4740 u29 29),(R (R (R Z7480 u54 54) u58 58) u77 77),Z590⟩,⟨(R u32 Z1630 32),Z5179,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2335,Z5762,Z2335,Z2335⟩,⟨Z3264,Z6646,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z155,Z3524,(R Z6912 u54 54),Z155⟩,⟨Z967,Z4921,Z967,Z967⟩,⟨(R Z1946 u34 34),Z5361,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u113 Z2615 113),Z6102,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z296 u66 66),Z3824,(R Z7121 u89 89),(R Z296 u66 66)⟩,⟨(R u32 Z1216 32),(R Z5004 u29 29),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2071 112),Z5543,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2890,(R Z6314 u77 77),Z2890,Z2890⟩⟩,⟨⟨(R Z480 u9 9),Z4228,(R Z7329 u58 58),(R Z480 u9 9)⟩,⟨(R u96 Z1450 96),Z5106,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2231,Z5678,Z2231,Z2231⟩,⟨Z3133,(R (R Z6543 u34 34) u98 98),Z3133,Z3133⟩⟩,⟨⟨(R Z640 u9 9),Z4767,Z7603,(R Z640 u9 9)⟩,⟨(R u96 Z1649 96),Z5223,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2362 48),Z5801,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3325,Z6714,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z185,Z3572,(R (R (R Z6982 u34 34) u89 89) u98 98),Z185⟩,⟨(R u82 Z1017 82),Z4938,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1977,Z5389,Z1977,Z1977⟩,⟨(R u113 Z2718 113),Z6142,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z332,Z3868,Z7145,Z332⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),Z5029,(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57)⟩,⟨Z2130,Z5580,Z2130,Z2130⟩,⟨Z2985,(R Z6408 u89 89),Z2985,Z2985⟩⟩,⟨⟨(R Z509 u66 66),Z4488,Z7362,(R Z509 u66 66)⟩,⟨(R u32 Z1533 32),Z5130,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2253 48),(R Z5713 u29 29),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3179 u54 54) u58 58),(R (R Z6568 u34 34) u98 98),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨Z715,Z4793,(R (R (R Z7696 u34 34) u89 89) u98 98),Z715⟩,⟨(R (R Z1786 u33 33) u51 51),Z5250,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2404 48),Z5839,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3378,Z6748,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u18 18) u34 34),Z3432,(R Z6830 u89 89),(R (R Z61 u18 18) u34 34)⟩,⟨Z770,(R Z4854 u29 29),(R (R Z7741 u34 34) u98 98),Z770⟩,⟨Z1853,Z5274,Z1853,Z1853⟩,⟨(R u48 Z2463 48),Z5978,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u65 Z227 65),Z3680,Z7044,(R u65 Z227 65)⟩,⟨(R Z1145 u85 85),Z4970,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2017,Z5422,Z2017,Z2017⟩,⟨(R (R Z2813 u51 51) u53 53),Z6230,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z374,Z3980,(R (R (R Z7238 u34 34) u89 89) u98 98),Z374⟩,⟨Z1377,Z5056,Z1377,Z1377⟩,⟨(R Z2183 u98 98),Z5620,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3032,(R (R (R Z6493 u34 34) u89 89) u98 98),Z3032,Z3032⟩⟩,⟨⟨Z550,Z4656,(R (R (R Z7439 u54 54) u77 77) u89 89),Z550⟩,⟨(R u96 Z1599 96),Z5163,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2308,(R Z5743 u29 29),Z2308,Z2308⟩,⟨Z3236,Z6616,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3462,Z6885,(R u65 Z125 65)⟩,⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4905,(R (R Z7764 u34 34) u98 98),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1911,Z5334,Z1911,Z1911⟩,⟨(R u112 Z2485 112),Z6038,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z270,Z3733,(R Z7073 u77 77),Z270⟩,⟨Z1194,(R Z4991 u29 29),Z1194,Z1194⟩,⟨(R u48 Z2038 48),Z5529,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2835,Z6280,Z2835,Z2835⟩⟩,⟨⟨(R u65 Z447 65),Z4124,Z7288,(R u65 Z447 65)⟩,⟨Z1413,Z5074,Z1413,Z1413⟩,⟨Z2210,Z5652,Z2210,Z2210⟩,⟨(R Z3075 u58 58),(R Z6527 u89 89),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z595,Z4745,(R (R (R Z7578 u34 34) u89 89) u98 98),Z595⟩,⟨(R u32 Z1636 32),Z5192,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2344 u77 77),Z5768,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6676 u54 54),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z160,Z3531,(R (R Z6922 u34 34) u98 98),Z160⟩,⟨Z971,Z4925,Z971,Z971⟩,⟨Z1954,(R Z5369 u29 29),Z1954,Z1954⟩,⟨(R u52 (R u50 Z2639 50) 52),Z6118,(R u52 (R u50 Z2639 50) 52),(R u52 (R u50 Z2639 50) 52)⟩⟩,⟨⟨Z308,Z3852,(R (R Z7128 u34 34) u98 98),Z308⟩,⟨(R u96 Z1229 96),(R Z5011 u29 29),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2079,Z5547,Z2079,Z2079⟩,⟨(R u113 Z2924 113),(R Z6321 u77 77),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z486,Z4276,(R Z7345 u89 89),Z486⟩,⟨(R u96 Z1457 96),Z5113,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2235,Z5685,Z2235,Z2235⟩,⟨Z3143,(R (R (R Z6551 u34 34) u54 54) u98 98),Z3143,Z3143⟩⟩,⟨⟨Z676,Z4772,(R Z7613 u54 54),Z676⟩,⟨(R u96 Z1653 96),Z5228,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2376 112),Z5815,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3330,Z6722,Z3330,Z3330⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3617,(R (R Z6992 u34 34) u98 98),(R Z189 u66 66)⟩,⟨(R u82 Z1029 82),Z4942,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1989,Z5394,Z1989,Z1989⟩,⟨Z2762,Z6156,Z2762,Z2762⟩⟩,⟨⟨Z340,Z3872,Z7156,Z340⟩,⟨Z1313,Z5034,Z1313,Z1313⟩,⟨Z2135,Z5588,Z2135,Z2135⟩,⟨(R Z2994 u114 114),(R (R Z6412 u34 34) u98 98),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z517,(R Z4536 u29 29),Z7368,Z517⟩,⟨(R u96 Z1547 96),(R Z5139 u29 29),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2261 48),(R Z5720 u29 29),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3189,Z6573,Z3189,Z3189⟩⟩,⟨⟨(R Z720 u77 77),Z4805,(R (R Z7702 u58 58) u89 89),(R Z720 u77 77)⟩,⟨Z1796,(R Z5258 u29 29),Z1796,Z1796⟩,⟨(R u48 Z2408 48),Z5846,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3388,(R Z6764 u77 77),Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3395,(R (R Z6782 u77 77) u89 89),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z736,Z4818,(R (R (R Z7724 u54 54) u58 58) u89 89),Z736⟩,⟨Z1808,(R Z5263 u29 29),Z1808,Z1808⟩,⟨(R u112 Z2429 112),Z5858,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R u1 Z195 1),Z3645,(R (R (R Z6998 u34 34) u58 58) u98 98),(R u1 Z195 1)⟩,⟨(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53),Z4947,(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53)⟩,⟨Z1999,Z5400,Z1999,Z1999⟩,⟨(R Z2781 u114 114),Z6168,(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z348,Z3877,(R Z7177 u89 89),Z348⟩,⟨(R u82 Z1350 82),Z5040,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R Z2158 u34 34),(R Z5600 u29 29),(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z3005,Z6418,Z3005,Z3005⟩⟩,⟨⟨Z530,Z4584,Z7375,Z530⟩,⟨(R u96 Z1558 96),(R Z5144 u29 29),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2279 112),(R Z5729 u29 29),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3201,Z6588,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3443,(R (R Z6841 u34 34) u98 98),(R u1 Z92 1)⟩,⟨Z775,Z4864,(R (R Z7747 u34 34) u98 98),Z775⟩,⟨(R Z1869 u116 116),Z5284,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u112 Z2474 112),(R (R Z5992 u34 34) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z258,Z3701,Z7055,Z258⟩,⟨(R u21 Z1161 21),Z4976,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2022,(R Z5459 u29 29),Z2022,Z2022⟩,⟨Z2821,(R Z6252 u89 89),Z2821,Z2821⟩⟩,⟨⟨Z382,Z4028,(R (R Z7250 u34 34) u98 98),Z382⟩,⟨Z1395,(R Z5062 u29 29),Z1395,Z1395⟩,⟨Z2193,Z5633,Z2193,Z2193⟩,⟨Z3042,(R Z6498 u89 89),Z3042,Z3042⟩⟩,⟨⟨Z561,Z4692,(R (R (R (R Z7448 u34 34) u54 54) u77 77) u98 98),Z561⟩,⟨(R u96 Z1604 96),Z5171,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2315,(R Z5748 u29 29),Z2315,Z2315⟩,⟨Z3252,Z6624,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3501,Z6897,(R u65 Z130 65)⟩,⟨Z936,Z4912,(R Z7771 u54 54),Z936⟩,⟨Z1920,(R Z5352 u29 29),Z1920,Z1920⟩,⟨(R u113 Z2515 113),(R (R Z6062 u34 34) u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z281,Z3761,(R Z7096 u89 89),Z281⟩,⟨Z1199,Z4996,Z1199,Z1199⟩,⟨(R u48 Z2050 48),(R Z5536 u29 29),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2840,Z6290,Z2840,Z2840⟩⟩,⟨⟨Z472,Z4184,(R (R Z7304 u58 58) u77 77),Z472⟩,⟨(R u32 Z1426 32),Z5082,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2223,(R Z5658 u29 29),Z2223,Z2223⟩,⟨(R Z3103 u116 116),(R (R Z6535 u34 34) u98 98),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z613,Z4756,(R (R Z7593 u34 34) u98 98),Z613⟩,⟨(R u32 Z1642 32),Z5198,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2349 48),Z5777,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3317,(R Z6692 u58 58),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z165,Z3555,(R (R Z6935 u77 77) u89 89),Z165⟩,⟨(R Z984 u81 81),Z4930,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1970,Z5375,Z1970,Z1970⟩,⟨(R u52 Z2645 52),(R (R Z6132 u34 34) u98 98),(R u52 Z2645 52),(R u52 Z2645 52)⟩⟩,⟨⟨Z321,Z3858,(R (R (R Z7134 u34 34) u58 58) u98 98),Z321⟩,⟨(R u96 Z1241 96),Z5018,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5562,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z2942 u89 89),(R (R Z6337 u58 58) u77 77),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z495,Z4400,(R (R Z7354 u34 34) u98 98),Z495⟩,⟨(R (R Z1516 u77 77) u85 85),Z5118,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨Z2240,Z5697,Z2240,Z2240⟩,⟨Z3152,(R (R (R Z6557 u34 34) u58 58) u98 98),Z3152,Z3152⟩⟩,⟨⟨Z681,Z4778,(R (R (R Z7688 u34 34) u89 89) u98 98),Z681⟩,⟨(R u96 Z1658 96),Z5237,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2387 112),Z5822,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3339,(R (R Z6738 u34 34) u98 98),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3417,(R (R Z6790 u58 58) u77 77),(R u65 Z28 65)⟩,⟨Z740,Z4825,(R (R Z7733 u34 34) u98 98),Z740⟩,⟨Z1815,(R Z5267 u29 29),Z1815,Z1815⟩,⟨(R u112 Z2433 112),(R Z5934 u54 54),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u1 Z205 1),Z3663,Z7018,(R u1 Z205 1)⟩,⟨(R u21 Z1103 21),Z4951,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2007,Z5404,Z2007,Z2007⟩,⟨(R Z2786 u114 114),(R Z6190 u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z352,Z3881,Z7181,Z352⟩,⟨Z1360,Z5044,Z1360,Z1360⟩,⟨Z2165,Z5611,Z2165,Z2165⟩,⟨(R (R Z3021 u51 51) u57 57),Z6434,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z536 u9 9),Z4616,(R Z7415 u77 77),(R Z536 u9 9)⟩,⟨Z1572,Z5149,Z1572,Z1572⟩,⟨(R u112 Z2286 112),(R Z5733 u29 29),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3208,Z6598,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3449,(R (R Z6846 u34 34) u98 98),(R u1 Z102 1)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4877,(R (R Z7752 u34 34) u98 98),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5293,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u112 Z2478 112),Z6014,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z263,Z3707,Z7060,Z263⟩,⟨Z1173,Z4982,Z1173,Z1173⟩,⟨Z2026,Z5488,Z2026,Z2026⟩,⟨Z2828,Z6260,Z2828,Z2828⟩⟩,⟨⟨Z392,Z4056,(R (R Z7255 u34 34) u98 98),Z392⟩,⟨Z1406,Z5066,Z1406,Z1406⟩,⟨Z2202,Z5638,Z2202,Z2202⟩,⟨Z3046,(R Z6504 u89 89),Z3046,Z3046⟩⟩,⟨⟨Z565,Z4734,(R (R (R Z7452 u34 34) u77 77) u98 98),Z565⟩,⟨(R u96 Z1608 96),Z5176,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2329,(R Z5752 u29 29),Z2329,Z2329⟩,⟨Z3260,(R Z6641 u58 58),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z152,Z3519,(R Z6906 u89 89),Z152⟩,⟨(R (R Z959 u17 17) u51 51),Z4916,(R (R Z7846 u54 54) u58 58),(R (R Z959 u17 17) u51 51)⟩,⟨Z1928,Z5358,Z1928,Z1928⟩,⟨(R u113 Z2612 113),(R Z6084 u54 54),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z293,Z3820,Z7103,Z293⟩,⟨(R u32 Z1206 32),Z5001,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2065 112),(R Z5540 u29 29),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2870,(R (R (R Z6310 u34 34) u77 77) u98 98),Z2870,Z2870⟩⟩,⟨⟨Z477,(R Z4212 u29 29),Z7323,Z477⟩,⟨(R u96 Z1444 96),Z5096,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2228,Z5666,Z2228,Z2228⟩,⟨(R (R (R Z3130 u29 29) u53 53) u57 57),(R (R Z6540 u34 34) u98 98),(R (R (R Z3130 u29 29) u53 53) u57 57),(R (R (R Z3130 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z622,Z4761,Z7597,Z622⟩,⟨(R u96 Z1646 96),Z5205,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2359 48),Z5794,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3322,(R Z6704 u58 58),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z176,Z3561,(R (R Z6943 u58 58) u77 77),Z176⟩,⟨Z989,Z4934,Z989,Z989⟩,⟨Z1974,Z5379,Z1974,Z1974⟩,⟨(R u113 Z2708 113),Z6137,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z328,Z3863,Z7138,Z328⟩,⟨(R u96 Z1247 96),Z5024,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2116,Z5574,Z2116,Z2116⟩,⟨Z2978,(R Z6346 u77 77),Z2978,Z2978⟩⟩,⟨⟨Z504,Z4464,(R (R (R Z7359 u34 34) u58 58) u98 98),Z504⟩,⟨(R u32 Z1530 32),Z5126,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2247 48),(R Z5710 u29 29),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3156,(R (R Z6563 u34 34) u98 98),Z3156,Z3156⟩⟩,⟨⟨Z695,(R Z4788 u29 29),(R (R (R Z7693 u34 34) u89 89) u98 98),Z695⟩,⟨Z1765,(R Z5247 u29 29),Z1765,Z1765⟩,⟨Z2401,Z5832,Z2401,Z2401⟩,⟨Z3357,Z6744,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3427,Z6809,(R u1 Z36 1)⟩,⟨Z767,Z4839,(R (R (R Z7738 u34 34) u58 58) u98 98),Z767⟩,⟨Z1827,Z5271,Z1827,Z1827⟩,⟨(R u112 Z2437 112),Z5962,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u1 Z212 1),Z3670,Z7037,(R u1 Z212 1)⟩,⟨(R u82 Z1138 82),Z4967,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2014,Z5413,Z2014,Z2014⟩,⟨Z2797,Z6198,Z2797,Z2797⟩⟩,⟨⟨Z360,Z3885,(R (R (R Z7192 u34 34) u77 77) u98 98),Z360⟩,⟨Z1374,Z5050,Z1374,Z1374⟩,⟨Z2172,Z5616,Z2172,Z2172⟩,⟨Z3029,Z6444,Z3029,Z3029⟩⟩,⟨⟨Z544,Z4640,(R (R Z7435 u77 77) u89 89),Z544⟩,⟨(R u32 Z1580 32),Z5155,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2302,(R Z5740 u29 29),Z2302,Z2302⟩,⟨Z3233,(R Z6612 u54 54),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3455,Z6852,(R u65 Z116 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4892,(R (R (R Z7761 u34 34) u54 54) u98 98),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1901,Z5330,Z1901,Z1901⟩,⟨(R u112 Z2482 112),Z6034,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z267,Z3715,(R Z7069 u77 77),Z267⟩,⟨Z1191,Z4986,Z1191,Z1191⟩,⟨Z2030,Z5524,Z2030,Z2030⟩,⟨Z2832,Z6268,Z2832,Z2832⟩⟩,⟨⟨Z405,Z4092,Z7270,Z405⟩,⟨(R Z1410 u89 89),Z5070,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2207,Z5646,Z2207,Z2207⟩,⟨Z3050,(R Z6520 u89 89),Z3050,Z3050⟩⟩,⟨⟨Z591,Z4741,(R (R Z7481 u54 54) u77 77),Z591⟩,⟨(R u32 Z1632 32),Z5181,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2338,Z5764,Z2338,Z2338⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6648,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z156,Z3525,Z6916,Z156⟩,⟨Z968,Z4922,Z968,Z968⟩,⟨(R Z1948 u54 54),(R Z5363 u29 29),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2616 113),Z6106,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z298 u66 66),Z3825,(R Z7124 u89 89),(R Z298 u66 66)⟩,⟨(R u32 Z1218 32),(R Z5005 u29 29),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2073 112),Z5544,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2891 u116 116),(R Z6316 u77 77),(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨(R Z481 u9 9),Z4232,Z7330,(R Z481 u9 9)⟩,⟨(R u96 Z1451 96),Z5107,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2232,Z5680,Z2232,Z2232⟩,⟨Z3138,(R (R Z6544 u34 34) u98 98),Z3138,Z3138⟩⟩,⟨⟨(R (R Z643 u9 9) u29 29),Z4768,Z7605,(R (R Z643 u9 9) u29 29)⟩,⟨(R u96 Z1650 96),(R Z5224 u29 29),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2363 48),Z5805,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3326,Z6715,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z186,Z3613,(R Z6985 u89 89),Z186⟩,⟨(R u82 Z1018 82),Z4939,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1978,Z5390,Z1978,Z1978⟩,⟨(R u113 Z2719 113),(R Z6150 u54 54),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z333,Z3869,(R Z7147 u54 54),Z333⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),Z5030,(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57)⟩,⟨Z2131,Z5581,Z2131,Z2131⟩,⟨Z2988,(R (R Z6409 u34 34) u98 98),Z2988,Z2988⟩⟩,⟨⟨(R Z510 u66 66),Z4492,Z7363,(R Z510 u66 66)⟩,⟨(R u32 Z1534 32),Z5132,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2254 48),(R Z5714 u29 29),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3181 u58 58),Z6569,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z716,Z4797,(R Z7697 u89 89),Z716⟩,⟨(R (R Z1788 u33 33) u51 51),Z5251,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u48 Z2405 48),Z5841,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3384,(R Z6753 u89 89),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨Z88,Z3433,(R Z6831 u89 89),Z88⟩,⟨(R Z771 u77 77),(R Z4858 u29 29),(R (R (R Z7743 u34 34) u54 54) u98 98),(R Z771 u77 77)⟩,⟨(R (R Z1865 u98 98) u116 116),Z5275,(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨(R u48 Z2469 48),(R Z5986 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨(R u65 Z233 65),Z3684,Z7045,(R u65 Z233 65)⟩,⟨Z1148,Z4971,Z1148,Z1148⟩,⟨Z2018,Z5423,Z2018,Z2018⟩,⟨Z2816,(R Z6236 u77 77),Z2816,Z2816⟩⟩,⟨⟨Z377,Z3984,(R Z7240 u89 89),Z377⟩,⟨Z1379,Z5057,Z1379,Z1379⟩,⟨(R Z2184 u98 98),Z5623,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3033,(R (R (R Z6494 u34 34) u89 89) u98 98),Z3033,Z3033⟩⟩,⟨⟨Z554,Z4668,(R (R Z7442 u77 77) u89 89),Z554⟩,⟨(R u96 Z1600 96),Z5164,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2311,(R Z5744 u29 29),Z2311,Z2311⟩,⟨Z3248,(R Z6617 u58 58),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3465,(R Z6890 u89 89),(R u65 Z126 65)⟩,⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4907,(R (R Z7765 u34 34) u98 98),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1912,Z5336,Z1912,Z1912⟩,⟨(R u112 Z2487 112),(R Z6042 u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z272,Z3756,(R Z7074 u77 77),Z272⟩,⟨(R Z1195 u85 85),Z4992,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2039 48),Z5531,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2836,(R Z6282 u58 58),Z2836,Z2836⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),(R Z4148 u29 29),(R Z7290 u58 58),(R (R Z455 u77 77) u89 89)⟩,⟨(R u32 Z1414 32),(R Z5077 u29 29),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2212,(R Z5653 u29 29),Z2212,Z2212⟩,⟨Z3081,(R Z6528 u89 89),Z3081,Z3081⟩⟩,⟨⟨Z599,Z4749,(R (R Z7588 u34 34) u98 98),Z599⟩,⟨(R u32 Z1637 32),Z5193,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R Z2345 u77 77),Z5770,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z6680 u54 54) u58 58),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z161,Z3533,Z6924,Z161⟩,⟨Z972,(R Z4926 u29 29),Z972,Z972⟩,⟨Z1958,(R Z5370 u29 29),Z1958,Z1958⟩,⟨(R u52 (R u50 Z2640 50) 52),Z6120,(R u52 (R u50 Z2640 50) 52),(R u52 (R u50 Z2640 50) 52)⟩⟩,⟨⟨Z309,Z3854,(R (R Z7129 u34 34) u98 98),Z309⟩,⟨(R u96 Z1232 96),Z5013,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2083,Z5548,Z2083,Z2083⟩,⟨(R u113 Z2927 113),(R Z6324 u77 77),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z488,Z4288,(R Z7349 u89 89),Z488⟩,⟨(R u96 Z1458 96),Z5114,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2236,Z5687,Z2236,Z2236⟩,⟨Z3144,(R (R (R Z6552 u34 34) u54 54) u98 98),Z3144,Z3144⟩⟩,⟨⟨Z677,(R Z4773 u29 29),Z7616,Z677⟩,⟨(R u96 Z1654 96),Z5229,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2377 112),Z5816,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3331,Z6732,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3618,(R (R Z6993 u34 34) u98 98),(R Z190 u66 66)⟩,⟨(R Z1040 u116 116),Z4943,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1990,Z5395,Z1990,Z1990⟩,⟨Z2774,(R Z6158 u58 58),Z2774,Z2774⟩⟩,⟨⟨Z341,Z3873,Z7157,Z341⟩,⟨(R Z1328 u18 18),Z5035,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2136,Z5589,Z2136,Z2136⟩,⟨(R Z2996 u114 114),Z6413,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z518,Z4556,Z7370,Z518⟩,⟨(R u96 Z1548 96),(R Z5140 u29 29),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2269 112),(R Z5724 u29 29),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3190,Z6576,Z3190,Z3190⟩⟩,⟨⟨(R Z721 u77 77),Z4812,(R Z7703 u89 89),(R Z721 u77 77)⟩,⟨Z1797,(R Z5259 u29 29),Z1797,Z1797⟩,⟨(R u48 Z2409 48),Z5847,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3390,Z6766,Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40130 ok40130)
