import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s33335 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 3342709) (lf 1155209) (lf 1155209)) (node (lf 131403384971431) (lf 7896134305132256542774) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912858300615) (lf 1157560360137310318) (lf 114912858300615) (lf 114912858300615)) (node (lf 13503521126143666798638) (lf 1107994367903711252) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 79724190736521) (lf 8855193843688383250456) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802505322663) (lf 8855419053356566134862) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771141) (lf 9002776794681489833992) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826975260727) (lf 134150754304026) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 990895282853224588) (lf 8855211866882985787432) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819226783) (lf 909815644810723340) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 7453250294686092181516) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 7453367404769078444074) (lf 3514795) (lf 3514795))) (node (node (lf 57727112224777) (lf 7896134299634698403884) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745221) (lf 1157552658589745188) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 107761669537806) (lf 16577798375) (lf 16577798375)) (node (lf 3522881) (lf 134153707094086) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13490069641) (lf 3441021) (lf 13490069641) (lf 13490069641)) (node (lf 7583703087) (lf 8855419042361449857082) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297862) (lf 7231763262812585050120) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372022478413690945710) (lf 1108016358136594452) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5704687637) (lf 6862900449926877265948) (lf 5704687637) (lf 5704687637)) (node (lf 16711622837) (lf 9298276037806919712880) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631495) (lf 111059801817096) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528306077785) (lf 7305793448880598712356) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 270361) (lf 7527172394363048755240) (lf 270361) (lf 270361)) (node (lf 1548449) (lf 882794047180668942) (lf 1548449) (lf 1548449)) (node (lf 6376054815) (lf 8560181039900245147660) (lf 6376054815) (lf 6376054815)) (node (lf 3522833) (lf 8781559999676346351658) (lf 3522833) (lf 3522833))) (node (node (lf 6789194545579406164104) (lf 7600878309163263246382) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128107668906181) (lf 1157555957258895398) (lf 128107668906181) (lf 128107668906181)) (node (lf 1621361844068098088) (lf 134149948997646) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3162443) (lf 134154512400466) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10537279629) (lf 6420178585559972954128) (lf 10537279629) (lf 10537279629)) (node (lf 12550856885) (lf 8855392028460266979400) (lf 12550856885) (lf 12550856885)) (node (lf 16174948557) (lf 9126969352) (lf 16174948557) (lf 16174948557)) (node (lf 2007157) (lf 9076545766473557393434) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028833030774792) (lf 8043618171436002656284) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107771) (lf 738678858701897736) (lf 8389107771) (lf 8389107771)) (node (lf 8120901705) (lf 7748272099076415275020) (lf 8120901705) (lf 8120901705)) (node (lf 8389566557) (lf 8781695104366632828964) (lf 8389566557) (lf 8389566557))) (node (node (lf 125905692598437) (lf 9298113868637915480104) (lf 125905692598437) (lf 125905692598437)) (node (lf 125907840344261) (lf 141298653020180) (lf 125907840344261) (lf 125907840344261)) (node (lf 761937) (lf 882783596853755918) (lf 761937) (lf 761937)) (node (lf 3260709) (lf 7748524331441874059332) (lf 3260709) (lf 3260709))) (node (node (lf 128654538801323) (lf 8043708253324154880046) (lf 128654538801323) (lf 128654538801323)) (node (lf 120410416455883) (lf 17248370730) (lf 120410416455883) (lf 120410416455883)) (node (lf 9150666052579047833768) (lf 945846087204503572) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3440993))) (node (node (node (lf 1216014783430770703) (lf 7822320286348798918672) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 134702859460773) (lf 8855392030659290234956) (lf 134702859460773) (lf 134702859460773)) (node (lf 14363033811) (lf 8560027915313891016712) (lf 14363033811) (lf 14363033811)) (node (lf 136905641074869) (lf 9002902905366661087258) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120409073885339) (lf 7527055295275178770462) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091037) (lf 10805641224) (lf 16980091037) (lf 16980091037)) (node (lf 121510733439179) (lf 6272586616372495335436) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056895) (lf 9002893904764476096550) (lf 1056895) (lf 1056895))) (node (node (lf 100617059377319) (lf 9150404810258172526636) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393167559) (lf 1157555956453589018) (lf 118211393167559) (lf 118211393167559)) (node (lf 1712289) (lf 90169483231246) (lf 1712289) (lf 1712289)) (node (lf 3326251) (lf 9076870048736472842308) (lf 3326251) (lf 3326251))) (node (node (lf 846773498580074636) (lf 9372062977818008420398) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849541) (lf 1157560357452955718) (lf 121509793849541) (lf 121509793849541)) (node (lf 7181279277) (lf 891806189405683732) (lf 7181279277) (lf 7181279277)) (lf 3244397)))) (node (node (node (node (lf 1613965) (lf 3375481) (lf 1613965) (lf 1613965)) (node (lf 105015105872015) (lf 9298239977124063477814) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912858267791) (lf 17248993398) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192090799) (lf 1071967769371164692) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 114910844559497) (lf 6641611576436974796824) (lf 114910844559497) (lf 114910844559497)) (node (lf 8120639543) (lf 9372081009808703979598) (lf 8120639543) (lf 8120639543)) (node (lf 1098999269854716114) (lf 7453367386077380771848) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 13798705064518622036022) (lf 7748380198661611896868) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 52231030431771) (lf 7895990182247599030312) (lf 52231030431771) (lf 52231030431771)) (node (lf 516157) (lf 1157555955514064908) (lf 516157) (lf 516157)) (node (lf 14832853149) (lf 9002776796880513089548) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 9002893906963499352106) (lf 3293449) (lf 3293449))) (node (node (lf 101716168335525) (lf 8855392013067104190508) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485877768) (lf 11007172644) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040911047) (lf 7748542316153569624078) (lf 16040911047) (lf 16040911047)) (node (lf 3227973) (lf 115462277578826) (lf 3227973) (lf 3227973)))) (node (node (node (lf 92919001391241) (lf 3383707) (lf 92919001391241) (lf 92919001391241)) (node (lf 7583703081) (lf 9372026955618059157562) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 693629111150739464) (lf 7583965263) (lf 7583965263)) (node (lf 7584210993) (lf 16509747220) (lf 7584210993) (lf 7584210993))) (node (node (lf 46732801187861) (lf 8043492070646436053020) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 141296371245064) (lf 1531963) (lf 1531963)) (node (lf 16577650899) (lf 9076743914961557405704) (lf 16577650899) (lf 16577650899)) (node (lf 113643749955257345633878072) (lf 9002893903664964468772) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1319065) (lf 8855337967672552390696) (lf 1319065) (lf 1319065)) (node (lf 2105529) (lf 1157536164438687758) (lf 2105529) (lf 2105529)) (node (lf 14967070935) (lf 8560235083095773691916) (lf 14967070935) (lf 14967070935)) (node (lf 3473689) (lf 8560235099588448108586) (lf 3473689) (lf 3473689))) (node (node (lf 1400875) (lf 8043618181331607306286) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 1157532867782803498) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136904835915945) (lf 765696601867108372) (lf 136904835915945) (lf 136904835915945)) (node (lf 3342667) (lf 135255500439656) (lf 3342667) (lf 3342667)))) (node (node (node (lf 112711552868493) (lf 8855193839290336739344) (lf 112711552868493) (lf 112711552868493)) (node (lf 1523894) (lf 8855401035659521736776) (lf 1523894) (lf 1523894)) (node (lf 16174948497) (lf 7305604282303086018568) (lf 16174948497) (lf 16174948497)) (node (lf 64329148440629) (lf 8560054946807259938842) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 972878685320454280) (lf 8855355975473992138780) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4094009373) (lf 747672313591545864) (lf 4094009373) (lf 4094009373)) (node (lf 14564384969) (lf 747674506507747340) (lf 14564384969) (lf 14564384969)) (node (lf 140754468896956) (lf 134151425392676) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 12148121765) (lf 9298239969427482083368) (lf 12148121765) (lf 12148121765)) (node (lf 15369576645) (lf 141302814277652) (lf 15369576645) (lf 15369576645)) (node (lf 1827033) (lf 1044913185855012878) (lf 1827033) (lf 1827033)) (node (lf 3211559) (lf 108864805060676) (lf 3211559) (lf 3211559))) (node (node (lf 3288703019) (lf 9371873826633658515502) (lf 3288703019) (lf 3288703019)) (node (lf 128656686547147) (lf 1157536168062566468) (lf 128656686547147) (lf 128656686547147)) (node (lf 876619) (lf 1107975676205760532) (lf 876619) (lf 876619)) (lf 3539297))) (node (node (node (lf 113260302041231) (lf 9298059812248247402512) (lf 113260302041231) (lf 113260302041231)) (node (lf 12416639143) (lf 9150666036628746534988) (lf 12416639143) (lf 12416639143)) (node (lf 64327135158341) (lf 6272640657369000624136) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982748852) (lf 8560235090792355086362) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 981886983952629915) (lf 9297942726354516951070) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228309023) (lf 141296639574028) (lf 4228309023) (lf 4228309023)) (node (lf 120410684874907) (lf 9002704739286475030540) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105599) (lf 9076689888258703278118) (lf 2105599) (lf 2105599))) (node (node (lf 100067236446375) (lf 7527172396562072010796) (lf 100067236446375) (lf 100067236446375)) (node (lf 117661570236615) (lf 17248239642) (lf 117661570236615) (lf 117661570236615)) (node (lf 1892581) (lf 7305676343195658960910) (lf 1892581) (lf 1892581)) (node (lf 3506485) (lf 8560199086184591867974) (lf 3506485) (lf 3506485))) (node (node (lf 61027123585067) (lf 7822320306140008218676) (lf 61027123585067) (lf 61027123585067)) (node (lf 990906280989769868) (lf 1157555959674814538) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 8389238829) (lf 1071950177184858132) (lf 8389238829) (lf 8389238829)) (lf 3244399)))) (node (node (node (node (lf 22541666230281) (lf 3473785) (lf 22541666230281) (lf 22541666230281)) (node (lf 8781505959783715651750) (lf 7527172404258653405242) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 113813078204559) (lf 7231754255613330292744) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203773485263) (lf 1071972167417741332) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 221205) (lf 7822320290746845429784) (lf 221205) (lf 221205)) (node (lf 8120639529) (lf 9298276022413756923988) (lf 8120639529) (lf 8120639529)) (node (lf 65427317907527) (lf 9002893888271801679880) (lf 65427317907527) (lf 65427317907527)) (node (lf 135805189939383) (lf 7305676355290286866468) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10671579279) (lf 7379508369780556333096) (lf 10671579279) (lf 10671579279)) (node (lf 96718788214909369626001440) (lf 88520215658510) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353229) (lf 7748515293456293724172) (lf 16980353229) (lf 16980353229)) (node (lf 3293453) (lf 7748524317148222898218) (lf 3293453) (lf 3293453))) (node (node (lf 128104984289447) (lf 9298122878036193493036) (lf 128104984289447) (lf 128104984289447)) (node (lf 128106595147973) (lf 882796797234806822) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 8560235084195285319694) (lf 15503777959) (lf 15503777959)) (node (lf 3162439) (lf 130855440597066) (lf 3162439) (lf 3162439)))) (node (node (node (lf 900812294652559497) (lf 6420151563962208682000) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879702673) (lf 9150503904843137646664) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 882780298318872584) (lf 7583965257) (lf 7583965257)) (node (lf 132507192074449) (lf 8560027925209495666714) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429905055) (lf 6420241642551826022428) (lf 14429905055) (lf 14429905055)) (node (lf 12685107355) (lf 141303619682337) (lf 12685107355) (lf 12685107355)) (node (lf 16577650887) (lf 9076870015751124008968) (lf 16577650887) (lf 16577650887)) (node (lf 136905775325369) (lf 108862657576996) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1315079681447624741) (lf 8855355982071061905448) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 9445588753034933305504) (lf 1157559254183215118) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038159) (lf 127552744914956) (lf 14967038159) (lf 14967038159)) (node (lf 3440925) (lf 9003056036550084984874) (lf 3440925) (lf 3440925))) (node (node (lf 10994736881380318609451) (lf 9150485876150976970798) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 8560262142083443753096) (lf 1157536166317735978) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 1044919782924828692) (lf 128108474212521) (lf 128108474212521)) (lf 3490133))) (node (node (node (lf 112711552966797) (lf 7600833256674315042832) (lf 112711552966797) (lf 112711552966797)) (node (lf 11363716799950966136852) (lf 9150666034429723279432) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 6107603027) (lf 9002704737087451774984) (lf 6107603027) (lf 6107603027)) (node (lf 68727329169461) (lf 93468823470106) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 50029859676187) (lf 9372026939125384740892) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685107373) (lf 891801246032773128) (lf 12685107373) (lf 12685107373)) (node (lf 16711885013) (lf 945832893064839180) (lf 16711885013) (lf 16711885013)) (node (lf 14093889002893308969054) (lf 7748398214159633039398) (lf 14093889002893308969054) (lf 14093889002893308969054))) (node (node (lf 1026919682631073957) (lf 9372080988917983051816) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 15369674949) (lf 1318932) (lf 15369674949) (lf 15369674949)) (node (lf 1810649) (lf 7231817309306648477710) (lf 1810649) (lf 1810649)) (node (lf 3424553) (lf 9076707919149887209540) (lf 3424553) (lf 3424553))) (node (node (lf 3020201997) (lf 9150548926545760272430) (lf 3020201997) (lf 3020201997)) (node (lf 5436448843) (lf 1157559257807093828) (lf 5436448843) (lf 5436448843)) (node (lf 7181262891) (lf 891803990382395412) (lf 7181262891) (lf 7181262891)) (lf 3260771))) (node (node (node (lf 113261375897743) (lf 9298077826646756917264) (lf 113261375897743) (lf 113261375897743)) (node (lf 135802102669479) (lf 9372062994310682837068) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 9076545756577952743432) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 115459056353306) (lf 2023543) (lf 2023543))) (node (node (lf 33537051025421) (lf 9371783745845017919518) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523341855) (lf 747686058225090572) (lf 8523341855) (lf 8523341855)) (node (lf 999920078253801626) (lf 90169349013516) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3187075) (lf 9002956955159259398182) (lf 3187075) (lf 3187075))) (node (node (lf 126456052433063) (lf 9371846803936382615596) (lf 126456052433063) (lf 126456052433063)) (node (lf 1646665) (lf 882795697723179044) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 8781415869095107444750) (lf 16443580645) (lf 16443580645)) (node (lf 3473723) (lf 111063962566726) (lf 3473723) (lf 3473723))) (node (node (lf 91277957943850287122137102) (lf 9372026952319524274228) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028331806795) (lf 1157552661676752978) (lf 61028331806795) (lf 61028331806795)) (node (lf 1639378441197944876) (lf 945863679390810132) (lf 1639378441197944876) (lf 1639378441197944876)) (lf 3441009)))) (node (node (node (node (lf 1188989886728896521) (lf 3219847) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 8781505959233624260750) (lf 8043708259921224646714) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131406606491847) (lf 76974940848136) (lf 131406606491847) (lf 131406606491847)) (node (lf 9372026984762366017710) (lf 1099005860212703252) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1946361877) (lf 9372026936926361485336) (lf 1946361877) (lf 1946361877)) (node (lf 12416639129) (lf 9372026971011221946454) (lf 12416639129) (lf 12416639129)) (node (lf 14564384979) (lf 8781541966586139164680) (lf 14564384979) (lf 14564384979)) (node (lf 1117028512710705334) (lf 8781415881189735350308) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 8191210140627843104910) (lf 9150404808059149271080) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564833) (lf 1157515273717448718) (lf 1564833) (lf 1564833)) (node (lf 8523604059) (lf 9076680866765797359628) (lf 8523604059) (lf 8523604059)) (node (lf 3408145) (lf 9076689890457726533674) (lf 3408145) (lf 3408145))) (node (node (lf 128104984289445) (lf 9298276000423524368428) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668906183) (lf 909818394999078950) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642281) (lf 8781695092272004923406) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342663) (lf 9076843034835289964626) (lf 3342663) (lf 3342663)))) (node (node (node (lf 42334217707533) (lf 7379400270195359711248) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174686381) (lf 8855365006862502707272) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 1044909887320129544) (lf 14027448521) (lf 14027448521)) (node (lf 1153054011328954544) (lf 6272640667264605274138) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 14362787992) (lf 7379481341585722294300) (lf 14362787992) (lf 14362787992)) (node (lf 105015911211163) (lf 1157502079175065608) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973401625) (lf 639588114242846732) (lf 5973401625) (lf 5973401625)) (node (lf 9445854497302812229816) (lf 8560235096289913225252) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 160532187676709) (lf 8043708250025619996712) (lf 160532187676709) (lf 160532187676709)) (node (lf 178125984563269) (lf 90170758299668) (lf 178125984563269) (lf 178125984563269)) (node (lf 14966972575) (lf 134149814779916) (lf 14966972575) (lf 14966972575)) (node (lf 3440927) (lf 9076870034442821681194) (lf 3440927) (lf 3440927))) (node (node (lf 102816082665643) (lf 9298077843139431333934) (lf 102816082665643) (lf 102816082665643)) (node (lf 1486237360290627659) (lf 1157555957527330858) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9150666052579048063176) (lf 747687700647411732) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359067))) (node (node (node (lf 43432789811215) (lf 9150368766067990708240) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685058213) (lf 9372062992111659581512) (lf 12685058213) (lf 12685058213)) (node (lf 7718264915) (lf 6272631650169745866760) (lf 7718264915) (lf 7718264915)) (node (lf 13724936101522781667380) (lf 9076680874462378754074) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 3959676955) (lf 9150341752166807830558) (lf 3959676955) (lf 3959676955)) (node (lf 12685058205) (lf 1157552656710696968) (lf 12685058205) (lf 12685058205)) (node (lf 9150562459341049888920) (lf 1107962482066096140) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1153061708850118846) (lf 7305793449980110340134) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1324087980348211239) (lf 9150368781461153497132) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1468220762757857351) (lf 882794047985975322) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777873) (lf 6272631653468280750094) (lf 1777873) (lf 1777873)) (node (lf 3162411) (lf 9002956971651933814852) (lf 3162411) (lf 3162411))) (node (node (lf 95119232770189) (lf 9150666020136072118318) (lf 95119232770189) (lf 95119232770189)) (node (lf 5167996941) (lf 1157536168196784198) (lf 5167996941) (lf 5167996941)) (node (lf 130857655943338) (lf 1098969576328445972) (lf 130857655943338) (lf 130857655943338)) (lf 3211625))) (node (node (node (lf 26939175854089) (lf 7379400274593406222360) (lf 26939175854089) (lf 26939175854089)) (node (lf 1499303) (lf 8855401038958056620110) (lf 1499303) (lf 1499303)) (node (lf 134704738771155) (lf 7453250292487068925960) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511255) (lf 9003083049351756234778) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 121506572230797) (lf 9371927861033094037534) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325179) (lf 882794047046451212) (lf 17114325179) (lf 17114325179)) (node (lf 6241820749) (lf 9076545758776975998988) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 130853024677926) (lf 3350935) (lf 3350935))) (node (node (lf 57727112241189) (lf 8855355984270085161004) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 909817295487451172) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 8560172033800502018062) (lf 16443547813) (lf 16443547813)) (node (lf 3408193) (lf 8781695123058330501190) (lf 3408193) (lf 3408193))) (node (node (lf 97318524477583) (lf 9150485880549023481910) (lf 97318524477583) (lf 97318524477583)) (node (lf 61029271330891) (lf 1157559260223012968) (lf 61029271330891) (lf 61029271330891)) (node (lf 69826572574767) (lf 13153894420) (lf 69826572574767) (lf 69826572574767)) (lf 3539313))))) (node (node (node (node (node (lf 1351817) (lf 3211639) (lf 1351817) (lf 1351817)) (node (lf 105015105904783) (lf 8855419040162426601526) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967755) (lf 17248927854) (lf 131405666967755) (lf 131405666967755)) (node (lf 13503584176538449985582) (lf 13288128532) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 114908697059469) (lf 6420241640352802766872) (lf 114908697059469) (lf 114908697059469)) (node (lf 16577388711) (lf 9150666037728258162766) (lf 16577388711) (lf 16577388711)) (node (lf 134705007206597) (lf 9076563770976462258184) (lf 134705007206597) (lf 134705007206597)) (node (lf 65428660084791) (lf 135250265948186) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1302559) (lf 7379481348182792060968) (lf 1302559) (lf 1302559)) (node (lf 17114325167) (lf 945844441829752844) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 7748398199865981878284) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 7748515309948968140842) (lf 3547567) (lf 3547567))) (node (node (lf 89464347826477860678582280) (lf 8855364991469339918380) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 57729259970569) (lf 1157555957124677668) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257863) (lf 7748524301755060109326) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 135253218738246) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11342651529) (lf 3473789) (lf 11342651529) (lf 11342651529)) (node (lf 3288703017) (lf 9150566947541339553850) (lf 3288703017) (lf 3288703017)) (node (lf 8191291231262545068174) (lf 7748272096877392019464) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 15972810772) (lf 1974385) (lf 1974385))) (node (node (lf 29139004497941) (lf 7379409283991684235292) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416524441) (lf 9372063014101892137072) (lf 12416524441) (lf 12416524441)) (node (lf 14967038163) (lf 8560235080896750436360) (lf 14967038163) (lf 14967038163)) (node (lf 66528306077753) (lf 7748515306650433257508) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 270353) (lf 7600959370658021179432) (lf 270353) (lf 270353)) (node (lf 2105533) (lf 1157532865903755278) (lf 2105533) (lf 2105533)) (node (lf 8523604047) (lf 108861046964236) (lf 8523604047) (lf 8523604047)) (node (lf 3391763) (lf 9002920928561263624234) (lf 3391763) (lf 3391763))) (node (node (lf 8560118009301034123428) (lf 7896026214343152943150) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595131529) (lf 1157560355305472038) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621357445551554600) (lf 135249460641806) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3195211) (lf 135254024044626) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11611021453) (lf 7379409277394614468624) (lf 11611021453) (lf 11611021453)) (node (lf 12483739828) (lf 9150539933640156676168) (lf 12483739828) (lf 12483739828)) (node (lf 14027432081) (lf 6125012661583527231496) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867123) (lf 91269800181786) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 84628054252200188107194376) (lf 9371783744745506291740) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4094074925) (lf 1157515273314795528) (lf 4094074925) (lf 4094074925)) (node (lf 5973286937) (lf 78074720927756) (lf 5973286937) (lf 5973286937)) (node (lf 8389566525) (lf 127554355527716) (lf 8389566525) (lf 8389566525))) (node (node (lf 12148088997) (lf 8855401018067335692328) (lf 12148088997) (lf 12148088997)) (node (lf 13758963909) (lf 141300532297748) (lf 13758963909) (lf 13758963909)) (node (lf 729169) (lf 891790796242714638) (lf 729169) (lf 729169)) (node (lf 3309861) (lf 8560181070686570725444) (lf 3309861) (lf 3309861))) (node (node (lf 128655344107691) (lf 8855364992568851546158) (lf 128655344107691) (lf 128655344107691)) (node (lf 129207314784459) (lf 891820489163980868) (lf 129207314784459) (lf 129207314784459)) (node (lf 9150666052578913616040) (lf 1044925280483049492) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3473761))) (node (node (node (lf 113811198713999) (lf 7896107262643771342864) (lf 113811198713999) (lf 113811198713999)) (node (lf 1098981675520925860) (lf 9371900864724097204300) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14631469267) (lf 9002749773083725561864) (lf 14631469267) (lf 14631469267)) (node (lf 139104664330421) (lf 9076689881661633511450) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 120409073901723) (lf 7600842271570151194654) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341807) (lf 17248092168) (lf 4228341807) (lf 4228341807)) (node (lf 121510733439131) (lf 7748326142271943819276) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056893) (lf 9076680881059448520742) (lf 1056893) (lf 1056893))) (node (node (lf 127005338443943) (lf 9371765739143089799212) (lf 127005338443943) (lf 127005338443943)) (node (lf 127007486189767) (lf 10335035418) (lf 127007486189767) (lf 127007486189767)) (node (lf 9445732885817342951584) (lf 7231871352502177021966) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3457327) (lf 130855037943876) (lf 3457327) (lf 3457327))) (node (node (lf 1433647) (lf 9372080992216517935150) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 17248600134) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389533773) (lf 909820588183601172) (lf 8389533773) (lf 8389533773)) (lf 3309933)))) (node (node (node (node (lf 1613989) (lf 3408249) (lf 1613989) (lf 1613989)) (node (lf 131403384938639) (lf 9372026953419035902006) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967695) (lf 630578715964833800) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203907735759) (lf 1098989367538040852) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7674638256168252850316) (lf 7379508360984463310872) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825639449) (lf 9150666041026793046100) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269854716100) (lf 7748515291257270468616) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204444672183) (lf 9076545771971115532324) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10551816850933027127310) (lf 8855220874082240544808) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 516153) (lf 1098966829160628236) (lf 516153) (lf 516153)) (node (lf 14832804045) (lf 93467883945996) (lf 14832804045) (lf 14832804045)) (node (lf 3326217) (lf 9076680883258471776298) (lf 3326217) (lf 3326217))) (node (node (lf 92919941079177) (lf 9298113870836938735660) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485861384) (lf 17248321572) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911015) (lf 8560199055398266290190) (lf 16040911015) (lf 16040911015)) (node (lf 3260741) (lf 8781695125257353756746) (lf 3260741) (lf 3260741)))) (node (node (node (lf 110511187435657) (lf 3473791) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703057) (lf 9372062984415078187066) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 738665108095533064) (lf 5436465169) (lf 5436465169)) (node (lf 7584161873) (lf 6125057707475405668378) (lf 7584161873) (lf 7584161873))) (node (node (lf 12282224793) (lf 9371657643955939688476) (lf 12282224793) (lf 12282224793)) (node (lf 33539064422427) (lf 141298653020193) (lf 33539064422427) (lf 33539064422427)) (node (lf 135804653068487) (lf 115457848393736) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775554793) (lf 107763145932836) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1319057) (lf 9150485872852442087464) (lf 1319057) (lf 1319057)) (node (lf 1450145) (lf 945844441963970574) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 8781596011980690964492) (lf 14967070927) (lf 14967070927)) (node (lf 3490073) (lf 9076743933653255077930) (lf 3490073) (lf 3490073))) (node (node (lf 32438747504683) (lf 8855274920576303972398) (lf 32438747504683) (lf 32438747504683)) (node (lf 8560226109437932765320) (lf 891806195512819754) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108608430249) (lf 882790193923571732) (lf 128108608430249) (lf 128108608430249)) (node (lf 3293523) (lf 134156391448686) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11611119757) (lf 9150341744470226436112) (lf 11611119757) (lf 11611119757)) (node (lf 1482805) (lf 9150548940839411433544) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 7748326140072920563720) (lf 1728595) (lf 1728595)) (node (lf 68727597867093) (lf 8781415875692177211418) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269787) (lf 9371864809538799108124) (lf 1269787) (lf 1269787)) (node (lf 8389107757) (lf 1157516372826439688) (lf 8389107757) (lf 8389107757)) (node (lf 16711885015) (lf 765688905285664780) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609204125884) (lf 135250937036836) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 125906229502117) (lf 9372026945722454507560) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 141303216979988) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827025) (lf 1071934784021889038) (lf 1827025) (lf 1827025)) (node (lf 3227943) (lf 7748542345840383574084) (lf 3227943) (lf 3227943))) (node (node (lf 24741897609229) (lf 8855392014166615818286) (lf 24741897609229) (lf 24741897609229)) (node (lf 128657491853515) (lf 1157540566109143108) (lf 128657491853515) (lf 128657491853515)) (node (lf 876587) (lf 11006148628) (lf 876587) (lf 876587)) (lf 3162467))) (node (node (node (lf 113261375783055) (lf 9371846788543219826704) (lf 113261375783055) (lf 113261375783055)) (node (lf 1515703) (lf 9298239989218691383372) (lf 1515703) (lf 1515703)) (node (lf 46734814781461) (lf 7231871349203642138632) (lf 46734814781461) (lf 46734814781461)) (node (lf 1135043461982617780) (lf 8781596019677272358938) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 119859250954395) (lf 9371729702649489375262) (lf 119859250954395) (lf 119859250954395)) (node (lf 8523341879) (lf 725164211797442572) (lf 8523341879) (lf 8523341879)) (node (lf 999920078253867210) (lf 84671790792716) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2105597) (lf 108862791794726) (lf 2105597) (lf 2105597))) (node (node (lf 1035927981531660455) (lf 7896107278036934131756) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 126457663258823) (lf 747687708901818404) (lf 126457663258823) (lf 126457663258823)) (node (lf 1925349) (lf 7453250295785603809294) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 8781560015069509140550) (lf 3359031) (lf 3359031))) (node (node (lf 61026049810447) (lf 8855355988668131672116) (lf 61026049810447) (lf 61026049810447)) (node (lf 990906280989720716) (lf 1157559258209747018) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1639378441600843852) (lf 1107978974740693012) (lf 1639378441600843852) (lf 1639378441600843852)) (lf 3285391)))) (node (node (node (node (lf 40133852274697) (lf 3506553) (lf 40133852274697) (lf 40133852274697)) (node (lf 8781442908838841073806) (lf 7896107285733515526202) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131406606491851) (lf 7748263089678137262088) (lf 131406606491851) (lf 131406606491851)) (node (lf 131407411798191) (lf 1108000964973576212) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 679957) (lf 8043681219631762702360) (lf 679957) (lf 679957)) (node (lf 8120639513) (lf 9372081013107238862932) (lf 8120639513) (lf 8120639513)) (node (lf 12618104422856315822162) (lf 9076680864566774104072) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1144050661371723990) (lf 7453250307880231714852) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 122606218076303) (lf 7379517376979811090472) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564861) (lf 141296773791758) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 8560172032700990390284) (lf 14832738461) (lf 14832738461)) (node (lf 3326221) (lf 8560181056392919564330) (lf 3326221) (lf 3326221))) (node (node (lf 101716168335497) (lf 9150666019036560490540) (lf 101716168335497) (lf 101716168335497)) (node (lf 110514274869385) (lf 1157532867514368038) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 8781596013080202592270) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211591) (lf 134153975529546) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1155085) (lf 7379382255796850196496) (lf 1155085) (lf 1155085)) (node (lf 16174686383) (lf 9298077857433082495048) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 891787497707831304) (lf 5436416017) (lf 5436416017)) (node (lf 132507192074417) (lf 8781388854094412939290) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12215107736) (lf 7527046286976412385308) (lf 12215107736) (lf 12215107736)) (node (lf 103916399583387) (lf 2105377) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076798002144061571270) (lf 130851011411976) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641238745) (lf 7748542328248197529636) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1315079681447624741) (lf 9298077839840896450600) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1613893) (lf 10805690382) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 9003083041655174840332) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 9076843012845057409066) (lf 3490077) (lf 3490077))) (node (node (lf 1342130966160048171) (lf 9371846805035894243374) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1663051) (lf 945849391041364010) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 1071941381091704852) (lf 136905372803273) (lf 136905372803273)) (lf 3539285))) (node (node (node (lf 918828892453732493) (lf 8855211853688846254096) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 93091568025198314593222676) (lf 9298239987019668127816) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7718215763) (lf 9076491713382424199176) (lf 7718215763) (lf 7718215763)) (node (lf 13724936103172250681428) (lf 7748515301152875118618) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 3959660571) (lf 9372080982320913285148) (lf 3959660571) (lf 3959660571)) (node (lf 12685107357) (lf 1157533965012746248) (lf 12685107357) (lf 12685107357)) (node (lf 14564368537) (lf 1044912086343385100) (lf 14564368537) (lf 14564368537)) (node (lf 14093889002893308837950) (lf 8781415882289246978086) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1368103) (lf 7600842279266732589100) (lf 1368103) (lf 1368103)) (node (lf 1026937276964864197) (lf 2105364) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1810641) (lf 8559982882616152113166) (lf 1810641) (lf 1810641)) (node (lf 3457321) (lf 111063828348996) (lf 3457321) (lf 3457321))) (node (node (lf 97318390292645) (lf 9298122879135705120814) (lf 97318390292645) (lf 97318390292645)) (node (lf 5167996997) (lf 1157560357318737988) (lf 5167996997) (lf 5167996997)) (node (lf 16040943819) (lf 945847186716147732) (lf 16040943819) (lf 16040943819)) (lf 3309923))) (node (node (node (lf 1187857) (lf 9371864802941729341456) (lf 1187857) (lf 1187857)) (node (lf 12819292327) (lf 9372081008709192351820) (lf 12819292327) (lf 12819292327)) (node (lf 102762974726248130400632852) (lf 91268592222216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69827109511283) (lf 8781695098869074690074) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 85837127663781805736280084) (lf 9150485867354883948574) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819325111) (lf 1157516373094875148) (lf 12819325111) (lf 12819325111)) (node (lf 990912328639266970) (lf 7231871351402665394188) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3219847) (lf 9076743931454231822374) (lf 3219847) (lf 3219847))) (node (node (lf 1384489) (lf 7600977387255553949740) (lf 1384489) (lf 1384489)) (node (lf 44535120453701) (lf 1157532867380150308) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 93468018163726) (lf 15638241477) (lf 15638241477)) (node (lf 3506491) (lf 8560235114981610897478) (lf 3506491) (lf 3506491))) (node (node (lf 97318524510375) (lf 9372080995515052818484) (lf 97318524510375) (lf 97318524510375)) (node (lf 52232104534087) (lf 1157555960211685458) (lf 52232104534087) (lf 52232104534087)) (node (lf 1957999) (lf 1044942872669356052) (lf 1957999) (lf 1957999)) (lf 3457393)))) (node (node (node (node (lf 1188989886728962057) (lf 3375485) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3288719405) (lf 8855364999165921312826) (lf 3288719405) (lf 3288719405)) (node (lf 122609439662223) (lf 639585915219591176) (lf 122609439662223) (lf 122609439662223)) (node (lf 8855513644349823500462) (lf 1108013059601661972) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5704458261) (lf 9372080980121890029592) (lf 5704458261) (lf 5704458261)) (node (lf 16711622839) (lf 9372081014206750490710) (lf 16711622839) (lf 16711622839)) (node (lf 135804250415303) (lf 9002902895471056437256) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050110474928310) (lf 9002776810074652622884) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1318945) (lf 7379535391378320605224) (lf 1318945) (lf 1318945)) (node (lf 2105535) (lf 1157516373229092878) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 107761535320076) (lf 6376087583) (lf 6376087583)) (node (lf 3440913) (lf 108863060230186) (lf 3440913) (lf 3440913))) (node (node (lf 128105521160357) (lf 9372080991117006307372) (lf 128105521160357) (lf 128105521160357)) (node (lf 119310502125705) (lf 945847192018108454) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129453998121) (lf 127552879132686) (lf 62129453998121) (lf 62129453998121)) (node (lf 3457353) (lf 127557442535506) (lf 3457353) (lf 3457353)))) (node (node (node (lf 42334217805837) (lf 7600761199080276983824) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879653521) (lf 9150512912042392404040) (lf 11879653521) (lf 11879653521)) (node (lf 16174948559) (lf 1071931485487005704) (lf 16174948559) (lf 16174948559)) (node (lf 7986913395) (lf 7231871359099246788634) (lf 7986913395) (lf 7986913395))) (node (node (lf 14362787998) (lf 7527055294175667142684) (lf 14362787998) (lf 14362787998)) (node (lf 12550758555) (lf 88519813005320) (lf 12550758555) (lf 12550758555)) (node (lf 5973385289) (lf 6051171644292049518604) (lf 5973385289) (lf 5973385289)) (node (lf 9445854497302006923448) (lf 8781596025174830497828) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1315079681447624741) (lf 8855364989270316662824) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 178126521434181) (lf 141298250317844) (lf 178126521434181) (lf 178126521434181)) (node (lf 17114587295) (lf 135249326424076) (lf 17114587295) (lf 17114587295)) (node (lf 3178789) (lf 130853293113386) (lf 3178789) (lf 3178789))) (node (node (lf 129204361732267) (lf 9371864819434403758126) (lf 129204361732267) (lf 129204361732267)) (node (lf 1486246156383649867) (lf 1157559256062263338) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 9150666052579048063144) (lf 882795691481792532) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3318163))) (node (node (node (lf 43433863553039) (lf 9371729694952907980816) (lf 43433863553039) (lf 43433863553039)) (node (lf 16443220149) (lf 9372081006510169096264) (lf 16443220149) (lf 16443220149)) (node (lf 12470512453668972429395) (lf 7231862342004387381256) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 139104933028053) (lf 107762474844186) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6107160603) (lf 7527046288075924013086) (lf 6107160603) (lf 6107160603)) (node (lf 16980091061) (lf 1157555955245629448) (lf 16980091061) (lf 16980091061)) (node (lf 1794139) (lf 9395404812) (lf 1794139) (lf 1794139)) (node (lf 1153061708849987774) (lf 7748515307749944885286) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 161631296618535) (lf 9297942734051098345516) (lf 161631296618535) (lf 161631296618535)) (node (lf 179225630408775) (lf 945844442769276954) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105561) (lf 7231862345302922264590) (lf 2105561) (lf 2105561)) (node (lf 3195179) (lf 115461874925636) (lf 3195179) (lf 3195179))) (node (node (lf 6936768500368374268044) (lf 9298239972726016966702) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5167947789) (lf 1157552660871446598) (lf 5167947789) (lf 5167947789)) (node (lf 8389533803) (lf 1107976775717404692) (lf 8389533803) (lf 8389533803)) (lf 3309929))) (node (node (node (lf 82209907429036952849072140) (lf 7379409281792660979736) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16577388711) (lf 9150548944137946316878) (lf 16577388711) (lf 16577388711)) (node (lf 121510330785989) (lf 7748398197666958622728) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511223) (lf 9076870025646728658970) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 846764701413228684) (lf 9372026940224896368670) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12819292335) (lf 1157532865769537548) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 91268860657676) (lf 8389369941) (lf 8389369941)) (node (lf 3416479) (lf 134151559610406) (lf 3416479) (lf 3416479))) (node (node (lf 57727112241161) (lf 9150503889449974857772) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874311) (lf 1157536165915082788) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 8781532962685419290638) (lf 15369543845) (lf 15369543845)) (node (lf 3440961) (lf 127556637229126) (lf 3440961) (lf 3440961))) (node (node (lf 131403519221903) (lf 9298059833138968330294) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028197556239) (lf 1157560359734657128) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129856700463) (lf 945864778902454292) (lf 62129856700463) (lf 62129856700463)) (lf 3178869))))) (node (node (node (node (node (lf 1613961) (lf 3252619) (lf 1613961) (lf 1613961)) (node (lf 131404458746027) (lf 9150566945342316298294) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912858300559) (lf 1157560360539963508) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203907735787) (lf 945866977925742612) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 97316511015049) (lf 7527046284777389129752) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825655861) (lf 9298239990318203011150) (lf 3825655861) (lf 3825655861)) (node (lf 9003002018649834406084) (lf 93467615510536) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826975031351) (lf 7231871364596804927524) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 34636696870927) (lf 7600842277067709333544) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325151) (lf 1157540562351046668) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 8560054939110678544396) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 8560172049193664806954) (lf 3178761) (lf 3178761))) (node (node (lf 89464347826477860678565896) (lf 9298086849239174463532) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 57729796874249) (lf 1157559255659610148) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257831) (lf 8560181040999756775438) (lf 15638257831) (lf 15638257831)) (node (lf 3178821) (lf 9002956974950468698186) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13490135177) (lf 3506557) (lf 13490135177) (lf 13490135177)) (node (lf 3288702993) (lf 9298140900131284402234) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297806) (lf 8559928836122088685576) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211049) (lf 1108019656671526932) (lf 7584211049) (lf 7584211049))) (node (node (lf 46731190542357) (lf 7526983236581629083676) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622825) (lf 9372081028500401651824) (lf 16711622825) (lf 16711622825)) (node (lf 135804116164807) (lf 8781596009781667708936) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950812216) (lf 8560172045895129923620) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1319071) (lf 7822320299542938452008) (lf 1319071) (lf 1319071)) (node (lf 1515697) (lf 1157533965415399438) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 7748542315054057996300) (lf 6375989279) (lf 6375989279)) (node (lf 3408153) (lf 9076707904856236048426) (lf 3408153) (lf 3408153))) (node (node (lf 8560118009301034123400) (lf 8855256906177794457646) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035209) (lf 11141128230) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621361843598065704) (lf 738675003700232212) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3244363) (lf 130857453863016) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13758505101) (lf 8855148803294062952464) (lf 13758505101) (lf 13758505101)) (node (lf 1491124) (lf 9298113886230101524552) (lf 1491124) (lf 1491124)) (node (lf 16174948553) (lf 6272586614173472079880) (lf 16174948553) (lf 16174948553)) (node (lf 66528306159701) (lf 7231889373497756303386) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12416393353) (lf 7822320292945868685340) (lf 12416393353) (lf 12416393353)) (node (lf 4094074909) (lf 747672307484598280) (lf 4094074909) (lf 4094074909)) (node (lf 8120901657) (lf 693631310173995020) (lf 8120901657) (lf 8120901657)) (node (lf 14020102025498824769596) (lf 9076870031144286797860) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 125906229469349) (lf 9150548923247225389096) (lf 125906229469349) (lf 125906229469349)) (node (lf 125908377215173) (lf 115459526115348) (lf 125908377215173) (lf 125908377215173)) (node (lf 106390194915959185433296928) (lf 909805195020632078) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3326245) (lf 8781541999571487998020) (lf 3326245) (lf 3326245))) (node (node (lf 128655344124075) (lf 9150512897748741242926) (lf 128655344124075) (lf 128655344124075)) (node (lf 1053962173398221003) (lf 1157533969039278148) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1925227) (lf 1071946878649925652) (lf 1925227) (lf 1925227)) (lf 3490145))) (node (node (node (lf 113811198828687) (lf 8043681215233716191248) (lf 113811198828687) (lf 113811198828687)) (node (lf 1499191) (lf 8855401037858544992332) (lf 1499191) (lf 1499191)) (node (lf 14631485651) (lf 9076536749378697986056) (lf 14631485651) (lf 14631485651)) (node (lf 134705544077493) (lf 108861986488346) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 102265185861787) (lf 8855220868584682405918) (lf 102265185861787) (lf 102265185861787)) (node (lf 8523341883) (lf 725157614727577612) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066955) (lf 8559982881516640485388) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056889) (lf 107763280150566) (lf 1056889) (lf 1056889))) (node (node (lf 127005875314855) (lf 7527109346167288709164) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023060679) (lf 10805788698) (lf 127008023060679) (lf 127008023060679)) (node (lf 942187) (lf 91268994875406) (lf 942187) (lf 942187)) (node (lf 3391797) (lf 134153572876356) (lf 3391797) (lf 3391797))) (node (node (lf 25841409253391) (lf 8043618184630142189620) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793849485) (lf 1157540566511796298) (lf 121509793849485) (lf 121509793849485)) (node (lf 8389533741) (lf 945849385739436052) (lf 8389533741) (lf 8389533741)) (lf 3342701)))) (node (node (node (node (lf 107763146522760) (lf 3424633) (lf 107763146522760) (lf 107763146522760)) (node (lf 131404458745999) (lf 9298276005921082507318) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439695047) (lf 5682227753418909384712) (lf 122609439695047) (lf 122609439695047)) (node (lf 140203907735727) (lf 13556596756) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7674638256168252850312) (lf 7379535382582227583000) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 8120639541) (lf 9298239993616737894484) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 8560172030501967134728) (lf 1761367) (lf 1761367)) (node (lf 136905775308983) (lf 91270471270436) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10551960982613844549658) (lf 9150368779262130241576) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 516145) (lf 1157560353560641548) (lf 516145) (lf 516145)) (node (lf 16980353237) (lf 7305793435686459179020) (lf 16980353237) (lf 16980353237)) (node (lf 3178765) (lf 107763548586026) (lf 3178765) (lf 3178765))) (node (node (lf 128104447402149) (lf 8855401020266358947884) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455614661) (lf 765703206922960934) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 8781559984283183562766) (lf 16577781959) (lf 16577781959)) (node (lf 3293509) (lf 127556905664586) (lf 3293509) (lf 3293509)))) (node (node (node (lf 110512261177481) (lf 3506559) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702701) (lf 8043699260418551283784) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 747672307484491784) (lf 5436448841) (lf 5436448841)) (node (lf 7584161841) (lf 6272631660065350516762) (lf 7584161841) (lf 7584161841))) (node (node (lf 14429708441) (lf 6420223628153316507676) (lf 14429708441) (lf 14429708441)) (node (lf 1414164371881811994) (lf 141302814277665) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 14967038151) (lf 127552476479496) (lf 14967038151) (lf 14967038151)) (node (lf 136905775554777) (lf 7748524313849688014884) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1351717) (lf 9298059825442386935848) (lf 1351717) (lf 1351717)) (node (lf 2105521) (lf 1157552657113350158) (lf 2105521) (lf 2105521)) (node (lf 17114587355) (lf 9002956940865608237068) (lf 17114587355) (lf 17114587355)) (node (lf 3522841) (lf 115460130095146) (lf 3522841) (lf 3522841))) (node (node (lf 58827026571307) (lf 7600959373956556062766) (lf 58827026571307) (lf 58827026571307)) (node (lf 8560262138234951729288) (lf 1157533967294447658) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388489) (lf 891797393312530452) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391829) (lf 135255903092846) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13758603405) (lf 6420241635954756255760) (lf 13758603405) (lf 13758603405)) (node (lf 64324987297813) (lf 9298122893429356281928) (lf 64324987297813) (lf 64324987297813)) (node (lf 63227757764691) (lf 8559982879317617229832) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727597867061) (lf 9002776804577094483994) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 2080612379) (lf 9298140883638609985564) (lf 2080612379) (lf 2080612379)) (node (lf 8389107741) (lf 882794046778015752) (lf 8389107741) (lf 8389107741)) (node (lf 14564384921) (lf 882782497342128140) (lf 14564384921) (lf 14564384921)) (node (lf 140754468700348) (lf 7231889380094826070054) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 15369347237) (lf 9298275998224501112872) (lf 15369347237) (lf 15369347237)) (node (lf 14295867589) (lf 141303619682324) (lf 14295867589) (lf 14295867589)) (node (lf 2105567) (lf 1107963581577723918) (lf 2105567) (lf 2105567)) (node (lf 3309863) (lf 8781560013969997512772) (lf 3309863) (lf 3309863))) (node (node (lf 3020251173) (lf 9371900848231422787630) (lf 3020251173) (lf 3020251173)) (node (lf 128657491869899) (lf 1157552660737228868) (lf 128657491869899) (lf 128657491869899)) (node (lf 7449960523) (lf 765703198936973332) (lf 7449960523) (lf 7449960523)) (lf 3195235))) (node (node (node (lf 927837191354318991) (lf 8855355968876922372112) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16577405111) (lf 9372026965513663807564) (lf 16577405111) (lf 16577405111)) (node (lf 64327135158293) (lf 7305658325498614562824) (lf 64327135158293) (lf 64327135158293)) (node (lf 1117027413064843444) (lf 9002956948562189631514) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 119859250970779) (lf 7379508364282998194206) (lf 119859250970779) (lf 119859250970779)) (node (lf 4228243487) (lf 738678858970333196) (lf 4228243487) (lf 4228243487)) (node (lf 8191345281055680184474) (lf 7305649320498383061004) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105593) (lf 111061815083046) (lf 2105593) (lf 2105593))) (node (node (lf 126455515512999) (lf 9150485875051465343020) (lf 126455515512999) (lf 126455515512999)) (node (lf 126458200129735) (lf 1157516374705487908) (lf 126458200129735) (lf 126458200129735)) (node (lf 1925351) (lf 7748398200965493506062) (lf 1925351) (lf 1925351)) (node (lf 3522871) (lf 9002920943954426413126) (lf 3522871) (lf 3522871))) (node (node (lf 61026049777679) (lf 9371864822732938641460) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 1157560357721391178) (lf 1695823) (lf 1695823)) (node (lf 1639378441600843820) (lf 11408850964) (lf 1639378441600843820) (lf 1639378441600843820)) (lf 3309935)))) (node (node (node (node (lf 40134926016521) (lf 3539321) (lf 40134926016521) (lf 40134926016521)) (node (lf 8781505959783715651726) (lf 8043681238323460374586) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609439694991) (lf 8559919828922833928200) (lf 122609439694991) (lf 122609439694991)) (node (lf 131407143362735) (lf 14093533204) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 679963) (lf 9150503878454858579992) (lf 679963) (lf 679963)) (node (lf 12416639157) (lf 9150666042126304673878) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748167) (lf 107761266884616) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050661371723958) (lf 7748398213060121411620) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 12819095695) (lf 8043600163634562908200) (lf 12819095695) (lf 12819095695)) (node (lf 1564857) (lf 725164211931660302) (lf 1564857) (lf 1564857)) (node (lf 16980353181) (lf 8781532961585907662860) (lf 16980353181) (lf 16980353181)) (node (lf 3244303) (lf 8781541985277836836906) (lf 3244303) (lf 3244303))) (node (node (lf 128105521160359) (lf 9298239971626505338924) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107132035271) (lf 891803996489564198) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 9076743918260092289038) (lf 1908841) (lf 1908841)) (node (lf 3227975) (lf 135253487173706) (lf 3227975) (lf 3227975)))) (node (node (node (lf 24740957921293) (lf 5829873768000938803216) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686313) (lf 9371864833728054919240) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 909801896485748744) (lf 7583965201) (lf 7583965201)) (node (lf 1153054011731607728) (lf 9002749782979330211866) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14362591384) (lf 7600833263271384809500) (lf 14362591384) (lf 14362591384)) (node (lf 12819325099) (lf 1319041) (lf 12819325099) (lf 12819325099)) (node (lf 5973401685) (lf 134149546344456) (lf 5973401685) (lf 5973401685)) (node (lf 136905641238713) (lf 8781559996377811468324) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 160531650773029) (lf 9371864816135868874792) (lf 160531650773029) (lf 160531650773029)) (node (lf 1459212463857270853) (lf 17248141326) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038111) (lf 9076870017950147264524) (lf 14967038111) (lf 14967038111)) (node (lf 3522845) (lf 127554758180906) (lf 3522845) (lf 3522845))) (node (node (lf 1342130966965354539) (lf 8855355985369596788782) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 50033081294923) (lf 1157540564364312618) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803241) (lf 1107970178647539732) (lf 136905372803241) (lf 136905372803241)) (lf 3490135))) (node (node (node (lf 1171471) (lf 6862972500923845558288) (lf 1171471) (lf 1171471)) (node (lf 12416622757) (lf 9372026963314640552008) (lf 12416622757) (lf 12416622757)) (node (lf 6107619411) (lf 84671522357256) (lf 6107619411) (lf 6107619411)) (node (lf 13724936103172250681396) (lf 8560172040397571784730) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 6107144219) (lf 7379454321087469649950) (lf 6107144219) (lf 6107144219)) (node (lf 16980091067) (lf 909815644542287880) (lf 16980091067) (lf 16980091067)) (node (lf 16711885001) (lf 1071933684510261260) (lf 16711885001) (lf 16711885001)) (node (lf 14093889002892771967038) (lf 9076563787469136674854) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 30239724216359) (lf 7822203208151649861676) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 738678859909857306) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 9002704740385986658318) (lf 2105565) (lf 2105565)) (node (lf 3506473) (lf 8560235113882099269700) (lf 3506473) (lf 3506473))) (node (node (lf 97318390292621) (lf 9371909855430677545006) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 17248583748) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 1044926379994693652) (lf 16040943787) (lf 16040943787)) (lf 3342691))) (node (node (node (lf 9346855575561) (lf 9372026932528314974224) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564855) (lf 8855392031758801862734) (lf 1564855) (lf 1564855)) (node (lf 102762974726248130400518164) (lf 7231889363602151653384) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 66528440377431) (lf 9003056027753991962650) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 85837127663781805736280076) (lf 9298077834343338311710) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819325103) (lf 765700456734605324) (lf 12819325103) (lf 12819325103)) (node (lf 999919527894007962) (lf 7305658327697637818380) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3252619) (lf 115459861659686) (lf 3252619) (lf 3252619))) (node (node (lf 26940786663461) (lf 7896125292435443646508) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166964805) (lf 891802896977936420) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241445) (lf 7305793436785970806798) (lf 15638241445) (lf 15638241445)) (node (lf 3350935) (lf 9076743949046417866822) (lf 3350935) (lf 3350935))) (node (node (lf 97318524510351) (lf 8043618185729653817398) (lf 97318524510351) (lf 97318524510351)) (node (lf 61028197556295) (lf 17248698450) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856929871) (lf 1071964470836232212) (lf 62129856929871) (lf 62129856929871)) (lf 3482023)))) (node (node (node (node (lf 10268844169) (lf 3391869) (lf 10268844169) (lf 10268844169)) (node (lf 3288719401) (lf 9298086856935755857978) (lf 3288719401) (lf 3288719401)) (node (lf 131405532684431) (lf 5682236760618164142088) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762365821102) (lf 15570108436) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3557007381) (lf 6346391615862070296604) (lf 3557007381) (lf 3557007381)) (node (lf 12416622761) (lf 9298239996915272777818) (lf 12416622761) (lf 12416622761)) (node (lf 14564384967) (lf 108860778528776) (lf 14564384967) (lf 14564384967)) (node (lf 2039929) (lf 9076563786369625047076) (lf 2039929) (lf 2039929))) (node (node (lf 270367) (lf 8043618178033072422952) (lf 270367) (lf 270367)) (node (lf 1548473) (lf 765700456868823054) (lf 1548473) (lf 1548473)) (node (lf 6376054863) (lf 7453376395475658784780) (lf 6376054863) (lf 6376054863)) (node (lf 3457297) (lf 7748542331546732412970) (lf 3457297) (lf 3457297))) (node (node (lf 128104447385737) (lf 7379508373079091216430) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147913) (lf 1157540564095877158) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 130851414065166) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490121) (lf 9003083080138081812562) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1207006484530069517) (lf 6198817656675055681552) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16174686377) (lf 9371873840927309676616) (lf 16174686377) (lf 16174686377)) (node (lf 14027448465) (lf 1098953083653881864) (lf 14027448465) (lf 14027448465)) (node (lf 7852679251) (lf 7305658335394219212826) (lf 7852679251) (lf 7852679251))) (node (node (lf 1253401) (lf 7600842270470639566876) (lf 1253401) (lf 1253401)) (node (lf 855787295844155546) (lf 141296371138568) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8120901717) (lf 6272532573176966791180) (lf 8120901717) (lf 8120901717)) (node (lf 9445854496202495295672) (lf 9002956954059747770404) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 99517413531813) (lf 9150512894450206359592) (lf 99517413531813) (lf 99517413531813)) (node (lf 178126521466949) (lf 91270269943828) (lf 178126521466949) (lf 178126521466949)) (node (lf 778329) (lf 693632409685622798) (lf 778329) (lf 778329)) (node (lf 3195173) (lf 134151828045866) (lf 3195173) (lf 3195173))) (node (node (lf 129205167038635) (lf 7822347324439237607470) (lf 129205167038635) (lf 129205167038635)) (node (lf 1486246157188956235) (lf 1157560355573907498) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 8855486620552901755048) (lf 891802890870751252) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3375457))) (node (node (node (lf 43433863667727) (lf 7379508356586416799760) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443154597) (lf 8855365009061525962828) (lf 16443154597) (lf 16443154597)) (node (lf 120410953392339) (lf 7453223270889304653832) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028021) (lf 7748524308352129875994) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 50031738740763) (lf 7600833264370896437278) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992669) (lf 1157559253780561928) (lf 12684992669) (lf 12684992669)) (node (lf 50033349713947) (lf 6051225687487578062860) (lf 50033349713947) (lf 50033349713947)) (node (lf 1153061708313116862) (lf 8560172046994641551398) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 161631833489447) (lf 9371729710346070769708) (lf 161631833489447) (lf 161631833489447)) (node (lf 179226167279687) (lf 1157540563290570778) (lf 179226167279687) (lf 179226167279687)) (node (lf 1777825) (lf 8560027918612425900046) (lf 1777825) (lf 1777825)) (node (lf 3244331) (lf 8781695121958818873412) (lf 3244331) (lf 3244331))) (node (node (lf 846773498580123812) (lf 9372026949020989390894) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912724082885) (lf 1157555959406379078) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389484621) (lf 11140382740) (lf 8389484621) (lf 8389484621)) (lf 3342697))) (node (node (node (lf 82209907429036952849072136) (lf 6420223625954293252120) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 2023607) (lf 9298122896727891165262) (lf 2023607) (lf 2023607)) (node (lf 134705007206611) (lf 8560054936911655288840) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440148023) (lf 130852219371546) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 990895282853224602) (lf 9372080983420424912926) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12819292319) (lf 891801246301208588) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 7231889365801174908940) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 135251071254566) (lf 3449251) (lf 3449251))) (node (node (lf 57727649128485) (lf 9298077842039919706156) (lf 57727649128485) (lf 57727649128485)) (node (lf 57730333745223) (lf 945846092506480676) (lf 57730333745223) (lf 57730333745223)) (node (lf 1099005867796758692) (lf 9002893891570336563214) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3473729) (lf 9076870049835984470086) (lf 3473729) (lf 3473729))) (node (node (lf 105015105904807) (lf 9150503894947532996662) (lf 105015105904807) (lf 105015105904807)) (node (lf 52232104501263) (lf 17248878696) (lf 52232104501263) (lf 52232104501263)) (node (lf 61030076637231) (lf 1044943972181000212) (lf 61030076637231) (lf 61030076637231)) (lf 3277173))))) (node (node (node (node (node (lf 1351821) (lf 3277175) (lf 1351821) (lf 1351821)) (node (lf 131403384971407) (lf 9150666024534118629430) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405666967751) (lf 17248977012) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507192090831) (lf 1044946171204288532) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 114908697059465) (lf 8855211858086892765208) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825655833) (lf 9298276019115222040654) (lf 3825655833) (lf 3825655833)) (node (lf 990910679573217476) (lf 7305793433487435923464) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 13798732086666477846614) (lf 7305658340891777351716) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 52228882915343) (lf 7822203205952626606120) (lf 52228882915343) (lf 52228882915343)) (node (lf 9371806279240076607646) (lf 1157552656979132428) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16980353243) (lf 8781415867995595816972) (lf 16980353243) (lf 16980353243)) (node (lf 3211529) (lf 8781532978078582079530) (lf 3211529) (lf 3211529))) (node (node (lf 97318121824421) (lf 9371873825534146887724) (lf 97318121824421) (lf 97318121824421)) (node (lf 99135754527527676485877828) (lf 1157560355171254308) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 108861181181966) (lf 16577847527) (lf 16577847527)) (node (lf 3195205) (lf 9076743951245441122378) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13490266249) (lf 3359103) (lf 13490266249) (lf 13490266249)) (node (lf 3288670225) (lf 9371927876426256826426) (lf 3288670225) (lf 3288670225)) (node (lf 8781650092566125265038) (lf 78074452492296) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211025) (lf 16375513108) (lf 7584211025) (lf 7584211025))) (node (node (lf 46732801155093) (lf 7600770212876601507868) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622809) (lf 9372081032898448162936) (lf 16711622809) (lf 16711622809)) (node (lf 14430134471) (lf 9002956938666584981512) (lf 14430134471) (lf 14430134471)) (node (lf 113643749955258445145505848) (lf 8781532974780047196196) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1319069) (lf 7896107275837910876200) (lf 1319069) (lf 1319069)) (node (lf 1515681) (lf 909815644944941070) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 111060070252556) (lf 8523603999) (lf 8523603999)) (node (lf 3424537) (lf 111062083518506) (lf 3424537) (lf 3424537))) (node (node (lf 8560118009301034107016) (lf 9150404811357684154414) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443769540) (lf 17248337958) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915977) (lf 747682203089190932) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293515) (lf 134155988795496) (lf 3293515) (lf 3293515)))) (node (node (node (lf 112710479126669) (lf 7895963147455695224848) (lf 112710479126669) (lf 112710479126669)) (node (lf 1523892) (lf 8043744296414825070664) (lf 1523892) (lf 1523892)) (node (lf 14027399313) (lf 7231817306008113594376) (lf 14027399313) (lf 14027399313)) (node (lf 68727329415253) (lf 7748398207562563272730) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14563877001) (lf 9150485866255372320796) (lf 14563877001) (lf 14563877001)) (node (lf 8389107765) (lf 747686057956655112) (lf 8389107765) (lf 8389107765)) (node (lf 14564384981) (lf 738667307118788620) (lf 14564384981) (lf 14564384981)) (node (lf 139104664395965) (lf 130852890460196) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15369314469) (lf 9150666016837537234984) (lf 15369314469) (lf 15369314469)) (node (lf 14295834821) (lf 141301337702420) (lf 14295834821) (lf 14295834821)) (node (lf 1827037) (lf 945833992576466958) (lf 1827037) (lf 1827037)) (node (lf 3162407) (lf 9002902928456405270596) (lf 3162407) (lf 3162407))) (node (node (lf 1417261) (lf 9298086850338686091310) (lf 1417261) (lf 1417261)) (node (lf 119860593524939) (lf 909834887673495620) (lf 119860593524939) (lf 119860593524939)) (node (lf 909419) (lf 1098968476816801812) (lf 909419) (lf 909419)) (lf 3514795))) (node (node (node (lf 95668115996815) (lf 9150485859658302554128) (lf 95668115996815) (lf 95668115996815)) (node (lf 1396180759832100919) (lf 9298122895628379537484) (lf 1396180759832100919) (lf 1396180759832100919)) (node (lf 1744981) (lf 90169080578056) (lf 1744981) (lf 1744981)) (node (lf 1135043461982748884) (lf 111061009776666) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 119857371906203) (lf 9150368773764572102686) (lf 119857371906203) (lf 119857371906203)) (node (lf 4228309039) (lf 88520081440780) (lf 4228309039) (lf 4228309039)) (node (lf 122610245066907) (lf 8781343810401557757964) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056881) (lf 7748524314949199642662) (lf 1056881) (lf 1056881))) (node (node (lf 127005875364007) (lf 8043618180232095678508) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023109831) (lf 10335821850) (lf 127008023109831) (lf 127008023109831)) (node (lf 23757471850) (lf 7231889366900686536718) (lf 23757471850) (lf 23757471850)) (node (lf 3424565) (lf 135253084520516) (lf 3424565) (lf 3424565))) (node (node (lf 61026049810471) (lf 7527172400960118521908) (lf 61026049810471) (lf 61026049810471)) (node (lf 990906280989769924) (lf 1157552661139882058) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7583932461) (lf 1044928579017981972) (lf 7583932461) (lf 7583932461)) (lf 3211631)))) (node (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 7010555477762724118670) (lf 9372080996614564446262) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405532717255) (lf 6272523563778688778248) (lf 131405532717255) (lf 131405532717255)) (node (lf 132507191861423) (lf 1044950569250865172) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7674638256168252833928) (lf 8043618169236979400728) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825541145) (lf 9372026969911710318676) (lf 3825541145) (lf 3825541145)) (node (lf 65426781003847) (lf 8781532959386884407304) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204310192311) (lf 7231889378995314442276) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10551960982613844549646) (lf 9371729708147047514152) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 499769) (lf 17248124940) (lf 499769) (lf 499769)) (node (lf 14832803997) (lf 7453367388276404027404) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 7453376411968333201450) (lf 3244301) (lf 3244301))) (node (node (lf 97318121824393) (lf 9150548925446248644652) (lf 97318121824393) (lf 97318121824393)) (node (lf 119310502125765) (lf 1157518573862993958) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781927) (lf 111060204470286) (lf 16577781927) (lf 16577781927)) (node (lf 3342661) (lf 9003083075740035301450) (lf 3342661) (lf 3342661)))) (node (node (node (lf 110512261243017) (lf 3539327) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702697) (lf 8855355999663247949896) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 765686706262409224) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279995991730552880) (lf 7748371185964799000602) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14429905049) (lf 7379454319987958022172) (lf 14429905049) (lf 14429905049)) (node (lf 12685107371) (lf 141303216980001) (lf 12685107371) (lf 12685107371)) (node (lf 16577716439) (lf 9003083039456151584776) (lf 16577716439) (lf 16577716439)) (node (lf 136905775456441) (lf 8781541981979301953572) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 29140078370853) (lf 9371846801737359360040) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105505) (lf 1157555955648282638) (lf 2105505) (lf 2105505)) (node (lf 14967070879) (lf 115458116829196) (lf 14967070879) (lf 14967070879)) (node (lf 3391773) (lf 8781695107665167712298) (lf 3391773) (lf 3391773))) (node (node (lf 1342104577880981547) (lf 8855337970971087274030) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 8560262142083443769480) (lf 909820594022334506) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899593) (lf 945840589646282772) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424597) (lf 135256305746036) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13758734477) (lf 7527046280379342618640) (lf 13758734477) (lf 13758734477)) (node (lf 11363716799950966136868) (lf 9371909869724328706120) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5839167571) (lf 8781343808202534502408) (lf 5839167571) (lf 5839167571)) (node (lf 66528305913909) (lf 9076563780872066908186) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 32437673631771) (lf 9371927859933582409756) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107381) (lf 1157532865501102088) (lf 12685107381) (lf 12685107381)) (node (lf 14564368585) (lf 909804095509004300) (lf 14564368585) (lf 14564368585)) (node (lf 69826975227967) (lf 7305676356389798494246) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 15369412773) (lf 9372062974519473537064) (lf 15369412773) (lf 15369412773)) (node (lf 15369609413) (lf 141303753916436) (lf 15369609413) (lf 15369609413)) (node (lf 1826977) (lf 9529622542) (lf 1826977) (lf 1826977)) (node (lf 3326247) (lf 9002920942854914785348) (lf 3326247) (lf 3326247))) (node (node (lf 3020251149) (lf 8855401021365870575662) (lf 3020251149) (lf 3020251149)) (node (lf 1679437) (lf 1157555959272161348) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 882796790993436692) (lf 7449960491) (lf 7449960491)) (lf 3228003))) (node (node (node (lf 927837191354318991) (lf 9150503874056812068880) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12416639143) (lf 9298276018015710412876) (lf 12416639143) (lf 12416639143)) (node (lf 64327672045637) (lf 7748380183268449107976) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135041811574325428) (lf 9076743924857162055706) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 15944730714125) (lf 8043618172535514284062) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341871) (lf 1157515273583230988) (lf 8523341871) (lf 8523341871)) (node (lf 999920078253867162) (lf 7748371178268217606156) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 2105585) (lf 8560235097389424853030) (lf 2105585) (lf 2105585))) (node (node (lf 126456052383911) (lf 9298059827641410191404) (lf 126456052383911) (lf 126456052383911)) (node (lf 126458200178887) (lf 1157518573728776228) (lf 126458200178887) (lf 126458200178887)) (node (lf 15705358564) (lf 8560054940210190172174) (lf 15705358564) (lf 15705358564)) (node (lf 3359035) (lf 9076707920249398837318) (lf 3359035) (lf 3359035))) (node (node (lf 61027123585039) (lf 8855364995867386429492) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535523139655) (lf 17248632906) (lf 44535523139655) (lf 44535523139655)) (node (lf 1639371844128178220) (lf 909834881834975252) (lf 1639371844128178220) (lf 1639371844128178220)) (lf 3342703)))) (node (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (node (lf 8781505959783715618958) (lf 9371864826031473524794) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405532717199) (lf 8781280757807751200776) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372026984762366017742) (lf 1071984262045827092) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 150638596145172) (lf 9371864807339775852568) (lf 150638596145172) (lf 150638596145172)) (node (lf 12416639145) (lf 9298239994716249522262) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415315) (lf 7748524298456525225992) (lf 135804250415315) (lf 135804250415315)) (node (lf 1144050661371592886) (lf 8560054952304818077732) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 14966579343) (lf 8855256902879259574312) (lf 14966579343) (lf 14966579343)) (node (lf 1564849) (lf 738678859104550926) (lf 1564849) (lf 1564849)) (node (lf 6376087631) (lf 9002893890470824935436) (lf 6376087631) (lf 6376087631)) (node (lf 3293455) (lf 9002902914162754109482) (lf 3293455) (lf 3293455))) (node (node (lf 128104447402121) (lf 9372026947921477763116) (lf 128104447402121) (lf 128104447402121)) (node (lf 114912455614601) (lf 1157533967026012198) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642313) (lf 115458251046926) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293511) (lf 9003056058540317540434) (lf 3293511) (lf 3293511)))) (node (node (node (lf 42333143965709) (lf 6420169578360718196752) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879686289) (lf 7896134315027861192776) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 945830694041583624) (lf 14027448525) (lf 14027448525)) (node (lf 9445818464106941382832) (lf 90170288537626) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 117659959279768) (lf 8855211860285916020764) (lf 117659959279768) (lf 117659959279768)) (node (lf 12819325083) (lf 725156514947497992) (lf 12819325083) (lf 12819325083)) (node (lf 8120901719) (lf 135249057988616) (lf 8120901719) (lf 8120901719)) (node (lf 136904835801273) (lf 111061680865316) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 160532187643941) (lf 7896134297435675148328) (lf 160532187643941) (lf 160532187643941)) (node (lf 1459212463857270853) (lf 88521021014036) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587343) (lf 130851279847436) (lf 17114587343) (lf 17114587343)) (node (lf 3408159) (lf 9003083058147849257002) (lf 3408159) (lf 3408159))) (node (node (lf 1342130966965370923) (lf 9150503890549486485550) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 58829174317131) (lf 1157552658992398378) (lf 58829174317131) (lf 58829174317131)) (node (lf 136904835670185) (lf 10334978068) (lf 136904835670185) (lf 136904835670185)) (lf 3539287))) (node (node (node (lf 25840603766799) (lf 8855220860888101011472) (lf 25840603766799) (lf 25840603766799)) (node (lf 16443187381) (lf 9298276015816687157320) (lf 16443187381) (lf 16443187381)) (node (lf 7718232147) (lf 6125057697579801018376) (lf 7718232147) (lf 7718232147)) (node (lf 13724918087124272185396) (lf 8781532969282489057306) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 50031738724379) (lf 7895963155152276619294) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 945844441561317384) (lf 12685058221) (lf 12685058221)) (node (lf 16711884953) (lf 1098955282677137420) (lf 16711884953) (lf 16711884953)) (node (lf 115457138711701987074490430) (lf 93469628776486) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1324087980348211239) (lf 8855220876281263800364) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 47834058006599) (lf 747686059164614682) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810593) (lf 84671925010446) (lf 1810593) (lf 1810593)) (node (lf 3522857) (lf 8781596042767016542276) (lf 3522857) (lf 3522857))) (node (node (lf 103915460059301) (lf 8855419035764380090414) (lf 103915460059301) (lf 103915460059301)) (node (lf 6241755211) (lf 909835987185123398) (lf 6241755211) (lf 6241755211)) (node (lf 15772246187) (lf 1071947978161569812) (lf 15772246187) (lf 15772246187)) (lf 3178857))) (node (node (node (lf 26939175854093) (lf 9372080975723843518480) (lf 26939175854093) (lf 26939175854093)) (node (lf 16577454263) (lf 8043744299713359953998) (lf 16577454263) (lf 16577454263)) (node (lf 119311307530437) (lf 7305676339897124077576) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440377399) (lf 127553684439066) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 85837127663781805736230924) (lf 8855364983772758523934) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12819325087) (lf 1157518572118163468) (lf 12819325087) (lf 12819325087)) (node (lf 8389369947) (lf 7748380185467472363532) (lf 8389369947) (lf 8389369947)) (node (lf 3318163) (lf 127554489745446) (lf 3318163) (lf 3318163))) (node (node (lf 22542605918217) (lf 8043699245025388494892) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 1157533966891794468) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 7748515294555805351950) (lf 16443547845) (lf 16443547845)) (node (lf 3375425) (lf 115462009143366) (lf 3375425) (lf 3375425))) (node (node (lf 131403519221931) (lf 8855337975369133785142) (lf 131403519221931) (lf 131403519221931)) (node (lf 43435743043599) (lf 1157555961688080488) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826572574799) (lf 1098986069003108372) (lf 69826572574799) (lf 69826572574799)) (lf 3506545)))) (node (node (node (node (lf 11342585993) (lf 3416479) (lf 11342585993) (lf 11342585993)) (node (lf 3288719377) (lf 8043735281518988918842) (lf 3288719377) (lf 3288719377)) (node (lf 131406606491791) (lf 6272532570977943535624) (lf 131406606491791) (lf 131406606491791)) (node (lf 9372026984762097385646) (lf 1099009158747635732) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5704491029) (lf 6420178592157042720796) (lf 5704491029) (lf 5704491029)) (node (lf 12416622745) (lf 9372081016405773746266) (lf 12416622745) (lf 12416622745)) (node (lf 16577667287) (lf 8560199052099731406856) (lf 16577667287) (lf 16577667287)) (node (lf 66528440393833) (lf 93469494558756) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 270365) (lf 9371783751342576058408) (lf 270365) (lf 270365)) (node (lf 1548465) (lf 1157518572252381198) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 7748524300655548481548) (lf 8523604055) (lf 8523604055)) (node (lf 3490065) (lf 8560199070791429079082) (lf 3490065) (lf 3490065))) (node (node (lf 128104984289417) (lf 7600869301964008489006) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035269) (lf 1157552658723962918) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621361844068098120) (lf 9076897040647423164430) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3539273) (lf 130855977467986) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1207006484530167821) (lf 6346391609265000529936) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 16174686353) (lf 7896161336625625464904) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 1107960283042840584) (lf 14027432137) (lf 14027432137)) (node (lf 7986896979) (lf 8560036932408750424090) (lf 7986896979) (lf 7986896979))) (node (node (lf 10330573028833030774804) (lf 7379508363183486566428) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 4094124061) (lf 725164211529007112) (lf 4094124061) (lf 4094124061)) (node (lf 5973385241) (lf 7305550241306580729868) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 115459727441956) (lf 2072701) (lf 2072701))) (node (node (lf 11611218085) (lf 8855392010868080934952) (lf 11611218085) (lf 11611218085)) (node (lf 117111747322053) (lf 141298384551956) (lf 117111747322053) (lf 117111747322053)) (node (lf 761945) (lf 765690004797292558) (lf 761945) (lf 761945)) (node (lf 3227941) (lf 135251339690026) (lf 3227941) (lf 3227941))) (node (node (lf 102266259734699) (lf 7896134300734210031662) (lf 102266259734699) (lf 102266259734699)) (node (lf 1486246157188972619) (lf 11409825834) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 9150634525732254580904) (lf 909817289648668692) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3408225))) (node (node (node (lf 1216014783430656015) (lf 8043618164838932889616) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 134702591025317) (lf 9298086866831360507980) (lf 134702591025317) (lf 134702591025317)) (node (lf 119861130461395) (lf 7748371176069194350600) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905641205941) (lf 8560181047596826542106) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 6107389979) (lf 7379481342685233922078) (lf 6107389979) (lf 6107389979)) (node (lf 16980091053) (lf 1157560353292206088) (lf 16980091053) (lf 16980091053)) (node (lf 12765570287955625000986) (lf 6125012663782550487052) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2105473) (lf 8781532975879558823974) (lf 2105473) (lf 2105473))) (node (node (lf 161631833538599) (lf 8855256905078282829868) (lf 161631833538599) (lf 161631833538599)) (node (lf 179226167328839) (lf 1157552657918656538) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105553) (lf 8781388847497343172622) (lf 2105553) (lf 2105553)) (node (lf 3309867) (lf 127556503011396) (lf 3309867) (lf 3309867))) (node (node (lf 846773498580123788) (lf 9298276001523035996206) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 114912724082829) (lf 1157559257941311558) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389484589) (lf 882798990016725012) (lf 8389484589) (lf 8389484589)) (lf 3178861))) (node (node (node (lf 82209907429036952849055752) (lf 7379454317788934766616) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12819292327) (lf 9371909873022863589454) (lf 12819292327) (lf 12819292327)) (node (lf 134704470319301) (lf 8781415865796572561416) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975260759) (lf 9076897047244492931098) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 8117414157133615939724) (lf 7527046293573482151976) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 17114325175) (lf 1157533965281181708) (lf 17114325175) (lf 17114325175)) (node (lf 8389369933) (lf 7305676342096147333132) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 7305793452179133595690) (lf 3482023) (lf 3482023))) (node (node (lf 57728185999397) (lf 9371864818334892130348) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259986953) (lf 1157540563961659428) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 9076680867865308987406) (lf 16040927463) (lf 16040927463)) (node (lf 3506497) (lf 130855172161606) (lf 3506497) (lf 3506497))) (node (node (lf 96218744414351) (lf 9371864823832450269238) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028197523471) (lf 1157559260625666158) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438094895) (lf 1098987168514752532) (lf 69826438094895) (lf 69826438094895)) (lf 3309941))))))
set_option maxRecDepth 524288 in
private def p33335 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc53686eb0eca29ca3a9c6e90dda29c43778a6d03de166449a86eb14e619343b389ec849f157c197832d005a023a0f7c24f0ea62ff437486ed14e21bac53986ef0abe156c2aa832f065a0ca449a85c303de192c531848b0746023c0648873112e004457141ef97fa1bbc2ba86ed0b7615fc3748a71126a0a442e1853f025a07ba3a9cbfd0a7e1ba42ba812d0dda29c43778641049e24d42e185bb0afe0a440f7c6e90dd629cc1918555065e040446582cd023e156c194875310e607bc007910283df1bbc3748a6d086a08a436f832d063606143a886fd0e361dec3f8807d062218bc02a81ef042e41c23a9c6ef0dd229b411486ed14e21b7c2af832f065a023c007802b030a225c3a984c50dfe208640886a8849f1ba412789ed0dd629cc3778a6d0ecf04f43b2c5e512fd14fe2ba86ef0dda16140c685ba849f1ba43758a730dda29c414682c70c9a04b436f824f0eca1d9c37d86fd10162084354853f0d893f1e2b38fc70775443e43991038022440a886c3392217436409a51098dda1ba453886eb14e60ca419186410c9a098c4f651078e5e207c39251058dfe1fca881c0c9112d4406194832304c543fe19683230292258a2e1c5c30ad2170287ecad3159e0ddc56c479b8fea1e6a87dc00b000a069a87cc32d065243de0d18a0f80060692505c7030ead27fe836848a92c700040f0404f8dd21bbc50586eb141e013c83685e512c5013e37586e9141e1bbc505855f0aaa178c4ff83eb0bca013c4b150f58dda1bac2bb8666a1e7121c878c4a7017143be19f848aa1db013c1f550eb86ba43a619d90e79ff21e42872c55b065e0ca406450e39016207640f881c9f973f2c0da50e1a1be0cf2378c6f10e7604e286fc78f21bb1d1409c50dba0c6057286cc74321af1eec3c650d5901e2082869c7030e592d3e5a7869f1691434606b8b68a19f159c3c2861f902e1f2a30ec61f0ada1872866c2bb0491432e15d8242a1932f8c1fa8c02a18f15e480d50c58b0e185a861c58906dd430608880e6a17f166447f50bd8abe156c0048001076142ee00c90b98e8e1c1640b8704a16f1554197832301ce42d60208100a0a71d3c829835ca167129c1b750b1849a04e2857cb4b01262fca856c235027a427a84cc54d0dd24262855c31b0a9a0462854c5450da6209c3de50a5824e142485250a7845a077a852c52b0ac518e637784450c712bee57c8afb06612cee377863896732cec59c8330a1471de41884fc98ace3f240d950a18c4a180284dc4392136158a84fc1a1034e16140b8509d8e660ab43808772a1370e3c21150998846109c2e98618a12f1c0c3e450958dfa2032849c1270a26014407f5091903e1eb23e2c7010f8a1512413c829104d423e40f8764a11b135435d4b7196e62dc4198508b84e609222dbc5b70d79422611a82d7027a2bb65778aed06612e265c48b8b0661421e2bd83e6a10b2cf459f8330971b2e345c78330a1070eec809d0130369420617a82bca06f159c81b815aa0ff3efc3d1507d8baa41ee2c3856e8e2b01843a588050e2941e62eb83cc8edf20a43b746d78dc21b5a83bc81f0e5d1df6373862f06221fcc3fa877ca0eb15e42b750738eb21f7e40b87de92b71bac4ad89b8963f079c0f68b1ea0e31bbc37586e913c627742f189baa0df157c2aa800500020faa836c32d0646002c00481e0a0d7157c197832d0092022a7edc7bb0f2d1bd637a8fdaa0d3078c0db46f783ca06da379c6ef0dd21d6c3af86f30dee1d243d3815b077e078c1f6861ca0cf056c832c13720c7409c3a350618b920efa54ac6ef0dda2a5237cc6f90ec1417e3b083390df21e3a82ec5d1077e404c0db505ba0060d6a82cc15f20af1be43a750558e9e0d7c829c6f90f31414625380baa09b0fdc826504f8dde1bb42cd859d140d2a562cd859d152941362e49019a032159a825c8050f4941262e38566a08f2d8404a8bf28e8b1be43a250458272410e81387589f73173c7dc504188d20cf281fc7bb0f5540f61c885b8a077079c0d950398ace40de3a488190f9940d60bc8136a06707b40af5031980a11a45e9502f86ee0d6a816c0a7169940ae2b486ef0dda157c2ad85830752170a814c47f0ccd409e40b873a8e1b205c3865025a01e0ef27e3cfc70f49408e040806aa0431604600501f8d0a278280ec27d0d2d406e37686eb04ba19a280cc7d31fe340441df495b8dde1bac7f8895aa02f0f4c1de90159ff60ce2809c75f20231eec3d3500f8f4e159c37b87d2a01b079c7f68fbaa0171bcc3a48158a0133fcc124500787ea0efc802c35f20073f743d1500187a63ffe1de8ffd867a3fee3d08ff9902e1e127fbc6ed0dd212943494ff5804a03227f9c26502bd3fc637786eb0bce17a44ed495b92b6178c4ab4fef81222d2a7f6c75b0de61d240ad4feb83a20f647f4c0ef007d3f9e1e9833c9fcb18ec2b34fe39f8206da7f0c56706be3f7e3e68fdd90321e4a7edc75d03693f662b38fc9036d3f5e402875c9fab2d845f484dd17e53f4e3e78566933f1bb4375899f138a19344e34fd1839e0f644bb4fcf894e11927e6c6f90fa93ee67dc8fcb8ace3f263ae8fc7900a1f3a7e2c1e71f723f0e0af8fc18eb63efe40c87489f7b1bbc37482010c313eee0f385cf036d3ee60f381b69f6f079c0af4fb5976e079c5fb4fb3886208a42cd862e9f63157c2ad8361074d) (ReplayFast.packedGroup 6 0x157c196821b011e21d452a8a35061a04f401a899688eb1ba4377855f065a0cbc10d808f10ea1bac5528501023e155486a803722060fac19f8a550dd21bbc2af832d065e086c04788750ab60ca40648abd00262262087c6e90dde157c196832f0436023c43a87ad0e5e1bac5528501023e1bb455185550c9612f408790d508ea00dc19983eb2205043e37786e90ab60cbc19480a5021d0c3637486ef0abe0cb4197821b011e21d42ad83291572004c087c0c9113101e637486ef0abe0cb4197821b011e21d403c833f037600dc58740798ab61554863848a80ef1bac37486ef154a047c10d86ed15461b7c2af855b0aaa0cbc1968725101601dc4f880791132131414980c1017e003c052808f151e21d4008801312962954186813d132e14f41d8810f091514f619f85e903750c3636f832d06520c8c13181a7021f19042ca86a880f31ba437686ef154601e4148810f129501e637486ef00ee27c403c8a990dd21bbc36f880b0dda2a8c25b855b065e0ca419180c9000640a413186410d51043e19783290ab6042e01180c880f31ba437787790dd62a94166811f0dda2a8c36f80ad015e23ec027828905d20c4437486ef0e6e047c10d86ed1546157c2ad832f065a0ca40648079021e21d4014808b21fa170c02a8b49160e03bc085410f8dde1ba41138023129501e637786e9005600bc43a8227129501de3bc87370e4a1bac37486ef154a0b3408f821b0dda2a8c36f855f065e0cb41468b4f113243c429e84b7153202b405788fb009e0ba4188810f00aa022c43a80790dde1ba41868077021e02b447d40798dd21bbc3768aa321e2130452a84b7153214f43928b4f11320a343bc87370dd62a94166811f04361b7c05680af11f6013c1748311021e089c03c894b005e2ae287ec029005641c2878c6e90dda1bbc551828d0dd62a9432686df10161aa43928b4f1132156c1978329019240a6012802320e12d3e146811f098a028c05f4a29969e2d324eec6ed0dd2163c87e493582424452406c6ed0dd21a523d8c6ed0dd640a23bdc80f0e4d1bf62af832f065a018c046421b8dd21bbc0048007223622643758aa50dda2a8c2ad855506520c8c3d89123218e190437486ed0dde2a8c88d88990526131437586df0ab6155419683290002002489281a70b2a15c435486671376203424386fd0ef643c449a86e90dda1bbc551911b11320a4c09086eb154a1b7c12081611452277416082e30622087c10d88750086265a892c0090002446c37786ed0abe156c51a90bd0752160c2b885baa247431c88d86ed0dd60cb419486690ae2000485e81a71469445e88b8bdea2431dec188511f93da06ea49ac6e90dde446c44c86eb154a1bb4551855f0ab6155419683290646001c0008009034228d485e83a90b0616ec2b887b18916098c547893513e11db62b985b88e031c043d847038e061db288ec1eb17411dae414876aa237156c19783290002032288cc7c70e552f2e1bb8bd3091e2f2a7dad11922360ddc7da8b9ea2372e5c5d681e717b944665d48bcf03ce2e4a88bcadd06f22f42816c59b2059443e2808544a1fb0a0c34a50d5859a03da847c28d0d5129b653690fd178a0dfc5e650718dde1ba48388597221d41c637786e9211e29523e0c59920e11c76393880f0f811bfe37f871c8f5f43543d751158186441c07b48039032200a889c42506dd29c62bc866894db43f41c18a6c93db1bbc37586e913da29c45525111865a0c8c554c1e113da2aa2887c59d1295285e4a88597142d44265e983d317d9423e2cc892ea05b005456c4fdf8a8a1aa484a87c095531bac37486ef154a0cb419181e114e3179c4cd49ed8dde1ba44f64a6d86f22f6a51ac6ef0dda170c3748aa31132252c52a859d142f005c56c49ed8bc617a44cb49bb8dde1bb42af855b065a0ca40d083a90b0a16e24bfc217038924d6326902c912f19d42b34873867a1d9686c813683df1bbc3768585032e16ea0ddc1ef0dd21bac53986ef14da0cb419181bb0ec91d9e00f80210b8506ee0dd87670b2a07bc37686e914e21bac53986ef14da1b7c2ad832f065200cc0009109155203242f2889712fe131414980430d5221cc40a822b086a01fc465c7030e4106ee37486eb14e61bbc53691031fbe1bb43748a71065e0ca4007855b2206032444b8293098a04843b3832d03de423c49a81a10b0a1bac53986ef14da08ac0098a350b6217944bf804b11960b340dd89ed049e19340518b4c83770c8c19681ef03ba1d9c2ca86e90dda29c436f832904c61904354856f101a06ec0de86fd1376285c3bd82e30621440e19681ef0dd21bac53986ef14da0c8c3b2c1e10ec9423e00786e90abe156c197832d0652423c047910ea11f1ba400786eb14e61bbc536855b065e0ca4064889700223f7e43980430ec91d9e0f786ed0dd229c43778a6d065a0c8c3b381e11fbe24d42cc90bd0002010c51a8ad9002a21ca838c01115b13f7e0f787671f7b0c8c19681e114c70ca400081a68ea70d64129cfdf0acd093e37686eb0cd107be003812d0dda1ba453886eb14e61bbc536855f0ab61554197832d06520c8c0f785950b2e166451a8935049e21cc3a981230ece077c09e89ed058e04044658253075e06940648591112e1fc405186251695094e146800f005e225c26280a30186094c84787248fe317547de47678dd2)) (q (ReplayFast.packedGroup 6 0xff60538a92851b065c37586e90dda2a9c03b8a5b0b2e0a341fe842f802e2fe45c086eb0dd20ca4191872887fb01dc37586e914b610c43768aa7098200b41aa859707121e743e38813032e005c37786df06520c8c2c185b90ae6098c248908f13e50a3637586e914b60cbc2af832d001e023443b80750519065e37586e9065e157c196819710ee000c04641978006065a1c5c58d1fed065e0038196851b1ba4375832f0652156c064889b002e1bb4553807700260e2c56e85211579065e37486eb065e0ca42ad80c9113604b4016801700ee1554191810107fa234c05280a3152627cc245857b032e00d401b899b14e604f419f89510a7a233a0cbc3330dd61ba43768aa700ee0ca418d8ab90716004452d8951067e422488f40478afe16ea016c1970dd21bac2af832d065e00b404688770ab6155419483230192040444d88d3051a002c02383fd95d22af403a8b12832f00b40cb438b898a10d411581230b2e004c03f838b05931c843c1879e851b1ba4375832f0652156c064889b002e157c2aa83a90916296c5498013014a2af20cbc0170dd61ba42af855b0012001c1d48491222e296a016c6e90dd601dc3768aa7005a165c52d8599004e2542060c0170dd61ba43768aa713ba28a2023c0170dd61ba4197855506520c8c080826311a6028c4f9402d8dd61ba43768aa7051a252c14683fd01820e8c01686e90dd6011c43b8123001e065c3e3871f00fa01fc21787f90f061d5c3f987f510221bb455386df05922544017819d1136131424886a8885f00cc03b86eb0dd21b7c2af85550c5e1cac4f88bc4859300cc37586e90abe15541968323030a04b41f581e114e600e44cd41978dd21bac0238877051a03041d1802d07fa003c3768aa700ee1b7c3aa87f70c5e17cc28d8153032e25440c1c2910305011e010828c805b003c00b86eb0dd21bb45538077065e157c2ad8555065a150c2a08435085e21dc539808b005a00ac02480470066254444d899b11a60a441648935014a27b2060c28d07fa01dc37586e90dbe0cbc2af855b0a9a0cb459683a717b61cac060862f086a10a42178877151229cc04583e308450306146801717f20ff400786eb0dd21bb4553832906461fcc3fc87f50f061d5c060889b005e25441488185025a1ca65a48263049a27ca060c729155a1bac37486ed154e0a4c26280c087fb01dc37586e9045208ac4a8802d10ed0a3600780170dd61ba43768aa700ee1b7c52d843109820ff444d828d17f22cb45ed8b490a420e2c3ce87c70fee1cac3178fb30456254401488768e571bac374855f0a9a17cc1ff84271511148600b86eb0dd2156c2aa833308e227b2146c6e90dd60ff444d86ed154e296c26080770862005c37786df06520c8c2e18197033a00a4131887713e608ac146851b0be615fc31785b90fe615cc3fa84911041146e2af854d065a0c6c4f143fd8dd61ba43768aa714b6130403b8431001e1bbc36f812105260304395872d0f8e1e0c409879f0d520e2c19983fd0b860674248c0170dd61ba43768aa70ab61554194832304c6122c4f9864f15250ff637586e90dda2a9c36f829314b61304007812101821cac3e388130d4e19c403b84310e5a1e0c3cf83890f920cbc2af855b0a9a0c6c5968a170a8a146c1fe849111fa2a2454d81190846109c25984e90ba641bc1e5451b965a1bac374855f0ab6153429285210a36041c5448a9b153e2d7c21184e90965285e03b86eb0dd2296c218800f0dda2a9c26081210526030439687830f3e0e2c19986df0e561f1c40986a9002e156c2aa846f13db122c54949e3884e085c37586e9151201dc4f185fb0dd61ba454486ef13c6187402d8b2e932f1fdc48fc7c70e3d21d6115843500f5005e4f6801710ea1bac376832f0abe156c2aa832d0652032448f89970752093c29e8007034209e48798666932f247c1a390f4923f1bb4194801710ea1bbc19685c30b72161480d81a0802f1ba4375891f13e61bb45538077065e157c2ad832d0652265c4f680c90762226c52d859715b2005c4a88143034d27c61ed83eb14e527b637486eb123e27cc87f89ed20de29ca4cbc009049d252e148829312a200bc44d491f90ea23ee37686eb049619a243ac5790ae223ec2bb8875104a447a47dc6eb0dd21bb45538077065a0ca485e911b0002296c44d81a7142d23e62b888f18b0215ba467d02d14b5093e12788cf223d234625380b4919f20942bb86ed0dd60d3433348258abe15541f547b18aee1ec2399c8250f8e1cca461c55f0ab622ae1b783690b060ec229ec6ef0dda22aa127c875049e14f2455c5830b75093e0a4824e91330d341f5472f8e5e233c46180dd11551cbe39788f101a2289a43ac32d064615e40f0480b8042023a3d6c55f0aaa0fac1a787b08f0b0cfc1f5477980ee1bb43748a2b0b32247a397c0d7019e23e2392c5770add1bee31280768a7b0cb419181e0861b162430b421b82aa2e7a03bc6ef0dd215541978323043601dc08088d0821f1e1419e407988ba121a03bc53d00ee1bec10d86ef0dd2157c2aa83eb00f241bc087830d151e0cfc52a40798dd21bbc10d8323065a01e40f089970abe14f4197803510ea41bc047453d80f2086c1968323155206ea23ac4a9203901e600186ef0dd201dc37d810f151e1cbc23a80790dd21bbc19783290ab6032444c80a313e2) (q (ReplayFast.packedGroup 6 0x164446989a3134e059c12482a90ba206dc3ad88190fce300c5fe90c92141269e469899a809f1bb4374804e934b1bbc37689c51386165c4d649a383c6266a396ca7f0bf229e238dc0d70e5a2cd2027c71b009e19ec33c89a2809f1ba4376871b009e19f44ea499b822201c2396c1ab065a0c6c108872c8f9f20643f3472d8dda1ba42af854d18062e9c60481e70e5a160c2108be3219227144e4867b0cf21d7682a815e8e5b300c5d381e7181217442b486ed0dd60cb4194832306362ff43968779055206dc3ae88050e7e1f3c7f28c070cd2431c125903517111cb65fe8ba703ce174426d871d07da0efc3d188190fce428238ec07101c6233a0d5c1ab17dd1bce2cb894483571c7430a81e30e5a17442c3858b0afe0cb4194832306362ff45d38c090de61de415481ab036d1bce2c58ba70b0e30242bf8bfd0ba215b42b4832d06520c8c18d84db119e0aa40db875d0de620140bc87cf17123f9480d8c06919f0cbc2aa83230222233c0344977a072057a4b9c7d50acd1c7638e8bee92cb1f342b348cfa16a039238ec6ef0dd218741f685890b0e15fc2e8871c914b12341af47f38dde1bb437585e90bce1e9e55089490b3a294a3d2c55f0ab61e761d38005075d1de608880ec8ec3073c0e68b07000e2e0238ec0ff07761fb41e9800917a903fe5f18bfd0f461e9440c88050f261f3c1ad897306ee2f5206bc0ff17822fbc06b8c030ba20c8c18d82bd0dde0cb438e81b70ebe1eec3d387610b0616445fe82110c4a26aa3b0c6ef0dd6157c2a684212192287450d85e307751c7606b8c0316d215542a684f10dde1bb4196831b0e3a160c2c8858d17fa0844604862513ae01dc4ec80dd0cf219ec47289cf0162269238ecc030dda1ba42af854d065a0c6c21090c90e3a18945fe85850b02084460489c51392270433c867b01ba26fc4d080b111c51c762e886ef0dd6180438e8a850fce17a440c875b0365035e5f785550a9a13c406b872c83571d6c3ae8819100a1d243e7815b1fca05e43ce8c0681af162c5d38587181215fc5fe85d106460c6c15e80d7036e1d6c3ae8819100a1d243e7815b02be159c0b986810ef1035e2c48be30b162e9c5b485d10b0e15fc191831b057a06ac467876109ba037406b8bf504921194132848d0162057c3a687bb0f2e0d7c191831b057a0fb41da87f300d2010402288a48ec317443b083cf0779233e5fe832d06520c8c18d87a30f4a206440287490f9e056c46781790f3b431c5c4476197c62ff42af855b1fa22c3c00483a717aa0f4c1bb8a2c835717442b4832d0646071c0ee81b320361d847e688ce81ff2f045f7896501fe078c191831b057a2cd460181e7174e16142c888d321921e74035804503552596191832d12b325640ef40ff97de15542af832306360af42bf85870b12078c37786e90c3a0fb407f896503560f9c1e785d107761e8c3d28819100a1e4c3e7897398122f8c7f2835f180e123c3d88bf4835700240d5855b0abe0e9c5f78bfd17c62f541e98377142106ae0d5855b0abe0e9c5f78bfd17c62f541e9837712d1259607f8323065a256600381dc92a3174484140ff86460c6c15e832d03be03fc0e78b0e81ff157c2aa83e901fe25644b240ff8abe15541f48323065e03fc2a684f112a225663f68bee92a325dc86888b29297270c2f289c690af17dc42b805911c924d64ab85f712a523f60e78af291a7157c2a6858b0b221082467cc091fca301a44dc377067121de0e78b0890430f6457f47f787b22c223f9c3b30aaa1534278855f07d22c3c5b48fd1039e259406e88da8fdb0f6458745ff8bfe17ec03b479f8f62301a3cecb0f0abe15541f483d90ead1db63d88bb501262d023abc1bb0dde1bac52e87558bee25cc2f28a5e8e5b15b42af854d0e521624211472b935a28f42fc8a388e531bbc374832d0636187430b858b041d1c9e37789d90dd6277c19683230bca07844ac4721823e029414780c28e3f08dc045471d8b9a18041dd90110fd91c6e4d3901f13a10eb613a824905ee02ca1d5c3ab0ab20eb22a1c43f0a0a158a2a0c6e70c5d14f609381008a4306e4853451b846e077a248c4c90a6210e42b143fd823e1b8c88740c1886e01441f4402d852613142a2871d017d005e19183290aaa156c19786e90dd6005c28d802d09160ff40608a930202234c05489f30006098a060c02d0a36005c5a68003092100b628d80170dd61ba43768aa7065e157c2ad8555065a0c8c1fe808f10ee048c872889b05261314016880f0e4e02fc2458101018100b637486eb0abe0cb419783fd011e21dc28d8077086a08ac091802d00aa155438d807d002225441f58a73223e04fc88843fd8a36000400383fc8a37005c37586e90dda2a9c197855f0ab61554196832906460014004800b0202023c13180c911a621dc4f9889b01462d3455e864f00262a4c1a38a5a851b414c0ae419783fe0712060ca93014a234a016c6eb0dd21bb45538077065a0ca4016819701820a342178b2d0b2e166452d89510726069a217c6ef0dda160c1c8876c851b065c060801709222cc2060c197005a0a34060839d07220ff600b86eb0dd20cbc2ad855506520c8c13180c90922122c4f9889b07fa2d32060c28d032e00b400b86eb0dd21bb455380770ab6155419683290646098c21789f30b3225440d381a3072600bc060848b1136) (ReplayFast.packedGroup 6 0x772114c0d700aa15b4196831b0452085c51542e587f60ffc5ec4229845215b42ad854d096615fc17284290efa070c0a4c149048d1df62b4832d065206e41208a0f02a110a606b8055065e092415d90ab01750b962b6822901ae015437786e90abe15542a681c1038a18740ec82bb084613bc1e5800b07d508a62ad854d0966035c02a856d0aaa0cb4194831b146a078c10b857f0c2a068c11481c3057613bc83c842904ca26ac54d80d70efa1bcc5ed8b9f05ca2f9a3bec54d0aaa13bc52c8a4688530cbc06b8055215615342ad84b301750b961fb875c84530cb406b8055063628d410b857f0c2a17cc0f1855b0a9a12cc2b68555038e06e412482651356091c1258a9509d60f24835822915360cb419481a30de62e7c5c0815f0e92206439e813884530cb419481a30dda08a4214848f172e2f6c1728b7688530cb419481a30dda2fc45ce8b7f05cb269c0bc892a84531bbc37686eb0dd228dc5278a49149a292c4938a1310c610a42cc829104520b9416081230ef92a5683c832d0652068c54a8a9b0de62ff254ac0d7152a2a6e5f18a99891e2fd254aca3715272f8c1fb8bee8ecf2f742478bf28de71bb43b38a950de526c647989b100ae219a4bfc3f717d1251637689a70cf61a144a2421b8dda1ba44bf89a7043624ba4bfc67b0d0a292a098c0230171035e59a813101ae15b40ff81c104f225fa547c04303c128163b38a4b0b32249a4bfc329048a05a487f90ac8e7704e430fc5670c3e1cea467cb8310e62f3a44cc1c502ce0922098c1310b06035c2b685550a9a281453b88cf09e22cd420883c9094e11841b490bd1131233e2c4856d065a0c6c15d897f0ada0aec0e288cf06ce0194544c0b513e6039253bc5890ada15542a6832d063613bc27582bb038a085c20888ce940b04c47e780d70262162450e856d065a0c6c15d81c50ef2085a501c589208d245637786ed140a280c2cc891494b32da45fa84dd17dd04c606b8b3502622964539c2bb13ad296e3f4879494b3035c59a8a1d026212a451e4a55a0de03240594a3d8dda1ba480e472b8dde1ba439547e9900a1fa2508c4dd14ed04c651e82070b2604c415d8a10826304c450e4a3d826228d62b68a2b838a0aec50e4a27902e1cec09a4a1d97ea285e04a8b68826315542a6813108ca28ac50b8a35057613c42c989f1143922662af85551131287650e856d144e02d403283c893e30cbc2ad832913e128d60988465145628442c94a2d9f7e1e1a50bc13108ca28ac50b8592945715b437786e90aaa1534103861d038a105c15d84f0826304c45f14a17943a285a514d0cf0679289e37786ed0abe1554196832920de0fac1a1800b0342170a50bc56d03820cb4191906d03c204fc001902a942328742b6832d0646070c123814903c104c650b8593091a2e9c5088130943b0cb419480090002001c0d0902a826315b437786ed065a0ca4191831b038607141248247038e078c132824b0292057c5c4874d0e921eec40c87970e7a0d74098837102e6170a50bc56d040e0714508c2bb122d27e640c879306bd27de2ce8a82925719e449549f3a2360cbc2aa83230201242e37786ed121504ee0bc813a93e3042c37786ed065e156c1948ff50b851cb637786e90e5a26fa4f1c4a90d2d251654a89448ecf1bbc3b349198ad21bb4375855b0aaa0cb41948323048a05a40a18918935b09e405d47a78b9e3f6206bc0d717811c7637786ed0dd61e9a06bc71d04f2035a4a1cfdb06bd1d9e4a18a951491035e38e858f0b221d9c06b8b35135a277a4d3c6ed0dd201dc83889a70b3629624d6c32f0ab615542a68323096613a408880b301ce446c0804919a13e0014243866704c51c763b389ad01ae0cb418d821112322cd42b684110e3a0f3248cc9ad0ece246459a827d13c5242637786ed1211278e196831b0422278a3b0c5990b3626c20d8cbdb06be1e4c40c875b0ec206c2485c9d9121616744d74919865a0c6c4d682110ece035c197855f0ab6153459a811100ce27c42598919016927c627490b693db13a423249e382221c6c03349df822202ea3b3c32306360af44d18766921327444848599139d1d9e3b3832306360af44ebc27d0491202e0f389768ecf0cb418d89ad04221d9c2ca80d70b262cd42b6832f0abe15542a6832d08220f341e4806b09de129c1b4804510151d9e191831b057a1d9c4d1c27904911d9e3b3858117f91d9e196831b135a084459a8323057a1d9c06b47ef9fde2d823b3cc03174e30245fe89a30b9e160c5f1876707da0924132815f0e9a1d3c3dd87750f2e1f543f7835f0c0619fc2b347678ada1bbc376832f0abe0cb41e4806b008a1d9c04749c18bc606ea4d6c5890b0e035c2b6855b0a9a2cd420b83cd122e13a446784b301c626b23e8c7d10acd26b6197855f065a02d40348919a236007404749138dde1bb4489904f13ee16644fc491796d202445a949138dde1bb448b89190b2e244a4d5c5890afe1e9249ec58b0afe0cb419481430345234e81c815c81af035c5e0471b865e156c19480b3003a032206bc0d717dd06ae154824881af035c0d5855f0a9a0cb418d871b0b02163c2c682110842266c4694923927624f42cb8922934f1bb43749071129d268e60181e7174d234e196831b04221bbc5978b2d16362c9458f83f50fcf18944e1471b81ae06ac59a871b0b0a)))) (q (q (ReplayFast.packedGroup 6 0xdc444b82650482057c334874d0e9224343dd881909e21e5c39e83c9113212341a1869106ba2ddc5ef90b1168522660d8855b0aaa43bc23048978a9a157c06b8055084e300c4df884b9342201e37686e9139219ec4e247ef82aa19c42c98bfd0e9f26ac1144155974e035c2b681c5057605542bf81ed0fdd1a462af855503b20faa0aacba7065e035c02a856d038a0aec85581b102aa16240e081ed17ee1a44253871b816a0da42308025068e230a348c0d703da162402a86ed06c61a444d386790e3624543a7415582aa2e9a3d5c7eb100d05565fe832f01ae01542b681c5057642ac0d881c10ad21bb4375855b0aaa055424684610f561f9e120866913fd1eae3d589a70d0a244a3d5c1b1091a11842af855b068e0e9a3a7c8d900ae212a0aac0d700aa19c42c985690dda1bac3a789ab02aa099405782410cd21c6c018906d14da26c434f8bdf15ba05ec146471b865e157c1968043011505564d380d70dda244c0aa867b11b2015c38d884a8e9f26ac37941b18e9e06c42c8858321f11d3e4cf889901ae06c42c885890f5624ac02a831b065a085c2c685830ada157c2aa8ba70e9e2fec11487d507f62fb41e490bd06860faa3eac6ef0dda24144e2859913851d3e4cf889901ae06c42c885890f5624ac3f3848d00aa0c6c19682170dda1ba4027826520661d3c3ba87d5134a273c03b89e10bea225a4e7c6ef0dda19e42fb89d8934b1bb437489c90cf22712487c07713c21664487499f81ae06c42c885890f5624ac02a831b065a085c2c18363130124f60498b4a8f57035c02a81b10b220c6c1968589042e160c2b683290382246449e899f0ada035c02a81b10b220c6c1968589042e07142c185550a9a0aec2779079174e07b43d583fb17dd267e2b680d700aa06c42c8831b065a162410b81c10b060ca41b1891901ae01540d8859106360cb42c482170b0622645d381ed130308a45fe47e7836216441968583065243dc06b81b10b2216243f3892b00aa0c6c196821712120d94114897f8b062ff2484c0d700aa164418d832d0b12085c2c1890917f91f9e06b80550362164418d832d0b12085c2c1856d065207043f38919827e068a3f3c7e707da15b406b80550362164418d832d0b12085c2c1891906ca24f42ff83fb04522f9c1e681b10b2229da49ec1b10b1216442b680d700aa0c6c1968217038a0aec50149198fce035c02a81b10b220c6c1968589042e1bbc37488990bfe273c2fb89d4913306c42c48c028fcf06c42c8832d0b060ca487b80d700aa06c42c8831b065a162410b85830d221f9c1b2889917fa1cac37786ed127a269a44cc5910b12160c5d08bf7122a248a3f3c6ef0dda24dc53c8a7b0e5a16645fb46918b060d8c1b386f317f906c606b80550ab61534196831b036216142c5858f09661a4410a88990436242c3b381eb0fce0ffc5f0804f02ca1e9411447e781ae06c42c5858f11321d9c348890b03d6161410d832d0636015410a854d0abe109c37787e69133035c0d8858b0a9a01542ad858f09660cb418d8691042a22640b28918913315b42a6855f01ae01542c5842713020b941e4858512fe226437949818b1e162c2c286ef0dda1ba453c8a7f14f61cb46008bf70cf616645008165126d24f6491893d134925fe5ed83ff17ed1d9e3b38c009133157c2ad8343074d1a460d8856d1132156c2a681b10b1e12cc2af80d700aa162c2138555057613bc83c82e512fe06e43b0869092ff156c2a684b30ec21cb460142298dda08a24a2c05506360cb410b854d0abe109c37786ed17422e7c4bf872b134e248c49ec5f913ed248e37786ed1245242e49e8bbc8ec32f8c54c8c088d231bbc3758a7914fa17944c0421b97b62fec2478bf08363035c10d85870b021d84495890b091a1a4412490f9055206c44a2897f972e0ffc5d04945928a2eb45ee8bdb0b9e3f8c0ad817b02f22b4c0018b76928b035c49cc3ff180524560bd817915b6000c5c141b181ae24ac02a831b065a085c2a6855f084e1bbc37689c3138a24142cc8bb717ee173c0d8490d8a9a157c06b8055084e15b41e682e5133e301a3b0c0d700aa0c6c196821b0b0e085c2a6855f084e16042b68555038a0aec277907905ca242c34890f90ec21eaa485ca3d04350b96172897f17b91eae37786ed13862714482859917f91d862a6855509de2e9c2a6855f00aa109c0f68bdd17ee3f545f4891507ee055449c422992161d8448685971205086e604855b0a9a12cc06b80550abe0cb418d8229041e086c213892b009e09943d58767127a25142e790330e9220643ad81b3129626fe1ff8be292971bbc375894a8f57013c132854d0abe035c02a84270ada15a437786ed0dd61ba44df89cf13aa274c4e885f70ce62e845ee8bf302be0fdc3a68be90f760f343d584db08b6119c325866717fd24ae49581e503da2ee2495d11d171d086e11480d700aa156c2a684b30ada15fc39483ed1356086c13290f9125624f44a281e502be1d343a487bb10321c5c3ad806102062814197855b0652000c06480b4940b24f42e581b3039a2dfc2478b76928b2e5c2478b9c927b2ed42478bac92571bcc06b8bdb173e24ac3ae46f38dda1bcc502421b935615fc196831b01ae0154107804f048a24f44958913128a086a495cbb703ca2e7a493c35f10c73f743ad477d839a06d2214c32d0646) (ReplayFast.packedGroup 6 0x44410b81bf00960402394c04f0add1c9e0888a888e370d0c1d44717804e06820a5c14b0e2b29cc48b462f88d20cea1b2c57506c9052e02786e90dde175430c82070fe2052c48b855f0c2e153421182bb0c5e13a41248465016203b2317cb9d01262cfa0a5c04f0baa245c15d814b0ade170619483230aea15c42d5c263048d052e2af86e9009e1bbc2ea86170a9a18641038423122e0aec0e181e307da071c027856f0492091c132824b029616ac5ed8b7702f2057c83181328b570924132875d091a27b43b044298e2a057a1fec7bb0e2d0d9e02786ef0dda157c2ad832d065206841d485c086cb0cb419481b120de06821b1c7bb0f1a0cf21abc32d065205140d143458abe156c1a283a6849f09f434a41b1809e1bbc376855f0ab617042dd857320de0ea20b1c55f0ab60d041d3410b93e602ca06bc10b0165013e027817301ae01542b685690dda1bac2af854d065a0ca4191824f036216142c8858f02c605941ab8427048a092c0a181a7000a0004131866708ce0d8c41283c905ca0d94395836703d6212c6044367975a2edc1bb8ba886cb2fa43fb88ce86c70ca402781b102ca09140a1832d0b0a069c011824901ae015419782bb215602ca0d8c04f065a0ca40d8858321ed06c6127871b01ae093c1b1854d0abe0154213832d0362013c2b6832906ca1fbc393859521ed0d9606b824f06c624ac2a6855f00aa109c18d832d042e0d944a5895286cb0c8c1b1831b057a091c027813d08510d8e127854d0abe035c02a842706360cb410b856d065e0c8c0e081c5057642ac1b1836505ca0f24835909307fa16ac2c0836707fe2f822d5d0f9009d0ff606b805506360cb410b804f0dde1ba433885930b2a16ac1fe805910b6215c60143fd8dda1ca437786eb0dd21b7c42088eb11ca23a446f889f086a08ac291885709820ff431791050f851ca6473805910b10d9606b80550ada093c18d832d042e07041b2874f065a013c194891886cb0d8c06b8055049e0c6c196821706c90d8e06b80550ada093c18d832d042e0704027832906c61ca42c089188e532e8c0f68c0086c7035c02a856d049e0c6c1968217038a0aec0e0854d0abe109c2aa867106c613c41e4906d21d911d601180b286c7093c2c9856d01ae015418d832d042e07140e081b1009e15a437686eb0ab61554194846306c60904334813f034200142454363865e035c02a856d049e0c6c1968217038a0aec85589f10165093e027857f0b1643e2027c24f06ae0cb4027831b01ae01542c582150b0a2604127858b0b0a013c06b8363176e07ac5fb4363849e0d5c2c8854d0abe035c02a858b084e05542ff8c02849f093c4bf824f009e06c406b80550ada157c2a68363084e11d43f7872781ae0154196831b041e24ac1728bfd0b0230241b2c54d0abe035c02a8427100e0d9223ac0d7009e0d8c495854d0abe0154213832d0636083c1918475057a160412482650e360d94604471b81ae24e45f14365934a2e9c3ae8be286c7093c2bf8bfc835709940d5424f849e1654196831b009e035c02a820f036215b42ad85550e3616242c6892b180208a41b183650faa118485e834707f62fb41e487ad0915093e3388595065a0c6c02780d700aa083c0d8856d0dda157c2ad85550f3a1ca4495859304520d944848461217a0d1c1d880030916093c33c87268f3b0cb418d804f01ae0154107871b0b120d8c49582288e371654196831b009e035c02a820f0f4a08a45e081e5174d0236197855f065a0234000808a82cf18945ee404f809e16145fe804f03620d5c2c8854d0abe035c02a858b084e15b4197855b0652055417283c90fde42ac38d816714a91c6e19780d700aa15b40d8804f0b2215342af858b084e055417287ef21560f2437781c1045241ac02d805d108a210c2cd883c86af16442c287a4809f2e9c06b805506360cb402782170b0e302406b805506360cb402782170afe2ff40d880d700aa0c6c196804f042e16242bf86150ada0d5c3f787a50f3a05521abc357091a035c02a831b065a013c10b8615036215b44d581550b120cbc85581e30f3a0f241e6906f08ba1c6c132815f0e9a1eec3cb87e717c5225e34f86888fcf0d741bf8ae28e371bb42b486eb0cce157c06b8055065e0cb404689a70b1215fc1948323048a244c33d871b14da002c131479d9526035a1abc0d700aa0c6c196804f042e18540d8856d1356269c0aa8589065e42ac2aa854d0de6119433c84f10792035c02a86ed065e157c196906f011a1c6c1ab8be28e3723cc02c886682ab1bbc49181550b3a166451c41558dde1bb4541859b1475013e0d880d700aa15b437786ed0dd20cbc0e0804f02aa16242c1858d17462fec60081ed04520d8c3ea83fb17da0f243f7906b2156215c487415582aa013c38d84750e9f1604604447583621bb437484750b251c6e2bf85870e9e2fea0aac04f01ae157c2ad81551746161c2c0879d1289055602780d703da05541b3c57f204105561b3815504fa164a0aac04f02a91a460bd815c86cf06c402786ed0dd205544f1859282ab161c604404f82aa1a440d884a70ada07140e080d700aa0cbc15d90ab0e3606c42b486ed0dd6156c2aa836708c21f9c02746918d222e9a3f7c4e907991a462b680d702aa07040e381c500aa15a437786ed0dd6157c2aa854d05761fbc2bf85c3084e)) (q (ReplayFast.packedGroup 6 0x1c4c3c749d38df206ca4e8c38d06d5273e2c1839106d51dbe3b782ac939305dc09a49c584a626fa4e1c1eb036526862c189a0937f0fd41af49bb87ea0d624d8c2a9201126ae26d83be934b07940af49a187220db24cfc25306b926061e98fc692ff433c08049538b7a16e4152894b89961ae24a2c57f127315cc2b7492b9ff60eea491c1cd0fc124667e981e51fae06ca48bc177206d24561bb835c921f024c6d24451867a11441de490d83ca06ca485c7f10da924261bf835c920b0eec1f6836b06e2040247bc0931b6523ce1c18c4891d71a7c32b48e98252049405a48e787ee40141dd48e586e20d7246fc11100cd23661f68fc68a2b02540498db085c31454170853c919f19442f848c380ea00f244fc1cd108922660498dc490eb092c33648599fa63f5c0e688050369215e125824290970de41ae4845830204d241ec173026920a67eb90270fe92096388875e903f0dac1b88338902f05c40b781e302e6205a40cc3ed06d5205e0d9880fa08604d2406c1e30c46186a403c27902e1201615489a28ffb40541dd47fb8f121f242f847f5826a06cc0b981e302d91a264b288030d111fc63e2882c8fd70fdc1ae900307751f9e1ec83ba8fc306d43ddc2a90f751f66125873a8faf07347e98fd7036a1cec3e3c2a90496091a3ddc2470f6b092c09c478387ee0d7a016c12100591c8606b8fb48dcb013c84c46e381ae242a370c4bf0e41030628980c08b6f1bb42db46a98dca1aa2353c6e50d4d03d608f80f481e7047c07940f7823e03da369c6e10da51b5637086d48da31b8436846a58dca1a9203fc12300fd01ee091807a8187048406140bf824202fa362c6e30d891cd63c187348eeb1f1c3da47138eea1c4a385c7750e151c463dd87108e131eec38447638fea1d8a04bc81f012d1ee641487b88fa71fac3fe47c9900a1f82387c8050e1d1f0e40c87d88e0f206438347bf902e1fea3dec8170fad159e3e985668a8b1f242a2477f8f7e1512391c7bd0a890c463bf8310812f1c8c04b411d8dde013c3748616821b0474086407d824601f23c0c6ed21191c7e095871e8a430b442904777824621d2047c12b011d03f609380fc811704ac04540fb824e03ea31bc6ef0c6d18d637786348ea317441de40c98252032235ec6ed0d791aee37686ba8d731bb435c4119824a046236ec6e90db91b6e37486da8db31ba436c46cd8dd61b32365c6eb0d951b2637586c88e5b013c406472781ae2eb238dc58b0fe11a0640787508b830c442a290970f0113b63bb831086cf0c443c1878086cb0444034434789b61de2197c589083a0dba10cc17902b9084e1098317043104061e9833881bb14fc02786ef0dda16ec0f789ba81af035c5f1832f0bae040406e804f0ade15d42b9857106ce175c2af855b0aaa0cb419483230002122c13181e107d6118412281c10792123413281e307da1d745d3432f865e013c37680dd0dde15ac2dd85b90aaa15341968329068e13c415d8247004e050c0d04347809e1bb406e86ef0ad616ec2dc81010abe156c2318027068e0ea2197c10101ba013c2ad85550a9a15bc2b985710b820aec278848b08c506c61ad814d9fba1cf2080c10117c5052e1e98bc4820303fc340854d0aaa05342eb84eb02960404276414d81fe1a040d8814b06360cb410b854d0abe109c2aa832f079a05340e2432f8362052c18d832d042e15342af84270ab612cc60187610f861cb20d8c04f065e1f9c2ad854d0966037402786ef0dda15540d882bb0e4d06c627783cb03621c6c1b285b88e37157c2ad80270e351f9e2aa854d09d6052c27682bb0ef11f5630f81348f971f2c2b347cd857607123ced00f077e136c3ce846489db157c2a6842117de432427640dd81ba035c5d344ed8a9a1554276855b09662fbc5fa876114222da23e1c2e507ea2ca23cec48d1fc11e5e26d84648f27439c1ae474f809e0cbe13c868481af268c027832f0ab61534194831b057609e4342816f0232035a3a4d003077d1a160ff81708d03156c2a684b3009e0cbc13c8171017607fc86690aa829b0aec27740dd97c603fc06e856b02a6052c196832906460c6c6048c0317fa1e74342848d0f86269c3a4835d0f261e5c40c87bb0f9a1d34340814d05191a0634090488e930dfc1bb8ae3000a2f52342c15301ba1d3c2b58c090f3a2ff40a58c03065a0ca4191831b08c20d1437989a70d0a19fc2e385670f9a20643a4815d029b057c0bc81e3171205340e0474f81ba15ac0a9814b0ab615542a6832d063612cc3b0874f0faa07140f18217049209943ae872707da13bc1e647d581ba15ac5fe81530aaa153415d84ef0796058c87c86f28e9f052c2aa854d0e9d043e3c88817021d1f0e2af855b06920e9a3d6d0e906b51e761968329028e068a3c6d0e706711bee1328244849f175c2b740dd81ba03fe02786ed0dd2093a06ec55f0296153439485d708421e3406e81530dde1bb4375810117de300c6048bfd21921bec3128a830cf21a7c53c8c0708ba199a06ec78d0296013c377855f0aaa15342b785d7084213c423280ff049202c45b48bef18062ff4864862514362a0406e88f681ff013c2b785d70abe052c2a684210b8a1bbc37581bd17de300c5fe90c90c4a03fc4c18a850bd20eea3c6c153029615542a687290bae1d3e2758a1d02030cbc2aa832d06460c6c15d80ed01d6) (q (ReplayFast.packedGroup 6 0x25cc82b84c10b3a0e143e2903702ba20b417790f6824700d42cb85950b3a1bbc2af832d0652068c09f812321ca2204571801310920024047413f800a048e01a8595065a0ca40d1859d0b2e1bbc2af855507ce43cc4984121865a0ca4191831b171207345e04035a1ea165c03b90250a3213042ce83710b2a013c37786df0abe1534196832906460dac0908035027e069c0ee894d02da240427b82cb0dfa2bbc4248033024610cc112877f0a8a1f1440e88cb105a1b1403d869f00aa1b442f98424827f43d41b8804f06d6157c2a68ff516de3fd40f1803521ea0dc4027836b07da10745f78ff71782416c5c78c02806b048487a8371009e0dac2cb8595065a0ca487c816d034e1bbc2af8555065a0c8c003813f07d2023c29e8bef0fda2c3c4648979006a21b2090d0f506e2013c1b5836d0abe1534090871b21f210940b68171003e02c4033412195ee165c0278003204a04840b68323065a077403b851909821bbc37586df0aaa000400f853d15de214c4ca8957110e22dc0918433043e13dc1778293059a1702090c5970b3a000c191832d03ba2bdc03b90250a32130437786eb0dbe157c2aa800107d22bbc4ca8901110e25e427b8161024210b43e2895f105a0bac87bc67b0da52dbe21286130add2bde02790f7004605ba577caf716de073c5774af7839a074457b50f98abe153438d81ff084943de1b890f5009e02bc1b650f581fe16544ae8c090d3e301c3d88bf501262d4a812c59700ee409433980ff181140962cb83710b2a43bc812871d0f961f7c2f590b721e543a6027836aa04b43bc2ce85970b2a40942f490e921e72fbc878c3d317a943be2e48beea04b40945f750ed8abe15541a9800907d143a6377906d216e240240cc04f103143562ea856e8f7f1efc3e550d1827a077285bc32d065243ea85ac17902b542b613c80b2929b0dc437686eb0e3a166c2cb894ca157093409b4b49a1622d2284fc1cb21612fc631d863d17f60e2c5f8509997da2fac84bc63b0acd424e60390090acd290e37786ed148624942cc8a40a11f058434a508d87da1d724e9c5d113a542260bc81352107418c0ad507184ca092c12249d393a60eea837c04f065a0c6c0b78210a0d72fdc1bb8bdca0b72f042e78c02a0ab013c37786e9065a0c6c108820f082e185a827c18b14d9412634f8686a08f13a47e7502d8aaa0c8c274853d01cd40ae2ad855509161182814c02100d140862e781b29397159c86b89cb0679407e02786ef0dd2103c30b501d9fb60d6a44bc63b112d406e2ad855508ba121280ac1ed02b5116e31e846908b51d3e027816d0abe153480a874f08494056027802706d5403e60390098c7618f4604838b17e940160f3815a9fef3fec604838b17ea18f47fb4ffb8c763fde8638c06901f203c0da4ff5809e201a7f8c021011d3fbe40e877e8083039402080669fcb433c19d4fe19fe21d7a5a3c5f713b527365f8846917f1272e2348471168d26f637786e9139a272c2fb89bc9fab12c41b74fd1a1b604d27e6c9650f861692037c0b100dd3f2e1fa85cd1f6b416c1dd4b1b83d6079c58d49358dde1ba449a4fb383ce3f226d2c18b02d926ce7eb86431fa525765f18bd506ee2ff249ac987126a25724d7c32d06520c8c18d8b8116e20ddc5bb49878bfe1bbc37489830bf2261a395c6ef0dd21cac2ff89af0bee26ca56cc1cb0fa91e361bb878c9597439c1ad478d8f1a0d6a114cb6d17022e0c5b781e704512b0e027808102da2b2c5618b6d02f62e02565cda515b205e45654da582ee06045cf4a63865a298a6a1c29b0d7534b628184f0989308cc31a4c1184260854117816e97d30c0408c4b238c4a28d42f74b2196422c8c2b14bdf8d3e16825edc3710b792e3e7e98fd720961fa45c74bd980e201a45dec231011d2ede247835e976b09e40b44bad891e26fa5d1c3f507752e8638987a8973b02cc26680c8972f1b1440e90a2971f2a6c0d94b6988ce29f25b0c1cf1f952d7e2468b5d88ce118253ccc111a1a05ec1bf8a7902b92d6e1f6835e949f0f4c5274b4f85ae08b41984b4d8b120daa582ccd108e234b2581cb0516060cc25a5cb5d16b60cc25a1c69f0b49195634f86549683110459d4b3f88d23762598c3d907a633ca596c2390c6923de04a88f695bb161456e4b299cd602447084b2587ee0eea58fc37918992c4e247835c95e7024c6a14ae988760daa56ec18d02d904061c1810095a709741224abd812637d255cc0931ba12ab63d08aa99ff23f9a553c4430e3d2a962388fe69547073c01e4a9f839e230a4e9c9d30f512a6e1dd85e70c012a662c1836a952b0efc549c4db08ca12344df4a8988ce3f9a203c40713a12a060b0881694ff0a6c35c4a7d89b6118a53dc24b02651bd637a873e905307344144a7986ba19f42d24a7783ca26c437b4a5987a629567e985672096435c527c3bd148f136c5234a4d891a0d72523c46308ce0cf251ec9810ace0fb440fd0d7103d28ee24684608f2f12343cb4a378afe15ba51ac7df0f9528ae332857c943b13242304a1b88f6118a509c47f08c111467e985672096435c2284a0f8b0a283a508c56707ee250a507c19504de05ba502c0931b75280e1fa8fc69403110431a49ff887618d24fbcfdb06b927ce31285a293e315c42b749e3812630c24f0c3fd0ebd20a67e988290f9527660498dce93ab) (ReplayFast.packedGroup 6 0x15ec2bb85aa828b0514230835108ca013c274855f0ab6153418d902b0ae2052c208836d02320ec401280b482971184332846509d20c8c18d80d7057a091a0a2c1550296055412584a701ae12341f6856b009e1bbc374855f0ab60c8c18d81450ae219942bc83a708c613a415e824904f202c482a83570c321b945f1822900ce059c577813913f21cf20b3c6ef0abe1b942ad83a70dd200045618a6d180624a449785f91205055625380d70ad60c8c18d8247048a0af405884e9205a039c02683ca828b053c88040af8ad6013c194832306361fbc85982bd048e09240a28279015e052c0a781550ae2098a0aac32d063615ac08e82150abe156c1d38357011a00c4536872b1805052e19483230af615dc13141458ab61554194832308c21994245857b04c504f631285c70be6157c2aa854d0766108409e814507ea17fc0aa90870af6052c0b341558e4e035c37786ed0dd60cb419181dd16ee07344ca82ef132505162f983b3027a157c2a684210c4a165406b85c70c821bbc37686eb065a0c8c5428a830c96190c3268a751fa627bc1a287e902aa42840a281e303ba15f449a834b0bd229720efc38b091101463168009027a01445f783850abe15541f481df07da2f8c2e487ed1f69077e37786e90c3a078c3f680d7161e0cb419181df0b921bb410e8bc1039e25ec177c9b303650876196832303be1bac4be81cf178104f60288bef070a157c2aa854d08420bbc1f4813d1042059a09ec0d7065a0c8c0ef85950dde157c2ad821d07ea1d5c371813d075d0876196832303be172437686eb0dbe2c243fb8bb9155e0d640e781bb07de0fcc4be821d12f50bbe004862c843b1b0434f86a10fe21b4209ec3d707a2172437786ed0dd61b7c19683230c4a0fd403b8a83150a1a8c35085e90c9a1b0c321898313de3f4c4b281dd027a1fa47ee893b214226ec10e82ef0de6147c55585c082cf1bbc0b390c914b90d6602786ed0dd23f1c1dd863b0f4630047ee8693091a0d62028c051180d1b8e31283f5147118b61c2855f0aaa0f9c2ad8595074e01445f780d70dc643cc31646fd8dde1bac37f462d8dde1bb4375832d064628bc5198a310dfa19342cc89690c5a279a371c55b0abe16541d380d7065a0c8c5e883d30dfa25644b4407b800e077a028cbef01ae0e142ca86ef0dda1bac2af855b0aaa0cb4191805100f61b8c1f38ba9074e0f4c5178a3112d216640ee8921027a19a2371c0d70ed901ee02885950dda1bac2af855b0a9a01ec1d387b10cce0cfc07f84b30dc61d4c2f285e714cd1d4e02786ef0dda1bac37486930dc62a5c2f48a6480f701445f780d7070a01ec876834d0b2a1bf485b87f280f7157c2aa83e717520f4c37e4051870a165437786eb0abe156c2aa805100f61ec41f383a70dfa1bfe2f385e914a51bf637786eb145e1794519407b80a20734196832906460c6c8638b7f01262ce2028cbef070a014437e87b10b92157c2a68fd30ace3f5c82590d70366078c37f842100f6293c5e746ff8b921bbc374861d21e6236237ec05117de17241c286ef0dd21bf47e989651fae3f740d981e30c3a0fb45f1835901fe1d8237ec05117de17241c2855f0a9a1084857807b81ae16542af855b1fa63f5c0d981e30de60ebc39540518b2a157c2ad805100f60e9a379c04f065a0c8c0f1898703ba077c6d29023163518ae5f9863f01fe300203dc7b117ea03fc31f8c0880a30e1437786ed0dd6014403d8a570dfe294a03dc04f0dd21bb41c280d70dd619a437986fd17c21a4c5f7807b0dfe178c3158a3080f71bbc2af855500f60f9c5e283d3145d01461c280d70dda1bac33486f30dfa19045f780510dfe1bbc3158225145d1bfe1c280d70dda1bac33486f3065a0c8c2cc86ff12de434449646ff8dfa1bb4375866901ae0cb419185e30c5625a4316d0d1124118ae376804f0dd2157c2aa83e700f61a4c604407b8f62156c2a680ff096501462e486ef0dda1bac196832314a225b452b862b0c4a18b40ef85e3006628c40288049118e219c28082cd0d8a206c41188270dfe1b4403d851f0fd51bf637786ed0dd6157c2ad85550a9a19c433f86731496294452b84b30bc61ec41f38a308de71ba41968323134e43444b844f78ce619e43a94385818216544ae8be306fe001457141238f3e2fd2060c0c1009e42cc02780c10ade08945f785c9006a1bbc376855f0aaa0fb437981232022175460190930c4a1ec427b412386e208941f686f30f42409c82580c1071630245f785c90dda1bac196832906460c6c7e981231fee403c0b98b89024229ec33440c186e208945f785c90dda1bac196832906460c6c06090e907da1bcc7e387a11fee403c8138b8902421ed4334413f8c3a300a060c371070a013c1b6803506e208948748bf50aaa15342758a170abe153415d80ed01d60304212871b016204fa060c6ef0dda10740328c03037e18940608a688de72fbc28cc5c9077513de1f38a68870b2fd41128bef0b92013c132872d181218fc1c2422597de43cc00487ec83b3024c842413f8b2a1bbc37686eb0abe15541968329141a281c48985e50bc6068c4b089fd03b20fa2091c9a70cfe129c3794035824600d487a859700ee409428c83710b2a1b7c196832921de2acc7fb8ba7044a0694571894d09ee04fa112cbef009e08941c2c8d906d5089600290f2827f))))) (q (q (q (ReplayFast.packedGroup 6 0x25e2097c2910c821e2486b87c90ace17bc33982cb025e27ac3328a6109f612f436290e30d49058e2af80af0aaa0f9c11183450282300c2e386ef0dda16542b885c3073a0dc411483d70abe02bc2aa83e707f60fc41fc85ff07da171c196832906460c6c0b18b71170a0f4c1c241638abe02bc2aa83e70b8e1bbc0e48163126224fc1e983b4839301dc2af80af0aaa0f9c37786ed17aa0f4c53483850391058e377855f0ab615542a6832d0646058c53089bd07a617a45908acf131205dc0ee81ff1725058e37786ed0dbe13ec1da83d314d2058c14884bd15623f7a1dacbd102c6191c32885e90e7508a61fd85ff07da013c37786ed0dd6157c2ad85550a9a005c11485f715422524535836f07a60ed45b98bd116422b3c54e817720362e4c54681ff0c8a20a45d443ef815e2f241a28c030b8e156c2aa8467090a0cec1c590d721310f5e2fb89c087a318f431d8be507162fb21d8c9730f961d147fc81390ca20cea1c2c6ef0dda29a419c8643219d0d6606b8bb107ea1c9a1abcb7b07ea2dda1a2c14106460cb406b81dd015e157c2a6842118060c6c1a28b7b1762073449a906f04f208421a2d0c902820c8c19680d703ba02bc2af854d0842300c1a28121130d0d160a08323065a035c0ee80af0abe153421086ef0dd604845e08335930a260c2f189d285df435c19d41418282088e0578bee828315d46018bfd0af643c40a04167815e43ca0a0c62500ee157c0578555210e15d42bc857b0b8e013c37786ed0dd21b7c2ad814114d224c4148859d145e0e9c0b38ab10392298425e84fb04463014352869310263ec452e852307e21f12111c2910d9e19cc59182cb04462e5a0e4cbd10ab615542338485066a0e2c86b8c050ce6159a0b3c6ef0dda29a42ad85550d3e058c321864b090a1f2c1c58ff9066a2f4a0b1c6ef0dda29a43258a6082831bbc37686eb14d624cc2cc8a6e815f15ac05781c901ad02be0b182ef02ce02bc2b5855b0aaa0cb419181dd0af615e42ba8141090a157c2ad8c0317aa301c5fe901f08d20e9c4ae8a42835b28d42f8416382c615ac0d6901f0437035c5e041c9a03e06b60b3893d05dd058e177856b02c6407c0b3893c8317166c09a41838c9a1bc20b1c1a905de059c2b5804f0dde1ba40b18bdd0b9618640f1905513ba2f8431f8fc9039e073457f800716ed058e07f81670ad61bbc374804f031618642e580af0c56060c177855b0a9a12cc3b387cb1ff206b44c685e312ea058c2b98571179e41045ff41638dda263c377898d17ee058c2cb896a835b1bbc2af855b039a17945c1857b0aea0e9c5e7906b1491062e0c181a905de02bc2b586ef0abe156c2aa905513ba062c0d6848f039a17945c3857b0af215d41d384852062086c5e58a40835b062c2a6855b015e15ac0d4905513ba12cc0c182ef0dde157c2aa81cf039a17942f48a65035a2c345c383e30af215d41d38bd3090a40c45fd8377147d06b60c586ef0ad607342e582ef009e1ba431f89651fba06b45ad8616835b059c43b80071705062e2b581a920aa27740f182ef0b96302431f8fc88307059c057856b009e1bbc3748183035a18642e5818a835b03fc375855b0a9a12cc3b3899083171bac0c186ed1332005c0d482ef015e15ac2ad854d03c641544ee84b3132219e47e4863d089a09e4602898b048a15dc2b885791455060e0d48167015e15ac02786ef0dda1bac374855f0ab615540d683450af615e42ba8bcd074e12145fb89cd148a18640e48a91151a0dcc1bc8a6d20aa15040c581530ff225045058182868b06a409041ad835215ac02786ef0dd216540d683450c2e18641f6905506b22bbc00485950abe156c1d38357039a26ba1abc017009e1bb437586e914ae166449681610d2a0d5c4fd43598ad606a482a859505de02bc2af855b0aaa15ec2bc8485074e0e142e58358870b1654827894c86b3005c02786ed0dd61ba452b8a4509ee1664818908f12590d161778167015e1bac2af855b0aaa07345c1857b0af22f3c24283a717fe41ac2348a44835b16540b380af0ad6013c37786eb0dd2157c2ad83590c32276c31581ad039a3f4c5c187c90af60d142f583a70e421bf21acc595035215ac82a834506b205843d2871c86b31bac37686ef1542005c02786e90d2a28241abc67b039a2e1a1a2c5950dde1bac2af855b0af60e9c529904f0e390bbe0578bf48453005c37786eb168e271a10ec7c90bdd059e057856b02ce0bbc1e580ff079e3024114812104390bbe05782ef04521c5460442ef97161c540b3856b07960f3c83c83ed015e2fd42e38c090c7e1f2c7e98ff90fd208740e381d103822c3c0f183e321422f545fe833d0ae211a4603421d97ea302431f85c716462ff42b9857117aa272c60341678b8e02bc2b580ff02ce2fd4604863f04522e2c10e8bc10f960aec0e19027048e071c3da421d815e03fc604822917162fd431f85c703521f2c7e990271fae04843dd821c84532fd437786ed0ab615542bd85790aea2f542428c0717fa11a4312869f151508760d481210369059e05785550a9a13ba0aac0770ce6264a0a5cbfd0ae2301a087c10f06bd051627483ca815f15ac18d81450fde0c8c02790b301ae0af40a583c9015e092413c9055008a01aa0a5c14b0ad605142af855507d60f220a5c56b063605143f78323009e42cc06b82bd0652) (ReplayFast.packedGroup 6 0x1e8203bc14b06460cb401381e1015e157c2aa83e9002e1bbc3768329063616545c48b0f028e074438d897912f6068c85f40278af6009c03b81478ad61bbc374804f002e18640f1861707da2f0458781cf13a501de2bd80270af21ba42b5804f0dde005c30b83ed01ae403c2e48fc6804f0cb4194832306360f641e98afa802f005c0a38077002e16c41968329004e069a0b1c0fd00a505060e6810b87a6443203bc223002e05cc057855f0aaa01dc2b985710aea0f9c164810b06460cb40ee86ed0dd62ffc5c18bcf17720f4c0e6897d02c625ea085c0770aea0c8c19682c903ba157c05785550ae60f9c2b885c9002e05cc027816707a607241b583ed02162e140a082cb826a04f61dd812fa0221d0a085c3d30aea0c8c19681dd0abe02bc2aa857307ce1724097855f015e153421285550ae60f9c0dd857506460cb40ee801706362bbc09e85f90bca256c108806500c605840858052839306ec37786eb0abe153421087570eaa0d5c0e4835882cf01dc2ba8323065a0b240ee855f015e15542b983e70ae21724194831b16e22f445d481cd02ce04ba164c0770aea15c42b980af0b92005c0b9856b009e157c2a6832d0652035c1b5842500aa0b2c0e081e303fe018c0d0800f18060b245e88b93201240da164c571180e157c05785550ae60f9c1e9856b0382078c06b83550aea15c42ca86eb027a189c11482c916da403c81b42c982c625f4519887103a213043bb82c907110b2e03b8575002e035c027836b0b920cb419481c7068206841658c0286830c8c196896285970fb406b80af0ae615c40b990f905962f441e9900f1f8d0b2e2ba85710ae60cb4194832306360b2c5b88135204e403c3e542cb8abe02bc2aa857307ce1bb437583d3037604f42fc89b9136e190c165413d8abe02bc2aa857307ce15d42b883290646098c09e42cb87a61bb437589b9136e1f2c3258aa882c719343258872825f06ec37786ed0dd625f44bd89790c8617dc7e3407780ee15e42bb8163170604bc5e74163859618940b142cb80ee15e42bb8b81025e2f320b1c017065a0ca403b85790abe02bc2aa857707ce058c0d3832306360d141e983d900022bea0b1cfbd002d04be03b85790abe02bc2aa857707ce0f4c37686eb025e19ac1258c030b92005c0b981370e7e1f241658345038e17ba097c017065a0ca403b8579034605cc233812f02c60d045c18bb9039a442c7f3434180ee15dc2bc812f08ce0f4c2af80af0aaa0f9c1a08344825f0cb4191812f03b90d1600b832d0652068c0d386ef02c625e40008aee8683157c057855500ee15dc1f383d3037617242fb829192563f9a114c6ed0dd629bc2f2897a83bf0f547e34077802e051c03b413d8dde1bb43758a6b14d219344f54077980e005c1968329034601dc31d89dd181101de00b85c900ee2e0c5c28b81027a43a41f6832d06520c8c18d8fc707b2298c5764077802e01dc19683290346071c0b18aef001215f20b1c0af0ad6035c87490f9038105060e68bba825f005c19683290346069c05780d721d243e43a740778b921f2c813883d002f02bc37786ed1806171c0a08345025e189400b85e700ee170c5c08be707a62f342bb8bf917e225cc3a28b4880ef04bc00b8c030c4a01dc1e9816306922f320b1c57321e101de1b8812f002e179c60180770c4a058c1a28141015e171c37686eb16f62f9c2b9857117922fac1e883ef0ace25cc86b8745067604e4234864f17ca2a1c1b08460802f300c03b8017025e17e43128163068a02bc37686eb0abe15340ef822914be26e44998a6f084a0d84032829114ce23d433c84b70a3e0bc43538809104e1b4a114c0af0abe15541a083e683bf1bbc37685c318060b2c097c07702c60d141aa80af009e1bbc37686eb0dd22a845428949052204bc338869306c2170c529871d09822f9c35388110f3608a40ef8a6a845310b41e98386825f157c05786eb0dde01dc0b18a85068a05042aa812f0aee0f9c8798a6a825f02bc37786eb065a0c8c0ef8a6b045204bc01983d903c22dec0e8899484531bac37686ef1542005c057857d2212170c33c8361152d04be37586ef12921bb455080170ae604bc1c98361152e08a433c8b8703022b7a0efc0af0abe15541f483e7068200cc097c5730e3a08a203bc163068a050460180af0dde1bb42af855503be0f9c111812f0afa170c1c280770716059c5348a5d06c2299433c8c088717013c37786ed0dd2156c2aa869307160d842428a8314ba29d41e9864b17a10e161b885e50b8e301c5ea900f07622e2a097cc03025e18942b88bfc825f01dc2b8855f015e15540ef83e70282300c2e386ef0dda2ff45ea90f3171629a4498812f0b3a0ce20efc577180e300c0a0834502c615cc2bb838517fa171c8048b8b1fa61f2c3f487bd2142078c02786ef0dda156c2aa816d174e05e44a38bdf0c9630240ef893e870b15cc60182cb8c4a2ff20b1c16307da0d14027834906d508a60048b0682c7300c05786ef0dd6157c2aa83e702c606ec11485f714d5058e0b1822307da0d14196832906460c6c1e983d915f642f487442299806157c057855507ce0f5c0a081630afa088c1fd85ff07da0d142e3804f0dde24c44da836b06e22ff45c5855f015e15541f386ef0dda29a403b855b0a9a0cb41918179025e0ce45908b9303fe07745d481c9839a)) (q (ReplayFast.packedGroup 6 0x6ca111c2df0d99086e26b82a7019107be11f808e8393135c26686968347441c05f4195839e2a8c41281b28307135c35e416783820bd40e141638a0a142c2314155832a09c40b74017802e2d3a09fc0170a85048e00b84908243005c85240ff802e426a06ec0170ac5035e00b83308183218c1ad40af879e0fb41e440518dea04e2027d0d70ffd00d632c90dd1001005e01a8017009e1bbc376832d064601440578bfd01fe30247fd856f0ba6175c601812103ba18940aa40af802e013c37786ed0dd216ec2dc817306e203045f180d701ba30244ee86930d2a02bc5d340dd80a218fc31d812281af030406b8bc117c6005c377804f0dda16e41b885bb02e6059c06e873d174e3f747df81a3027d030600b86ef009e1bb42dc83710b7605cc02886eb201e3fdc21786670cd22e2c5ea8467049601de3b2833a80a301dc5e085cb002e013c37786ed00a22f8c4b985670e8a415c7ed816317fa16ec2dc817306e20d6c1f6813f174e14fc060413f8dde1ba40ad81e703c604fa0b1c16300ee2f042e589730e8a060a0d1c3ed06b5060e00580051716227c571416380ee2f042e5805112e61d140b3816317f9059e00b804f0dde1bb42af855b0b7616e40b983a9033a03020b1cbd500a22f8c03b8bc10b96058c60389650f86159c86b855f0ab616541d38377006a005c02786ef0dd615bc2e98c030c4a167c529864b067503065c581210269014603b8bc10b96005c02786ef0dda1bac0288bfd0b7210bc1b88bd50ace435c19d84670182199c60340c1885e2f542388b5280a301dc5e085cb006a01442e98c030182058c603869f181227743968ba704ca202a0b1c0771782172c00b86ed0dd6431c3348b8b02421f62060c03500a2174c601862500ee2f042e580c0829710441e640c19fa625943f487c30b3e0dc48748819082242840f58b3480ef00d42eb8051802e1ca201ac1c900a2157c2ad832d06520894060803517aa10bc002906d0016052c04780770192059c0b1403597de08942e48017009e1bbc376832d06520c8c18d80351712000c5a98ae303060fb41dd87a11ff20ce4080837103dd060e028804f2166024c5fa403581822c3c11280510dde0cb4191812d03a207840c18979006a44344b481a30b320e745fe40c1844a005c0048001000e2f545a98b8b0182068c01a83390f1e1d14855813711f6301a01ac017009e1bbc3768371006a07be2dc8bfc8347005c02786ef0dda05cc2dd81a28183001c5c5800115c600245ea911b044a1bbc37686eb14de29a444a807701821794021837110de004488641c98abe155408e83e880ef1bbc37680768377149c17890a88183014400b804f0dde1bb42dc8a3101822ff20d1cbfd15c606045c541838dde1bb42af8555065a0c8c1f481e100ed059e58781d11715058e3778885109e25e43e088fe829710bc85b414792ca1f0c4f9413d839e254208ec00907cd01be0bd815a80a3005c0288bfd023a005c0288bfd00de054c00b804f0dde1bb419683290b761c5c2dc411d802e013c37786ed0abe156c2dd85b9033a042e00583a880df042c37686ef009e005c08e85bb02e601bc1f680d717de2e9c5e0853f01ba17445c580090fda0b2a085c11d01ae2fbc196832906460c6c09e8b8d11fa001c085413d81ae005c29f80dd00122bba08ec06f002e01445cf855f0a9a1084211804f0416201a037c06f002e01445fe406f80de2e9a085c0170dde013c37685b906e216ec0b9832d06522db40d081cd0746042c5c9406f802e1bbc02786ed0b76035c374853f00de187408e81e3041605842e28bc101ae048406b8323065a07745f7813d0dde1bac19a413d97de013c40b8b7707ee2c62037c0d706460cb429f81dd002e1bbc02786ed0b762fbc2e4821b027a01bc1ab81cd150224d2037c13d05ca2fbc00b86ef009e1bb42dc837103de14fc06e821b0b92035c191832d03ba16ec0b9855f0aaa2f7456d8b83165e0fcc0e68135102e1cf439f81610e0e3f5c00c81b3036a01cc004821f05c607c403783e90fee1d8c4ba81bb12f620ac33c86d6827b005c377804f0dda14fc10d8bef0b92035c191832d03ba16ec0b986eb028e2e0c0e68983130a04d42f1813c828f2fbc10d85c9002e14fc37686ef009e16ec0b980d7028e1e5439f814b16ee073409a414b802e1bbc02786ed0b720dc41ad414786460cb40ee8fd70242261c0d940af891a0994146408d91ae24dc02c8846804f289406788cc802f02bc5f7856b0dde1ba402780170c32009c0b38207028e060c0468162828f051c0b3856b0dde1ba402780170c2e0fb4057832d06520c8c18d81c31712071c2e481a302962ff42b990f317aa0eec3d090271ff21f7c09c88cf0679068e2e4856b0dde1ba402780170c32059c38d8ba7028e0cb4194832306362e2406b81e30c2e0fb40578179216a40dc3a6900f202215dc87983ba82c7155419181b90576058a0c1c55f015e15541a783e682cf2f042b586e9009e1bbc00b861707da18640f1814702ce04844e94167828e2f042e8856b0dd2013c37780170c32078c057832d06520c8c18d8b89024243cc0d985770eb2301c81390b116a5051e003802680ef08a453440278fda0c8c196802703c202bc2af855507d21ba42b5804f0dde005c30b83ed0dda1bac194831b00ee2e2458785c903a20eec4be897b0306) (q (ReplayFast.packedGroup 6 0x2afc5aa87310e4242540c086a881ef04ac0928161108604a4419812710720e9c18c88e90de601e443084fd097e02cc0d180f706160434293830910d50c2e09581251086049c066883881ef1cdc39c90770ef603dc18780be86131a3c2ff41a386120c2c0d146f38256049442181271072039c43280d1166d090616686c482c32d440ab83a702c204a4092887b024e21e400080070de60904072888d019e2afc5aa809d013e01dc1d1817716ad09060948125024e21e404e888b048202ca379c6f30dfa04a40938879024a02d40598079112202a4120888a8dfb04a4092887b024e21e4072888d019e2d62379c129024a21ec093887901ce224c0688b5882c3055c0008007074e04940948161159a004405a80b304ca0e8c246855d064e049c2ab832b1722068414688af1786029425384871249058604c8157000e00040b08011074e1bfc2ae8125024e155c09480b5091a1bcc12088bf014e231419d84870f0e129c7ee835d15a11bce092812701ca024455f416182c20c9c093832b0e421bcc4574161864e04ac0928127065604a4560801101661bf445188af03420584033871511711bf60948125158202cc008832702560cac05186fd122223b40d0816100ce267438ac057162d1bf6094812501660c9c093832b074609040d080e5123623540678b5482af0e9c193812b024a049c190832b06322be439381571086228c39488d515ce028c39088ed02862bb20abcae70e4e04ac0938157013220e20abcae70e4e0e9c57c832706420cac18c871d0e521bf457887170dfe1c541328ab702ae000c3a3872b15d91bf6393872915ce0e9c57c832702560c84195831902521cb455b800300622bb439086fd02c21bfa396cae70e5a1c9a0d1c1a301ed1cb604c87148e573fe4813833b014e04da394c12b025205cc0088031156d1c9e094812710f20e8c38b4721814a028c03b47178e2e2b9a38ec12b024a1c7238bc7210e4e1c5c095812900620e9c0068af9024a02d403c889108e202a4585825d111501e62ae855700f11c9e094812510f6049c073889301a22baa390c717025604a40188ab715e20e9c00687210aba04942ab80a5014602d42468727002224941468487094e2bf2393c55d0256155c430885d04ba122a390c12502521c6a38bcaf1024a04a457387170e370994059471782e604ac09281290e2e20cc43d871b0e3b078c02b806715c91c6e1d38af9064e0c8419583190e362adc0018aed02ae1d343a390d7204e0cec05481368e37006c85c81568e2f05cc1d38af90aba0c9c09283210aae0cac18c8129014a028c03b8aed028627a424380b5091a129c1468afc8e2b003c1d38af9064e04ac093832b025220e443c8011115e1bf40f186ff04ca05840d08af10286055c57388bf0e9a029c17746ff8252049405946fd824e0494451812b0dfa20e21d3c32702560494093832b0252002c0028009156e0e9c41c88a310f2004445780b30342058437ec0670dfe22e21d3c00500122adc18c832b064e0c840058aed0dfa05dc1d38af08dfb002457380990df91bfe02b8ae48dfb00140058327065604a443f86f3874606821d3c00902a60e9a377c29902dd018e21e80628ddb0a7414a816e8dd70444374c7790dcb0394284853c8dc70e741b546df848a0b3c12446d787fe40ba369c5cd17451b4611584350a811b3e14b822f02c20692353c6a704921b0617b81190d47128c35146a785fa02c408c86a38a5e1192350c56d02e205bc122824905ea08bc14e825b01ad19f626784c706d919ee86b87da8cf310441e4467386de0b2430e46398c722ba459d46658ba6105c1e4464f84fe05c2326c3cb087a192e29584268c8b0c1429d81188c87141c3664637828605b2316c6cd0cdd14460dc8adc870f10ec1c381c103a62cea111c5110445018e1188063011518ae2a383ea8bff14b436d45f98bae17de18182f903890ec62eb82fb0761088e11186cd05aa070a17fc2ff0db5179e30b862104662cea1fcc5d7079241e41b5836f0a520fe22f1c6250bdd16de1ea83388b6314d45f445ab9fde1b122ccc1e30381165e2ea81c085230f54148457b8bae0f9c0e082f5045e035a289c5130a79158e287853c8abf0e0c19c455b80ea00622aac58b041605c22a6c52305d6170227bc4f70031150e25880b88a7f06342c2816e805300a4064451f8a6e1b7227bc70b0f1d13061bc8338897b0a8c05944b78b2205c21b0c3610b49124629584858a6211921f7c1ff0baa162c1f78196889b071416881c0885f07cc11e816c885b17542c5862087f3132409f43f387f60efa070c2d301c203f21f8c5d70b2207141f7c16d03820bcc14b83d687d307141eb81c086b31754100858b06b20bdc0e0817102da09bc1eb43598baa0d621f3c5d703850f5e11a82d101ad0f46238833a876b06342c285be87630bcc0e243a795e20e8e092812921590e4e0928127057603921c5c12b024a07fc03343898b1a3f521c3c43b0c1e08cc31b438586b60d867ed87da86b308040e24357898e0d3e29880dc86933f743838fbf06ba006c0ae848d017a099405c434587a60eea1a0c237151d0cd67df8fdd06ba19f40ae4331811e0cb611881c086531a3453f432389961aea18dc57f13e10b96254846085970a942db42c98a660bfc34786da8453175c0e281c105a208dc0f042258b96) (ReplayFast.packedGroup 6 0x8743c4482b86f21eb2084c601021242d2414c5c70b963c520c5c18b0bdd209e2638486904714ac696465787ca037420083c8809f013c32b48218162039240ec56b056a092417d81c490330f341e485290a0a13ba40bc40d07c91af615086bc902717344e247b186ee1ec2408c4130db5202e263848a90130f2429584ee900f05cc09b47ff8aa6109a3fcc1390be21fde3e4873e8fe7173c4b947f186061a521f2c3df07c91fb62e4837912fd1fae3f58d8d0b9e35aa3f5c5cd0ba235c225ec5c707a6280a1a7c3cd0e5a0d3a137c26f097a05ba3ecc5470a92122a3e2c5530ab2122a3ddc4610f7611923e0c5c70acd1eee281848a8f6b080422644918922108a3d8c37918491dde13c82448b5f16bc34c476b84f609123aec1e721691d562e68d8e8ea7129c1b6472f8552091a38bc37906750e661cc849d06d91bce0498d4a8dc7140c28583ca8dc317441df46d581263532365caf31b051a2e20183df07911a0605e801a8ce71264230466386ee0cec8738b128cb70de4875465982ee27240ad8599838e16621abc3570799195626884608bd30e741b645e18576091a2efc4b106d917762e48a4e806b17a401a833d0f1e1e2c3a287d30bbe04e201ac5e10bba00d22f4c7d112e628a43e987450cb217a409c460d87a61142305c3d31451180e1bb8fe480ef05e41bb80768bff293423045e5839a41143a94389881e0e221f2c3e501b9170613682448b5707540fb81c08aab172454d45458b8e198a2a0c5c71645051e2e381468a7717244c0452d8b1219ca292c63b0ca9143631d88ea8663120c19843458b920d121f8c3f1096d004e2c080128483140412044f58af21c5a185c5d506150fbe1f7855482ab16040aa4225839e08921acc12506b10ed62ba83b4885b080421644f3857603b2262c5d10775130e2eb83ca81b70be406d444989a21d52215c59106dd0d9e2c186e2860b0c1429d4183854e060a194c4cb065107be22481ee86230be42ff42ed8bae0712174c3350b490b7e1c1833a85970b7c162c50d0d990a4e2bc826102a10a3e1678262844f0ffc0f6875c83770abc38a418589ea151c279411b83da40cc2e3860302131fa43a541078b1e0a0c0b8410584fa0912074c2210a81037e6c28d9907ea362a06dc52d0db903660e5873a81ab173c7d940c38952119203fc4170de500b623f8462802715c435585b880230044092812701d22d92008c01301be0042013d09108e5004e0088125024e004c06a88a08027036c008c125024e036447780131442004417882ed0e5e030c4d44011824e0364460812511de15841958013144218d40168027059a14042f98129111e004451184c505262ad4095885f023601fc39785270daa20b441787c506ce10ac10f8a190c1e26a203fc561065618d4095885f024a23bc08d80c30c1626a450c821f0a4a10ac2e0402d8642155c366401382520364447801114462ad409388c10256217c09288ef02360c842ab80130d9a009a009c22b098a0a4c16680130212041c188891f22321ed2009c2cd0a0210d411584c5052617042a2810511961ddc077802c80232ad406c8129111e049c460812b10be0494477855d064e046c1908557058a00441478287051624744fa89e50f621834510872f086a149c00986cb0d720b2c0138671142a140426181ba802704a4447812711820494477811b0c82198432e8a1f004e13f425f85aa8023036417482c5044e04a44478127118204ac42f812511de1574193811b0642155c19583112146448448f9119002620743408a150d16247400886e1143e196c36586bd004e16542d98185144204b421a85e500fe259c01981e08d17036417482c5044e1daa174c12511de049c17882e90e5e18344fa42c5824e0364460812511de0c842ab82c5059a279434580268ed704a44478127118204ac42f812511de157408d83112146446440e8013142a0b2c32d8a1f097e029405f4013a232247c26180128cb7190432d80270a021b12113c12b10be089c115891d0f622882345c65d0d9518362a783190d161b6a061c5610656183431a4013802610cc06180ef00fd03660698125024e036445444ed89da1dac13347b58eee03bc05f47b18ac20cac2da8b3a8f4b02a419e479f812202546e0479b845a07823bfc50901f91df63be8dc708d63aa23bec46908da36ea3bdc2b1048d1db60e581348ecf0244724476586ee267a3b0c5d50c351d5e2eb83c88eab0a8433086bc890708dc04744818902120c06e47538b961df23a7c5d5040e071239cc2830aa91cc61b6843906dd01462b280508bbf177c32c472d879610dc1e6472984b2091a051c1cf07b2028a393c7c30e791c8615d83e68a7714ec36d471d8b9e159a38bc25d0cdd1c5610181f501ad1bfe123829504911bf62a4854b11550d5e21b816308ca0d5c23143b786720edc1ad46f38ba60f32354c27704911a3e2c089388cc73f4c3f490a0874f160c1c885730b790c3e13280b68617162c100861a861304ac092806883471044034416182ee420c4e44157a0c604d207bc37902ee443203cc37900f103d6092812911a10346355866881471d442e8901280f315740958125024e155c09483a702ae001c0008161107220cc42180f7014a028c430885d09161984331864110ce21a414984c5059a1404474807901ce219406880f516b2)))) (q (q (ReplayFast.packedGroup 6 0x19c03481e304220fb402e8615077e41742b787a905521be412389db029e072c5ba407980f20494094830f061302cc13280b5091a04ac0928067138e01a203cc0f507462e541848af100020024563807917210c261d180f5061e136c1958319106a084418481e30ba20fb402e8615077e41742b787a905521be412389db029e072c5b54835824a04ac033430f8ba203d403d83a309b6158419583190922083c41a830f172a1d2424688e8861f174407a84db0256049c0f2830f109a1d441e7803700a62bf2426c7a30f523efc41fc6f914ed0c3e26d83f7077e0c3c3d14835914e2ccc09283a309b6049c07282a9106a23a241dc9cb0ded20d62e880f5024a04a42468749172a1bdc0f2875b1f7e1c6c0af40798aba15841aa83a900f10ee61fb878320060ee21a6c34d08c5184e2c289388c0b05dc0ad442388fe0b9202ec54f025604942b084230c26019a02cc5870d2a015e30285b88077049409489d480732aec0498ad6806f04ac0928057006e00e401d883f00ba213201cc12b024a049c41b805d106900de09281270072016401b889c80af20ec01b8056907704ac0938851007620ea4edc5d1036507660ec8b9a93ab09f405949cd921a272e7e089a4938f078c846430f824a04a47ee8fbf06be057c246830e914f2c540488b1080af049409388bd00ae229a0eed00b0eb501ee0ee8321065601ea4e1c5cf138527167f081b28e5f1cbc0da49c187fe0d7a4dec58d0add26ee20b821083bb0c8419581dc9373079c1fa89d2936f0be415e49b584aa09121d7c553075d26ce2b985be82cb059412249af933205c418080d6935309742bc866c934f0ddc875499d87aa3ffa31bc2f70c6d0c8e35d83230ca926660b7822f02e11b263648643130a1b324cac4cd09a611824c9c23b011d264617d82f50491263e17e80b889bb3dc47bb84dd1cc92636118861c90371b143b7c76f1035262e123898985b214f24c3c2d90ac5261623e84629307114c4b248a3914606ca4c0c28302dd0e960bb9066833f02240cf83a5006107de10281f692fb396c7ad84dd1ea525ee2ea858b085e18624bcc5d7056a07f40e2480b9016118a4bac27302d10d3e371834e8c1f10ec3078c4892e314141e084f092df175c0e0496d84aa17024b5c50509e125a612e857902a1259e254827d0175256e4ad818492c709a44b0c95d0489257e1ee87c4830f07cc0c342dd85ba0392236c95f1db63b842368dce92bf257c59f8dd292bf11c42358ef092bb09ac14f80b292b713bc28287568c43188430e857f167518de17e8248830f061c31b494d84b20abc12140fd8a1e03f231bc1d3129a15b42b5863692b30aec0df4957856a1b6a4a6c1d303e60702395c70502ee1cac00d449d893a032405943578ada0d5c1e5434f898e0d3a4a4c33d03a2437a4a3c3d50779250614a829b0cd124fe2988424872b0e5457485b8927b074409c493b838e1c8249bc1e720b21fca49ac5790aea3cc20cac5cb032924ce1d988d4920b18ec82440d18ae203423dac57112091a2e2ea87b48733160c1cc45e98ba61a2a2efc5830bd10fbe2c685de87170e2c1f74387870e18620fbc1f701ad24c61f583c6925f36f40018c32925b05e47e8492b881e430a31bc63702a123ee208836e8c03180447d4929a142296c1ad40d98b9e0362492c377137523ee7ee8fbf06b623ec0ad492186ee214e2cc8fdb21ae214a378c1c70de1201e12588069237110448d491d8b7e246e11e86348eab1d546ce42ef86ee0bbc2cc49138b8e3be2488c5d320f5241635586668b331d0c3a685989207160412749019ee2174478d48ffa0ae166246ac8d51cf923f626e83be91f705cc5ed48f583ca364a300c6230c0123be0b9815c91db3cb4475c5cf1f3d236679688d78ba23e2246ac5cd1ccd23460f581b6919f092c427866c919b3cb431f8f3e91973a0c31f8e7091930f6c19c47f78fee04d2463c5330db923162e38f908ff3092c3fc48758d3a21d2460c6ab0cd922fe26d83c68eeb1dd43b442cb8cda0b2c33448b98cde199c45bc2a1064522ae1b8836882371a0c33f811a9153172480047f58b961fd2452c56909621a6240ac7031029062e1ed81d10315228e83985ee914307340d941098b8e04221a2caad0689225639389f2902f172440b47358e6a1eca449c41b08120372448d0d720222412447c5cd07f64062446c5cd0acd16660bc85988feb07343fa488b8cf6211a077c1d107b603bc439833c910b087419e415782f2079c0ab48178b962212356c3cd102e0f2a24dc49b0d59221e1ec8feb17420ef23a4c3f70e921e0a084c625021122162e38f20910322142ba8880910b38c42b88e34910315e473a487f9d2e15c474d487b8e221d0a43cc1cf036921de0e7885e90e7275401f487183a24372437d02710cd21b61f688a490d70f6c0e8803e90d3073c7f4415782ae42d2433c1d12161217642e87ca81f703ec16982dd85ba070a432c46b08d2335a430c3db113504ce813813290bf172c0da485d9ff2226a01ac471049a00d2356c5690d5a1a4a421c37910851fe635f87f890a70d6c057889a909f1a742d24599826a166485a4849839a42c2423c17913e5210e56584c0907b05e4855483986f20d6a0c5c5671fa61f2c86b87c9204e062c19c47f78fee17ba419c37907a120be3a290aa905b151c2a98420843b) (ReplayFast.packedGroup 6 0x11ec06e47bf8c761efc2864a2f8ad619b2515c5690cd9289621c844700d11f063e083ff1285197e2b486990cbe0912511c63b190125561bb89551229288620283c8869b15dc23f834d06a5287e24c80c70171143e860850f05a743043bc82d30a7928760008988943302e410d86988def160c4f841dd83ca077437b483b848a091c15482651075285e29484f082d7163c0c4827102d5025e1ff8096942b0ddc5894a0d93be282e059849f019121b64cd886d13bd28267d08a078c7e3eba501cf650c7a3d6a4fec0911bc927ee0488e70936b02446ef426984d226d24fcc255002d061629789f909de0614032850507910fce2e683f293f314bc5f449f78b1a12943d7c46508c20dbc398852b0a0619f406e46118b1a0dbc34d853705f2184436e46c58d8a1ebc23949f58a5610dc06e45f783a617dc06b49ef89aa1ae24f5c3910b0612941b649e983f205a2107c313063e083a4f3c3db039e17c214ac247052a09224f2c46308c2138424b80dc87c713a41f183dd07c211dc06e85130a6a27b2289c0ed01ce0b4c28940c193860ffc06049dd87b613024edc63b0d3e3f321ddc1e720410ec61ea83ba852b0a5417683e70762005a4eac59102dd06c61bf81b110891ff61ea87fc8e672fa405d464f80ce1ccc038427f8c9e09fc18080b291e723cc1bb8b1e91e723cc72f49d39096439c26049cb87b628a24a4c3db129126ee232846109b6119c45449af931a159a4cbc3f70f39263e86d8136931b3f6c86b835d12ab12345ae833a92a71234474485d8b920f4c42e492987ea0f4c3c6488d87ea407444640af9fb6435c1ad80af0671241e1bb8383192d229e3838fdd06fe229c1ad434f89d20d3c23248e986ee1e4c44d48b18ace0dfc4fb434f8ad613a41a748ad86ee1e4c43048a780b6006244ec465069f0d3c231489587f21a9c4b3489384f212da441c2470dfe005a43ec313063e08521ccc391139e26841cc853108020c9c06e83e106a5216e295842486070c0c36d4855862e1b6a152c573207a0e9c152878192962682368c4c901b908ae3688997045516ce2d98780847f08fc4c640bfa1a602fa37ec3a908361bf2293c52719ba073c71648518a1610fc06e41b3888606ca115c4350455210642081cd03a233fa420cced039e3a4241bc1ed03ce35ca376c17113321bb41248835859e0bd406b48318b0a09e42b883190add1fde2e681d107b218943fb482388ee03723f3c56b0ada254a3bec181112a227a3b6c3f503ce417239bc63f04a62c4a399c43d132506fe18f8313038606fc2ea82168e3f044405947159b7205ec6e146f582f230b2356c095186d1a860e689d28caf133c50e4615931e04622bdc1cf198d15863be8ea31d7a11c46e0455d8e6603ca2abc0951b51153e08880e48a4f07440e68ce0845708ac03e435984020d642c581c50b2e05b4327826f05e1134e29586fc8923164421587310a560372094c0b50176134c0944481822202d21fcc9670952275c071846487e3072c09c43e98b0642cc7e784a7073214ac1f2873109c6037216ec2b305b9064e0c7819301ad0f96230882308c90f5e2e585c91e4d07de26d845e802300440fb434f80220d3a1abc01106ad0ee600889ae87470044449439380221ab2196c01107c90cae0088656864f004424041bb802206ea190c0110e290c6600886a0861f00441f44309802215ea178c01107ad0a4600883f883b700441f840178022005a09fc011027d048e008812281ff004407f40dd8022037206bc01101ad07661ee83c883670124241411382262f620a7c5650521022e045871f065904ae05a812985320322093c87b118504962c18938823b072c0d9410d83961bd43b640f587aa1d42067d04512190296100859680a30aa402840978b8e24a201dc5c90fcd00460088393007501e685d815c80bb17544a2403982ee04da01bd05302bd004601b8011024a0c64093832101ce0af201bc12b024a0cac18c83a3006e00e403389bb00d100e601c803709d200ee5b2809116a100e619583190746083c2ae8327024e0c842ab8129007200140018001090e076c02e80f517662cac5818b4516fa07940e589551106029445840398aba0e8c19383210aae0cac18c803b0012001c24381d906560c9c0d08319041e00e45df80f5168a2df40bb807903ca2caa03cc1270252241c43e80a5115900ee1d1805d177e2b84092832b06320e8c107812700760aa40728079064e04ac092812706420cac18c8b2b16062d2c0f28075106e033c420403b824a04a401d83270256049c190832b063203d45958b0303ca01d4418883710822154188885b0132033404b852705e21cdc08640f581262d4203dc1cb00a101e60498095166d00de2a78557006e13aa02ecb9b01262cf201bc3a3024a04a407a803717ae2e641848125074603d401b8bd717322ebc0958129164e0794474848d016609944d2874d0e8e1d2c7ed90271fae0d741b8805d000600c40008b7902e61db4580405d97ae2b544258bc7044a0024580403781ea01ec1d184db024a15841958319025201745d580790922083c58e80370772123405a40378256049c1e7803700a62bd203cc319064e0c841d1832b171a03d45d5812502520c2202ec0f500f604ac09385610aae01e402e8afd023a014a02ec079061e174407a83a309b604ac092832b0632)) (q (ReplayFast.packedGroup 6 0x23e51589d10ccd007e11d8443008a007c0474ae788ee25ea518c14b11f715b447d49d185b61b321e2c30f0382113418b81e083b3076424a8401146225ec23141d9894212541f081d90ada2744250849507c225ec1e341d983b225ec1e24ae1839e2b8467742f185e20a52184c0dd0dc62792178ca9b055e0ad41788308959725e406b4a498a0e199a522c5771172141c01644898aa61564244490d839a2432244c489107f0e3441f835290ab0a844a5483f886e274239ac583072215cc48e463987220d321f0c3e11489179e1a98439079116b639a80f28463266c03482311fe1142e33c8505029512b652486d289231ea4285440f8b22118424884648713415c41f436f89d20d5a186c5d30b12103c1b58389061a0dbc25684450bce16b42b745e78b1218e442a85e6924702546d546f592461bd456581811db927f64fe8e4695cb024470a4acd87b62b3210ec3db04392b8e2e989f095c307440e68d029257172c796421d843a0ce2406c06f101a168a2afca2d0abd0c3620785890ba6186c186892b060525ee272897a95bf179c18186db0c360c5c5a04add9be22b6e0488e5295af312c0488c3695ab02540498daa95a3024c6ef45578126155a439c87306712b3e0498db4959b417c1124acb82ee1bd22d1c17b0b452a165328cbd03a23562495c5d3150a24aa182c58706091fe62e989448fbf1d7c3ac87110fbe00f4115c22b0bdd0eee0f38fc307751ed63be8caa863309e418c45f58bea1fe43da472f867a43843c4824b1fae1cba563c66500fe105c282899b00e2045c2774ac3891e1e0a462c5c91189282631d8a08906b2074277401783ea080c00b883503850cc601083308a6f15ac2b486190ec214dc36d4ac183e60abc06b4abf8a6201a252fc7cb12e6409c82b8a5e90471394270882308c1060e13e8182957724d455bc14d12110d860c0837f06c2242255ac091199922961328fd08a8726543dd41838a86060c4524ab388fa0372558c46721d52abe2318571048e14943c24aa786ee298419d49e982f22a9c53089558f3225523fdc5c91fce0f4c3fd40578ad6015a0c7c18f13d1065e18782b5032d261e2318247130e03aa1a7c34f1221249e1ff8927112d2ab624688e48e93284c016848d09b61d223eac1cd0b961f52555c177154d1f860e587e095531d0c3a68658954f415c3a28a5e911304e41258776903b15ac40e86108f0b1184122866b05361a34191450b8f1e1772151c50b0f09026604c809d111100a61518028809301245534aa1853e005a54ec29f01912a6e14b829d04892a5e14c829f0489269681c89a48ab70e0c2ad48a3839e228a434c3d910d10e3e20a80dc86db0e3c24a836c93c3104c06e405f93c2017a377c2a30ddd281e0bb8c4c91ff1d1447f49f58bf21b7248dc5bf123616e24f3c17b2029247648e85b892f7138406e49718cd219bc2688d42893b127405d42e986fe05ec3e182e88e4705dc4c746fd8c66011a286c11f09fa1c8a19fc50d067e1bf233ec28301751246281867d092124d60c081368dfb152c37e40598ad60162451c5cb114513061bc84c0836717540d9491f8b9a401a485c377123d24162e49016817f12fc05f45f783ae17da089c54b0225140616685009143172c45043998ae60e62468c5cb13cd21fe49a887e918318f450348978b9e2342203c589080d21460f9897a8e5314ac4b84643855e1ca22fac571118116ae20e8b4c8a4b0b5432145238a0a27d2286c4cf10a110c62ea85aa85d718ec44b850d0d3e2f7c29289050b4a10c427d82eb09760d7c3e585f50a46242a548c6ab0ae2199c16d88c08a671a642998694951f1fcc37c89c2951b132c06e49c98d6a035a109c1d11391059e109823102ce085a545c58906d929960e68a64950f33240488cde832b0f6c0ca4a858a6214cc30b4a8388761092540c4c9088e03724e2c5d1138929b6034841f14d929ee0498ca294eb11a44d34211863e0842537c1770af7072c528455d839a15ea280c2410a021572536c40b01b929ae81c821894d314bc17b80e302311ece04a8c4c8e2b37047078181186d185630a87b30e291b1627d86c492471bd4646817918d5220e51984e701b9178e2e385e28ed71ea437c87a1204e172c49146ed84fa275c25480db0d3509ee3b5827b0b1e1bb234dc24508ca11840d0869b0b021122308c2bb0f9a220c0e1428184fa275c2c686110add09c6140827101ad299e12b825b01ad29960e78cba8b83095c2e04a6380760f6403a87a10e1a2a8a27bc2bb0529130627b84c08367081c0e081b300d529863c787450f0e3efc52fc15d14bb41c409b4a5b86ee27ca52bc83321b242aa486c1e51fda2432529c59102d929468028fc10775260e7df9014923f0d6c3d68fdd13051ece0bb81811ba90a2e48f807c817f029c1458473017e1eca527c0951b611bd662d8ea502f63a1230acc390dea30aa26bc61501690a9e26b82a70d75292e13c8a40900309342868179105e2002524c7a31fba26fa204c409071a0da2522c3dd01b9290e1bb83d0847b05e44c741a184921a6434b858701b5004e355856b0ada004c2df823d034129063768244926313942a5854708ca14c449841d988020762463cad31a8626a217cc6990d2a0be44634a3f864a252c2b6856b0fce08f42df4a39894e28d60948460946711942318a318942) (q (ReplayFast.packedGroup 6 0x1b444c08e651cfa285c1fa8e5b111b0ddc4d5488b9cce0fbc17589db111622347318e410b162a4c73d49db969a24ca446c88b05d6253c71b86d107de399c3e590271656396c50b8b1d1636276c721858b1119276e3e59027000a30a48558c50911b0dfc44689db1cf12c7671b8b1d129d2d362c58e42963b060458e496b83c6201e3bb88071769222e17583ef0b22390a175ce37129e1b44445896b142e3a0c5b18b671cca36dc1758e8092d7396c445894f1c6e399c2558e64911738dc36883ef1cce1624499888b142e001459b87cb1626409c4b5488b9cb60fbc445800f0b12399c4998fcf094e136c23083e506d2119c1b8833b0f12412c4a385ae91170fbc2c48e7d1c6e253c733888b18a92d060b98bb4929f1b4473b488d86fe2232455c3ed11563f92175c24d02f220045af82ea8cff19d433f894e964f17443e59027113d2c561fa8b26949317440e583d50e5d24e685a89390e8d222e1c1888b02011ca6247863f10251b461f785810da2399c394857f1cfa15fc2c08a49119624cc5a08e708da30fbc2c28e431c6e0fbc2c08e831cce15fc2c18b150da23994499898116262d340028c4e969b15fc73389330da2260454943bb87ea0eea58ac57f1cfa399c5248e5b0afe24cc1fa8b15167a119c549814f0b5d2d2e12b8b4984d60912395c37910721cac3c84b478b9a2a4a54acfdb20222a52524c5831cc91b462b4847f069a00b4509839f0b4e29243684b4588fe2c525a0c25317592cfe1c489728777053c2338b1481ab072c06a40518776072c132805101a92cf61bc89aa96731bbc0d34b3793023a0a59aca0f04f205c4599c1fd1582092253fc6b914fe0a841224ab7956e2112595cb2b1ced2cbe37c84909657200c2b38fdb1cca180c23385af08c2215e24689088fe71fcc7ec87450552215c09b43ef94960fba549c3f50ace40647ed8a92964f0ddc2e889ab86b61eb43ca8467209626ac23145b18ba216c2591c57720f52c864ae826287df2a241f7412f825e00ea2fac5cd0be909c61328270870b0fd41c289f2963f1e5c3c14acf8df2217a36ec63d1d01004e0028391002516be5678c5489630be412443ef8dba39c2140c27d09620fbc2d78280959f00046754939a04e40d243ac9d704fa0be20c1c183096209f432f828081a3073406847318e62444a36ec6dd0ff712a443a47cf87ea1e322fac1cd0eba3f0481d40fd81fa118a068c3d30b9217d423387fb21c21afc12580d08c031f3c30046dd9c861b747414729959e39ba36eca891c6e1b7449c87291302399c2e4897316261d14002896a963736b48558e6092d73134628883d18511ca636e8e37127215dc2b785c5142e232c3f88e68869b11fc1a68a1306a614a44b54639872215cc23f8639139e1ca41a949399ce224e42e28b0d163626045898b1d800a315258dce650ae611fc0168a13000a00242948c5519d613c40bb816306a60dc41a4873d0425285e23f8a13005a291450b4b1984ca0142452c8a500a12c5e0bb8ad8962b118c23084db091a247a252c4a514251b7636e8e5a9523024c6d646dd95121b72448c3d511212a260498db68dbb3a0c72186dd1ce2399c71b8b0d1cca12ac73b48cf87a62c9236ec8cf1ce2399c58686dd0b922a2236ec9811cca27c42ea86dd1cf92a2652c8e6694ab0f5444d4a53848a09244d9c2cf057a0c5413149818c763a02467ce671c6e39c446785b11ca1233e2e88e5090070f5452a47f182f2297a2d8c3d30ed607342d846dd87a61b4c25687a1091a3fe454484608b631cbc5b483bc828305e41bb814089570f4c1d3c17914c2226a028c2450492092c028439582ee234a193d057092109c61258722832302cc2d880b882ab1aac2b9858f13420e9c1ca815509560644138832715210e9e4e78a530c1e0e9a138c58f04e2035c3f884b68d2b25cc3e58fe50e8a1ef423388cf026d14ce2c7898080b3299c12340138b021aac47c801313660c5414b85330d2a016436e474187220fba0c1c4b103060a02175c1370e7a1d048138fdd0f86200c3e982ea94eb187c109467b891e29d2317c62f0cf62d0a589c17712ca1f2c7df9027162305748388038961f15d44784af78af2097456982470a4a25c24b3d0cf106521d6232846115ee259a1b0c36110ea2aea393cb430e4e04da516c585149505360a68138894b129425084950aee11fc522883f01b90b7e16f8a2d00dd0e8e1d18368961b129c3d747d98fb234b2585c57708fe00b4509866f0a52141c2784b0984f22b4a3dfc4690f7d025e0f68096960f11e44f2480d87da2032581c1e504491bb63768464921f243c7174b01820626b2413c45d104d037e06f8b011f160fdc7bc4b0187fe0fec7b44a8d8a522a32368c5290da1077e1fa81de8777072c1dd481589320372352c6a5102a099a4dac9b51c892bfe72d8afd812237e257dc091012a385257cc0911bc52bde3518d2c95eb129c095429981920a6482844198832430a579c8a12086227a578c38d08022ba2577cc6f194605e462f49e593ca1394231421185ea084415e49e188062782162c2d505892bb616b8263064a0782575c39f06a50e3e202838e95d30f242b6836a822f128c08b81289517138450d49d18ba60f241e5840312f523ee094852f1f9d216e47d8678825704ac05d462d9516216c7e7423b811e1aec18e82a10c59) (ReplayFast.packedGroup 6 0xa9c27383bf11560fb41b4865701ba0e341cb8c20854f1a9c47d854284e3178413890cc811b18ec6d0402f8b060db2015cac1179e00ac5c78bdd054e3f3c26d808d1d8a00bc74e408d97ba1d4c04642a780562b043aa8bcf171e0ecc2538b0d1f9e1184509856d09b6119c17d86a705d60f94828836904ca0dc415383f3012237221f9c17902ba1d3486b901106760fcc7b042a78122386a015cbcf15822e3c01589a5054e3f3c26d8ec7005e3a7a153c9a51f9e136c0468179121a2e0479d408d934a3e9479a802f909a0fca015cbcf0eaa0ecc0158be1142d00ae5e78b8f15820ecc586856d05f61a9c175802b0532129c7e78a3908c2136c00084671d562674678402b8766129c7e78a3920a202d423083e509b6000413a82a708ce0da436c802f005602342e6867f8122388a046c08d02f23d7c4ce8d30811b297c33f808c9533162486a4755979e2b045c78b7315322f7c5f08ecb17ba1d525efc3b311f52a665c78b7317ba2b045e78a990eaa3b2a5eec5cd1f592dce5608bcf171e2dcc5ef89a511a62f725f0c2fb0ada2c325efc3b3161a15b417d88fa96e72b045c78b7305322a645eecec90c7625cc1c48e9e96e72b045e78b8f15322694469c8d304ca09247e78a6920a126962e885cd1e75234e5b9863b12ca26944698fbf02f240cc7974b739e7a24347d34a99961a15b417d86a70a87129c2a180b48eab3ea43a9c90d1e7d049615281250722181c54c46399e7a18ec79f440787661d521b6c63906da101a14cc5cd1d8d03fe8598753094e00141b680ff09ae0a645b980c8884b10944d04bd783d62bca560caf515811b960c3864301ad13ce15d84f30c861b925eac1eb0f4d2e461548b909583225424183b317ba2b045e98ee517aa12942bb8985142611fc24ac49504752b061d984a7161a3f3c230858909b6119c5e88bd711f62b025ebcfcf17ba139c5eb4bdd894e26ea5edc5d505f523ee25384611f9e34b400288fa97af2c342c48bd1094e11847e7850309b640641f683690cae03741c68ee4915722ac80c4bd597a6285c7724bd39df62bc631d8efc947b0f5451e4ac18f9640647fc83ed06d20dc419d8ac11ac52b862e88c8483ef119c0fb4ac1911e3b7a316c4a70c5910960ec8424869b15dc1a6408f8ad2023a522c1a915c123ee25388fa8dbb11fc52242a3887e0a8a0aac6dd1ce1004e0aa8012854b160c15245e787ba179a0fec1fd15810cc6223833080af15fc02b433f899e0cfa0d0c1a108c9134e29484d28503160c14048278a06209a3fdc3f90ff528263388a089507175c44e49eb87ba2bc2070c50901c1128613e8a1880431754010442593d6160c21282a509422a0a212c5730b061092541ca83139d2f462e68ef88c23098c16b81be85f7433430882fb0f99101e2038882979f0ecc1f4476b8ba22cc43b54bcd856e299a57ac591149528ce31d8ec89107220c2718a3281ff00141b68af50a7203fa50dc4a7081d26162718984907f1f9c30d83030c2d120e25385830f5d03fe07f84e3143510964d089cf08fe128441f8424808702041b240218b1210742d582070ec201ac0e084450042010c2414bcb94ce09124f9c9f320092f265b88ccc978f334c0008c388ed71dac1de4b998122385a452c1cb114a2e625e2c0911be92f0e658863b195d2f060488de885bb2894118404b82220b74072804b0dd52efe1cb83688beb17d46ef4bb18aca2ec256cc17915b111561fa84548dd30b743744bbb8002143a5dcc093186508c608882309767024c617445592ca40647ee845506bd2ec62288baf88a611647ff4bab812637ba5d4cfbf204e19625d3c0d3007d2a562e883f5152a26c25d1c5cd15270eec5494b9397262e6e0bb8b1096d318cc0f04a4994922da45cd4ba181e21b125cfc5cb17332dac3a28b98973717444a387a10f52409c5ccc6f90fc113167fe84c481db1b940764ac3958618fc12947e9812637822aac7e90aaa04e25cbc0931bd52e560498e0893570fd42e689aa97270de44c64b918ba206da5c7c5891619239e2e489bb07a612344734b879e9e18ec7a84b8197020fca4edc9db170d2e362e48972919f17244674b8b8ae60d4a300c3ff03da18025c4c1cd12312e1e2e88a76970b18fc31e8d9e97070994125898e970341fc80a4b7f88d611a47054b7d800231ea093c1d1024e084a450c86311412d560e68b54809b01348604b5987fe250c5ac4b7b839624622d1c37f0b4506ce20b81b30cc90e6e1cd813e8ab705ec2ad4b7986f202ba5acc75f0e9a2d625bbc0911b812dd60d58fd894ef1d343af8a7696e70c5408c4b71800230c25b7c17714ad2db61bf834896d7172c4b949b18ebe1d340f389b11f752d9e70f88f91c412c463a1874d162101d60488df2803301d41bf801896cb07446654b6386f202bc5544b199632006a0d7c1cb035d2c66383873d007106be0f281ae9233273458c8918835f04144eb824b055204e482181ae96073ce45818d3496bb059c0e04b598b9e29da5abc1e70b9e40da0c5c5c7031527ce3a387bd13e52d560bb8a50922f173c0f3891696a7152c1f5490d82f224325a8c5cb13952d3e0e58fd0969b2a247384b2b82f20dfc55d907105192c76103859696372a241758e7093b74044370490f9c7e162c739488b921e0bae3fd8e8307de0bac4458e430b16164473389db129e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x249e19e835f079e0fb41e3491d96b60f1a455c8ab1d6d2436088827912c61ddc12486df031e2f3413148ab8ed622ac486840e8edb09e44d68249091a1db2486c36f09d2292c48648ab915600043b58883081d22ae4558eb6922b123455848ab8ed611ec45588fb081e13a4486c465091a203247dca4b04f20dbc35388d3935a258c0598499019122ae006840f009b13a402690c0914711ec755488389d203e62878462809b013407c89ed078e12641c7480d901a3a3223ac095111509fe31f8eca820f02cc05d80c7003a2afc25940238506041c299858f08ea2664011827f0222085223ac28308ea14ca129c253107111ee23d8ec68a47110c29183648f3b18ec74e447b88f63a7a3b6c2a9124d11ee3b5847b0ff61e72370c3f50dc21e8c7df876d03563eda3cec76b10ea3b2c5a283f50b9e28cc3ce487d8b1e0a0c2548a1890eb11ec75b485b891a26b2411c79f163520365ac8d608fcf09e408889df12c62e72289c50f0222144c16983530aa620b411843a18aee15641d086b312391aae31e8ec88a6316145078279106214c40b8899910fa085413182b7048514c6507827902222e744ef428f8b0221d408289d70d5e1aac147447b8ed60d5420783b3080e13a41f4877d08c61194016809708f60f8c1e38531084e048c21d83a30fcd1f661ff8bb68f5f0244719477d86de292a04bceb7012e197e32f876b9b96024c75f475584ca432a3a9c6631b91197e2e28407081d193e254827d0cbd025e04b864f1d6d1bd62fa8eb28db30dfc36c464f89ae193a376c5d30bd22274583897a88a30ddc228876487c301fc33284e507ba0f8457386728db320341ad464f881e174c2038ebe8c5b025473345f5812636fa04bc4d7012d16ee082827d022225745064503812624ba26bc0931b95133e2358fe4898f2ef41b244839322085a04bceb7081e3a342678eb109d21194246846308ce2a0c26384d7012e3b046ae8b591d2d025e28180971d4e3a642418914812f2d6404b4503934e356a04bcd591d1e0ddc04b44d789d211942468a8308c6002401683e3130e0f1c15483ed06be00143ca87991fba22547eb905709ae3b046ae89271d2d135e4b2808d14662c0c4f38c64898f13a4232848d08c6119c1f484d71d4a131c32d8c6089af0fa42748465091a118c2338a83098e269c62d837f0b75131e2748bbb08c50fa6274846308ca131c23d83e307d1133e7568eb31d763ae42678ea306ee135c62f817b09ee27cc74a44d7899e3a8c1bb800119de13dc74a81e71599133e0028c5f099e13dc74a44cf82f60dfc4f944a78b2615ba241cfdb14ed11465af8fe4881f38dc204c0911b950fa61c783c6874712a43764383890638aa19fc09516350cbe088864e86570f5422840ff83962a3a077c1cb036900ae31288a2804b00ac2538461004a104442d832b067e0da2012c02b004a0e0c01284a708c20e8c2324025894e1194230850308ce03fc0028001004a399c0018e0d1d6e349c0778f528657129c015841114620cac42d40ff894e0ecc232846101fe0cbc1d1c8fb09a634b2197c0ff070600aa07fc0ff094e1194230850307660fa44fb8005004a135c1754025894e00ac24080c7004a0e8a07fc4a708c2119c23284db07660fa407f802b065e032c47d8d2d099e134c4d28003200202446f98dbb0bea37d21c1c111147103fe1c183330c5a00ac00083831436129c1d9846108ce119426d832f01fe267467d43838766129c1c1840f081223ea316c3b3081f129c0158fcf08c2134c094cd2d022204a21c1c003094e119426d8001000a103c1d984cf070516ee37a8ea51d4e27cc74744098056118420484771105157e387886a8a8b28fc2df8a9b01ad150e238899c89af119457b839684e709a413986e4899f00ac23284610f5e140c2b682fb07ca13c41b486a32052134a252c0911bb912562b8847d04b619ba241c0911b71109604882ea871b02446e643839d9a1dac74241d98abe1a4207fcbd11dd902d61c1877c805700ac07f81d9099e27dc25384831f9e02d42308af709c20e321cdc0911a9d0db673e85451ced0cae1b484e5073504962a28f5e81ff00ac005836d005500be0488e6680570cac0ec802b1b1e0cac0ec802f00563ada017c32b03b200ac4fb8f95065627dc017832b01fe0cac09289f7084a23ec5f088c511a510962bb84a508fe284c36e8494824b0cac0ec84d6805f1094017812489af2bd40158eec83b307644f588231f9d133e82386a68803024470e432b88022c341b7832a883302446f6440789d22272200cb8f00563adc0158f910056363c2538b0d0ada103c01583e908020bec7768f8d1e4e173c48644018d4e414413284a708c2119c207802b1ea60f941b4837106761e1c7df90331dd90fce31d8f9286572c342b6835709ca138425384d7132a25ec195800d08022efa1dfc9ef0b750e5e23287d908c10db61cb836c81ff1624253841901fd02360468da2871b2654245402b80560e341cbc25d0006091c7e78a6914710e36015800b07660db625384610f761f14267862d06d10a9e31d8e26805f162401784a4805722540158d610056368c0158b8f080e0a9c2538b0d1f9e1184509856d09b611e46c0836d0b6235ca1b6c46108ce0bec353812b0002267466142a7880e2b041d9808d1fa62c4c82584a71f9e118426d84670a06) (ReplayFast.packedGroup 6 0x3ddc13d81f301fe105407f8585166910562c2871510523c6c3f98f7e81ff09ec0f98f4903e610547bb87151e363dfc07f80091a4510560f98f77082a07cc38a84dd9efe3dc4447828109b910560f984148c0707345474415927e10547bb87150c06000442046039052180a20acf77127e20a438a89730e8a024c20a493f9eee13dc04a8a9083e7279c0f9893f098e3d6c14080950da124fe418893e83e7131c4f381f311263d6a4f5c1e3038e2562449c281067d07ce2c88893050209e40f9819113aa001459c49e7898e076e2c8828103b60a442068be904f2258c59949db9f363e7c5eb8caa92ab1e3c4aa413d87b204f24e7cb3b061526fe2e58e9e93573c8479287d91e3922a6454864910e1269e2e485cb1e0126962e585c71ae1268e2e88f3c9287172c72848a7949a119222ac5cd08a9227e2e48ac290f3024c60d475987fe250c38e47338e222e9a060c181113e2bcc453873c80bf07344e180c100be1d6400a8a2680bf0ffc0f5805f13851bbe2e28316899b312c1bc8e52828f0dfc0c0814682e305c40c886ef019215242668732904b21e44128a9e934313a42e9889c933b17541ac499991f238024c8c1d107b600f24c5c5c7196500ae1ed81eb005508561928214927f164401285731342273c244893e81cb03946e249158b0a27c2438c871092117fe7ee85fe8dbb26fc1ae8c7f06f23c1a35dc465122a118a315c3790b6d132611d856e8417171c105423b88fe118423f85690dba18ac11d42db8aee11fc0168a13078622e41a986c905b6132418e86bb145d26261e18aeb12f525d678f8abb18f124363bb824b1346179615485e491ef172c3eb48ed913222ae0728eae91470a6444cc58b149500ee1fa803a88ab11543ffc45708b2247a3fec0911cd51a160728eba8a57039476341ff8c7e3d9a0cbcacf16d505961bc87fc822714ac089401f803e041e0ff8279176a1a140b2856d053a065a00fcaf5003d008e0728898803f007c01181070f6b2b9458d4739812a0fba083c01f067e008e0838739004519f60498e0c84c30fb4035401f84f6007c10ecf770317024c701401f8cfa007c1308b29003e098414c8a2d0ffe08747948f03119a0ddc0c581471a0606045be421d8ffe007c516826111da0a647cd8f5b06ee073431287b5043a000469747ff803e28b413082990cfa00144fe8f9b0f6a0dfc65546038f96409c4444261803e19f447b8261003e0a64516867d0b8e1ffc4518deb1e6623343018f0a8fff171c00f82990cfa18fc3e5902704f2092412286df04960af409b820916811fce13c817102de078c0b987f284c3007c33e87ff04c2025473d4261803e19f400480050ffe082c28982608fff007c14c867d0ffe228c04a8e4e9147171c42c887d812a232a3ffc67d001200142e3863f04c3123c4b28fdd149615b45ad82608f5f025473147158c7e3e0a301c46b0c0519f613d810784f2044408387e68cf328247d1458f8c7e38a21dfc3bf0b79144e31f8fac84df15745b2401f8b16007a011c02304dd082e2e58f3a803f105c105801f0cc9142638a87d51bc910566198dfd113e37820c7c18f01ad0f361bb8379193d09861e683c90a0a13bc297841482db0984337401f80d6007c0b644b389de10562a5841517b10a0e2a38551096604aa072c5f301ca1dac0128eb084ef0aec12390cd0dfe09dc14144d38ada0bea140c2bb1345060e1408182898f164413c889313223042141c25b14ce0c840ea895884df163c08882830cfa09bc5054485804a12121a1c5d70822052c33c881912b60da41a184d2864f142427542d9898e266a14cc0e505b2357c14c8ea70ed6228c4738eb4853303943b5887d11560a6416c8d5f0e9203940148dc50c221eba16cc0e51b8a0394014876b00821eba072c8ab07660394289876b0052220c866826504f23aac6b08e8d064e40ca072c0291156144c3ff876a80830aec2f081110dfe1de407284e313120b6419080408fff0fd41d98eab11060aec2f081110ef203942718a1d0ffd22ae4518eb68d27134434948a380521dac54184e9081d21d65da896303f9144e289876b005221d41d9887d168a1844441c40905d5184615d85e10dfe184243ec5130ed600a4360c2790492433436089ad12c602cc24c80050191144e204876b00520d5443e8513163521f61f48e36890b175c242482d86f20f547e547ff8ffe319a40ac3df144120362eb85e6890b13a43f7872d090a109a1cfc0dd073e148c1a9462b8996023a2f3c57708fe00b45098a8b0bce139440a44c3898641e4396862b084d1ffe1e988428dd3256c83c404b8bae0aec02587208a270aec40e80090222144c072850913151ace3e6879b0e4119ce0c280688a67175c189831f042e113226cc52b0ffe13ba23dc00902221ba21a2c38913b61e6458f402980523b1a18bc379135d00a60148e9e818f195c23c80c709321acc26c404d809a220a098c4a9050614cc098887c834f11e43394029915600a43b581a71d1a20343cb86e0834f22ac3b5847b149616147558b151d8500a645583f50ed60d5445181a7062e09e44868a1f04f21b7c12483b3057a18dc17a83ad12ea26b401484a300da20b4278846308ce0d120d3c76b034e22aa497c3791355069e0d38317952a3a320d3c7e7149609e43bb858504921b7c5298257057a0c5c17a81a712e9)) (q (ReplayFast.packedGroup 6 0x1ce2093c3d9024d05863e682bb03c6070c0e381608a47078c436451383060ff2284c0110c390ae60e982b901ad13762e58824868700941a141df8b9a077a264c3331661131e00f8aee8913009424443f387e63e52071c0e304890a9e1538e2882db15e40b644958ab2148a23bc6c7092911264d18f92881f09a437243fd918219e21eece89003f007c02f43c58afe20fa1c4c2a901450e162ea857700ba2c8c264436f8ba60c3a0b8c1711ac10d2e2bb8a98868b1a1418685d505f6208a18dc22520e623420b8c1710ed50c3e18d8096853b15fc57142818ba6161c2b7828113ca15641ee89d0850311dc1a589d08477104c83c4171804a05c47584215a0ae25520b8c1711d3e0a645ed840e82e30094060805f112a009475881a9042a15fc4df81711d6e174c4f8810d12e60e247464215804a025c0b8ce8d02d317441fb8344821b28cc765405f82d2017c0b88279042a3ab408685891481085602f8171004a23b20b8c05f114505a62258899021b017c342805f0045030614c88aa80bf017c44a889900be04340b880c102d21df40c98d811b3a363c524892f184e00046614193804a361a0b4c0c1021a0a046b9410d82e2030402f810d11321a9c0128d81145a09e44d6896304921b7c2468169100e1cf47ee8d8f1b0e36744928d9a821b064c060805f113206a435389a504f223ec000896304921b7c0b482a9176a05cc0868cc28327017c06086a704f226b44b180b304921b7c24c8169176a35cc15a8193019105c644c805f018205c414e81a90fd617643098a4b0eee002411d824b14ca023439d417191320a740b880c100be00941e28d691ae228b40028d6f070a307a0b8c0c100be1b046b540c191320302071c46108920682060c30f00be03040b881a91496038c1b7848d102e07f413c824905523e443c187910f2a409c7eb896b036d07f60f588a1138105c602f80c10502038c24681711e75038e13c824908ca038c4d64171861e0ffc02f80c10efa0a0440b8a2d02e23c34793888d1e6905c618789c10f22409c060805f04f2092415b877704961b7c1408a2d0efa00144ba8b45042a201a0b4c2f503fa0af2060c05f0d4e0c3c0b481710eda03020b8c1690352017c187815307fa28b4525827902e2092436f82bd05ea201c3a284c712aa2e6448744c7978a395a1fec6a70ed905a602f86a7061e05a426380c181823d8c4d6848d04f21b7c1248a2d07fa1cf43a28fdd12aa1e0c7c544c780be0c3c3538279135a092436f848d13821e4481383fd87fa4204403416980be1a9c42d830f098e05a45e08e4a898f27043c8902702d209e440382490dbe4202187c899061d03fe07f824487fb09e44b18b33100d0c3e02f8025061e3dfc0128a2d04f21ddc124824b0552131c7bd83fd000224d464e44c78e7e3f5c44b8f1a861f0a0402f86a7149609e44b1856d049207f415a830f10e90ff678d8d2303d601ec3d340c18d4e03021e2c6c100bd0c2e0128f48853b017c0b8c00511f50306002827911a5017e0608d9711320a74060805f02e209e47cf830b1e5905c60b880c105021ed214ec0c115ea3dda060c20b04f603040edc0931c5103060b881db053a03045618899102d030644c829d091e076c31f867102e203043ac8b94853b226431f829d07fa0f147bf43fd83b6131a14eca4b0b223c6c2c8863f02e213720edc89302e3226414e81db04f205a40b88d6c83b70a7402f81db07fa09e47cf830b948216141248f9b05520c2c36b43fd853a3cb40b4c5d709ee05a20edc90d053a076c14e84c71e21076e0ed8f768617218c44b429d913209ec284805f053a0ff418581a9134a21621fec27b07fa024c71143fd87fe173c48586030c7e14c214ec5e5012a024c69f84f71a7905a613c82950eee0ff4289829d02d1179613d85e501261fcc6f445e58a1202540498ded09ee232c3e0848f1b6914c65168fa88a1309ec28489e71b0d14264f387150a123df413c853104920aa45ea45319e320a043d7450993ce1c5428481a910522162284c9e70a1209e418c87770492095c3f48513850209e44bc83fd061e05a2284c9e700be09e404a8a4b0b0a09141258e6509ee20a478b87bf1e250f164028bd480bf017c7ad841500bf001402f4215842a098a0b8c77701ff0924030c24b0bc9017e44c80611b2e01840b8805f0a62276c796405f81fe01840b8805f145a09ec4ed88cd0789017e7358e4700be312a1e2c0910a1105c61408279001205c42b6877704920ff45da829d07890ff613c83fc82e309e40b8438586fe06041c243fd83fa0a7c0c8433f8ba23832030c00500c10c2e31f8da280c32264030426f812637b2030c27b00c1082e0498d4e8183205c50885671fb626aa030c30b01fe03046d1820b012637ac71087590e3a07ac1ff848d07fa2c04030420b8a26233402f8cb68183030431f830b134a187c0048a851111030618580ff0182024c31f8009041625cc3a2858504f205bc0b9826f02690306049863f0416159c7ed87d91876385c0608de8861709ec34582010baa0c2c3e6833e8d17224c07f8093012a1a2c27b8db48d17123c31f868a8fe7024c04a84f71b651a2e6a787c11c4510be5708ca081ff03fc57a8d8681ff226407f430b840217540e282b5014a1a2c2c5800903c210bc4288811061510560498df883e7024c66d40ff83e6) (q (ReplayFast.packedGroup 6 0x2c3c00183970246333418f8cce872f18ec69d4221800e0f5c3208017033a000c0fb805719fa18e46658967181d07de2bf85750332091c12282b704d6056c06b86330dfa16f426a8a7e833b0fe400b419984b21dea0adc14303321dec06b41239a36259c60c405784b20f5c01281230f8a015c3dd8a7f03ee000c1d440578aea15fc2b7825504b2005c003865709a2015c2dc85bf0c6618243038173033a264c0ad80d6824709641eb801708c6118427384e3091a21540fb83711502048c1ae83651fba1df44b241f78aea15fc2b783d7002e001c02b85b90b7e151400186090c0e07bc0b9815b8c6e0adc036815b0efa40e20b2c0250fe5047e38986f901f700fc037c0d310ed005e005802500de005c732407983a606644b44017800601bc03c8025025a088407d88f3023e175c0b28397002e15e444080af18a239e40bd87db14b5005e1cb8079052a0ad432185d705e2001c037802502a6093c2c9896d01ae074c4b4896f02a2005c0fb439780f22a0c003806f036607dc2bc907d15ed07de6288ce91cea156c6aa416580f2047c2eb8025044201bc07d88f3015e1f6c0b28c551cfa39dc0bd8a5a82cb01e408f85d7000e0884012806f01f623cc05787db0e9a05942b48c5519d627743c38e771fba1b620b2c079023e175c110802500de03ec47980af0fb6244462a81651b621ed46da41658c822a0c270800708e20f44415878707da3f743ab884b091a11843e283ea823f0094110806f01f623cc0038079023e12b47338ce9072e39d41ea8952823f399c3208397091a0d743c88ff907a216dc66240fb80de01e42ba83ab023e399c14a82f10c860ad407d8e80823f0eac03c857504c20884003806f1266059408f874d1fb6435c80883b106f220e442583f5091a07dc67343b1989e30341fa83b082cb39e46288ce907ea05921d5c0790aea0984110800700de19041d58e670bae240c59b8db718aa39f42388379062e2de4875882b0bfa1d34246815f0f7609944ca80b8875719041d98933072e12341d58e7d077633aa1d5c3171026313a110ce5b00df01bc3f540bd804a380a037c003044201bc03c83ab012202f4256cad30af2097432186c9100a25c205ec007187a335c70c837912aa05ec309870b04ca006c05e85a901710eae0488df31bee30c40bd8ad304ba0dfc13286430d221b243a387bd109e29c2110c00300f215d403780911bf208841d5829505e2190c15a80fb1c4d0eae2ba82610756047c3a690d7202212b44ee8c34895b0f543698e228757387c61e882d1c1508860038cda81f7097407d411f8aea2b4c12e8265048e190c0ae82b502e603ee4b481d313920b2a037c00300dd03c606b82b50eb101be0038079095a2bf428d8025075619040488cdb0b9e0bc42eb80fb18820de45bc87db1c3a01bc0bd86130b460b9c4578b430b4a1b9c110811f01e20a2427645cf9c0e0e5c2d4c48d1159146e1d9864101220e5c2468cdb07aa23a470e44ad800e190403c857504c22bf425680910a3631047068903054e171c18b451b8aea098471144ad8c820ecc1cb848d01220c7c1ea84ad1c450c7e605892f19a909862ea8a36836f0aa443b41a589221c4c4344079800601e20cac19912d2146c853806a80f301e4728841900f3009403c8e650fd601e60a981950f82173c7408ad304ba091c17982bd063e0c7416882d5052629c40d285a920ea171403c412b83ce2b4c12e8265048e3edc1548fe280f331541bc8805100e2b4c12e826504ea091c15482bd05a20b54149816d02e611e40ae8349051a01e43a6875b091a01cc7ed81b7025620e40f182610d4d201e73f8981062d173e32088070b9e315418b8805166d201e3208c5506f236dc73e88330f0e3f741a4884b02f6123473b83970aea1efa3e0c1951cb50cfe0f38b75126d065657e87c10122201440385c5067e1c7444e8e27032a2bda403c805000e201c569825d04ca09d412382a9057a0b4416a829309ea05cc233815d0e9a1d2c86b8fd70e2e21dc6054807987a0a9c18b47c1800e190404887c1100b0e8c25485870941156e4aa870b0ab51fce73287eb804a1f660488e028f830a9c0488c4119b6172c37247bf8ba628da11fc1fb047e01b23dac17b16851b7619e833908ce28ec1bc86dd18f11ebe0488e44808f15fc02385bf0c620ea23bfc77f1a811e9e0b48b87167d1dfe0488d508d2732240b48c2081fb1dfc07e468b8c763d9a245c8270d26122a1fdc80b08c90b7e2ec84a681bf1a2c1fd80df05be32623cac63b196d1df6046816907e51db631d8f828eb309d4124473f9f2a29547d442d9882e199403f849505b1107607c811109b628d405188270552153c37582e102d906562e9857f20e900560f381cf159a065400a8a5085bb04442d5841d05b91c762e78e228e2b272c5b581cf013e1c4c01f41f787aa251c0fb83368dcb433c4ee46d7812a36da363cae51ce11b064ff8a010ead18863ab862108821872359c5c91ea51a2e1fb83fb1e8918ae2e48f88857333046118d830c5636220e0c0110381075e0eb82b3037d07060e282b9038108565bc874c80df085403746799446320a338d0d7202203d230fc9cb197d184e10a86908c072cbc11240f587aa291c07a45e59e022d1c783430783ce23d20adc15d02b609940f183068b9b175c35945319f1218f47c943d985f6) (ReplayFast.packedGroup 6 0x9742bc8ad3048e002c13282a91eb605b44758fc51f3d05b62e987bf1f3608543484169800e000c00b809902d20c340958d2f1956005600a8f9e82d3000c00b812b1c2a3ddc7d08cab06f220cc3c38fdd109612341a4817b1f3606741fe892b12cd04ae00b800b1eb50266095809904dd04ae09580998132383404c8093002e3e2209ec3db0e2902660b4800b013237e409e816d12d22b4c14b825d048e0bcc1328003000e336c62083d503b2025470e815b1b6d05b6569825d048e0bcc16882bd04ba091c15485d1038e06d43af87110006001c66d8c4107aa00f4461895100e6353c1f68364827b005c70a40998126001c09e85d102d2005c0b680910306026467188cb07aa1c5204ccb4b15a6097412382f30552099400185d1002e066406b809912d205cc0ad822f03ba0cbc6608c231b220f540ec409995a6097412382f31696066406b82a9000617442bc8017038e148411c8237036a0b2c46f875f04361c440ca83d512a200fc1f680990a5a0c1a0cac83b198105b609e816904ba002c00b800315a6091c1798091032a0af472e8ce318960b4416a829302da13341ea817308ce0d243c38336832b005c0018ad304ba091c17982a904ca17440ca81c712d205cc14b815b03ba1b3c0ae874d21ae0cbc15c41958332005c0018ad304ba091c17982a904ca17440da875b0ebe3efc86b8b4b01ae20ec0ca88ef12d10656290823711be0ae209ec093000e04f42e8816904ba002c00b8195107635da0cac169002e002c0018c8b15b6097412382a9032a3d5437b82dd0bb106560bd900d05ba3d5a09ec0070016005c7a085d102d209746888adb0332091c41d82a9056e35dc11f8f551696035c0ca83ed027908fe00b8003191609742e8883b1aee2b4c132837f02f61a44146874d091a1c2434084808467060c7144169800e05a40058017046614c411f8b7f04aa2d446674255812605a211fc00b02d22eac119c5d1082a024c713863d0656336a0cec581094105a60038169002e3e820b4c00b002e05a47a585311c0a11c400b8b511a4905a6005801702d2235c00b819d1c2a005c23885130c1505a60038168836f11c47f289070286328a0cec0171eb505a600b800b02d23d2c2988f851a4a38142388b5082d3002c00b88d71c2a3ddc7ad8fa11a5e11c41ea84c5067a28a404883f70f0e1e241fe815513ae09f46cb8fdd1fae0aa4834886c82873dcc4b38f548257005c796412381220552081c09119c503d636380df812a2a2202bc09502a9011e66080931971005e0128007002e0664023881d17b60bec15d85e109e6134c86685c50bae1bfc12e81030c6e099406b800303a62564005814303c60c8411980b107f211843dd84670cae057c2de8fbf12ca0fcc046842907ee037a023c0170332001c0058057008d039e0ad8968808f000c00b81990d92011c01289010016001c07a846309ea136c0738eff1e1e33fc6f085431e2d039e00b80f503321b2427a8047004a24040058007004a3e040128f4907f21db470185671fa611c486b8fd701ce1bac1548fe710ee347207ac047004a3c6c2338047004a24040058017000e0fe407a80e704ba20ec6c340e7804a3e04012876d01ce187c6ba40f581f204444138a3481cf009453b884d167e435c691876d07e603d47a340478016005c0cc8007008e015e27484631262158c07384e908c6119420385d3004a01340588ad307f61f140b18427078d011e02b80471e1a205c0038f271e762a4c6854047802e0664003804700ae0674095825d15a615e4091412b88923c247918d090c72200a02bc02502a6067402b8579036e05a440b82df002e097412382b70332001c012823f02562d2c07c811101ae056c273819512d2108421e90a700cd04ae12e883b0256363211fc25d002e091c15b82a91696056c4b481c7165e06d20dbc01700ae09740018007134e20ec09581691af63d3420e8d1482d3015c003825d002e15e4569819d0332048e09186c912e1048e12e8247056e15e40018ad3033200942bf86c9128213d406b815b08f218cc4b485bd214e0ea42a584390db6187202bc19d00ae001c02384491eca048c7c783f3067d048e0918567168e435c80880f51a65048e69c83bb1f55015e0238449033a015c0038017033205a40db877d01f2044437584e709c6000c51a82b70622126406e812301ae07de12a8b4880af067400b805703ed05a668b8f4f02d235f407c86eb09b60e22091c40b047d011e00b8007004a1904023840709d2174c09141b7800e000c2b3901121ae0c5c4d78377079a03d460a4047808e190400b83d7036e0fe431c8f0d00060c7a0dbc04707ae001c0ce81b700060c7c31d83970e7e3ea465b878706ee05ec1a441b7833a011c00b8199000e000c1eb86410d163f4c7eb89650f863efc7ee87a7004a0eac1d881b70dd50ec63498d7f05d235e21d5cd1314f2346218fc56721ae0c5c4d78377079a2a9461c40478c82005c00380250aea011c27487bf0247118c1fd89310f8a058c1e3804d084d011e32083d7024606740238003063e18e42b38fdb21ae17941ed86dc863f0c7c2b390d720220eac18b80f516a211c461a43ab867e3d8a18fc63b1f5a3d9c00a8cb6808f06742ba8641002e000c0fb82550286011c110ca7f12961952023c57f004a16fc32b804682470f5c00382210bb2)))) (q (q (ReplayFast.packedGroup 6 0xa3c7ae43378ffe3d8a10dc015020a275c12582a900f60a3c095809315b23332040cf5b0352161c19b810504fa275c1678233053e020410d43378b0e0054082827d13ae092c154807b012a25947ec83ef1fba148a03dc07b1a350bde36f82f68103020417b431184ca086217bc2f70466031418842f7841a0bdc0334311857a035c0fd88de8437032410d849f0d310b6600a820500ea3a8c00a8a0484670eb438f82bc840b01d4102823300120c4416c8005065e0cdc049817b01aa2c5c61d4337800a0cbc049833718150cbe049858e85b33854002832f067e0b641b7817b0ff90dbe2bd817715ad0b66002832f05b20cfe609833782ee1f52197cd2f065e0b6616c8f9f14de32aa188c00506220cdc19f858f15b2005408980950da236c219fcc0b19b205dc31f87d4866f024c188c00506210cbe04888ca8623044c56b831116250c7e3688e6886232b9446542338012081403a830304650a0e00a8474846708cc00a84d684670054119888b000a044e088828305a6044c2754233802a2dda102c005040a06a4082827d13ae08cc12d89b7057a0eb40e48a9c85bf06a40ecc10513ae07644d94061820a01844eb4233800a16ea102c1a9002a0814119423b802a085644580150f3d081600a81d9820a275c08882cf1641075e3558ebe80eb075c11d81d900e906ae2e9807f082e199414e85e909ca13841968adf08f21184546808e80eb01d40268afe80eb3d2400a82df00ea26140008b4b022228d424684a30932032406e871f010609941b289c700cd01d67a4801505be08141888075130a0c0407c8111018e136c27380dd063e021c0e5836500ce0fb40f189c51ea501d603a80f909b60c7c0e581ab042a3d7218fcd0f0dc23452188c301002a095416f4075802a0bac03a81ab03962ad2180c01500190b7e57e82ea840b06a400a8153040a0b7c1d9836e85bf00546dd82df084a0bce0008985022228d4251849901ba020c53642df802a36ec04882eb05b7003412ac98501f2044427381a7047f03740438a6c83b300b423f8577047e07642f3856d0ba60b6c1d0898883b306a40ec8a13005a14a42bb847f02a6095416f84f1069a141c33385a70bb227c216fc57708fe261424c8529073d09562bb82de83b300540028009142600b4294848d0aee11fc0d481d904aa0bac278834d0aa211dc2838b4b0cce19bc06485b304960eb415e86db01ae09240fd82650c3a1c8c1f68c9d002a0d7c3c88091204e157409c423f802a030411f888304ab00240f741d9801207bc50b41d7847609540ec829703ae0bcc000893106020c1c7b180d51a350c1e03f84170cca13841f5843f0ab218c41e287ba85e70a5c17981d683b3095411d8303002a00140d483e914a60994004830707c22c4c0ec430784be0ae40bb8b4e86070ecc00a8153012e1fe40604255847609540eb82970fad0c064b9874506022b647af43019a2e333441e8d1285e72c4c4b98c9118621d1442442978d163d9212ac23b04aa005417582970fae024415342cb8eda3e0215cc3971a710a5e00a82eb002a10220ecc97303b2415c7db8c1684ab002412a425f8f2a32d212ac255000a03e40f784db0fae097c146c17703a5097e1f98bc30dc21db464d42558012005406081ef800a03e4088811309c628d422e849901ba29b42058495144a07bc0388353060615a42b58616847708ec3fd83a30c9e244211fc3b3002a054c04b829d018108ee3fd83a3002a06a41a7823384fa294a10ac0511a3508160148ea083bb024462041d99626035465941ab82f224b40d5880e82530924123868d04b61b24333411785ca12a406181170251075e00a8eaa83a707347e8826501fd07062e38e2282a315e412f819b02a106f62e48e0c836b000c0d9419589ca08ea0b6c4e907c6117a0b4c001185d052626d86ba802f005c6514143812a36d203cc1831a3d005e7cb8f991c1e18ec0a14015802e052400a807904ba15e45698247056a0abc06b89410d6a0b144d44149802e005412e8247055e041412e824715a615e44b882c50d9a1544463412b812637ca075c5470a5e14f407540df95aa2b7204cc2bb0385005e00a8017000e02640ca80f4813304ac00b816901be05a404c8149002a054c0eb82bb0b8a23143e681c3038208140b64149829200520b4c015002e0ff45398056813304ac00b809902d2037e06f862b0f963fe45728e671b5e2a947364169802e015e0aa805715c9026600a801705761d3c4628099029340e40a440998576190c1fe82fb0dfe02641908958825705a40058ad5025505a600a800702d2065632185d709e61c843e681d30602035c0b6c9f904d6432a0b4c12b00161acc00b8a03002a25cc82b8ad5029305240f18ff32199052615d814912b103ae15d80ea8133074c0de86a901ad005600a8ded0126005c7968015800e005201bc63d1c4d005600a809902da097401b830d02d21c74569824704ca0aa40ca819d8c7e08ca0cacb61061a24dc66a4037801605b412e8015013205a46fc8e0315a6000c1328c4106f20414714848f006e02540f281e71b6e353c16c8e2282db0054005816c82f7174c16c807f0cca2b1c2828185096505b60b48e2719b637e4234863d16a105a60498015800e026400b8d2f02d2002c7ad8015000632aa00ac30d002905a6001801702d2026465580171eee) (ReplayFast.packedGroup 6 0x18fc15c808501a2435c19e82c906760f3c208837115d10b260c18f94857300940c181748457008c041822b0fae0a360c1832e84ab024c61c422b810600940f2822a82af055c7cf422b8106074c01141e5800a3d6a0e9c28d004a32aa03cc07902e9008e04181d303ca0c3401141e5802a0c34012868483a7074c0f28023802a008a10dc0150a5507960e9801502e2020c2d5837103ca086c4bf84cf1b7d086e00a8eb7002a0f4c0b885ab06e20ce43c4904b08b21d420f2c08303a6079400a80091409079600a8171012a0b7444541d3810600540128ebe83530f6c11589908107020c3eb81d28107009c10e802700ea074c0d4821b0106361c0f2883b04960e940008c9c8107000404180af193a2d547bf40838002005464e81771ee2020c3ec82ea81072d2c0008985022228d424c84a301ba0324041871f11be09940f1815d131e1d2c1258fd71722091a10dc21b1b0e2dec691421b8436013411fc7d91cc9086e6918a491ee106a61658895035200540ec82ca83a7009c00a8eb080c316b4239402780c2009c3eb41ab90ca2c1204dc0911875010e0498c40804f01d402180610136009a09ec17b188104760498ad681370474000809b051a310208ecb93027a04745c480011836024460e411d972601f453b811c827b00cc000804d172607742d740cf81223132057c6ed0355009e03a8061004e010a028cf9b053a3e7a013c13d004e033c4f481d300a2021403e80af053a075e2008e7683a7074c53b8cc283a701f40e4ccdb012233aa03ed0d71fb613a42328463091a119c4934027827a009c042807d03a634c414e814102eb0cbc6974141802a0a3a03ec027010a04f44f48b93009a01f2042c75f0e861f8203ec07d0b5e02444d88cd480fb0a740424027827a05045c9804d004e01f402880af8466388a03eccdb012216ba013cb9313d219042e98665053a02bc1e7837506e6435c19e844b0e22015404281cb114a00f401f817500fa027c27e80270e3102160428ce4828305040e48051035f388c0498f9e8137026c0bdc0931955050686b85d30cca02bc1e78377067a0a7438884531c1e34a404f886a827b0ccc09e823f02823f6c10d85d303ae02440bd81af00a239f211fc7430ebe29dc3f08cc2843700540d48141080e294c13281af0396273409541af912a0ae20a0c3fd006e024c6cb81af1a5d04f609e810d0282005419981a903ae086c3a6804d14a609947db8233812239f210dcfdb02f60244105c3a3166d075e66d80511c4504f60d48015027905ee274846507f612340b1891c828319941e784170ba600540d4817b0e9a05042038a5304ca057c0f180710162076423082b908ce072c397417b8cca0f3c03f85050ba60ccc0d490d7067a119c0a08931080e118452980b1093208fa0a0c1a90279043600a83330019018600a8043076601d40d481530532025c2e9830f021a05c414c8665079e174c030856716f200045148c6308e230aa030c299066605c433283cf00fe141420b85d307d628a42a58561060e0d3c0308a52821b005408682df02e101862ac86310f760b24862404380c219f402187d700c2010c03a81411f122e4c0008ca0828338346938141039624646c741419a4e3e240488e67002a0ccc0a0800d04aa01447c841418a6203de3fd83f281a30f545d7406180861f5c03a80430b62018407b81411c2a163c0688e1c81ef01d402185b101ee018204dc17706f2298419d809b01422c6207bc0f707a6024c6cb81e507ee1a8207bc17b039a0f4c04980f7000232aa0bdc01502f6072c1ea809301220e9c4dc80f7063e072c02a87df10be0aa4123825b0dd505ee0498d2e806f00dc70a413d83b20ff2069ccab0c7a32d2030c061027a159c86b85b101a6183470a40d38126034a09ec5b107f9034e5528fa0810b02445e34043802a01d404280d302f61bd400a853b0c1a1fb41f68c5f1b8200540b8813d012233bc021888a82f7005414c817102a629641878dbf0dde024462e888b00020952069c085002a01d4069817b1d6600542fa417b802a159c86b860d1d7a2a946e0408581a605ec00a81d7002a0a640d480150f3e222c0b885c1020a09f44eb85bb0436096c15b808501ad075e13f8ebe82f700540eb40d3802a01d475b89bb07a612344e9801501a6000463340d3802a05c424886f90e260f4c6788603039e21dc01f8aa303c6034c03988df111501d603a811502f63602102c1ff1eb507ce81381f283a705e40e941f382f22974535417b802a2e240b8411580ea0452067c01502e205ec41d824b019e072c0e4c1f31a5d05ee1058d9682572254046411d8002309a08ac01502e2073407f81d304ca05dc4e6807b800a309a03ac075040a0b6403d8f4881031b7c12480bb13be045415e407b810201ec7ad811d025600040ff8abd16ae05dc4f1412b83fe346c06a8abc823b174c03f84170cca0474563804506ca19ca08ecf5b03fe2b1c0bd81e3001e3f4c7eb811d01262f2203dc0810352005417b8337020a09f44eb824b059e0aa4119828f00f6000454e85bb136e072203dc07b025605e456c8b571a290cde00a8f57020a092c1478f5502f241943ae42f78352041413e89d7158e0b3c11982f503f62a5c06b421b85ee0922040cf5b010207fc3eb40819eb62eac7ad8081043600044eb82a9066e3ee400a8c8f164e)) (q (ReplayFast.packedGroup 6 0x255c284408b913a022c0d7897a834322744bd80d10d6209b40d041af85e2195c4ca8030831731340488c38816f126413580b6827b04f40d7817b0b8a062c0d7c13d0122005404d8171027a06bc18681dd0b8a0c3c73283111cee24840028e5a862317142b2857f0ff227c472d80351d010c3e0ee85c505f50bde6cb84071aad04f600a809b035e0c340b881dd0b8a3104701813d1c2a00146fc89211c3a0a5420386a7112a1efc15782b505ee004406b86330a6d0bde1358960827b005422581af061a087409e81dd000a026c0d7804f02e217142b282f71eb6385401a89211f4227c47cd42f783ba171404a809305ed06be0d782df8b8e19fa119c1dd020e244a0d7c8c5013606ba113c265091a089a0d7c5c703ba39f424281ae813707742e382df046606cc187809b18a90c3e02581dc861313dc1a1423385be171c0ee8001060e0c2471185c5080e08ca184c1dd05be000418385c70612384404a804b1b650c260ee82df00020c1c2e38093061207720d1c50b0822052c27b881909de0da4297833103450c26048804b1cd50c1e1038417045201aa16fc1bd03ba0b7c3a782bb0607109402782ef81220fba16fc2df03b906ee4b781bb07cd0b7e2e282fb0122235216ec38703cd0b660488c2c854b0e2c02f41dd87ae17140ee85cb0832101c4a141dd8b960772146cbb318f50776137892a8317101c0ee8c5482870e3471c4107820e017a093cc73085e0a9203ac17902ee32b2009c583024e0a3416c818b0c7e050c009839100ea160c012836b00120fb4697812f825e084a0c5c14307222c4c03a41438286062a009c127000a004c1cc8ca08027049c2c1828d072201d400a81270026009401182dd119a2c4a16ec39100ea0b642b98583004a2c4c31f824f1f110b6600a81270026062c01280931f450a960118c84851b17144f8418b802a049c00980251c2a163c0028c41072201d40c58a750012336a0c5c1c1061a06f20a1c005004a05ea093c7410ae6160c244839100ea001401283fd02860c340938f891c2a3e846558b8d02ee20ba093c5730b0612240a1830d024e172433e4143854a1cd431a83250f01049e186867d072201d4011830d0b560a940028583002a0dac00480950c0e183c36887cd1a1632140938d7280eb005410d85ab02e1013e0c58093009e0a3419985890286172c03a41438316161c16c81431bd50b6614682df009e1624181818b05b215fc16e856d05de025417bc2fb1b6d0bbe2478b2b000a30ba16fc04f051a162416f833305dd044e004811285df37b470685d100e90b7e0c5809517b636da0a1cbdb02850b6616c85891c050b66049818a85931724443428d8b1604340c541db8126376a0c5c2c91c2a062c796892b0045040e17d8102831702445ed8e70809f013c7ad8415009f15fc0c58f9b05b2076c0c585890b0e013c2b28083119a3ddc146858903160b640ed8f7709563e22027c5870b12013c16c818b03b63ddc0bc856906ee1a5416f828d12550b7e1bb81790ada236417788ff08ce1e643c787dd076e16941838f87066a1cf20edc18b05b2005475f418b8316161c0ed40278aca009c466418b8b12062c16c8015009e16242bf858b091e0b7c17b8377142a43ac3c88467204e1ef418385c9012d0c1e81a81790496169434e8a2a85ef15fc0498e1c85bf15fc16c848f0c7e1d94011809305b90b6616480930b16373c16480930b12162c6e882c9012615fc2c58dd50592024c2c3858b1bb60ddc16c82c90b961cda16cc2c90126162c6e682c9012a024c2c58bdb1b4d0b262c58ef48573081c563428d86ee15b4429407781263e5a027c5890b0e15fc2c5804f002a11b403b828d1ba637446ea86631bb50a362c5804f002a0b242c5857f0b0e16240278077002a11b40498ee71de63bbc31d869f06ee290c7f287870f161f0c3e9859f0bb6194a03bc0150519013e15c804f05b2024c16f8ebf0b12161c2bf8f9b049a11c440080771ee90b7e0498fa085b3389c2c485870afe0b647078dc11c2637ec0bc869f06ee169439387dd0496415c188824485b316242c3857f08d20b646de87531b850b662bf82d91c390b766f38bdb149d0b6623485890b0e05e416c8aa71c010b660bc85890c5e0ddc70142b99bf2024c7ad404f8b16013c146cdcf01263b6a027c58b0afe161c2c482b9051a162c2c482b908da013c164c0931de1013e2c3857f0b16024c77983dd1dde18ec34f824d009e290a15ccab91dcd0a366ec8dd31baa19ec6ed422b81263bba0f3c96f0c3a08e431041d38796192c1e441cb90120f2a0abc58d0e4904360498ddc81ab024c61640d1892e0c2203cc9e508f20c22023cb690c35008e011822b010601e4068828d167e0434186828d008e035448b86f281ab000443c4047821a0a341868093008e03546a54047804a011a086c28d167e0434000828d01262c4c60d410d851a330c049832b1a89034603c8023010600945c48d9680f3008c041807901a20004146809316263102068c08300f2008c00081d280f3020c011822b00f203443eb4079804608ac086807912e61be43a287e10106009469740798106008c03c841106ce079c0e5815706d60dc404290d71191079e1868025002a34ac69481e7148a422203cc083004600941aa8079039602140ab88911f11055e01285830b12055c7cd40d188a6) (q (ReplayFast.packedGroup 6 0xb5c16781be80eb3bb40118f0e805b00b423f82e5000a002c09e88310632179c50b402d80ea15dc23f80251dd637741728005005a1184004800b18e6136c246849919f63a341b08ef701063bb41c68b451aca3be40f782c91c85020e2bb847f1312179a03ac015004a01d47018eb10106008c78d8005032632741258177043609940f9421ba19a10920f9c015131e3ac2041c02500ea179c2eb80231e3501d604181f300ea049e0028ca080eb07cc03a81f30106054c0028b451966017409341f38aee11fc2f383050f32118c1e18a13155a0d4a03ac21b0106054c002807503e6049a10dc083002a0014633408384360e140bb847f08c2118c24683050f320d741b88b8b079e020c1e185e681070c143d4847f08c6136c012808303e60c0c793438582ee15dc23f8023142612341b081f31e69086e23f8577060a1e6423184db0f52005410d8461091a24241ae8ec306e21efc5c58eb7079e0c0a182c305000a008c1c28aab190a01744068cb3168a32821c2c023002a086c1c28e9e860b108c2bb847f08c222e45a583230cda096c364406d840e01b430e83050ec10d46813831685670b941d187fb06a224420e1c5d50b2e070c1598010876f0e8c77443b581ae07540dd43b19dae021474643af88d218f419843ad86ee0d0a04dc3790d75008e04d8022822b026c08a4085813602121d5c09b0fe1020e04d8082802f026c00b43a181361b920dbc09b036d0e7e04d8a3c8737026c59e43998136265a077c09b01dd0e5e04d86008657026c1954395813629aa1c8c09b0d110e3604d87488717026c4e5438981363f921c3c09b10050dce04d839486df026c53a436981362c4a1b3c09b16490d6604d8946869f026c84b434d81363f621a1c09b0e6d0cfe04d88fc866f026c442433581361d920d6c09b03590cc604d8a28865f026c4b9431f81361f4218bc09b0f950c4604d8fd2861f026c2f7430381360ef217bc09b0bd50bd604d85ec85db026c2f840b7852a0abc15a85d7113a101c00085e9086206cc4bd80d70d4e265405b42538136094a175c09b099d09862b8826085d3026c39d42e181360c5a16fc1cf0bc50b7614c8e868563026c4cf4281813640da139c09b12ed08fe13680d68253017c001827b013609e457a86cb00be14fc5848da1025236546118d470c76259c0058d76825304a436a809b091e024c60d88b11a91088604d85668353026c4b2412980be2c245c2408d912a0232085c09b03a206a2046c10b000a042c094808d1ac904a6001805e811b04a40468da1002a05c46c080351a9d04a60858005025215c411f8261044209cc04d80251b02361c6ce8d8f1526330a139c001021508be06b89411795088611f85d708960e6c17b410b821608bc6b2410b8252009402f826904e616140c68575077e08841da8657088a042a117c09b045e023400a81711626309a117c025047e00540b88d87184e05dc5c98d8103e7284c406848d0326092c4c7813704ca1cf48668fdd11ca0d320c9c5e1161504a60c982811aca08bc44a82b103e604a404641f3813600540b88b130f9607cc61242b1800a064a117c09b045e0a060c981d78016017a0c9c1d71aca017c1398da10326000c6c087b104f6023404d83171fca11c460d427380be08fc1398ad283af00946c381d7002a05c41588d7902f20a043bf82b1802a05c44f48d9a83af026c011802503ae35a2140c01502e243345c185e082530094509802d101a14a41408497025213c41d7834c825315dc509847f057604a2140c0090aee284c23f88b9142e0b8486682bb104108fe04d81dd045f35940118d7283bb2c2402f41d7813600540b880231ace27a46b741d3802a2c246b241c1813618940e783db110906f604d845082db0bd4117821682d7024472141618dae38520a2c4a51c8504f63f3805e819709e41588259048502961f581d28137026c0b580cb0b8a07741ac80a51c86101c0da40cb813607740b58913020e061c3218269159502962e281dd0196041c04881c1014a04f413485f68197129404dc161028a06f404d82dd02ee07740b585c515520b7c00cc0cb0e12003c0d9800900ba0e6c04881d70032336a0b0c145013607740b585c505ba2aa40de8b7915f9051604d81dd02d6171416e8aa9037a2de40b08145080e396a0a2c16102d61714545823f1b6e07043f7814513c212640b6423f82c205ac0ee823f05d60134242423f82d606f40b081dd101a0b74140809b02ee171420383111d023a0c73b82e90e7a42aa0dec161004a08fc0de816085d7171c73e416195f6077416e8b4d013617140b042dd802a197c0b541bd82d61714203416b837a23144ce83d68137026c0b581bd8b923bb400a88c5037a0c3c18142d9804a0a960498ef484d7057c1258754846723fc4aa4201812a0716175804f07dd05ae0ee809b133a231209ec107014a08040e285110b160e1c216409b83ba026c09e8007020d04f604d813d000231ca04dc13d02d6026c0dac10d1de905ae04d81dd0b8a007c0c3800313160294100816b05da152c2098511139d05ae152858b014a0804176851105ba17e42fb816b0db5026e09e81dd052a0ad404d8233081e244a04dc5c503ba101c09e88990136022c09fc2d91885026e0ee81b50135022e0ca8295113a0bc4157808b0ab2100c4e8813f088611040188895018a) (ReplayFast.packedGroup 6 0x46c12583a512723132043c5d7080e2a0c078897b01a2068404d869b037623c413281c7125a281c7e8406981e2040c00a8d37014a023400680318bae0bc403185591442021c20287bb087e01a4056803080c72a0c27080f1002a0fac4bd875700c606ba052c295055e0ad454184e102060d542eb80f100aa02940878559048a089c3dd410f81e200540a9826315da0c9410b896e8207004c08780910205043e004812a8207040c0048cea8207001408180f1002a0a64019812b0026038c08780910416053618b8161204e05064338c50821f0244087412b8bae03c400a81530576173423d8532821f0554736886f062d040e00980e30206175c17d802d01e2005414c8091000a312c0bb83690426232c39e868f16da39a2081c02d0012175c08140e38126004e00980e31c1903960028c3881c7043c36b80f1002a039408780e30b1e06a47df85d7062e409c32c81530e421f341168c410096000429981e081c713dc08780e3149e0504078411b8b0209b435784b0821f033470a4013819a385471180f1002a0394071810f023603c470e8e291bf2004c3948e028237163c0d48fdd1c3a38a45d68e030b0605846208001073e336a087c10f0306380a087ce23019a115470a4107987a000466b40cd819a04ac0838e23188237e470680251c0600045d18cda819b061c09580f101c6005407282c9150613840668e1d1c4631047138571052a0ad415780011696031c66d80d712f602240fa808d004a380c36481d107b6038423384610cde1234125814d138103861ff83310236043a066c5d7030e009416c80cd133237fa066c1870bae0b645b380f1002a039454182c9025603341478e24819b175c47c8c3f16960a5407082af056a13a42eb88f91b6a138407880d70002031c66c897b011207d404686a703da0ffc17c81b9060610dc0e883db11b60334459430383a2237406688b485f30f6c17c83c1117a033447142f991c2033445d41f583ea0e3c03542d981c60e8c70d4187830e0b260838df8830f03c400a80e5030e04ac620819d0513000466d419d862e409c0e883db071604e432881ac830f190407880e3002a0a9c1478e1c825703c4083801501ca00947018df906f203c44c68b9a820f388c078801501ca00b4002812b054e041a0b0c36901e104ae07880050012038c00a80e50256175c3478e1c825700b40788c41022e05dc1b481610256260c39e41618426336a083c0f106d2310205ec0bd1c2a067470140e381e20054072817901c6263c12585e102c2041c078801501ca05e4071898f02ba415c0128e0312aa061c0168df8830f092c122827d054d038e71180f1002a0394083817920e204dc13282490e7a1f0c49c82e701c6189442385a10d3a19dc0c38df9000a31042d182890b1e0be42c68e02851337ec709858d05f1061e1448677006e19041c086a481c703c400a80e520e2041c0bc81370e8a099439e8fdd004a165470189551bf200b400282a71882215c071410781e200541d580e481e301f4083818704f225340784107820e01f2152c3512161064e15d84d303261de42a7841b064d08fe1bf8135156e1cf481387c3062e07f633a85a4836706cc000830683df000467c41c38bae0c1c045419b8bae22744bd81958bae41ec2a88479028a093c3df8461116e023a0b5c195065a27420a2c4790cda132c230410d852a0ad411f8244813713842b4855903dd01f604d803d00063a3201ec1451dca06d40128eeb00fa3bb43fd810d1df62d2c6ee80a919f60f5401e8a49070e02440e38ed70776390c0e18ef8821b06d40128eeb028a3b9403e8eed15e20e1c0868cfa828b001404dc1b500fa3bb40128eeb18e60524772802d1df60c146b2800919f605140058ddd022e3a345e98317204e427c0208ed680fb06d404d8e8d00fa3b942528e43009a00146b2816b18e501f60a2809b033602a467d84e9150601f41d8409b8136002c772409b828a3774049809b1de902a6054819a82d707f46ee40a980120434772403d86660a9423380a90e1e1e2401e8eed1bba0b2423184e902d502a61528467066600fc05481391bba1d0c1648fe921ae390c01e846309d23bb2152cddd067a1e2438790e10496435c0968fe91c86091c15d83b0815302a46ee403d9dca0f545d2833d0b6e12ec15287430e22404401f803d06b2146427e84330a2e14346ee87b908d63fa426f42a59dca0f5419e8467054a1c343d08ddd06b229f416442a5807e04e43d28ddc821b00040868c7283370c0c775409b804a3bac2748003013631ca013c44b004d056e0cd815a83cf17540f3413d862a04f2094c08d025107de02f8610821b043477a80071d1a37740fb81491dd907de0fe8d65012207da0a4c379029224120fec1fd1dda0b64775831307ee3b94049839b1de907f615282d91dd6024472184e9134211945418ef9091a07f476b43139bba0a94182c055005a3bec1cc889515e10c0e01281b483ef013472140f183ee03c217ec5d716c50616640802d18e9052e2eb841103e6052a032c5d700ca061483c42e58a7214d4215406380c608a216bc04f21a90b3e027859285933bd42358ee484630fac0e5421b8bae130c26c81f38eae256c2828b5283df122c4f241bf87ba0094743419386ca0dac223823082a3024c0028c2c827b0c4c17e83b881cf054415b80e68107))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc6868001190d02de80890d70bba0042059c317204e24f400c409d8272022e4f5815e80cb43341258265027227ac13940538afe2da430c4049852e09847af401981e2005401280c101e2005400883b317b6102458d401181e2005404e80b3002205c40d98298802302cc0788015003202dc0e185d705f6004419780310092251447f80cf01c9012605985d7002200c419780f1002a006405b81c311fe012465a8c19033a3252008c0b3002203c400a805303662252029c3a30021006600680b2802302cc2eb80f1013a004417e80650032012605985d7113a13a40788015001a0a7406281c303150066059800d0166175c078809d00220bf412f80150366022a008c0f10166004414b82a70bae00344a282fb013a0014024805304be05e42cc863b00323a0a008c0b30bae227427084e5052a021c15a8957001a2d2c06b801112de079c11c89e10a6e0652062c295056a17a40b58431033611e45338aae816703c400a8eb7018a3d4c059812681932c6c063c04103ed031670680b3018a09342388ca10002252469340b3816603c407b8368818b02cc7c940bb81220aec58d40b980820282059ce0d005a03c404e8f531726328400089e91f1a005405080ab818e0aec2f090cd130a261c12d827509ce03b453380dd0156067a052c2fb0143024458d409d804a3dc42eb82fb02c9022e05b808a806300c4078407987ee1e643d487830f2e4182032c23301e1014e02980911301014e0488e7e8093024473b400d81e20054006806502e20034032804900a60034012809d0025019627b807900c9027604880931cd5014e00680250bae03c400a81530096014c00081a30a66173404e8183119502760068053000203c400a81530bae00940d185330b9a004c025809d065e02844b783e703c602cc15a80a481670cbc82b87450dee02cc1328245049604dc0bc8ce500d23952059d03302b205e46a940a581e2054c00680530002175c01281a30026012c29980150b9a0cbc050896f013a02942a98c4907ce05b40f180b907da043c059836c817307cc83c40b38bbe0e74056c5c306520912050d0570e8a071c8588135027205e412580a10df640ca050cd530dee3682029c013001a03c402580250bae0c240508053065e1d1482b86590092018e0498c4a80a703c40a98533001a00942eb829505f60ad40318155119626f42c685c101ae07545ae8291081a147c24d8393065a048402940a181e20c0404ec0250bae03c427b8009000a022437b815711960da41d58c4c8113175c0788155065e1d1482b86590282303203cc0050611019601283090002052a006c0130122003427b8e64809303c40a985330bae005439087cd0b9a07542414031862e2ea40d4400d89ee0034081801301e2005414c803100920194000811c80cb03c41b482fd04090126032800d00f2000407881530a661a9c1aa80491506139407e8295056a2d2c04e80d7065a0754029406586aa003403c80f10062040c2eb808905e22a0c353806509ca000404e832d12f629fc3ab84390876170a04ec4991469022600980f1002a0a642eb83fd062e06a48138fbf0cb200040bd40798062003408180f1002a0a641aa85d70026000403c808907fa0c5c0d490271f7e19640bd409b93c6322a044c00d052a0ad4157809b064a095c5e5829b011215c411782c50cd90226006829501360ad41928bcb0536099412b8355020600c403c800101e2005414c85d702a6164c127808907960f3c111866b08ce02740f1896f038e24b47e881770f66131a04ec15f04e61d341b1820481130a542eb85250cd61b8c2438549106901e62eb881501e2054c1788a83052a25ec04d8657064a1b0403c859300ca093c23c8257155d01e635b85c280cb00540a9857d094d00c6006803107460192024c5d701e2054c5ae80490c9a1d5a032c079052a03c400a8299013609b4122824b05420a7c04480b912ba0fb4246806506be25bc378879081370abc15a83b48113175c83c881901b61a5a03cc0f10bae018c00a835500f21524082827d051e12bc35e80bb0c8a1a5a018c295055e0ad400683550bae03c40a985c101ae07544b781bb0002059c018806300f21524064827d032101e621386e880c7154c1ef81ca80630a5415782b50b82035c0ea85d7150603f4272805307be01e2006c031074600c454184e1001a0a5415780f10d92040c15a85d705f6004c00a8299009633ac04d8e5b1cfa27a417e83db1cee31542b88063045e156404481f5011a01dc070409b81e2175c17d804b0206005414c8ceb002639641ed81d100ee0cf48708789013a157a03bc1d10142027c09c887b10d501a60e8838b01420ba2025c091002500c600980930bae0bec4fd400d820603c400a8355006201a40258087014a15442a9800d12de08a457681e1165a0c9411a810512de071c00980f1002a0a642eb83fd0d720c5c0d4832f204e3f7447f90b100d60fb41ad83710b8601da006c08701e2078c190806501360032052c5d7039608c421b81f30e590036078801501660314006409b84ca09b41fe8272810f0abc14a406981e200540a985330b9a086a018c5d70026101c0488031011a029473e403181e22a0c009829500d2024415784e1020624c44fa85d7080e005414c8031029a260474180870ab22884202844300d607d40f18321021a) (ReplayFast.packedGroup 6 0xcc19980ad0167004479340ad80220a7479d829d08ca12342b8847d08f200444e0808d071e0f1c1ab82a312360fac2218661009a20c4123821100d5022e030801101160ddc79a408b87b6019c233833d0f12412c3c38fdd01160d6426d88a681170f6c0338467067a1e1c7ee806100de02b404588a6815b01840378011115a123404f846480cf0f6c03383390bfe1e1a033c06107b600441bc80670d7e02b464080f705da07440018e9a815b019c35f837706f20dc403083db002202b417681d110fe02cc1d980fd18fa000c74b40fd802203f403985d881fb004407e40b387b61afc05682f70c460bb40e8846300de004404580b301fb15bc48a857f005200540018c68816701bc04585250ada16e432e8246815b118c26d806f0fc640441ac80ad08c5019e030806f00ce1f8c80880b281ef1f8c808806f002203f2033c06100ce404407b40fd9c9a118c07dc01109b613a41ac8f2281ef01bc059c46309b60d64056c011013f027c728406780c201bc008874300ce17cc05680b3049624f427a802881672abc33740ad88c2123423184db00223934274891f1e45019e3a1837706f20dc403083db0022019c7988c8100063a6c0e88135127a0c3c0b9824b08c2188c056406786ee004479a801100de0de41bb80b30e8615c4337824b127a32140018066816731147248e4b00060a740e2409f802202ca045c0111e3e13a4724406187b601bc0e7808b00c200fc38887e311a213ec3af822510ee0b8c160881a80c3022c1ed806f0896027c46887e30fca435c37c833910ee0dd415f8060813f027c2804061813e13f4030408b839e0f6c037833d0f121c3c7eb87c9007e089443b88d105c60b343b7824080df022c0e783db00de0cf43c4870f1fae03ea037c08b00de0f6c225846708c2123407b8793067103de07b83db039e0dd407e87e511a203fc388875f10ee0aac04886c481ff3fa45d0803e81fb073c08f40f787b6073c31d834f0e66065a037c0f70262022c0e783db01fa32dc4ee83790f1221cc7eb806e81fb022c07b8011149609e4001858b01fe00a207bc08b01cf008c03e40e584a211cc380876881c3004444a827d0952020206ec1ef18e1036e1f887c701dd035e18a831d057a1bfa067c011019e3b4a068c0911c99033e13d8f38819b09941ca40c981921ddc13c87e70222257436f818e81930adc84540c7908a1d144aa40c586660044012844b1d2204540df40bd8c763b5205bc0251ba230b405b8dda81731fec0398ee30c763bea05bc63b05c102ce2748f2681473da40e08f6a80f307e410480d680cf0044014806702e101d600880251e1e34041d08c7880e71fec03a857915a60974123814500e625c416288c680e701d400180b70ff62c2400a8eed00f209741238579028a00b4008800715a609d45a5802501460af409f82d108ee0a4c16a81730cd216d427880dd08ca02c454384c900220094059820f14da01cc2608ecf1ba2069471e40b78d46128c51a40b38022152c17f861d07da102c0468a630285028e2bf800715a615e40cc815b01ce035c29082390b7a0ea421c854b05fe187203cc25d048e0aa400a802d1612000c00380111d9a373c6798c6b01222cc40518e3b09ba074c26d898505a501d644c807d005a01d400880231e1901d60088899004a112c03c80750156008c2d881be8157004404ec0251e3501e600880791e4e0274473808c813b01e40338b1b0117004420c40799132008c7768079004622642d8838280f3019c2d8817080cf00b417982da80933a140118e8e80830094775401980220094776809700463c044f48f1e8023012404680410e9e0ad410385d5089a00641308b1d17b603c400883b3002a1fec5a5832301ae0d04364823900ce01ac29b86a308160f9433384991565010600883b30092023407880150172033200cc0190092023407880110766005405c40198092023405980ab01e2006400883b3002a054c0668b1d038e0104002805d1c3230f408b8615047e3892020c041016637da024c08b019a022c0558019002203c403c83990e8a415c024809d20e20862045c0f1002a00441d9808b014102760788019206a012600883b30ff60104024802d054d022e07880ab002243341328079013a415c045409d8bc2092c05580190022437403c404181e202ac00c8011016e1784866824b04ca010404680790e8a415c04e4041808202de07880b700220ecc00a8424816f03c4055801913d202cc00880b706d20e1c083801304c22f1a05bc0f1015600644f480b70026098470e40b780220ecc3fd82a68167004400c80bd01e200541d980b316360da405b8091188200146fc40b7816e02f631d80f1002a00441d980b316361fec0488e28816719040788015018d02ae055802501e2005400883b301661f6458d40b381e2006400880250bc2433412582650e4602cc64e8001047a34844388f42816703c400a802d018d02ae07880110766005405980ab005a017406780c8815703c400883b3002a02ac58d80bd0189033e04880cc818b03c40088019004a0dcc7a48c9d00020e1c69140b7816e0882055c0f1003217841258723002a009402081f7193a000405540b3802203c400a83b304ca433458d80b3017b024405e40b3802203c400a83b304ca433458d8245049600640128369044202cc048801300ba)) (q (ReplayFast.packedGroup 6 0x3cd2039c07300b201140208035025a00441b480910a4e00046224073808a010401a8025002201cc033802d0ff218e41d58de680e701140248041006a00444f480730c7200ec79a4073806a0744022806f8022332c035c041006a0da4022801102d1019e02280111bbd017e02280111bc5016e02680450092009400883b3073201cc31c4059806a07440268045009200ac012801100b200044d0889500e6340431c839880b301340228041009200d401580250022268444a80730c720da41cc8c78809b00ac046403b804a0a74039402b805600d60228041002a004474f402b808a00d40088d0b0022010401d8005009a01140158015190201641b7402b83a20044020804d008a005401582a500b3076431c403b808a00447868049008a00d4008803a809b00b40208045006a0094008807300fe199420b89a1053a13841e783eb088601ac0f1820d03f6299c02c8bcb0a4a09943c2815f08ce1d3486b833d13690126008809d008b008c020c02900f900d602280e1000200940088073000e00240208023015600d47848c810c720b8201ac02500e6008c0558049006a00aa024c011004600a40248f0b18ea18ec1b440358022013462c86790069013600882e116de1e72020c009008a00940398007000203840148efb008201340148eed00b6315c0a48e8480b7009403980291df63bb4008805b017223dc766405b805200442d880bd0069013601480b71b9d0116012807f0bd225ec0578665082e03840148011008a01ac0f184990102099403e8011004618e4139402b802237b2014c899004b00ac02680110052008c01282991e1a2e4c6428001007700ec685404d804a00ac14c8011005a00a401182b30c720da4002802d00220c5c8138c81185e219c0048c0e805300a403e402b805201d2012c025005328b40144025802200940338f1a805300ac005805b004600a4015802d009a3bec06288f700b6008c014805e809b00ac0168029004a09ec165802500b623dc060402b805200947bf804d004a00ac02d80290002001c0608c9d016a3dea026c029061500ae01480251e9200940148d23004a00a47bf804d0052023402d802500563dea026c029004a3dfc01480251e9201bc13d805b0052009400880a9015a028c0268f7b01ae07040e783db013e0c8c23385410bc6138416587e515ee023c3a286f90fea3ac2051c06f04f6016c01480251ed23dbc05181cf07b6119c2a085e308c618ec3f28f6d0e8a1be457b80db018102b6012867107aa1f8c16f8f7a81530094691409f86ae292a037c0e700b5019e01280231dd5017e012863b076d016e012802900223c6a014c0670262019c03781dd00de017c014805b013e0a5c04681eb07fe049204fc06703ae01be033801100de00b400582790192294a037c067005201bc033802900b6022e0458b091ec9022e045864104f60a5a045c3111fae001c13c8249055221dc68d406780fa008c014405f80ce002c033802d00be00a414c8009062e0c448138fd701b634cc0e690b119a9017e1d18fad00ce00b402f406780b63d8a02fc63b1f5500a6008806700be002c0144075802a01f2033c05b00e9017e008805b1e1a016c033801100be09ec045863900b60044033805f0012027c18b90270152341c4338de88153002418b9027028e00440028c0f10ce30ba04fc27b0116004479b8f09000a18e40a38184811700440168f0c80eb0044786405f80223cec02f807d002235cc41b83ff0211017e0088f0d00220024685807d002205e46f687f71e4e02441f48e5080b7016c008805f1e69019e0088f3480bf017c01180a900ce01be486829880cf001c02fc03b1a62016e01d805b00be349c4948d3680bf00ec02d83770d7613a40e4405b800e0a644f4807d00b6019c1bb86bb000e017c27281a7063225ec1968a2080cf019c003829913d200441bb800101660f4c42e889b0f9e1e1c0678c7f0f86274c0c081fc80cf001c01182990b622434776405b80b6001c14c8001037a019c13d80110c72097c0e680c680cf27a477d405b800e0a6402d89e90151016e008827b000206f431d825f0302031c52b81cd1bd500fe1bb834f21ae0f4201dc06f07b600ec03081cf00b601d4033833d066e1e2431486270e1e3f5c551803f044a21dc4e182bf0bf607a4156882b05161dca02dc0610046073c01d83db00de01d4033833d066e1e243878fd7154600fc1128877043e0afc17182ad0ee21d8c88281f1086a270c02d878d01d1019e0e783db0c8e11bc238831b11a21f8c3f287110df200fc43b82bf00cd01d603081cf07b600ec0378b6b032e0e2c0d687130df211bc23886c3007e0894033c0f305c64272030c06100ce13a426d803b002201d403e801501160e1c0ce8e928117004479388a91d3d01d6030806709d200ec3208033002209ec31c8387033a01d40018e9280cf01bc0088e5080c3118c01d83db08ce0cf486b834f0022030c79f403b87b601bc0198333002201840338467067a1e1c3c48fdd209600ec72680fb01163c8c232848d06be0fb41e3816312be0faa045c06107b6019c233833d0f12412c01d801100de393407d803306ce143c6d0403b87b6019c233833d0f12412c030808b07660d641b3803b09b601cc0378033002235c407c8e4a811701840378011013e022c03383db08ce0cf43c38fdd00c2) (q (ReplayFast.packedGroup 6 0x207c5cd403f81e200e40bb8b1107da404428c40398022006c01280f1002a0d1200dc01101e200543b58045007e0de4078817700921cac41c825310861e443cc84f90e0a409c82b801b007204d40ae84bf050e192416180e4809303c4022803f00aa0de4029833909f206a439e80390c9205dc05f801b0e121c143a687910c0a05741ae82e7050a1a0c25a851d009101561bc80f102ee0d22029c17706f21e1c3c790d71fba1c1c7df874504420d7400d815d007204d432484b50a3a029c14386830586124c3ba8250808b00fc1bc80f1008a196c0bb83890e2e1eb43c3851d0e0e3efc00d860502ba12e414382e70d06012624982670e061eda022c01101e200543b5403f86f200fc1c4803f06f2115c875403f88a60de422782b0807709bc01d403d802204b400f83ab007900ee0088f2c80570f545d8832a80530044006804f0aee093a012c011043900763e681c703c609ac09c400b80220094078802b0016007c00e8ee918da3b3c743863f00022e7c67a401d802200ec005801f003a0094776802b01e200a401f863f1daa3a2c06e80450092295201fc011005200ec005801f003a0094776802b007e037411090d714aa01160028ee2807f0014008801f007e2762014c011004a002c00f803b005631c401483ad18d500a600880250016007c0a8802a8017009403e802b001600a45dc400b805600a400580950fce314a005c02b012a00ac01d802900161f9c1d68c46807700ec014802500f900ee008802b004a00ec00f80d4807700ac0128059005602543f382790a7e3132015c02500760132014c011005500960088015004600940148c7b1d2a00044668045000a3c0a022c0111a0601a46f64029804a00740088029008a322c0088c37002a02440898b1a808f005405d404580220792014c0111eee004401480150ed601140268011002a00040ba83d5074e3e6c02380551f3d011e008804f163a17543a7820705a2011c029841f12ad0156008800102ea0fd40a780771c2901360088caa808b0054188904b008a024458d82bb0e9e013425e8011194a0004695404d868e0d62022c011186e004402a800119a2088486b83110f921c3c0ef8a55021500a60088f88804b00740128029012a0106008801502a60fbc36882ce8053024c013c2bb0e9e004a012c02304dd007600e80250046009c011802d172d009e008802d1e55009600880251de600ac6544025804e000c01240278022007c0ed401d8052009c00e8041008a01340498011003e123c31f805b1df60d3c1d78fdb207e0f3c1af845b07da22fa02dc011003e0a7416e8c2d06223f5c07880011b9a375c66480ef0f8e036202cc093000630b2026c00300850116008803b008a31ba01dc0110075010600880411dce00ac64b4041802201046368045803e09e429f40418022000c00f8ab8803b008c00e8041005a1fa2020c011005a3c4200ec011004600740168f2c803b00b431f802300820884247863f1fb60d7c1f685570222266c1b281e3003a1c6c139404180462eca014c0110052008c0208005005a0a32020c02900460104008802d1e050106016802315a100a600880290077000c00f807c80530044014809b002203c401a8c6f18d218fc00588f718ad00d6008803a805300440148035192631c401dc00b003d00d600880051dc600ae001801e8053008c0208005005a3c2a013c029005600d4013803b18e2008c020c02d190500ee1d980970076008c0bc8045002201040168c7a808b00b463b40418c7e08847ed832f0e8a123c140835f03c60fb409a81c712de02544cd8c44807731b40088c6f0c7e0c7c3d582211fb60c443e4848f01e231a45628ac906860d7c1bd837d039a1f54174817d02fe166c2ce830f05ea0e4434382c709fe1532013c011005200ac1d98035012e0014000802d007601040138ef300463caa013c02900560ecc01a8097000a000401d802d008201141bb80271bb6037476a846b0676012686b8084804f008c01382eb1bd5011677480231e3101060088041004623341d54041802201047738ed119ee021486b886080830eb455c403f891e0cd201dcf67002200fc0118ed900763b6a01fc011005a3bfc01d8f02805b0044016403b8c7e123c19782210e8a415c7ed89d9004605e485a835f026a078c1f681c700e225bc6ef81110f5d00d60018011002a0354637402b8022007c0058003005630dc6548c97191600fc5848ca68057004400f8003025a140c012863f04423f6c50a89e2805300a4008802b005b0ae4006402b8022379c0498f288053008c008802904563752014c011003e000c53d8c38804b024c61f4019802a2c6a008c011009200b4015804500c201ba008c01900760134024803500560e6402c8045004a0044152805f13423c8a00cc049006a00b4015804500c20ccc020804d073204b401480250022006468289a10ece01aa016c041008a004402d802d00763c12020c035008200ac197874500b20e54838813a80b700ac0228041006a04b4012801100b6268402f80670ff2294c0668de680cf009402d89a100ce017e0158059008a00d400882a501a1016e0268049006a00ac1cc8059008a004402f82a51e4500ae015889500e90166015889500b200d4022812d0022016c03a807315f22c6a03ac0450092010401a80110c7200b401d8f0d13d2) (ReplayFast.packedGroup 5 0xda2007c011001e03c400a817106d200dc0fb800901220222006c0250076003400d802b01e2005401985d5002615b401682ef01e2005401985d504e20a62019c2fb002203c40168015006600fc0488041929e05541d5403f802203c401cc03706d100ce00880f1005a08ea015c02d004a15dc013801301e20054013829902ee00ac2b6809107de0aec2f090cd0dfe092c12d8265064205744ac8747038e04ca015c0f1002a0292013c01105ad006e0068025003600fc0088001004e280c0154027802200ec0788001002a009c75180390531009e019803b01e2000400a8027163a1d3c0e382af03c208dc11c806d04c20fb40d88f5e804f0044000803b01e2009c7a58f5707ea04ba013c03b01e200040098369004e07fa01fc02d0075006e01d802d0022003401d80f10002005400d8ea31a220da41028a0304ee037a00dc00d007603c40128001002a006c0ff816105321d3c04a82bb0081006e01d801b000203c400a8a0502c200ea015c03b01e2000400a83691d55006e008803b0002280c68d82770033025400c400d8016006c00640278076009c078401b802200ec0168005000203c400d8df1004f011c4eb401b8126006a00cc03b003203c200dc03b000a00040138922801b00ec016800b01e200545398b1b0022025456b40018076006c0068001002203c400a802b004a0a642ea82fb042900ae00880f1002a05c401080e30d0900060068043009a000401f802b01260a2201fc62d01262f6c0094001804a00fc02880f1002a024458d8bdb09a60aec00080f102a6178404180ed01d64334058873080a3004400080f1002a0084009809103262c6a026c00d01e200541aa8051001629cc0268a7301e2025400c405181e200540288053009a014c078881d09a62f6c2f090cd0496099411e80111f12365c7cd8f9f072e1e8c467405381e2005431f809516362f6c029845514e63eb2029ca731f29014607880150092014404a83ab129d014602480f1002a013658d8091007d003600880f1002a00b40b8800d009203d2006c0110bae0bec0068057002217cc2eb82fb01e200540168171008a009449082610a2a0142021c0430099012618b902701e201942f04039809e2f6c39c401b8076006c2ea80e30071006e00d80f100720054029817104fe012415d80990f9a078c101832f20ae057c132824315421c7a024c04901e20a0c01c40538022006c01c82fb10fa058200dc04901e200e400d8025002a16341ec40498036011401240398036009401c8045861a003201fc0111c2900e600880f1007200fc5cd8f891f36435c080403f80223e241e9803f003600942c1803901e2)))) (q (q (ReplayFast.packedGroup 4 0x540b8872300f5000601d8001003600647a984f715a90066008803b0002006c00c801d04090066016801b007603c400a800d02e2012400c402d807613dc015c01b00022b5200dc011001f00047ad4009802200040048f5b002200040048a03004a003c006801b1b0100761d98a730031006e00883b300760004826889f12fa29cc7b3400f801e024c008803b01e20034004800f01220004501801502e23d2c7ac8e5312760a92007c00f000200246f7400f8022003c01d80f1002a00340b880010012280c2eb803116e1003e01d8009010e004401d80f1002a00046f880950b9a36aa004c01100760034007801b003a004c0158009005a00143564009810e175407880150e421f34004879a805b0014614402b800a30d200ec01d005600ba00ec0f1002a05c400e80050022034c04882a5038e1c84031401d802200140498ca6803700441d9803b01e200540068171004a006c0098037009e1754197874520ae00b41f7801d013100b60088221202200b41fb833f1c2900b600880951a8d00ae078801503ed006e078801502e20ecc04881f7002203c400a8040801f004401d80f1002a00340b8800f002605840fb8122801f00ec006800f0022013c1d980f1002a006c0fb82ee803700440788015007205c2007c01101e200540b8800f0a62) (ReplayFast.packedGroup 3 0x9ec008802515a6002c1bc831707123fe44ee81aa801f0024006808b000100360088009002a06d2004c0110ed500160118001807600145ed8001005500160088001001e038c01d400180760014071803b000200142ea82fb01e200540228200800b00ec00080f1008a00540048b1b17b6004400280f1002a1a142f090cd049609943918caa8013004401d80f100020054025802102e20d2c04880370022017401e8e0e800300ec0788015004a00340048001005215dc013801301c6028400880f1002a05c42bb80270052134c2f090cd0496099411e80191f3e3e247cd83ff03da40cc1cb874b0e7a1e8c2aa401981e2)) (q (ReplayFast.packedGroup 2 0x44005804f02dd002e0018ad313aa001e008802504f604a4003800b06ee0de412a80168017004401282211fb60e241ae835b089e0ffc70881b71f39001e00883fc8003002400682790002004413d8ad307f90006000800d001209e41348007096e078c03c825904860aa41a64007801a00240078279000e) (q (ReplayFast.packedGroup 1 0x5401a81b48003003413c8001001e002400680030016062400380130939001e005818d15a6000c44c800680271644172813d0772032c08c400b8a7e) (ReplayFast.packedGroup 0 0x500fa0004008801e800304b400080090022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33335 : (runProg 6 (evenMask 217) (s33335,get4 s33335 0) p33335).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h54 h61 h66 h74 h75 h89 h118 h121 h125
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33335 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z3849,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨Z1187,Z5681,Z1187,Z1187⟩,⟨Z2004,Z6696,Z2004,Z2004⟩,⟨(R Z2810 u51 51),(R Z7263 u74 74),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z380,Z4948,Z380,Z380⟩,⟨Z1404,Z5828,Z1404,Z1404⟩,⟨Z2176,Z6826,Z2176,Z2176⟩,⟨Z3012,(R (R Z7487 u61 61) u125 125),Z3012,Z3012⟩⟩,⟨⟨(R Z723 u74 74),Z5323,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1606 96),Z6070,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),Z6974,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3337,Z7644,Z3337,Z3337⟩⟩,⟨⟨Z1005,Z5482,Z1005,Z1005⟩,⟨Z1832,Z6380,Z1832,Z1832⟩,⟨(R u113 Z2603 113),(R (R Z7136 u61 61) u125 125),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3619,(R (R Z7795 u61 61) u125 125),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u66 Z180 66),Z3876,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨(R u32 Z1210 32),Z5743,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2024,Z6738,Z2024,Z2024⟩,⟨Z2839,(R Z7288 u74 74),Z2839,Z2839⟩⟩,⟨⟨(R u9 Z469 9),Z5062,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1452 96),Z5869,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2226,(R (R Z6862 u61 61) u125 125),Z2226,Z2226⟩,⟨Z3066,Z7522,Z3066,Z3066⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5373,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1650 96),Z6130,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2408 48),Z7003,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3399,Z7663,Z3399,Z3399⟩⟩,⟨⟨Z1036,Z5524,Z1036,Z1036⟩,⟨Z1858,Z6436,Z1858,Z1858⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R Z7171 u61 61) u125 125),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3661,(R (R Z7831 u61 61) u125 125),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u66 Z284 66),Z4770,(R u66 Z284 66),(R u66 Z284 66)⟩,⟨(R u89 Z1281 89),Z5770,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2070 112),(R (R (R Z6763 u61 61) u74 74) u125 125),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2946,Z7421,Z2946,Z2946⟩⟩,⟨⟨(R Z590 u11 11),Z5143,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u32 Z1523 32),Z5974,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2259 48),Z6894,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u54 Z3175 54),Z7553,(R u54 Z3175 54),(R u54 Z3175 54)⟩⟩,⟨⟨Z922,Z5401,Z922,Z922⟩,⟨Z1750,(R Z6188 u74 74),Z1750,Z1750⟩,⟨(R u48 Z2462 48),(R Z7043 u74 74),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3493,Z7734,Z3493,Z3493⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5561,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1899,(R (R Z6492 u61 61) u125 125),Z1899,Z1899⟩,⟨Z2679,(R Z7208 u74 74),Z2679,Z2679⟩,Z3760⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4861,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1351,Z5798,Z1351,Z1351⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z6800,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2988,Z7458,Z2988,Z2988⟩⟩,⟨⟨Z654,Z5226,Z654,Z654⟩,⟨(R u96 Z1561 96),(R (R Z6026 u61 61) u125 125),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2326,Z6934,Z2326,Z2326⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7594,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z967,Z5451,Z967,Z967⟩,⟨Z1796,Z6336,Z1796,Z1796⟩,⟨(R u112 Z2485 112),(R (R Z7094 u61 61) u125 125),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3525,Z7764,Z3525,Z3525⟩⟩,⟨⟨(R Z1147 u118 118),Z5585,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1955,Z6596,Z1955,Z1955⟩,⟨(R u54 Z2744 54),(R Z7229 u74 74),(R u54 Z2744 54),(R u54 Z2744 54)⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z3858,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1191,Z5703,Z1191,Z1191⟩,⟨Z2010,(R (R Z6712 u61 61) u125 125),Z2010,Z2010⟩,⟨Z2817,(R Z7268 u74 74),Z2817,Z2817⟩⟩,⟨⟨Z398,Z4966,Z398,Z398⟩,⟨(R u32 Z1420 32),Z5837,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2185 u74 74),Z6840,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3023 u51 51),Z7494,(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨Z740,Z5334,Z740,Z740⟩,⟨(R u32 Z1627 32),Z6088,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2378 112),Z6979,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3357,Z7649,Z3357,Z3357⟩⟩,⟨⟨Z1017,Z5490,Z1017,Z1017⟩,⟨Z1843,(R (R Z6398 u61 61) u125 125),Z1843,Z1843⟩,⟨(R u113 Z2613 113),Z7145,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3635,(R (R Z7802 u61 61) u125 125),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z184,Z3881,Z184,Z184⟩,⟨(R u32 Z1219 32),Z5749,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),(R Z6749 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u54 Z2844 54),(R (R (R Z7292 u61 61) u74 74) u125 125),(R u54 Z2844 54),(R u54 Z2844 54)⟩⟩,⟨⟨Z478,Z5068,Z478,Z478⟩,⟨Z1466,Z5874,Z1466,Z1466⟩,⟨(R u75 Z2231 75),Z6867,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3078,Z7528,Z3078,Z3078⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5378,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1654 96),Z6140,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2428 112),Z7016,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3436,Z7667,Z3436,Z3436⟩⟩,⟨⟨Z1042,Z5537,Z1042,Z1042⟩,⟨Z1866,Z6456,Z1866,Z1866⟩,⟨Z2663,(R Z7190 u74 74),Z2663,Z2663⟩,⟨Z3670,(R (R Z7842 u61 61) u125 125),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z289,Z4795,Z289,Z289⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5775,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2076 112),Z6784,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2956,Z7428,Z2956,Z2956⟩⟩,⟨⟨(R Z617 u74 74),Z5161,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1533 32),Z5979,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2273 112),(R Z6904 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R Z3206 u118 118) u125 125),(R (R Z7565 u61 61) u125 125),(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨(R u66 Z926 66),Z5413,(R u66 Z926 66),(R u66 Z926 66)⟩,⟨(R u66 Z1754 66),(R Z6212 u74 74),(R u66 Z1754 66),(R u66 Z1754 66)⟩,⟨(R u112 Z2473 112),(R Z7047 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3500,(R (R Z7740 u61 61) u125 125),Z3500,Z3500⟩⟩,⟨⟨(R u54 Z1099 54),Z5565,(R u54 Z1099 54),(R u54 Z1099 54)⟩,⟨(R (R Z1920 u69 69) u97 97),Z6540,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u54 (R u49 Z2687 49) 54),(R Z7213 u74 74),(R u54 (R u49 Z2687 49) 54),(R u54 (R u49 Z2687 49) 54)⟩,Z3764⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z4866,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u89 Z1388 89),Z5811,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2144,Z6806,Z2144,Z2144⟩,⟨(R Z2994 u121 121),Z7468,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R Z667 u73 73),Z5233,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u32 Z1578 32),(R Z6036 u74 74),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2339,Z6943,Z2339,Z2339⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7603,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5464,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R Z6348 u61 61) u125 125),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u113 Z2506 113),Z7109,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3569,Z7770,Z3569,Z3569⟩⟩,⟨⟨Z1163,Z5610,Z1163,Z1163⟩,⟨(R Z1974 u118 118),Z6616,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u54 Z2754 54),(R Z7234 u74 74),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨Z158,Z3862,Z158,Z158⟩,⟨Z1196,Z5708,Z1196,Z1196⟩,⟨Z2016,Z6721,Z2016,Z2016⟩,⟨Z2827,(R Z7274 u74 74),Z2827,Z2827⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5014,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1431 32),Z5850,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2206,Z6845,Z2206,Z2206⟩,⟨Z3045,Z7503,Z3045,Z3045⟩⟩,⟨⟨(R u75 Z761 75),Z5342,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u32 Z1642 32),(R Z6102 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2388 112),Z6994,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3378,Z7653,Z3378,Z3378⟩⟩,⟨⟨Z1022,Z5497,Z1022,Z1022⟩,⟨Z1847,Z6410,Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z7152,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3642,(R (R Z7814 u61 61) u125 125),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4737,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1235 96),Z5758,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),(R Z6754 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2872,Z7405,Z2872,Z2872⟩⟩,⟨⟨(R u75 Z557 75),Z5088,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u89 Z1498 89),Z5942,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u75 Z2235 75),Z6879,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3088,(R (R Z7538 u61 61) u125 125),Z3088,Z3088⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5386,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1658 96),Z6160,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2432 112),(R (R Z7026 u61 61) u125 125),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3454,Z7675,Z3454,Z3454⟩⟩,⟨⟨(R Z1064 u17 17),Z5548,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1870,Z6464,Z1870,Z1870⟩,⟨Z2670,(R Z7196 u74 74),Z2670,Z2670⟩,Z3713⟩⟩,⟨⟨⟨Z293,Z4805,Z293,Z293⟩,⟨(R Z1330 u25 25),Z5783,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u9 Z2090 9),Z6790,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2965,(R (R Z7433 u61 61) u125 125),Z2965,Z2965⟩⟩,⟨⟨Z622,Z5189,Z622,Z622⟩,⟨(R u96 Z1547 96),Z5994,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2280 112),(R Z6910 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3232 u61 61),Z7571,(R Z3232 u61 61),(R Z3232 u61 61)⟩⟩,⟨⟨(R Z931 u81 81),Z5417,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u66 Z1758 66),(R (R (R Z6230 u61 61) u74 74) u125 125),(R u66 Z1758 66),(R u66 Z1758 66)⟩,⟨(R u112 Z2477 112),Z7072,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3510,Z7746,Z3510,Z3510⟩⟩,⟨⟨(R u54 Z1114 54),Z5574,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R u54 Z1927 54),Z6560,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u49 Z2700 49),(R Z7218 u74 74),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3771⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z4874,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1395,Z5815,Z1395,Z1395⟩,⟨Z2156,Z6816,Z2156,Z2156⟩,⟨Z2999,(R (R Z7473 u61 61) u125 125),Z2999,Z2999⟩⟩,⟨⟨Z679,Z5267,Z679,Z679⟩,⟨(R u32 Z1582 32),Z6050,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2345 u125 125),(R (R Z6958 u61 61) u125 125),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3318,Z7615,Z3318,Z3318⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5472,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1818,Z6362,Z1818,Z1818⟩,⟨(R u113 Z2550 113),Z7114,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3594,(R (R Z7775 u61 61) u125 125),Z3594,Z3594⟩⟩,⟨⟨Z1173,Z5649,Z1173,Z1173⟩,⟨Z1980,Z6632,Z1980,Z1980⟩,⟨(R u54 (R Z2759 u50 50) 54),(R Z7250 u74 74),(R u54 (R Z2759 u50 50) 54),(R u54 (R Z2759 u50 50) 54)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3868,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1200,Z5727,Z1200,Z1200⟩,⟨Z2020,(R (R Z6730 u61 61) u125 125),Z2020,Z2020⟩,⟨Z2835,(R Z7280 u74 74),Z2835,Z2835⟩⟩,⟨⟨(R u9 Z460 9),Z5053,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1445 96),Z5859,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u75 Z2219 75),Z6852,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R Z3049 u121 121),Z7508,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z774,Z5360,Z774,Z774⟩,⟨(R u96 Z1646 96),Z6116,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2404 48),Z6999,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3393,Z7658,Z3393,Z3393⟩⟩,⟨⟨Z1028,Z5506,Z1028,Z1028⟩,⟨Z1852,Z6418,Z1852,Z1852⟩,⟨Z2646,Z7159,Z2646,Z2646⟩,⟨Z3651,Z7821,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z263,Z4758,Z263,Z263⟩,⟨(R u96 Z1242 96),Z5764,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2061 112),(R Z6758 u74 74),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z2892 u118 118),Z7411,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5105,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1506,Z5956,Z1506,Z1506⟩,⟨(R u48 Z2249 48),(R Z6884 u74 74),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3101,Z7546,Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5392,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6178 u74 74),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2436 112),(R (R Z7035 u61 61) u125 125),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3463,Z7683,Z3463,Z3463⟩⟩,⟨⟨Z1070,Z5557,Z1070,Z1070⟩,⟨(R (R Z1893 u5 5) u33 33),Z6480,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2675,(R Z7202 u74 74),Z2675,Z2675⟩,Z3733⟩⟩,⟨⟨⟨Z309,Z4823,Z309,Z309⟩,⟨(R u89 Z1338 89),Z5787,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u9 Z2102 9),Z6794,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R Z2971 u50 50),Z7451,(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R u9 Z630 9),Z5205,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u96 Z1557 96),Z6008,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2292,(R Z6915 u74 74),Z2292,Z2292⟩,⟨(R Z3259 u125 125),Z7588,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5428,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6310,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2481 112),Z7083,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3517,Z7751,Z3517,Z3517⟩⟩,⟨⟨Z1127,Z5581,Z1127,Z1127⟩,⟨(R u54 Z1934 54),Z6572,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R Z2731 u118 118) u125 125),(R Z7224 u74 74),(R (R Z2731 u118 118) u125 125),(R (R Z2731 u118 118) u125 125)⟩,Z3794⟩⟩,⟨⟨⟨Z359,Z4911,Z359,Z359⟩,⟨(R u89 (R u75 Z1400 75) 89),Z5824,(R u89 (R u75 Z1400 75) 89),(R u89 (R u75 Z1400 75) 89)⟩,⟨Z2165,Z6821,Z2165,Z2165⟩,⟨Z3005,Z7483,Z3005,Z3005⟩⟩,⟨⟨Z706,Z5306,Z706,Z706⟩,⟨(R u96 Z1602 96),Z6062,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2359 48),Z6969,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3328,(R (R Z7629 u61 61) u125 125),Z3328,Z3328⟩⟩,⟨⟨Z993,Z5477,Z993,Z993⟩,⟨Z1822,Z6370,Z1822,Z1822⟩,⟨(R u113 Z2557 113),Z7131,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3615,Z7783,Z3615,Z3615⟩⟩,⟨⟨Z1180,Z5669,Z1180,Z1180⟩,⟨Z1991,Z6664,Z1991,Z1991⟩,⟨Z2796,(R (R (R Z7256 u61 61) u74 74) u125 125),Z2796,Z2796⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z3852,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1188,Z5698,Z1188,Z1188⟩,⟨Z2006,(R (R Z6700 u61 61) u125 125),Z2006,Z2006⟩,⟨(R Z2813 u51 51),(R (R (R Z7264 u61 61) u74 74) u125 125),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z383,Z4952,Z383,Z383⟩,⟨(R u75 Z1406 75),Z5832,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2179,Z6827,Z2179,Z2179⟩,⟨Z3015,(R (R Z7488 u61 61) u125 125),Z3015,Z3015⟩⟩,⟨⟨Z724,Z5330,Z724,Z724⟩,⟨(R u96 Z1607 96),Z6074,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2375 112),Z6975,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3339,Z7645,Z3339,Z3339⟩⟩,⟨⟨Z1014,Z5484,Z1014,Z1014⟩,⟨Z1834,Z6388,Z1834,Z1834⟩,⟨(R u113 Z2604 113),Z7138,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3620,(R (R Z7796 u61 61) u125 125),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u66 Z181 66),Z3877,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨(R u32 Z1212 32),Z5744,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2025,Z6741,Z2025,Z2025⟩,⟨Z2840,(R (R (R Z7289 u61 61) u74 74) u125 125),Z2840,Z2840⟩⟩,⟨⟨Z471,Z5063,Z471,Z471⟩,⟨(R u96 Z1456 96),Z5870,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u75 Z2228 75),Z6863,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3067,Z7524,Z3067,Z3067⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5374,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1651 96),Z6132,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2409 48),(R (R Z7008 u61 61) u125 125),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3403,Z7664,Z3403,Z3403⟩⟩,⟨⟨Z1037,Z5526,Z1037,Z1037⟩,⟨Z1860,Z6444,Z1860,Z1860⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7172 u61 61) u125 125),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3663,(R (R Z7832 u61 61) u125 125),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u66 Z285 66),Z4774,(R u66 Z285 66),(R u66 Z285 66)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5771,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2071 112),Z6780,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2947,(R (R Z7422 u61 61) u125 125),Z2947,Z2947⟩⟩,⟨⟨Z591,Z5147,Z591,Z591⟩,⟨(R u32 Z1530 32),Z5976,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2260 48),(R (R Z6900 u61 61) u125 125),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u54 Z3176 54),(R (R Z7556 u61 61) u125 125),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨(R u66 Z923 66),Z5404,(R u66 Z923 66),(R u66 Z923 66)⟩,⟨(R u66 Z1751 66),(R Z6200 u74 74),(R u66 Z1751 66),(R u66 Z1751 66)⟩,⟨(R u48 Z2465 48),(R Z7044 u74 74),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3495,Z7735,Z3495,Z3495⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5562,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1905,Z6534,Z1905,Z1905⟩,⟨Z2680,(R Z7209 u74 74),Z2680,Z2680⟩,Z3761⟩⟩,⟨⟨⟨Z336,Z4862,Z336,Z336⟩,⟨(R Z1359 u74 74),Z5801,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z6803,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2991,Z7459,Z2991,Z2991⟩⟩,⟨⟨Z660,Z5227,Z660,Z660⟩,⟨(R u32 Z1574 32),(R (R Z6028 u61 61) u125 125),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2328,Z6939,Z2328,Z2328⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7595,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z969,Z5453,Z969,Z969⟩,⟨Z1797,(R (R Z6345 u61 61) u125 125),Z1797,Z1797⟩,⟨(R u112 Z2487 112),Z7097,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3540,(R (R Z7765 u61 61) u125 125),Z3540,Z3540⟩⟩,⟨⟨Z1148,Z5586,Z1148,Z1148⟩,⟨Z1957,(R (R Z6600 u61 61) u125 125),Z1957,Z1957⟩,⟨(R u54 Z2748 54),(R Z7230 u74 74),(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z3859,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1193,Z5704,Z1193,Z1193⟩,⟨Z2013,(R Z6714 u74 74),Z2013,Z2013⟩,⟨Z2821,(R Z7269 u74 74),Z2821,Z2821⟩⟩,⟨⟨Z403,Z4981,Z403,Z403⟩,⟨(R u32 Z1425 32),Z5847,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2188 u74 74),Z6841,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3032,Z7499,Z3032,Z3032⟩⟩,⟨⟨(R Z745 u11 11),Z5336,(R Z745 u11 11),(R Z745 u11 11)⟩,⟨(R u32 Z1628 32),Z6090,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2385 112),(R (R Z6981 u61 61) u125 125),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3359,Z7650,Z3359,Z3359⟩⟩,⟨⟨Z1018,Z5492,Z1018,Z1018⟩,⟨Z1844,(R (R Z6400 u61 61) u125 125),Z1844,Z1844⟩,⟨(R u113 Z2614 113),Z7146,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3637,Z7804,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z185,Z3884,Z185,Z185⟩,⟨(R u32 Z1221 32),Z5751,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),(R Z6750 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u54 Z2852 54),Z7398,(R u54 Z2852 54),(R u54 Z2852 54)⟩⟩,⟨⟨(R u75 Z544 75),Z5072,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1474,Z5906,Z1474,Z1474⟩,⟨Z2232,(R (R Z6868 u61 61) u125 125),Z2232,Z2232⟩,⟨Z3080,(R (R Z7530 u61 61) u125 125),Z3080,Z3080⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5379,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1655 96),Z6142,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),Z7018,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3437,Z7671,Z3437,Z3437⟩⟩,⟨⟨Z1044,Z5538,Z1044,Z1044⟩,⟨Z1867,Z6458,Z1867,Z1867⟩,⟨Z2664,(R Z7192 u74 74),Z2664,Z2664⟩,⟨Z3704,(R (R Z7850 u61 61) u125 125),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u66 Z290 66),Z4796,(R u66 Z290 66),(R u66 Z290 66)⟩,⟨Z1307,Z5776,Z1307,Z1307⟩,⟨Z2083,Z6786,Z2083,Z2083⟩,⟨Z2958,Z7430,Z2958,Z2958⟩⟩,⟨⟨Z618,Z5164,Z618,Z618⟩,⟨(R u32 Z1534 32),Z5980,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2274 112),(R Z6905 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3207 u125 125),(R (R Z7566 u61 61) u125 125),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z927,Z5414,Z927,Z927⟩,⟨Z1755,(R Z6220 u74 74),Z1755,Z1755⟩,⟨(R u112 Z2474 112),(R Z7049 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3501,Z7741,Z3501,Z3501⟩⟩,⟨⟨Z1101,Z5568,Z1101,Z1101⟩,⟨(R (R Z1922 u69 69) u97 97),Z6544,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u54 (R u49 Z2688 49) 54),(R (R (R Z7214 u61 61) u74 74) u125 125),(R u54 (R u49 Z2688 49) 54),(R u54 (R u49 Z2688 49) 54)⟩,Z3765⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z4867,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u89 (R u75 Z1389 75) 89),Z5812,(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,⟨Z2145,Z6808,Z2145,Z2145⟩,⟨(R Z2995 u121 121),Z7470,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5234,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u32 Z1579 32),Z6042,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2342 u125 125),(R (R Z6945 u61 61) u125 125),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7604 u61 61) u125 125),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z984 u81 81),Z5467,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R Z1814 u67 67) u97 97),Z6350,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u113 Z2507 113),Z7110,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3572,Z7772,Z3572,Z3572⟩⟩,⟨⟨Z1164,Z5621,Z1164,Z1164⟩,⟨(R Z1976 u118 118),Z6620,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u54 (R Z2755 u50 50) 54),(R Z7236 u74 74),(R u54 (R Z2755 u50 50) 54),(R u54 (R Z2755 u50 50) 54)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨Z159,Z3863,Z159,Z159⟩,⟨Z1197,Z5711,Z1197,Z1197⟩,⟨Z2017,Z6724,Z2017,Z2017⟩,⟨Z2829,(R Z7276 u74 74),Z2829,Z2829⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5016,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1432 32),Z5852,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2212 u11 11),Z6846,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨(R Z3046 u121 121),Z7504,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z765,Z5353,Z765,Z765⟩,⟨(R u96 Z1643 96),(R Z6104 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2389 112),Z6995,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3380,Z7654,Z3380,Z3380⟩⟩,⟨⟨Z1023,Z5503,Z1023,Z1023⟩,⟨Z1848,Z6412,Z1848,Z1848⟩,⟨Z2626,Z7154,Z2626,Z2626⟩,⟨Z3644,(R (R Z7816 u61 61) u125 125),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z247,Z4741,Z247,Z247⟩,⟨(R u96 Z1236 96),Z5759,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),(R Z6755 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2873,Z7407,Z2873,Z2873⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5093,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1500,(R (R Z5950 u61 61) u125 125),Z1500,Z1500⟩,⟨Z2236,(R (R Z6880 u61 61) u125 125),Z2236,Z2236⟩,⟨Z3092,Z7539,Z3092,Z3092⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5388,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1712,(R (R Z6166 u61 61) u125 125),Z1712,Z1712⟩,⟨(R u112 Z2433 112),Z7031,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3456,Z7676,Z3456,Z3456⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5550,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1871,Z6466,Z1871,Z1871⟩,⟨Z2671,(R Z7198 u74 74),Z2671,Z2671⟩,Z3715⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4809,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1333,Z5784,Z1333,Z1333⟩,⟨(R u9 Z2093 9),Z6791,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R Z2967 u50 50),Z7446,(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨(R u9 Z624 9),Z5192,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R u96 Z1548 96),Z5996,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2281 112),(R Z6911 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3234 u61 61),Z7574,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z936,Z5423,Z936,Z936⟩,⟨(R Z1759 u97 97),(R (R (R Z6232 u61 61) u74 74) u125 125),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2478 112),Z7076,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3512,(R (R Z7747 u61 61) u125 125),Z3512,Z3512⟩⟩,⟨⟨Z1122,Z5575,Z1122,Z1122⟩,⟨(R u54 Z1930 54),Z6564,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u113 Z2719 113),(R Z7220 u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3773⟩⟩,⟨⟨⟨Z353,Z4875,Z353,Z353⟩,⟨(R u89 Z1397 89),Z5816,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2159,(R (R Z6817 u61 61) u125 125),Z2159,Z2159⟩,⟨Z3000,Z7475,Z3000,Z3000⟩⟩,⟨⟨Z694,Z5274,Z694,Z694⟩,⟨(R u96 Z1599 96),Z6052,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2346 u125 125),Z6961,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3320,Z7616,Z3320,Z3320⟩⟩,⟨⟨Z989,Z5473,Z989,Z989⟩,⟨Z1819,Z6364,Z1819,Z1819⟩,⟨(R u113 Z2551 113),(R (R Z7117 u61 61) u125 125),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3595,Z7776,Z3595,Z3595⟩⟩,⟨⟨Z1175,Z5652,Z1175,Z1175⟩,⟨Z1988,Z6640,Z1988,Z1988⟩,⟨Z2787,(R Z7251 u74 74),Z2787,Z2787⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3873,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1203 32),Z5728,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2021,(R Z6731 u74 74),Z2021,Z2021⟩,⟨Z2836,(R Z7281 u74 74),Z2836,Z2836⟩⟩,⟨⟨(R u9 Z463 9),Z5056,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u96 Z1446 96),Z5862,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2223,Z6853,Z2223,Z2223⟩,⟨(R Z3051 u121 121),Z7509,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨Z777,Z5363,Z777,Z777⟩,⟨(R u96 Z1647 96),Z6120,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),(R (R Z7000 u61 61) u125 125),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3394,(R (R Z7659 u61 61) u125 125),Z3394,Z3394⟩⟩,⟨⟨Z1030,Z5508,Z1030,Z1030⟩,⟨Z1853,Z6422,Z1853,Z1853⟩,⟨Z2647,(R (R Z7162 u61 61) u125 125),Z2647,Z2647⟩,⟨Z3656,(R (R Z7822 u61 61) u125 125),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z267,Z4760,Z267,Z267⟩,⟨(R u96 Z1244 96),Z5765,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2064 112),(R Z6760 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u49 Z2895 49),Z7413,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5106,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u89 Z1509 89),(R Z5962 u74 74),(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨(R u48 Z2253 48),Z6887,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3103,Z7548,Z3103,Z3103⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5393,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6180 u74 74),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2437 112),(R (R Z7036 u61 61) u125 125),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3488,(R (R Z7684 u61 61) u125 125),Z3488,Z3488⟩⟩,⟨⟨Z1072,Z5558,Z1072,Z1072⟩,⟨(R (R Z1894 u5 5) u33 33),Z6484,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2676,(R Z7205 u74 74),Z2676,Z2676⟩,Z3756⟩⟩,⟨⟨⟨Z310,Z4825,Z310,Z310⟩,⟨(R u89 Z1340 89),Z5788,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2104 u33 33),Z6796,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z2984,(R (R Z7452 u61 61) u125 125),Z2984,Z2984⟩⟩,⟨⟨(R u9 Z631 9),Z5213,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1558 96),Z6016,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2295,(R (R (R Z6916 u61 61) u74 74) u125 125),Z2295,Z2295⟩,⟨(R Z3260 u125 125),Z7590,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5429,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6322,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2482 112),Z7085,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3519,(R (R Z7753 u61 61) u125 125),Z3519,Z3519⟩⟩,⟨⟨Z1142,Z5582,Z1142,Z1142⟩,⟨(R u54 Z1943 54),Z6580,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u54 Z2736 54),(R Z7225 u74 74),(R u54 Z2736 54),(R u54 Z2736 54)⟩,Z3799⟩⟩,⟨⟨⟨Z377,Z4927,Z377,Z377⟩,⟨(R u89 Z1401 89),Z5825,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2167,Z6822,Z2167,Z2167⟩,⟨Z3006,Z7484,Z3006,Z3006⟩⟩,⟨⟨(R Z718 u74 74),Z5309,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1603 96),Z6064,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2360 48),(R (R Z6970 u61 61) u125 125),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3331,(R (R Z7631 u61 61) u125 125),Z3331,Z3331⟩⟩,⟨⟨Z999,Z5478,Z999,Z999⟩,⟨Z1824,Z6372,Z1824,Z1824⟩,⟨(R u113 Z2558 113),Z7133,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3616,(R (R Z7786 u61 61) u125 125),Z3616,Z3616⟩⟩,⟨⟨Z1184,Z5670,Z1184,Z1184⟩,⟨Z1993,Z6668,Z1993,Z1993⟩,⟨Z2797,(R Z7258 u74 74),Z2797,Z2797⟩,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z3854,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1189,Z5699,Z1189,Z1189⟩,⟨Z2007,Z6704,Z2007,Z2007⟩,⟨Z2815,(R Z7265 u74 74),Z2815,Z2815⟩⟩,⟨⟨Z385,Z4957,Z385,Z385⟩,⟨(R u32 Z1414 32),Z5833,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2183,(R (R Z6828 u61 61) u125 125),Z2183,Z2183⟩,⟨Z3018,Z7491,Z3018,Z3018⟩⟩,⟨⟨Z738,Z5332,Z738,Z738⟩,⟨(R u96 Z1608 96),Z6076,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2376 112),Z6976,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3351,Z7646,Z3351,Z3351⟩⟩,⟨⟨Z1015,Z5486,Z1015,Z1015⟩,⟨Z1837,Z6392,Z1837,Z1837⟩,⟨(R u113 Z2605 113),Z7139,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3632,Z7800,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u66 Z182 66),Z3878,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨(R u32 Z1215 32),Z5745,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2027,Z6742,Z2027,Z2027⟩,⟨(R u54 Z2841 54),(R Z7290 u74 74),(R u54 Z2841 54),(R u54 Z2841 54)⟩⟩,⟨⟨Z472,Z5064,Z472,Z472⟩,⟨(R u96 Z1457 96),Z5871,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2229,Z6865,Z2229,Z2229⟩,⟨Z3075,Z7525,Z3075,Z3075⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5375,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1652 96),Z6136,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2410 48),Z7009,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3433,Z7665,Z3433,Z3433⟩⟩,⟨⟨Z1040,Z5528,Z1040,Z1040⟩,⟨Z1863,(R (R Z6447 u61 61) u125 125),Z1863,Z1863⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7188 u74 74),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3665,(R (R Z7839 u61 61) u125 125),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u66 Z286 66),Z4780,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5772,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2073 112),Z6781,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2949,Z7424,Z2949,Z2949⟩⟩,⟨⟨(R u75 Z599 75),Z5150,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u32 Z1531 32),Z5977,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2261 48),(R Z6902 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3181 u61 61),Z7562,(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z924,Z5405,Z924,Z924⟩,⟨Z1752,(R Z6206 u74 74),Z1752,Z1752⟩,⟨(R u48 Z2471 48),(R Z7045 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3496,Z7737,Z3496,Z3496⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5563,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R Z1918 u97 97),Z6536,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2681,(R Z7211 u74 74),Z2681,Z2681⟩,Z3762⟩⟩,⟨⟨⟨Z346,Z4863,Z346,Z346⟩,⟨Z1360,Z5803,Z1360,Z1360⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z6804,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2992,(R (R Z7460 u61 61) u125 125),Z2992,Z2992⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5231,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1576 32),Z6030,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2332,Z6940,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7596 u61 61) u125 125),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z971,Z5455,Z971,Z971⟩,⟨Z1799,(R (R Z6346 u61 61) u125 125),Z1799,Z1799⟩,⟨(R u49 Z2499 49),(R (R Z7106 u61 61) u125 125),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3564,(R (R Z7767 u61 61) u125 125),Z3564,Z3564⟩⟩,⟨⟨Z1160,Z5603,Z1160,Z1160⟩,⟨Z1959,Z6604,Z1959,Z1959⟩,⟨(R u54 Z2749 54),(R Z7231 u74 74),(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R u66 Z87 66) u74 74),Z3860,(R (R u66 Z87 66) u74 74),(R (R u66 Z87 66) u74 74)⟩,⟨Z1194,Z5705,Z1194,Z1194⟩,⟨Z2014,Z6716,Z2014,Z2014⟩,⟨Z2822,(R (R (R Z7271 u61 61) u74 74) u125 125),Z2822,Z2822⟩⟩,⟨⟨Z404,Z5002,Z404,Z404⟩,⟨(R u32 Z1426 32),Z5848,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,Z6842,Z2189,Z2189⟩,⟨Z3035,(R (R Z7500 u61 61) u125 125),Z3035,Z3035⟩⟩,⟨⟨(R Z747 u11 11),Z5337,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u32 Z1629 32),Z6096,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2386 112),Z6992,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3372,(R (R Z7651 u61 61) u125 125),Z3372,Z3372⟩⟩,⟨⟨Z1019,Z5495,Z1019,Z1019⟩,⟨Z1845,Z6402,Z1845,Z1845⟩,⟨(R u113 Z2615 113),Z7148,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3639,(R (R Z7807 u61 61) u125 125),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z186,Z3885,Z186,Z186⟩,⟨(R u96 Z1229 96),Z5756,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),(R Z6751 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u54 Z2853 54),Z7399,(R u54 Z2853 54),(R u54 Z2853 54)⟩⟩,⟨⟨(R u75 Z545 75),Z5074,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R (R Z1489 u25 25) u61 61),Z5930,(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R u75 Z2233 75),(R (R Z6873 u61 61) u125 125),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3081,Z7532,Z3081,Z3081⟩⟩,⟨⟨Z883,Z5380,Z883,Z883⟩,⟨(R u96 Z1656 96),Z6148,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2430 112),Z7019,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3439,(R (R Z7672 u61 61) u125 125),Z3439,Z3439⟩⟩,⟨⟨Z1046,Z5543,Z1046,Z1046⟩,⟨Z1868,Z6460,Z1868,Z1868⟩,⟨Z2666,(R Z7193 u74 74),Z2666,Z2666⟩,⟨Z3708,(R (R Z7851 u61 61) u125 125),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u66 Z291 66),Z4799,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨Z1327,Z5777,Z1327,Z1327⟩,⟨Z2086,Z6787,Z2086,Z2086⟩,⟨Z2959,Z7431,Z2959,Z2959⟩⟩,⟨⟨(R u9 Z619 9),Z5185,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u32 Z1535 32),Z5990,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2275 112),(R Z6907 u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R (R Z3208 u118 118) u125 125),Z7568,(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨(R u66 Z928 66),Z5415,(R u66 Z928 66),(R u66 Z928 66)⟩,⟨(R u66 Z1756 66),(R Z6224 u74 74),(R u66 Z1756 66),(R u66 Z1756 66)⟩,⟨(R u112 Z2475 112),(R Z7051 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3505,Z7744,Z3505,Z3505⟩⟩,⟨⟨(R u54 Z1102 54),Z5571,(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨(R (R Z1923 u69 69) u97 97),Z6548,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u49 Z2693 49),(R Z7215 u74 74),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3767⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4872,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u89 Z1390 89),Z5813,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2146,Z6809,Z2146,Z2146⟩,⟨(R Z2996 u121 121),Z7471,(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5237,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1580 32),Z6046,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2343,Z6950,Z2343,Z2343⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7611 u61 61) u125 125),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5470,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R Z1815 u67 67) u97 97),Z6352,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2511 113),Z7111,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3579,Z7773,Z3579,Z3579⟩⟩,⟨⟨Z1167,Z5624,Z1167,Z1167⟩,⟨Z1977,Z6624,Z1977,Z1977⟩,⟨(R u54 (R Z2756 u50 50) 54),(R (R (R Z7237 u61 61) u74 74) u125 125),(R u54 (R Z2756 u50 50) 54),(R u54 (R Z2756 u50 50) 54)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨Z160,Z3864,Z160,Z160⟩,⟨Z1198,Z5712,Z1198,Z1198⟩,⟨Z2018,Z6725,Z2018,Z2018⟩,⟨Z2832,(R (R (R Z7277 u61 61) u74 74) u125 125),Z2832,Z2832⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5026,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1440 96),Z5857,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2217,(R (R Z6847 u61 61) u125 125),Z2217,Z2217⟩,⟨(R Z3047 u121 121),Z7505,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u75 Z767 75),Z5358,(R u75 Z767 75),(R u75 Z767 75)⟩,⟨(R u96 Z1644 96),Z6110,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2390 112),Z6997,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3385,Z7656,Z3385,Z3385⟩⟩,⟨⟨Z1024,Z5504,Z1024,Z1024⟩,⟨Z1850,Z6414,Z1850,Z1850⟩,⟨Z2628,Z7156,Z2628,Z2628⟩,⟨Z3645,(R (R Z7817 u61 61) u125 125),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z261,Z4751,Z261,Z261⟩,⟨(R u96 Z1238 96),Z5760,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),(R Z6756 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2890 u118 118),Z7408,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5094,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u89 Z1503 89),(R (R Z5951 u61 61) u125 125),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R u48 Z2243 48),(R (R Z6882 u61 61) u125 125),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3093,Z7542,Z3093,Z3093⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5389,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6168 u61 61) u125 125),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2434 112),Z7032,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3458,(R (R Z7677 u61 61) u125 125),Z3458,Z3458⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5555,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1873,Z6468,Z1873,Z1873⟩,⟨Z2672,(R Z7200 u74 74),Z2672,Z2672⟩,Z3722⟩⟩,⟨⟨⟨Z300,Z4815,Z300,Z300⟩,⟨(R u89 Z1335 89),Z5785,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u9 Z2096 9),(R (R Z6792 u61 61) u125 125),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R Z2968 u50 50),Z7447,(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R u9 Z625 9),Z5198,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨(R u96 Z1549 96),Z5998,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2285 112),(R Z6913 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3235 u61 61),Z7576,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z941,Z5424,Z941,Z941⟩,⟨Z1765,Z6294,Z1765,Z1765⟩,⟨(R u112 Z2479 112),Z7079,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3514,Z7748,Z3514,Z3514⟩⟩,⟨⟨Z1124,Z5576,Z1124,Z1124⟩,⟨Z1931,(R (R Z6568 u61 61) u125 125),Z1931,Z1931⟩,⟨(R u113 Z2720 113),(R Z7221 u74 74),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3774⟩⟩,⟨⟨⟨Z354,Z4900,Z354,Z354⟩,⟨(R u89 (R u75 Z1398 75) 89),Z5819,(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,⟨Z2162,Z6819,Z2162,Z2162⟩,⟨Z3002,Z7476,Z3002,Z3002⟩⟩,⟨⟨Z695,Z5283,Z695,Z695⟩,⟨(R u96 Z1600 96),Z6054,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2347 u125 125),Z6962,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3322,(R (R Z7617 u61 61) u125 125),Z3322,Z3322⟩⟩,⟨⟨Z990,Z5475,Z990,Z990⟩,⟨Z1820,Z6366,Z1820,Z1820⟩,⟨(R u113 Z2552 113),Z7128,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3613,Z7780,Z3613,Z3613⟩⟩,⟨⟨Z1177,Z5658,Z1177,Z1177⟩,⟨Z1989,(R (R Z6652 u61 61) u125 125),Z1989,Z1989⟩,⟨Z2790,(R Z7253 u74 74),Z2790,Z2790⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u66 Z178 66),Z3874,(R u66 Z178 66),(R u66 Z178 66)⟩,⟨(R u32 Z1206 32),Z5730,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2022,Z6733,Z2022,Z2022⟩,⟨Z2837,(R (R (R Z7282 u61 61) u74 74) u125 125),Z2837,Z2837⟩⟩,⟨⟨(R u9 Z465 9),Z5058,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1450 96),Z5864,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u75 Z2224 75),(R (R Z6855 u61 61) u125 125),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3052,Z7510,Z3052,Z3052⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5368,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1648 96),Z6122,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2406 48),Z7001,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3395,Z7660,Z3395,Z3395⟩⟩,⟨⟨Z1031,Z5511,Z1031,Z1031⟩,⟨Z1854,Z6424,Z1854,Z1854⟩,⟨Z2648,(R (R Z7169 u61 61) u125 125),Z2648,Z2648⟩,⟨Z3658,Z7827,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4768,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1245 96),Z5767,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2065 112),(R Z6761 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u49 Z2901 49),Z7414,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z565,Z5107,Z565,Z565⟩,⟨(R Z1516 u125 125),(R Z5964 u74 74),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨(R u48 Z2254 48),Z6889,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3104,Z7549,Z3104,Z3104⟩⟩,⟨⟨Z920,Z5394,Z920,Z920⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6182 u74 74),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2457 48),(R Z7038 u74 74),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3489,(R (R Z7686 u61 61) u125 125),Z3489,Z3489⟩⟩,⟨⟨Z1077,Z5559,Z1077,Z1077⟩,⟨(R (R Z1896 u5 5) u33 33),Z6488,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2677,(R Z7206 u74 74),Z2677,Z2677⟩,Z3758⟩⟩,⟨⟨⟨Z320,Z4828,Z320,Z320⟩,⟨(R u89 Z1342 89),Z5792,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2110,Z6798,Z2110,Z2110⟩,⟨Z2985,Z7454,Z2985,Z2985⟩⟩,⟨⟨Z634,Z5214,Z634,Z634⟩,⟨(R u96 Z1559 96),Z6020,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2313,Z6932,Z2313,Z2313⟩,⟨(R Z3261 u125 125),Z7591,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5430,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6324,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),Z7089,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3521,Z7755,Z3521,Z3521⟩⟩,⟨⟨(R Z1143 u118 118),Z5583,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1951,Z6588,Z1951,Z1951⟩,⟨(R u54 Z2742 54),(R (R (R Z7226 u61 61) u74 74) u125 125),(R u54 Z2742 54),(R u54 Z2742 54)⟩,Z3800⟩⟩,⟨⟨⟨Z378,Z4938,Z378,Z378⟩,⟨(R u89 (R u75 Z1402 75) 89),Z5826,(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,⟨Z2168,Z6823,Z2168,Z2168⟩,⟨Z3009,(R (R Z7485 u61 61) u125 125),Z3009,Z3009⟩⟩,⟨⟨(R Z720 u74 74),Z5312,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1604 96),Z6066,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2361 48),Z6972,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3333,(R (R Z7632 u61 61) u125 125),Z3333,Z3333⟩⟩,⟨⟨Z1002,Z5479,Z1002,Z1002⟩,⟨Z1826,Z6374,Z1826,Z1826⟩,⟨(R Z2574 u118 118),Z7134,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3617,Z7792,Z3617,Z3617⟩⟩,⟨⟨Z1185,Z5677,Z1185,Z1185⟩,⟨Z1995,(R (R Z6672 u61 61) u125 125),Z1995,Z1995⟩,⟨Z2803,(R Z7259 u74 74),Z2803,Z2803⟩,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z3855,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1190,Z5702,Z1190,Z1190⟩,⟨Z2009,(R (R Z6708 u61 61) u125 125),Z2009,Z2009⟩,⟨Z2816,(R Z7266 u74 74),Z2816,Z2816⟩⟩,⟨⟨Z386,Z4962,Z386,Z386⟩,⟨(R u32 Z1419 32),Z5835,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2184 u74 74),Z6839,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3020 u51 51),Z7492,(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z739,Z5333,Z739,Z739⟩,⟨Z1624,Z6080,Z1624,Z1624⟩,⟨(R u112 Z2377 112),Z6978,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3352,Z7648,Z3352,Z3352⟩⟩,⟨⟨Z1016,Z5487,Z1016,Z1016⟩,⟨Z1839,Z6396,Z1839,Z1839⟩,⟨(R u113 Z2612 113),(R (R Z7144 u61 61) u125 125),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3633,Z7801,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u66 Z183 66),Z3880,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R u32 Z1218 32),Z5746,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2028,(R (R Z6747 u61 61) u125 125),Z2028,Z2028⟩,⟨(R u54 Z2843 54),(R (R (R Z7291 u61 61) u74 74) u125 125),(R u54 Z2843 54),(R u54 Z2843 54)⟩⟩,⟨⟨Z475,Z5065,Z475,Z475⟩,⟨(R u96 Z1458 96),Z5872,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u75 Z2230 75),Z6866,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3077,Z7527,Z3077,Z3077⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5376,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1653 96),Z6138,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),(R (R Z7015 u61 61) u125 125),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3434,(R (R Z7666 u61 61) u125 125),Z3434,Z3434⟩⟩,⟨⟨Z1041,Z5529,Z1041,Z1041⟩,⟨Z1865,(R (R Z6448 u61 61) u125 125),Z1865,Z1865⟩,⟨Z2662,(R Z7189 u74 74),Z2662,Z2662⟩,⟨Z3668,(R (R Z7841 u61 61) u125 125),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z288,Z4793,Z288,Z288⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5774,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2074 112),Z6783,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2952,Z7427,Z2952,Z2952⟩⟩,⟨⟨(R u75 Z600 75),Z5154,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u32 Z1532 32),Z5978,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2269 112),(R Z6903 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3203,(R (R Z7563 u61 61) u125 125),Z3203,Z3203⟩⟩,⟨⟨(R u66 Z925 66),Z5412,(R u66 Z925 66),(R u66 Z925 66)⟩,⟨(R u66 Z1753 66),(R Z6208 u74 74),(R u66 Z1753 66),(R u66 Z1753 66)⟩,⟨(R u112 Z2472 112),(R Z7046 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3498,Z7738,Z3498,Z3498⟩⟩,⟨⟨Z1095,Z5564,Z1095,Z1095⟩,⟨(R (R Z1919 u69 69) u97 97),Z6538,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u54 (R u49 Z2682 49) 54),(R Z7212 u74 74),(R u54 (R u49 Z2682 49) 54),(R u54 (R u49 Z2682 49) 54)⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4865,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1383 u11 11) u25 25),Z5805,(R (R Z1383 u11 11) u25 25),(R (R Z1383 u11 11) u25 25)⟩,⟨Z2136,(R (R Z6805 u61 61) u125 125),Z2136,Z2136⟩,⟨(R Z2993 u121 121),(R (R Z7467 u61 61) u125 125),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5232,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1577 32),(R Z6034 u74 74),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2334,Z6942,Z2334,Z2334⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7598,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z980,Z5459,Z980,Z980⟩,⟨Z1808,(R (R Z6347 u61 61) u125 125),Z1808,Z1808⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z7108,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3566,(R (R Z7768 u61 61) u125 125),Z3566,Z3566⟩⟩,⟨⟨Z1161,Z5608,Z1161,Z1161⟩,⟨(R Z1971 u118 118),Z6608,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u54 Z2750 54),(R Z7232 u74 74),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨Z141,Z3861,Z141,Z141⟩,⟨Z1195,Z5707,Z1195,Z1195⟩,⟨Z2015,Z6719,Z2015,Z2015⟩,⟨Z2823,(R Z7272 u74 74),Z2823,Z2823⟩⟩,⟨⟨Z405,Z5007,Z405,Z405⟩,⟨(R u32 Z1430 32),Z5849,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2203,Z6844,Z2203,Z2203⟩,⟨Z3044,Z7502,Z3044,Z3044⟩⟩,⟨⟨(R Z749 u11 11),Z5339,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u32 Z1632 32),(R (R Z6100 u61 61) u125 125),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2387 112),Z6993,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3375,Z7652,Z3375,Z3375⟩⟩,⟨⟨Z1021,Z5496,Z1021,Z1021⟩,⟨Z1846,Z6404,Z1846,Z1846⟩,⟨(R u113 Z2616 113),(R (R Z7151 u61 61) u125 125),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3641,Z7812,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z187,Z3886,Z187,Z187⟩,⟨(R u96 Z1232 96),Z5757,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),(R Z6752 u74 74),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2865,Z7404,Z2865,Z2865⟩⟩,⟨⟨(R u75 Z548 75),Z5078,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u89 Z1497 89),Z5938,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u75 Z2234 75),Z6878,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3087,Z7535,Z3087,Z3087⟩⟩,⟨⟨Z894,Z5381,Z894,Z894⟩,⟨(R u96 Z1657 96),Z6156,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2431 112),(R (R Z7021 u61 61) u125 125),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3452,Z7674,Z3452,Z3452⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5547,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1869,Z6462,Z1869,Z1869⟩,⟨Z2668,(R Z7195 u74 74),Z2668,Z2668⟩,⟨Z3710,(R (R Z7852 u61 61) u125 125),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u66 Z292 66),Z4804,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R Z1329 u25 25),Z5778,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u9 Z2087 9),Z6789,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z2962,Z7432,Z2962,Z2962⟩⟩,⟨⟨Z621,Z5186,Z621,Z621⟩,⟨(R u96 Z1546 96),Z5992,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2279 112),(R Z6909 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3229,Z7569,Z3229,Z3229⟩⟩,⟨⟨(R u66 Z929 66),Z5416,(R u66 Z929 66),(R u66 Z929 66)⟩,⟨(R u66 Z1757 66),(R Z6228 u74 74),(R u66 Z1757 66),(R u66 Z1757 66)⟩,⟨(R u112 Z2476 112),(R (R (R Z7052 u61 61) u74 74) u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3506,Z7745,Z3506,Z3506⟩⟩,⟨⟨(R u54 Z1105 54),Z5573,(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨Z1924,Z6556,Z1924,Z1924⟩,⟨(R u49 Z2694 49),(R Z7217 u74 74),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3769⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4873,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u75 Z1394 75),Z5814,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2153,Z6811,Z2153,Z2153⟩,⟨(R Z2997 u121 121),Z7472,(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z676,Z5263,Z676,Z676⟩,⟨(R u32 Z1581 32),Z6048,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2344 u125 125),Z6952,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7612,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5471,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R (R Z1817 u67 67) u97 97),Z6356,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),Z7112,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3589,Z7774,Z3589,Z3589⟩⟩,⟨⟨Z1168,Z5628,Z1168,Z1168⟩,⟨Z1978,(R (R Z6628 u61 61) u125 125),Z1978,Z1978⟩,⟨(R u54 (R Z2757 u50 50) 54),(R Z7249 u74 74),(R u54 (R Z2757 u50 50) 54),(R u54 (R Z2757 u50 50) 54)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨Z161,Z3866,Z161,Z161⟩,⟨Z1199,Z5724,Z1199,Z1199⟩,⟨Z2019,Z6727,Z2019,Z2019⟩,⟨Z2834,(R Z7279 u74 74),Z2834,Z2834⟩⟩,⟨⟨(R (R (R u9 Z429 9) u11 11) u25 25),Z5028,(R (R (R u9 Z429 9) u11 11) u25 25),(R (R (R u9 Z429 9) u11 11) u25 25)⟩,⟨(R u96 Z1444 96),Z5858,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2218,Z6849,Z2218,Z2218⟩,⟨(R Z3048 u121 121),Z7506,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u75 Z768 75),Z5359,(R u75 Z768 75),(R u75 Z768 75)⟩,⟨(R u96 Z1645 96),Z6114,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2403 48),Z6998,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3388,Z7657,Z3388,Z3388⟩⟩,⟨⟨Z1025,Z5505,Z1025,Z1025⟩,⟨Z1851,Z6416,Z1851,Z1851⟩,⟨Z2645,(R (R Z7157 u61 61) u125 125),Z2645,Z2645⟩,⟨Z3649,Z7820,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z262,Z4754,Z262,Z262⟩,⟨(R u96 Z1241 96),Z5762,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2058 112),(R Z6757 u74 74),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2891,(R (R Z7410 u61 61) u125 125),Z2891,Z2891⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z5098,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u89 Z1504 89),Z5954,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2248 48),(R (R Z6883 u61 61) u125 125),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3098,(R (R Z7545 u61 61) u125 125),Z3098,Z3098⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5391,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6174 u74 74),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2435 112),(R (R Z7033 u61 61) u125 125),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3462,Z7682,Z3462,Z3462⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5556,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1874,Z6472,Z1874,Z1874⟩,⟨Z2674,(R (R (R Z7201 u61 61) u74 74) u125 125),Z2674,Z2674⟩,Z3724⟩⟩,⟨⟨⟨Z308,Z4822,Z308,Z308⟩,⟨(R u89 Z1337 89),Z5786,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u9 Z2099 9),Z6793,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R Z2970 u50 50),Z7449,(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z628,Z5202,Z628,Z628⟩,⟨(R u96 Z1556 96),Z6002,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2287 112),(R Z6914 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3236,(R (R Z7577 u61 61) u125 125),Z3236,Z3236⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5427,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1770,Z6298,Z1770,Z1770⟩,⟨(R u112 Z2480 112),(R (R Z7081 u61 61) u125 125),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3515,Z7750,Z3515,Z3515⟩⟩,⟨⟨Z1126,Z5577,Z1126,Z1126⟩,⟨(R u54 Z1932 54),Z6570,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u113 Z2726 113),(R Z7223 u74 74),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3793⟩⟩,⟨⟨⟨Z356,Z4903,Z356,Z356⟩,⟨(R u89 Z1399 89),Z5823,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2164,Z6820,Z2164,Z2164⟩,⟨Z3003,(R (R Z7478 u61 61) u125 125),Z3003,Z3003⟩⟩,⟨⟨Z697,Z5288,Z697,Z697⟩,⟨(R u96 Z1601 96),Z6056,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2351 48),Z6964,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3326,(R (R Z7622 u61 61) u125 125),Z3326,Z3326⟩⟩,⟨⟨Z992,Z5476,Z992,Z992⟩,⟨Z1821,Z6368,Z1821,Z1821⟩,⟨(R u113 Z2556 113),Z7130,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3614,(R (R Z7781 u61 61) u125 125),Z3614,Z3614⟩⟩,⟨⟨Z1178,Z5668,Z1178,Z1178⟩,⟨Z1990,Z6660,Z1990,Z1990⟩,⟨Z2795,(R Z7254 u74 74),Z2795,Z2795⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u66 Z179 66),Z3875,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨(R u32 Z1209 32),Z5733,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2023,Z6736,Z2023,Z2023⟩,⟨Z2838,(R Z7287 u74 74),Z2838,Z2838⟩⟩,⟨⟨(R u9 Z466 9),Z5059,(R u9 Z466 9),(R u9 Z466 9)⟩,⟨(R u96 Z1451 96),Z5868,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u75 Z2225 75),Z6857,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3054,(R (R Z7511 u61 61) u125 125),Z3054,Z3054⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5372,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1649 96),Z6124,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),Z7002,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3397,Z7661,Z3397,Z3397⟩⟩,⟨⟨Z1034,Z5513,Z1034,Z1034⟩,⟨Z1856,Z6428,Z1856,Z1856⟩,⟨(R (R Z2649 u50 50) u51 51),Z7170,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3660,(R (R Z7829 u61 61) u125 125),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4769,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1247 96),Z5768,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),(R Z6762 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u49 Z2907 49),Z7417,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z588 u11 11),Z5117,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u32 Z1522 32),Z5970,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2255 48),Z6892,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3158,(R (R Z7551 u61 61) u125 125),Z3158,Z3158⟩⟩,⟨⟨(R u66 Z921 66),Z5399,(R u66 Z921 66),(R u66 Z921 66)⟩,⟨Z1749,(R Z6184 u74 74),Z1749,Z1749⟩,⟨(R u48 Z2461 48),(R Z7041 u74 74),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3491,(R (R Z7687 u61 61) u125 125),Z3491,Z3491⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5560,(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6490 u61 61) u125 125),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2678,(R Z7207 u74 74),Z2678,Z2678⟩,Z3759⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4854,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1348,Z5794,Z1348,Z1348⟩,⟨(R (R Z2130 u97 97) u121 121),Z6799,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2987,Z7455,Z2987,Z2987⟩⟩,⟨⟨(R u9 Z637 9),Z5225,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1560 96),Z6024,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2318 u61 61),Z6933,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3264,Z7593,Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5450,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6328,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2484 112),Z7091,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3524,(R (R Z7758 u61 61) u125 125),Z3524,Z3524⟩⟩,⟨⟨(R Z1145 u118 118),Z5584,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨Z1954,Z6592,Z1954,Z1954⟩,⟨(R u54 Z2743 54),(R Z7228 u74 74),(R u54 Z2743 54),(R u54 Z2743 54)⟩,Z3810⟩⟩,⟨⟨⟨Z379,Z4942,Z379,Z379⟩,⟨(R u75 Z1403 75),Z5827,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2170,Z6825,Z2170,Z2170⟩,⟨Z3011,Z7486,Z3011,Z3011⟩⟩,⟨⟨Z721,Z5318,Z721,Z721⟩,⟨(R u96 Z1605 96),Z6068,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2362 48),Z6973,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3335,Z7643,Z3335,Z3335⟩⟩,⟨⟨Z1004,Z5480,Z1004,Z1004⟩,⟨Z1828,Z6376,Z1828,Z1828⟩,⟨(R u113 Z2602 113),Z7135,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3618,(R (R Z7793 u61 61) u125 125),Z3618,Z3618⟩⟩,⟨⟨Z1186,Z5679,Z1186,Z1186⟩,⟨Z1996,Z6692,Z1996,Z1996⟩,⟨Z2807,(R Z7262 u74 74),Z2807,Z2807⟩,Z3848⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33335 ok33335)
