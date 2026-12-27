import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s38427 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3375405) (lf 9076842996352382992396) (lf 2113540)) (node (lf 57727649128485) (lf 6198817663272125448220) (lf 8781713119864653971494) (lf 57727649128485)) (node (lf 40136939708425) (lf 7600896327959819272246) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445732885817342951584) (lf 891803996489564198) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112710479093899) (lf 3490145) (lf 8560181040999756775438) (lf 112710479093899)) (node (lf 3288719405) (lf 9372080982320913285148) (lf 1044946171204288562) (lf 3288719405)) (node (lf 8707854109071898132676) (lf 8043708269816829296716) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 111225898279995991998988336) (lf 1157552660871446598) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 116560313417860) (lf 8043492064049366286352) (lf 7305658335394219212826) (lf 116560313417860)) (node (lf 12416639145) (lf 6641611585233067819048) (lf 1126027458379677800) (lf 12416639145)) (node (lf 14832804037) (lf 725162012774154252) (lf 14832804037) (lf 14832804037)) (node (lf 139105067032763) (lf 9076437670186895654920) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1302559) (lf 8855193843688383250456) (lf 1062939679261081636) (lf 1302559)) (node (lf 17114325179) (lf 7600896322462261133356) (lf 17114325179) (lf 17114325179)) (node (lf 8389369947) (lf 141297310908438) (lf 8389369947) (lf 8389369947)) (node (lf 3178761) (lf 675616913275142156) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 693632410759413774) (lf 13221601413)) (node (lf 8560118009301034123400) (lf 6420223628153316507676) (lf 891820483057057834) (lf 8560118009301034123400)) (node (lf 128106595131529) (lf 9371900852629469298742) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500509225) (lf 17247387690) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43433863553039) (lf 3375473) (lf 1107963581578510350) (lf 43433863553039)) (node (lf 16174686377) (lf 9371720695450234617886) (lf 1108016358136594482) (lf 16174686377)) (node (lf 100949364644900102929465358) (lf 9150666037728258162766) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121131061) (lf 1107996569813041226) (lf 8121131061) (lf 8121131061))) (node (node (lf 117658348617879) (lf 7600878292670588829712) (lf 1044919782925025306) (lf 117658348617879)) (node (lf 32439015923739) (lf 7600878305864728363048) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967038151) (lf 891801246301208588) (lf 14967038151) (lf 14967038151)) (node (lf 114852675792889672121417788) (lf 747672308289945608) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 105014032031887) (lf 8043564126041450856472) (lf 9076689887159191650340) (lf 105014032031887)) (node (lf 1056817) (lf 9372080991117006307372) (lf 1056817) (lf 1056817)) (node (lf 14832738461) (lf 1157562553255018518) (lf 14832738461) (lf 14832738461)) (node (lf 3522833) (lf 7453223273088327909388) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110510650499205) (lf 3293511) (lf 9076536752677232869390) (lf 110510650499205)) (node (lf 90673421238059478307602444) (lf 8043564128240474112028) (lf 111058459639850) (lf 90673421238059478307602444)) (node (lf 120410282221707) (lf 8043708259921224646714) (lf 120410282221707) (lf 120410282221707)) (node (lf 1639378441600868396) (lf 141304022384682) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 1187857) (lf 3539321) (lf 891795194289405974) (lf 1187857)) (node (lf 12685058213) (lf 7527109338470707314718) (lf 1071964471239229508) (lf 12685058213)) (node (lf 5436465225) (lf 111061479989322) (lf 5436465225) (lf 5436465225)) (node (lf 17114800375) (lf 1126029660020228204) (lf 17114800375) (lf 17114800375))) (node (node (lf 1270046982769180699) (lf 6420169582758764707864) (lf 8707908122574102265882) (lf 1270046982769180699)) (node (lf 4094124061) (lf 7600959370658021179432) (lf 4094124061) (lf 4094124061)) (node (lf 8120901657) (lf 1157515273717448718) (lf 8120901657) (lf 8120901657)) (node (lf 140204578824415) (lf 1044909887320375304) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1319057) (lf 9150404799263056248856) (lf 891803990382428198) (lf 1319057)) (node (lf 2105505) (lf 8855337970971087274030) (lf 2105505) (lf 2105505)) (node (lf 14967070879) (lf 1157536165243994138) (lf 14967070879) (lf 14967070879)) (node (lf 3326235) (lf 882782497342308364) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13624270987) (lf 3457359) (lf 882783596854001678) (lf 13624270987)) (node (lf 25841409253391) (lf 9150422815860589019164) (lf 1126035154961088554) (lf 25841409253391)) (node (lf 100344827939109294114947084) (lf 7600977402648716738632) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438094895) (lf 137449758998578) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7674638256168252850316) (lf 5829855753602429288464) (lf 7453376400973216923670) (lf 7674638256168252850316)) (node (lf 135801968320663) (lf 9371864810638310735902) (lf 8781695125257353756746) (lf 135801968320663)) (node (lf 14027399313) (lf 882794046778015752) (lf 14027399313) (lf 14027399313)) (node (lf 113643749955258445145505848) (lf 6124949611188743929864) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1286173) (lf 8043492068447412797464) (lf 8781397866791225835556) (lf 1286173)) (node (lf 16980091053) (lf 9150666016837537234984) (lf 16980091053) (lf 16980091053)) (node (lf 12765696389844770185242) (lf 1157554856136638478) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 3195139) (lf 1044909888126124040) (lf 3195139) (lf 3195139))) (node (node (lf 30239724216359) (lf 7600977376260437671960) (lf 7453367402570055188518) (lf 30239724216359)) (node (lf 116561924366468) (lf 8855419035764380090414) (lf 116561924366468) (lf 116561924366468)) (node (lf 663585) (lf 882795697723179044) (lf 663585) (lf 663585)) (node (lf 3162407) (lf 1107962482066341900) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 872488965) (lf 3506477) (lf 9076870017950147264524) (lf 872488965)) (node (lf 97318121824421) (lf 6715326497336932417564) (lf 9076870032243798425638) (lf 97318121824421)) (node (lf 99135754527527676485877768) (lf 9150422830154240180278) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908903) (lf 1157552658723962918) (lf 1908903) (lf 1908903))) (node (node (lf 112711552868493) (lf 3211625) (lf 8560199055398266290190) (lf 112711552868493)) (node (lf 3288702993) (lf 6715371534432717832222) (lf 1107996566926999602) (lf 3288702993)) (node (lf 1695823) (lf 8855419052257054507084) (lf 1695823) (lf 1695823)) (node (lf 132507057856721) (lf 108862456627270) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 47830836387863) (lf 6862963493724590800912) (lf 747682208323780634) (lf 47830836387863)) (node (lf 12416622745) (lf 7600842277067709333544) (lf 1108015258625015916) (lf 12416622745)) (node (lf 14832804037) (lf 1157509776025010188) (lf 14832804037) (lf 14832804037)) (node (lf 1144052860663316666) (lf 693629112761401352) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 34636696870927) (lf 6420241640352802766872) (lf 1125990074983792676) (lf 34636696870927)) (node (lf 12819226783) (lf 7527172396562072010796) (lf 12819226783) (lf 12819226783)) (node (lf 6241820701) (lf 1157536164975558678) (lf 6241820701) (lf 6241820701)) (node (lf 3178765) (lf 693631311784656908) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1122313) (lf 3473729) (lf 8559982882616152113166) (lf 1122313)) (node (lf 1342104577880981547) (lf 8043537106642709839900) (lf 107759924707370) (lf 1342104577880981547)) (node (lf 8560226109437932765320) (lf 9372062982216054931510) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638012073) (lf 141300532297770) (lf 15638012073) (lf 15638012073))) (node (node (lf 87420906365067) (lf 3482023) (lf 738672805079711766) (lf 87420906365067)) (node (lf 3959857203) (lf 7600842271570151194654) (lf 1126035154961088562) (lf 3959857203)) (node (lf 114912858267791) (lf 9372081009808703979598) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867061) (lf 1071984265468428392) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1253401) (lf 8043618164838932889616) (lf 1107970178647736346) (lf 1253401)) (node (lf 94905178124558541550665770) (lf 8855256902879259574312) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14430036119) (lf 1157554856002420748) (lf 14430036119) (lf 14430036119)) (node (lf 9445872513899808129212) (lf 74770146476040) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8191075032088930599054) (lf 9371729699350954491928) (lf 9224281854147646013476) (lf 8191075032088930599054)) (node (lf 1564849) (lf 8855256906177794457646) (lf 1564849) (lf 1564849)) (node (lf 6376087631) (lf 1157516374034399258) (lf 6376087631) (lf 6376087631)) (node (lf 3277079) (lf 9076536751577721241612) (lf 3277079) (lf 3277079)))) (node (node (node (lf 110511187435657) (lf 3490121) (lf 7305658328797149446158) (lf 110511187435657)) (node (lf 130304812884133) (lf 8043591149838238384156) (lf 1071984262045827114) (lf 130304812884133)) (node (lf 113263389532298) (lf 8043735281518988918842) (lf 113263389532298) (lf 113263389532298)) (node (lf 139104396091565) (lf 111061479538738) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 26939175854089) (lf 3391869) (lf 882787994900512790) (lf 26939175854089)) (node (lf 31339772698647) (lf 8855274911780210950174) (lf 9224480030123436720196) (lf 31339772698647)) (node (lf 5436448785) (lf 1157502079175065608) (lf 5436448785) (lf 5436448785)) (node (lf 136905775308983) (lf 1108016361022341230) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 102815008792731) (lf 8043483061248158040088) (lf 9224416956638909235226) (lf 102815008792731)) (node (lf 8389107765) (lf 9150485872852442087464) (lf 8389107765) (lf 8389107765)) (node (lf 14564384921) (lf 141296773971982) (lf 14564384921) (lf 14564384921)) (node (lf 9445881518900173848766) (lf 1107960283043086344) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 29140078338053) (lf 7600896311467144855576) (lf 1071947978161602598) (lf 29140078338053)) (node (lf 42336097181701) (lf 8855355985369596788782) (lf 42336097181701) (lf 42336097181701)) (node (lf 17114587343) (lf 1157554856941944858) (lf 17114587343) (lf 17114587343)) (node (lf 3473693) (lf 1062926485121482764) (lf 3473693) (lf 3473693)))) (node (node (node (lf 15944059559941) (lf 3539285) (lf 1062927584633176078) (lf 15944059559941)) (node (lf 61026049777679) (lf 9150485866255372320796) (lf 1062957271447273522) (lf 61026049777679)) (node (lf 114912724082829) (lf 9371864833728054919240) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735759) (lf 909834887673495620) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12147990681) (lf 7895891089861657165840) (lf 1107967979625021462) (lf 12147990681)) (node (lf 1107986675685179542) (lf 9150512888952648220702) (lf 1062960570519355466) (lf 1107986675685179542)) (node (lf 14631485652) (lf 909815644542287880) (lf 14631485652) (lf 14631485652)) (node (lf 9445854497302006923448) (lf 8559919828922833928200) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10478020867438799962124) (lf 9371657641756916432920) (lf 882795691481841700) (lf 10478020867438799962124)) (node (lf 4228341807) (lf 9372062974519473537064) (lf 4228341807) (lf 4228341807)) (node (lf 16846135515) (lf 141296774578190) (lf 16846135515) (lf 16846135515)) (node (lf 3260675) (lf 1107960283043627016) (lf 3260675) (lf 3260675))) (node (node (lf 161631833538599) (lf 8043708241229526974488) (lf 9224254833649393369126) (lf 161631833538599)) (node (lf 179225630408775) (lf 9298239972726016966702) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827025) (lf 1157536165915082788) (lf 1827025) (lf 1827025)) (node (lf 3309863) (lf 8781532961585907662860) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 4630618117) (lf 3309875) (lf 9224479999337111142412) (lf 4630618117)) (node (lf 128104447402121) (lf 7600770212876601507868) (lf 108856349179946) (lf 128104447402121)) (node (lf 128106595147973) (lf 8043681236124437119030) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023623) (lf 91270270582822) (lf 2023623) (lf 2023623))) (node (node (lf 7526974222789667537028) (lf 3244397) (lf 8781695092272004923406) (lf 7526974222789667537028)) (node (lf 7583703057) (lf 7822176178857304195102) (lf 127551134302258) (lf 7583703057)) (node (lf 61029271330891) (lf 9372081008709192351820) (lf 61029271330891) (lf 61029271330891)) (node (lf 974965) (lf 1044946175029739594) (lf 974965) (lf 974965))) (node (node (lf 1252047977422454807) (lf 8043555114444149587984) (lf 891797393312661530) (lf 1252047977422454807)) (node (lf 16711622809) (lf 6715425583125804515368) (lf 1126030756914561134) (lf 16711622809)) (node (lf 65426780905495) (lf 1157516373094875148) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727732084845) (lf 6125057697579801018376) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 52228882882575) (lf 6641611576436974796824) (lf 8781532974780047196196) (lf 52228882882575)) (node (lf 516157) (lf 8855355984270085161004) (lf 516157) (lf 516157)) (node (lf 14832853205) (lf 1157554856673509398) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 8781343810401557757964) (lf 3211535) (lf 3211535)))) (node (node (node (lf 22541666164741) (lf 3178821) (lf 6125057700878335901710) (lf 22541666164741)) (node (lf 1417261) (lf 7527046286976412385308) (lf 1044943972181000234) (lf 1417261)) (node (lf 1663051) (lf 7896107285733515526202) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 141302814277674) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 96217938911371) (lf 3473779) (lf 8781388851895389683734) (lf 96217938911371)) (node (lf 33538661834789) (lf 8043591150937750011934) (lf 8560199085085080240196) (lf 33538661834789)) (node (lf 131405532717199) (lf 9372026973210245202010) (lf 131405532717199) (lf 131405532717199)) (node (lf 8523817079) (lf 1108013062487457896) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893321) (lf 8043681215233716191248) (lf 9076680874462378754074) (lf 10268893321)) (node (lf 104466222637210) (lf 7600896320263237877800) (lf 104466222637210) (lf 104466222637210)) (node (lf 1777753) (lf 1107974028415385612) (lf 1777753) (lf 1777753)) (node (lf 69827243728991) (lf 1044909887320309768) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 1318945) (lf 7896017195049270280216) (lf 1071946879053185060) (lf 1318945)) (node (lf 1548465) (lf 7600896323561772761134) (lf 1548465) (lf 1548465)) (node (lf 8523604055) (lf 88521021210650) (lf 8523604055) (lf 8523604055)) (node (lf 3424537) (lf 7231871351402665394188) (lf 3424537) (lf 3424537)))) (node (node (node (lf 900803498022609028) (lf 3244363) (lf 747675611254013966) (lf 900803498022609028)) (node (lf 1062946280693858444) (lf 9371765730346996776988) (lf 1071986461069115434) (lf 1062946280693858444)) (node (lf 51132458688581) (lf 9298140900131284402234) (lf 51132458688581) (lf 51132458688581)) (node (lf 138554573168812) (lf 129753177489458) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 82209907429036952849072140) (lf 3506557) (lf 82471157121046) (lf 82209907429036952849072140)) (node (lf 65424633258023) (lf 7527172388865490616350) (lf 8781695123058330501190) (lf 65424633258023)) (node (lf 14027448525) (lf 725164211529007112) (lf 14027448525) (lf 14027448525)) (node (lf 16577650871) (lf 135250735710324) (lf 16577650871) (lf 16577650871))) (node (node (lf 120409073885339) (lf 6641539518842936737816) (lf 1071941381495046170) (lf 120409073885339)) (node (lf 12685107381) (lf 7822347321140702724136) (lf 12685107381) (lf 12685107381)) (node (lf 16711885001) (lf 1157532865903755278) (lf 16711885001) (lf 16711885001)) (node (lf 1056889) (lf 882780301540491272) (lf 1056889) (lf 1056889))) (node (node (lf 99517413531813) (lf 7600959361861928157208) (lf 891803990382493734) (lf 99517413531813)) (node (lf 1459212463588810756) (lf 8043708253324154880046) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 778329) (lf 141297579884570) (lf 778329) (lf 778329)) (node (lf 3408159) (lf 1125976880844193804) (lf 3408159) (lf 3408159)))) (node (node (node (lf 42334217805837) (lf 3359067) (lf 1125977980355887118) (lf 42334217805837)) (node (lf 131404458746023) (lf 8043708243428550230044) (lf 1126007667169984562) (lf 131404458746023)) (node (lf 130306960629963) (lf 9371873840927309676616) (lf 130306960629963) (lf 130306960629963)) (node (lf 17114718383) (lf 1157555959272161348) (lf 17114718383) (lf 17114718383))) (node (node (lf 14295670937) (lf 7600761199080276983824) (lf 738675004639838234) (lf 14295670937)) (node (lf 3825655861) (lf 8855419026968287068190) (lf 1107996566927343690) (lf 3825655861)) (node (lf 1744981) (lf 1071945231127920648) (lf 1744981) (lf 1744981)) (node (lf 69827377979483) (lf 6051171642093026263048) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 10478164998020239958028) (lf 6715371531134182948888) (lf 1071946878649974820) (lf 10478164998020239958028)) (node (lf 4228309023) (lf 7600842279266732589100) (lf 4228309023) (lf 4228309023)) (node (lf 16846119115) (lf 1157562552718147598) (lf 16846119115) (lf 16846119115)) (node (lf 3326211) (lf 639588116256112652) (lf 3326211) (lf 3326211))) (node (node (lf 12282355879) (lf 9371873814539030609944) (lf 9076689888258703278118) (lf 12282355879)) (node (lf 13893181639) (lf 9371765743541136310324) (lf 13893181639) (lf 13893181639)) (node (lf 1810641) (lf 141298250973220) (lf 1810641) (lf 1810641)) (node (lf 3506473) (lf 8707754992490189996044) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 11074084997) (lf 3359035) (lf 7453160223793056235534) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 8855148809891132719132) (lf 130849266090026) (lf 6789194545579406164104)) (node (lf 128107132035269) (lf 9371864823832450269238) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 1125991177113255974) (lf 1908841) (lf 1908841))) (node (node (lf 7527046286980976582788) (lf 3244399) (lf 1062927585170522126) (lf 7527046286980976582788)) (node (lf 11879686313) (lf 6862963501421172195358) (lf 129750157590578) (lf 11879686313)) (node (lf 52232104501263) (lf 8855419053356566134862) (lf 52232104501263) (lf 52232104501263)) (node (lf 974899) (lf 1071967772794011722) (lf 974899) (lf 974899))) (node (node (lf 118208171548823) (lf 7600842263873569800208) (lf 1125984577425588250) (lf 118208171548823)) (node (lf 67624059232283) (lf 7896017203845363302440) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384967) (lf 76974471397388) (lf 14564384967) (lf 14564384967)) (node (lf 68727732019261) (lf 7453223270889304653832) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 86441664369572614550798358) (lf 7527055291976643887128) (lf 7453376408669798318116) (lf 86441664369572614550798358)) (node (lf 499769) (lf 9371873825534146887724) (lf 499769) (lf 499769)) (node (lf 14832804045) (lf 141297311449110) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 738667307521572876) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 7453223274187839537166) (lf 40134926082057)) (node (lf 59926403964941) (lf 6715398554930970476572) (lf 1107994367903711274) (lf 59926403964941)) (node (lf 181425459003467) (lf 9371846811632964010042) (lf 181425459003467) (lf 181425459003467)) (node (lf 68727060930605) (lf 10805477418) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 927828394321764490) (lf 3424633) (lf 747680004871340054) (lf 927828394321764490)) (node (lf 11363464596172608782372) (lf 7896026205547059920926) (lf 8781695121958818873412) (lf 11363464596172608782372)) (node (lf 8781587041621250719886) (lf 9372081028500401651824) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 66528440148023) (lf 1157555961956515948) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 32437673631771) (lf 9372026932528314974224) (lf 891797396399898650) (lf 32437673631771)) (node (lf 137451571470490) (lf 8855274917277769089064) (lf 137451571470490) (lf 137451571470490)) (node (lf 5973385289) (lf 1157507577135939598) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711704186634616894) (lf 1125974681820938248) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 270353) (lf 7600878297068635340824) (lf 1125990074984333348) (lf 270353)) (node (lf 1515681) (lf 9297996778346138517550) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 1157532866709061658) (lf 8523603999) (lf 8523603999)) (node (lf 3195163) (lf 8781397853597086302220) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9597722763) (lf 3391821) (lf 1044913185855193102) (lf 9597722763)) (node (lf 1433647) (lf 7822257242551085383708) (lf 1108016358136594474) (lf 1433647)) (node (lf 44535388872717) (lf 9372026955618059157562) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 10805477426) (lf 1957999) (lf 1957999))) (node (node (lf 114908697059465) (lf 3441023) (lf 7453367393773962166294) (lf 114908697059465)) (node (lf 65424633159703) (lf 8043681222930297585694) (lf 9076870049835984470086) (lf 65424633159703)) (node (lf 14027432137) (lf 88519813185544) (lf 14027432137) (lf 14027432137)) (node (lf 66528440393785) (lf 1157562559697469558) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 981871590655615114) (lf 7526983234382605828120) (lf 747687700915863588) (lf 981871590655615114)) (node (lf 12685058221) (lf 8043744278822639026216) (lf 12685058221) (lf 12685058221)) (node (lf 67626206978075) (lf 1157536164438687758) (lf 67626206978075) (lf 67626206978075)) (node (lf 2105593) (lf 891787500795248648) (lf 2105593) (lf 2105593))) (node (node (lf 94569275629700) (lf 8855337958876459368472) (lf 1071947978161668134) (lf 94569275629700)) (node (lf 116561924391109) (lf 9371873826633658515502) (lf 116561924391109) (lf 116561924391109)) (node (lf 1056861) (lf 1157562553523453978) (lf 1056861) (lf 1056861)) (node (lf 3178789) (lf 1044912086343630860) (lf 3178789) (lf 3178789)))) (node (node (node (lf 86321394720907) (lf 3375457) (lf 8781532962685419290638) (lf 86321394720907)) (node (lf 1071953480082833550) (lf 9150566931048665137180) (lf 1071965570347876402) (lf 1071953480082833550)) (node (lf 114912724033677) (lf 9372026963314640552008) (lf 114912724033677) (lf 114912724033677)) (node (lf 1974385) (lf 1157562556342026308) (lf 1974385) (lf 1974385))) (node (node (lf 98966516727940) (lf 6346391609265000529936) (lf 9076536759274302636058) (lf 98966516727940)) (node (lf 3825541145) (lf 9372026940224896368670) (lf 9224435013918372233320) (lf 3825541145)) (node (lf 1531287651155091524) (lf 1157560353292206088) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 8523833435) (lf 7453124191697502322696) (lf 8523833435) (lf 8523833435))) (node (node (lf 121506572230797) (lf 7600815246673852039192) (lf 882795691481907236) (lf 121506572230797)) (node (lf 8523341855) (lf 9371729710346070769708) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029609626) (lf 1157516373765963798) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3482023) (lf 8781289767206029213708) (lf 3482023) (lf 3482023))) (node (node (lf 31338833174565) (lf 9371909843336049639448) (lf 9224281855247157641254) (lf 31338833174565)) (node (lf 1646665) (lf 8043681235024925491252) (lf 1646665) (lf 1646665)) (node (lf 2105561) (lf 141298384584742) (lf 2105561) (lf 2105561)) (node (lf 3244331) (lf 909804098328018956) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 1138821) (lf 3391789) (lf 9224416948942327840780) (lf 1138821)) (node (lf 57727112224777) (lf 6346391615862070296604) (lf 1062940779310055462) (lf 57727112224777)) (node (lf 57729259986953) (lf 7896044233139708969014) (lf 57729259986953) (lf 57729259986953)) (node (lf 1958121) (lf 1157533967026012198) (lf 1958121) (lf 1958121))) (node (node (lf 112711552835723) (lf 3514795) (lf 8781541969884674048014) (lf 112711552835723)) (node (lf 3288719377) (lf 6346436652957855711262) (lf 1062960569982206002) (lf 3288719377)) (node (lf 8117504253868195217548) (lf 8855365009061525962828) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 111225898279995991730552880) (lf 1157554859894734918) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 954862087519273092) (lf 6715371526736136437776) (lf 8560036932408750424090) (lf 954862087519273092)) (node (lf 12416639129) (lf 6715398561528040243240) (lf 9224480049914646020200) (lf 12416639129)) (node (lf 1810645) (lf 1157507577001721868) (lf 1810645) (lf 1810645)) (node (lf 139654890217690) (lf 675614714251886600) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 17044242358287) (lf 9150341748868272947224) (lf 1071946878650040356) (lf 17044242358287)) (node (lf 12819292335) (lf 8043618180232095678508) (lf 12819292335) (lf 12819292335)) (node (lf 6241869853) (lf 882794047717539862) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 7231799293808627335180) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1351813) (lf 3375425) (lf 693632411296284686) (lf 1351813)) (node (lf 8560118009301034107016) (lf 6862945485923151052828) (lf 909834881834975274) (lf 8560118009301034107016)) (node (lf 128107132035209) (lf 9371909859828724056118) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621357445551554600) (lf 107762944606250) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 43433863667727) (lf 3408241) (lf 1125977980356427790) (lf 43433863667727)) (node (lf 16174686353) (lf 6715398556030482104350) (lf 1126030756914511922) (lf 16174686353)) (node (lf 100949364644900102929432590) (lf 9298239990318203011150) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389566549) (lf 1157560357721391178) (lf 8389566549) (lf 8389566549))) (node (node (lf 117659959230615) (lf 7896026197850478526480) (lf 1062934181702942746) (lf 117659959230615)) (node (lf 67623924949035) (lf 7822239234749645635624) (lf 67623924949035) (lf 67623924949035)) (node (lf 16577716439) (lf 1157536164304470028) (lf 16577716439) (lf 16577716439)) (node (lf 114852675792886373586534460) (lf 7231871349203642138632) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 122608365592731) (lf 8855220865286147522584) (lf 8781559996377811468324) (lf 122608365592731)) (node (lf 96718788214909369626001440) (lf 6863008546213539004462) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353181) (lf 738678859909857306) (lf 16980353181) (lf 16980353181)) (node (lf 3162391) (lf 8560027917512914272268) (lf 3162391) (lf 3162391)))) (node (node (node (lf 92919001325701) (lf 3342663) (lf 9224110705267177717774) (lf 92919001325701)) (node (lf 97318390243469) (lf 8855220867485170778140) (lf 1107996566926999594) (lf 97318390243469)) (node (lf 120410416439435) (lf 8855364999165921312826) (lf 120410416439435) (lf 120410416439435)) (node (lf 1639371844329504812) (lf 107762944606258) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 9346855575561) (lf 3187075) (lf 909809593067323414) (lf 9346855575561)) (node (lf 103366442524836) (lf 7600896314765679738910) (lf 9076870048736472842308) (lf 103366442524836)) (node (lf 7583965263) (lf 141302814277665) (lf 7583965263) (lf 7583965263)) (node (lf 140204444672215) (lf 1157562559026380908) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1270064574955225115) (lf 6862891440528599253016) (lf 8781695098869074690074) (lf 1270064574955225115)) (node (lf 8389107771) (lf 7822320299542938452008) (lf 8389107771) (lf 8389107771)) (node (lf 14564384981) (lf 747686058359308302) (lf 14564384981) (lf 14564384981)) (node (lf 140204578693311) (lf 1062924286098292744) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1351717) (lf 9297978751853001097240) (lf 909818389160345638) (lf 1351717)) (node (lf 9445588753034933305504) (lf 9150485876150976970798) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038159) (lf 1044923634571608090) (lf 14967038159) (lf 14967038159)) (node (lf 3375389) (lf 891789696731267084) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13624369291) (lf 3391829) (lf 891790796242960398) (lf 13624369291)) (node (lf 61026049810471) (lf 9297996768450533867548) (lf 891820483057057842) (lf 61026049810471)) (node (lf 100344827939109294114897932) (lf 8043699260418551283784) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1648379043718479918) (lf 141304022384690) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7674638256168252850312) (lf 6715299469142098378768) (lf 891795197376643094) (lf 7674638256168252850312)) (node (lf 855785096552431766) (lf 7896134291938117009438) (lf 1044946172009840714) (lf 855785096552431766)) (node (lf 16174948497) (lf 1157532865501102088) (lf 16174948497) (lf 16174948497)) (node (lf 113643749955257345633878072) (lf 630578717441228808) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 33537051025421) (lf 8855148807692109463576) (lf 747687705881919524) (lf 33537051025421)) (node (lf 16980091037) (lf 9298239969427482083368) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608357357895706) (lf 1071945231530573838) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3219847) (lf 9076842994153359736840) (lf 3219847) (lf 3219847))) (node (node (lf 1324087980348211239) (lf 9371864807339775852568) (lf 8781532975879558823974) (lf 1324087980348211239)) (node (lf 1630279) (lf 9298140893534214635566) (lf 1630279) (lf 1630279)) (node (lf 106390194915959185433296928) (lf 1157532867380150308) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211559) (lf 1125976880844259340) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 2483101701) (lf 3457327) (lf 9224443970540092112908) (lf 2483101701)) (node (lf 101716168335525) (lf 6862900449926877265948) (lf 1107976775718043686) (lf 101716168335525)) (node (lf 99135754527527676485861384) (lf 9371783759039157452854) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2023663) (lf 1157554857747251238) (lf 2023663) (lf 2023663))) (node (node (lf 112711552835717) (lf 3309929) (lf 909805197839646734) (lf 112711552835717)) (node (lf 7583703085) (lf 6862945487022662680606) (lf 1126010965704917042) (lf 7583703085)) (node (lf 44535523139655) (lf 9298140910026889052236) (lf 44535523139655) (lf 44535523139655)) (node (lf 9445818464107209818288) (lf 1107994370789785670) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 47832447000599) (lf 7379472327789397770256) (lf 9076545766473557393434) (lf 47832447000599)) (node (lf 16711622837) (lf 8855220874082240544808) (lf 1126029657402933356) (lf 16711622837)) (node (lf 1761367) (lf 738678858970333196) (lf 1761367) (lf 1761367)) (node (lf 138555311210682) (lf 7231817306008113594376) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 52228882915343) (lf 7379472332187444281368) (lf 7305793448880598712356) (lf 52228882915343)) (node (lf 17114325167) (lf 7822320301741961707564) (lf 17114325167) (lf 17114325167)) (node (lf 8389369933) (lf 1044923634303172630) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 7231817308207136849932) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13745036271621) (lf 3506497) (lf 8781343811501069385742) (lf 13745036271621)) (node (lf 163830319906859) (lf 6420241642551826022428) (lf 1107993268392067114) (lf 163830319906859)) (node (lf 8560262138234951729288) (lf 9372080996614564446262) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136905372803273) (lf 111061479538730) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96216999387275) (lf 3506545) (lf 738672805616582678) (lf 96216999387275)) (node (lf 3959873587) (lf 8043564129339985739806) (lf 7453376426261984362564) (lf 3959873587)) (node (lf 131405532717255) (lf 9372026969911710318676) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528305913909) (lf 1157555961688080488) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10330573028833030774806) (lf 9297996761853464100880) (lf 1125984577425653786) (lf 10330573028833030774806)) (node (lf 94905178124558541550665754) (lf 9150404808059149271080) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577650839) (lf 1157555955514064908) (lf 16577650839) (lf 16577650839)) (node (lf 1153060608667254972) (lf 882780298319052808) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 8191210140627843104918) (lf 6715425574329711493144) (lf 1044925281288912932) (lf 8191210140627843104918)) (node (lf 1564833) (lf 9150404811357684154414) (lf 1564833) (lf 1564833)) (node (lf 8523604059) (lf 88521021145114) (lf 8523604059) (lf 8523604059)) (node (lf 3326231) (lf 9224110704167666089996) (lf 3326231) (lf 3326231)))) (node (node (node (lf 110512261177481) (lf 3539273) (lf 7453232281387094294542) (lf 110512261177481)) (node (lf 130303739076749) (lf 6863008536317934354460) (lf 127551134302250) (lf 130303739076749)) (node (lf 119860459298954) (lf 8043744288718243676218) (lf 119860459298954) (lf 119860459298954)) (node (lf 132507057627309) (lf 141300800766002) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 44531361898505) (lf 3416479) (lf 909809593067388950) (lf 44531361898505)) (node (lf 65424767508503) (lf 9150422816960100646942) (lf 8560199086184591867974) (lf 65424767508503)) (node (lf 7583965257) (lf 725157614459142152) (lf 7583965257) (lf 7583965257)) (node (lf 17114783959) (lf 1157560360137310318) (lf 17114783959) (lf 17114783959))) (node (node (lf 120407194837147) (lf 6198817661073102192664) (lf 1062934182240288794) (lf 120407194837147)) (node (lf 4094009373) (lf 9298059825442386935848) (lf 4094009373) (lf 4094009373)) (node (lf 14564368585) (lf 88520215904270) (lf 14564368585) (lf 14564368585)) (node (lf 2105473) (lf 1125974681821003784) (lf 2105473) (lf 2105473))) (node (node (lf 1315075283132653572) (lf 7896044216647034552344) (lf 91267250077734) (lf 1315075283132653572)) (node (lf 1459212463857270853) (lf 9298077843139431333934) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14966972575) (lf 1071945232335880218) (lf 14966972575) (lf 14966972575)) (node (lf 3490077) (lf 1071933684510441484) (lf 3490077) (lf 3490077)))) (node (node (node (lf 24740957921293) (lf 3359063) (lf 1071934784022134798) (lf 24740957921293)) (node (lf 91277957943850287122137102) (lf 9371846795140289593372) (lf 1071964470836232242) (lf 91277957943850287122137102)) (node (lf 121509793849541) (lf 7896134315027861192776) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203907735727) (lf 1044942876494856260) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14295474329) (lf 5829873768000938803216) (lf 1125982378402938902) (lf 14295474329)) (node (lf 9076653869361651826838) (lf 9371873817837565493278) (lf 9224434997425697816650) (lf 9076653869361651826838)) (node (lf 1753300) (lf 1044923633363648520) (lf 1753300) (lf 1753300)) (node (lf 1153058409375531192) (lf 630578722407284744) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10478164982626875817996) (lf 6346436649659320827928) (lf 891802890870800420) (lf 10478164982626875817996)) (node (lf 4228341791) (lf 9372080988917983051816) (lf 4228341791) (lf 4228341791)) (node (lf 14967070923) (lf 1107974028549603342) (lf 14967070923) (lf 14967070923)) (node (lf 3285391) (lf 1125974681821544456) (lf 3285391) (lf 3285391))) (node (node (lf 100617059377319) (lf 8855364980474223640600) (lf 8707755006783841157158) (lf 100617059377319)) (node (lf 179226167279687) (lf 9372026949020989390894) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105567) (lf 1157552658589745188) (lf 2105567) (lf 2105567)) (node (lf 3326247) (lf 882782500563746828) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 4630814725) (lf 3391797) (lf 675618012786769934) (lf 4630814725)) (node (lf 128104984289445) (lf 7822131141761518780444) (lf 111055640870954) (lf 128104984289445)) (node (lf 110514274869385) (lf 8855337975369133785142) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023591) (lf 141298385190950) (lf 2023591) (lf 2023591))) (node (node (lf 7527046280383705464964) (lf 3309933) (lf 1044913186661007374) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 8043537107742221467678) (lf 1108013059601662002) (lf 11879702701)) (node (lf 52232104534031) (lf 8855401038958056620110) (lf 52232104534031) (lf 52232104534031)) (node (lf 1007733) (lf 1157552661139882058) (lf 1007733) (lf 1007733))) (node (node (lf 1252047979033067543) (lf 9371720687753653223440) (lf 1071941381091835930) (lf 1252047979033067543)) (node (lf 9150418326558640242840) (lf 7379508369780556333096) (lf 9224480053213180903534) (lf 9150418326558640242840)) (node (lf 12618104422856315822150) (lf 88520081621004) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 68727732084829) (lf 738665108498317320) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 52231030431767) (lf 6715398552731947221016) (lf 882795694703280164) (lf 52231030431767)) (node (lf 516153) (lf 9298077842039919706156) (lf 516153) (lf 516153)) (node (lf 14832853197) (lf 1071945232067444758) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 693631316213841932) (lf 3244303) (lf 3244303)))) (node (node (node (lf 22541666230281) (lf 3195205) (lf 738668407033200654) (lf 22541666230281)) (node (lf 33538124898341) (lf 8043555121041219354652) (lf 1062958370958917674) (lf 33538124898341)) (node (lf 50033081294923) (lf 8043681238323460374586) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621220008) (lf 141303082745898) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 113810124955787) (lf 3252619) (lf 738672810045767702) (lf 113810124955787)) (node (lf 64324987412517) (lf 6863008537417445982238) (lf 8781560013969997512772) (lf 64324987412517)) (node (lf 122609439662223) (lf 9372081016405773746266) (lf 122609439662223) (lf 122609439662223)) (node (lf 8121147447) (lf 1157560359734657128) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563877001) (lf 8043699229632225706000) (lf 9224254827052323602458) (lf 14563877001)) (node (lf 137451705696443) (lf 7822257249148155150376) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401685) (lf 1157560353560641548) (lf 5973401685) (lf 5973401685)) (node (lf 69827243663423) (lf 1071931485487185928) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 270367) (lf 6863008534118911098904) (lf 9076870031144286797860) (lf 270367)) (node (lf 1548449) (lf 8043618181331607306286) (lf 1548449) (lf 1548449)) (node (lf 6376054815) (lf 84671052791834) (lf 6376054815) (lf 6376054815)) (node (lf 3473689) (lf 7305658327697637818380) (lf 3473689) (lf 3473689)))) (node (node (node (lf 900812294115631236) (lf 3260747) (lf 78068681359374) (lf 900812294115631236)) (node (lf 1062952877965025420) (lf 7379535384781250838556) (lf 129750157590570) (lf 1062952877965025420)) (node (lf 59928551710789) (lf 9371927876426256826426) (lf 59928551710789) (lf 59928551710789)) (node (lf 131957301805228) (lf 141303082745906) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 82209907429036952849072136) (lf 3539325) (lf 1107967979624480790) (lf 82209907429036952849072136)) (node (lf 65424633258007) (lf 7600959365160463040542) (lf 1044943972986585158) (lf 65424633258007)) (node (lf 14027448521) (lf 738678858701897736) (lf 14027448521) (lf 14027448521)) (node (lf 1144050661371592886) (lf 141303753916532) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 120407194820747) (lf 6715326495137909162008) (lf 9076870025646728658970) (lf 120407194820747)) (node (lf 12685107373) (lf 8855364989270316662824) (lf 12685107373) (lf 12685107373)) (node (lf 14564270233) (lf 891801246435426318) (lf 14564270233) (lf 14564270233)) (node (lf 1056881) (lf 9224254817156718952456) (lf 1056881) (lf 1056881))) (node (node (lf 95119098552453) (lf 7822320290746845429784) (lf 909818389160411174) (lf 95119098552453)) (node (lf 1459212463857246212) (lf 8855364992568851546158) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 778321) (lf 1107974029354909722) (lf 778321) (lf 778321)) (node (lf 3440927) (lf 882782497342373900) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9887652997286160605188) (lf 3391835) (lf 7305793436785970806798) (lf 9887652997286160605188)) (node (lf 131403384938639) (lf 8043735265026314502172) (lf 909835981346619442) (lf 131403384938639)) (node (lf 121509793849485) (lf 9150539933640156676168) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040714415) (lf 107762944999492) (lf 16040714415) (lf 16040714415))) (node (node (lf 14295474309) (lf 8043483056850111528976) (lf 7231862351899992031258) (lf 14295474309)) (node (lf 3825655833) (lf 9150566932148176764958) (lf 1126010965705261130) (lf 3825655833)) (node (lf 64327672045637) (lf 88519813791752) (lf 64327672045637) (lf 64327672045637)) (node (lf 69827377979451) (lf 639585917232857096) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10537361549) (lf 6862945483724127797272) (lf 90167738449956) (lf 10537361549)) (node (lf 8523341879) (lf 8043564137036567134252) (lf 8523341879) (lf 8523341879)) (node (lf 14698504347) (lf 725164212468531222) (lf 14698504347) (lf 14698504347)) (node (lf 3350935) (lf 7231763265011608305676) (lf 3350935) (lf 3350935))) (node (node (lf 100067236446375) (lf 7896161310237346398232) (lf 8781559997477323096102) (lf 100067236446375)) (node (lf 14430052551) (lf 8043618184630142189620) (lf 14430052551) (lf 14430052551)) (node (lf 2105565) (lf 1107975679092113444) (lf 2105565) (lf 2105565)) (node (lf 3522857) (lf 8781541968785162420236) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 13221568645) (lf 3391803) (lf 675618017215954958) (lf 13221568645)) (node (lf 8560118009301034123428) (lf 9150296715071022415900) (lf 7785037866) (lf 8560118009301034123428)) (node (lf 114912455598217) (lf 7896134305132256542774) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642313) (lf 1157562554328760358) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1171471) (lf 3285391) (lf 9224434964440348983310) (lf 1171471)) (node (lf 11879686289) (lf 7379472335485979164702) (lf 1108015258624950322) (lf 11879686289)) (node (lf 61028197523471) (lf 9150566958536455831630) (lf 61028197523471) (lf 61028197523471)) (node (lf 1007667) (lf 1157555959674814538) (lf 1007667) (lf 1007667))) (node (node (lf 118209782161559) (lf 8855220860888101011472) (lf 882790193923768346) (lf 118209782161559)) (node (lf 34638576115755) (lf 8043591156435308150824) (lf 34638576115755) (lf 34638576115755)) (node (lf 16577667287) (lf 141296639819788) (lf 16577667287) (lf 16577667287)) (node (lf 68727329366109) (lf 8781388844198808289288) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86441664369572614550798350) (lf 7600842268271616311320) (lf 8707755005684329529380) (lf 86441664369572614550798350)) (node (lf 499761) (lf 9298140892434703007788) (lf 499761) (lf 499761)) (node (lf 16980353237) (lf 1107974029086474262) (lf 16980353237) (lf 16980353237)) (node (lf 3440913) (lf 738667308058443788) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9740205143287027277828) (lf 3162439) (lf 8560027918612425900046) (lf 9740205143287027277828)) (node (lf 59926403915789) (lf 6862972507520915324956) (lf 1126008766681628714) (lf 59926403915789)) (node (lf 181425459019851) (lf 8043699252721969889338) (lf 181425459019851) (lf 181425459019851)) (node (lf 62129722466349) (lf 17247928362) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 927837190414786698) (lf 3449251) (lf 7231871356900223533078) (lf 927837190414786698)) (node (lf 93091568025198314593337380) (lf 8043600158137004769310) (lf 9224416979728653418564) (lf 93091568025198314593337380)) (node (lf 8781650092566125297806) (lf 9372081032898448162936) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523800631) (lf 129753177555052) (lf 8523800631) (lf 8523800631))) (node (node (lf 50029859676187) (lf 9372080975723843518480) (lf 9076689881661633511450) (lf 50029859676187)) (node (lf 1548349) (lf 9150422822457658785832) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 725164211931660302) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711704186097745982) (lf 882780298319118344) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1319071) (lf 7822239225953552613400) (lf 9224480012531250675748) (lf 1319071)) (node (lf 2105529) (lf 9371783754641110941742) (lf 2105529) (lf 2105529)) (node (lf 14967070935) (lf 891801247240732698) (lf 14967070935) (lf 14967070935)) (node (lf 3244315) (lf 747674511742386188) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10403029131) (lf 3457357) (lf 1062927584633110542) (lf 10403029131)) (node (lf 26941189349415) (lf 7896044218846057807900) (lf 1126030756914511914) (lf 26941189349415)) (node (lf 51132458639373) (lf 9298276008120105762874) (lf 51132458639373) (lf 51132458639373)) (node (lf 69826572574799) (lf 17247928370) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 114910844559503) (lf 3473791) (lf 8560172038198548529174) (lf 114910844559503)) (node (lf 93696104730989123407855638) (lf 9150485867354883948574) (lf 9224444002425929318470) (lf 93696104730989123407855638)) (node (lf 16174948557) (lf 141296371318792) (lf 16174948557) (lf 16174948557)) (node (lf 66528306077785) (lf 5239505895649074839560) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 981886983952629915) (lf 7600770210677578252312) (lf 747687701452734500) (lf 981886983952629915)) (node (lf 12685058205) (lf 9150548923247225389096) (lf 12685058205) (lf 12685058205)) (node (lf 52232909840411) (lf 1044923633766301710) (lf 52232909840411) (lf 52232909840411)) (node (lf 2105585) (lf 9076689871766028861448) (lf 2105585) (lf 2105585))) (node (node (lf 98967322140804) (lf 9150485864056349065240) (lf 91267250143270) (lf 98967322140804)) (node (lf 954875284611965060) (lf 8855401021365870575662) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 729169) (lf 141298250367012) (lf 729169) (lf 729169)) (node (lf 3195173) (lf 1062926485121548300) (lf 3195173) (lf 3195173)))) (node (node (node (lf 95117487743115) (lf 3408225) (lf 882783600075374606) (lf 95117487743115)) (node (lf 1071961176731410574) (lf 9298140883638609985564) (lf 108859436351538) (lf 1071961176731410574)) (node (lf 130306155323533) (lf 9298276015816687157320) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856946281) (lf 909835987185123398) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 116558702772356) (lf 6862900443329807499280) (lf 9224110711864247484442) (lf 116558702772356)) (node (lf 8120639529) (lf 9372080983420424912926) (lf 1071984262448529512) (lf 8120639529)) (node (lf 12544308438262711230532) (lf 1125988426656464904) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 8523833403) (lf 8559928836122088685576) (lf 8523833403) (lf 8523833403))) (node (node (lf 12684861581) (lf 7822176175558769311768) (lf 891802890870865956) (lf 12684861581)) (node (lf 12819325111) (lf 9371765739143089799212) (lf 12819325111) (lf 12819325111)) (node (lf 1810525) (lf 88520752709654) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 639588120685297676) (lf 3514795) (lf 3514795))) (node (node (lf 22542605918217) (lf 9372026936926361485336) (lf 8707908129171172032550) (lf 22542605918217)) (node (lf 44535120453701) (lf 9371864822732938641460) (lf 44535120453701) (lf 44535120453701)) (node (lf 1777825) (lf 91270270042150) (lf 1777825) (lf 1777825)) (node (lf 3260715) (lf 8707908114877520871436) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 1130628) (lf 3440941) (lf 9076861010750892507148) (lf 1130628)) (node (lf 89464347826477860678582280) (lf 6420178592157042720796) (lf 9076861025044543668262) (lf 89464347826477860678582280)) (node (lf 57730333745221) (lf 8043618185729653817398) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023657) (lf 909818394999078950) (lf 2023657) (lf 2023657))) (node (node (lf 95118293082253) (lf 3539297) (lf 891790799330131982) (lf 95118293082253)) (node (lf 7583703087) (lf 6420223629252828135454) (lf 1071967769371164722) (lf 7583703087)) (node (lf 8707854109071898132620) (lf 9298086866831360507980) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 111225898279994892218925104) (lf 1071965573770756166) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1237015) (lf 7379454313390888255504) (lf 8707610884998695272474) (lf 1237015)) (node (lf 16711622839) (lf 6862972514117985091624) (lf 1071986461471785068) (lf 16711622839)) (node (lf 1745093) (lf 725164211797442572) (lf 1745093) (lf 1745093)) (node (lf 139654890217658) (lf 8559964864919107715080) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 34636696870935) (lf 9297915701458217795608) (lf 90167738515492) (lf 34636696870935)) (node (lf 12819292319) (lf 9297996777246626889772) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 891801246972297238) (lf 6241820749) (lf 6241820749)) (node (lf 3293449) (lf 6051225687487578062860) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1613957) (lf 3408193) (lf 7231817309306648477710) (lf 1613957)) (node (lf 32438747504683) (lf 7379454319987958022172) (lf 1044942872669356074) (lf 32438747504683)) (node (lf 8560262142083443769540) (lf 9150666024534118629430) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621361843598065704) (lf 141300398063658) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1216014783430656015) (lf 3441009) (lf 6051225692985136201750) (lf 1216014783430656015)) (node (lf 32439284441139) (lf 6862972508620426952734) (lf 135247850012722) (lf 32439284441139)) (node (lf 114912858300615) (lf 9372026966613175435342) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852433461) (lf 1157562556744679498) (lf 7852433461) (lf 7852433461))) (node (node (lf 963870386419859607) (lf 9371765723749927010320) (lf 1071941381091901466) (lf 963870386419859607)) (node (lf 67623924949019) (lf 7896026211044618059816) (lf 67623924949019) (lf 67623924949019)) (node (lf 14967038103) (lf 1044923633632083980) (lf 14967038103) (lf 14967038103)) (node (lf 139105067180221) (lf 8707610875103090622472) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 105014031999119) (lf 9150368770466037219352) (lf 909817292467552292) (lf 105014031999119)) (node (lf 1564861) (lf 7600878309163263246382) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 1157515274522755098) (lf 1826911) (lf 1826911)) (node (lf 3211543) (lf 8781388846397831544844) (lf 3211543) (lf 3211543)))) (node (node (node (lf 110512261111941) (lf 3424585) (lf 747675606824828942) (lf 110512261111941)) (node (lf 130304007577765) (lf 9371729701549977747484) (lf 1126010965704917034) (lf 130304007577765)) (node (lf 119860593524939) (lf 9298086856935755857978) (lf 119860593524939) (lf 119860593524939)) (node (lf 1639378441399271468) (lf 108862456250418) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 26939175854093) (lf 3219847) (lf 1044917583901704214) (lf 26939175854093)) (node (lf 1499191) (lf 7896044219945569435678) (lf 1107993268392460356) (lf 1499191)) (node (lf 5436465169) (lf 141303082745889) (lf 5436465169) (lf 5436465169)) (node (lf 140204444672183) (lf 130852689182830) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1270064576834289691) (lf 7379400274593406222360) (lf 1044919783730774042) (lf 1270064576834289691)) (node (lf 4094074925) (lf 8043681228427855724584) (lf 4094074925) (lf 4094074925)) (node (lf 14564384969) (lf 1157516373229092878) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099733975230) (lf 1071931485487251464) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 29140078370853) (lf 9371765728147973521432) (lf 1044926379994726438) (lf 29140078370853)) (node (lf 1613893) (lf 9371846805035894243374) (lf 1613893) (lf 1613893)) (node (lf 17114587351) (lf 1157552657918656538) (lf 17114587351) (lf 17114587351)) (node (lf 3391773) (lf 909804095509184524) (lf 3391773) (lf 3391773)))) (node (node (node (lf 909811796654784651) (lf 3424597) (lf 909805195020877838) (lf 909811796654784651)) (node (lf 34637770743823) (lf 9371783744745506291740) (lf 909834881834975282) (lf 34637770743823)) (node (lf 114912724082885) (lf 8855355999663247949896) (lf 114912724082885) (lf 114912724082885)) (node (lf 1648386740299874350) (lf 891820489163980868) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 7674638256168252833928) (lf 7379382255796850196496) (lf 909809595886157846) (lf 7674638256168252833928)) (node (lf 1107989974287311014) (lf 8043708244528061857822) (lf 9076843030437243453514) (lf 1107989974287311014)) (node (lf 8855378520966094717072) (lf 891801246032773128) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1153058410315186392) (lf 630578717978099720) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 51129237069837) (lf 9150296712871999160344) (lf 9224119724561060380708) (lf 51129237069837)) (node (lf 1564735) (lf 9372026945722454507560) (lf 1564735) (lf 1564735)) (node (lf 12765696388745191309338) (lf 1157555955648282638) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3227907) (lf 1062924286635638792) (lf 3227907) (lf 3227907))) (node (node (lf 161631296618535) (lf 7822347312344609701912) (lf 882796794214907942) (lf 161631296618535)) (node (lf 1468220762757857351) (lf 9371927869829187059758) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827037) (lf 891802896977936420) (lf 1827037) (lf 1827037)) (node (lf 3227943) (lf 7453367388276404027404) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 4630585349) (lf 3506479) (lf 1107962482066882572) (lf 4630585349)) (node (lf 92919941079177) (lf 7379409283991684235292) (lf 1125991174495961126) (lf 92919941079177)) (node (lf 114912455614661) (lf 7822320307239519846454) (lf 114912455614661) (lf 114912455614661)) (node (lf 1958087) (lf 1071947981584711718) (lf 1958087) (lf 1958087))) (node (node (lf 112711552966797) (lf 3342697) (lf 9076707889463073259534) (lf 112711552966797)) (node (lf 3288670225) (lf 7379454321087469649950) (lf 1062977062656868402) (lf 3288670225)) (node (lf 61028197556295) (lf 9372026965513663807564) (lf 61028197556295) (lf 61028197556295)) (node (lf 9445818464106941382832) (lf 1157560357452955718) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 47832447049751) (lf 7527046280379342618640) (lf 84665751126042) (lf 47832447049751)) (node (lf 12416524441) (lf 9150368779262130241576) (lf 9224480052113669275756) (lf 12416524441)) (node (lf 48934106488855) (lf 1157515273583230988) (lf 48934106488855) (lf 48934106488855)) (node (lf 139654822838458) (lf 693629117190586376) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 52231030431771) (lf 7600833261072361553944) (lf 7453367401470543560740) (lf 52231030431771)) (node (lf 17114325151) (lf 7600977387255553949740) (lf 17114325151) (lf 17114325151)) (node (lf 6241755165) (lf 1157552657650221078) (lf 6241755165) (lf 6241755165)) (node (lf 3293453) (lf 7305604284502109274124) (lf 3293453) (lf 3293453)))) (node (node (node (lf 22541129293829) (lf 3522881) (lf 693632415725469710) (lf 22541129293829)) (node (lf 163831125213227) (lf 6862963500321660567580) (lf 1126007667169984554) (lf 163831125213227)) (node (lf 8560262142083443769480) (lf 7527172404258653405242) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136905372803241) (lf 141300800765994) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 113809185431691) (lf 3539313) (lf 7231862349700968775702) (lf 113809185431691)) (node (lf 1378133375436881971) (lf 8855220868584682405918) (lf 891820486144081988) (lf 1378133375436881971)) (node (lf 113813078204559) (lf 9372026971011221946454) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727329169461) (lf 127554154299496) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 84628054252200188107210760) (lf 7527172381168909221904) (lf 8781532969282489057306) (lf 84628054252200188107210760)) (node (lf 138001394393243) (lf 9371765736944066543656) (lf 138001394393243) (lf 138001394393243)) (node (lf 135804116066455) (lf 88520082227212) (lf 135804116066455) (lf 135804116066455)) (node (lf 2089087) (lf 891787497708011528) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843104910) (lf 7379508360984463310872) (lf 8781713118765142343716) (lf 8191210140627843104910)) (node (lf 2105535) (lf 9371765740242601426990) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 141297579278362) (lf 6376087583) (lf 6376087583)) (node (lf 3375385) (lf 747674506776330252) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110512261243017) (lf 3162443) (lf 8560036925811680657422) (lf 110512261243017)) (node (lf 846773498580074636) (lf 7379517370382741323804) (lf 1108013059601661994) (lf 846773498580074636)) (node (lf 119860593516682) (lf 8855419042361449857082) (lf 119860593516682) (lf 119860593516682)) (node (lf 139104127393965) (lf 127554154201138) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 26939175837705) (lf 3441021) (lf 1044917583901769750) (lf 26939175837705)) (node (lf 34638307680279) (lf 9297996769550045495326) (lf 909835984165224518) (lf 34638307680279)) (node (lf 5436416017) (lf 1157503178686709768) (lf 5436416017) (lf 5436416017)) (node (lf 17114783927) (lf 1126030759531855982) (lf 17114783927) (lf 17114783927))) (node (node (lf 102814874558603) (lf 6346391613663047041048) (lf 9076861018447473901594) (lf 102814874558603)) (node (lf 8389107757) (lf 9371846801737359360040) (lf 8389107757) (lf 8389107757)) (node (lf 16711885013) (lf 141296774037518) (lf 16711885013) (lf 16711885013)) (node (lf 1056895) (lf 7453367386077380771848) (lf 1056895) (lf 1056895))) (node (node (lf 1315079681179164676) (lf 8043618169236979400728) (lf 1107976775717437478) (lf 1315079681179164676)) (node (lf 11953868503918762827780) (lf 7822347324439237607470) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 17114587295) (lf 1157555956453589018) (lf 17114587295) (lf 17114587295)) (node (lf 3522845) (lf 76973598916620) (lf 3522845) (lf 3522845)))) (node (node (node (lf 42333143965709) (lf 3424599) (lf 78073110609934) (lf 42333143965709)) (node (lf 97318524477583) (lf 8043699236229295472668) (lf 107759924707378) (lf 97318524477583)) (node (lf 130305886871749) (lf 8855365006862502707272) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507191861423) (lf 1157552660737228868) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 12147957893) (lf 6420169578360718196752) (lf 6125057707475405668378) (lf 12147957893)) (node (lf 1107989974220062870) (lf 8043735266125826129950) (lf 1071967769774112842) (lf 1107989974220062870)) (node (lf 1786068) (lf 1157552656710696968) (lf 1786068) (lf 1786068)) (node (lf 2056315) (lf 9076428662987640897544) (lf 2056315) (lf 2056315))) (node (node (lf 10478164998020239958042) (lf 6420223625954293252120) (lf 909817289648717860) (lf 10478164998020239958042)) (node (lf 8523341883) (lf 6862972516317008347180) (lf 8523341883) (lf 8523341883)) (node (lf 16846151899) (lf 1157560353694859278) (lf 16846151899) (lf 16846151899)) (node (lf 3293443) (lf 5682236762817187397644) (lf 3293443) (lf 3293443))) (node (node (lf 11745435815) (lf 9150512885654113337368) (lf 8781541983078813581350) (lf 11745435815)) (node (lf 179226167328839) (lf 9372062977818008420398) (lf 179226167328839) (lf 179226167328839)) (node (lf 1826977) (lf 1157554857613033508) (lf 1826977) (lf 1826977)) (node (lf 3424553) (lf 9076680866765797359628) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 9463472261) (lf 3424565) (lf 7231799294908138962958) (lf 9463472261)) (node (lf 101716168319113) (lf 7895918118056491204636) (lf 127550328553514) (lf 101716168319113)) (node (lf 128107668906183) (lf 9150485880549023481910) (lf 128107668906183) (lf 128107668906183)) (node (lf 1630375) (lf 1107976778603741222) (lf 1630375) (lf 1630375))) (node (node (lf 7527046286980976582794) (lf 3342701) (lf 9076842997451894620174) (lf 7527046286980976582794)) (node (lf 11879702697) (lf 9150341752166807830558) (lf 1126027458379579442) (lf 11879702697)) (node (lf 61028197556239) (lf 9150548944137946316878) (lf 61028197556239) (lf 61028197556239)) (node (lf 958515) (lf 1062960573539254346) (lf 958515) (lf 958515))) (node (node (lf 1252047979033116695) (lf 6862972500923845558288) (lf 84670180311066) (lf 1252047979033116695)) (node (lf 1531963) (lf 7600869298665473605672) (lf 1126035154961088628) (lf 1531963)) (node (lf 12618104422856315822102) (lf 141296639754252) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 68727732084797) (lf 738665109035188232) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 52231030431759) (lf 6862972505321892069400) (lf 9076680879959936892964) (lf 52231030431759)) (node (lf 516145) (lf 9371864818334892130348) (lf 516145) (lf 516145)) (node (lf 16980353243) (lf 1157555956185153558) (lf 16980353243) (lf 16980353243)) (node (lf 3293455) (lf 9224065668171392303116) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40133852274697) (lf 3227973) (lf 738668407570071566) (lf 40133852274697)) (node (lf 24741897609229) (lf 9297933718055750565916) (lf 1071965570347876394) (lf 24741897609229)) (node (lf 1486237360290627659) (lf 8855337977568157040698) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1941613) (lf 130852689133610) (lf 1941613) (lf 1941613))) (node (node (lf 113811198697611) (lf 3375481) (lf 9076536757075279380502) (lf 113811198697611)) (node (lf 64325255864357) (lf 7379517371482252951582) (lf 909834884653596740) (lf 64325255864357)) (node (lf 8781650092566125297862) (lf 9298276037806919712880) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69827109511255) (lf 1126027460996972648) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7969822190145161576584) (lf 9371864802941729341456) (lf 7453376403172240179226) (lf 7969822190145161576584)) (node (lf 1126004373065261210) (lf 7896044225443127574568) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8120901719) (lf 1157562552583929868) (lf 8120901719) (lf 8120901719)) (node (lf 115457138711704186634747998) (lf 74774575661064) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 270365) (lf 7379517368183718068248) (lf 9224443983734231646244) (lf 270365)) (node (lf 2105533) (lf 8855274920576303972398) (lf 2105533) (lf 2105533)) (node (lf 8523604047) (lf 141297579343898) (lf 8523604047) (lf 8523604047)) (node (lf 3490073) (lf 8560036924712169029644) (lf 3490073) (lf 3490073)))) (node (node (node (lf 900812294652502148) (lf 3293515) (lf 882783596853936142) (lf 900812294652502148)) (node (lf 1062952877763625100) (lf 7527109337371195686940) (lf 1126029657402867754) (lf 1062952877763625100)) (node (lf 42336231399437) (lf 9150666026733141884986) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554371571884) (lf 130852689133618) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 82209907429036952849055752) (lf 3359103) (lf 1125982378402398230) (lf 82209907429036952849055752)) (node (lf 34638307581975) (lf 7822320294045380313118) (lf 1062958371496099910) (lf 34638307581975)) (node (lf 16174948559) (lf 747686057956655112) (lf 16174948559) (lf 16174948559)) (node (lf 66528440393833) (lf 137449758998644) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 120409073868939) (lf 6862900447727854010392) (lf 1107970178648277018) (lf 120409073868939)) (node (lf 12685107357) (lf 9150512894450206359592) (lf 12685107357) (lf 12685107357)) (node (lf 16711884953) (lf 1157533965415399438) (lf 16711884953) (lf 16711884953)) (node (lf 2105599) (lf 8560181037701221892104) (lf 2105599) (lf 2105599))) (node (node (lf 99517145063557) (lf 7896107267041817853976) (lf 1044926379994791974) (lf 99517145063557)) (node (lf 117111747322053) (lf 9150512897748741242926) (lf 117111747322053) (lf 117111747322053)) (node (lf 761945) (lf 1157560354500165658) (lf 761945) (lf 761945)) (node (lf 3490079) (lf 891789696731332620) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9887797121270329483268) (lf 3539291) (lf 7453367389375915655182) (lf 9887797121270329483268)) (node (lf 855780697969049742) (lf 8043744272225569259548) (lf 1044943972181000242) (lf 855780697969049742)) (node (lf 130305886871693) (lf 9150566955237920948296) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773255855) (lf 141300398456900) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14295670941) (lf 9371648630159615164432) (lf 8781388854094412939290) (lf 14295670941)) (node (lf 8120639543) (lf 9298140884738121613342) (lf 8781713156148537688168) (lf 8120639543)) (node (lf 1531274456747122756) (lf 141296371925000) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 8389615675) (lf 7231763262812585050120) (lf 8389615675) (lf 8389615675))) (node (node (lf 12684861595) (lf 7379454317788934766616) (lf 1107975676205809700) (lf 12684861595)) (node (lf 4228243487) (lf 8855220876281263800364) (lf 4228243487) (lf 4228243487)) (node (lf 16846119067) (lf 738678859641421846) (lf 16846119067) (lf 16846119067)) (node (lf 3416479) (lf 7305550241306580729868) (lf 3416479) (lf 3416479))) (node (node (lf 1384489) (lf 8043744270026546003992) (lf 909818391979180070) (lf 1384489)) (node (lf 14430101703) (lf 7822320306140008218676) (lf 14430101703) (lf 14430101703)) (node (lf 1810593) (lf 1157560355171254308) (lf 1810593) (lf 1810593)) (node (lf 3162411) (lf 891789699818504204) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1155205) (lf 3473723) (lf 9076473702282449567758) (lf 1155205)) (node (lf 8560081976655523119240) (lf 9297870667660967264284) (lf 135247849472042) (lf 8560081976655523119240)) (node (lf 128107668906181) (lf 8855364996966898057270) (lf 128107668906181) (lf 128107668906181)) (node (lf 66528037642281) (lf 10804936746) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 25840603766799) (lf 3309935) (lf 1071934784425279502) (lf 25840603766799)) (node (lf 16174686381) (lf 7527046288075924013086) (lf 1126029657402867762) (lf 16174686381)) (node (lf 61029271330831) (lf 9298140911126400680014) (lf 61029271330831) (lf 61029271330831)) (node (lf 1666398940256174130) (lf 111061479882826) (lf 1666398940256174130) (lf 1666398940256174130))) (node (node (lf 118209782210711) (lf 7379508356586416799760) (lf 891797393312727066) (lf 118209782210711)) (node (lf 34638576050203) (lf 6863008542915004121128) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564384919) (lf 882794047046451212) (lf 14564384919) (lf 14564384919)) (node (lf 68727329366077) (lf 9076536749378697986056) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86441664369572614550765582) (lf 7822203197156533583896) (lf 8781541981979301953572) (lf 86441664369572614550765582)) (node (lf 1056829) (lf 9371927868729675431980) (lf 1056829) (lf 1056829)) (node (lf 14832803997) (lf 1157560354231730198) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 7231862344203410636812) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9740205152083120300036) (lf 3211591) (lf 8781388847497343172622) (lf 9740205152083120300036)) (node (lf 90671650296583557193433100) (lf 7379481341585722294300) (lf 1044946171204288554) (lf 90671650296583557193433100)) (node (lf 120410416455883) (lf 8855355991966666555450) (lf 120410416455883) (lf 120410416455883)) (node (lf 68726792233005) (lf 135250735710250) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927837191354318991) (lf 3473785) (lf 747680009300525078) (lf 927837191354318991)) (node (lf 11363716799950966136868) (lf 9371765731446508404766) (lf 1062957271984472132) (lf 11363716799950966136868)) (node (lf 8781650092566125265038) (lf 88520082333708) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7986667575) (lf 141303082811500) (lf 7986667575) (lf 7986667575))) (node (node (lf 50031738724379) (lf 5829873772398985314328) (lf 9224263834251578359834) (lf 50031738724379)) (node (lf 4094124085) (lf 9371783751342576058408) (lf 4094124085) (lf 4094124085)) (node (lf 8120901705) (lf 1157509776159227918) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711701987074490430) (lf 891787497708077064) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1319069) (lf 7896026202248525037592) (lf 91262820892710) (lf 1319069)) (node (lf 1450145) (lf 7600959373956556062766) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 1157533966220705818) (lf 14967070927) (lf 14967070927)) (node (lf 3277083) (lf 9076545758776975998988) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13624254603) (lf 3490125) (lf 78073110544398) (lf 13624254603)) (node (lf 61026184060967) (lf 8043618171436002656284) (lf 135247850012714) (lf 61026184060967)) (node (lf 59928551661581) (lf 9372062984415078187066) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574767) (lf 135250735710258) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 114908697043081) (lf 3506559) (lf 882787998121885718) (lf 114908697043081)) (node (lf 101717107859607) (lf 9298059819944828796958) (lf 1107994367904088134) (lf 101717107859607)) (node (lf 14027432081) (lf 88519813251080) (lf 14027432081) (lf 14027432081)) (node (lf 66528306077753) (lf 5682227753418909384712) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 981886983818403978) (lf 7822131139562495524888) (lf 7231871364596804927524) (lf 981886983818403978)) (node (lf 16980091061) (lf 9150566937645734903848) (lf 16980091061) (lf 16980091061)) (node (lf 67626341195803) (lf 1157552657113350158) (lf 67626341195803) (lf 67626341195803)) (node (lf 3162371) (lf 909801899304763400) (lf 3162371) (lf 3162371))) (node (node (lf 98967590576260) (lf 9298059816646293913624) (lf 1107976775717503014) (lf 98967590576260)) (node (lf 112163609419908) (lf 9150548926545760272430) (lf 112163609419908) (lf 112163609419908)) (node (lf 1056857) (lf 90170758414372) (lf 1056857) (lf 1056857)) (node (lf 3309861) (lf 1071933684510507020) (lf 3309861) (lf 3309861)))) (node (node (node (lf 112709673787531) (lf 3440993) (lf 9076680867865308987406) (lf 112709673787531)) (node (lf 8781505959783715618958) (lf 9371927859933582409756) (lf 1107994367903711282) (lf 8781505959783715618958)) (node (lf 121509793800333) (lf 9372062992111659581512) (lf 121509793800333) (lf 121509793800333)) (node (lf 111225898279995991999184976) (lf 1157536168196784198) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 116560313417880) (lf 7379409277394614468624) (lf 747682203894595610) (lf 116560313417880)) (node (lf 8120639513) (lf 7379472340983537303592) (lf 9076870068527682142312) (lf 8120639513)) (node (lf 14564368581) (lf 725157614727577612) (lf 14564368581) (lf 14564368581)) (node (lf 69827243499579) (lf 8781289765007005958152) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14832345229) (lf 7895963151853741735960) (lf 909817289648783396) (lf 14832345229)) (node (lf 12819325103) (lf 7379535393577343860780) (lf 12819325103) (lf 12819325103)) (node (lf 6241869909) (lf 141297310842902) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 5682272791614206427148) (lf 3547567) (lf 3547567))) (node (node (lf 57727112241189) (lf 9372062965723380514840) (lf 8781695105466144456742) (lf 57727112241189)) (node (lf 48933166964805) (lf 9372026952319524274228) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105553) (lf 141298384650278) (lf 2105553) (lf 2105553)) (node (lf 3309867) (lf 8781695091172493295628) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 1089541) (lf 3457325) (lf 1071933684913651724) (lf 1089541)) (node (lf 89464347826477860678565896) (lf 6641539521041959993372) (lf 1071947978564812838) (lf 89464347826477860678565896)) (node (lf 57729259970569) (lf 8855274924974350483510) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908935) (lf 1157536166049300518) (lf 1908935) (lf 1908935))) (node (node (lf 112710479126669) (lf 3178857) (lf 9076689875064563744782) (lf 112710479126669)) (node (lf 3288703017) (lf 6641584558137745408030) (lf 111058459639858) (lf 3288703017)) (node (lf 8707854109071898083468) (lf 9371900864724097204300) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192107241) (lf 1157555959406379078) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 30238650343447) (lf 6420241635954756255760) (lf 8781397861293667696666) (lf 30238650343447)) (node (lf 12416622761) (lf 7379481348182792060968) (lf 9076870070726705397868) (lf 12416622761)) (node (lf 14564368581) (lf 693631317086257164) (lf 14564368581) (lf 14564368581)) (node (lf 1144052860663316666) (lf 675614718681071624) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 52228882915351) (lf 9371702677753190219800) (lf 1107975676205875236) (lf 52228882915351)) (node (lf 17114325175) (lf 9371783753541599313964) (lf 17114325175) (lf 17114325175)) (node (lf 8389369941) (lf 909815645481811990) (lf 8389369941) (lf 8389369941)) (node (lf 3326217) (lf 6125012663782550487052) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3440961) (lf 7305604285601620901902) (lf 13221798021)) (node (lf 1342104577880981547) (lf 7600815248872875294748) (lf 1071964470836232234) (lf 1342104577880981547)) (node (lf 7969930299079227113608) (lf 9372026953419035902006) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175145129) (lf 108862456250410) (lf 16175145129) (lf 16175145129))) (node (node (lf 1216014783430770703) (lf 3457393) (lf 693636808805924886) (lf 1216014783430770703)) (node (lf 3691421747) (lf 7379481342685233922078) (lf 137447141703730) (lf 3691421747)) (node (lf 131405666967755) (lf 9372062995410194464846) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727597867093) (lf 1157554862176436328) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 117659959279767) (lf 7527109330774125920272) (lf 84670180376602) (lf 117659959279767)) (node (lf 67623924883483) (lf 8043600163634562908200) (lf 67623924883483) (lf 67623924883483)) (node (lf 16577650887) (lf 1157552656979132428) (lf 16577650887) (lf 16577650887)) (node (lf 1153060609606779068) (lf 747672312719130632) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 7010483411371519295630) (lf 9297942723055982067736) (lf 9076707901557701165092) (lf 7010483411371519295630)) (node (lf 1564857) (lf 7896026214343152943150) (lf 1564857) (lf 1564857)) (node (lf 6376087639) (lf 747686059164614682) (lf 6376087639) (lf 6376087639)) (node (lf 3227927) (lf 738667312487628812) (lf 3227927) (lf 3227927)))) (node (node (node (lf 92919001391241) (lf 3457353) (lf 7231871352502177021966) (lf 92919001391241)) (node (lf 103915460010125) (lf 6862999529118679597084) (lf 1062977062656868394) (lf 103915460010125)) (node (lf 981897982156300426) (lf 9371873833230728282170) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 139104396091597) (lf 141300532297778) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 44531361898509) (lf 3375485) (lf 1071939182068580374) (lf 44531361898509)) (node (lf 31339772796951) (lf 8043618172535514284062) (lf 1126007667170377796) (lf 31339772796951)) (node (lf 7583965261) (lf 725156514947497992) (lf 7583965261) (lf 7583965261)) (node (lf 16712130743) (lf 141303217029230) (lf 16712130743) (lf 16712130743))) (node (node (lf 87421711769739) (lf 7600761203478323494936) (lf 9076843004048964386842) (lf 87421711769739)) (node (lf 4094074909) (lf 8855337967672552390696) (lf 4094074909) (lf 4094074909)) (node (lf 16711885015) (lf 88520215838734) (lf 16711885015) (lf 16711885015)) (node (lf 9445881521099197104318) (lf 74774575726600) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 24741763391493) (lf 7379535382582227583000) (lf 1062940778772643878) (lf 24741763391493)) (node (lf 46734412161093) (lf 7600977388355065577518) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 1062938033081122842) (lf 14967038111) (lf 14967038111)) (node (lf 3440925) (lf 1044912086343565324) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1155085) (lf 3473749) (lf 1044913185855258638) (lf 1155085)) (node (lf 61026049810447) (lf 8043681221830785957916) (lf 1044942872669356082) (lf 61026049810447)) (node (lf 130306155323595) (lf 9298077857433082495048) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175194287) (lf 1157533969039278148) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537345157) (lf 7600743184681767469072) (lf 9076707893861119770646) (lf 10537345157)) (node (lf 1107989974287310998) (lf 8855364983772758523934) (lf 8781713139655863271498) (lf 1107989974287310998)) (node (lf 14698602709) (lf 1157533965012746248) (lf 14698602709) (lf 14698602709)) (node (lf 1153058410315055288) (lf 7231754255613330292744) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 51131384569883) (lf 9297870665461944008728) (lf 90163309264932) (lf 51131384569883)) (node (lf 4228341815) (lf 9298275998224501112872) (lf 4228341815) (lf 4228341815)) (node (lf 14832853195) (lf 88520216444942) (lf 14832853195) (lf 14832853195)) (node (lf 3252619) (lf 1071931485890396168) (lf 3252619) (lf 3252619))) (node (node (lf 161631833489447) (lf 7896134288639582126104) (lf 9076680881059448520742) (lf 161631833489447)) (node (lf 1468220762757857351) (lf 9150666020136072118318) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1827033) (lf 909817295487451172) (lf 1827033) (lf 1827033)) (node (lf 3260711) (lf 8560172032700990390284) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 2483134469) (lf 3277107) (lf 1125976880844800012) (lf 2483134469)) (node (lf 128104447402149) (lf 7526983236581629083676) (lf 107756703334442) (lf 128104447402149)) (node (lf 119310502125765) (lf 7896107283534492270646) (lf 119310502125765) (lf 119310502125765)) (node (lf 1958055) (lf 1157555957258895398) (lf 1958055) (lf 1958055))) (node (node (lf 6346382602072256233604) (lf 3178861) (lf 8707908115977032499214) (lf 6346382602072256233604)) (node (lf 7583703081) (lf 7527028273677414498334) (lf 1071984262045827122) (lf 7583703081)) (node (lf 43435743043599) (lf 9372062994310682837068) (lf 43435743043599) (lf 43435743043599)) (node (lf 9445818463007429755056) (lf 1157562556476244038) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1252030385236410391) (lf 7600833256674315042832) (lf 882790193923702810) (lf 1252030385236410391)) (node (lf 16711622825) (lf 9371729708147047514152) (lf 1108016358136643694) (lf 16711622825)) (node (lf 65427317907479) (lf 747686058225090572) (lf 65427317907479) (lf 65427317907479)) (node (lf 2072701) (lf 9224065665972369047560) (lf 2072701) (lf 2072701))) (node (node (lf 34636696838159) (lf 7895981166252251250712) (lf 8560172045895129923620) (lf 34636696838159)) (node (lf 9371806279240076607646) (lf 8043699245025388494892) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369885) (lf 1062938032812687382) (lf 8389369885) (lf 8389369885)) (node (lf 3326221) (lf 8559982881516640485388) (lf 3326221) (lf 3326221)))) (node (node (node (lf 40133315338245) (lf 3547567) (lf 9224065669270903930894) (lf 40133315338245)) (node (lf 163831125229611) (lf 7379472334386467536924) (lf 909835981346619434) (lf 163831125229611)) (node (lf 8560262142083443753096) (lf 7822320309438543102010) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789159081) (lf 127554154201130) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 113810124972175) (lf 3391859) (lf 7453223278585886048278) (lf 113810124972175)) (node (lf 1482805) (lf 7379508364282998194206) (lf 9076689904751377694788) (lf 1482805)) (node (lf 131406606491851) (lf 9372081014206750490710) (lf 131406606491851) (lf 131406606491851)) (node (lf 2023543) (lf 141302814376040) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028833030774792) (lf 7600959357463881646096) (lf 882790197145141274) (lf 10330573028833030774792)) (node (lf 138001528610971) (lf 7379535391378320605224) (lf 138001528610971) (lf 138001528610971)) (node (lf 9076798002144061472918) (lf 141296640360460) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827243729007) (lf 909801896485928968) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 8191210140627843072142) (lf 7600869289869380583448) (lf 9076861023945032040484) (lf 8191210140627843072142)) (node (lf 1548473) (lf 7527109347266800336942) (lf 1548473) (lf 1548473)) (node (lf 6376054863) (lf 84665751052314) (lf 6376054863) (lf 6376054863)) (node (lf 3408153) (lf 747674507313201164) (lf 3408153) (lf 3408153)))) (node (node (node (lf 756688309946753156) (lf 3195211) (lf 8781397854696597929998) (lf 756688309946753156)) (node (lf 1062952877965025444) (lf 8043600157037493141532) (lf 1126027458379579434) (lf 1062952877965025444)) (node (lf 1679437) (lf 9150566947541339553850) (lf 1679437) (lf 1679437)) (node (lf 138554573168844) (lf 141302814277682) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 44533509398537) (lf 3473789) (lf 1071939182068645910) (lf 44533509398537)) (node (lf 30239992635415) (lf 9371783745845017919518) (lf 9076707920249398837318) (lf 30239992635415)) (node (lf 7583965201) (lf 725162012505718792) (lf 7583965201) (lf 7583965201)) (node (lf 140204310192311) (lf 1157562559160598638) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 120407060603019) (lf 6420178589958019465240) (lf 9224434971037418749978) (lf 120407060603019)) (node (lf 8389107741) (lf 9371864816135868874792) (lf 8389107741) (lf 8389107741)) (node (lf 14564368537) (lf 882794047180668942) (lf 14564368537) (lf 14564368537)) (node (lf 1056893) (lf 8560172030501967134728) (lf 1056893) (lf 1056893))) (node (node (lf 1315079681447600132) (lf 7527172385566955733016) (lf 882796790993535014) (lf 1315079681447600132)) (node (lf 1459208065542299652) (lf 7896134300734210031662) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 778333) (lf 88521021751322) (lf 778333) (lf 778333)) (node (lf 3359007) (lf 1107962482066276364) (lf 3359007) (lf 3359007)))) (node (node (node (lf 42334217707533) (lf 3539287) (lf 1107963581577969678) (lf 42334217707533)) (node (lf 105015105872015) (lf 9371864809538799108124) (lf 1107993268392067122) (lf 105015105872015)) (node (lf 112713566560397) (lf 9150512912042392404040) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718415) (lf 1157554859760517188) (lf 17114718415) (lf 17114718415))) (node (node (lf 14295441541) (lf 6862891436130552741904) (lf 738675004102967322) (lf 14295441541)) (node (lf 1515577) (lf 8043744273325080887326) (lf 9076870052035007725642) (lf 1515577)) (node (lf 1786070) (lf 1157554855733985288) (lf 1786070) (lf 1786070)) (node (lf 8523849851) (lf 9224002615577585745928) (lf 8523849851) (lf 8523849851))) (node (node (lf 85837127663781805736280076) (lf 6641584554839210524696) (lf 1062939679261016100) (lf 85837127663781805736280076)) (node (lf 4228309039) (lf 7527055302971760164908) (lf 4228309039) (lf 4228309039)) (node (lf 14967070875) (lf 1125988427059118094) (lf 14967070875) (lf 14967070875)) (node (lf 3318163) (lf 6051171644292049518604) (lf 3318163) (lf 3318163))) (node (node (lf 12282306727) (lf 9298086838244058185752) (lf 891803993469665318) (lf 12282306727)) (node (lf 118211393167559) (lf 9372080992216517935150) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810649) (lf 1071946882073083940) (lf 1810649) (lf 1810649)) (node (lf 3457321) (lf 9224254819355742208012) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1122437) (lf 3359031) (lf 7305586271203111387150) (lf 1122437)) (node (lf 128104447385737) (lf 8043492070646436053020) (lf 129749620244522) (lf 128104447385737)) (node (lf 128106595147913) (lf 9371846809433940754486) (lf 128106595147913) (lf 128106595147913)) (node (lf 1108016365787725990) (lf 1157560355305472038) (lf 1108016365787725990) (lf 1108016365787725990))) (node (node (lf 7527046286980775231620) (lf 3211631) (lf 9224416950041839468558) (lf 7527046286980775231620)) (node (lf 16174686383) (lf 6420241643651337650206) (lf 1071986461069115442) (lf 16174686383)) (node (lf 61029271330887) (lf 9371909873022863589454) (lf 61029271330887) (lf 61029271330887)) (node (lf 1007735) (lf 1157554860163170378) (lf 1007735) (lf 1007735))) (node (node (lf 100615985504407) (lf 7379481334988652527632) (lf 1107970178647670810) (lf 100615985504407)) (node (lf 33539064422427) (lf 7822230227550390878248) (lf 33539064422427) (lf 33539064422427)) (node (lf 103367511432038939215052822) (lf 88520081686540) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732019293) (lf 7231862342004387381256) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 86441664234464075638292494) (lf 7379481339386699038744) (lf 9224254832549881741348) (lf 86441664234464075638292494)) (node (lf 1056831) (lf 8855364991469339918380) (lf 1056831) (lf 1056831)) (node (lf 14832853149) (lf 88520753315862) (lf 14832853149) (lf 14832853149)) (node (lf 3375377) (lf 6125057699778824273932) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40134926016521) (lf 3293509) (lf 7231862345302922264590) (lf 40134926016521)) (node (lf 59926403964965) (lf 9371720694350722990108) (lf 108859436351530) (lf 59926403964965)) (node (lf 181424653697099) (lf 9150485882748046737466) (lf 181424653697099) (lf 181424653697099)) (node (lf 68727060930637) (lf 141303216980010) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 783713206245908618) (lf 3408249) (lf 9224110709665224228886) (lf 783713206245908618)) (node (lf 64325524299813) (lf 7600878300367170224158) (lf 9076707919149887209540) (lf 64325524299813)) (node (lf 8191291231262545068174) (lf 9372063014101892137072) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69827109511223) (lf 1157562558757945448) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1269787) (lf 8855364976076177129488) (lf 8560181047596826542106) (lf 1269787)) (node (lf 1126004373065261210) (lf 8043618178033072422952) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 5973401625) (lf 725162012908371982) (lf 5973401625) (lf 5973401625)) (node (lf 115457138711704186634747966) (lf 1107960283043020808) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 270361) (lf 7527091320773662916632) (lf 1107975676206415908) (lf 270361)) (node (lf 1515697) (lf 9150422825756193669166) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 882794047985975322) (lf 6375989279) (lf 6375989279)) (node (lf 3522841) (lf 8707610877302113878028) (lf 3522841) (lf 3522841)))) (node (node (node (lf 900812294652559497) (lf 3342667) (lf 891790796242894862) (lf 900812294652559497)) (node (lf 8707709976289488437388) (lf 7600896313666168111132) (lf 130849669234730) (lf 8707709976289488437388)) (node (lf 59928551710733) (lf 9298239979323086733370) (lf 59928551710733) (lf 59928551710733)) (node (lf 1135039063399170220) (lf 141303216980018) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 79724190736521) (lf 3383707) (lf 7305793441184017317910) (lf 79724190736521)) (node (lf 65425170161687) (lf 7896107270340352737310) (lf 1071965570750857286) (lf 65425170161687)) (node (lf 14027448465) (lf 1157516372826439688) (lf 14027448465) (lf 14027448465)) (node (lf 66528440393817) (lf 141304022384756) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 837756402579759242) (lf 7379409281792660979736) (lf 1125984577426194458) (lf 837756402579759242)) (node (lf 16980091067) (lf 7896161319033439420456) (lf 16980091067) (lf 16980091067)) (node (lf 1794139) (lf 909815644944941070) (lf 1794139) (lf 1794139)) (node (lf 2105597) (lf 8781541966586139164680) (lf 2105597) (lf 2105597))) (node (node (lf 810742502202318980) (lf 8043681219631762702360) (lf 1062940778772709414) (lf 810742502202318980)) (node (lf 117111478853765) (lf 9298086850338686091310) (lf 117111478853765) (lf 117111478853765)) (node (lf 761937) (lf 1125988427864424474) (lf 761937) (lf 761937)) (node (lf 3522847) (lf 909804095509250060) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9887797121271134789636) (lf 3318163) (lf 8560172033800502018062) (lf 9887797121271134789636)) (node (lf 1071961176731410598) (lf 8855419025868775440412) (lf 1062958370958917682) (lf 1071961176731410598)) (node (lf 130306155323589) (lf 9298239987019668127816) (lf 130306155323589) (lf 130306155323589)) (node (lf 1144046262788145326) (lf 1126007669787672644) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 14295670917) (lf 6198817656675055681552) (lf 738675009069023258) (lf 14295670917)) (node (lf 8120639541) (lf 9371927861033094037534) (lf 9076861061328427384936) (lf 8120639541)) (node (lf 1531287651155116117) (lf 1107974028146950152) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 68727731871803) (lf 7305550239107557474312) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 14832345243) (lf 7527028270378879615000) (lf 1125990074983727140) (lf 14832345243)) (node (lf 8523341871) (lf 9297942734051098345516) (lf 8523341871) (lf 8523341871)) (node (lf 138003407790235) (lf 747686058896179222) (lf 138003407790235) (lf 138003407790235)) (node (lf 3449251) (lf 8559928838321111941132) (lf 3449251) (lf 3449251))) (node (node (lf 26940786663461) (lf 9150548914451132366872) (lf 9076707902657212792870) (lf 26940786663461)) (node (lf 117661570236615) (lf 7896107282434980642868) (lf 117661570236615) (lf 117661570236615)) (node (lf 1777873) (lf 91270269976614) (lf 1777873) (lf 1777873)) (node (lf 3195179) (lf 8560199054298754662412) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 11074117765) (lf 3506491) (lf 6051225688587089690638) (lf 11074117765)) (node (lf 8560118005452542083208) (lf 9371657643955939688476) (lf 137447141163050) (lf 8560118005452542083208)) (node (lf 119310502109321) (lf 9371873831031705026614) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129453998121) (lf 8657453098) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 43432789811215) (lf 3342703) (lf 9076870019049658892302) (lf 43432789811215)) (node (lf 11879653521) (lf 8043555122140730982430) (lf 130849669234738) (lf 11879653521)) (node (lf 100948774286038799349235726) (lf 9371927887421373104206) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389599349) (lf 141300801110090) (lf 8389599349) (lf 8389599349))) (node (node (lf 100066162573463) (lf 7379517363785671557136) (lf 909811792090644506) (lf 100066162573463)) (node (lf 67624193450011) (lf 7379517376979811090472) (lf 67624193450011) (lf 67624193450011)) (node (lf 135804250415303) (lf 1157532865769537548) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672658288700) (lf 9224110701968642834440) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 87421577519247) (lf 7895990173451506008088) (lf 891802893958037540) (lf 87421577519247)) (node (lf 466993) (lf 9372026947921477763116) (lf 466993) (lf 466993)) (node (lf 16980353229) (lf 1125988427595989014) (lf 16980353229) (lf 16980353229)) (node (lf 3490065) (lf 7305649320498383061004) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9740205152083657170948) (lf 3227975) (lf 738668411999256590) (lf 9740205152083657170948)) (node (lf 90673421238059478307651596) (lf 7600842270470639566876) (lf 1071967769371164714) (lf 90673421238059478307651596)) (node (lf 113813212455051) (lf 9298077849736501100602) (lf 113813212455051) (lf 113813212455051)) (node (lf 1639378441600868428) (lf 141303753916458) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 927837191354310794) (lf 3506553) (lf 82466727870486) (lf 927837191354310794)) (node (lf 12416622757) (lf 7379535385880762466334) (lf 9224434994127162933316) (lf 12416622757)) (node (lf 8781650092016033906830) (lf 88520216551438) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826975031351) (lf 1157560360003092588) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 50031738740763) (lf 6198808653873847435288) (lf 909811794909413402) (lf 50031738740763)) (node (lf 4094124077) (lf 7527172394363048755240) (lf 4094124077) (lf 4094124077)) (node (lf 5973286937) (lf 738678859104550926) (lf 5973286937) (lf 5973286937)) (node (lf 140204578889967) (lf 909801896485994504) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1319065) (lf 8043600154838469885976) (lf 882796790993469478) (lf 1319065)) (node (lf 2105521) (lf 7822320302841473335342) (lf 2105521) (lf 2105521)) (node (lf 17114587355) (lf 909815645750247450) (lf 17114587355) (lf 17114587355)) (node (lf 3293467) (lf 76969169731596) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10403045515) (lf 3359055) (lf 1125977980355821582) (lf 10403045515)) (node (lf 34637770743847) (lf 8855274910680699322396) (lf 137447141703722) (lf 34637770743847)) (node (lf 100344237589254090412032012) (lf 9372080998813587701818) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856700463) (lf 141303753916466) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 6493974569610265067656) (lf 3539327) (lf 9076680872263355498518) (lf 6493974569610265067656)) (node (lf 105015642742935) (lf 8043699237328807100446) (lf 1126008766682005574) (lf 105015642742935)) (node (lf 16174948553) (lf 141296371384328) (lf 16174948553) (lf 16174948553)) (node (lf 113643749955258445950812216) (lf 6051162634893771505672) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 981886983952621706) (lf 7895918115857467949080) (lf 7453232293481722200100) (lf 981886983952621706)) (node (lf 12684992669) (lf 9298140890235679752232) (lf 12684992669) (lf 12684992669)) (node (lf 67626072629275) (lf 1062938032275816462) (lf 67626072629275) (lf 67626072629275)) (node (lf 3187075) (lf 9076707886164538376200) (lf 3187075) (lf 3187075))) (node (node (lf 1368103) (lf 9371846792941266337816) (lf 1125991174495420454) (lf 1368103)) (node (lf 116561655931012) (lf 9371909855430677545006) (lf 116561655931012) (lf 116561655931012)) (node (lf 1056849) (lf 141298250432548) (lf 1056849) (lf 1056849)) (node (lf 3326245) (lf 76973598982156) (lf 3326245) (lf 3326245)))) (node (node (node (lf 95118293049483) (lf 3473761) (lf 9224254820455253835790) (lf 95118293049483)) (node (lf 1071961176664227982) (lf 9372026939125384740892) (lf 1126008766681628722) (lf 1071961176664227982)) (node (lf 130305886822541) (lf 9372081006510169096264) (lf 130305886822541) (lf 130305886822541)) (node (lf 111225898279995991999184944) (lf 1044943976006484038) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 116560313385092) (lf 7895918111459421437968) (lf 7231871359099246788634) (lf 116560313385092)) (node (lf 12416639157) (lf 7600833269868454576168) (lf 1108013059601760360) (lf 12416639157)) (node (lf 1777877) (lf 1157503178955145228) (lf 1777877) (lf 1777877)) (node (lf 8255135803) (lf 639585921662042120) (lf 8255135803) (lf 8255135803))) (node (node (lf 8117414157133615939724) (lf 8043537104443686584344) (lf 1044925280483164196) (lf 8117414157133615939724)) (node (lf 12819325087) (lf 7527109346167288709164) (lf 12819325087) (lf 12819325087)) (node (lf 6241869901) (lf 88520752775190) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 6051207673089068548108) (lf 3383707) (lf 3383707))) (node (node (lf 57727112241161) (lf 9372080980121890029592) (lf 1044926380800540710) (lf 57727112241161)) (node (lf 57729259987013) (lf 9372080995515052818484) (lf 57729259987013) (lf 57729259987013)) (node (lf 1712289) (lf 1157532867514368038) (lf 1712289) (lf 1712289)) (node (lf 3326251) (lf 1044912087149379596) (lf 3326251) (lf 3326251)))))))
set_option maxRecDepth 524288 in
private def p38427 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41409b8183048e4fb409e834127e6090c12582310192032c0dc800927be0744a038365075a167ca048b5f0e9e163c3d1832902e21f143e584390eea1dec426884f10aa228c468875f0ec61dbc3908887111e1e943fe810f0456190c17a82670c4a1a0a5afd405020a2d7ca0487a3058e4fec5445409930a4f6c5a543298682002490b8329103210e43bf884d0f861d7c0b8888f0b1e1912a03d405034e0f0c4a585f910a550160dd81bf1295500e7108e1d078550068de869523954fee2e081a8a7f337dc6fc83c2a7e7090c123816702c2060c09b8105005e00ac016809b0052001c9f693ef00ba4fe49f593f327be4fec0e881f307124fd29f9d3f327be4fec0e893ff870a4fd29fed1cf064246fa5afcb5f164e0b1c3d153fba7f60c847258e4907854fee7158e2d07854fe68e1832123a54fb69fb93ed074e0ee415f81a701f20c3454553f786621e441d393df03a24fd654693db12954fce15f830301f14fc61bd8330a7df001c00253eda7be07444b993db165d4fae15f820b03b54f7e07c93df26e54fa655393db129d4f9e38587570b3f167c39553bf8ec64efa9f2c38b0e094f8e3de889b0ff54f868d3869123494f7e2a78852a7bb10dc9ac822ca7b706fc2a9813490a706fc09a479183760dfc0d3463f8f222314427416782ce060c31f8852a7b3029c9ebce1f107d214e016802b10a600247df8fcf059e4ee4134860b1f954f2e05387e51c3f22cc3c94d1991ae2062429c2d927ad1cf63a685b50e791ea63a6873c8f471d3c2c783a302e22094320c8cb0f8917663a9868305ab0e8c45388a91051059e31f8183005600b406485d902ce028416a82cf27ad144e3a787530c810b560b0802f005600b40dc80c1001a001c16a83410a2616bc2ab800d241e1dae28284ec8b5f05143de876b10a610ea289c5130122483c23792128a27017490942d5800e002c00681610b5e387c16a93d68a1b232c45142d580120b6416a8823104a1dfc3ba886b0f8a05c42e785d50b1a163c28683e90a261e8a286cd191075059e0c1863f0bb20584015802d01820034005800727720b3c70f93cb069e059c28685af8b5e0264907847f242d16be8b3824b242d1436016802b27720b3c16c81e50056032c0dc800d00121f843f287e70ebe1d9c3b5888f0f261ea405381111c3e143490e8611242114362d7848f0a1a178c43d877510b2117c32253cb805a00ac0c193b9059e18fc2ec8161019206e400482d5104a1dd43e281710b0616342c793cb03c91e8e3228111111e230c3d153cb8182003400387e10fc61d7c3b1888f109e19149e5843924251766015802d019206e4004800b069608f440188070eea1de441287c902e2176416a93d7821e1ea43b587e703cd0b5616482d507454f5646b886aa7a7228442fc8d710bd4f463fa93cf9186223a9e6d35908714f2e02e809108de11d493453c9a6c61fda31fc63f005a4f1e1309363277f1fdc11553bd84561fd468cc75f111e191231fc02d0056060c13093b905aa0b241678161019206e406080090016001c118834b277a05c43e287c90eea1de44128807074609043a787531a320264227863f111e1d7c3f081e4a77b060c015802d04c24ee416782d905920b549de8111069600240dc80c90462058406080070b0616340f287e30fca1d8c3b3884f0f2610e405393bf09364f0c047805d25124f163059284a7873f749e0c60b1fc14efe2ec83a310461dfc43585d50b9e144a9dec261005a1ea43b587e703c94eee40988150eea1ddc41287c7074617640b853b983c6043c9dbc7e7276b226c3d453b38eb61d5c3aa8ca90cba328a9d8c26304d235229d7c5fd0be6001400d8b3b802a121a59cc75b0eb22cec597861b16714eb69c583e8908321dc4205367a6ce10ea3b2c76500014eae130822ea7531b5471d53a783ca07349d2c7d90fc14e8e02c9376a74306040a247738ee61ffa9cfc7fd273b00043b6c76f0ed94e6e21d9399a6b208ba9cbd34f07d14e563b987eaa7271fac1f693918ee6210a9c7c8c50f214e362948126a717210443b87e8a713006c002538780460012612c75b0eb2187c3108c2490a322cc42853858026073a3efc7730fbd4e0e010846f07c14e063ec87f4a66f000499b81ce983b198432e8c1ca6ff01bc694537d84c608aa9bdc26903d13a36765848d1d194de61ff83e8a6ef008400253758eae1d549988704a6e7008c08053718d2235a29b7c75b0eb217f42fc8607084e18ca9b6c2cf1b391f6646187d8a6d70074002478991861e229b4c0250a0a0402407c89b101d4d9e000885126cb22cc3b25363a63a07929b0c6051d954d7e35f8beca6bb004c0e55343a6ae10ea5bbc75b0eae4d0c5bb535ba6960f3a9acc7fd26af21dc42a4de99bd207f47495355891a4d4e21d935187da4d3e995884ea69b10e41e9934b909a4d264618830a68f1a4476353458d220b646cc53438eb61d5c31d863d17d12dde5bb863716e94d0675186911d3d4cfe9948ec6a65b4cb471d533d85b2079a99dc1cd2673000499bc7d911861d7299ac05900094cce6ea86911ba14cc61da83ad06614cbe0f4931f045d4cb63488e3ea657231441e53298d223b2a3fcc8b30ff14c9e11c8457171d4c9629484eea647098c98c932183d24c7e3fb931d918a1f8a98dc48d07d94c66131822ea62f17f42fc83ef0849) (ReplayFast.packedGroup 6 0x2b6e1a482f706a71aa41a941a78052002c004800d0372032c064802d005600bc09b818302ce090c082809b0376069c0d4838507120e349f28365074a17942f385e90b96223c0bf894715361d3419c894127e62b6c4b680a112f14fce4cb80a113a1346e314822295bb1adc35f89f695b703d4014800715a22b56314842e95a3001404083e086730cf417882a507460ce415c4a9b935202844f84947932602844dc4941932202844d7488f928202844a34243820a026c0df88530a62179c2f785f90a9e154c2aa854903522a3456b8ad515b628343a880e9155e1aac17b824304ca16142c38ad115ba0d8c1e1817f06ca023454d834506a70af41d183399026232c41242658ea213ec431877510f622dc2f1850f0dbd090e14c829515364fa41a282bd102620543ba8777104a20141d182650479059e0c18137020a00ac01680c90372026c004800b04861bb40b382ef074e0ebc9fd833912960c1c180895112a64fcc19a87a286730ebc1d3830d27ea0cd454541678486059c0c18105005e00ac01680cb0372026c00680090052001c9fb888f12960ce44ab800d001200a40038353074a506416186ed02c203ec2a5941328363ec21a9c009001600a41a98d1b06a20b044aa83251f350d4e004800b0052001c1a9869b1f351eee45987ba86a704dc0ee8353064e0c947df4339805200ac08293f7030600bc0038009001a06e4065802d0486223c4ab894b28420eb41d483a528320ce49fed3fd0431504e1d683a9074a1424a098727069e259a19cc6ed02c204dc0e8894d06720d2c4aa80fb28265072a10c02900564fdc017802d02c2030404d800d0016001c7cb942128460d444aa8327064a459aa11c6ed02c204dc07d83370a0a255419391689bc7378c6f083c2a843255c4a5816103a2026409b82c101f60ca41ea941d864e502e192920e9f2f001c07c488f820a214c2f785f90a9e154c2aa888f15b60e9456a86ed026e0f7c3938add06721a9c55f83272451090e0b38161030604dc082802f005600b406581b901360034004800b000e090ca0583a7075e0edc1dd93fb1f2e252c4ab830712a20d1ca10820b283a3e72a10c951068e05847d8941da826040a7cbc3b7075e0c2418683031512507c0eb8f97283a3e6aa0fc1db0499507616986131f51506e1079420a82714241ea89590b1a05c43e4877910b6118c31a872b12ce18dc4b184df0c5e1a3aa05c0070052002c004800d03720324016802b005e059c121810527ee504c1d683a9074a060ca05894b12ae506c0b080f901f60b0c2a5894d283a083ca0f94218c2a10aaa0fc34b0a120f544ac858d02e21f243bc8807048218d431e872b12cd50764a68fb104420f54317895912c618ec3298fb6a83700ac014810527ee060c01680070016002400681b9005e090ca05894b27be00a4015810527ee060c003800b001200340dc802d005e090ca05941982c203e2a05c161020a214c298854f0aa604045468ad50b12505c54d834b2815505e0e883df1f39504e0c1809b2825505631886eaa8270584082888f129603e468d83510582505c4aa4d1b826e0ca468d9413282a0f0c10494179f320c847cd54159a2e0c8468954139f5a0c847d74d1b9a360c8468a541185320d640e8940f9a1a342c1e1540d85320d640e8824c911f05840828853111e14c42a7855315362b541a58589281705c43e3877710ca13d29f9c34727e5501e0df88530bf20f0aa02c171057a1f1c45d8814a7ef04dc04d81bb034e04dc9f2813d28094f7e0e893de848705840c18137020a00ac01680c90372026c004800b000e090c1d383af27f60cc43d193f512960c1c07c53f586820bbc184830d06062a1c54493f3854a0d9c9ddd3bb0571090e121816702c2060c082802f005600b4060809b001a002c014800727ea02649f983a5280e0e940b0810527ed4fce0b0813727f64fcc07d895707aa152c26c915d0c2a109a9f9c16110a6153c9f98100a7eb04dc04d93f5074a4fdca03c2c301f14ff63048222a7ef214c2a782c302014fd69fd888f01f24f7e1ac82c2911f06fc42985f90a9e154c0808a8d0b3f0d6414c83c286a74fec1948353111d090e0b38161005e00ac016800d0052001c121859f02c2030404c8161030604dc082809b27be4fdc09e93f5280a4fcc07d89570a9613641ea93fd085e083c4a554058756026c0d483890bce17042e58853134202844f453f5826e4fec9fa93df27e603ec4ab854b09b20f549fe820f085d4fee0dd81a6a7ef04149ef82c1030604dc04d832927ca4fd408293df05820ca41d493f7041e4fec07d89570a9613649ffc3d5085d4fee08293f2a7ef08849f9862912ad4fce078885327db152427553e58756026c0d4837f0712179c2e5885316bf2724050899486530cc419481a7111f25549ed8abe8f472a2c18689548edf020c002475f8f960e8c3bd882a865306ec0df89548487090c125824702ce05840c1802f005600b406481b9013600340048029000e0ca4041859f020a04dc0b093ed027a0d049fb93df03a25014a0383ad0ebe1dbc9fe93ff06ca2d7c93893e503e51dbe28283e08ebf1cac2f2859503522a4a194c243048e05840c18137020a00bc015802d013600a4003859f27be0ca40e893ff280d167e15f80f9061a076a194c0c102c2001c048844f0052026c016802b005e)) (q (ReplayFast.packedGroup 6 0x7b413a44f98e9a05221cec1eb05c5069e318842d0c221ba20a4c9b5135a0b5c4e341418376043c082802f005a032406581b901360034004800b0052001c0a082ef074e0edc184830d06060c449fd81af0b82171c2e585cd073a069c0a480eb09f2168c16b8b27164a0e3c59145a3966a2cdc1c78b3289f32c6c58b838f1631069e016839d021e032404d80090016069c27ac2750c1e09ea1cec74d0ea22da219cc77711710b360b582b98bc61f14465887a834f06e40d38339068e05a43e287c70eea1ddc412881507460ae41668b2d06ee2c0a19cca27014228820d3cb0101422c520a0c1bb020a214c29885e70a9e154c2aa8549035206bc1b2837f070a0e241c681a7029603a41ce84f502821d343a88c7c828313e42be814117ee0ce460744f997f20ce460844f598e62fd4606875106710e7661b8751185e30c4619838f8afa05020d3c365034e2cbc5a48b1f144a0d043a882f5070f1d7c0b441a782020ea41b281a7147a29345358a6914a61d3417a93fd03a228bc19f8225074608f441282439196200a0d3c3a9034e05a43e387c90eee1de4432880727fa0744121858909e9090e5c58c2f177e089411e41a7874a0d041a58b7d03a20b0a0b3c57b0b2e16744b0895d0283169ca1e410f8372032c064802d0056060c0b3810f0136041409b83a727f6069c4a5830f12ca002c18389510602254c3a882d702821ee43b187a5022214d428587a3127a0eec1d782ef048605ec35586a912ba259c2ce87270e0213ba16bc3670671090e0dc80cb019200b4015818302ce043c04d8105026e0e9c9fd81a712960c1c4a8893d07720ebc0038345069225344b385a32861069e1d782ef026e00340058309061a0c0c1888a0115122a1c54a80eb15221aac29d817b068a0cf4541814102861ee454787630b0a1e94132811082f71d4415e88130eea209445b83a305ae1b7a087c10f02f60eb41d483a5030600ac014800b001200340dc80cb019200b4017813702ce090c0d3893d12ae252c00380f512ba0e1c4a6838f12b20e742c2942912c6137c317868f0c6a508a1cec38f000e00a40058009001a00ac01781b90196032401681370306059c12181a7127a252c0bd83a5021e0e1c07a895d12b216144a6839d067e25540a083810f7225a43b187a5022216c4a1e438f830600ac014800b001200340dc80cb019200b4017813702ce090c0d38007127a05ec1d281bd28550e1e07a813703a2050c1f0942f1f39050e0de85a1011a05fa087c0290016002400681b901960324016802b005e04dc0c181670486069c4ab810502f62544a1693e90142256c1d683a9074a24f40de894b000e043c4a683450286258c400941902fe16742d0895d285225620a1c62f03ba088a087c17b074a060c01580290016002400681b901960324016802f026e059c12181a7127a06f4a19895d021e05fc2bd85970b42168c4b0895912ce50d43a786ad286e1bdc38f88cd0eee219427c410f830600ac0d380290016002400681b901960324016802f026e059c121943312ba255c082817b285a4fa4050895b09a60eb449e81bd02fa02344ac8585286a50dc18a838712d20e3c3a682c5021e1e943b187b9028616aca1e895f0a8a170c300543d8a66178c27a943b90f650e64658862870f134c1d68365070e17244a98601067215443a88964a86f0d944aa814106f60e043dc895312d21d8c178874d0f4a0e8c088882b0a6616c4440c77b1102178aa16c37d285a2552a1ac58502f60d940d380290016002400681b901960324016802b005e04dc0c18167048604141ce833d12aa05041bd838106fa1ee44a9896927d21d8c05087a5022214cc2d886bf0bc621e443d877f0eea235442c873908be157c2d7543382f60e940c1802b0052002c004800d0372032c064802d005e04dc0b38243034e24f40de80070b3a50c60bf942f80fe0012a16c36507060e2c4a9896906531d3419c417b830600ac014800b001200340dc80cb019200b4017813702ce090c0d3893d02f60d6c0de894b0136001c07a895d27ee253440283c30542258c194942912b250ae2d0942702fd50a62c2863b2845509e0408004865300a4015802f020a00b44a5893d06b6001c0058009001a03d49fb894d026e0cfc19448058eae1d643ad896712ca258c2c3834d0d4e14ec31c84fb0482219445d8804a7ef0d6c14c941103a202341f08de282f7060c01580290016002400681b901960324016802f026e059c12181a712a2255c49e800727ee0cec1af836302f625344b3942512b2509c1ea895d03ba1ab47d3542783ba3e72a12c58b0c7a508e120846310122176441885ca7ef06e4064802b0306059c014800b00120034065802d005e04dc12181a712a24fdc49e81bd12ae252c082800707860a641508295129a258c9f483450ea602844ad8801283205fc2bd859d0b42168c4ae895912ce1ab431e82410e46201c45488cea83306f40be941890031d4c1a28009001616942de85c90b8625844b4895f06ee1974a11810f0f4a1d8c3dc8141044a1bf411e873b28362002a11c2f10d7e50861d187a9283b208ca0dc8d711a9506626986012827152c07f53f780161d2c3aa87570eb225a44b3896506921aa417b82bd10261dd441283a306da0dcc0a0810f0f724fd646287a4a7cb1d2c3aa87570eb225a44b3896506ee) (q (ReplayFast.packedGroup 6 0x1ab40a0802f005600340048029000e03ec2a5800500b6018c513837d02b6164455384d3166716f43004aa78d5a001c2cf80fb0282084c0148009001a00ac017800500b6018c513838304b200b42828fd3154e07b47d84a278a960eb41d581051636134c513815b0b7a16443004a278a960ea41d683ab01360dec1c0894727fa289c318820f16663f4c1678fb09667134c2848411081e12e42e186590da62ccc16982cf1f792cce5c593c296372ccc5694a6983ca4c7c9d54a4d86a2056c3d2c4d30b7a2c6c2078601087a152c1f0421394d2167c3568141005e00ac060800d0012002c014800701f62cd410980fb052a1e94526940e903316ec30047a5852a2062109c0c101f62cd4082809b16662b4c3d2815b02ae16442de8063177e084c40c4bbf9a1a342c2078f9c90330b042828bbe8f4b030407d8b3501360d44002806310320b0c109c3bf077a134c2a5810501360824109941505c610bc21689470a120fbc20785c90da61e941698b8b85b23eba40cc351171620625dfcd1d1a3e0f0a5c5c5eb0bda0f0a40cc4d310312df630684b696bf0f542cc8482966b016c51e8091053207441ac83d51bc510562de84d3075a0eac2c9843d0c0212ec25b841504e20882347c75b0d1d2cce050809f27d12c6e2c8859307c12c0e3ac8a8e89f30e2c1be838309f12b4e4ad809d13352a6e41283a2911f36e48798f8b1b6e223a2cfc6ad0282043c017802b019206e4004859f06ca0e941d68a9b12ae02744cb8ad187160df41c18b02954f0b3c9dc809f13712a6e356800714d2043c0068009001600a454d8f930d2a3e2254dc0fb0a96030454d90f303a2026426c8ad495370f549ef809894d31ab47cb49938cf6198a3ffc7ff27220fa24a0c10d1371167e3568141021e00bc01580c90372026c004800b000e25044ab8945013a063c0c8809f132e274407c82cb131607446d2859e85970a541a581690f861f143bf877511aa209413a827b03d6196433a89b513be1d343d482cb0745091e12381dc92831ab40a0810f00560034004800b0052001c4a080f8881f134c20786009283041406080fb128234146848f8505820f0c7c4829504123e1c17182cf128f254c04e8992928325044a38da49283167c4a08098928f36e40e883d5013125062a584d907aa43cc2178db70582084c1e1459f83a2368c2cf488f848e0f0a356c10500521ab240cc4b71003183425d475f8ebe028404f8aa68ebf2b4c04e8bbc8d5b214c163c5490a9e13aa0d1c3df21e505060878105005600b4064809b0012002c003814103460e9c9fd8801058d172e39c85a3a83a0e8a163c105013606ec1d381af0b9a17042f285a507760ebc0dc82c7127e261c4bf858302d61f0c3bf88710ac21bb4378872713090b1e082809b03760e9c0d785cd0b960bbc1838301061e1ee416383b7074e168a163c1b91536223c4a08947068e0dcc3af93ba834705040dd8105005600b404d80070d5a0e2416381a312da028440c897883470b1c0dd81050136001c0d188198b9620620d3c1d10445068e16386ad071a0e241c2837f075a0e940a081bb021e00bc01580c9037200340058029000e251c9f98a9b16be1d3416b894114d217942f385e90b8e068c0d38add0da605fc07a8a6b95a244c2534c2c70376041404d8007103320040d442c78d5a0e341c4838506fe0eb41b281410376043c017802b005a03240dc800914d225d449f898712e625c44b6874d068202840b489790f861f142e584d30efe1dd440c882507460bd416389830656154437e86f30c0225fc2ca898494d31ab41c6838506fe0eb41d283650282043c017802b019206e40048b0314d20e341c4838506fe0eb41b28a6a962f1f2c195877b103d2c0e4a289df138e26d43a6834102d21f0c3e2877f0eea206441283a3058e0cac37686fd0de6275c4ee85950e4d29a6534854b000e03ea535c1b9128e4fcc54d8b5f111e1d341a081690f8a1dd441283a305ea29ac547c551282929ae4f680a1134913e627c89de881f103c25b4a69805218a4513c4d307e210b24fec3f1096d1ab6082809b000e4fec3568801828e00123d2cfe11f520b3c1048fbc8d5b041404d81bb035e17342e085eb0bca16940a0810f005600b40dc80090d5a1e9449f898712fe160c0b587c30efe21c42b086ed0dfa1bc44b9898506a21c9a3d2c105013606ec0d785cd0bd6179c0a0802f00561e943a687b9282a277a3d2ca27000e002c00480c90056041408781410d5a026c9fd81bb035e17ac2e685cb0b8e169400687a50b3e06e453482951536223c4008947069605a43e187c50f921dfc3ba877911aa209440389fd047929a6060859f147a0f0c526c0fb058228be2828f9c8ebf06e454d888f128e05a41b982c70ebd289e014800b00120324015802f020a043c0a086ad144e026c0dd81af0bd617342e585c70b8217a42f385a5037228bca0a839d27e528f602d808e945f069c4ea894513ae277c4e389b50d7e160c1b686fd02d61ce4a0d87c2944f026c0dd81af0b9a172c2e385eb0bce16940dc835107860a6414a93f31536223ca0a8801069605a43e187c50f921dfc3ba877911aa2094403823d13fa1d8c4a349fd86e62b743d483a304ce0bd44d24801931202844c647b98e9a1d444fe47a5820a1d8e173861305c51c063be88848d5b001c0a080f88b47) (ReplayFast.packedGroup 6 0x21ec43e877f0eea1ddc46a885911721ea439e84628f4f0d6c0de829507860e2c1be8383282a1ee44a084d3065203d429989bd13ee27e44e589f313ea14ec56e89848a6704344dd838f137d0d960c8809d020a06e458d8167133e03d44ce853306ca1d2c3ab8759134e26941bdc6a70b0e0dce2f1943b09f50d96269832913420e3c3a8941513490d460dc809b06f610543b3895306ca256c0b3895f128a259435c835112be25943a884d3065225841c780f512b90d963b38953052a0d943a587550eae1d643ad896912ce25944b185b506e60bd435b865b0f5223543bf882311420e8c341834d0c32069c4a643658ece254c14a835b037a0f0c1b2838b06fa25a44aa85b50f4e50544b286b701ea257429d894f130a25842cb8818930b1d342be86fd100b178c40287388f4f0d6c0de829507860e2c4b4874d0ece254c4af86bf0f4e1b4c07a895d071e25842cb888f12b30d6c0de8a6b02fd253e2da874d09b2137c4ac89630b0a196c2f187a9100b506c43c47a7852a18c4513437b83722c6c1bd84158a8a152c275437b89a6059c4af894512ca1d4407a895d071e258419483ad100a4fdc4a643518eaa1b4c4cc4329837a2622088c0070052002c004800d01960324015802f028205ac1b7810f020a06e404d8111031e064404f837b065214c42fc85450aa2152c3d3894104260a540de8415137a27dc4f982f10ea21aac16b817b13960cec1a84415852a06f408689c113761d4417b89850d560e3c1e18265137e161420a89b69283279c3b3894086530a54082894f0652134c4a281670ece06f44c889bd13ee1d4416b89cb06aa0df41e187550da627e435b8998932304344e0898513221d544e286d30d6a26666ea899582e634ca4c8c1bd07860e2c1be89c513661ad42e589bf1313165c599498585ee1d4419d83630746270c41286a90eea0d4e40982bc86530a540de876713720bc4194894513da1d4416b89c906aa0f0c3ab835313dd0ca61c5837d13e20ca44e4494f820a26bc0b387a7936204344d587678706253a1bdc09d037a04140dc809b16362644269837b0a62179c2f785f90a8a15442a5899f134a26743a882f70d560e3c13289a10b0a2664207c43d081e509c241437b89a602740c8818f020a06e44a289a50ea20bdc0b3899f021a251c3b3837b0eae269c1a9c34906a50dee0de837b0c011d9e2cb859d13420e3c4ce437b8a6a0bdc3a885bd0b9226844d486b50b9626541bd8299054226244d183450746208c41288270efe1dd43bb88d5100622e43d482410e7b19ec37045cb85ee1d442e5416789a6170c1f7852f0c0a10b2088c0070052002c00680cb019200ac017814102d60dbc08781b9013625440b38259052a50b44a7895302222c0c4b2411182d606f40a0802b019206e4005875105ee0b5c39e8955014e0d543c983c30ece1d5c3d3896702220d24354853502f5253e14a81eb04e91cf617b8751037a0b5c4aa835507861d543ab875b12d2259c4b183730d6e0d2432d85a30e7925163ac941482cf04140dc8b1b02ce4fa2447c14f0009059ea0981668b4b050c4ac4167837a25449f28a8f12ca1d44269893f12be223c2d281670c01169617b87510b4a16f42e4896112d21ad41bb894506f625542e5c33d0dfa172a1bdc1bd06aa0dec1e1494586ee0bdc3a88299054225344b183450cba508249fc4d3037a170c1f78601084e16742d0c5a107c1223e4a881bd27ca2a3c4b2875112a60b5c4aa82f709a6257c29a888f12ba1aac132838f0af62ccc4b0488f92ca254c4af86b909a606f42ce86010b921b4c1aa888f029b0534002488f8b3a1ab60de817f21f2001403f81dc86df041442980eb27d9084e1c1839c82d705ac1db83a70282043c015802d0192026c004821306de252c04e84f512d9167e26983bb076e1d343a88753130e260c4c086750a9f18ac346436f85de026c184830306220dbc1db83a709e90e1e1d783a706610dbe0dc836f013a063c5808a210a9e2c321b7ca01150e2a545448a85068e1d441b783868a9f0d1c3a88386859b028404f894e842705ac18683071f2d05ae0a0810f020a00bc015802d019606e40048029042605ac4ba8a8d144a214c0c885310a9e15545a18b490b121d44166416b842605040878105005600b406480cb0372030404d800d0012002c014800727b6252c04e818f0322027c4b6816b12f10d461be83c282d7134c08293db127e252c1a8859f01f203ec002806316be25dc2c6816b0f921de442d84630c6a223c7ce82c10d5a0762447c0fb01f224fc284888f07660ed4526488f8d5a25ac0ec834b284a343439589848d5b0a4c129459f9a0a34247c28f8b1a0e076c0ec87a505820a4c4bf83c31f12160c1c5837d070605ac4c3897312e21f0c37e82d30efe235439c4351820a4f6c2cf8aa706a1167e26983ab075a0e0c4b8810d12fa15142e183ef0c02109c25b850927050d4608293db127e03e41a88973068205a43e48779100e04149ed893f01f20d444b9834109a603ec002805d0b3e25ac04c824107aa166431a84808b3f0a4c282888e86a30d4419842cb87aa109a109c141021e00bc01580c90372026c004800b000e1ab42cf821312ae02740c78191013e265c4e8894501f22a9c16583a5075a2b42165c2cb2822262a553c05b0009289e0f682208427084c1d683ab0b3e)))) (q (q (ReplayFast.packedGroup 6 0x1d6c61387591852186c60b861d165a18642fe85f9077e0eec16b82ef8442185421642d78eaa1d64614875718561d6c613861d165a0eec32893df17e21aa430d8c17008a0134177820d05ae084c19d8c0a85df1d543ac8c290eae30ac5f886a901f2001403f82ee86cb1d543ac8c290eb6309c30d8c170c3a2cb4026940d01fd0d8e3be87b686bf0eec1da82c286a304f437b8dd8868b163c0b8433b9dae38ec1918e5a86531a5c76b430d9c6634a411a8dec85df38ec6978755077e0ed41778df08607094c5bd42ef849a08d45bd42d785ae4cc40028e130eaa0efc1d6805f1c7635a413a826117590b5e0118e130eaa0efc1dd8df1002e33d410c81fb16590b367198eb904c6382a165ce8f091a3b3a15cc19f02b109c622a823501862432132c8c30f0106463ad87570c9e0644109c7570eaa1c0c2ba937483471fac9c883ea83233b0c34d8e5282f705d4767417780be00120bac69b1cad05ae3ad87570c9d053e2cb814f02fd059e31686ea82a305441a1833f14690546516834d14c5052626c82ca82830ae40b84111875a17ac0d6410f805e00ac01680c9019606e404d800d001600a4003810f028205ac0de811105de0eec0ba8149129625d404e818f0322027c4b689790b3e134c0a8897b042614c42f385ef0a8a15444be8983021a0e3c4b8897f05fe25bc35582650b0a103c4bb415189a60eec0de859d0a96180419485c90b8625fc4c3897d021a25c418282ff130625bc35a85cb12e605341d793f0829305d40dc809b060e0c041878151059a063c0c8809f02ce276c3a881a30291059e1878301060e0eec177810502ce0b5c13881770f4e26f44d889f70a761aac0bd8345131e0c3c4fb8301137a0edc1d783a704ea09ec1058675049a1b4c4fc808d0d6e0f848ca4271861e0c0418383b7075e0e9c17789af137227b44f2853b0d5605ec1a2827113190b5e0de850b021a1e9c4dc89ab138214ec355826509a61d442bd85850a6626dc2de840e82cf0c3c1808307020a152c181830d02ce26f44d889f70ea20b5c0d189ca861b0c3c1808307135e26e44f6875105ae068c4e443038a9616741878301060e0eec0de810d137226ac4e084d3065218044df85c9138a1ad42e581a313650b361878301060e06e44a8895312ca1d4416b81a30f4509c613a820b285e09320d1c14d070d05461808175020a0b344a38ad302a202740868997133e05de2a2816682a305d41668ad30602251c187830707760ebc17781b912ae25444b2875105ae1e8c0bb895d0a761aac0bd8345129a068c2a2895f071e09944b0858502a216920d1c4d3127e0ca44af838f12c105de1668ad309a60c044a3830f077606f42ce854b0c0224fc2e4895f12d21b4c35f814d0b3a0c1c1d786ac82eb0edc1d782ef03720c241868303062205dc0c8809f03462c4c58f8b490ea20b5c59780eb168614ec355817b068a05d457e41a386220c0c186830907760bbc2a980eb04e2134c194833b03462c645ad8b5716b21d4429d86ab0afa0dca19dc10d164e2c445918b2b0afa14ec355826484e30edc1d782ef16aa2c545908b510ea214ec35582d702f62cc41a2817515fd05de1888303061a0c241db83af05de2a1c5448a950ea20b5c07587a3152214ec355817b068a2a0c0bac38702e6507a088c16b0282043c082802f005600b406480cb0372026c0068009001600a4003811106de252c4ba809d031e064404f896d12f205d40bb874b0eae1d64a04898301ea0dec4bd417782ee03d4109854509d505d6082896f02ea1d2c3ab875928122b6c4c1417592de25d4269817702ea25ec10985310bce15142a8897d13060e3c17b86ab12fe09942c28977087a27f2109c97b09a60ca40d1897f071e25f20bac9750a9605d20bbc75102ee260a0d1c4d3037a170c1f786010b42109a0bbc4d30e9a1d4c4c389810cea0a5c2a7417592ea134c0de81050b3a18042e1897d021a25c41c1817507860a4c0eb817702e628ba0bbc50521e505d64ba833b06be0d8c0eb896b281250944bb83d502ea43ca088c16b037a05040878105005e00ac06480cb0372026c0068009001600a4003836f0222255c04e818f0322027c4cb89d1052a084c1ad81a3078605dc1c5837d070614c44ef89c7136a04344ea85430a8e274c4ed86b7130a275c44785430bee179c1ef911b22620b3c28f90ff04e212f20d1c74b0eae1d644ee89db01ea0dec4e9417786b60a540de83c307160df41c189df138e26d408689d50b8605dc4ed86b701ea274c29d898513ae0ca426a84d113b2273c1ed835113160744a0b817321e505de4da89c7037a03d44e981a302ee180426a84d113b2273c1a8898b02e6505a1a8c33f2851068e0d183df0dd6446c10782cf21fd084e14a81bd135a13e410983c30e961d5c3ac89dd15b6276a109c35506c627743a782130291044600380290016002400680cb019200ac017814102d60dbc087810502220d4420a809f0322063c08281b901360d9439e874b0eae1d6407a87a902ce27b44f789e506f714ec1bd47a98ece1d643aa86d30f5226f44fc8add13311ea63ac87550be604344e289c10d6a26544ac47a7937604344f9473d852a0d6c0de810507860e2c1be8383282a1ee43d3816713e227244dc89ed0d6e0bd407a89e50a7626144f485970b76180426c84df13c227ac2c285e310f2) (ReplayFast.packedGroup 6 0x18dc492808918310cee181833b004a0f7a19dc7570eaa30ac3ac8c2918421a9c3ad8c270606305c30d81cf0bfa17cc1dd83651832121c0338ebd0c722dec044808d124a294424882fb05ee0cec59643658c6e0f1c73743038bfa0d9401485f90a1e10b430c8481078a1d543ad8c27081e30642638757185618dc2c5874b07820efc181806708c621643ba88a30d0a0a4449293a301c5143e24081cf0eaa1d6c61387571856103c60c863706ca00a43ac8c29077e0eec2088ea70c3a0e3c59643038eaa103c60c8365005217f41e083bf060512063aa840f18320d9401485fd07820efc240830381ca0c0c492448186ca00a42fc85fd084e4dac3aa875b184e1d5c615840f183218dc1b28029039e17f41e083bf00b601640888dc901c6358455e89250306027c6c88c1f07de049a207c1cf0bfa17cc24087550eb6309c3ac8c29081e2cb430e82fb039e1d5c615874b0bfa17cc61086a70a76161c37188b70eea218c2a8863916f613ec1e2850e8aa31d5c3aa8c2b0eb230a461086a7039e3af2207c1cf081e3af40e787550eb230a43ab8c2b0bfa17cc3538c2109030f542408487003a153e02e8004881f073c3aa875b184e1d5c61585fd0be618e45bd840f0a1f1204243805d0116001220ac7570eaa30ac1a7858f0eb6309c267829103721d64614874b07821052248c7570eaa30ac1a7858f0eb6309c267829103721d64614874b07821a9c29d84158dc622dc45c87750eee1f143cd887d02de03442f181370316026c0888abc881f1d543ab8c2b0a9e1d64614874b078a0f5461086a70a76161c20786190dc622dc3ba886309f5103e1b280290bfa17e41df83bb05dd0e3e30a822086cb073c3aa875918521d6c613875718560efc1dd838f0c321874596836519de088c31c8b7b03a22fc43548cf486cb1d543ad8c270eb230a41c7861d165a18640e7875718561d2c20a840f009a012c4e28925036e150426783651832162c31b830300ce03543cc879b0f3a1e7c3ba87770ef21dec42c87b110fe22ac2318461025a178c34083c50922307c98b8c230da6143c75f43038eaa1d6c6138757185618dc0e783bf076a34a4037830286cb1d543ad8c270eb230a41c7861d165a012c492804d138a01142078415039e17f42f983c1076a1544243848507aa15ec1b28b7b00d629440bf858580c600122bdc7570eaa30ac3ac8c2918421a9c69745518eaa1d6c61384cf0eb230a42a081b700ce13e606a83af8f361ddc3d8812e832704143ab875518561d2c2f583c1075a163c1a785e302de0e8c0c9813703562af21c7c1cf0eaa1d6c6138757185617f42f983af0c7218dc5bd8c190a9e13e41c7848700ce0224046892514a206e4148858f069e0e2c3cc87750f8a05c22a7c7550eb6309c3ab8c2b0c6e306431c8b7b039e1d6461483bf076a0bec17e82f7165a27145f881d101da1dbc12b44f98eaa1d646148c210eae30ac3538cf50eaa1d646148c210a761d5c61586a70e961b8c45c87770f361d6c61383af0c6e306431c8b7b039e17f42f984150716121c2108eae8717019c044892503720e2a1d7c1cf0eaa1d64614875b184e1d5c615874b19de3a9c20b8421082a13e445287771172103c1d78c210d4e14ec37143af8eaa1d6461481cf19de103c753841708421d6c613841509f222943bb87ed1cde3a0c1fc84f1075e14d42a089c5009a2cb410380130a670fac298c3d10a3f4d2441d440f85f60bf4596804d13890ebe0e78cef1d4e105c21087550eb6309c20a84f9114a1ddc45c87b1198a1d64614875718561d2c37186e10d52103c5f8812d075d13e60e787550eb6309c3a585fd0be617ac342867f098e130c26786591832307c492848701ae12f220ac28f05222cb40258924881f041435781cf0eaa17e42f58ea7082e3a0c297851118450e3e0e787550eb6309c3ab8c2b07aa306431b8cef08423a9a1c5c4cf01a90e1e14884cf0d090e0e1a4872286530d3c2c786e30e460b5e45b825d919623220e7c7550eb230a412e8b2d05f61d6c3ab864f0ca20b5c615874b065230840e78383070e1b8c3548bf107160e3c1bd892500660ebe07889c486f717f41e083bf06f50e3e676850526dd0e2e3aa875b184e0a3c3ac8c2905f60b5c31a874b0052081c3f687ef0eee1de445287b30d0a178426584cf025e305c492804913890e1e3a587570eaa30ac3ac8c2905ae097459682fb0652073c610875b184e0a3c32786350bfa17e42ed85350a7a1a146118c17114a0f543bb87ed07e6081c014842687071d543ad8c27051e1d6461482fb0eae193c32882d70c6a1d2c2fe83c1077e22e445e87770ef222943f78685040e133c014892506f7022407243298d4e14ec2c386e309ee50e445b41cf84ba1d6c3ab864f089e194411882d70eaa1d646148c2b18420ca42828eaf1cda1aa400981cf07a50ca63aa8c210eb230a4227875718561d6c302863307f20f541bd86a906510dee1bd82131cea1a4c73c437b8796004c0e7c8390fbe073a1b9c7dd06df21dc41b425d8eaa0dbc3ad87570ca20eec12e833a86533b4c109832884bb1d543ac8c29182e14f43ad8c2709961d5c16b863518561d2c1df83ad0d520bdc75786e30c12180c45c8e131d8e1ddc452868504ba09dc5d6436f8c521d543ad87570ca20b5c3ac8c2918560eec75786a906774f7c5f842d78eaa)) (q (ReplayFast.packedGroup 6 0x1aa43d78cab17fa1dd407a87c50b9629fa075c01d0eb61d54002805900b603ac53f8925127f1d5c3aa875b19721d6465b86a70d5232ac0788bfc926b099c707481791ae205a492c7550eb60f040888af9076a0eb46e8813906623162075c7570eaa1d6c65c8759196e03ac040807f1956021432b8b9f0d4e1e6631e8ebc832b1d6c3aa87571972163c266874b0a7a06d443d85e30b6632b44128799069e17e41dd80d501a200a401a819513f60e8c42982f502360232486c75b0eaa17f42f983c1077e0ed4241844100c2018c21f8cb101c205fc0888ca5127229fc57c809f027634f246ac8830f6922e67018e2904c63a1a450ce251ce2098c6ff488f80c20012423ce811d26123475546ad8a0a0f7a2e5c34f02e10e0e35483828607172c1818e67080639b2355c75b0eaa1aac30d86ac8d571d6c3aa86ab18f1069e1df83bb034d20663ad87570ca11fae3d388788fbf178c3dcc7b1117621f23bcc7790f391ea63be88748f4f235c3e747a3804a0f823d0c8cd0eee219427b4781825e0e2c0b8473d85a6023235fc05b0221178609881228b970c0c20385ca8a1b1d6c3ab87550a1a178465c46ad8c422d92355c61d169919fe3ab87550eb232ec3ad8cb90bfa17e42178c7f0c3600d467645e78eb21d5c3aa8cbb0d7232ba2f0c63b174114363ad87550a19172e2008e808b4b1d6c3ac86330eaa32dc4fd8b6518f2188401c8cec8af7397c9b68e168a1b18dc31e8b9e89230b8436940858eaa1d5c648808502d61d6c64684910c720d4c5ca4491810a05ac3ac8755191e1d5c64883bb076a0b0c2488ebc890310841ee42bb8efa1e820eac3bf010a1d540b5875719221d6c64683b504ae2e5431c830c831f060c6ae40858eb21d54647875719221a7c3ac8755191e1d6c6468085169e1874240408583aa019c0e187550eb2323c3ab8c910eb632343a5808518d214f4265861b031e2e540e88bfb0d520d2417b86e3116e1dd440982bb0af63aba0c7c28b0c720d3412086850a1a200a042c1d500ce070c3aa875719221d6c64680850052012c49a81b90522133c06a87990eea200c0c78bfb03a22e5431c834d0481063e3aa8085009a278c02589350eb2323c3ab8c910d52063a042c1d5003e1d543ac8c8f0eae324404286a90d4e2fec64381d101ea0d162fe83c1077e026404b805901c502160ea801f00ce070c3ac8755191e1d5c64885fd07820efc1a2893501c601640428a6f012e163c1a781d117f60bdc2cfc1b5280902160ea816b0eaa1d5c648875b191a02142cf434582d61d543ab8c910eb632341a281d10b3d0d163ad8755191a133c14881b903aa019c0e18759191e1d5c648874b17f60d2417b82bd102620543ba87770f3220943e380d1074616941a28a6e8b4b026c3aa83c102e6044457081891ba1063e3ac8755191e150417b875719220d243ad8c8d099e0a440dc81d500ce070c3a585eb07820eb415e88130eea1e643d7882501a204ac1d1809b020a063c0d78ae083ab05ac1df83b504a607522d0c541025d07560ea87550eb632340b587571922167e5ca86391d7907563aa8759191e1d6c646859f0c3631a430e8b4f0b4224d40b5875719221aa43538bfb190e07440ea8b95067603d453745a18bfa0f041df804b01c9167e3aa8759191e1d5c648869f0903120472d857b87760eb430486051c263b4c2a8c2e50a1f0b4404644918d522fea240c7550eae32443ac8c8f0d3e3aba207c3cf06e70dcc0e5438b8f8a232c3d7437b8ef2229a1b2c01504ad0d4e1df83b5049d0cee0b082310c7201ac04c8d288607339c67183ff19d9073e1df83bb0327086c1108019000902363ad87590eae1d543a58c2b184e30a41818c17099614f430d8353138a06dc17e808d16f60a2c31c8685114a1ddc3d8812f0326019c3aa8353138a0c0c60b85fd07820efc014803501ca24920c9c7550eb6309c1818c1709961d64614861b0eae30ac0468b7b0c721d2c1458685114e1de443f8829114a1ddc3d888a30eea1f140e78ebd0d522fc41a989c505fa06dc19d853d01ea04ac0c98a50811b1d543ad8c270eb230a41818c170c36073c3ab8c2b077e0ed41bd86a917e2023460c86371d4e093c3ad875903a218ca046c7550eb230a41a989c505fa06dc1818c170a7a1d6c61384cb06ca103c033808d01122944492829107161e643cd879d0eea1ddc3bc87c50f6220a443f81930259103e1b287550eb230a43ab8c2b06f61aa45f88353138a0bf43ad8c270606305c30d853d0996073c2fe85f3077e0ed42438257078a070c0e8840b165a212c14782070efa1fca1bdc7550eb230a41a989c505fa1d6c6138303182e186c29e84cb039e1d5c615874b0bfa17cc75e86e30c6e22f460c8779108e0d94205840f078a121a1b2c75506a627141818c17005200d41bd892486a70cec3aa875b184e1d646148303182e186c29e81cf0eae30ac3a583bf076a124424080f101d62fc4528834905ee1b8c1b288b704ae1dd40e1835289030cec3aa875918521d5c2408c2a89230cec3aa875b184e1d6461481cf0eae30ac5bd86391d7a120635480f117e1105610b81d8881f019c3aa875b184e1d646148303182e186c29e84cb0e960bf437188b90eee0d940db879b14a20214492829101a90d9603387550eb6309c3ac8c290606305c30d853d0eae30ac3a58329082a) (q (ReplayFast.packedGroup 6 0x13ea08dc0850236021407583bf076a0754694411b81d61d6c3aa83bf076a01c408d41d584a61432065c0c7003203143ba88c90eae1d543ad8cb9069e163c0758759196e1d2c2fe85f318f2032c65586a70e4618d41ef8487010a0f1c73a41978c6a17f42f983bf076a018c1298195890a1434042411b84a62e7a065c0c70032070c062877510261f143ab87550eb632e41a7858f036a03ac3ac8cb70bfa0f041df83b5075a172c0b68137022e2ff4065893901c2046c1068217039e02a4198834d15f1046e078805481971d6c3aa80c100d6032c5cf41178d520bdc15e40cb8032074402940c7818a1dd43e287570eaa1d6c65c858f036a03ac3ac8cb70bfa0f041df80e51272032c65581170d522ff42e5806b173e074406380f10b49031e07587550eb617f41df83c101ca24e43ab8cb90b1e06d406287750f8a172c03681d5019632ac2fc80c727fd045e3ad8755018a1dd40658cab11921f143ab8cb9069e163c3a587230c6a1d543ad85fd077e0f0407580e512721d5c65c858f036a17cc2e5806d03aa141424340cb8eaa1d6c2fe83bf078203ac07289391192218c3e2875719720d3c2c781b50eb232dc3a585f30d4e14ec39186350b9613ec03683c5090e0752063c7550eb617f41df83c101d6039449c80c50eea21643e2875719720d3c2c781b50be617ac06383c507aa021403684c902de117c09b9375086234d42bc8940818f17f42fc8607084d03163aa875b036a1d6465b87af018a27ec2a082fd02550316062893f1b31031607587550eb617f41e083bf018a24e409880e4818b1d543ac875b196e046c656853510f61f443ab8cb90b1e06d4075874b018a0e4c17a808d022e04c457c85b30bc6067406580c71991031645b87550eb603145fe8759196e046c6568535032a21ec41287d10eae32e41a7858f036a03ac3a583b5075a0e8c49f81310dbe1ae4046811715f216cc1b585e318b20cc409b8781032e032c66441958eb61d541cf828d05122d945cf87550eb21d6c65b874b127e04c40ca86e282371d543ad80c517fa22dc412875719720d3c0da80eb0eb232dc3a585fd07820efc08c811b15f2023417a8371074624fc09880f101ca32ac49c853b051a0a243718b65173e065630c81a6818b20943e887af0eae1d543ad8cb9069e06d40758759196e1d2c2fe83c1077e1aa417b819513f6167c2e885350a7a32b463c8d990232046c57c808d06e20e8c0ce809b01c224e43cc875b0eaa17e41dd8395051a03145b2819d009a2be408c88528f331d543ad8759196e167c29e8c790a6a32b42e887af032a27ec17b88250fa21d5c65c834f036a03ac3a58d030232046c57c808d06e20e8c0ce828d01922d940268cc88f0321ec3e887570eaa1d6c65c858f036a03ac3ac8cb70e9617f41e083bf0d72023408b8af90b66178c0cb809b018e038449c459f8eaa1d643ad8cb705ee1d5c65c86a90e9622dc37187af032a27ec2cf87570eaa1d6c65c8759196e1aa46cc86190eaa1d643ad8cb7055e058407585fd07820efc1dd813101ca24e403681d50f021aac111802326e60014282890c8f0317f42fc842f004a0f54080459f8c321d543ac875b196e0bdc3ab8cb90d520d3c2c780eb077e0eec681859f0262070c664822304062d920cac2f7036a150409540eb8eae1d543ad8cb90eb232dc03380eb13f606dc2a082fd032a1e044ac41958eae1d543ad8cb90eb232dc0ca8bfd0d52257457c80eb13f60bf42a080670e960eec1d68105020e023417386af0dbe22dc3ba87c50f321e0453f4799836e163c2e54781803a00143ab87550eb632e43ac8cb7032a2ff4354807f01022e7c32b879901090d3609c8c58868b371436a8dd4832b25343048194850f1ecc140c8a90fdd08f60db8780832b1d543ad819516ca257457c8759196e03ac4fd823d12be259211ec01d0eaa1d6c4ae8af90eb232dc07589fb05fa15040db875719721d2c1da83ad020a04ac00287b100b61ddc198882718b20d0c1b583a3051a0a1c49c807b173d06563aa875b12ba2be44a68759196e03ac4fd82fd0a8206dc3ab8cb90e960eec9ef8b9f069a0654082812b023e1ec40f5877717d6209c1ba8281074506563aa875b07764f7c5cf894d076a0b0c10686090386257457c80eb13f61d5c65c8803032a32ac2c38925047a25420cac7570eaa1d6c65c8b9f069a00744ae8af901d627ec0db80670eb232dc07a800514fe0d1403e858f02e20f5449c87c518f20a24465819492cb0eec1d682e7011a041c6cc8d8d0daa3672401c7550eb625342fe85f9085e31e430a8302847b1d5c3aa875b19720d3400e895d15f225343ac8cb701d627ec17e81b700ce1d2c1da83ad03d62fac1ba8281074620943ba8803047a089462c8aa70661258e45d87b092bf184c4a6495d8d7e4daa4acca7f0b1e172c1c5812a92a7209c1d146bf8782016435f494f866a31624a6c01d000a1d6c3ab875507820efc1d6805900b6253c13a811117d62be404e893900fa01ec04286570a1a38cc4a68e0a92a3041c046494f8eae1d543ad8cb90be617ac1da83ad00b2016c02e9375066e15e46b88c590dee32c24a6c75b0eaa0efc1d6809b04c209d45f544f9836e13e24a5c7b111761e6a4a3ccab01ea2ff24a0c55f196124963aa87590eb632dc07589fb05fa15040db80670eae32e46cc812b0d4e) (ReplayFast.packedGroup 6 0x1e7c44188ab06a618d41c343539a821d5c3aa83531742358411b8d4890271d5c3aa83bf075a027413a8bee8f971d5c3aa85eb075a0f040d78afb0bfa35747408d8d0306371400280630f95200e0d987570eaa1d6465d853d018a186c3a585f90bd60bf40848caf0a5e1abc37088bf11061ed409747ef897a09f43e247cf84fa2fba3e5ce93096e123c65447c58eae1d5465480c517de197c3ab875519521d6c5f78677014235923e1c8ab0f3b220c3cf47998522133c06847818a5e32ba0c7c7570eaa1afc02d805915f6063c6e2477f88ba121c648477d85f60bf45b5804d13fd03b6076800482d306e404f85b701a21e5c3ce88d711521f3c3e4819b072205a23bdc5290241040e3ad8757020602123bbc0c50eae1d5431c806b15011dd600d841307b91d8e44187ca8e131d6c3ab86150c0e1834328870881ef03dc00247099c1e382433d8e0a8d4f0d4453e8a65027e287a1a8c351159e04ec62945cb9b9a19ec6e245a5818a1d5c3aa8a8114fa299437b86371d8513ee27d85a5064a0c9c71045a59c820c84731459f827e37622b2c7570eaa1c2229dc7570eaa17cc2f587050af114d63be87d689f736b46ec83231b69117e2f983b5078205fc06287570eaa117c5408639146d117e1e081110bfa0efc07080c50eae1d5422f863912762fbc654806b014233fa22fc0c50eaa2e645bc8aa1173a197c09d8dcc82371d6c3ab80850cae143408d42d585aa1a121e3c0c50eb21d5462e861d16790d4609e813915ed05363aa814d14890ca670d8da91bf2069e193822c829b1d5c3aa8bef17ca0d445dd414b827a376208dc755077e0ed46948253022f045c47a80711225045e036806f146d03ae7048eb305a2393a065c41300a103161da80eb0be60f043aa875b018a29fc0658017022e05fc3ab8cb9000a05340a78c5919621bdc3848ed68197045c0758d2f01961d543ad85fd077e0f0407580e51272045c2f983b5018a29fc0bf85f919ea030c6b4805f023627ec01a8c79034e00942418427095a11340a580b8834f1d543ad83c101d617cc1da80c514fe06560bb817e82371d543ad80c5023629fa065c7550eb617f41df83c101d6039449c81170be60ed40628a7f02fe33d469780c31ad2032c02f8b65006627ec08dc0e70009045e3aa875b018a29fc3ab8cb90eb232dc35386a9128d032e3aa875b0bfa0efc1e080eb01ca24e406583b50be6031453f817f0eae32e43ac8cb7281a2ff43548cf51a5e030c6b4805f000a008c12640cb810a03ac3ad87570eaa2e7c32b850d26fd031607587570eaa1d6c65c8759196e17f41e083bf07760ed41d680c5020a045c0729407127227ec065808500da33240198b651a5e1aa45fe940d0207195c2868d2881971d543ac875b196e0efc1d683b5077603140828117280e27ec17e85410bfa0f0407580e51272046c3ab8cb9069e163c08186a71956032c5af8c79006a0652081c5fd01d6046c2f98483004a121431a87550eb21d6c65b83bf075a0ed41dd80c5020a045ca0389fb05fa15041e080e5127205843ab8cb90e9633d41948d2f006a00cc30c806b18f22d945cf8b5f034e040a08bc7550eb600a422f8cab022e27ec3ab8cb90b1e0d3c0658759196e15041e3438b9b82115c6844195836a0e2a08bc0cb02361d5c3aa875b19720d3c2c781b501d61d6465b874b0bfa17cc1df83b5127e03c45fe816d0f8e1f2c3bb877b102a234408b8723038618d412b81948197046c062810501d61d6c3aa85fd0be617ac1e083ad026e06ac57c813b1962032c4fd893f0a0a34bc73a8e9f09061154042445f8236031408287570eaa1d6c65c834f0b1e1d6465b874b0be617ac1e083ad0d4e14ec22f813703562be409d8cb10af21bb43d0871e88bf1d543ac875b196e14ec3ab8cb90d4e046c1a7858f036a03ac3a585fd0be605b43e387cb0eee1dec43288d109f61c8c1e28483010a117469743c7836a0bf41c5c12f071605b216bc0170009046e08d875b0eaa0b5c2b98cb0869b027c6b042d78eb61d541d687571972163c08d813708620b5c3bf88710aca1bb42ab806302c205741da833285af1d5c3aa875b19720d3c2c781b505ad0cd61268650861b0eec1d6876285eb06d42b188710efe0b5e3e1816c82370314082875b0eae1d542f583c1075a06ac57c811b196204ec16b87031bb10b5e3ab87550eb632e41da83ad0dda1bdc4a7411b8eaa1d6c08d82d713f624fc6e842d78eaa1d6c3ac8cb702361d5c65c80cb19561a9c6e840cb8eaa1d6c1d685eb018a04141e081ab01962be215ec34f0b1e1c7c16b86de82371d543ad83ad0bd6031408283c103562be409c8c59076a15c419a40cb8212139c65640c7876a0efc126875b0eae021432b850d061903163ab87550eb632e42c780c50eea031c3a58759196e232408d80c701d61d6c3aa83bf07760ed41d68257173e032c15e940f046e345215ec0cb0eaa1d6c07583b5077e031c12b8b9f047208ec6ed40cb8eaa1d6c06380c50eea23243ab8cb90b1e1d6465b874b019507560388d28823718d4065c38306be2ff2063c7570eb6046c327875b0eaa1d5c65c8759196e0d3c06287751192163c3a5811b0c6a1c8c3538cab0196031c00c80eb07aa2434002411b819603143ba88630eae1d543ad8cb90b1e03ac3ac8cb70bfa17cc08d8487078a0f5465586a70a76))))) (q (q (q (ReplayFast.packedGroup 6 0xbf409587b111761e6c3da8883115602240198b6b006a31fc0118005018a133c14880410e9617ac1dd83ad0442186420886850d06065c32c879904fa2fbc3e2826909760174688404581121d543ab85fd077e0f0402480e3127606e402083e30bf217ac1dd83ad026a06bc4ff8afb006a00cc63f8b6b02d20fbc65487c5013e011469c41698eae1d543ac8cbb0a820bf41dd83ad195e04242d98d9902561eb446b886b0a2e1abc36a85e71b1a30ac30482ea8113012402087570eaa1d6465d83c10bf20eec0b4813513fe150417e808882d305a467a86050d2233e20b4ccf50eae1d543ac8cbb018a0efc1dd8ced0c3a1b545b58cf9044214b42484089818a1d543ab85fd077e0f0402480e31276133c14880230eb232ec1d6812909f2022430c861b0c3a19fc63f8b6b040a196413d8ccd0eaa1d5c5f7826719b5022602480410c0e33b2024c1c30eae1d543ac8cbb018a00a40b4828f0112012c0248b6b13fe187417d835f036e1504143812e811305a4020841301120a3c01480230eae1d543ac8cbb018a1d2c1df83ad127606e40c7861d16d6013410689ff073a384c17e8541025e13e46b487b5032e220c45583530d010e763aa875702d21d6465d80c5031e18745b5804d13fe083449d81b90082104c044828f0052008c3a583bf075a1b7436d812f09f21ed43d88883117622ac3cd80d3032e1a0432c827d17de09a41338df8832f019c3ab87550bfa17cc31a8197090e2a040368c90831f1d543ab893b037205a4044828f0052070c3ac8cbb018a1d2c0c786590d06229c45688a9105e1ecc3f9835f16d601344ff82fd0b410d7e17d8206831f01040b484170c2a3aac6ae87570eaa0efc1d6818f1c1105a6014802300820f8c3ab87550eb232ec062874b077e0eb463f84cb0c3614f42048849110622ac3038d5d02d224ec0298291041a1a0c70483538cb2063e13487ce82d30f042fe83bf01c2011e01180410bfa17ac023800507ee017440040478082181c06287570eaa1d6465d8c7f0c36008c2948005031e3632020c7550eae17f41df83c10082038c49d85f9008e05a42164047808e1d543ab85fd077e0f0402080e312761d6465d80c518fe186c1a98d5d19da030c69343538eaa1d5c2fe83bf07820104071893b02d3182428640478eae1d54023895d15f5011e00e854f0eae1d540238a8100ce03142fe83bf07820104071893b099e0a442f985eb096e32a40b48137027632cc9ba8578869b11bc02e8090808f1d5c3aa895d15f64dac3aa87570bfa0efc1e0804101c624ec062875b0bd6017403f8081096e2e8432b8c91195218ec1a64045820e0e7461540418eae1d543ac8cbb018a00a4020861b0c3a31fc5b5828f009a012c4ff893b05fa150426784f90eaa1d5c06287591976010430d8c7f0c3a2dac025893b009a01142fe85f90c3210941478029008e083424c8659040b019c06284cf0eae1d543ac8cbb13fe150417e81b70e9604bc3da888311561a040cb8a810eee01b45d08c9103a20f5407f4197878217cc1da817f032e0012023c0c50eaa1d5c3ac8cbb0082186c63f861d16d6012c49d804d008a17f42fc8619084a011c1af80fe808f019c3ab8755077e0ed41ea8c9100de09345d040418eae1d543ac8cbb008e1df4023828f06a6108404487550eae010449d81b90052131c441879f01a6035433e88ad105e1fcc3da8759197608145b5804d0b4227fa33ec067018a1d5c3aa874b0bfa17cc34186850cfa18d43bf8e66840b08140ef850c898f1d543ab80411276011c1a98089051e00a43ac8cbb018a1d2c3f888ab0d06196424c81df04222dac17d82048083011c01487570eaa1d6465d83c10bfa0efc02080e1009601245b589ff05f61d543ab84c719221d6465d854100ce001403c807b15022e842c68780898f01f4002408980521d5c3aa8759197603141e085fd077e176c2eb84cf098e24ec64880e100960124044808700ce2dac4ff8ba115020bec3c0c34b04790d4e023828f018a1d5c3aa874b078217f42fc85eb077e35742128e810cfa0d4c34184cf0986131c49d8ca91922038423784b686a717f42fc8047084a006c01487570eaa229c454835313fe04c43e543538f6622f46618e810eae1d543ac8cbb0e9617e42f582fd0a821b8409686af0a2204143c0428f818a1d5c3aa828f05222dac025893a808f1d5c3aa804706a604c44ff467d8eae1d542fe85eb0cb2126c25e8ca88a1b180c24cc5fd0bd60efc1d687ee86a71d643ad812906a61d5c3aa875919761d2c17e8c7f0a7a00a40238105036e04b43da8883018a132c3db882f1096102444288ab078217f42f583ad1aba14342f1880309322bec65481ad096e12f403185730cb2112c33e8635275d200e6ae87570eaa17f42f585b70b5a062c6548cb31b8a15cc25b450d818a1d5c3aa8c7f099600a43ac8cbb0a7a04140db82fd025a1edc417884b081604a41e085fd077e005c028800501c201f402e8c9108a23a4a023c7570eaa31fc01483c10bd60eb40d78afb008e27fc28688031b191436023875b0eb20d4e3198211002e014400285fd077e0f04070875b0eae1d542f583ad00fa01ec02e8c91103212dc13a850d17de19dc16640478eae1d542f583ad078206bc57d81b3018a31fc26580290eb61d643a580170f9618cc1088217008e24ec148881301a6) (ReplayFast.packedGroup 6 0x1d54062814d0d4e197c0598c9e89971d6c3ab845f1c66193c24c846d0c16145c71f805f0995117e03e8d150eb61d5c2fe85f30bd60efc1da863504a6117c29d8e2d090a145c22b805f1b5a4dd472085790abe322c6448639171d14ee22f860b1c7e018c265d3750d2e390222fc3bf00fa0ed431a82530932000c3ab8755078217cc1dd83ad1c6e14ec03080631a9209ec6d6817f0b7e1594220870308be39043978e3f0c2618449fc8e290936132a2b2cd49077e0f042fe80e1076a18d4129875b02361764714849b0b422ddc32e8565276517663ad83bf07760ed41d686070c2a1dd471893f919b6088433d93b103fe2c2a2dfc061000617f42f5843f097a0fc41ee453b9c6e0efc1da863504a634542fe85f30bd638b4242845707ba14ec2d083f109691686042875b0eae131c641453b9c6e14ec2468e310c0e38a2263c65b171a18e4642407d893217f42f583bf07760ed41d6805d00b238b46a485171c6e12ec13d84950a7a38cc03e867b1c62182430284c680fb1afc3ad875717a62b9c651809d126e01f403d8c830acb18f45cb453d8eb61d5c23f864e8a2f17f42f5853c893317f42f5851700ba016424c853d96fa10aa24cc51700b2352402e8e2d093238c4712875b0eaa17f42fc85eb077e0eb471b84bb04f6125429e8e29084a0ffc2b0cbbd18e21974636453d877e01641d6827b07760ed430a8611098f4fe42638e3e8a2f12647188e250eb61d5c2fe85f3077e0eec1da83ad1a2a145c716848308aa193c0428e3304a614f430686150c2238dc9fc82771c7e19ec5e4872f2762390402f93748a7b38c4712875b0eae17f42fc8e29084a0ffc6338b890c72319229dc75b0eae193c7198085077e0eb471b867b091a1984714818f1791145e24c8e310eb21d541e085fd0be60efc1dd83b5075a018403180e11a9205fc29d842b0a2e38dc13d849b1c52185430893f91c7e4ec49ba8e410e5e4ea45f6453b8be60ed41e0806302fe0efc2fe806101c2345424c8e311c4a1d6c3ab87550bf20eb421f84430c9e1c0c71982531c820cdc22e811b0a7612ac714842507fe318c63386f7185914ee2fe85eb1c6e12f439786111c7d145e6d68d49078204447188e250bfa17e41df83ad085638dc13d84cb1bf21854714842507fe14363af892e89970f0408883b5075a4ec49ba8aa9147e0cdc09c8bb0893338943aa85fd0bd60efc1dd83b5075a180c30386090c0a09dc71b8e2927f238fc2638d15099638b403080631a9212f49d8937509361262265c75b0bfa17cc2f58431091a115425a84831906021432e8bc6898f38dc3aa85fd0bd6017402c805b1c5a12ec6a493b126ea125424ccbd90e5e3902248c1830903029c00093650f2510ae3ad8755077e0eb433b860f04e910a601a828900d613e214dc29b01c110263318437075f4d5c44e439d8b7e1d221c7cbab26be2f721b9c2d1064607a498f822886a7138c15180e2866b10a42fb842a85f713642c98600835f1d4c3414119837e04640d7428f89c20382143c2850d01097e1a787208347006c24041958a8a170c269860082d7178c3f5819c820706642b087a90fad03960dc806d0b1a05c2063c1b5069601ac0b8404785fa15042f187b902550106023801d266a0102023c0e5002e17cc2fe8047018e120c4478040818f010407287570eaa0f042f983bf076a32440b582531742040c06380710032065454041699d56098c70440e58eae1d543ad83c10bfa0efc1da80e5127605a40d182058c9e094a0d1c7550eae32445d0806f020505a62fe83bf0782039402380410be60eb4241848700c205a425680bb0c1a063e30a827682d318d406287550eae17f41df83c101ca24ec26782910372011c020809b0eb232ec3a585f9075a109c63f861b06060e1c3048603115609dc4418bef0f3e228445c840101a5011e0238168809b17f42f983bf076a094c242811a808f03143aa87570bfa0efc1e08041004a001402c83b50be61d643ad804700c20134072893b099e0a4402f817f150206d43038619197617ac1d686090c0618a413b84b516d62fbc65482fb0cbe34ac6e68e0f1c6e058c12f85d882d30094356404d884218cc1ee8217066a1212025c1a303cd011e0238049804a0012023c0470082026c3ab87550eb232ec06283c10bfa17e42f983b500b2017c0bf8a81036a05a430d861d18fe2dac216804b00520a3c026893b13fe133c17e8541075e034a023c0c50eae1d543ac8cbb009231fc30d818f008d01263ab87550eb232ec06283bf0776104c024861d071e2daa0cbc53b0ac901262098049031f009c00281699c9e01043ab8755076a0eb402f83311b8a38c41908c5e80931d5c3aa8759197603141df83bb04462dac30e8046808b0dcc1e840418082181c3ab87550eb232ec06280490c3a2dac02283bf07760104044c6150435012602280479d5e37ac3ab875507760ed41618e4f05662ffa022c0410eae1d543ac8cbb018a0f042fe83bf0092038c49d8089008a31fc303861b1aba030c0238d26808b01043038169008a1d5c3aa8023000a02242fe83bf07820124071893b0eb232ec06285f9077610bc1108b6b03b6076430e80f11aba0f8406180831a4d05a630a8040826b35a46ae86d51ad901163ab8755008227fc30a87550eae17f41df83c10092038c49d81b9008a04143ac8cbb0a82)) (q (ReplayFast.packedGroup 6 0x2f645eb8bd1032f1bcc2cf40ab832e017c9ba80aa816717f42f5860f0c2a12d2055c19700c201642fe85f3076a017c05580ad1b820f040bf80b30eaa17ac1d683370af23a9435385e71d3612d439786111d45179e3059340832f02ac056807d0eb61d5c3aa83c10bfa17cc1df83b5075a356402e8063087e110c0708cff02fe34f4327870304a635846b88337023608e405ac3270cfe1bc45c240ad891201f4001875b0eae17f42f58431022e016402f80ad016602d42f384b50c2a1e7c03e84310eb61d5c1df83b50462094c327844f086e215443b87fd045a08ac18a81970db5179e03e80030eb61d5c2f3879f8ca24dd43cf479388ae08e43c9479f886217cc1da83c102fe01342fe84850eb61d5c2f583ad066e15e43dc87a90f3e16844938a55187a0cec61f45a188620e2c2af85a08f3f1d6c3ab879e8f531ee42fe84310be612143ab82250f6e2f2c37987a88f7310c42f985eb0af21d5c3dc838b0b42157c33f47b9886217cc2f585790bfa12143d687a88f6f10c41c583270b41179e305807d08621d6c3ab83bf076a08c4129864f089e10dc42a88770ffa08b418a819706e74ccc1938656822f17f42f58517097502ae03e875b0eae02ac08b805900be018469185e70ca23a5c11c83728bcf018402f823106e70dcc9ba80611d36017c6e085f3076a0f0402c817f00fa1d542f583bf075a0cdc2bc8ea50cfa09dc05885e68cfb370475283270be617ac2bc87570cfa1cbc75186131c0e098c3dacbb30de22ee233ec755018a053432f8c4686e701f43ad87550c1e182c33b8e071d4609649ba8ea506e6392a263c2c503d1045e055807d0eb61d5c3aa83c10bfa17cc1df83b5075a10ac13d8d651ab2017403180e119fe05fc33e86511ac208e408b87b50e06110408d84c717211ed669e8755076a0eb46b88337064e2db45c386611701045e3ad8755022e2ddc330865d172d19f60318d3d078204442f983b500ba05fc67f807d0eb61d5c3aa83bf075a08c4129864f08da113c2208d510e0600446b88337064e1a9c116872f0ffa35b443b86050c2220dc6ae8d5504fb0ffc1e740ab8cfa09f402f937501551ec669582391d711dd610681d888bf34ac22b8eb881571ec42f983b50782016402f817f0eb61d5c32885fd0862121403e80030bd60efc1d683370af21ed43db877708be1df413b80ab0162184c3ba445f8eb61d5c32885fd086217cc242808508be132a3dbc0850eb6322461d8c810cb61afa3dac4310be617ac2bc83b5078205fc3ad87550b420e2c193855f1882313452e8c531706196c0388d2a8f63017c02c875b0eae194403e80030eaa182c33b80ab01624dd43bac4310be60ed41e0817f009a17f424287570bd60eb419b85790eea1ea43d687b10de21bf461f47b18eb61d5c6448a6d19160cec49947ad96fe1bf45c747a9886217cc2f585790bfa121469a8dd91d864c9c11c8b7f027e2a723bac4310be617ac2bc83b5078205fc2fe84850eb61d5c2d0877507160c9c2af879f989a2974628833b12510e2e1c58dc88eeb10c42f985eb0af21d5c33f855f266519fe5c186f31735168669a84571d8509f633e843100fa0efc1d6851704f635942d0805b26ea01f433e83bf0862145c1d6827b1aca168402d8d3d0be617ac1da827c8b431d6c3ab86511ac210c42fe85f30b42121467f82630472115c5b7467d8cfe016c9ba867f00b2016c69e867d086201f42f985eb076a0eb413ec3370af235c413e83270abe310233fc67d046201f43ad87570eaa0efc1da82530c9e113c33f87750e0a1c0c18a85570f274f34116477580be1d6c3ab83bf076a094c327844f0cfa08c403e83ad0eea096413b822b0c2a184c3fe887710aa10e421b93330abe0b2a3bac5f300be0ed41d68337078205fc3ad8757077e094c327844f0cfa08c403e878110aa21dc3fe87748f0310c42f985eb0af210e421b87770efb1df43bfc6610cbe03123bec75b029a196c5da8a430dfa052a3bbcdcd0abe3b3a3bac4fb04591b6e19482630d7f37341938ece8cff01f421887590eaa0efc1d6806504f6359429d8d710cfe10dc2468d550c0e18543088d451ada04d4131872f17d919fe03e885510ee1ff411593b11a8a184c9b88d6c8cfb08c403e84310eb61d5c3aa83bf076a182c28b867700b2017c12c82530456193c3fe844f10ee215421c85570e064ccc2af86579db21a4476b45a18bfa17cc3ad87570ca212142f58cff1ab235146b0860f0c2a115c25d8d651aaa12342d045f78d2e3a8a2f3c6a70c2617663978ea28b7f027c0508aaa84fb1d541df83ad1aca34f46b8848d0abe355430a861104fa35b439780c50cbe2f92265cd350eb61d5c2fe85f30ca2121476184570b4112663ad875515d62b9c32e8aa888bf1bc4642407d8eb61d5c24c807d08be38cc327846d0996019429d85659c821a4c71d453b8eae1d5438281550e05132e3ad875708be38cc327849908da38b42658e37076a17f42f583ad00be14ec6fc86150c2638a425a8e3f091a159419881968acb36b471687550be617ac72085790abe1cbc64f453b8be60ed41e0807d00be05fc6d6875b0eae117c719864f093211b471684cb1c6e113c3ac85fd0bd60efc1d681df26ea09dc72083370af2157c21c884f118a20f429d872f1c7e18143088e311c5212d424683e91932186c64d453b80be) (q (ReplayFast.packedGroup 6 0xefc1d684b5059602b433d8eb70c12181413b8ed917aa2f645e886b50d6e04fc5e78ba51552047429740ad8eb61d5c33184091946225c31e93be80ff182c9a085f30bd615e403f860b076a0eb419b875b0eae02b411787fd10ee2154057855f08723134628844f0c6e064203fc60f1c36182c76c86031d6e0ed41d6833700fe08bc3fb88c50fc607940f481f50d760f1a026c5f30bd615e41da83ad066e01347208e2d1b5a157c0558e370efe053c08d8c40829f17f42f584b50c22052e34b8e3e82371dfc3aa93b30de6327a055c60b2659013612c83b5075a0cdc3ad8757009a046c055864f0ca2113c0a182310f02215443b87fd045a1afc13183290c260dca08dc5f30bd615e47528dc11d360c9c131877f1c0e02cc0a640ab809a17cc2f58579076a0eb419b875b0bfa02ac08d814b029e098c3bf814d096a02cc3848da902ab157c626414f8eb61d5c75c87771706313431c8c50829b1d5c3aa8c41188e1bc4622414b8eb61afc112832704c637246d486090c2a02cc2e58dbd091a2e5a055c04d04b217cc2f58579076a0eb419b82310236052c11687fd10ee21540a68781028602aa0a6c14d08761ddc2af82631b52184c999414d8eb61d5c3aa843318a6313462886610c6e3ae20a5c75b0eb21d5c35f832704c637246d48dd10c12184c38883450b9632d208dc04d076a0eb419b875b1d9e3b0c1318e1b0c1218540598eb7059619ec27d8c42809b09641da83ad066e1d6c3ab87550bfa17e41df83bb0c06183c305860d0cee1224026811b0c9e194429e824b089e08c4212821b02963a946e08e931c0e37a41938b3882970dcc9ee411b8c16180c1da83ad066e1d643ab811b1d4a37047498ea31d2e0c9c74f87110daa316a08dc5f3076a0eb419b860b0eaa17ac2bc87570cae01fc057855f18a602d63778c50815f1a5c6ea40ad864e4cca055c757010a30fc3788c3a809b09643ad87550cee122428b8757009a193c328844f046201fc9ee85e680ff182c1b9404d8be60ed41e0817f0bd615e41d683370eb61d5c2fe83bf04a61214026807f044a02ac05786f1015a315c61f863b1d2d02be3ad8a5d189a30ec31d81d4815b1d5c2d086f1187d02ae69a82391d8501fe2fe85f3090a17ac2bc875700fe2e0c5c28b7f0b421bc4752407f8bfa17cc24283b5078205fc2f5857900fe0e2c3db83271d4901fe3d68b8f029628c2026c5fd0be612141da83c102fe17ac2bc83ad066e1d5402680850b4a02bc1a8838a80fb01f429d937480fb02b403f807c81031d540208be50dee2eea03fc0631d4a1a4c74f407d877e02ac04d83ad029e09ec03e80030eb61d5c1e085fd0be617ac1da833700fe1944040805d01c205fc0a684bd087e110c30a811b02aa02d413384fb099505362f983b5078201740bf809b077e17f407083ad066e044413d80030eb61d5c19d84410856099c339814d032e246451f8bb10f8a01ac69a442b8be60ed41e0817f1b9a1afc3d88a2d153204ec5c1433b8be60ed41e0817f01360efc2fe80e1075a0cdc088827b0eb61d5c08d815504ce065c1028bd317ae246419d8a3e840b196c48d809f1559065e5ba865b16e105562f983b5078205fc35f8d2b0f622dfc516806d121102063ad875700fe19441da83ad066e0efc055809b029e09ec056807d1b82045c74d8ea500ca3a5c133867d064e2ddc0408bae80ff02ac04d875b0eae0efc1da807f022e017421f820480ff05541da83ad066e0f04055809b02220efc0a7827b00fa1d5c2f9807f00ba05fc215814d0cfe19cc24c8bd717a2065c5d8467f8eae3b3c35f87b48ce705343ad877d0cb62f82215c14f015601f413382611d9e383c30986971d9501fe1da83ad066e0efc055809b029e09ec056807d1d36019403f867c82ab1d6c3ab85f30bd60efc1da857908820174102414f8156026c03e80030eb61d5c3aa83c10bfa17cc1df83b5075a183c28b842b0ce60174031843f088603840bf864f0e06094c19b811b016a053c130815509972ed451d8bb9067624520aac0ab0136145c3ab842b00c6110c3aa870309f5053e68882391c1502d61e0809b022202d41308b6f16e62a5c5b68b77027e372205ac7571c3602d46d440ad8156026c03e875b0eae1d541df83ad086202b428b827b0db6016c29d814f02aa194433f879f0f62099c2658bd917ae1bc45e8479f8eaa1ee45cc41558db6016c055809b0862145c03e875b0eae0efc1da823104a6193c22781550f3e10da0aac0ab013610c428b8495091e3a1c308933e829f02ac04d83bf078217f436d805b01c214ec1d684310a2e09ec056807d0eb61d5c1da814f02aa1ea4328804d0cfe1ee43d884cb0f8a099c5d847c5844a1bcc5eb47b98bfa10c42f984850eb62e345cb8b710cba117a33fc6db00b617f421885f30eb61d5c3288485077e02ac04d83ad0a2e09ec03e84950cfe117c3d8826116dd1ea621886db0aae016c055809b0a2e01f43ad8757077e0ed411882530c9e113c21c879f90aa21dc3fe822b04ce09847078ec70c264ca236dc0ab013610c428b80ad00fa4dd42cf467f892a123c70786151d0d167e1df809b075a09ec21885f30bd60ed419b85790b3e19fc5d88c4104ce1dda33fc4310be617ac2bc83c10136044424a8777158e028c5d9459f886217cc2f585790782026c08887570eaa1afc13384950932) (ReplayFast.packedGroup 6 0xcdc026843100fa1d643aa83bb05ca13ec0a786070cae096c244811b031e22e41c78e0f0e5e317404686b9000a001c215c3ed010b000441e88c50ec1010606280410eb61d5c32780850c6e0b3208dc3ad07760b943ad87570eaa2eec5dc8bb517461bc45d9843d0c9e2ebc31b811a871f063c131934684b70eb41dd82e50eaa0b2c0c7825b1c1e1cbc3bf8c4685971d6c3ac875517622eec5db8bb517461adc32d8eca84b70eb41dd82e50eb61d2c0c7826304b6395c168808d180e300439884c30d064f4c250414f875a0eec172816901d62e8a03fc04d029e01fa055c75b0eb202ac6128c130c3a30520c8ceb71b8a0c9c997414f80fa12c422685730c1e0eb430583bb05ca0ed4199860309f602cc0c8814f015e386a0c8c60f0c0601f43ad8759180e302430e81cf1639053e306860b0c1e180c03e8005039e050c59c81fd03fe053c1688ddf0032337a0a7cdf5003233e208ed3450af502ce0578eb681571d6c3ac8b291656186c58f407f9ae2182c34b8d6c809b1d643aa804d00fe35247208e2d015638dc08e86090c2a184c0598e311c5238fc246872f2752329a08ece371c5a01f42fe85eb077e0eec1da83ad27f209dc08e86111c5212d424681911afa1d6c1df83bb076a0eb4a01830d059e023460e8ba4823b38dc71f872f1c7e0efc1d683bb076a4fe42a8940280ff013403f8d591d4a047430985f6823b053c74d807d0bfa17ac1df83ad04ee381c131811d0c2212d40c88d891d4a0ed41d683331c960c3419182cf174504760a78e9b1c0e098c1df83ad04ee3a9403e8ea30596181c08e8e92859717f42fc85eb07760eb425a81910a5e0bac1a8407f829e17f42f5807f0c2212d416583bf075a053c30982770bfa17ac30884b50c0a0ed41998143085605d4221838f091a1a6c72344438bfa17ac25a88470813393c1918bb0868b2d4c5aa861b16810ca63ac87550d562da2165c613022e18140b4807d075a18443ad83b50666073c0a1817504c61dfc6fe83450646197462141179d9e098c70d407f809a053c08b807f0c12185405983290812110c0f881ed05950cee397866485971d542fc85eb076a0eb4199853b0a5e0b2c1b9838b0e5e0f1c1918e471b02123419d42cb8596132c731453b833e01f4002815701ce047a265ce8f0bf217ac2978da1093314441698c1a888702cc30a807d0bf217ac1dd83ad032214bc173835088573adc165838e86a31d643aa8350881302bc76c438f8eb61d645ea8bd30c362ef21c5ce871b2a395c288832305a6300a1b9ceab1b1a393c397873c8653185403e8259032202bc19443458eb21d543558ca6865317ac2fc852f0eb61d547678ed91d1e0b2c6d08511192e1974649407f809a053c08b807d0eb21d542fe85f90bd60efc1dd83ad04ee195c03f8607096a064429782eb06520d141a8c38f06a21adc35a8ba686a31d543ac838f011a1ae45ef434587760eb403e819105d63a342bd8ba486530eec1d6807d077e09dc0c882eb0bd617e4297818f065222e219dc511192d0ca63aa83b5075a0ccc19482630efe1cbc6fe8323188d0ca67078e571b2a0b441918511180506460cf80be80ff195c34b807e823b0efc1d6814f04ee01f43ac875507760ed419982e5023a1cbc0628bed0c3a073c587411d9c1e395c1688323174501fe0a783bf075a09dc32b819100fe3b2c3ad875507760ed41d6833305ca397c1918bbb176a2e8c32d867b023a046a0eac84f0cca06ae4628896832f0eec1d682e501d602320c8c14f0cae1a5c0c7cecb04c6385a09ad39303d1045e3ac8755077e0eb46b881171aca35b413d872f031e4ec43bf8d45194e182409a418f8eb21d545f68bd9091a3554303813482ab01f42fc85eb09de057c0cf852e829f182c0578656829b142c1f6414b996a2d8c3108c76828701f42fe85f9084a4e24216411d8eb61d5c3278651089e08c49ee411b9c163afc1688e52815f1a5c34d8e5e815b1bf437b804080ff1a5c759404d8be617ac1df83b5075a0cdc2bc804d00fe39047168dad0abe02b471b80af0c2a184413b811b1c7d02be71b8e2d0eae1d542fe85eb1c5212d4246814d193e1bcc64e40ad8c16052a03fc5f30bd615e41da83ad066e1d5c03f80ad1d4a370419380af1d2604743da8080823b3a6c1df83ad04ee07b430985d9078d02be74d83bf075a1824302827702363a8a056c07f076a0eb419b875b0eae0efc05780ad0c9e19442278143046208ac3fe887710aa10dc21c87810eee157c13b848d0c2a36f2056c0af00fe17cc2f58579076a0eb419b875b077e02b430386150c2209dc040867f0e5e3afc7598dd50cf60c9c0aa40ad815e01fc2f985eb0af20ed41d683370bfa12d4056814d0eaa0efc1d686971d1a184c13b8bb30df22eea056c3b5075a0cdc1df86bf064e37246de848d015a172c304860504ee375408dc72f010102be03f83b5075a0cdc3ad8757077e02bc761864f0ca2113c0a1823104561ff443b8855086e1e040c782ca815f01fc76783b5075a0cdc3ad83bf015e08bc3fe887710aa046c30386151d6e09dc33d8bb482371d6c3ab85fd0bd612d41658c45188618dc21b40af80fe3b3c6ec85f30bd615e43ad875907820efc1d680af0c0e18543088eb704ee3b6433d8be1018a2f9c09f86b50d6e2ab45ed8ba9023a06aa057cecf0eb21d542fe85f90bd6)))) (q (q (ReplayFast.packedGroup 6 0x4dca056c213015a18640a5807e81572ae404f892280ff010404d85fd0bd60efc1da83ad015618243078615097a09ec1098333015e158403f8e310716102475b40af8156183c3048041015e02ac30a85eb0bfa010404d860f097a01f405980810ac202341a240b3876a0eb41098333015618542f585fd0082026c30784bd0c2613ec0a7933e815f38c41338eaa8157010404d83bf07760eb413a80ab042602b430686070c2202cc194838e815b010405683290bd617f404d84bd077e0eb413a807d0eae1d541dd83b5066602bc040808d17b22f5c5d880e10de618142878ed8815f0ed41d68333008202b419485eb0bfa026c25e83bf04ea1d6c3ac875509f62ec45da8bb717760e2c057865b0d6e14f2056c3bf075a010404d82750eb61d541dd86030c1619dc0568e09061a3a0407582e5091204d4285835081c3154470440af80820ca408b81e90fc623143fb80af1d1e126c76740af81c20ed41d68337015e1afc193849b1b790386714849b1c6d02be19483bf075a026c13a875b0eaa2ed45dd865b045e38da055c3bf075a010404d827507760ed405580ad065201fc05783f10c2238fc1728e5f04260ccc2218ed8815f0efc1d68041013609d405580ad065201fc30c8142815b0efc1d68041013609d43ad87550c1619dc28b8e3f1c2e397c0e784cb04c23b64191811a81570efc1d68041013609d41dd86af05ca02ac306832900fe0fcc1a840ab8d5e0eb41dd82e50c320efc020809b04ea01f42f586170a2e073c26580af09f601342b9844b02be05740a1811901c202b403f80ab0986015c2b286b71c06335c201857a815f010404d86190d5e185c28b84cb039e0eb41dd82e5077e09d43ac83c7028601fc0558b390aca1adc057861f186d15ee3ac875718f61bc463a45659c82098470d45618c2a18240a143458eb60d142b086210c3a31b22b0c75b0eb2328430f8c6e8aa3010404682130eb21d5430b8e811d563adc74986f10876213c462883d0fc60fb49bd850b058a1b4a29ec60326c114ee0ff81e68a1f0b945d287590eaa2f6435b8bd489971d5c3aa85710e05130e3ad87590eae02ac0f082d10d6e2d9c5b083730de2398a258c01307a5128600280ef0241110e19182ca871f3acc172835087173a0424d8eaa80ff1d6403f43458eb61d641a241cf8eae1d541da83ad06660cc42bb8702829701f40e741179c06126c707408d8296045c743407f80fe0234586861b160d0dce5ae861b16890ca6194826104d238da194c9351bf10c3671882611c110b361f6932b0fed03861e085fd077e021c070414b892a126c73e4117891e3a6a059c611075a0eec17286070c1a0fcc29480b3029602ac08b425b87da198c0cbc175107d063e3ad87550ac105ee9d681e8823b047441f4175916622620b4d31d106501fe3ad875900fd052e70d8eb7029602aa0aac1e9029b00043b687e88297398c1678da0823b22cc44c8664818b0cc4382404184260102059c11d1af215ec1698dfc815b02b40cb404180821592057c0ad0eb61d6405786f3167231543108c34815f1d6c3ac8757029502b63ac8755018a1aac194861f18f9023630e861f178501fe5f38b0b0c422f02026c57309dd0106057807f009a01f402086150c2202b404683ad07760b946b28d451ada3534397850e815b01f46b8808d895a02062b9844c8083013403f80af076a0eb41998041011a184c05680b302aa0efc1d6827b010235b2059c04d00fe02bc1da83ad0666010404680ad0c260554059411786e63aca059c5fd0bd612f46a68323029d02b630981551ac9023630981551ae10106026807f015e0ed41d68333077e09dc0bd80b30082181408b87570eaa05a4046875b0eae02b4191814d0de62fa45f1865b0cf62f5c729843d0c9d05363ad87590eae1d542fe85f9018a2fb433d861b029a394a0b4c041009a01fc05783b5075a0ccc1df827702f602cc30281170eb61d5c1318dfd06460b3432e8c570de215cc62641178eae1d547278169064602365dd8bb90de215cc5d94041809a01fc05783b5075a0ccc1df8277016605ec1dd861705ca186402080811cbe0c8c08d82ca81031cbc2b9808080830eb41dd82e5077e01fc13b83b5066602bc026843100fa063c131872f1a8a37f4020808d06460b4c12d8d79087a067c0af40b382f601f46b88e1b022e3a3c73181550c0a05d405986051d6e1d6c3ac87550da6142c1868ba9059e14ec6d0430d8eb61d5c32d867b07da3b0c41d864f08da11d4461844f1cf234d441883ff00220f3a0baceb70eb61d643ab87550bfa17e40628bed0cf6186c761814d829a2f120aac57302a902ce368830d033e00140ab80e7024102be0ba80b30c2602ba0c8cecb0bf217ac297838a82eb02cc3098656829b064432740b380fe02cc1df83ad04ee18641da833700fa1d6c3ac83bb09f605345db8bb50c3a064c582414d80fe02cc0a6817504c61a6c6fe42cd8c321d643aa85fd0bf2031462e80410cf6186c1668c39032311b4212414f8efe1d6c3aa8c430cba311a0a6c3bf075a09dc1da83371d9e386c08b84fb0eb61d645db8bb5263218749e440b3829a182430980b2829b0ed41d6833700fe1d6c3ac8755077e09dc0a786050c223adc7558dc502d238247408327045e06445dd8bb50fee0b1432d88c50da620f40a6414f877e0eb403f8277076a) (q (ReplayFast.packedGroup 6 0x10417d4195808206523d2c0410f4918060208600878701041e148af90fa05ba454c44f09121122453c86d15e9228609d8a6291371f640e548058b720de4402489986f219fa44bc60904ed22465368adf027230ea444c57502b1221e5bf8a3102722a72442ca03153e04f454c4883813e02743aa40d781ae0142087c10f075921fe0b7838b10fb1de43e4487b864e08ba43cc01f266921de28882d9009521ce0fa81e490e314b4172486d98a204e453d486b8abe0c9c9cd4865803e2a9a431d3cf1099218611b8453081d045e00a811690b7004c1e7485986720f0242ad32b07d1214e27d8642909701f4053484980c615cc22548478eb2029a422cac51566042c4aa483d8de22b3a41bc71d026920c6247882fa72e10da416c6b10d0120ae3578680905300941ee48278032083402a477580321dd2412c1d1049d208e9cc8436904307f40f2481b879e4d243fa440f8026103a3aac755086d200e40185fc9033060c053481583fa079a409c26903c9202e9a187fc900f05340f3480386f6236a400c01307fe103a399c05d08ea112236ec3ff079e188628f83e88b3b0a44267834f0b1e06d446888ab0c3e18842fe86570dba1ccc1d1417f82fe0d6c07f43558b3a0d540bf45918b2215e23f9c02707b90e261c481ac8fe315d42764085810a0fa23f7c48d086d1e2e3c5883e8fdb36346c583c28fd7097454d47e388a60f4c21c84f10aae13b23ebd39f04591f5626587648f9f142c3e6c4f109d51f2e28587c58aea13ba380c2310e011f0636a86248f7f4e7c115429d853a0c323dec71d0b0204d22d1c5a30cfd1ee618382208f6f08e403a47558eaa215a3dac00d1e211d1621087448f630f4c3d6c4f109d91eae00687648f53043c9ce4099901e02ca04ac099000602523cfc4ed09d614643b84799a672072a3cac32122591e3e386870306ae0c0a3c6c30504251b4e24786d28f171fe411642ed889e0f6a174c2ed074e0ba2369c6d307d11e1e09f80a6820716b4081478589e21e0e39083d28f03140c276477f8a0a13ac27683db0a3210343b8477d8aae1dde28584ee8ee315a42b686008edb00841ee47698e160c0c1d2827e8ec31c841e7475d8cf6188a0bcc159037a05e4300475b842618ca3acc07d0ff9179e2f388388eaf0b640f447558ee608aa3a5c01b08260f7a3a4c2fd02691b860fd86e08e8f099c115474580360f7a1f2c48d07c91cf6005939c8e7717dc1d147398aae10ea39bc26103d11cd6990822a8e6300841ef83dd0a861664300472ba70208aa394c31502ad1c9e098801700a91c8e009800b1e451c869a480008e3f0984115470988060faa380c1f503b1075e10681d68ddf123c9a884368dd7044c9da80b2865f0cb419783c28dd30b040ee447d88fa0f82373c0c300e91b9611b86e384061b8600581ca8dbf016c9bb46db91022372369c43707f2113c1ee46bf873a1aae99583ea8d3b016c0b9815c8d1b123c1f646618bfa06ce1bd83c6820706cc0814141836a0502214c4cd085108163308204857b1d3c15e4047836e011a040c06301010a1e3a9828684bf1d3c12f43838ea20e0a345c05b26d5059e3ac81668d0b1d4437146838ea21b820b7c1b502dd05b60da816c82e306d40b846818e9a1ce233fc74d0e7519f63a687348ce71d3439b465d8ea21b7a06ac1b901a903460dc80d08caf1d4c342412f836e04ba095c1b7025504b60db812c8c7b1d3c38f46218e9e1c8a30fc74f0e4117f63a986808bf320bc3e645f791061f521d6c821075917ce41087c08bd720843d545e790421e3a2f1c8210f0d176643b87be8b9721dc3c645a590ee1e122d0c8a910c1167e454885a8af722a440545659152201a2b0c8bb10d9154645d88448887232c221453d919621ca28bc8cb1035143e44d87bc89f722cc44844cb91661e2a261c8c5111112fe46287828973230c443445f91621a72221c8af0d39102644285e2878f21fc2f143c190fa178a1dfc87b0bc50eee43c85e2874720ac1d143b590520e8a000c75d00010eb63b88000873b1d840004199836606620cdc1b30335034e0dc80d2833b06cc0ce438f8eaa0e7214dc1c105350a3e0e0828e869b00841a6438b83721e621c3c753070d05262a5814886a713645af4351860e4f7a1a2c02327d5037e0e080de81c70704071417f837a05fa194c75b0d190c363ad868a86071d5c39542cb8eb21baa13fc7550e9109e63ac86e884271d6437341cf8eb21b920d4c1bb035106b60dd81ac83271d543a341918eaa1d120c7c7570e51057e3ab8726829f07041a9414b91761fb20a1c70f0e1504d61d185e30e0220b208dc823074504661d1882f1059045e02c80d7012504461348267238103b625f85e9097103ae13c83a904fd039e0c18aa881c34cac3ed40b38ed20002057c53107d102b600983d0811b0054553407fa79607a203ec8770f29010e28883ec80830efc1dd807d00fe010430386150325010603f8041013601f43ad87570bfa17cc2f580ad0c12183c0f684bd008602040028561011a02bc10681d3004e007c32883030906063c630845f1d3502be056807f00fa001430483bf0776005c1114043876a0eb410983330bd617f4020809b015a183c25e807f03de07b4309807d07820efc1dd811109f60b2c0a78e371d9e167c0c88e9b024e047c226800509ce039c02193fd01da) (ReplayFast.packedGroup 6 0x4ec1ba88ef1476133c3358a5e8e2f07040dd88fb099e13145648669158516ce0dd81bd037e250c09d8954872f0e541c983970aba15640dd81b1037a17fc1de854110b2220430c88bf11561a3c32e87110bfa2b2409d8a5e86331bb42f683ab016a064c32c81910d5e17d41d9818f038206ec0d885ff077a06fc2d9868f13860c64563892918a227346278c4d0e9e0d3c17e85410522133c38b8363023206140954319838206ec0d88319063e258409c8af315ea24044df8af0938707040d881bd037e297453d8a7911e6252453b8319063e26fe3a782fd0a820a4426781190e2f2304456865d0e2217f22d9c6ed0bda0eac05a81910d5e064c2fa83b3031e06ec0de8619137e0c9418c831f0e2e16cc45eca7902722bca2d9c9610d5e07040d881bd0ea20bf42a08683116a22f4460881706f604644e18859138a04e42db85b3030e23cc5388a7505b60a0c33a86cf1471271632c81c1037624044ae828315e219ac55549c38cb207040dd89c3027224044ae84c515e219a457249c38cb207040de88f312ba131453b866914e11c5e2fa83b30dda063c0dd81bd138229ec38987171d75270609c858f15e925860dd81bd037e258409c894890b31d4417e854110b21a0a4dfc659038206ec0d881bd037e2b1c4948c5114ba2734627874f0b1e0bf42a08683117a22fc1bd895d189a19a462085b7098a22024ddc5ff077a18b434740b5837606f405a86a69373034c3bc83b4816b17d41d986ed031e26dc4d980b48e77041c179873b033926de0dd81bd0dfa1bcc45349b3837606f437888a191422b324d8cdbf1a0a115c6e349af8d321a548db49ad846a072a0dac1b5037201ca4d5c2670cc50c2e18582ca935311b4225463f892a09a431f45318a620f9a423c847045d1f6e20382030dc6188c261c4c30fb5269e28287a2926b003449a49a5892a4d9a080c4f102010ae600182b888fb008423e49a388de111a47ac4d1116213bc47a84ec9343005499a45bd917216f4225499f838206f400f809090e30ee40dd83ab037e047c4388120933b014400c821a92b706ec0df895b02162b8a4ccc1c1037602e24cbc5fb038217fc0df804f00ae006c2124995838206ec256c4ad017126460fa898f83ca369a4c6c3f900a1262e2b88dd70d26373a4c4c7111b9d261e67d869319e526169d281ca930710040fd840e93031bd4322497f9b7610046684157837606f41d983ab02ad25f620085e282af22240ab497b8a4e13aa3bdc1bb037e1dea4bbc1bb037e016c0908d728bc700742f1497392c6254a48ec34f0c79242e132800091cb17ec2f686130c2a14ba2f1c8e5004a34742f188e907560ef41dc83b30046503c00b8cc7000e06f40df873d075a1f7441c89768bc7008c2f181c1123a0ee41d982c28bc7005c66380251a3a008c00381bd037e0abc07e84f11216178c1e8490b87560ef41dc83b3281e07040e2824d121525be16180fc91d307040df81f50066015c66348e5838206ec0df88e512ae25bc4748973136a07c44cb48e992de17ec2f681c1037606fc162811f1a0225ec0fa8057198e184c30a8d310a5e348428888e9006627524bdc02312f6005c663497b804a34741d583bd07720ecca0781bf03760b1408f8d01000e25ec25f803f020e25f41618aae92fb001c0df81bd055e03f4278872107a125ee0de81bf0fb620cc4bb4979837606fc546810712e925be0128d1d000e0ee40e081bb07660ef41d581bf1a1e25bc02b8cc70046503c0fd8905151a25d44b9897903c60b14083811f1a0125e60de81bf0fd21f841b787d912ef0f440e684f1055e03f24b9c003038206ec4b9491f838206fc58f89b50066247a4b9c259013a02dc67e496f87720ef40118017043125b620383ff19c9254620386d507a22544312496b803e092c0ee48ff880221da14dc04f00aa138414d48e991fe041c47442559c0a0b646c3425184a20ec412a4969891e10aa4b3c2ff03b5259602a804f0a8a1384300495f89364de24aec291099e06ba4a5c2fd0a8204b44a580d292b302741ba819c852b0c0414a81eb04411e463c8837f035a14942e084ee8493092412283c292a30dbc445484b909622724a7c83f07d125164a2894d929a125424d9272929b4a142479278928f0e342e681ac928b41ac831848d20c90bee2dd82fa928319ec321493f83ba0c1c0ec4215803208540ed493b880e0f3a2f9c5f310ad136e26f832886bb0d7426d45e38bc600f249cd2750802499a49bc1d906b2076a0ebc01903ad178e2f18838926b10041e749338e5a1c32497c57109dd0bee2a282fa924f125421d4305860a0b2a492c4950c7f10ec31f80a6923735d46678915838206fc00c820d009d244e1fc805682af0ccc0ab4655804a03ea14bc4d50cda0a5c194465187fe188c1f488411115136e32a865109b60ca2486c0170a0a1e8c1ef84eb09da107c2dd82fa9213171c0d445eb8bd6210a47ac5430b86180246bc5710895232e22984368d734c7499583eb0d72079a022c0130089232616788068d8f1b1c3c648c58a5613aa461c30f12890bc61b382f1153522ee2c7825d0c82090c30f816f064e08fa17bc2f70d52197245cc46d089122ce2b884ec8edb11fc3b648b18b261664276477f8d0e194a020c0410efd1cc6020873082f301040bc479f80821e7a3b8c0410ee10cbe020832e85f7))) (q (ReplayFast.packedGroup 6 0x31340a5837906ea1a9c2b08bb2829706f40678a5d03762b1c2ff83bd031a313418685b510da0d3c2c78659037e27340a58c4f0a820bf410381c1125202d40d882810d4e16e433f88dd11be220408c84c5050631043368bb2850317fc1de830d038224a40dd8ac7036215843348bb318820a0c2db84c50269095e2dc8898831b06fc06789cd0296313c10381bd14ba070449481bb158e06c41d985f50e2a011e148854105fa0d3c023818d030e0e8c46a812a808f0d3c2c784cf0522150417e8135030a011a0a5c207019e06fc4e681bd14ba070449481bb158e02d42fd83b903620ecc2fa814b05f20bcc59b8c051376157462686a7099e0c0c10988c310da1abc619858f0a7e2012103c0cf03762b1c0de83b30bea1d3c38a414b819e1c6c38c8281037e27340de8a5d038224a40dd8ac7016a17ec1dc81b1076617d41de83a31536254c3ce86db04ba052c619870f166e00cc18182cb10da1864315858f04be081c62681c3099e18e406a8b8300ce095a387c0cf0e361c64140870e8e3706ec56381bd06f20dc4353855d18091c660de80cf14ba06ec56383b30bea0d3c38ac30310d91c3e0df89cd038224a42fd81b107461b6c4618c328db7235429f851485030704494828d05222cdc4dd8c4c819f02d40e081bb036206f44b080cf02720d0448082810ba2177429b853f0a822bbc56c8af3057a0c6435386c30d8a046414682911526156457846c58bf606ec17c88c315251b0e2fd83b911be0d7e34086af04250c662fd83b90d86084a15ec1bb037a0d9c1b68abb0aba1a9a140c1bb019e04e40e08901068225840d881bd057a2a4c019828d05f20c6435386c515e21d4c26782f706ce2aec2ae8af30c3a13e417c828d006606ec0de83b3077a019c0358885025e095c3d981c305020d7a17bc2f905ed1b160e081bb120206c42ff83bd061a19a42b08ae5017a2aac26285bf06d232fc4dc431992c20be40e081bb027224041a081b10e9a0db417b42bd8376033c09c81c11202258405a81b1037a0ecc2fa8319057a0e4c17982fd15762bcc4dd8af1099e157435386a90d5e1b2457785b10d022374440830313811aa62fd878c8abb17ec362878c857b033c09c81bb016a06f42ae836706da2aec35385b515ea0af408dc5ed0756046a15ec1bb0d5e1b14579869f057919ce1de83ab04ed16d61d985f5060515862ff83bd0cd60c322aec0cf02720c640e081bb120202d40d881bd076617fc2fa83bd0aba0a0c1488aab15e20c342ac86590cda19ac56c8ae50d4e1c3426685b5031e19fc4e086da8abb033c09c8319038206ec480834112c217ec0d8895312c6145456c855d11862bca2aec0cf027206ec4b081c1120206c418c834112a6258c28a8ad90ab22bc408c88d3076617d418180cf068204e405a81bb037a270457a825f0c7a1aa431c8ab106a222122acc5ff077a18bc3474515806a04ba18cc1bb0ea61d4457889bb15e5033e0de83b30bea033c1818a7a85ef00cc1468973025d0a76014842c819f06ec0de8a1706d625841a180cf14f20bf42a081430e9e06f40e088f30376285c05a85ed036217fc1de83ab1d820a740c886a70b720bdc30c868f14ee0a4433d85a285ef06ec0de8a170b721d3c0e088f303620bdc53b8291099e046409a88c10e361a1217bc1bb037a285c2dc874f038223cc0d885ff077a0c3432c867f11b2237446f833902321a14141871b1482220433684c514e10a763a781bd038223cc05a81bb036217fc35782f70c321a0c45a88c1283604641448283052228cc5208a77053a19ac32c86730d4d0bde35780b51d821d3c0de81c111e606c42ff83bd0d1e3ad453b82910c3a18e408c8a291466230417b83511491033e38789610bf60ee40678707059602d476081bd038223cc0dd831914ee18dc31c889114660d9467d80350066299c3188a2886cb07042ff85f5037e0d9431884211676013a1b2c1c107660ef40df805700a2085c1b24319837a070447981bf137618ac51482db80ae00cc67d40cf8e1e17b41d580cf02371c2c0c840cf86861d3c0dd81bd142e0dac0e088f312c202d40d885ff077a06fc35786c50d86293c092810705e6367c39f830d14ee35ec14883210236205c16d40b58bda06ec0de83b30bea0eac0df86ed031e02d40c883190d8a1b0c09280cf0aba258428a813910da29d42ac8a4e8a2b06ec0df81250bea0ecc376818f15ea2aec577810b0a2915760dd81bf024a17d41d986ed031e2b1c6288c4b180a156608685159b1e1c446cb40cf8dda17b41d581910d5e064c2fa83b3031e06ec0d881bf0ab215741cb85b311421d3c067813b0e2e211456285370782158428a40cf8e9e06ec0df8125038206c40de8a0b11de292c52d810705e60dc429b85151b1e21bc9ea871906c6046c1dd80cf02590e5e0dd81bd0e290c6605a85f507661bb40c781bb037a0c641cb8715827e04f437b8a1c872f1bb42f683ab03221abc0c981c1037a25541cb87150e2e04ec47784cf098a297c3348a568e2b16cc2a082fd0bea0ecc376818f11421d3c2ae8559038206c40de85ff077a21644408619117e1a3c32e8715026a250c09d88ef0522297a4a1c1c1037623ec1488ac8872f17d41d986ed031e22842d985ed0756064c32c81910d5e250c1cb4955837606f4565813b14c122860dd81bd1141250e0e081bd0e2e) (q (ReplayFast.packedGroup 6 0x66c3e8864102d90b6e6d581c1037a0ecc1de8095049e267c02c805d1a76220c6df42079b9e1a546d841e383fa20020c4c05913321224067875482d7125413387548237063408d4125824a1bdc3798af6824b20f4563411b837606f40ad80b51bae371c4c481bb037a056c05a8dd70bea0ecc0c78af50dfe2b32067c259016d02d62fd83b9038206ec0d881bd076617d40df80b5019e046c09f813d127a23ac0928a190ea60a44267816b031219640f186a70e1a0db40c7867f143a236ca0d858106f60eec0d785410c320b2c50d41e3819e046c09f813d031206f40dd8125143206f40e081bb11d6133c14881bf127a17ec1dc86030c1a183c30586710cde09e450280bd1422286c0508d6b1aa6356c6a1861b0c3a1ae443b839d0056252a0c4c16b037a033c08d813f038206ec09e88eb024a286426782910ea606fc49e80b50bf60ee41d985f50606081c50e870b0d4e16041a18ec11d9a0db433d81891d6a15043028213143506260dd81bf037a24f42fd81b1077604d4a0d82f305fa1a045048a1b0d5e1e320b5c0cf037a06ec2f683b30bea0eac2d586a703c6046c067813f027a06ec0de85ab0d4e16a43378a10824b033c08d813d027e06ec0de85ff077a0c3409285ab0b521a9c3348a10824b033c08d813f027a062409281bb037a17fc1de830d0b6a28742c0874f038223ac0df893d016a17ec1dc81b108120d8c0b58a0d006a0b6c50d89bb0426015c67d873f0e0d0b6e0dd81bf037a24f417e812e82d706240dd81bd038223ac0df893d02d6156450d8a0105fa00cc0974189837606fc0de893d0a7e1504506816b1435049608d81bb019e04fc09e81bd0bfe0ef418685b5143a0d0c3a78659038223ac0df893d016a06c42e984c5099a284450681890cda05ac3538a0514360db414182fd0b45046e06780b5038206ec0d881bd076617fc2fa83bd0b66046c50588fb024a052c4aa82fd05b6174c26784c515922b0c18681890cda0c0c32c86a7154a22841bb8283069e168a16dc0cf0b66052c4aa854105fa04940dd81bd0236282c2c181c111f606c416d86a70b5610241b183650a2a0d2455f80330ab22a2a1b2c0cf0b66052c4aa8541036206ec0de811b1416160c09282db0d4e16ac44088d1117e237417e80b5076617d41ca83650cb21c3433f867d031e0e4436a863d11410e56358868286cb06ec0e0811b11f6033c2d981bd1416052c4aa8541024a160c0d882db0d4e16ac5648881016a0ecc2fa8303037606f435388a10e0e167433d8ecc85b7033c2d9814b12aa150417e8125037606f408d8a0b0b0617b40d883b30bea0eac16d8881117e0d9413f86af0cba0c0c34f88a086cb06ec08d8125019e16cc0a589550a8206f4505858303620b6c204836305fa070447d85fb0bfe180c28a8349157e00a4306842c86930d8c09742db819e06ec08d85a9158619bc103428183760fbc2558abf0c363a420c6c3b30bea0632103c5ed076617d41d581e383260636181870a831317fc1de8669061904960dd811b076617d43a7812482d717fc1de862b0d1d052e2fd83b905961814109412586062b3208dc3b30bea0c0c0b581c1037a033c09d88ef0296297c267829103760494353874d023616b42d980b50362228438385811d823b3431c86370cf628b452a8eb50312255417e8541026a220438e88bf0d0906260e081bd11de0d9467d80350066294c3188a2282d707040de80cf027623bc0a58a5f099e0a440dd81250d4e1d3408d85ad0b6602d42fd83b903620ecc2fa86590cfe236c46e837b035e1864386818f114216044408541059625520a5c1bb037a0494353874d02360704067813b11de16b42d980b50bfe0ef40df830d0d1e196430c85b50cfe228438388d911ba237c2c08ec10672052c4aa89bb0c560b6c511414b838206f447781b105fa150434288810e3a131408c8a57050619b451d4125823607040de80cf027623bc2d680b50bf60ee40dd81b10bfe0ef40928a5f061a158433485b51476295c05e818d11420a0c04e84c51abe35bc3a7873f1ad6084c6b389550dae1b6441b4125823606f4067813b0b6602d42fd83b9037606fc0a5816b031225542ae8319149604940838d9f0e7e084a0c4c659038206f409d88ef1476027426782910ea616b42d981b10a82063444083bb0812203445587a7057609ac0d7895901a6187408381e7005605320b5c0cf027606f408d85ed076617d41d5816a8297046c067813b0bda06f41d985f50756052c0b5c27f0d5e05ac4aa8189019e16cc2a082fd038206f409d88ef099e0a443a9811b0b5a06c41d985f5077a216409a861d14460c0c450815106922094523416b838206f409d88ef099e0a443a985ad0b6606ec0d883b30bea06fc2ae83191496049452d810705e6363c29b83031b2e1ef4450414b838206f409d88ef099e1d4c2d685b30362196433a8a57013e06340a589550aba0c645258a5b020e14dc0b5414b8a82052a0c6c1bd076617d40c4c5810606298a0a5c1c1037a23bc26782910ea617ec0d885ff11020eec20488ab10be0aec0d784a301a6186430d83e3005210b4529411b838206f4067813b11de16cc05a81bb072a0de40c4818506ea0dc43538a3b149615842ae8a5f12aa133c4a5803300564e7451187e90b6a07ac0f186731c321cfc08d40cf837606f40678ac7031a) (ReplayFast.packedGroup 6 0x31c17a861f024a19a433585bf15c9031e0e081bb031a011c09c890100d206f432480c71109059604d81bb031a011c09c85ed0bfe196424e8ae507e212f2095c1b1008e0d0454d81410232234c1da837b0ef207040dd818d0272240403486350bda06f41d5812b01a2173c035806d110a2244326864b05ea0e4430f810f0dda049432c8192828307040dd818d008e04e4480834100d218d40de84c9099e22441c886470c960bd4442806b117504ae1da81350ef2059406840e58c0a09fa023c1bf139a17ec02382f305fa0b6c36382e0808f0704494804717060a2418581bf139a06340d880e50bba17542a080c705c21d8c38d83a281cb07044948047170601ac14481bf139a06342fd81bb037a17fc2148c3301ca175c2c6858909f22244624802900660f5456a8b3681cb070449481bf139a011c5c18429186601ac144830b03762b1c0c685fb0362031c11e87c70ec600cc4b18b370256230c0c282e10ea20e8a023c30b038224a40df89cd03762b1c0c680690bf60ee41a382f50e9e163c023839f051a0a4459b8c4d02ce192c1708c3b0a821324036817102821f1c0c389630255011e1a382f50b1e070449481bb158e01a431a85ed0bfe011c626864b1876132403680e50ef2167c06884610136027404f84311766310433684ba81cb07044948069068e0bd40238c4d0c9630ec18587c901c9011e2c7874f0616070449481bf139a06ec563818d00d218d42fd83b9036206f402384cf05c20b2c38d8619070e22ac456837b0f3a04641b282f3166e0b6c461855d18661a9c29f85b9078d0d1e18581c1125201a4324864d189a30ec036858d068e1f240b84347838224a4267829100d218d42f685ff0ef2167c1bd838b08c217f404d84950862196425d8c4086170634034839907360d2c0b18347069e2e0c5f98c510c92313424281c11252133c0df89cd00d218d42fd80d509f21e742a088ab05c2195c30c830a890b2e0c5f981c1125206fc4e683b9077a00a40198035166e30cc0e88d1a85ab0a4426782d4872b06f40e088f314ba06340348289052228cc32483908367133c0d98386872306ec0de8a7702722bc2181c1bb037a06342f683ab03221a9c2fd83b904f2258403481c1037e1a1c316862b00ae0e441818033007224c21c8c1bb037a28a409c8a9286cb00cc17c80d502c60462181ccfb19ee1cbc67842e1831a0b8462742f5831a06ec0de88a685c306ec0de88bc85b706340dd81bd180a2acc09d8a4a8453017422542078e1a063e2f683ab0c26183c13f418d837606f40ad82068313149c277416f8c060b2a0a1c3bd075613d208dc5ff077a0eac33388970651043e14885fc81af0a442678660819f15043a440b580ba11d42254069831a02d40dd81bd02b6375c2fa83b3031e01a405a81bb037a056c6d58dc70382373c388892b064636c2034c0b5037606f40ad8dab0236371c0e081bf00d2033c6df810f0006017403080d71a0a34ec668823908ba027404f80511b6e08ac1fc80cb0fee21546dd410f889e112a06bc05d00c234140618d3a819f113c6e38dab038206f41d983bd0862114c4d88db7012a0084118824f012201641ee8d3b013a08ac3fb87fd26564c740678db126ae016469d802101ae10443698dba81af035c34c8dd2819f07040df804f03ea033a06bc0591a7617ec2ff8cd1085a1ea46b9852d12ed01a60dd81bd02b602d46e38dab023607040df8069046208dc11c8da31a0a007c047805900ba34ec6df809d013e076421b81f5109e215c98e80cf19a226440878d73023e36c434c82e11ba5033e48a898e80d302d40dd81bd02b636ac08d81c10bfe17d416d80691b7e121444181891a7501a616d81bb037a056c05a8dc71b56046c0e083b3077a01a4129806701060d346db80d719a200340a185ad072210c404d80cf132a36ec49a88350ff213ec11486450c860c0c1c582bb10e9050e05a81bb037a056c06b8cd11b8e07041de83b300d2094c1a68db705b6020c0338dab023617ec2ff81431a7626546dd897f084e24d4533883509f61914321858f10fe0d046194143801a0d9206bc1bb037a056c05a8dc7077a0ecc034825305b6020c033808b049e36ac08d83ab005224546d380d71a7609d404e871f0fea4f3c32286430522133c06a814314822ecc1a1858f115d050e0dd81bd02b602d46e38dab077a0ecc0348253049e24546d382db0116020c06b8d3b0e3e1fd49e786450052019c08d814302dd035e0de81c1069a17ec2ff81bf132a035c0278217084905be6d38dab037a0ef41d58d3b04ea02749d58a3b0fea160c9e786450c860d3c14884cf02de21f406a4069837606f40ad80b51b56046c1ca8d0509560bd41168a2d0ffa01a49ce44ab9b560e5468281bd146601a425580cf0f7d12ae0de8a3300d20e446d54395838206ec0de8067069a01740478007002a0c3425683919a760d9604e87be861b36dc2fd85ff12fe109c2f142f5823616b41b58431037606f40ad80b51b8e36ac17a8d3b03361f4429e8303277a033e03081c10376033a181c5810dee158a17ac0b5037606f40ad8dab0236371c04e822b0fea4f3c32281438dee06ec0de815b0286375a16dc0b5037606f40ad8dab02360ecc1de82db04a628c45c78b7f0b0616b41b5834106060c3437682f4861b0ecc2fa818f1bae1bdc5c943039106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52e0dd81c111f617ec0d885ff077a052c56483290282196438b866b15860eec2048aa510be0d8c1a480a10946145401483e3085a2afa0a5c6350bda0ee40d883bd0756133c06b84090cb20d2413f80290c26088209cc1bb031a011c2d980c900d218d42f683ab0ba6156c2d485a715862b1409c81411592052c0b2c6cb04fd052e0dd81c111f60bf42a085fb0bfe1964140810f115622b436d8349053a2afa0a0c5ff077a19a419441398376174c31a86190272195c3138ac8827318642d982fd0a8217b41d588a506721a0c357812b8c0609fa064c18d008e032409e81bb0276052c56540c9808e06340a580c8823700443c140c9837606f44aa813f1435011e0c685fb077207040de804714ba23cc095828d052228a41c880c902ce0b82064c069008e04ac0c681bd14ba07044798291072203241468a29050629041cf81bb142e06fc4a483b90756150408d812d020a041c0848a4f14ea07ac36882ea8237011c095839505ea06f40e088f3051228cc034818d14ba0a441c8864b14da162c264839b074206ec50b863503621ebc4b1825d0782187c2db811b14e103360c1818b0fbe04b2064c1bd038223cc1468a29050629041448a33037e25241dc85ff077a00a401a80cd0192299c317822304420ca4125827319f904ae0de8047028204e404d81bb142e0704479809d1482027c538812b02930ef41d5867504f504e60a083b30bea04e4376815e827306fc0de8047129207044798139006628a401a8a67005217ec1dc85ff077a18a417741398bf60ee40a48171037a070402388f3027206ec50b81bf12920ee41d5894b020a041c1738a4e829306f40e0804711e604e40698797283629740dd8a1706d606fc4a4818d0d5e0524170894b020e04240c38a4f14ea1a0436786a682930504360812a828304e40de804714ba06340dd8a1706d6070447982f50282173c2c58587112229cc0b281490d4e1c1c0b7819d01a61e5c0c8941b105506760df81bd1292070447980350056299c3b083d51ced06460de804714ba0bd41a1874f0376285c1b581bf129217ec1dc81b10f3a0e8c17e817184260b820b7c1490e0e06ec0de818d028205940238a17038223cc2f685ff0136060c04f8d9f14e205bc3bd84bc82df011c0de81bb142e0704479809f14e20274520818d02921a9c0a081650272297403486350cb219b412b8803072105260de81bb008e285c0e088f30bda0eac0b78a710292027452086750ce6081c0c94149808e06f40b78a7105ea05042c38a73037606342c588910b9e29741a1874f0272285c1b581bf1292070447981b10e76293c2ae82e105fa0ed41d187790bee034c0ce8029006a04245338a7507de05220b7c1bd008e0bd40a0858714e606ec0c6858b1122173c52e83430e9e04e450b836b037e25240e088f30362027c39d8a4f0aba0b8417e83b50ef2168406980d1005200d40338a6706a6052421883e3093d059617a81bd008e29740c683270e2638e20a0c1bd008e297417a83430e9e04e40dd8a1706d606fc4a481c111e606340d881410de61a9c08d8a71013e16dc39d80cf149e1574170411b8dda17b41d581bb037a063417a804714ba1bcc35381910d5e064c32c85fb0772046c0b789c2828306f40238a5d06861d3c0dd8a1706d606fc4a4818d00d218d42fd83b90362187c46388d32836046417982fd149e0b842ae86a70b720d7a09cc1bd008e29740dd8a1706d606fc4a481c111e6063403486350bf606c42ef85d70992133c2628891072229c4325864705ea054408d861f11a6046417c82f305fa28a452782e10c5a0c1208dc18d0bda06ec0de83ab0dda1bcc063c6a70cd2064a023c18d00d218d40dd804712c204e408d8141018e0e4c18f82bd05c215040b282f51382097c4668963025e0634023813903760704480896102360504063839300d218d418f816513820bd412f88d10db62b64467837b06d22aac1b38abb005200cc54982950c3218bc1c3839082cb063402389610272046c0a080c7057a0b842a081bb037a0db4353836915560d9c55d831d038224041a080690c6a17b40d885ff02ca0e442678171110a193456f806d0b1a090c455879d10ba220406884610926026c2188ae50cea12ea121c1c10376240426783bd0756195c087861d0cb22a4c0f5827682e3133c035823f1012090c3ce88a301aa195c01480330c320a5454941658376070448081bd0c8e192456f809500da344a0a0c1c1037606340238139120201a40de87530e9e0e4457a86470c922b7c04a806d1979046e0e081bb031a011c09c890105220e44141811b1555031e0dd818d008e04e41a08961036206f41d985f5018e174429b85410a7e2bbc1708ad906321b1435381190d861bb40af89b6818f06ec0c68047027225840348635037a031c17982fd15760b842ae86a702560bd44e08707136e097c46888c7283605042d88aef0d921aa20a0c1c1037606340238139120206c444084cf0d020e44357830282570ecc2fa81258e1a057a063c1c103760634023813912020d044b080690c6a17ec0d881bd0bfe0ed408c8a9b07460dec469864111aa1b6c56c814105ee04ac0638135138216342c48891025e2bb4323802907aa0e44217861905a9031e0c68047027206ec5498ad9038224041a080690c6a17fc1de85cf02ca17f41c8862f0652) (ReplayFast.packedGroup 6 0x8f62e081a8843f06fc0de80f8843b098c4104207864e4c620f5c3ff07d506e602e84a708d211220dbc51d09d506ce2ba869c833b15c446b819391ea11320c8c4730c01063602e857111ae02d4239878e82f3113c1fc8760819f06dc0674171801a25420b7c1b905a9059e02d817882cb0cf41784041804a0102068c29101a1057e00789ac82a30c044b3414b88da16f20a4c0090dcd05062c7891c827b087c1db821c827301744d1412f847208aa096c061132904ae35c8624824b003420383d0821f0ffc42d40d1899e03443e1810e823314441f540e582ea1f9206bc59502bd033614982748193007c12581d8818f0a140d7406ba1024244246908880d317b41d586050255011e0dd81bd031a0334353804700d604fc09e80c700d216a450885a7142a17b41d5866f02c9031e1d985f50dda057c1cb4069831a011c035813d027e06ec0de8069019a1a9c1b38a0906d2281433885ed07561b3413f4069837606f40c680cd0d4e0324023806b027a06fc09f893d05fa15040e088eb0ea201a431a85fb0bda06c42ff83ab01ae22b40728885067e0a2406385d70b0215fc2be8a1d141e284c3238a1905aa17f430c861b0cb2283413f83d50c221092063c8d30c6a06ec0d881bd0812187c0638a1c81cb06f40e081bb11d606c407284090992133c507864b143103960dd81bd01c9035e064818d008e01ac09e81bb037e06f409f893d05fa0704475875100d206c408c888501ae03962c0857f143a193450740d7831a06f40dd804700d604fc0d880c90ea204f40e088eb037e24f417e8119110a0334353854100d218d42f683b9077a0eac0728a1d018e0f1c1bd864914320a4406b81b3029604d432c861914020cf413f8a0703a2184c10d4119867e0a2408c40e581920634023806b027a06ec0df81bd027e24f417e8541038223ac3a880690c6a06c41a1861f0232234414882891102286444284c90c96283a066c0c9031a011c035813d037606fc0de813f127a0bf42a081c111d61d44034863503621bf42d5836d019a28742c083430c3e23444698881023213242678289141e28643258884819b01ac1b680470b561bf4064818d027a06ec0df81bd027e24f417e81c111d61d4403486350bf606c42ff80cd0afe15f45078a130c8e193450c888505220cfc16a81190c32186c46f8a0d0cfe1a041ea865b0d6a109450883ef14290336034818d008e01ac09e813f018e0db42d586fd019206ec0df81bd127a15043a881b10776506c41640c7837a07040dd88eb0992133c5078647143101ae0e081bd008e0634035813b11de16cc066857f0afa2964063803301ca288a063c18d008e03342c088a100d604ec0de83b30bea057c0e088ef018e297c06485b3024a026c04e809f1476295c0a4870c81cb06f452a81c111de00d4072862914a504960e081bd11de133c14882fd0a82034c3cd8963025d03960e081bd11de17ec2ff8029006a4ffc52940cd838206f4023818d00d604ec47780c714be133c14885ad019216cc17e85410ea201a431a85fb077206c42ff83bd024a06cc2048a230c32186c15d8a53019a00a417740cd819a034a063c1c1037a011c0c6806b027623bc2d680c90b660bf42a0875100d218d42f681bb03620eac09c80c71446039420483c711020aec1b1859f11a2059c516828902822954323812d1142054437686f1026a1a9c1ba81930cd628ea0b3c139038206f447785b305fa150431a83b9077a19244508383148e07440978029006a088c3178a52828307040de88ef0bf617fc144806f01aa118c0148035078a294c317842e825b04e431a81bd0c96191c0a8861f11410396023818d00d604ec0de80c71446070447780c90b660bf43a880690376132426284cd14aa295c529864b0c5e28b40a082890d4e0de40b780e4818f01a40c68047027604e40e081bd11de16b406485b305fa15043a885ed037606c41d581250992131452a8a570c8e228409686ed0de2031a096c13b037a070447781b10b6616b409c81250992295432388a10c960544019828d0c6a039430f8185119a258c0964139837a16042bf88a10c8e2952092c033051a033420482bb01a503960e081bd11de18d40d885d709922954325864702a2228408c88d30c3d01ae064818d008e16cc17e854100d207040dd81bd11f6282c2c18139151600cc07281250992133c5608ac90c9622141a5806b047903960dd81391516070447d80c9008e063403485ed0756039426484cf0e2e2b0456481930c8e1c2a072c5b30376070447d8033037a282c2c182fd0a821d4431a85ed03620eac1a488ad081216a4561814b1592050433480e4829718741c341398376070447d818d00d206f42ff83bd0272250c1448283110a2a943258ac109920494313866b065104e602381bb037a282c2c181c111f603240c685b305fa15043a880690c6a06c409c86a70b56052c55f816702de049426484cf098a2b045648ac30c96191c14b888511422a941a5861f06ee1faa092c18d008e06ec0de86a702de16ac5058583019216cc2a0875100d218d40d883b30bea2204468825f024a22820b7c3b30bea1bb40af89b282cf06ec0e088fb036218643178166829700d42668349081104e602381bb037a282c2c181c111f603240c685b305fa15043a880690c6a06c409c814b0c32189c0b3c1b31591)) (q (ReplayFast.packedGroup 6 0xee41d580050b0a11040308047066e1c0c0a18069085e0b2c0c780cf0f861834308827e819f0ee41de822106e6033a1bac15906610dce1d580cd05fa350c6ad81ff19950bf60e081bb0ebd033e0e081bb037a06fc5a38975151a28945a58b49120a2c1c3a9829105fa163c1a784cf06ea033c0b785ad0b6e0dcc21e8b40900b380466a850d1a851d6e3038605084e1d6a1a8c76f06a1200e0e081bf00a1200613081e486a30ef41d9824d003207040df821f06a2013a3f5c047066622241984333808e0ecc1d583328fbf39643498e608fa3387434a8e388f9338f434c8e1c8f8f33546788ccf19a2196c66e47c392da33ac2008e7e8a1b126c200850c8f7b17fc2f684bd078a17ec21381c103763a146788d6308021d7e3af850d122e028c47e450d838206ec286476f81161dba139c5ed038206ec2ff80b7017209cc25a472b887208b42ab8315008d059e2fd85ed03760ecc2ff83ab008e059c19846e19ac6332c6a182630e561b82284c5091ac6350c3d9c263091a1d52284c48f02d61d541308e0c85e707040df82f28a0f141c28486008f5f0a6411047a987fe14ca3d3c45526991e6e24d86648f33166c3814797a096413c24690488f1b0c9c19190f08ec7150c2cd86008ea30e1409181a8828f051c0d646d1870a1b422b2c52b0f890a2e02e82d6850f004c11fc3ff01090646145856506f608fc1318286812f017404786010322025a0cdc37503351d3e0ff840310ed169613181e4807f16941b7803f07a204a427880fe8e9b005c098829a8e93002c0fd93a6867706ac19d473f86f6207239dc309023d1cbe285852c89c7138c19441938326112a396c4030109034624680d085f70bec1ef472188aa10e21bfc33306fe056217dc3e105f613b238ec46f07b91c6e9138269237d1c66130826924311c5e11a836a8e2b01740318f848e27018c87743a180220e8212fc54304bd05be3a9816e8197006c065438b80c60e2a387c26321391c1e01b80748dfb00640ed41979326065c1f446f788aa1e0a379c1f503cd1bc635c8fe08dcf00441d646db80223e7a36cc21701911b5e3f488128da74d8c1ce434986921c32368c30105c90e361c6827e8d9f08c432946cd829a4dea364c14d0e6d1b1e168937a8d8b083c0ec46c3801a4e72360c18302891ae60fa80c88d6b113c32941178496045a358c2d903fa201a2d0c6150c2216848e946a98d32185430886a78d2a482a34fc7e903cd1a3e0c186858d0a02ca343c01127391a169da81148a6b14d446f43bb80220eea341c26304561c040f2467f8d321a6c989467d8d3246ca33ad12b0d26449a339d2930d224a42336c6950d324bfa335d0710d2641b2334c699228d16be0c185ae8ccf0e0413f46618cc21a4434b92a68cc34aa434992a48cb70c8416793228caf4a84320c691253d18ee131829d073a08c498e887303b118e694486378d224a1a318d28b0d264a1a316c26302ab0b3c0aa4491892a1242315c3210c434e7c98c461f8d2a447230dc695259917f6229934c8b2b07f42ca45f986424e7c9d54493892643c22fbd38f014d17ce348921c8ac7060c24a85628bcf1a5489c45cf801a173a2f1d15b0d2a458a2efc6992081177634c90f88baf174c2ead1db0d32482a2e9c6950ba31a448ee45cf880e1d822dfc69120dd16f634a903e8b6b1a4c93f45b38d2a41422d8d17b0b571a548cf45a9a3a61a548fa45a78d2a459a2d1c1830642211a248c2670921130e261875c8b431a648fb459f84ce08ba2cec5f910d116560a68812896712cc25486008b1b10e42f981448b170984410458382c203f22c0c1bf076606f41dc896e86d74e741b542bd857a0f4a2b1c2691096264a2b0c32126311576167937a8ab70c9491d4559846e0d1a2a0c1ff03c914f624793668a6f07f43cc452d891e4d4a072c67b01c914569a5827c89f31a5492544f58d2a4692264c6952481131600980111f4112b634a913e89570044251c3ff0ec1127e34a9114893b1a5485944938d2a43da242c6951f4d11ce11c822c8727060c1c944698bce01da231c00f046a4cda230c235273a10a699b87fd055208b2204c6951f990f5639f870c878f07f40af43c183fa261441043bb88ba1e0a1bcd39d06420de21dacf99002245a2147c04f051e01521d1c6951fd50e8622e827c873f1a54914439ba7b20fa21ccc69523c90e5e24d826909210e5634d91568727144408a43918936099c0c18846871715dc226433988020ce21c1c44f0ec10de63fe822c86ef0ffc421883907d222a4087436b8ffa1c7a1b2c49b0855096e133849b04b50d8e70f80a686bf08dc38f4359891210aa1a9d22d22660c84938434b859e20521a4c72d0cc90d1e190822c8673188449a431f8d363c7a18ec69324e10c6634991888617464c34a9178860b3cec181c6951ea10be634d8f6a85ef1a4c7a542f5880e080c20742f380a2013c178c3f903ea103a177c69b20850b86842869520c50b6e81f869520690b5620083e8857b214c41a40e58cc60394410429d84c61efa14bc72102490a561ff87d9269212e49ae810f0c76188a149c1fd03f63bea146c17301f50a06161835b01f5097e00e85490a8a03ec03c8050811f06f40e0808e84af0d6c1ac825707620d6c1ac80e3011d05f607083e8812f05f404b4257812e1374047419188d20642121c40107d5) (q (ReplayFast.packedGroup 6 0xb4018802b016e08c4305808880630ee40dd83ab037e047c090852b05c900ae10280b7046217b42ff83ab0056361c6bd8d851afe1a646cd802d019a12dc69b8261091e00d2016c0b70bda07040dd85ff077a0eac30584b504ee02f2015c3b907560b8c0168083016e081400182310bf607042ff81bf043e0744027802b085a391466e8e4d080607fc4bc891e805b0814001821f07720eac1718223040a02dc118802d0c06391470e85ed038206ec2ff83bd075612d413b8e55017a098c2d68034805b081404181d1046200ae1678003037e0704027802d00561a54679402da73a1a6434a87fd1c723b44305937d1d8900ae0e081bf005a240c0158970805b07040df8031005a238a19bcea10d223a72199c7c31cd6100c6704329877207041de81bf03ea08844c6804a806b000c0e081bb037e08ac4cd891915521fdc99583e907da0fe401a810900a2333a175c71f04f34c7c39b40898bda17fc25a8e051bee022470642558d323852127c1570115088e72486951d3908169c38082813b06ec0de8a3f013a2842044c205077a0eac13b81c1037a16b40448d4319fa098c51f806d123102261de83ab04ee07040de81bf011208ac51f899b12321fdc036932b263a343c69081e511d20fe41f44219803e0012102c5091aa605ac74240b7816e18443068e550d323b2205bc205077a0eac32c8277038206ec3bd822302ae02dc10c42238ef60eac32c86110c0e08141de8277046207040dd83b3037e000c111805f017a0cc424483f1008e01442ab87d10cb21f1c1278e150d223842127c26304561fdc3fe931d26ae169421d81ff1d21088e6a38d431a9634dc13182cf0e6908666a38d431a9634ec32d8d36840b18442ff8659077a1dec1028607065108161d585ed0cb209fc04485ff013612ec1de82770bf60ee40dd81bf05d608144cd8aa917b22e940838d9b0d6e084c5ea408987720ecc1de83ab0841020e11885ed077207040dd81bd076617fc1de83ab037e093c126808300d200843b6809100b601640a1808901ce0864111841107e6184430683f102420ca413f8333066e10842fd83b904f208142098bd316122f5430e8cea840b0ee41d582eb038206ec24a82051d4209545d643379c6a37bc6788ea91c1a002c1c74223877a0ee40738219028617ec2f685ff085a12dc30286030666088c74c8e3519e23a14706848f04c2104a111c3330bda17fc25b833704460ee40dd83ab037e0dcc172811e8843099c13493f8882707040df899b123200cc58443738bf617b41dc83ab0a5e0bac1a88d970d22366a1a8c18303a5088e6e986911b9d074e0dd895b156d039e2fd85ff0c2a074a044c1c1037a0084048805900b6050c3b683f90bf617b41dc81bb0bfe0ef40df84130842013c25b821b0c26183c0f78279023e02247178e911b86356c7548d8b04ce16b407340898c1e184c2f685ff096e06ec0448e991ac63a147648d931b963b1424786d503062ba2044c8e50c2617b42ff84b7028602241118337893616b473d42238c26088c1f48e271d123a2c13386d517a9088e41f87f904461d1c7154223907e21443fc86130876155c0238315045a1f22044c5ed0bfe12dc6ab8d531ad634dc6b385ad0daa144464a40698422020c1de83b3049a019c12782310bf60ee40e081bd0bfe06fc2bb809100b201a41118051009e02242124223828618d42fd85ed077207042ff83bd044610bc19b87c3096e0bf469f8ccb1aae356c6a987db040624140688b40866f050c2f685ff0c2a184430684bb06660bf419b840706a10cde75886911d590cce6a386e11a7d01a61de83b3049a020c0e081bd0aee024402c824f00b6022c0a1821104620ee42c7860306661824034855704320cdc382864f062a19e430385fb0bda17fc25b84270af21ef440285ad0876213c42b81ab0ee6198c13483728b5b123424a8d528b1f07040df80510c52013a2bcce7b1aae17b42ff84b70bf6109c674840102860bf22bbc3bd076600741264417901608aa199c3bd0766093c1dc83330c1201a410c8703066f192419b43c1a6721b8a1c7c26107810d46679869119ed084672186951ce5022e2f685f50af20cca041c0b9077a0ecc127824d08fe020c045844f0bf607042ff81bf06a233841c78051009e084430a8424871f39a41dc81c1077a06fc028804f07f2086c20b8e65106220bc6a7848913310d4605c83bd0766093c126847f1bc2002c05c8231089e0ecc1de824f049a11fc7348e23075a4e7442b87fd0e55074e304842c831f126c1f640cf8d2a337205cc3c5037606f41d985ff0bea0eac3b78483017210f421f87ea818b011c1d983ab066102e60e081bb031e000c05c83bd07661dbc12681d306a2094c32585ff078a17ec0628143066e1854309842f0f860bf46b386911ad503160e081bb031e000c05c83ab019a0ecc1de876f04a617d42ff83c5090609340e983510c96193431a85fb0772031419b842f0596033c3e18611130e101c75886971d690cde2fd83b90bfe1d6a062c3b30bea17fc1e2876f09060ef4129818f000611342bb83ab0c9a07040dd80b9066e03121b9c22d1a8d0cde1d580cd06a20ecc1de876f04a6192c32686350bea17fc1e284830bf60ee4034842f0596033c3e1860d0c220e3a0c7c3510bea17fc1e2876f09060ef41d982530c96193431a85fb0bda) (ReplayFast.packedGroup 6 0x11e2b88047016e112a015c1d300560ecc1d58159075a215c0c28dbf03a210e20c2c159015604d63c287f080db1e1407d402b805616040de81bf004603ea015c02b03a61b9c41c84f1077601b409a84b102b3115411141358f0611546f38e95004605640ec406d80561b9c41c806d0dee379c748802307a20a5c0ec83f919d22454034406d8056009c34387dd0dce20e40d884b107a2115422c845b1c56330474e8e91046a118c0af840500da0adc15a8201030e061409a41d3838206f401580950197032c68b41d18aae0cc402341598c4e194a036c1c1037606f454e8a0300da23e20abc40101090526118878a8287099c086d39f045d032e34a8d2c81571f7c34a869b1da90246190839081171ff44498981045900b600a808b005901be0dd81bd00dd022e05c808e80df15cc0318158806b0c841134027804e00d2034c3b903820ef40df899d044100d66bf86951b2d00ce485803c805b07040de80150121009e0378069004e059c68b402780d2011c1d983ab004e0cc40dd81bd0155009e0378d4b0066022c0868027005601a4023831500de17b40e085ff1c3a377466e8235018608b448887fd0fea172c3ec81490dc610cc0168e4d0c0612ea019c08b006a0434015806f0bda07040dd85ff037e047c00d80cb0242013c25b850b0ece352c72280330ddd022e086806f1c9100d62fa85ff021a019c2418027005601a4023806f038206ec0de83b3075638741988e491c8637746a5815904e2115411a800305e63372013c10d005601a4023806f0bf607040dd81bd076617fc2fa83ab004e00d448a83311c92059c66e8e431a2e056402f848308aa000c6a586c5018610bc7268407125900d60e081bf006a00640278217011500d60348047037606f41d983ab06ea000c0a14027821a00ac01381d9006a083c20a8143821a01a4023806f0bda07041d985ff077a0eac70e83311c92059c6fd887119ba05dc68b84b71c8a352c13a848f04c2030c48c4035821a00ac01381d900d2011c03781bb07660eac0df811f066239340bb87671a96022c48a8cdd006a1dec722408b80de0ee41de8dfb10e208840458e44821b01a402381bb037a0ecc1d58331016e0562085c0c3046a241a084c2792755033600981cc80d3155c03781bb037e01a42b98e49019a352c090850b00de1dec2968e4481cf07040de808f0ede0242034c3b307560cc40378db11c3a155c3bd8e4500d2039c015809f1c92345c0dd81bd0bfe17d47218483002211544438439046a08e44268ddd1ca24d2413e86531c9a189c083c02303b1039e03785711cc201bc0dd81bf024214ac34b8e5c80d301bc0348ddd01ce00ac3b7805d133d039e00f806f0ef639142ab81bb037e023c02e8059024239243978d4a80d3019c037877b1c8a17ec2ff80e719ba01a40108e43084e25f2034c00b0386155c0838e4308020e0c0e081bd012a024402e8068820f07040de834d00563924047853d00b2352a073c1bb037a06fc00a812109ce03ea066c05f02ad02de1d983ab00c60cc204fc1bd037e141432a409d88da0f72045c1c1037606fc00c811f0242013c162850b042e0ca2044c00b03f64cea041c48d105d012e0fa83f9009501be34a869900de3b42038c50b0d7d01be0dd81bf0a560482019c1c1037600cc037808300e223e40518906810707040dd81bd11da028c475406f837606f4037809f00da280a019c02d00da0272016c1c1037a243c03888f0805700ac309802d0066022c02f824e806700ac0168083122a070c2f681c103760ecc2ff83bd075606fc05b805f00b2185419882530c1e12d413f860901ce1c1405e864d03e207b43f9811f11ca0224066891b1a02360c01984551b0d03360dd81bf019a26d44ab810d13a903360668c0f02122ad2066c10b020e2b5a05bc02b005a18541394033838206fc59f89cf006624b2055c05f02b1022619987c31cc900b6041802b122a17ec2f681bb076617fc1d581bf005a02243bd8157096e001408f8331000e009c0238427066e155c304860f03e202ac19980b705fa352a055cd53134a3a12044c02b0c2a050c041802b122a182404480ab1c8902262fd85ff085a17b429783ab07720b9c0448d371996352c6b58d5b05a614442018c0e811302242478ce9006a3a42044c5ed0bfe12dc2fd852f01120eac1dc82e7006a39346c584991d6102261d583b905ce3374667849919ed00b6041802b122a070c1dc83b3077a0eac01681430c12022448d8d370fda185401a8d84811300ac0418143011217b42ff877b096e02ac2fd89150bfe18243bd842d00061ab405bc5fb0bfe10b419982fd0d3235aa055c6951d11022672e86911cb100d62fd85ed0bfe0f8c20184b7085a0bf2016c083005624542fd85ed077217fc1d5810505ce00b47248cdd1a96397430486151c9a12dc2978e45085a100c247851118d500b6041802b122a00b434c802b0c2a3a2a018d3570e7100b608285fb0bda07040dd85ff07c612dc297802d0062123c75082d30a2202aa018c5fb020a17b41f1852f038206fc0e98351093233dc6e9805b1a62030c4738107124100b62fd81050bda0f8c2978003038206fc6658d6b05a614444de892300662c940e8821e805700c40158dfb04aa00c40158d771bf638146fb80b71c0208140168d43091e00d402d81671b4e155c19085ae806b)))) (q (q (ReplayFast.packedGroup 6 0x119404f406d894a01b225dc06102cd12de29084b58a02027a259c6951e69128e1e183ea893304c408f4491859e0c849974483801a184c22c827a88b71a447a344598d321a547b442c39dda1a64772425784ae0b0a225c3212735112648484ee88831a54775414f8936065a071c14f01c6137432941d583aa249a093c1810a16049a19ec4010ec1059619e82a502ca145c195435d812e05641ae81dc887b1e8431e43b180ba059a13ac3a5076209d221cc45d04721912217c4ed09d6159c28d809e836f13fc0db442d8e8e109e24d87fe8843117449a4415892a115421b441385fe0b941d282c2807b00f40f2417d880605f4371441184c207fc534440f8a5624ba203c2c50de5101689a805d1f190fce34c869522a90d6e00b8131025b015402784e1084903ee098801709da13ac07f80fb0a4a0d6c2cb82c3060e04b2140c28101fd092634c824887e31a6c34a92f287df1a6c34a931487a3155c9a643cb8f9646a21e1c50b0f9a0f421dec5570f610ee62298830876721041b783e911520f3a1d5c69b0d2a4b1a1c1c6990d2a40321bac50512f50dce28287f086a30d448738529259d0d46293852b21c105fe0bf80fa869b152407d403d814200f217dc54507de0bea19bc50109d90cce150862f09b50cbe00e933485730ae40bb43298b32136404f43118aaa0c441094205899e081218dc329063648cc11d8fc28653466c7cf823922d50c6e11b82351fe10c3e29184ee861b09a4131905e815722e44d480ab01390bf610184c30dc90bee269842c85e71234131939a85cf00340088ede85c7134c04f42cba30e1a448c242b78ba2476a15ac695240d09ee7a386911e9109e613b8f3b1e7a0ffc7a042779272100c203926283330c6c2dc83210646066429a868084e741bc138c6952141095634d926084a74874127c69524b9092634a90e8844707ec00586d2843f08d400787be835b1d440d64211a4d21154941420fa29608dc88a42058522034a100c0250a0a009a0f8c75703db060c9e541d3833e04820e8c1e9276e04520e0c131024106fe7ae86951e7d06f626881bb88320f72073c3dd08f2039a0d8c261108d009e01384ea833b4e4c0f2419583fe05c2013c02705f5064e0138506830f009c3b14185804e064a0bcc0270965059e013819c82b3009c124412d804e259207ec02712190106013804081cf009c39840cf804e1e7a065c0270ee10316013832e8173009c0ca40ab804e1e9204fc0270c01025e01383c2811f169c8b9406f861e1534165406d88ca01b4001844880db103423283dc80d300443d4404782ea1fe424d8267135608ac33c86ce80870c8c086402d88da22e400183dc805711b43274027813e011c037802d0c0e011c015804308ea08440368d250022009c047801707f2200a013c027012e011c016812d00da356c015804308ea34940c185fb038206ec2ff81bf085e33ac06188fd11c200e403488f680db02ac1fc80b910060844015844f0b9e011c0218475037a06fc663801100d902e6108802b089e173c023804308ea06f40df80070172331c3c184f1004603f466982af08c6336205cc0ab07f200b40e081bf00ae01a630a8068816f0dbc3d684b08157011c015804308ea084422780b70ec1025e0e081bf012e33440678211008e00ac02184751a0a00440bc4097842200b4015844f0b9e181c6e14043808e00ac10880b90bf617b42ff85f5008500b6023802b042202e42fd85ed0bfe17d40168043812e121a016c02b042202e405581070156011c0158475005a3484108844f03ea031467285cf1cfe181410780431d1503161088d210022009c48a8e0111923912055c02d1bca0844023802b08ea3484008844f038206fc05581f5019638043b081fb0189032e023802b08ea02ac0fa82111a4200442278e27046a032c67287ab0ec2132c38340cb8c12265a062c91319c902ae1088d210056113c0e081bf1c4e057c11a87dd081e1b0c1fc80cf19c9010e0138e010d0e0b6434f402d808e00ac23a802d042202e40e081bf015603141d688431072010c30280bd01960fe4067c01700a1032e01382110056113c42d81191be502f600c8414808700b4023802b08ea02ac0628605004e08441ce931d075a210c0e081bb011e18242008cd519ee1d5c16c8511008609643478489017a332a062c02b042202e40038013002200346858415198d02ae023802b08ea084405580b78022032a055c02b0422113c1d6883904fa08443b287bb0056113c3c184f1008e00ac01384ed0aae110421e857113323ad46ad86c1064e38ba016c2110056113c6dd802d1a0a02ac00884a31b8500b6023805d005902ae0558dbb008e08442fd85ff077a0eac05b800300c234ec301858f1b9609ec66884270a1902de02380ab089a262c023408f84220e0c015402d8056084405c8067005a0c3404740ab8056011c21e80c4812f007404b4047808e00ac10880b90bea17fc24181c1037a06fc00e80e7147a016407d84f10156009c74e8e391b9e359c679800d052e124475686031d8902ae10880470156003406740ab8bea17fc0158483042200740df81bd01f613c42278782808f00ac10885f50bfe120c22781c1037a06fc00a805107f2059c2ab80fb09e20f2c41a8851008e1a5421c8e48808f10e474e402b842200ac00881d3008e02aa015c0ab0056) (ReplayFast.packedGroup 6 0x1dac285855726a910a611b84288d671acc89d428f851e445a3f9c45310451fb6087883510a21fba39cc0af07d213c441f84ed10a21ce23f5c48d0ef91f7e99582d48efb10ac3be93668fb71a548974781891a4c6c3a8c77d0875180610187dd11161d4430042a58ad21e020b2c2a51b6636bc0b247a380163c2a23fc47f0f451f4611b87c28087098c0214675a05e19d478747cba2921a6c89047c99e1e1a6c784467593423e5210ec6750d361a548ab414d829a08723e3d1190d2644523e1c26326fa1fdc98e88208f7f0c542d647bd83fa0a9a3d8c48d050d0a9e9ce933b0fd20a9a3d5c26302d11ea6890869522891e9600886dc8eb7142c98d461f8c3e44e22e3d1150d2a4432209c2b3267502a6209910a80ab02a424c85e10b8e015237fd125223a443424693ad0b490ebe3b68f8885e707ec3ad41ab84c612340d586fb0dfe19941d7843a8357123413182f3035608ba3adc14d0b491b0e0fe8f8e8d671a6488e44138d3243f208dc45502350e1614f830187e644a2172d0fd0d2a442214fc6990d22449a147c6912229086e34c912481f3126c134819c81530584393829f0602086a03cc017038204c416b85e1070a013c20982e5015203e41db8079051d17062e081c08a67100405640fb8a0a03ea25cc4f10a65033612180e1019905a609281690a8112b6256911e857f17840e083850c2a0b9410ac2bf0429047698d848d0239107e1ff83b887bb107c1ee4445a1f61a4c87b41ff891a098c222419b90864e5441d84b903fe14ec35986248147028c0cd45cd8eb63ef226cc3ff09b101ae03585cd25c2123c96845cd893612549654597846a003c3eb41798a3205e2188c23506211126921826325dd08f611e84488ab71a4c90d44b784b20432253c1ad0241111620193ad0a8110be854932522d50d86217856b09d9035e22284a70d8500b626a84df005900ae01589a90ca60d8406b411180c204442cb40ab8042017405544b58a0211c404f85bb09dd129627e8470864b0c94908855b22210c962528325064e49fa252d11d064644f2192c325064248ea235c543096901b60368519094a12dc23884ec80db148428c846b00da11c422240b98172173223ec09f0a0211f23d0c237278d1da63c785770ed10f7620d809e85c711ac280853505c60f722e1c4bd0a69130e30685c283a30b640e8446b88d6130a360c32710f64f8c36045c38a4e15da2ddc5bb0b86111223bc4770836006c1ee479f813e032c29284ee87a3231429584f107a213ba3c5c7ef269e4c6a371c8570dc51e1e031857303091dc6008845d0ee1159e11c834688e315ac2b3446788e2119c04f435386a61e1c193832322351e1ea05910e8ef70b643474469802211a41e74771903604ba3b7c76f001e002478b476f9f3a002c7734547a41e418413091ce819b07ec066431184c64c849be420b8412082c04b40b78ffa155c05b421384260c442a3812283a3060c13081d08ecf3f3c3488fcc8ec73ea43488fa68eb31d64806475f9fc21d763488fde8eb71a447dd47598d2e403a3a9c6911fc11d4635086248bd73f7c3498fe2874f142c49741478d36403a02ac13102c2015414f80a904360e9c183814701f10e4e16887508233046416c85eb07251d4619081088e6b1a6480242a7854e079a166c49b059a167a398c2d106460422397c06302cd1cae28585570a591c7e13481ed0ab91c762ba81888e3706dc1ad470783021262382c455075a1e0c42b84f109da155c39046f98786090a37bc23504591bce3b283ad10a21b8e41c87e28aab008423c83da8a9315242aa46e1859e1b22369c2610da51b5624a826727351b3e34a91b08d8b1a4493e46c3895e027a35bc759014916fe2df906c8d5b002c0078ee48d3f099c2d146878d324532340c6951ec9199e34a92d68cc71a5434c92dc8cab0c843604537846a14da325c695256919160078f728c5f1a5483d46298d2a4ab2313c6950d324b121f5c2cf07d5187618a89328b4f18742d390468c3b1c6c130826723c5159e2b3809e8c03080c00581cc867b003419e41d5892a075226dc01d09b50fbe34c83ee85cf004c17345cd80421c72194c54b06510e362e6838c852f003414b45ff849603241998652855b0c8415643eb85a6479a01cd32b00720faa089d1330d2644ba01cd31d27ea044c01c81e68bf7126c24792e68beb1a647de45ed864204322e8c11f0a5d0d362a1834c8b731a5477f45a78b4e41e22d7c69520b916b616781088b4f098c82a4597a092098c82b459384c640c2271d09d0d22427a151c2a309c51366247808486cf08d426c416586ce05922c7c69121a10df6130826723f909d61be82750661160634a92c08af33c0434c8ef28aef171433345558b2616ec04f443d8b0e10f22a6c01702ed14f613481f08a6b15c422245179fea1a547ea450d892a1e1c493419388da052e45c814b03250cee2cf826706761fda0c9c7a31052134c0c94509846202f2274c0cb09d1086602e82188a0f1004246808489cf42f434a90b889c30ffc3ae44db82e628f226cc5a5263e4df2268c2d103cd027624d881304d21f940ba8662808f126c001809d08da0fe4023894e83571fdc0d586f90cc90586098805082031e249a4807707a60584080405180060142254c1fb03fa3cc221ad3510869039e01080e6881b12a420683f68987)) (q (ReplayFast.packedGroup 6 0xd40c481bd02ce0746031871500220e0487941bd831200d40b38063203e059c03180350e2609842b884ef21e20554852852b0bb906260c481d1037a15c401a84ef07020c842f2839302121724167852b1efe00448564189831215c411381d1037a062434c8571006a13bc1d29037232a098429581552159074601a81d107020ed20e8c381031200d41d2916883130e040de8571006a07dc1b885e503a20e4c0c485c886e306f40fb80350d324e743fe85610b8507de01a83b503ed0d66167868e83ef00d40fb916a837b0e040de422789de089c27641bd806a45e401a81bd00223e6a0dec1bd006a0e948bc41d18db6462a0dec1bd06b215c4992803509de06242859035215607448c34359806a45ea0fbc571006a13bc0c49033085e142c3bd9174837b00d48b3416580121cb201ac4bb07621cbc01a406d8d2a40b201ac03503ee0d640368381204901b62b8843104c205947c584ef09da059c232850b00da150c00184050a6a12d424481bd0d8606721acc035093e0dc2113c50b08ca0d6429a41f78e5e089c01a81f70752004c2f38633204e3db43068235053a40aa319c7171f1a3df430682cf0d9a3e422f3c571223a06241c241f78752089c009803506e2429c0fb848120410dc601a910c844f0ea4397803506e2089c2f34371806a4474113c571264907e649785350a3a1494233416f86d6126c11b826306d606c41d686d3073a1654366823306e2227c0fc938f135605bc05241f7a22218348894165801e4e743fe87e9046a1bb413086d30e6e089c0fb816508c5120616786cc83630984240412789360b3409381b08c2f126c134817b073617c616287068bcb40dc0088f6e8b9346540088fa88b87170c30686112365170e8d0860b233916b620083b28b33142c0c081c08a3f4104348903e86ef0eb41bb4035876200d228dc595218d00d625d803487d71a647e7410b873e483a01ac3eb021600d41c0907720aa3dcc28cc3c7001e4ce201ac10b07d60e0401a451781fa3b9201ac517006a3f4c1c983210ae23fb408484ef059e14ac7c14517a41e0c6c257c7bd244900d6130800f05ca08d49ce92670ffa00d21c0c5710ed5042e1f5810b06af08040d1421382c20b5a0d1c62f20c1042e085835704261814130822303463b941c98eec86af0fac1ab821302150d5e1d18fd282170fac085851703460d5c77184930c063f2a1abc1a30c0a180c007939d0fd20e041ab41a383461d14232c4650b3211b425745178636180c91384dd89360e9c21544c38d3248aa257c571125e11ac2e2878e890f180c7a2444d8486147c299403d802607ec16a840100790fd6288877a8203040499b412b875a0e74446812a87d7042c1d4c013074b24bc459850b09e210ac3c18489089e14d21c7c6cd0e6e4922080c2af02010e061c0849301120acc90c43819e663cdc3638f2886af3cd482e849324ad0d56009800f1fcd0cc684a869920cd0ca60fe87a086030c842d642e18566022213fd27b25ba48dc1c9908484eb181430192d884a30b5c7aa424da4ea418c908822983fa1b4a088c6050c060442109c00f0e2d042e08581a9835214d41fa892e83531834497838f0a421464233418da10e1a6483141718f221c32088d27925b2420c1c9923482170ec4088818d0ae212ec49781671166000c2a1830101ae22c4085846d0cd20b8a06bc5710a6a035c3378798821712ec088818d0602182c49788b30a8604dc0ef8571035214bc2788167000622c419484670f3e015412885170f1e13741708671021648e49109231246e12a40b88f2c82170984172810b1ea906a62f285e90b7612bc3a08487030f1c34381864704ea19da088c18d03be19640888616827718a493141118cb215c409b84bb125e059c459830f0d9614ac28d811101d606a4386870306aa0d5c198818702760ea4233824d0a6a1354329418d8ae218143018213031a017405a8229089a172413f83a507024f9a109c60304260ede33392788427080425d82128533003c11a829c84271814109921120ae0c6c261923884270b8449788b30a8613c430186050ae20fac29282130be222c42e14213925e149445985430c0618142b8879f0ed21a24233864f0ca614d43928231049a0a6426982eb076e18cc162821287d7077c29785bb0b8a113c3868315263204243fe836f0962498c1f590d68cd31d043c7430186024b4209dc2510275130e16886cc892707ec39e86d6871f22cc4978571031214841c743af83fa232218dc013001e3f0209dc31b14562dcc09d8a96871f1da42cd870b09861c0a180d0831fe648d4172c00f046a0e3a147d1030c1e450a10dc557264902a614f84ad092602a43d4821b051e0e1430982e4851f0f8c0fe828f070a182c180911b224a1bfc3e8836707f20ebc89143018d2a0804897428f8402443a10dc669070902a60098301051e1acc05486130c16202c88340a9802602a4307821b1017123411f4807891a1ce2359c28f06020ffc1f1801303fa0e1430582a70dfd0a3e14786698c22187a147c301051e19a405486150d6519a6334860d0d6519a610d801302990c060099121060244dc34c91470c161fac8a14301a2421844334429f853e1814180480588aa08d43d9421b8436454a401c4010e711e8e00987a281971414275876b0a46146c2b480cb07ba15523ffc50509d6) (q (ReplayFast.packedGroup 6 0x104c3f5827502dd01560448412804b012c01e8137006a01c400980dd024a00942dc8ef2804b0a940db879f0bd204dc0ef8025024e01543c8838909a6106c82a90790b4e4184190848d1761049677c80fb20e9037610080dc80e3012c01e8137006a0a0414982a5036e1e7c2f481df273a1fac3f48071024a182c77e40718262049c03884a6852700d401e804b050242243de906485030a940db879f052604dc14040dd81ba3bd2140c0dd05010a4e2f481371df241940988423094e1c9c9ce852b03ea1fa4268908c85031fac3018efc84eb182c0de41a389fa1e7a092cf011de60a4c26840cf8f9e07aa044c7eb0c0a180c271404b807a033c0fd800b0112012c0d1939d024a1fa413a828106ea05ba140d061069641da13ad013202a134413a4125801605bc29384eb09e2049213ac3752039068e294820109d613c40d18125801607ec1d68839024a0a9c833418d806a00f42094111801608a2044d06301120acc84240cf807a033c009800f031a3bdc77a81111db50636009803d026e0634327860d0cde405483c90550cb641820c6c00f002641cc7ba80cb0319033e01e80cf1dee18442bc40cf807a04dc02580cf0c9e09d213fd01921120ebc83240cf854a04dc831908103fa232480b8131036e1e7c2f484a70a56033a13ac61102df05bc19881fd11921a5480d416fa0de419c3589012809700f402540cf8d32421a025c60720c61a643029086807b00d4025803d0016033c0df868f009605bc01e40cf807a002c025816f00823d6434a8f3c8083141402080cf08f21104356416f8016004c18241118a0a010423c80ce80af4e2c16a403d8096044402b839d263a12fc1d68843006a080413a81fb007a1344338816f0c164ada13ac0350ce2179a02bc1110096015c114839d263a17e413a84a909a2184479b4275873a4c747aa81fd0b2a13447ab860b1eb5015e088804b00ae181c1ce931d03f61344249827480af181c1ce931d0c063d5c30286c700ad0446025803502220e7498e84bf075a210c100827f007a19c4932427f8ce23cfa114c1fb054d07c690e933d217d03e640980f90fd2142c9ab84ef0aae249a0b7cf4d09264aca043c69124d9015e7ad849325b1012e09b80350096015c00b82a5010e004c0f8827f091e0a0434c816f0a0a1dac27585570ada142c21a83dd05d905be0b780ff04510a0615281df036e009402a879f024e06041fc841b0b4e0e6a13fc0350096015c04381f1002609fc34c8201050203fc314860d0c224b0a140d0d70c22437a13fc2a5026e077c3278131036e1e7c09385e90836129c29592af072648820f8c013026e080406e869903e203fc0098229844e182c2c042278d2a4b120f8c20102df1a5486e408780ae19c40434127802e127a043c04b00ae021c2fc81370d32049c0b7860d073a4c740f882cf06960e3a0f8c51b218905be1ce931d0bf248c41a590c0824f0a943278131036e1e7c2f484a70a5648e207fc4950e3d021e33886050d2a181c13f4057809600d400b82a502de004c00781f107c6049c282876b09d615b407d85dd07ba032c1ed85550a5e15241a6828101fe021c1838056824f049c91141f182de004c0258137006a07c432784c906420e4c08482cf0c22439a0f8c0fd255505be0258137006a07c41a8816f04520154305822680ab0a9400b81df036e0b5c01280550f3e251c26984df0bd20e2433b4351826e00d406e8396844f089c130839302aa439a113d0c307ea490a0f8c2270166143c09b80dd03e2142c1ac90c307260d421cbc4c90d2a1b848724227873a4c741da8611044e183411441c7806a071a0f8c4ef0c0e155c917865521c1071e303861a8097199c01a804b0026003c1cb848f03e21acc13081c70aae13bc3b5850b24ce07f40ce46b3a41e3efc0658689a43a151e348921a83e304dc0ef820101ba151c86481f10c0a49ba1cbc0fd24c9012e01a86670096123c09f8397242a1a24907868f8a0a1dac39584ea8d13123c1434397891e04fc09b80dd217e0e5c3019218809700d4333842f026e037486583970c064a12012c1df0382012c012852507b9012e00b83e303be070416b84990e36142c02a82c5009501c61fc80708ce3123c3be46678222004c09b80350cce193c303866f03be151c864926724ca20843f4807d10321254306926a8cdf14143a546678222003c00992631faa032c319424da55e1a4495641118222093401a842f073a4c743338261027e208424a86698c1a4a3a333d2150b2a183490c442f873a4c74217464fa64a14a409886470ada06b2323c52903810936088824c8c671b1493d41b1892a04fa088c0350c66181c3b287f9073a4e3c1d6885724220984117850d022104fe13081b1021a04fc9b340dd854a0b5c0db80650f3e108c06e81608c67181c93941c7891e09840e345c384c2112a093c5c30642042416282cf21b2049c30592b2838f105c21d81c7109e4c7440044418016003c22045e78d2a3d722eecfd70d2a3fe22e1d26507264ada2c5d2b70d224ad2012c025093f015416b41bda12241ac0de909c845348fc11492e082df05bc2ca923c885f4a042c5921288274194202c69521150ed696581fd0da648ba1d4c69525e10dc634c9242844f165494086c725c907de942869925dd06f60fe841283131a4491541018202000201ac3b10976) (ReplayFast.packedGroup 6 0x2a4093c57503ee1fc2033c235006a012c940802500ce0804933406780ce0f8c0ef83c508aa260c7a081d305e2049a13ac3dd07bd04d609a827505da0bcc30690ce85e7009402580350a524c9430687c509d605bc2ab80a909e2068c935801324321e9c7ee805901650bb613a82b1a4f2182c31942af8b1e434a13ac02504ea0abc3e1823505610ae67ea89a11e790abe09a8025055e0ac61978fd50c221d7a157d0bf001e0a940db879f242214a4992861109d610342ab84f10f4e0a66043926e83474c942b48529081a068a13ac1350096009490a9275219a14a499284eb0aae0a647ec827526690a9e4d08f4e816f02dc800427589e2001c0009367269212241fb83f907ae02b49334135806a04d4939860d250904d613a8035004a04d40a69212826b004c007813484eb00d40259280844b4a4c305928e816707f49ce80b326ce1f743f4850f0912072c4108259044a4e8405f41d38262005c1ad87270bde15142a581d302fd07c67ec89a11e8106760fe8105273a1fa430881f0819b182c86940b78d223ffa025c0b7004a00d42ba87c50fe2142c278854d06e603340ce81f7009609d40fd800b089a2324153427586e61534181854d00261fac34a86031ecd012e2ba87f103ee181c2a6804b001607ec46482b083ef05dc07982b8833b00d401280b70f8a1fc4278854d06e60334303850b04ea07dc15781fb089a0674301926a855f3cec00982af090d07de0fb920e84eb49ec30286c4819b181c28582750c360334226864a819b181c30d8f4d1eba0acc0664275a4ca09d479f42b185c2438a0cec263091a0672153c2e121b9033628580cd0bcd09d6226927283ef113479440d98462136a05bc201016e002c0098305004a02dc009800f006a02a44d0831b01b23e0c7e9865b0c063fa205bc20103ee02dc01a80a9006a009413a87eb0c0618149608691258509d6911939d0fd209d44d08f4d03f6169430192b284eb4e743fe82a724c907de05b8035015209d40fb42af900e2014200832f1dc9036615281b701b21e7a13fc2a50f3d09d63f5807104fe09d40f0848684ff1fac01289a104fe1c140f086031fb909fe301860524321a6492c42758c063cca0fbc0b7006a02a40fb802481b30b5c06c842302c107de13a8071273a3cbc79f87fd0ac207da13ac9a1273a1ff413a827f03ed0a9e34a82b11ff107de301860503ed09fe1318561043e3f5a13ac275242508ae34892ee84531fbc041878b109e0fe4285931d04fd015e24680570b4900fe20081fb0e920794157803f0fd107869ce88110ffa17b4153834703c2071415640b78c0e02da0e3c6951e0d02de05b8603038e08a402541c79e7a48441799278816f181c05b41b38e0615dc38540b7827602dc30386950d32181496e40b78c0e180c01281c71342484493c8fd504c6115411a81b3016e08aa0e3c1c70c0e0bb20b1c16308790bb601a9272856308d41a342aba66a3f4a0d9c2350e424d649be4135a4ca4e8c7eb4055a41e4e8c7df4025836604d402a8035004a02a43458293801e004c1d14135826a06ce01a802506e602a209ac055026a18bc1498035004a02a402a8135080a1a2c34a8f7b075a4e74000885710721f743c481b2852704d42d78054826b04d401a802505031a2c05442758c0a0dc209ac13500aa06f6130810d05561b2209ac055006a04d47e281bd0f7a3f1a0dec6030c0e3f2c3f58fc2826b00d40128055099206f42578035026a02a20dec055037a09d213fc727080e178213ac605098506f601a802501520154264813588aa04d2094c2af0252160a0d9c23508aa1c849c280770962216c2be82b3056205b429c859d09ed015601a8025015201540d986df037908be7a481cd8c163d120dec00b001e145a0d9c00b001e004c79d808d1fa5063690d86910c164872037c4950aae4d9a02ac18d006a0094054805520ce1f14829806f20da1a44305906e80df142c0fe906b04c616fc2939063128a067202ac055031a00d401280a9037a01bc305868904c20b9441087e90fca21043fc822f062a15d43e2850b0d1a06cc348869d1fc106ce306927a80df06f40fe81df01d61c6441087e10fca1f643fc8175039a06cc13f822f062a09d435286a10e3a25140768b09179a01bc5ea427fa4321c7407c921083671c6441087e502ea1fe434482e5045e0c5413a869103663f8213ad29f0aea12541a441bd8f8a142c339871d12d249d202ac18d006a01520c6c18d006a00940548603037a18142df41bd837a181432b82690aea1a243e281ed8a160b3430e811c837b1814303863283130624914418d806a009405487c50a16484c83286ed04c2181c939818d25060d7c3fb932b07da180c4a6418da4e6419430c86350c064a144a283ed107e387c3fc81750936167c3a389ab014a19941b68233070e1cfc195416f8cd249d2092d26b0c1649ba06ec49504d207b44094089a4f2182c93e4055885e4192025c6951eb100f624a8436804b00d401e804b004a01540448071001607ec3f5939d075a1fa442180dd0a0a13ac28581bd0e12182c83384d12129037600581fb20ee41e4201812b0c1641f2044d08900e241d4201800b03f609fc095908d0a0a2312038c40100160eb435f88390a161f342994055831a0094005804b007a0222012c025002600f41ab4025804a012c01e803500aa))))) (q (q (q (ReplayFast.packedGroup 6 0xc6401282bf0c2a07c434583f3049218340c180ff06421a6414087f70ffa4fd42ec86550aae13bc2858115059e0cb40d042818b3e4eac90440ff8c1a1a648e680ff24b1009615c83190c1a01bc218831b0662185403c80250026461c8ad91832156125429e801105023e6a012d179004a473a198d0350026418218dc61506320ae4306806f00f20c6c18380390bbd0c6e037843106361a2c0548331002600948df85a72176478c24a85a286630cc427390b5072642a2198c33101fe46cc1c99170866345848ac832d892a1a7a18dc06f065a0e6401c831a865b004c18dc6990b910c6603783190636021c176431b8c4e0c66037831905da003422d4319801a116215fc529057d09d613a8f2300123ec203cc5290c8e1784368807886270c4c009800d1e290c4e8bc800b1e75086e391821a860f40c40099046860b1794009864485e70bcc77880131de90bce005800d206d0bc693780111fc10bb6937800d1e910b9e790800d239d0b8e1718f5300223bba171c009001a3fba170cf0b00223b72164cee300223caa13ac00d0022120c770421b8f6a45720f4c55f0d8101be308806e83c31fa43fe868280df01bc2df81f100df184403741c981e20b22037c20103d20724306806f03c249bc13a82e083c307a40e4860d05c6078410d824885c70b3c0aa86cd04c249620f4c699039218340f4939d113a190424a82690d7619920f4d39d0fd207a2170d2a10436434a164c1db0f5e0772138c2710591086e10d8269124e18fc4278181263a131c9c64275875a215c9ce87e904ea07a416c92a1082a1bc440942758de60f1413a82d9253507a638c81e885a30dac38086d2836349c4349926c80df072415c803900de40d40e482b9007216f4037c6110392183415c803905c206c485a91b300de4c920d8c03908620b8c29487c501520b448b381b123050b4616885f90d9a45c2171c69921550b860e4860d057200e417081c90572183416c80390d9a1a648c142e1a30e12048d942d3a3261a4c8cb40cf819e46dc34991ba85934b2434992c4858748a4349922c857318440e642ada53e1a4c95142aba52a1a4c94842a7a4360a76349921e850f0c648c242758d9a4a5c379926a84e31a4434b92c684a3479c34891e48467099c49242258d224a620ffc69903c107c634c827083c31a5498741d38d324bda0e4c6150391073e94e8697253507361f7866083970e648e741c98c22175a0e3c69924090686169860d2411067634c86a681771a6c05d419786461b520c8c6990d2a4c220bcc4fd05c505be27e84b481af035c459402b88da00aa051c5b701450536173876e826b003449d4039838600e2095c00d0a0d03de34d924e81df02ec8ef40e18b66411206dd05d0d26417a033c0672311033e34b8691237103368c8833b232902ee34a920c81671a6c34a90ea81331a6c34a90a280cf1a648dd40578d361a64981404b87fe065a01fc699234d00e601f80390016003c009804b004a0804059403f8072001c0128177006a02a401c800f0026001c01f802500ae26841d182a50a0a1dac2b6827480af004c007800b00ae0cbc7734057801e002c02b8505038e4e8c46282c280af002c007869500ae3cd44d08fcc80af0b3c1a587e50fce1fe4407834703920ab2022c699249900e601c8045007e012c27c405581320ab201cc045007e012c012803500aa078405485750f8a1fc41b9854d0a1607dc1ce803921b601c47824039859e1a5401c8f6080ab009402a812700aa009402f8045007e012c0ef85750f8a1fc4152854d0a8604f402b81770c2214840bc80f701de03cc17481cf013e22240ae831303420c54196809701b612dc05d405784a20b849694055807e00d40f080a8808b1ef401f4041864202a201fc025007e004c007800b00ad00fe02080670dda011402a80cf03fa00fc201874f0e7a1f743f4888b0c021b940e5881510421894311844308be08cc16488b70322176c32e403f807e0114012805784023f4c4d08f3a80ab00fc0228055004900fe022804100ce012c01280350dda033402b81fd07fe21dc07089a102560a1c01f886109161cf430087dd0fd2222c22f81cb1042188c1198190807f21dc944801d007e098c9e2412b9e7e3d243d881cc81c33f5c3d893c280af07c494081fb00ae23fc1124045808a14dc067c041009600d494092910fd61a441124045808a080490740458082033411a80cf078e038402240cf809600d43829280819b01040338035019a07f41ff921310ee1ec490e860b24310336025921481670a9c7f34041804a0104012812b01660334067832f0c1a05347ee412b819e00941978fd4819f033429b80b2819b00940668041800e004c007800b05560ae43378040819b4844059819d00cd02ce0258025065e3f6490a8235001e0a740b740678096019c86681fd006a432c09a8025217e14647c089a11e06002c0ff8403219e04ac0664067804a00d40e9813500ce033c1768025006a02cc1978fd30a0a3f7c462875281670ffc00982f10f621ce417980590ec210cc05942f387fe004c0fe812b27850bc67eb89a100e23cfa067c51905d901160fe83ff019e0112176c2ed004a01540128fbf134201c479442ed85da141490d88c50be50bb690782ed08aa12aa176c0352425019e09a804b004a48540338fd903e24e8c038926683a7) (ReplayFast.packedGroup 6 0x126c157402f8012001c447801104ae00bc14583051f363e140d683211f520cec16683a705b100be006814d06260ec418f401b805e45f401780432072099c24d85ed003602a2021c02f22fa00bc02180a90c5600fe01f915e808700bc0938114805f00bc0ab828d040e010a0d6c1310a56011c0e0856b0359010e18482f1070e03fc0214207851a184c184820705e10c262b8892f008e142c1b2851e85e3462487d81a120850a3603182d6840f1a5c8c380ff2081055e17884bb06120e22017c2bf005e055c8af917d04c63c6420085ed01521a6c08691a882af00bc01f917c821b1f143f880cf8a1612e201fc613007d00be15f8009051a0e0c0ab80cf005e1e340868f1521e240d48ad8401084e081a086c0ff0b260432067c3b10ae6011c06741578706055c01783711e2a3e6c878903522b6030c103849b04ce1ada1b8c02f0dda0dd2017c02f231200d48ad402f86e200d478890ed005e40c20abc38302ad0e261ba8387a312456c3c686208707018425d82f106ea3c548c490f122b6100410383b30ff90dd634d8371a2ca18ac87d435982ce0bbe1779034851b0c241ac8613051a0dd41b88f1c86eb1a641464371a1f200bc820435980c6059c17d433b89360cea184c3090c261a5c34d91868613184c25d806685f7184c0e642f18ae607dc27642bf8012463415f90ad22f20bc49f7806300c243cc048903685e345e434d9197097624bc81b850b06c90b8628582cc857f00248bc86990d36465420791968573213c3f7422984520f2430b42af908e1664166402f84ce126c0d083210b3e1fdc995938f005d095e003858482af053412b803507163c448ae848902ad095e0a68257055e0a34200819d008740c40219042855f3c7c77880ff1e290a3678a90350802067212bd179232e03fc81b424f883211aa0cac557008d0026004824e82f3184c8c3416fa06206ac82140478a5613ba004c7ff008e00248be414ba7ae0292017c3e9005e0292023c7ff001213d2015c28d0612095a00dc0ff079610aa004c24f032a11b400491670296018402390348013065400d8195005a00ac0048f12805b11b446b88b302de000c2f481788057006c0158061008e16f2015c46d117226a4015802d08e212941ec841d05f613aa0cac2af032a064c49785711166119428085bb0c261da2157c1950c12459c8c0917f230a19ec3499189125e142c25d825b2069093e3679182832b178c0ca803503271a6c34a91b8801311b40c9882900c201741fc90331f3200240ce41c9893626aa00dc46d003611dc0b783e0828b155c0a241a988e213fc1b041a3a7564c7c400419d893602120cac035050d05a68da869323610576133821e82a308d422a816a824345bc01c9254807b00f49ab81e080f30c844114025857200940ae852909d6068c27881a90c0e184430680790b16054401c93e1057e04849728f5f089205a2090c02502ba14a43068607035213ac27880790c22068c2c5812102a200e49f082bf0d224b8c97687ab1eb905460d480790b410486012815d0a52184430381a90c2a13ac27881a300f2162c920923d2386490c0ca80391e5e0afc8b64079804a054403c8879057e04840ce815d0a5213ac27884ef0aae181c308860d06d6072434890011dda1eac80441c9a00e3ffc3d58eea833b057429484eb09e213bc2ab86150c220dac2e6412180f200940ae852909d6054443c84f109de155c308836b0ecd01e60a8812102ba14a427584f109de155c012861100f200e4197836b0ec501e60ae8529004a13ac0d184f109de155c30a861100f2086c3d3819d0d220cbc7de419d8c2a476a0a8c121004a057429484eb0346184414c4121804a057429484eb034613bc2ab86150f8a1844306815110f20afc0908181033a1aa412782af0392003417042af864205142c6850f08aa1fec34c93192011093e012815d0a52183430887c50c2a13bc2ab84eb0346054443c82bf024206040ce824f0393057429484eb09e213bc2ab86110f4e0e0a0cec19d09860e1419081450a1e1fec34c9319258505463548611055d01e60ae86150c2201e2090c15d0a5213ac30a8607271a0484011815103910afe0ae8611057d0576308815c859300441ac42af807226ba127c025001a0b220ffc0110e090576306820103fe0abc0ff865703fe057412781cd053206a401c83712512461c0128023266a0bc43828fe086e3098c3ab87e9273a00940038011266a1d72127c1ff0d11057630a81ff056d03ce2ba87f101e605720ffc24903fe1854012837102ee001c127862d03390dc630a824f033a196c1c242c9865e0b221b5c0110f4d0d7e34a925e86b71a6c986424f8d32093a1acc45526b61c82129c25306af1a642a34351844e49ba12ac69904a9009630881cd035200921a6c34906310d2e2f684ac86371a6c9094025863600941a4c6990c6d0d1e01c81cc86370094308831987524a22174c3270b3d0b668cb80111f550a063458086847b1a6c34a931083430c840a141158d3646a207fc323028503762cd81b2810f13147f2800f23190096308802480df46440068f1a804b080403780ff004a0bc404380110eb9009607f8319004a0afc30a86070c1a1a2c11e80eb0b7e0ba415782b70e32045494992a12252158c06e86b92535045616c8aa303060e1207fc0ff00de189c008838281ff)) (q (ReplayFast.packedGroup 6 0x1b943a381d18c1206fe307928e82534a44301929e80e73d1c1c082f6807700043c48265018608d42318073025200ea0cac49b04ce1adc3a3406d806201b4829411d88060652036c0311e52086c036860f243101b624d872d0c124852019c403040d00c6019800b00da00c42dc406d8066002c3d180a907021f22018c03304360474036800b00260c0c005800f00621a54775850508fd00c600581bf091e1a042ac87fd00621daa08ec00b001e004c34a8f511dd6034602e804880db002c2594033823a01b408e821b03a216bc1908695075a1d948458eff111a1fe42ac85970066182484940338806080c396803301a2188a107c69b2135074608e821b03a2083c34a83ad1dfe20e429984f111660262107c6950eca41ec3fc8559213202ac0168f7b0206428a0e8c5af023b086c10780a903a2068434a8257091e183c7b386090239095e30792ec83a31a549208f35091e1cb4925860303a2495a107c28704ae086c10783ad10721a54786853309e222cc1ca420f8fb6183c34a87650ff2454407f874722ae00b410742878b8e095e10d8287055e01c49ce87fd0ab2068430783210d2a16042cb8256855f1a540d0860f1ecd0a1e14384b2851b1a54140428784361a54143860f24ad081e1018206850f126c396824e85031a6c92f425989360b5212bd3050156401a127c609249504e630981f0805749fc349927a803b016c0b9801d005502e601280be809b15cc0268337017204e2114c323046e1f5a05fc695017d086e012821b24f6184c362421b804a184c3314207818600ca0f6d18f00223e8a0f4c203006505be309816e835b004c0078fee82fb4e74214416f82fa00940b7863282fb183c0be816f035a00244d0875f001e1fac32b41d58d224a820bec16f0d12183c0d6816f001207540ab8609065e05f20ddc27707d105f60be8f4524d63f749478455046a0bd20bec1e9046a05f47a081bb1e7505f6246850702fa499a0f4cee50a0e3f4a0eac009035a05bc0ea8691254207447a441d5a7463f7c11a8f47253e1234304817d252105be01286630c1e1a5434c81ad0012075492e81ad02de268434a86990c1219b4987900d03764b120b7c6950d320f140b4816e83ab002434a8699261e3da40e8c48d00161df20ddc4550fd906b60dd81ad0d2a18e20ddc1ad06924bc20d6c4bb0399065e0049198821b1004086419584061f020bcc8410c0105be96293a3201905a60078460828b250443187ee823b1a5439692fa822b117419e410386461bda073c45d0ec103360c08728817f1a6c96f4087846a069a037c69b25b5019e20182fc808700942d54041801200942d8403f87fe128a015c50500564da2013c193050d006e010802709fa006c277856f08fa11e40dd401b8a46093c07340098036460c01f8009003646448b8867d008240f402191a3091e019c8b0826100de00447d2868b21ea12442e18195216101be13085f902aa02a42b290b080cf006c309867c808301048c884bb1342468c0ff8fa48083464403780411e35010e01a861322c1010620083ad108620e437c403f82d2006e047801b008600fc00481d105b6021c0338267091a10c43f5801100823e6c34580a9030620641cd938f07920ae2020c2670081019e21890ab00ce040c054408784ce45e4020c04103da13ba01fc1d10086006c004803f0fd60514043869b091a42dc8b281ad02f215742ab93430fd100fe0e88043003610c400482ef04ce0b4c06690ab231207a4054803f011a02fa01fc483007d033634d82d3216e06b43f58483011a0b62021c043020a074400d848d086200240668115023a40d4818851f04c614ac02387c50aae112c054411d820a123421880670152040c8ad813f04520c4a08ac6130012006c0e8810500860334218851f00ce02a4165810380820c8408a406784ce1bb424681370f8a142c16693550f164c6c08e836d08a2019a066c6ed091a45e481b8267008213bc28582cd26aa1e2c98d811d06da0c842bf8067907e040c1b140418862155c2ba80410da9010e00d81d100120bec082848d019a010c35780470aae05bc13381d50daa08cc37d81992311010e0cb87eb002205bc02180670f1a0c8c0468f9a832f123410380470aae10ec427932b05aa3bc478f81971e29081e3f5831304360bcc0068f1f0e623c72066d179232e40dc19180cd032a1b520e8c01b001207444d0830b0fd600442428f9a83a31fac0abc007266a053205fcf9b012300443f54087a31206ac8ad403f891a200c78a401b80120afc00d8091215e00fc00680871e32268481c849b22fa40e434f8281015100fe8be862d007d024600d82bf001202fc067801102ae0ec40b381d1060a3e6c0488f7e82af033c12b814502ae06b43c68391088906b687d8091231105e616c918922ca1efc34e4157a16e1a6c8554145a0861a6c19840cf800e223a05fc2bf017e051406782f1006a24bc28583650d7e40c41ff8609207505162b981450eee0d920a2c06306b1045617084ee819f1e340a1869b206902fe030801b057e1e1c16b84bb017e3c54855918908021e3431086bf22b614440bc40bf80c212ec34d8f1f21f610042f683210eca021435f82590f76122428580bf03020514277402f880213bc06784ec80370afc004801b001a00bc78c8087011a2684054903900860c848be404384ce) (q (ReplayFast.packedGroup 6 0x96634a832f04c9095e34a825703a23fe49718011035a00820f6c20100461a54127802503da096496a92cd246e114c01e832f210909660f6820100461a54127825f03b208c4302825903a2098c971827707fe3d7421682799342422a12cd24124a6492c12c841f1342417213bc10d001a0d2a12fc69503ea097c10b89a104ca074497181852115099692080f920b9097e34a825903a206ec7ae4259a482494c79a848d08a60ce20f6c20100461a54127802504b23fd496a92cd246e098c0f642598402008c34a824f04ae074412c83ff0c0a4b8a12cc1d104c64ba43b88ff884af1a5492081ff1f99093e01292ad2452074495a4233a42a01a47df41498f1e17143b4409f925e142c2b8830f0d96027c3c7870d08ce0c5429a848909aa0fb40a486528453098438742078b8a251c2e84203801a03ec29d41ed802204bc3b986e283d3004422a83bd0e4107460f0884126ae1e020a5c0110295030e24d80c2830b06144af41bf801a16b20ddc00d0c7506b63b993950d0506a61908792834f1d340ec41a1851a0a9a0cac3f10c6106169c58812821b003408640f3800603ca0bfc35503d905e60d682d8803b0074183416f806a02a204cc0990cd50576004919c82a305bc00e414d83860072045c2390115052e3738020810f021c21d4147825e4f4421c40c385aa030c0a541398c160b2a07fc4ff02fd03ee9ca80208157009405580af801216c2055c60b135e0b2a043c84f271e0292040c3ad004100fe2f4852e80631a4c91b40219072210c01f401d843600743078008803b086c1f1801d0042003c043803106623dc4055866a8063021c01080130c5e021c010801d006210c40408099003a03ec10d40878042004c05780ff010d04760c1848f04ce08cc40c85571c3e13bc41f875a81ff02bc010800f003a086c1f180ff05161a3c055863081ff14143b584eb0bd6155c28585710a5a3f5a057c021002602bc07ec6990d2a184c96240af84361a3c018408181020b5c1b98064806300c4010801d04361a5434d80af25e603ee1f180aa815f003c7fc40ab85ae14143b580cb01f613ac2b6825f0a5d00c6010801d00620a2c040c00f00e71a540a3403187020a2c14940218c2600c401085be806304e4010c021003a086c01880730f0e020430986608103023430487c50fe2142c27880870c1e020490a928f250205447ec4087a4da1a44309926e80e7183c039408187fe01a4057849b1fb901ce043803104360f8c0558945015218241ce938f075a215c4218073010a0ffc9478081250102ae1d282fa810f00c4010926b0062008488d83ad073a215c9c7808724ca02049074087843600c4010911b06ca142c9ce87fd241e0ba44979270806300c410d8671010d00c63078031043602ac34c86950c264c3a055c3ad1086257c34c8695049e184c30487870342451a018c021003a0b5c02e939d0ffa0e7c018823508c61d1c15992c080633fa407f80308103099c286814280e748644af921480633fa47e08fef03421cbc7c5402181fa0076018802100e60c4c00e86ac80e700c401080730d160532039c021006200742204031806201cc018802104360804040848f015604744018102823b0f8c3e287f10c12142c27882790a6102ae2478f3b24da0c741f187c50c12142c933827702f20f9a040c60f0042080410d803107c604740ae84010102253405784f10fe218c2040c0ab010220cc24487de82bb1e1c932411d80421e1c79f410385ee3d1a05ac6790ca100c609c821b0ce200c4043c6990c260c6201dc49b091e4bb2018c02104360804043803b0d2a15cc05a81030e5e0eb401888390155040e2b980b50e5e4b1c11492bc80771a54043872f075a4e7417c88390ffa00ec055c5730f5a14ca043c6950e5e0a02036c44f067900ee96381031fd500ce34d930a80631a547b582291ec90086018802100163bcc18986ad043603443478f3e805b06a40c2402180da00c40108f092046086c1d68839108602a4016911b08020964299912509e222cc01d912b1f121a5c0dc8361225100b6811821b01520874307802d224a00cc891402180620084039d06d0d22184c8374021804200c410d8201075a01cc043848f0e5a210c0ae81d0810f01cc038926480e73d1c34886131e910086036803104360084779807320c20eb441c853309e222cc33540738eca1fe40399069005a02ac83880871ee101ce3b287f9046e069c1c09070804301b4018821b0042065403983ad023a182402e884307c606fc3998489037506fe9348377251905761f1849b0c1206ea08ec3ad111a20e4421815d07c604741e0860904ee499c7ec80ad09e200ea08ec2351fbe182408e415d82ba09647e94195843600c40368021040601ce79d80731e864e743fe8195034e3d2c1d8892f11661824772850b09e201a47a04195a73a1ff411882351dca017405a847506ee15c47a08f4b0efe0ba47a240739e8e08dc9ce87d70ffa1a4418a83270e8e3d247a58f450ae20f52010c21b00da00c40108072806f11b44d34033846e1d1c21681950fea00dc44d40218c12080c9ce87fd006600841e08747037d00861d6888d046208d4103811d00ba02ac237802101264a34060840303d104767ee8fd9023a4f02103c49b033a1cb41fc928d0eda3f62019d291253200cc0558fde84074e743fe87dd046e) (ReplayFast.packedGroup 6 0x32c3f5805a8197478408691f8805f1cbc2b9802f23d1007600e80cb0175016e90091f30de6478a00ec9a1003a0056098801500b62a9c29580470ada129a00ec9a10516049434a868b038602a40819049208e00743cb823f2099049614589a10d2a4144345829f02070ad48fa91cb065a42f206cc23b01b1039e01c82c2819b49543499252805b0094015c02d005600b4010917a805b04d409280cd0072073402e802d055a098c16b8223020503360928039039a04d409985eb019a026417280e6819b00e403082d7020600e42f581fb019a0d9c1564135826604940098039032a04d40818145043a04fc0ff8099134217aa0a2c039028a02342f54135807207340098134828b00e411a845503c61ecc1558603055904fe247813e827300840554125804204e400440cd83f6018401080350cb206fc3ee815f019a182c092402b807200aa099c133068e008416540cd819a1d62099c1330402008401a807c826704cc01c80210c1602ba099c60b040249949319271035649aa092d00b0d26401a013c021004d0466247884310ae1d4434640ff833217da073c6050555036622b8144819b1a4c3489010813f1a4c7e840898e1a0e340ad40878006059a041c3ff0111016e145815280430084100805b00fb0eac0d8405b80b6027c0128021019a268403e80e7039a02640ca815300560684130848f0106087409f886b21aa060c40c839b271e0f2442784368107020c2ab8087082e030406c40e78432033602d80210046033444785eb03fe0652066c05b0042008c0d085eb01320044168407f826603fa02dc025004202fc0c080210232027c4d080e7024a02cc1f8809902f60b3c130848f0212016c0b980cd00fd046609281188303049404f8021039a054e16b80470a5606040a981c081ff17bc07f4181808e231429585c10b2100b60dc802c82f70264059830104390496011854f0046223c073802101321a5434d81bd0022403a04fc125004208040d88025024a008401581250042027c0e681950206003409ac5070c160ab204fc09f0253008c4474125840200841d5809f00460cbc447811980421a5434d83f103fe403a07cc0ed09c9027e04f8021040206c4100809f00420eaa04fc0f9013e0094010811901ce04941928f3d20c6104493a412581ce046407c80210132008413082ab00a2040a08cc02101f718140e640f9813e00840738099043a1a5434d82611ed600342f640e78042068204fc68b013e008407c802501ce00ac010866b0042123c0c8810281f300840d0802101320084100869b05c606f2073c0210329027e011858481131004798408382e6016c1bf869c80fb008c160824680f300440734051801a03ec2a0403d87fe020a010c023040200941528021076222cc27f803d00a2498c908927b1faa1a44008863b0111014601e892f0a1622cc27884bb0762014414c875f00d2004403e80790d220d94836407986ca41ba028c92f0a1622cc27883b10c0a027c119920e807b12ec1d880250d2a00f491b92ad1fea0144842403d876212ec01e86950d32497480692c503e2014600881bc807b1a541d88605013e492c914814b1f990086012805100420ac40288021007a080403c834d053201f41ff81ff0ebe03e434881251e8e2684345906d070a123c130811902f60e6c2f890d0824b0ffc101819b0d7a090a07cc201053201f40ff875f07fe03e44d0868b20de0e14247826102f60e6c16281810306126486940f984020a6403e82ed010101f603e8691025101f69508603252501e60288021007a009410086af0c16049494280791fba01f411789a1128a41ac13080f9252e032430281f5251e07941ff93ac81f3114c20f87550a124a3a03ed285004a0034401832f128901e630581ff250900f60c692188043077c02880250046080432c802124c6484493d927304c61a4493e80791faa01f44d0868b128a03ac07690630c3e00f409f844f08a60f2493b85ff177901f601281df1e7a00340f0836f26ae1f8c93b824b0192181449f822124ea0a8435a813480f307841b7935703d10086028802300420d340e8868880430804011805100f203e40e8807d00423f5a03ec2630046074432c8025035a3cfc4d0868b128a419425681e1108201f41f480a510320fe40608213219506b601181ba8043074400881ad0042181494040f9a42612340ff8fbf03da3ca44d0905301f207d40649217083e181490a41eda42606460068802812713c43f885c680f349940e8920e80a307b434a8699004a014496b860b25b9014610086990d2a07b4127825700a20d3492e930f0c064bfc03c8191019207d40498f6913421a2c0f883850642068a049c00d010101e634a869908a6107c85089a10b9e3da2028c1ed04021a6434a824f04ae008c0ef860b25da495c03c844f08a64c14125896b0192181432982a305420ccc04980950f7203a402840798d2a0cf47b389a10d1642741149151091e01e212bc6950d32095c1a681ff2019095e30592ed03fe401a127d2c50c164b020f6c6950d32009401181ed069a198c0e8925c83db08040118695049e00940f68257259a48dc12c8ff5019207d40dd8f5913421a2c842861f10264c7c2b042598d2a009400884550c5a0f44871425783da181410080230d2a093c12b80c903ea09640e8826325c609dc0c282791eb9)))) (q (q (ReplayFast.packedGroup 6 0x262027c05501020e74995803702a2077c10680190c12223c027858506420c8c8149149125e142c0c7828e80c700dc309803700aa1a64040860924990006204803700aa01cc00083810c1e1a547fc87eb200d00061d1805500024d24031840107861afa031c055010200dc304869b006e05447749003041a006402783211f1e1cbc0118ff70de63fea027c7d70462076201fc20d003e00143048025026a1dd4309807b00a6013c16380f10402109401f84ea80bb09b4137809680ab0094331804d8c2600de033806901720804059806700d200dc026803500421a5434d8193004a068403e91572616004c0af404d809a00842b980ab00c604dc01a82cf02221a6c27684ef09e2142c0b583ad02aa232421586eb0d7e1a1441c81fd0912130429f80a3088e1f4c22785510962102a026c02101561a5401a804d0d3606840b4900e806f01a403380b300ba008405480ab08ea212401b8035059e1a6c02a8013245a0d4c084907e80bb019c03480b301521a6c167802101561a5401b805d006a037c0fd81e70fd206fc96340df93423daa054c69b0402008401a81790156015601a80a9273a1fa446482cf102a1a640fd878701be01540b4867481bf493c302926081530554130835e811f1a6c218814301de1374070406780d2023c059806900ce04e434a80390d3602a43019310815300e416786950d36008406f831101521a2c8074067804202ac34a80390d36019c0838201002601f20bbc69901fd05ce00980f4828716a425d80ee81ff099c1d6849b073a050c44f80ff0cc905c6304820d040203120b7c1c723ad05ae345817880db0094036405580aa00b20b3c03907dd040634c835a802f005c08040ad83fa0ffc14a84e11076222c0f5836f0a161f3405640b9806a02e20b0c039047905667da868b2205052634980ee80c3018407741178d2a473a083c7bd005901fe00b807e81f304fc18640f5837a00b2079c02102dd037e32d802c81bb1a6401640d7804216a2062c0250e350156167837900aa071446440458c12184c022406d80da4842060c5150fdd02ce0598695005e184c12440b38042077c057849d007202ca057d0b9005a42fa044d29f250e3d1c095926c8047022401180af0c0a182415b40af804618240348089804200e401280af0c06008a015c0210056459a011c02304021cbc09f85a900d2473c34581ff1f5d008e397861302a2030401180c50111008e0a8868b040200943e2860f0aea1fc428180230366147406b81f70f3e1934324833501be03e2044c61302a2183c079808903b903161a280c4804715d43f88345004613fc062852f0e861c32060c245017b082408340898fe215d407a8088816b1a448f8407186ae184c90e406d805a4742034c695005d0186349802f8baa002c30592068017472c030802f22c601a400580711f7608d40364071804a47bc034802f22c602d403891e4816b00948f78069005e458c0058161274616a433880e080d300948f7802f22c63c9c03491e5002602d47dd828b0fd616a205ad1cb005e458c11a806923ca004c030806d86f2476a030d1090d160182034c06902c216a2034c0250ffe47ba030d1cb005e458c7dd8235001e4cdc2cb82a923b500be01785a900da3c9c03480e100c20b5a034c159005e16a439791090ae201b4793802523de08048f28659013602d485e8069008e24bc45980dd029102d601291ef0936472c1338159005e16a439791090b46476a036c02523de056401785a90402479405a80e100c201b446b40b5804a47bc10091e5080200340ce402f8402479405e8f27016a00bc0b340b58402479405a845510f23eea05ec0b5040247940b580bd089e115408b8fba817b05ac01291ef091a006410091e502b210dc427884d26561e249a4803d23fe085c05e86d904623eec00880750182013c029855307f2108c1f283cd0a1613c4274416b804a47bc24680b50032472c10091e52406114c46588570ee600f48ff80bd046208b48ed832102ee442205ac16702e23c9c0708495040247940bd8fbb02d6113c22992030db2032412591ff03ea02d4329416b82e23c9c070820123ca472c418816b07fe05ca0bdc1711e4e038424a820123ca472c00884550dba05ac0b9c50923fd05c610091e5004a04ac8f74167804a47ba0b0c38102b302ec8ed410d86fa4712011c023068a056408681d882bf08dc1bc802a81b7051406d4099828a0262034c92f0a4a059c09f80250c6a07e403484bd09a6135c0b0411f804a081c0b8811e82b7021c14d80f1116505160ad86130289056e13986990b7d0516070813f804200e40554135841a1bf2065c0cb2381049616e812482670bfc39d4035804200d2098d1d523a6474426c9044824b0b7c0ac410d8416056437440d78eea091410680c90c12006410a835d041a00640d3813105be069408f4069826e22cc1d884bb02ce24bc285854309e2180c06b843f021a47ec0348fb6821b035c2b884670e82061a061c2670185023e14680390042023a081c0390026002c1008f52819700848b580392475019e01091ab00724c0202dc69b005900be2468401105d0076012801b803a1a5401791ef0d2a472c34a8f270016016c00d9203240e019c8ff405ba212016c1bc402f8d2a47bc34a91cb0d2a00bc02dc237240500be391869b0d2a3c9c1bc9109005e) (q (ReplayFast.packedGroup 6 0x4304808125ed00d60158035078a00dc0a88609007f08340624037802e045422e802b0c26004400080370ffa0dbc13e860900c500de2b38f48806b00ac01a804f004600440408609252900d60158613005600440008081006a182497b403580220eec37984f111661824972402b806a00dc00b8023009e00b4077801107761bcc0154037802e013c016800123ad00d600b8011000200d4010802d0c560de411c8235235e182c8d640358046000407780350b5222cc20784f10776481201ac017002211541e88011000248148ee86e30ee6159a00bc037002e00d48de403780e200d600b8011010201148e2860300cd00ae27888b30b51005e011802103fe005c8bb803522d9005e011802708ba004401c823b1306005c79c40278042000409040238022008c19380270472117423987f70ffa1fd49c785cb06de4f3c0da807500ee0e8421083cf07a610e42898643099a16241fe8711052213dc434886728720aec1bd83bf040a06bc24b818b04ce029a013c0230dda000434d802d23ae184c0e740238d36156a00cc69b00d9001e021806c8003001c00c802b0046000434d802701dd00ae01180250056006401b4023800200fc011804d007e080434c86030d36000430592c900260142026c69b007e0804026800100b214640fe804900ca41fc7f7807d034602341a94065802603d404c405983fa012434d80db245a061492d404d80ce000407b80670092000434d92bb02e6425a01fc1c302a200de01f80368063009401880ca807f000405d40378002017a011c02d054d006630980010399001e0038025000202fa003c02524f616d4000c201006e008c0128007003200fc0008613041a04d4064817100fe04b4078804c800300dc01085d7006e008402c85710b52155c01f8007000200943058069009e2314278836b00ca26840018fb280cb00dc0038019000a008c00a806480d316a48ea91d900da0ffc24682c908763ebc42789a12656257c0a24059806e001c0108023005e016410c89a10b5205142e986950c16011c8de90fd23b201b408e80ae80b300dc010802f007e000402c80470ba5016602791d51f5e052c036403f806e008430486050bad001e01f8007006e008400088b309e2016430485d680b3016434c866d0d2a0a5c7b440598ce60a5c13d403f800e00dc010803f0c1e175a01fc007000200dc012803f09060164319834d00d209ec28381d480d33d1c283929e80b3001c1a68001000e009433186990d2a4c3c0958f68807f00842eb4007800200dc01086130c0a182c003801f0432092c06485a9127e0884150865308f600fc02781b704fd00fe79091d900da0b9c2834007804209d400384bb081e24bc0a2804f0a1647641b2806c800f00842d4800708aa0f440278f2123b2141c0364007804200947d98fb902563b82000c08f0c26000401f82988003000401b808f0c12184c0348059000e021c00f802506a204ec04486911fd64b0495a8f51091a0592044d2b10fd64ae202cc08f0002184c034802500b212ec12683510d321a440444059811e00dc0348609004a000419a86130046051402c8219049603244b580ed017a07bc07181b704fe11ec27280950cf203a4091811f0a16155c0c4824d0a5a096c9594059804a0514047800500d2184c0118065125e07e42858525091210fc25e84d50ca608c408580590fee4cac1f6824c80b31d1c116879524d5000604780370046083409a877500320324002800102b60192000c037011e0064002820d0192184c02c80010531023e01b8021005e008408b4069806e0084307860b04a1018634a802c806f02ac0a880390bae023c04d8069007205443028037001e0182047c09b007201a40a8808f118a011c20784f10aae0dac2d4409b82a200e40e54069815600e40a881cb015601a4047c03902a2175a034c03902a200bc3028695002600e40128faf07620cbc0984061a3aa00dc040806c80bf0684016806080bb1a4c0a1405983b224dc0ed812503e60174058813280af070c0a88049011e4722028c03900ae041c12a4049800600840b380088007013c033800300b20084004803904020124028800702ae223c0a940518402014431580390d3648b4040924e8093013c29588c500be0122028c03901361f1c131821f0d36044c3e580510ce9016630980688093067c25040038146184c02c8003015201248f140a98146019c30991fd00b2001c0404059809e184c0238557118a13c4002888f00b216a47dc820106d6478a051c02102c2002204bc5732489023e04785a900261faa047c013011d01f607a869b0205019e304806900ce002401c80fa80cf008402ac60900d1013e01b8613007f1a6401b8609007d013627684eb0ada14ba01fc03702a2000443c81f1006e01540a88001007e013402780670c1e0ec433f827100ae0ffc0ce4067875a04649728081256d013e01b805502a2000401f804d01a219c41a6404d8d3200dc2418201044d000601b86130d32000434a900d002208049624001806e0154000804d009e0e0430786990d2a0d343f5930e809f01340e64001800203f401b4001809e00040338699006e0154040876510a2013497284550fde183c97e40678c1200da027c0370c12013a031d2f708423d8a027c03700aa0544309800100c6013c040860f0d323d8c97e80c30252) (ReplayFast.packedGroup 6 0xb40ae803900dd001600280250cc600b405a800a800b009403680bf00da013c02385570a56000401287c50ae20014006800710f2010401c801a800f0094036804f008e15c4002852b0f8a155c00880210072001a008c001004a47ac88081a91f6500360128145027e1b5419091008007009400183b700060034036801100421a540054011804a000c006806d0032010434a802f00724b7a006c003043500162d480d70072065a001c201000a184c0018627001a1a44001926c801b000c9374005801a00140018201239d003634a800c800b00340308004801b00340048021005d0036017800500060004016804904021a6c01c92bf25760ca483f4005800a002401094010c26094a002c0050006070c0a8800d005e07f4000925724a619ec04e80990092486a006c011001a004c8df80e102920e0434785a880271a4c09f905f01f2009c24d80e48023472401c8036801b003407391be801b00049d1800d0022471c06c805c802300e4024829c801b3eb401c809e800b492c34a9214800700940068015000600449248005238a008400480130de648f400b80eb20b209a400e828b1e61007601083c5005207ec2008335027a2c1a00bc011002a00148e280210012015c90a4005802a0044001800d02a2001410c923c800b21e482c801f08a60ee437783f90106142c413820d000a13ac078805300f6075a008c003002a003401280170022054430988790432219403580990d324bf4972914704ce0072008c00d00220024009817d002d004600b8003002a0034008802110f247f4070869b021a126c07783b102b216a400ec3210fe5005e00a802d23aa005430986728007005400880b7002200547fe8fc7078a3f640278003020a184c7bb8fb502ee00840bf4015803a00340088015002e00ac0168fae8057005c0158fb90042012400481731ef100ae00b83ff006a00ac07080030be9005e7e5802b1f59005600e8011002a3efc30983ea802b00741ff800d002200547ee8035002e3dc47eb80cf010100560a883c5009e0054040402b804202b40044023805a476200ec3ff001a0074011887901320ee410c802b248100d6133814e80570ffc1dc803b00564bb2011c00902a200bc01c81fd052a1f84410805f03420124114401d801a008c004803502a200fc00e85a8807f00e434a805e806b0ffc22983b9021e1fb434a836f0c0200d401ec1df0072017a01ac03513423d1201ac14d01c100ae133804a80470034011887907fe08640158099006a053c34a8267242500d6309822a80570ffc1dc8098804721e401083ff01c20ee406b801d8762052200bc4530079003600b80210002003494691fb0c26074a006c017002200041ff800d00463f2490b925110f200740ce905a8047004400b800d07fe070c00080231fb64a5c43c9069085a099c4af849b107e387c3fc8175014a167c0e4879b05120cfc26786fb04824a7440483b10f3a4a0c0c880d48047005c00880010c26007401188790e69008e027810500021a640f880ff260d00760278017078a005601f8482801b0ffc010800123ae3edc900804f10f203840ce800d02de0054792401780220f1400080090026054400b802323ae3edc00e816e8047000401c802300b2485a011c1fd0072000401680490da6083a00bc001248e4a348fd804901ea423a008c02b0046005c000928d22464a5c3c38011078a0844060928280571a6c021804f0046005c008800100560ffc0228035118a14ac02384f10f8a155c2b9836b25d50116000910501e6453a021c023002e004400086130d3600ac1ff8687006b008c000804f002200d43978127028a17ec042403580460004080402b800200d48a092f90f8a142c01540358002019c97a402b809e000432c836500ce423c97c81272281008e01582390046117400b80110d2600d40ef869500860f4c15e883509961fe427d87b700ee04bc23984390506133c1a783690656207c40e879d0af60dec02280d304d6197c19c4045899e1d1c05087a5018d010e34a823908ba004435184f3028e10e444988950b961dcc03b847306820da458b816c806b00ac01a8043004600b42e9860b01224762021c695004500d60158023002e00d434a802d21f900d63498695005a477c39785a88057005c0158557006a00442fe8093034100ae01584ec806f1a4c92d402b802211743c2402388ba005c0088023005613c41e9883510a24454021804524821cbc92f869724ba011c01b4045805613c408d4035808a00d42b9831a808b12b42b887c68087155c2b98721248100ae011801700561a5c92e88c5006f013c90d40358aea025a015d25f0fe24452011c45d002e004411c83bb004611a403b83fb07fe172c3fe8893025e11cc21c86430686161c142802b035e228c12e86f50c7900ae2c387fd025e11cc1b4834309e208e49be808b0c7a231c68c832b009e0154462866c804700440118439273a224a011c02300f20504467837b0ef2117419e801107f60ffc01587d50f6d00ae9cf8239025e0a0c069939d0e8e224c4ae86428047004437a939f08e5005e008803508ba1e0c00b802b006a1174011801109e213ac2858037079e1aac41940378d22117411c801107fa0eb444a8439006e172c3fe8473062e10f201bc16300ed00d601a802b0002089201ac699005700d401586130022))) (q (ReplayFast.packedGroup 2 0x1609c80028003000c09c80030002001401c80cc800b000c000802d007201840194003800a00bc34a869123ba182c00140058c1e000e001800500ce0034004803d000600140338007001500360018007000a019c010800ba37a008c00585d30c0a000a002c005000f182400140058062009400291ed0042) (q (ReplayFast.packedGroup 1 0xb402d804f046e001c09f809901ba0bac03e9315058a14ac2f04007800604fc0d080070006001401c802d065e01ca003c001000a000c007817d0059) (ReplayFast.packedGroup 0 0x8003027e0682000c003005a1a540018001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38427 : (runProg 6 (evenMask 217) (s38427,get4 s38427 0) p38427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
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
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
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
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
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
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h57 h67 h74 h85 h89 h105 h115 h122
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u105 (R u74 (R u65 Z441 65) 74) 105)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have good : Claims4 f s38427 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3527,Z7025,(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1002,Z5057,Z7623,Z1002⟩,⟨Z1822,Z5655,Z1822,Z1822⟩,⟨(R u112 Z2487 112),Z6414,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z282,Z3762,Z7139,Z282⟩,⟨(R u32 Z1203 32),Z5192,(R Z7706 u89 89),(R u32 Z1203 32)⟩,⟨Z1971,Z5791,Z1971,Z1971⟩,⟨Z2864,Z6580,Z2864,Z2864⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4779,Z7414,(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1444 96),Z5327,(R Z7841 u122 122),(R u96 Z1444 96)⟩,⟨(R u105 Z2167 105),Z6038,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3141,Z6746,Z3141,Z3141⟩⟩,⟨⟨Z724,Z4948,(R Z7517 u89 89),Z724⟩,⟨(R u96 Z1602 96),Z5456,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2351 48),(R Z6252 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3351,(R Z6921 u89 89),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R Z7070 u85 85),(R u65 Z68 65)⟩,⟨Z1040,Z5074,(R Z7643 u85 85),Z1040⟩,⟨Z1860,Z5692,Z1860,Z1860⟩,⟨Z2648,(R (R Z6452 u85 85) u89 89),Z2648,Z2648⟩⟩,⟨⟨Z310,Z3826,(R Z7170 u122 122),Z310⟩,⟨(R u96 Z1245 96),Z5221,(R Z7728 u89 89),(R u96 Z1245 96)⟩,⟨Z2001,Z5832,Z2001,Z2001⟩,⟨(R u57 Z2950 57),Z6622,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4841,(R Z7438 u89 89),(R (R Z560 u67 67) u73 73)⟩,⟨Z1483,Z5355,Z1483,Z1483⟩,⟨(R u105 Z2226 105),Z6066,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3182,(R Z6807 u89 89),Z3182,Z3182⟩⟩,⟨⟨Z764,Z4974,Z7537,Z764⟩,⟨(R u32 Z1640 32),Z5508,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2389 112),Z6292,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3399,Z6951,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z180,Z3649,Z7093,Z180⟩,⟨Z1121,Z5110,(R (R Z7664 u85 85) u122 122),Z1121⟩,⟨Z1906,Z5727,Z1906,Z1906⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6492 u85 85),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z353,Z3864,(R Z7334 u85 85),Z353⟩,⟨(R u74 Z1350 74),Z5259,(R Z7763 u122 122),(R u74 Z1350 74)⟩,⟨(R u48 Z2035 48),Z5923,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u115 Z3030 115),Z6686,(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4907,Z7474,(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1522 32),Z5374,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2261 48),Z6116,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3251,(R Z6833 u89 89),Z3251,Z3251⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4999,(R Z7569 u85 85),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1657 96),Z5547,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2431 112),Z6320,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3449,(R Z6972 u85 85),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3684,(R Z7118 u89 89),(R u65 Z233 65)⟩,⟨Z1160,Z5145,(R Z7687 u85 85),Z1160⟩,⟨Z1948,Z5753,Z1948,Z1948⟩,⟨Z2807,(R Z6530 u89 89),Z2807,Z2807⟩⟩,⟨⟨Z403,Z4734,Z7362,Z403⟩,⟨Z1406,Z5284,Z7804,Z1406⟩,⟨(R u112 Z2074 112),Z5990,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3077,Z6718,Z3077,Z3077⟩⟩,⟨⟨Z671,Z4932,Z7497,Z671⟩,⟨(R u96 Z1560 96),Z5412,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2318 u41 41),Z6152,(R Z2318 u41 41),(R Z2318 u41 41)⟩,⟨Z3319,(R Z6871 u122 122),Z3319,Z3319⟩⟩,⟨⟨Z941,Z5021,Z7589,Z941⟩,⟨(R (R Z1763 u97 97) u114 114),Z5577,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u48 Z2469 48),Z6362,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3498,(R Z6990 u89 89),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3533,Z7032,(R u1 Z36 1)⟩,⟨Z1016,Z5061,Z7628,Z1016⟩,⟨Z1843,Z5660,Z1843,Z1843⟩,⟨(R u115 (R u113 Z2605 113) 115),Z6428,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩⟩,⟨⟨Z289,Z3794,Z7146,Z289⟩,⟨(R u32 Z1215 32),Z5196,(R Z7710 u89 89),(R u32 Z1215 32)⟩,⟨Z1977,Z5807,Z1977,Z1977⟩,⟨Z2878,(R Z6590 u122 122),Z2878,Z2878⟩⟩,⟨⟨Z519,Z4802,(R Z7420 u122 122),Z519⟩,⟨(R u96 Z1451 96),Z5332,(R Z7846 u122 122),(R u96 Z1451 96)⟩,⟨(R u74 Z2180 74),Z6044,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z3155 u117 117),(R Z6782 u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z738,Z4952,(R Z7521 u89 89),Z738⟩,⟨(R u96 Z1606 96),Z5464,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2361 48),Z6264,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3372,(R Z6935 u89 89),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z141,Z3617,Z7076,Z141⟩,⟨(R (R Z1064 u17 17) u53 53),Z5083,(R (R Z7649 u85 85) u122 122),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1867,Z5706,Z1867,Z1867⟩,⟨(R u115 Z2664 115),(R Z6460 u85 85),(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨Z328,Z3830,(R Z7308 u85 85),Z328⟩,⟨(R u57 Z1261 57),Z5227,(R Z7732 u89 89),(R u57 Z1261 57)⟩,⟨Z2010,Z5837,Z2010,Z2010⟩,⟨Z2959,Z6658,Z2959,Z2959⟩⟩,⟨⟨Z565,Z4854,(R Z7442 u89 89),Z565⟩,⟨Z1488,Z5359,Z1488,Z1488⟩,⟨(R u105 Z2230 105),Z6084,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨Z3208,(R (R Z6818 u85 85) u89 89),Z3208,Z3208⟩⟩,⟨⟨Z772,Z4978,Z7545,Z772⟩,⟨(R u96 Z1645 96),Z5528,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2403 48),Z6300,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3427,Z6957,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z185,Z3658,Z7098,Z185⟩,⟨Z1139,Z5122,(R Z7674 u85 85),Z1139⟩,⟨(R (R Z1920 u97 97) u117 117),Z5733,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2775,(R Z6502 u89 89),Z2775,Z2775⟩⟩,⟨⟨Z359,Z3874,(R Z7343 u89 89),Z359⟩,⟨Z1368,Z5264,Z7768,Z1368⟩,⟨(R u48 Z2045 48),Z5956,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3035,Z6694,Z3035,Z3035⟩⟩,⟨⟨Z647,Z4916,Z7478,Z647⟩,⟨(R u32 Z1532 32),Z5379,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2275 112),(R Z6124 u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3262,(R Z6837 u89 89),Z3262,Z3262⟩⟩,⟨⟨Z900,Z5004,(R Z7574 u85 85),Z900⟩,⟨Z1725,Z5555,Z1725,Z1725⟩,⟨(R u112 Z2435 112),Z6332,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3455,(R Z6977 u85 85),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z258,Z3715,(R Z7123 u89 89),Z258⟩,⟨Z1167,Z5154,(R Z7692 u89 89),Z1167⟩,⟨Z1954,Z5760,Z1954,Z1954⟩,⟨Z2821,Z6538,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z497 74),Z4745,(R Z7395 u122 122),(R u74 Z497 74)⟩,⟨(R Z1410 u89 89),Z5289,(R Z7809 u122 122),(R Z1410 u89 89)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z5998,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨Z3103,Z6725,Z3103,Z3103⟩⟩,⟨⟨(R Z692 u10 10),Z4936,(R Z7502 u85 85),(R Z692 u10 10)⟩,⟨(R u32 Z1574 32),Z5416,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u105 Z2327 105),(R Z6160 u122 122),(R u105 Z2327 105),(R u105 Z2327 105)⟩,⟨Z3323,(R Z6881 u122 122),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5031,Z7596,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5582,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z6372,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3505,Z6997,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3560,Z7036,(R u1 Z42 1)⟩,⟨Z1025,Z5065,(R (R Z7634 u85 85) u89 89),Z1025⟩,⟨Z1847,Z5667,Z1847,Z1847⟩,⟨(R u115 (R u113 Z2615 113) 115),(R Z6438 u122 122),(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩⟩,⟨⟨Z295,Z3813,Z7159,Z295⟩,⟨(R u32 Z1221 32),Z5201,(R (R Z7720 u89 89) u122 122),(R u32 Z1221 32)⟩,⟨Z1991,Z5816,Z1991,Z1991⟩,⟨(R u57 (R u49 Z2895 49) 57),Z6606,(R u57 (R u49 Z2895 49) 57),(R u57 (R u49 Z2895 49) 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4808,(R Z7425 u85 85),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),Z5340,(R Z7850 u122 122),(R u96 Z1458 96)⟩,⟨Z2209,Z6052,Z2209,Z2209⟩,⟨Z3163,Z6793,Z3163,Z3163⟩⟩,⟨⟨Z742,Z4966,Z7527,Z742⟩,⟨(R u32 Z1627 32),Z5477,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2375 112),Z6276,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3384,Z6942,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z155,Z3632,Z7082,Z155⟩,⟨Z1095,Z5093,(R Z7654 u85 85),Z1095⟩,⟨Z1871,Z5711,Z1871,Z1871⟩,⟨Z2674,(R Z6472 u85 85),Z2674,Z2674⟩⟩,⟨⟨Z340,Z3839,Z7316,Z340⟩,⟨Z1312,Z5242,Z7742,Z1312⟩,⟨Z2019,Z5865,Z2019,Z2019⟩,⟨(R u57 Z3000 57),Z6666,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4863,Z7451,(R u74 Z593 74)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5365,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2242,Z6094,Z2242,Z2242⟩,⟨Z3223,(R Z6823 u85 85),Z3223,Z3223⟩⟩,⟨⟨Z777,Z4985,(R Z7561 u122 122),Z777⟩,⟨(R u96 Z1649 96),Z5534,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2407 48),(R Z6306 u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3434,Z6961,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3665,(R Z7104 u122 122),(R Z189 u67 67)⟩,⟨(R Z1144 u85 85),Z5137,(R Z7678 u85 85),(R Z1144 u85 85)⟩,⟨Z1929,Z5745,Z1929,Z1929⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z6514 u89 89),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z377,Z3878,(R (R Z7350 u89 89) u122 122),Z377⟩,⟨Z1375,Z5268,Z7783,Z1375⟩,⟨(R u112 Z2058 112),Z5970,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u115 Z3045 115),(R Z6702 u122 122),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨Z654,Z4924,(R Z7483 u122 122),Z654⟩,⟨(R u96 Z1546 96),Z5390,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2285 112),Z6132,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6845 u122 122),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z920,Z5013,(R Z7579 u89 89),Z920⟩,⟨(R (R Z1736 u33 33) u50 50),Z5561,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2457 48),(R Z6340 u122 122),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3462,(R Z6981 u85 85),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z267,Z3733,(R Z7127 u89 89),Z267⟩,⟨Z1192,Z5167,(R Z7696 u89 89),Z1192⟩,⟨Z1958,Z5767,Z1958,Z1958⟩,⟨(R u115 Z2831 115),Z6556,(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨(R u74 Z501 74),Z4760,(R Z7400 u89 89),(R u74 Z501 74)⟩,⟨(R u32 Z1414 32),Z5303,(R Z7815 u122 122),(R u32 Z1414 32)⟩,⟨Z2136,Z6014,Z2136,Z2136⟩,⟨Z3108,Z6734,Z3108,Z3108⟩⟩,⟨⟨(R Z697 u10 10),Z4940,(R Z7508 u85 85),(R Z697 u10 10)⟩,⟨(R u32 Z1578 32),Z5423,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u105 Z2338 105),Z6168,(R u105 Z2338 105),(R u105 Z2338 105)⟩,⟨Z3327,(R Z6890 u89 89),Z3327,Z3327⟩⟩,⟨⟨(R u115 Z980 115),Z5035,Z7603,(R u115 Z980 115)⟩,⟨(R u115 Z1797 115),Z5597,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u112 Z2478 112),(R Z6392 u122 122),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3514,Z7004,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3589,Z7060,(R u65 Z64 65)⟩,⟨Z1036,Z5069,(R (R Z7639 u85 85) u89 89),Z1036⟩,⟨Z1856,Z5679,Z1856,Z1856⟩,⟨Z2628,Z6446,Z2628,Z2628⟩⟩,⟨⟨Z299,Z3821,(R Z7164 u122 122),Z299⟩,⟨(R u96 Z1238 96),Z5211,(R (R Z7724 u89 89) u122 122),(R u96 Z1238 96)⟩,⟨Z1995,Z5828,Z1995,Z1995⟩,⟨(R u57 (R u49 Z2908 49) 57),Z6614,(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨Z545,Z4818,(R Z7433 u85 85),Z545⟩,⟨Z1476,Z5346,Z1476,Z1476⟩,⟨(R u105 Z2217 105),(R Z6059 u89 89),(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3167,Z6798,Z3167,Z3167⟩⟩,⟨⟨Z747,Z4970,Z7531,Z747⟩,⟨(R u32 Z1632 32),Z5487,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2385 112),(R Z6284 u122 122),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3393,(R Z6947 u85 85),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z161,Z3641,Z7087,Z161⟩,⟨Z1105,Z5103,(R Z7658 u85 85),Z1105⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5716,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2749,(R (R Z6482 u85 85) u122 122),Z2749,Z2749⟩⟩,⟨⟨(R Z348 u67 67),Z3860,(R Z7321 u89 89),(R Z348 u67 67)⟩,⟨(R Z1328 u10 10),Z5252,Z7755,(R Z1328 u10 10)⟩,⟨Z2026,Z5871,Z2026,Z2026⟩,⟨Z3009,Z6676,Z3009,Z3009⟩⟩,⟨⟨Z621,Z4900,(R Z7458 u122 122),Z621⟩,⟨(R (R Z1517 u85 85) u89 89),Z5369,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2253 48),Z6108,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3234,(R Z6828 u85 85),Z3234,Z3234⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4994,(R Z7565 u122 122),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1653 96),Z5540,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),Z6312,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3443,Z6967,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3672,(R Z7112 u85 85),(R u65 Z221 65)⟩,⟨Z1148,Z5141,(R Z7683 u85 85),Z1148⟩,⟨Z1937,Z5749,Z1937,Z1937⟩,⟨Z2787,(R (R Z6522 u89 89) u122 122),Z2787,Z2787⟩⟩,⟨⟨Z386,Z3883,Z7354,Z386⟩,⟨Z1380,Z5272,Z7792,Z1380⟩,⟨(R u112 Z2067 112),(R Z5982 u85 85),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3056,Z6712,Z3056,Z3056⟩⟩,⟨⟨(R Z666 u73 73),Z4928,(R Z7489 u85 85),(R Z666 u73 73)⟩,⟨(R u96 Z1556 96),Z5403,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2305,Z6140,Z2305,Z2305⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6853 u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5017,(R Z7584 u89 89),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R Z1759 u97 97) u114 114),Z5565,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2463 48),Z6348,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3488,(R Z6986 u89 89),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z275,Z3758,Z7133,Z275⟩,⟨(R Z1197 u85 85),Z5184,(R Z7701 u89 89),(R Z1197 u85 85)⟩,⟨Z1963,Z5785,Z1963,Z1963⟩,⟨Z2840,Z6568,Z2840,Z2840⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4769,Z7409,(R u74 (R Z506 u73 73) 74)⟩,⟨(R u32 Z1430 32),Z5309,Z7836,(R u32 Z1430 32)⟩,⟨(R (R Z2161 u10 10) u41 41),Z6024,(R (R Z2161 u10 10) u41 41),(R (R Z2161 u10 10) u41 41)⟩,⟨(R u57 Z3117 57),Z6740,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z706,Z4944,(R Z7512 u89 89),Z706⟩,⟨(R u32 Z1582 32),Z5430,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2345,Z6244,Z2345,Z2345⟩,⟨Z3335,Z6897,Z3335,Z3335⟩⟩,⟨⟨Z991,Z5046,Z7611,Z991⟩,⟨Z1818,Z5612,Z1818,Z1818⟩,⟨(R u112 Z2482 112),(R Z6404 u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3521,(R Z7013 u122 122),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3528,Z7026,(R u65 Z20 65)⟩,⟨Z1005,Z5058,(R Z7624 u122 122),Z1005⟩,⟨Z1828,Z5657,Z1828,Z1828⟩,⟨(R u115 (R u113 Z2602 113) 115),Z6416,(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩⟩,⟨⟨Z283,Z3763,Z7141,Z283⟩,⟨(R u32 Z1209 32),Z5193,(R Z7707 u89 89),(R u32 Z1209 32)⟩,⟨Z1972,Z5792,Z1972,Z1972⟩,⟨Z2865,Z6584,Z2865,Z2865⟩⟩,⟨⟨(R u74 Z511 74),Z4787,Z7417,(R u74 Z511 74)⟩,⟨(R u96 Z1445 96),Z5328,Z7842,(R u96 Z1445 96)⟩,⟨(R u105 (R u74 Z2169 74) 105),Z6040,(R u105 (R u74 Z2169 74) 105),(R u105 (R u74 Z2169 74) 105)⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z6768 u89 89),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z735,Z4949,(R Z7518 u89 89),Z735⟩,⟨(R u96 Z1603 96),Z5459,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2352 48),Z6254,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3352,Z6922,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3614,(R Z7071 u89 89),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1041,Z5077,(R Z7644 u85 85),Z1041⟩,⟨Z1863,Z5697,Z1863,Z1863⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6454 u85 85),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z320,Z3827,(R Z7171 u122 122),Z320⟩,⟨(R u96 Z1247 96),Z5223,(R Z7729 u89 89),(R u96 Z1247 96)⟩,⟨Z2002,Z5833,Z2002,Z2002⟩,⟨(R u57 Z2952 57),Z6624,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4843,(R Z7439 u89 89),(R (R Z562 u67 67) u73 73)⟩,⟨Z1484,Z5356,Z1484,Z1484⟩,⟨(R u105 Z2227 105),Z6072,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3184,Z6808,Z3184,Z3184⟩⟩,⟨⟨Z766,Z4975,Z7542,Z766⟩,⟨(R u32 Z1642 32),Z5521,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2390 112),Z6294,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3422,Z6953,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z181,Z3651,Z7094,Z181⟩,⟨Z1133,Z5111,(R Z7665 u85 85),Z1133⟩,⟨Z1912,Z5728,Z1912,Z1912⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6494 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z354,Z3866,(R Z7335 u85 85),Z354⟩,⟨(R (R Z1355 u89 89) u122 122),Z5260,Z7764,(R (R Z1355 u89 89) u122 122)⟩,⟨(R u48 Z2038 48),Z5930,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3031,Z6688,Z3031,Z3031⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4910,Z7475,(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1523 32),Z5375,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2269 112),Z6118,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3253,(R Z6834 u89 89),Z3253,Z3253⟩⟩,⟨⟨Z883,Z5000,(R Z7570 u85 85),Z883⟩,⟨(R u96 Z1658 96),Z5548,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2432 112),Z6326,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3451,(R Z6973 u85 85),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3708,(R Z7119 u89 89),(R u65 Z238 65)⟩,⟨Z1161,Z5146,(R Z7688 u89 89),Z1161⟩,⟨Z1950,Z5756,Z1950,Z1950⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6532 u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z404,Z4739,(R Z7367 u122 122),Z404⟩,⟨(R Z1407 u89 89),Z5286,(R Z7805 u122 122),(R Z1407 u89 89)⟩,⟨(R u112 Z2076 112),Z5992,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3078,(R Z6719 u85 85),Z3078,Z3078⟩⟩,⟨⟨Z679,Z4933,(R Z7498 u122 122),Z679⟩,⟨(R u96 Z1561 96),Z5413,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2319,Z6154,Z2319,Z2319⟩,⟨Z3320,Z6872,Z3320,Z3320⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5028,Z7593,(R (R Z957 u3 3) u17 17)⟩,⟨Z1765,Z5579,Z1765,Z1765⟩,⟨(R u48 Z2471 48),Z6364,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3500,(R Z6991 u89 89),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3540,Z7033,(R u1 Z38 1)⟩,⟨Z1017,Z5062,(R Z7630 u122 122),Z1017⟩,⟨Z1844,Z5662,Z1844,Z1844⟩,⟨(R u115 (R u113 Z2612 113) 115),Z6432,(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩⟩,⟨⟨Z292,Z3799,(R Z7149 u122 122),Z292⟩,⟨(R u32 Z1216 32),Z5197,(R Z7711 u89 89),(R u32 Z1216 32)⟩,⟨Z1978,Z5809,Z1978,Z1978⟩,⟨Z2890,Z6594,Z2890,Z2890⟩⟩,⟨⟨Z522,Z4803,Z7421,Z522⟩,⟨(R u96 Z1452 96),Z5336,(R Z7847 u122 122),(R u96 Z1452 96)⟩,⟨Z2189,Z6046,Z2189,Z2189⟩,⟨(R (R Z3156 u117 117) u121 121),Z6783,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z739,Z4956,Z7522,Z739⟩,⟨(R u96 Z1607 96),Z5466,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2362 48),Z6270,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3375,Z6936,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z152,Z3618,Z7078,Z152⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5088,(R Z7650 u85 85),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1868,Z5707,Z1868,Z1868⟩,⟨Z2671,(R Z6462 u85 85),Z2671,Z2671⟩⟩,⟨⟨Z329,Z3831,(R Z7309 u89 89),Z329⟩,⟨(R u57 Z1267 57),Z5230,Z7733,(R u57 Z1267 57)⟩,⟨Z2015,Z5849,Z2015,Z2015⟩,⟨Z2962,Z6660,Z2962,Z2962⟩⟩,⟨⟨(R Z588 u10 10),Z4857,(R Z7443 u89 89),(R Z588 u10 10)⟩,⟨Z1489,Z5360,Z1489,Z1489⟩,⟨(R u105 Z2231 105),Z6088,(R u105 Z2231 105),(R u105 Z2231 105)⟩,⟨(R Z3210 u122 122),(R Z6819 u85 85),(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩,⟨⟨Z773,Z4979,(R Z7554 u122 122),Z773⟩,⟨(R u96 Z1646 96),Z5529,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2404 48),(R Z6302 u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3430,Z6958,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z186,Z3660,Z7099,Z186⟩,⟨Z1140,Z5127,(R (R Z7675 u85 85) u122 122),Z1140⟩,⟨(R (R Z1922 u97 97) u117 117),Z5738,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2776,(R Z6504 u89 89),Z2776,Z2776⟩⟩,⟨⟨Z360,Z3875,(R Z7345 u89 89),Z360⟩,⟨Z1370,Z5265,Z7770,Z1370⟩,⟨(R u48 Z2047 48),Z5958,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u115 Z3042 115),Z6696,(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨Z648,Z4921,(R Z7480 u122 122),Z648⟩,⟨(R u32 Z1533 32),Z5380,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2279 112),(R Z6126 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3264,(R Z6838 u89 89),Z3264,Z3264⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5006,(R (R Z7575 u85 85) u122 122),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5557,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2436 112),Z6334,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3456,(R Z6978 u85 85),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z261,Z3716,(R Z7124 u89 89),Z261⟩,⟨Z1173,Z5156,(R Z7693 u89 89),Z1173⟩,⟨Z1955,Z5762,Z1955,Z1955⟩,⟨Z2822,Z6546,Z2822,Z2822⟩⟩,⟨⟨(R u74 Z498 74),Z4751,(R Z7396 u122 122),(R u74 Z498 74)⟩,⟨Z1411,Z5291,Z7811,Z1411⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z6006,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨(R Z3104 u122 122),(R Z6728 u122 122),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R Z693 u10 10),Z4937,(R Z7503 u85 85),(R Z693 u10 10)⟩,⟨(R u32 Z1575 32),Z5417,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u105 Z2332 105),Z6162,(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3324,(R Z6882 u122 122),Z3324,Z3324⟩⟩,⟨⟨Z967,Z5032,Z7600,Z967⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5583,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2475 112),Z6380,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3506,(R Z6998 u122 122),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3564,(R Z7057 u89 89),(R u1 Z45 1)⟩,⟨Z1028,Z5066,(R (R Z7635 u85 85) u89 89),Z1028⟩,⟨Z1848,Z5668,Z1848,Z1848⟩,⟨(R u115 (R u113 Z2616 113) 115),(R Z6440 u122 122),(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩⟩,⟨⟨Z296,Z3816,(R Z7160 u122 122),Z296⟩,⟨(R u96 Z1229 96),Z5203,(R Z7721 u89 89),(R u96 Z1229 96)⟩,⟨Z1992,Z5824,Z1992,Z1992⟩,⟨(R u57 (R u49 Z2898 49) 57),Z6608,(R u57 (R u49 Z2898 49) 57),(R u57 (R u49 Z2898 49) 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4812,(R Z7430 u85 85),(R (R Z536 u3 3) u9 9)⟩,⟨Z1463,Z5342,Z7851,Z1463⟩,⟨(R Z2210 u41 41),(R Z6054 u85 85),(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3164,(R Z6794 u85 85),Z3164,Z3164⟩⟩,⟨⟨Z743,Z4967,(R Z7528 u122 122),Z743⟩,⟨(R u32 Z1628 32),Z5479,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2376 112),Z6278,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3385,(R Z6943 u122 122),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z158,Z3633,(R Z7083 u85 85),Z158⟩,⟨Z1100,Z5097,(R Z7655 u85 85),Z1100⟩,⟨Z1873,Z5712,Z1873,Z1873⟩,⟨(R Z2680 u114 114),(R Z6476 u85 85),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z341,Z3854,(R Z7317 u122 122),Z341⟩,⟨Z1316,Z5247,Z7744,Z1316⟩,⟨Z2021,Z5868,Z2021,Z2021⟩,⟨(R u57 Z3003 57),Z6668,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u74 Z606 74),Z4871,Z7452,(R u74 Z606 74)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5366,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2243 48),Z6096,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3226,(R Z6825 u85 85),Z3226,Z3226⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4991,Z7562,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1650 96),Z5537,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2408 48),(R Z6307 u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3436,Z6962,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3666,(R (R Z7107 u85 85) u89 89),(R Z190 u67 67)⟩,⟨(R Z1145 u85 85),Z5138,(R (R Z7679 u85 85) u122 122),(R Z1145 u85 85)⟩,⟨Z1930,Z5746,Z1930,Z1930⟩,⟨(R (R Z2783 u114 114) u117 117),(R Z6516 u89 89),(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z378,Z3879,(R Z7351 u89 89),Z378⟩,⟨Z1376,Z5269,(R Z7784 u122 122),Z1376⟩,⟨(R u112 Z2061 112),Z5974,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3048 u121 121),(R Z6704 u122 122),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z659,Z4925,Z7484,Z659⟩,⟨(R u96 Z1547 96),Z5393,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2286 112),Z6134,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6847,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z921,Z5014,(R Z7580 u89 89),Z921⟩,⟨(R (R Z1737 u33 33) u50 50),Z5562,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2458 48),Z6342,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3463,(R Z6982 u89 89),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3735,Z7128,(R Z268 u5 5)⟩,⟨Z1193,Z5173,(R Z7697 u89 89),Z1193⟩,⟨Z1959,Z5771,Z1959,Z1959⟩,⟨(R u115 Z2832 115),(R Z6558 u122 122),(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨(R u74 Z503 74),Z4763,Z7401,(R u74 Z503 74)⟩,⟨(R u32 Z1419 32),Z5304,(R Z7816 u122 122),(R u32 Z1419 32)⟩,⟨Z2153,(R Z6018 u122 122),Z2153,Z2153⟩,⟨Z3109,(R Z6737 u89 89),Z3109,Z3109⟩⟩,⟨⟨(R u74 Z702 74),Z4941,(R (R Z7509 u85 85) u122 122),(R u74 Z702 74)⟩,⟨(R u32 Z1579 32),Z5426,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u105 Z2339 105),Z6234,(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3328,Z6891,Z3328,Z3328⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5036,Z7608,(R (R Z983 u67 67) u81 81)⟩,⟨(R u115 Z1799 115),Z5603,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u112 Z2479 112),Z6394,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3515,Z7005,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3591,(R Z7065 u122 122),(R u65 Z65 65)⟩,⟨Z1037,Z5070,(R (R (R Z7640 u85 85) u89 89) u122 122),Z1037⟩,⟨Z1857,Z5681,Z1857,Z1857⟩,⟨Z2645,Z6448,Z2645,Z2645⟩⟩,⟨⟨Z300,Z3823,Z7166,Z300⟩,⟨(R u96 Z1241 96),Z5212,(R Z7725 u89 89),(R u96 Z1241 96)⟩,⟨Z1996,Z5829,Z1996,Z1996⟩,⟨(R u57 (R u49 Z2911 49) 57),Z6616,(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z548,Z4822,(R Z7434 u89 89),Z548⟩,⟨Z1477,Z5347,Z1477,Z1477⟩,⟨(R u105 Z2218 105),(R Z6060 u89 89),(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3175,Z6802,Z3175,Z3175⟩⟩,⟨⟨Z748,Z4971,Z7534,Z748⟩,⟨(R u32 Z1633 32),Z5501,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2386 112),Z6286,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3394,(R Z6948 u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3642,Z7089,(R Z163 u3 3)⟩,⟨Z1114,Z5104,(R Z7659 u85 85),Z1114⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5720,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2750,(R (R Z6484 u85 85) u122 122),Z2750,Z2750⟩⟩,⟨⟨(R Z349 u67 67),Z3861,Z7322,(R Z349 u67 67)⟩,⟨Z1329,Z5253,Z7758,Z1329⟩,⟨Z2027,Z5872,Z2027,Z2027⟩,⟨(R u57 Z3012 57),(R Z6678 u122 122),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z622,Z4903,Z7459,Z622⟩,⟨Z1519,Z5370,Z1519,Z1519⟩,⟨(R u48 Z2254 48),Z6110,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3235,(R Z6829 u89 89),Z3235,Z3235⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4995,Z7566,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1654 96),Z5541,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2428 112),Z6314,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3445,(R Z6968 u122 122),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3675,(R Z7113 u85 85),(R u65 Z225 65)⟩,⟨Z1149,Z5142,(R Z7684 u85 85),Z1149⟩,⟨Z1942,Z5750,Z1942,Z1942⟩,⟨Z2795,(R (R Z6524 u89 89) u122 122),Z2795,Z2795⟩⟩,⟨⟨Z389,Z3884,Z7356,Z389⟩,⟨Z1383,Z5274,Z7793,Z1383⟩,⟨(R u112 Z2070 112),(R Z5984 u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3066,Z6713,Z3066,Z3066⟩⟩,⟨⟨(R Z667 u73 73),Z4929,(R Z7490 u89 89),(R Z667 u73 73)⟩,⟨(R u96 Z1557 96),Z5405,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2310,Z6146,Z2310,Z2310⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6854,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5018,(R (R Z7585 u89 89) u122 122),(R (R Z933 u81 81) u114 114)⟩,⟨(R Z1760 u97 97),Z5573,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2465 48),(R Z6356 u85 85),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3489,(R Z6987 u89 89),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z276,Z3759,(R Z7134 u122 122),Z276⟩,⟨(R Z1198 u85 85),Z5185,(R (R Z7702 u89 89) u122 122),(R Z1198 u85 85)⟩,⟨Z1966,Z5786,Z1966,Z1966⟩,⟨Z2841,Z6570,Z2841,Z2841⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4773,Z7410,(R u74 (R Z507 u73 73) 74)⟩,⟨(R u32 Z1431 32),Z5312,(R Z7837 u122 122),(R u32 Z1431 32)⟩,⟨(R Z2162 u10 10),Z6026,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u57 Z3118 57),Z6742,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u74 Z714 74),Z4945,(R Z7513 u89 89),(R u74 Z714 74)⟩,⟨(R u96 Z1599 96),Z5453,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2348,(R Z6246 u85 85),Z2348,Z2348⟩,⟨Z3337,(R Z6898 u122 122),Z3337,Z3337⟩⟩,⟨⟨Z992,Z5053,Z7618,Z992⟩,⟨Z1819,Z5624,Z1819,Z1819⟩,⟨(R u112 Z2483 112),(R Z6406 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3522,Z7022,Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),Z3530,Z7029,(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,⟨Z1014,Z5059,Z7625,Z1014⟩,⟨Z1832,Z5658,Z1832,Z1832⟩,⟨(R u115 (R u113 Z2603 113) 115),Z6418,(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩⟩,⟨⟨Z287,Z3764,(R Z7142 u122 122),Z287⟩,⟨(R u32 Z1210 32),Z5194,(R Z7708 u89 89),(R u32 Z1210 32)⟩,⟨Z1974,Z5794,Z1974,Z1974⟩,⟨Z2866,Z6586,Z2866,Z2866⟩⟩,⟨⟨Z512,Z4789,Z7418,Z512⟩,⟨(R u96 Z1446 96),Z5329,(R Z7843 u122 122),(R u96 Z1446 96)⟩,⟨(R u105 (R u74 Z2171 74) 105),Z6042,(R u105 (R u74 Z2171 74) 105),(R u105 (R u74 Z2171 74) 105)⟩,⟨(R (R Z3153 u117 117) u121 121),Z6773,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z736,Z4950,(R (R Z7519 u89 89) u122 122),Z736⟩,⟨(R u96 Z1604 96),Z5462,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2359 48),Z6258,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3357,Z6932,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3615,Z7072,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1044,Z5078,(R Z7646 u85 85),Z1044⟩,⟨Z1865,Z5702,Z1865,Z1865⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6456 u85 85),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3828,Z7293,(R (R Z323 u3 3) u5 5)⟩,⟨Z1255,Z5224,(R (R Z7730 u89 89) u122 122),Z1255⟩,⟨Z2004,Z5834,Z2004,Z2004⟩,⟨(R u57 Z2956 57),Z6628,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z563 u67 67),Z4848,(R Z7440 u89 89),(R Z563 u67 67)⟩,⟨Z1485,Z5357,Z1485,Z1485⟩,⟨(R u105 Z2228 105),Z6078,(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨Z3193,Z6813,Z3193,Z3193⟩⟩,⟨⟨Z767,Z4976,(R Z7543 u122 122),Z767⟩,⟨(R u96 Z1643 96),Z5524,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2401,Z6296,Z2401,Z2401⟩,⟨Z3424,Z6955,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z183,Z3654,(R Z7096 u89 89),Z183⟩,⟨Z1134,Z5114,(R Z7666 u85 85),Z1134⟩,⟨(R (R Z1918 u97 97) u117 117),Z5730,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6498 u89 89),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z356,Z3868,(R Z7337 u85 85),Z356⟩,⟨Z1360,Z5262,(R Z7766 u122 122),Z1360⟩,⟨(R u48 Z2039 48),Z5934,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3032,(R Z6690 u122 122),Z3032,Z3032⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4911,(R Z7476 u122 122),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1530 32),Z5377,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2273 112),Z6120,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3260,(R Z6835 u89 89),Z3260,Z3260⟩⟩,⟨⟨Z894,Z5001,(R Z7572 u85 85),Z894⟩,⟨Z1712,Z5550,Z1712,Z1712⟩,⟨(R u112 Z2433 112),Z6328,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3452,(R Z6974 u85 85),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3710,(R Z7120 u89 89),(R Z244 u85 85)⟩,⟨Z1162,Z5147,(R Z7689 u89 89),Z1162⟩,⟨Z1951,Z5757,Z1951,Z1951⟩,⟨(R (R Z2813 u51 51) u53 53),Z6534,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z405,Z4741,(R Z7374 u122 122),Z405⟩,⟨(R Z1408 u89 89),Z5287,Z7806,(R Z1408 u89 89)⟩,⟨Z2079,Z5994,Z2079,Z2079⟩,⟨(R Z3099 u122 122),(R Z6720 u89 89),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z680,Z4934,Z7500,Z680⟩,⟨Z1572,Z5414,Z1572,Z1572⟩,⟨(R Z2320 u41 41),Z6156,(R Z2320 u41 41),(R Z2320 u41 41)⟩,⟨Z3321,(R Z6875 u122 122),Z3321,Z3321⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5029,(R Z7594 u122 122),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1786 u33 33) u51 51),Z5580,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2472 112),Z6366,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3501,Z6993,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3542,(R Z7034 u122 122),(R u1 Z39 1)⟩,⟨Z1018,Z5063,(R Z7631 u122 122),Z1018⟩,⟨Z1845,Z5665,Z1845,Z1845⟩,⟨(R u115 (R u113 Z2613 113) 115),Z6434,(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩⟩,⟨⟨Z293,Z3800,Z7150,Z293⟩,⟨(R u32 Z1218 32),Z5198,(R Z7718 u89 89),(R u32 Z1218 32)⟩,⟨Z1989,Z5813,Z1989,Z1989⟩,⟨Z2891,Z6596,Z2891,Z2891⟩⟩,⟨⟨Z531,Z4804,(R (R Z7423 u85 85) u89 89),Z531⟩,⟨(R u96 Z1456 96),Z5337,Z7848,(R u96 Z1456 96)⟩,⟨Z2198,Z6048,Z2198,Z2198⟩,⟨(R (R Z3157 u117 117) u121 121),(R Z6790 u122 122),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z740,Z4958,Z7523,Z740⟩,⟨(R u96 Z1608 96),Z5473,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2363 48),Z6272,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3378,Z6937,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z153,Z3619,(R Z7079 u122 122),Z153⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5091,(R Z7651 u85 85),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1869,Z5708,Z1869,Z1869⟩,⟨Z2672,(R Z6464 u85 85),Z2672,Z2672⟩⟩,⟨⟨Z330,Z3832,Z7310,Z330⟩,⟨(R (R Z1275 u9 9) u17 17),Z5231,(R Z7738 u122 122),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2016,Z5859,Z2016,Z2016⟩,⟨Z2965,(R Z6662 u122 122),Z2965,Z2965⟩⟩,⟨⟨Z590,Z4859,Z7449,Z590⟩,⟨Z1502,Z5362,Z1502,Z1502⟩,⟨Z2235,(R Z6090 u122 122),Z2235,Z2235⟩,⟨Z3211,(R Z6820 u85 85),Z3211,Z3211⟩⟩,⟨⟨Z774,Z4981,Z7557,Z774⟩,⟨(R u96 Z1647 96),Z5531,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),(R Z6304 u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3432,(R Z6959 u85 85),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z187,Z3661,Z7101,Z187⟩,⟨(R Z1142 u85 85),Z5128,(R Z7676 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z1923 u97 97) u117 117),Z5743,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2780,(R Z6510 u89 89),Z2780,Z2780⟩⟩,⟨⟨Z365,Z3876,(R Z7347 u89 89),Z365⟩,⟨Z1372,Z5266,(R Z7773 u122 122),Z1372⟩,⟨(R u48 Z2048 48),Z5960,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u115 Z3043 115),Z6698,(R u115 Z3043 115),(R u115 Z3043 115)⟩⟩,⟨⟨Z652,Z4922,Z7481,Z652⟩,⟨(R u32 Z1534 32),Z5381,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2280 112),(R Z6128 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6840,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5007,(R Z7576 u85 85),(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1734 u33 33),Z5559,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2437 112),Z6336,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3458,(R (R Z6979 u85 85) u122 122),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z262,Z3719,(R (R Z7125 u89 89) u122 122),Z262⟩,⟨Z1180,Z5160,(R (R Z7694 u89 89) u122 122),Z1180⟩,⟨Z1956,Z5764,Z1956,Z1956⟩,⟨Z2823,Z6548,Z2823,Z2823⟩⟩,⟨⟨(R u74 Z499 74),Z4754,Z7398,(R u74 Z499 74)⟩,⟨(R Z1412 u89 89),Z5293,(R Z7812 u122 122),(R Z1412 u89 89)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z6008,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨Z3105,Z6729,Z3105,Z3105⟩⟩,⟨⟨(R Z694 u10 10),Z4938,(R Z7504 u85 85),(R Z694 u10 10)⟩,⟨(R u32 Z1576 32),Z5420,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u105 Z2333 105),Z6164,(R u105 Z2333 105),(R u105 Z2333 105)⟩,⟨Z3325,Z6886,Z3325,Z3325⟩⟩,⟨⟨(R u115 Z969 115),Z5033,Z7601,(R u115 Z969 115)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5585,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),Z6384,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3510,Z6999,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3566,Z7058,(R u65 Z62 65)⟩,⟨Z1029,Z5067,(R (R Z7637 u85 85) u89 89),Z1029⟩,⟨Z1852,Z5669,Z1852,Z1852⟩,⟨(R u115 (R u113 Z2617 113) 115),Z6442,(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩⟩,⟨⟨Z297,Z3817,Z7161,Z297⟩,⟨(R u96 Z1232 96),Z5205,(R Z7722 u89 89),(R u96 Z1232 96)⟩,⟨Z1993,Z5825,Z1993,Z1993⟩,⟨(R u57 (R u49 Z2902 49) 57),Z6610,(R u57 (R u49 Z2902 49) 57),(R u57 (R u49 Z2902 49) 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4815,(R (R Z7431 u85 85) u122 122),(R (R Z538 u3 3) u9 9)⟩,⟨Z1466,Z5344,(R Z7852 u122 122),Z1466⟩,⟨(R Z2212 u41 41),(R Z6056 u85 85),(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3165,(R Z6795 u89 89),Z3165,Z3165⟩⟩,⟨⟨Z744,Z4968,Z7529,Z744⟩,⟨(R u32 Z1629 32),Z5480,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2377 112),Z6280,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3388,Z6945,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z159,Z3635,(R Z7084 u89 89),Z159⟩,⟨Z1101,Z5100,(R Z7656 u85 85),Z1101⟩,⟨(R (R Z1893 u5 5) u33 33),Z5713,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2734,(R Z6478 u85 85),Z2734,Z2734⟩⟩,⟨⟨Z342,Z3858,Z7318,Z342⟩,⟨Z1322,Z5248,(R Z7745 u122 122),Z1322⟩,⟨Z2024,Z5869,Z2024,Z2024⟩,⟨Z3005,Z6670,Z3005,Z3005⟩⟩,⟨⟨Z616,Z4875,Z7453,Z616⟩,⟨(R Z1515 u89 89),Z5367,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u48 Z2248 48),Z6100,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3232,(R (R Z6826 u85 85) u122 122),Z3232,Z3232⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4992,Z7563,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1651 96),Z5538,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2409 48),(R Z6308 u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3437,Z6965,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3668,(R Z7108 u85 85),(R Z191 u67 67)⟩,⟨(R Z1146 u85 85),Z5139,(R Z7681 u85 85),(R Z1146 u85 85)⟩,⟨Z1931,Z5747,Z1931,Z1931⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z6518 u89 89),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z379,Z3880,(R Z7352 u89 89),Z379⟩,⟨Z1377,Z5270,(R Z7788 u122 122),Z1377⟩,⟨(R u112 Z2064 112),Z5978,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3054,(R Z6706 u122 122),Z3054,Z3054⟩⟩,⟨⟨Z664,Z4926,(R Z7486 u122 122),Z664⟩,⟨(R u96 Z1548 96),Z5394,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2287 112),Z6136,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6850,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z923,Z5015,(R Z7582 u89 89),Z923⟩,⟨Z1749,Z5563,Z1749,Z1749⟩,⟨(R u48 Z2461 48),Z6344,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3465,(R Z6983 u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3741,Z7129,(R Z270 u5 5)⟩,⟨(R Z1195 u85 85),Z5178,(R Z7699 u89 89),(R Z1195 u85 85)⟩,⟨Z1960,Z5780,Z1960,Z1960⟩,⟨Z2833,(R Z6560 u122 122),Z2833,Z2833⟩⟩,⟨⟨(R u74 Z504 74),Z4767,Z7407,(R u74 Z504 74)⟩,⟨(R u32 Z1420 32),Z5305,Z7833,(R u32 Z1420 32)⟩,⟨(R (R Z2158 u10 10) u41 41),(R Z6020 u122 122),(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,⟨(R u57 Z3112 57),Z6738,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4942,(R Z7510 u85 85),(R u74 Z703 74)⟩,⟨(R u32 Z1580 32),Z5427,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u105 Z2340 105),Z6238,(R u105 Z2340 105),(R u105 Z2340 105)⟩,⟨Z3331,Z6892,Z3331,Z3331⟩⟩,⟨⟨Z989,Z5042,(R Z7609 u122 122),Z989⟩,⟨(R u115 Z1808 115),Z5610,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u112 Z2480 112),Z6396,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3517,(R Z7006 u122 122),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3594,Z7066,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1038,Z5071,(R (R Z7641 u85 85) u89 89),Z1038⟩,⟨Z1858,Z5683,Z1858,Z1858⟩,⟨Z2646,(R (R Z6450 u85 85) u89 89),Z2646,Z2646⟩⟩,⟨⟨Z308,Z3824,(R Z7167 u122 122),Z308⟩,⟨(R u96 Z1242 96),Z5213,(R Z7726 u89 89),(R u96 Z1242 96)⟩,⟨Z1997,Z5830,Z1997,Z1997⟩,⟨(R u57 (R Z2916 u41 41) 57),(R Z6618 u122 122),(R u57 (R Z2916 u41 41) 57),(R u57 (R Z2916 u41 41) 57)⟩⟩,⟨⟨Z557,Z4828,(R Z7435 u89 89),Z557⟩,⟨Z1480,Z5352,Z1480,Z1480⟩,⟨(R u105 Z2219 105),Z6062,(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨Z3176,Z6804,Z3176,Z3176⟩⟩,⟨⟨Z749,Z4972,Z7535,Z749⟩,⟨(R u32 Z1635 32),Z5502,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2387 112),Z6288,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3395,Z6949,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3644,Z7091,(R Z164 u3 3)⟩,⟨Z1116,Z5105,(R Z7661 u85 85),Z1116⟩,⟨Z1899,Z5721,Z1899,Z1899⟩,⟨Z2754,(R Z6486 u85 85),Z2754,Z2754⟩⟩,⟨⟨(R Z351 u67 67),Z3862,(R Z7329 u122 122),(R Z351 u67 67)⟩,⟨(R Z1333 u10 10),Z5257,(R Z7760 u122 122),(R Z1333 u10 10)⟩,⟨Z2028,Z5879,Z2028,Z2028⟩,⟨(R u57 Z3015 57),(R Z6680 u122 122),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z628,Z4904,Z7460,Z628⟩,⟨(R u32 Z1520 32),Z5372,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2259 48),Z6112,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3236,(R Z6830 u89 89),Z3236,Z3236⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4996,(R (R Z7567 u85 85) u89 89),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1655 96),Z5543,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),Z6316,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3446,Z6969,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3677,(R (R Z7115 u85 85) u122 122),(R u65 Z227 65)⟩,⟨Z1155,Z5143,(R (R Z7685 u85 85) u122 122),Z1155⟩,⟨Z1943,Z5751,Z1943,Z1943⟩,⟨Z2796,(R Z6526 u89 89),Z2796,Z2796⟩⟩,⟨⟨Z392,Z3885,(R Z7359 u122 122),Z392⟩,⟨Z1394,Z5275,(R Z7794 u122 122),Z1394⟩,⟨(R u112 Z2071 112),(R Z5986 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3067,Z6716,Z3067,Z3067⟩⟩,⟨⟨(R Z669 u73 73),Z4930,Z7491,(R Z669 u73 73)⟩,⟨(R u96 Z1558 96),Z5409,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2311,Z6148,Z2311,Z2311⟩,⟨Z3317,(R Z6860 u122 122),Z3317,Z3317⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5019,(R Z7586 u89 89),(R (R Z934 u81 81) u114 114)⟩,⟨(R (R Z1761 u97 97) u114 114),Z5574,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u48 Z2466 48),(R Z6358 u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3495,(R Z6988 u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z277,Z3760,Z7135,Z277⟩,⟨Z1199,Z5186,(R Z7703 u89 89),Z1199⟩,⟨Z1968,Z5787,Z1968,Z1968⟩,⟨Z2861,Z6572,Z2861,Z2861⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4774,(R Z7412 u89 89),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u32 Z1432 32),Z5317,Z7838,(R u32 Z1432 32)⟩,⟨(R u105 Z2164 105),Z6030,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3121,Z6744,Z3121,Z3121⟩⟩,⟨⟨(R u74 Z715 74),Z4946,(R Z7514 u89 89),(R u74 Z715 74)⟩,⟨(R u96 Z1600 96),Z5454,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2349 48),(R Z6248 u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3339,Z6917,Z3339,Z3339⟩⟩,⟨⟨Z993,Z5055,Z7619,Z993⟩,⟨Z1820,Z5649,Z1820,Z1820⟩,⟨(R u112 Z2484 112),(R Z6408 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3524,Z7023,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z35,Z3531,(R Z7031 u122 122),Z35⟩,⟨Z1015,Z5060,(R Z7627 u122 122),Z1015⟩,⟨Z1834,Z5659,Z1834,Z1834⟩,⟨(R u115 (R u113 Z2604 113) 115),Z6420,(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩⟩,⟨⟨Z288,Z3793,Z7143,Z288⟩,⟨(R u32 Z1212 32),Z5195,(R (R Z7709 u89 89) u122 122),(R u32 Z1212 32)⟩,⟨Z1976,Z5801,Z1976,Z1976⟩,⟨Z2867,Z6588,Z2867,Z2867⟩⟩,⟨⟨Z518,Z4799,Z7419,Z518⟩,⟨(R u96 Z1450 96),Z5330,Z7844,(R u96 Z1450 96)⟩,⟨(R u74 Z2177 74),Z6043,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z3154 u121 121),(R Z6776 u122 122),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z737,Z4951,(R Z7520 u89 89),Z737⟩,⟨(R u96 Z1605 96),Z5463,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2360 48),Z6262,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3359,Z6933,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,Z7073,(R u65 Z71 65)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5080,(R Z7648 u85 85),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1866,Z5704,Z1866,Z1866⟩,⟨(R u115 Z2661 115),(R Z6458 u85 85),(R u115 Z2661 115),(R u115 Z2661 115)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3829,(R Z7295 u85 85),(R (R Z326 u3 3) u5 5)⟩,⟨(R u57 Z1258 57),Z5225,(R (R Z7731 u89 89) u122 122),(R u57 Z1258 57)⟩,⟨Z2006,Z5836,Z2006,Z2006⟩,⟨Z2958,Z6656,Z2958,Z2958⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4850,(R (R Z7441 u89 89) u122 122),(R (R Z564 u67 67) u73 73)⟩,⟨Z1486,Z5358,Z1486,Z1486⟩,⟨(R u105 Z2229 105),Z6080,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨(R Z3207 u122 122),(R Z6815 u122 122),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z771,Z4977,Z7544,Z771⟩,⟨(R u96 Z1644 96),Z5526,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2402 48),Z6298,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3425,(R Z6956 u122 122),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z184,Z3656,Z7097,Z184⟩,⟨Z1138,Z5116,(R Z7673 u85 85),Z1138⟩,⟨(R Z1919 u97 97),Z5731,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2774,(R Z6500 u89 89),Z2774,Z2774⟩⟩,⟨⟨Z357,Z3873,(R Z7339 u85 85),Z357⟩,⟨Z1363,Z5263,(R Z7767 u122 122),Z1363⟩,⟨(R u48 Z2044 48),Z5954,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u115 Z3034 115),(R Z6692 u122 122),(R u115 Z3034 115),(R u115 Z3034 115)⟩⟩,⟨⟨Z646,Z4913,Z7477,Z646⟩,⟨(R u32 Z1531 32),Z5378,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2274 112),(R Z6122 u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3261,(R (R Z6836 u89 89) u122 122),Z3261,Z3261⟩⟩,⟨⟨Z895,Z5002,(R Z7573 u85 85),Z895⟩,⟨Z1723,Z5551,Z1723,Z1723⟩,⟨(R u112 Z2434 112),Z6330,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3454,(R Z6976 u85 85),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z247,Z3712,(R Z7122 u89 89),Z247⟩,⟨Z1164,Z5152,(R Z7691 u89 89),Z1164⟩,⟨Z1953,Z5759,Z1953,Z1953⟩,⟨(R u115 Z2820 115),Z6536,(R u115 Z2820 115),(R u115 Z2820 115)⟩⟩,⟨⟨(R u74 Z496 74),Z4743,Z7375,(R u74 Z496 74)⟩,⟨(R Z1409 u89 89),Z5288,Z7808,(R Z1409 u89 89)⟩,⟨(R u105 Z2110 105),Z5996,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨(R Z3101 u122 122),Z6721,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z681,Z4935,(R (R Z7501 u85 85) u89 89),Z681⟩,⟨(R u32 Z1573 32),Z5415,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u105 Z2326 105),(R Z6158 u122 122),(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3322,(R Z6878 u122 122),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5030,Z7595,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5581,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2473 112),Z6370,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3503,Z6995,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3559,(R Z7035 u122 122),(R u1 Z41 1)⟩,⟨Z1019,Z5064,(R (R Z7633 u85 85) u89 89),Z1019⟩,⟨Z1846,Z5666,Z1846,Z1846⟩,⟨(R u115 (R u113 Z2614 113) 115),Z6436,(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩⟩,⟨⟨Z294,Z3810,Z7158,Z294⟩,⟨(R u32 Z1219 32),Z5199,(R Z7719 u89 89),(R u32 Z1219 32)⟩,⟨Z1990,Z5815,Z1990,Z1990⟩,⟨Z2892,Z6600,Z2892,Z2892⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4805,(R Z7424 u85 85),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1457 96),Z5339,(R Z7849 u122 122),(R u96 Z1457 96)⟩,⟨Z2208,Z6050,Z2208,Z2208⟩,⟨Z3158,Z6792,Z3158,Z3158⟩⟩,⟨⟨Z741,Z4960,Z7525,Z741⟩,⟨Z1624,Z5476,Z1624,Z1624⟩,⟨(R u48 Z2364 48),Z6274,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3380,Z6940,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z154,Z3620,Z7081,Z154⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5092,(R Z7652 u85 85),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1870,Z5710,Z1870,Z1870⟩,⟨Z2673,(R Z6470 u85 85),Z2673,Z2673⟩⟩,⟨⟨Z335,Z3835,Z7312,Z335⟩,⟨Z1307,Z5237,Z7739,Z1307⟩,⟨Z2017,Z5862,Z2017,Z2017⟩,⟨Z2999,(R Z6664 u122 122),Z2999,Z2999⟩⟩,⟨⟨(R Z591 u10 10),Z4860,(R Z7450 u122 122),(R Z591 u10 10)⟩,⟨Z1508,Z5363,Z1508,Z1508⟩,⟨Z2240,(R Z6092 u122 122),Z2240,Z2240⟩,⟨Z3222,(R Z6821 u85 85),Z3222,Z3222⟩⟩,⟨⟨Z775,Z4983,Z7559,Z775⟩,⟨(R u96 Z1648 96),Z5533,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2406 48),(R Z6305 u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3433,(R Z6960 u89 89),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3663,Z7103,(R Z188 u67 67)⟩,⟨(R Z1143 u85 85),Z5133,(R Z7677 u85 85),(R Z1143 u85 85)⟩,⟨Z1924,Z5744,Z1924,Z1924⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z6512 u89 89),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨Z372,Z3877,(R Z7349 u89 89),Z372⟩,⟨Z1374,Z5267,Z7774,Z1374⟩,⟨(R u48 Z2050 48),Z5966,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3044,Z6700,Z3044,Z3044⟩⟩,⟨⟨Z653,Z4923,Z7482,Z653⟩,⟨(R u32 Z1535 32),Z5389,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2281 112),Z6130,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6842,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5012,(R Z7578 u89 89),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5560,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2456 48),(R Z6338 u122 122),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3460,(R Z6980 u85 85),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z263,Z3724,(R Z7126 u89 89),Z263⟩,⟨Z1191,Z5164,(R Z7695 u89 89),Z1191⟩,⟨Z1957,Z5765,Z1957,Z1957⟩,⟨(R u115 Z2830 115),Z6552,(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨(R u74 Z500 74),Z4757,(R Z7399 u85 85),(R u74 Z500 74)⟩,⟨Z1413,Z5298,Z7813,Z1413⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z6012,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨(R u57 Z3106 57),Z6730,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z695,Z4939,(R Z7507 u85 85),Z695⟩,⟨(R u32 Z1577 32),Z5422,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u105 Z2334 105),Z6166,(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3326,Z6887,Z3326,Z3326⟩⟩,⟨⟨(R u115 Z971 115),Z5034,(R Z7602 u122 122),(R u115 Z971 115)⟩,⟨Z1796,Z5586,Z1796,Z1796⟩,⟨(R u112 Z2477 112),Z6386,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3512,Z7000,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3572,Z7059,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1031,Z5068,(R (R Z7638 u85 85) u89 89),Z1031⟩,⟨Z1854,Z5671,Z1854,Z1854⟩,⟨(R u115 Z2626 115),Z6444,(R u115 Z2626 115),(R u115 Z2626 115)⟩⟩,⟨⟨Z298,Z3820,Z7162,Z298⟩,⟨(R u96 Z1236 96),Z5208,(R Z7723 u89 89),(R u96 Z1236 96)⟩,⟨Z1994,Z5827,Z1994,Z1994⟩,⟨(R u57 (R u49 Z2904 49) 57),Z6612,(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z544,Z4816,(R Z7432 u85 85),Z544⟩,⟨Z1474,Z5345,Z1474,Z1474⟩,⟨Z2214,(R Z6058 u89 89),Z2214,Z2214⟩,⟨Z3166,Z6796,Z3166,Z3166⟩⟩,⟨⟨Z746,Z4969,Z7530,Z746⟩,⟨(R u32 Z1631 32),Z5484,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2378 112),(R Z6282 u122 122),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3392,Z6946,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z160,Z3639,Z7085,Z160⟩,⟨Z1102,Z5101,(R (R Z7657 u85 85) u122 122),Z1102⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5714,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2748,(R Z6480 u85 85),Z2748,Z2748⟩⟩,⟨⟨(R Z347 u67 67),Z3859,Z7319,(R Z347 u67 67)⟩,⟨Z1325,Z5250,Z7746,Z1325⟩,⟨Z2025,Z5870,Z2025,Z2025⟩,⟨Z3006,Z6672,Z3006,Z3006⟩⟩,⟨⟨Z618,Z4879,Z7455,Z618⟩,⟨(R Z1516 u85 85),Z5368,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u48 Z2249 48),Z6106,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3233,(R Z6827 u85 85),Z3233,Z3233⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4993,(R Z7564 u122 122),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1652 96),Z5539,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2410 48),Z6310,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3439,Z6966,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3670,(R Z7109 u85 85),(R Z192 u67 67)⟩,⟨Z1147,Z5140,(R (R Z7682 u85 85) u122 122),Z1147⟩,⟨Z1934,Z5748,Z1934,Z1934⟩,⟨(R Z2786 u114 114),(R Z6520 u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z380,Z3881,Z7353,Z380⟩,⟨Z1379,Z5271,(R Z7791 u122 122),Z1379⟩,⟨(R u112 Z2065 112),Z5980,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3055,(R Z6708 u122 122),Z3055,Z3055⟩⟩,⟨⟨(R Z665 u73 73),Z4927,(R Z7487 u122 122),(R Z665 u73 73)⟩,⟨(R u96 Z1549 96),Z5397,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2295,Z6138,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6852,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z930 u81 81),Z5016,(R Z7583 u89 89),(R Z930 u81 81)⟩,⟨Z1753,Z5564,Z1753,Z1753⟩,⟨(R u48 Z2462 48),Z6346,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3467,(R Z6984 u89 89),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3756,Z7131,(R Z272 u5 5)⟩,⟨(R Z1196 u85 85),Z5183,(R Z7700 u89 89),(R Z1196 u85 85)⟩,⟨Z1962,Z5784,Z1962,Z1962⟩,⟨(R Z2837 u117 117),Z6566,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R u74 Z505 74),Z4768,(R Z7408 u122 122),(R u74 Z505 74)⟩,⟨(R u32 Z1426 32),Z5306,Z7835,(R u32 Z1426 32)⟩,⟨(R (R Z2159 u10 10) u41 41),Z6022,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨Z3115,Z6739,Z3115,Z3115⟩⟩,⟨⟨(R u74 Z704 74),Z4943,(R Z7511 u85 85),(R u74 Z704 74)⟩,⟨(R u32 Z1581 32),Z5429,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2341,Z6242,Z2341,Z2341⟩,⟨Z3333,Z6895,Z3333,Z3333⟩⟩,⟨⟨Z990,Z5044,Z7610,Z990⟩,⟨(R (R Z1813 u67 67) u97 97),Z5611,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2481 112),(R Z6402 u85 85),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3519,Z7010,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3595,Z7068,(R u65 Z67 65)⟩,⟨Z1039,Z5072,(R (R Z7642 u85 85) u89 89),Z1039⟩,⟨Z1859,Z5686,Z1859,Z1859⟩,⟨Z2647,(R (R Z6451 u85 85) u89 89),Z2647,Z2647⟩⟩,⟨⟨Z309,Z3825,Z7168,Z309⟩,⟨(R u96 Z1244 96),Z5217,(R (R Z7727 u89 89) u122 122),(R u96 Z1244 96)⟩,⟨Z1999,Z5831,Z1999,Z1999⟩,⟨(R u57 Z2947 57),(R Z6620 u122 122),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4839,(R Z7436 u89 89),(R (R Z559 u67 67) u73 73)⟩,⟨Z1482,Z5353,Z1482,Z1482⟩,⟨Z2223,Z6064,Z2223,Z2223⟩,⟨Z3181,Z6805,Z3181,Z3181⟩⟩,⟨⟨Z761,Z4973,(R Z7536 u122 122),Z761⟩,⟨(R u32 Z1636 32),Z5505,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2388 112),Z6290,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3397,Z6950,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3645,(R Z7092 u122 122),(R Z165 u3 3)⟩,⟨Z1119,Z5107,(R Z7663 u85 85),Z1119⟩,⟨Z1901,Z5723,Z1901,Z1901⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6488 u85 85),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z352 u67 67),Z3863,(R (R Z7332 u85 85) u89 89),(R Z352 u67 67)⟩,⟨(R u74 Z1347 74),Z5258,Z7762,(R u74 Z1347 74)⟩,⟨Z2029,Z5883,Z2029,Z2029⟩,⟨Z3018,Z6684,Z3018,Z3018⟩⟩,⟨⟨Z634,Z4905,(R Z7465 u122 122),Z634⟩,⟨(R u32 Z1521 32),Z5373,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2260 48),Z6114,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3248,(R Z6831 u89 89),Z3248,Z3248⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4997,(R Z7568 u85 85),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1656 96),Z5544,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2430 112),Z6318,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3447,(R (R Z6971 u85 85) u89 89),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3680,(R Z7117 u85 85),(R u65 Z231 65)⟩,⟨Z1159,Z5144,(R (R Z7686 u85 85) u122 122),Z1159⟩,⟨Z1946,Z5752,Z1946,Z1946⟩,⟨Z2797,(R Z6528 u89 89),Z2797,Z2797⟩⟩,⟨⟨Z400,Z3886,Z7360,Z400⟩,⟨Z1403,Z5280,(R Z7795 u122 122),Z1403⟩,⟨(R u112 Z2073 112),(R Z5988 u89 89),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3075,Z6717,Z3075,Z3075⟩⟩,⟨⟨(R Z670 u73 73),Z4931,Z7493,(R Z670 u73 73)⟩,⟨(R u96 Z1559 96),Z5410,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2315,Z6150,Z2315,Z2315⟩,⟨Z3318,Z6861,Z3318,Z3318⟩⟩,⟨⟨Z936,Z5020,(R Z7587 u89 89),Z936⟩,⟨(R (R Z1762 u97 97) u114 114),Z5576,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u48 Z2468 48),(R Z6360 u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3496,(R (R Z6989 u89 89) u122 122),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z281,Z3761,Z7136,Z281⟩,⟨(R Z1200 u85 85),Z5189,(R Z7704 u89 89),(R Z1200 u85 85)⟩,⟨Z1969,Z5788,Z1969,Z1969⟩,⟨Z2862,Z6578,Z2862,Z2862⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4778,Z7413,(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1440 96),Z5319,(R Z7840 u122 122),(R u96 Z1440 96)⟩,⟨(R u105 (R u74 Z2166 74) 105),Z6032,(R u105 (R u74 Z2166 74) 105),(R u105 (R u74 Z2166 74) 105)⟩,⟨(R u57 Z3124 57),(R Z6745 u122 122),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z721,Z4947,(R Z7516 u89 89),Z721⟩,⟨(R u96 Z1601 96),Z5455,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2350 48),(R Z6250 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3341,Z6918,Z3341,Z3341⟩⟩,⟨⟨Z999,Z5056,(R Z7620 u122 122),Z999⟩,⟨Z1821,Z5652,Z1821,Z1821⟩,⟨(R u112 Z2485 112),Z6412,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3525,(R Z7024 u122 122),Z3525,Z3525⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38427 ok38427)
