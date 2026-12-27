import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s33291 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195205) (lf 9002812839971183280166) (lf 90117)) (node (lf 1564823) (lf 7895990169053459496976) (lf 1564823) (lf 1564823)) (node (lf 47834057990151) (lf 891787499385962504) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990887) (lf 1099000919121363032) (lf 1990887) (lf 1990887))) (node (node (lf 11342585993) (lf 3408249) (lf 9002947954557074407474) (lf 11342585993)) (node (lf 7046766631) (lf 8043708243428550230044) (lf 7046766631) (lf 7046766631)) (node (lf 8781650092016033906830) (lf 891817739512496148) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7718199347) (lf 7674737322161552801800) (lf 7718199347) (lf 7718199347))) (node (node (lf 7674566190327676371080) (lf 963877533915988008) (lf 7969939304621831503942) (lf 7674566190327676371080)) (node (lf 4362461201) (lf 1116994970222805036) (lf 4362461201) (lf 4362461201)) (node (lf 134705007206611) (lf 990883183862710310) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389615707) (lf 7674737324360576057356) (lf 8389615707) (lf 8389615707))) (node (node (lf 118757994446996) (lf 1116999922857476160) (lf 118757994446996) (lf 118757994446996)) (node (lf 67624059232307) (lf 1008908579434659898) (lf 67624059232307) (lf 67624059232307)) (node (lf 121510733439131) (lf 1004413780866187334) (lf 121510733439131) (lf 121510733439131)) (node (lf 3244301) (lf 9002902902068126203924) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3408207) (lf 8560262118987189125158) (lf 1204363)) (node (lf 1319057) (lf 9150449830861283524624) (lf 1319057) (lf 1319057)) (node (lf 729169) (lf 1098983321566609416) (lf 729169) (lf 729169)) (node (lf 7449927751) (lf 7674476113383164837896) (lf 7449927751) (lf 7449927751))) (node (node (lf 1155085) (lf 3441023) (lf 945864778902454328) (lf 1155085)) (node (lf 128104447385737) (lf 837761893560320040) (lf 128104447385737) (lf 128104447385737)) (node (lf 1728595) (lf 1044940126843371540) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798484) (lf 9003056017858387312648) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013723795) (lf 116561319460908) (lf 8560262138778398425162) (lf 12013723795)) (node (lf 12550824083) (lf 1008922871206674476) (lf 12550824083) (lf 12550824083)) (node (lf 47834326425623) (lf 1098983323848310826) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056887) (lf 8560280119092047478796) (lf 1056887) (lf 1056887))) (node (node (lf 14698111115) (lf 1008922877850550356) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 8265096221399022469198) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057749) (lf 1099000917913403462) (lf 68725987057749) (lf 68725987057749)) (node (lf 3440927) (lf 9003056024455457079316) (lf 3440927) (lf 3440927)))) (node (node (node (lf 303109) (lf 3211609) (lf 8560136020396645777450) (lf 303109)) (node (lf 10773348923201055662114) (lf 9150593946049359642640) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 14698537163) (lf 846753702135431180) (lf 14698537163) (lf 14698537163)) (node (lf 13282196222757368004648) (lf 7674584199774221926408) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10537246853) (lf 954870333050617872) (lf 990910671452045368) (lf 10537246853)) (node (lf 102266058326154) (lf 783718702461075496) (lf 102266058326154) (lf 102266058326154)) (node (lf 120410819158163) (lf 909832139095752740) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880279) (lf 8117306059743079727116) (lf 16577880279) (lf 16577880279))) (node (node (lf 14295408787) (lf 927848737299611694) (lf 8560280157574954451026) (lf 14295408787)) (node (lf 16443023509) (lf 7896071250339426730030) (lf 16443023509) (lf 16443023509)) (node (lf 9076798001593970114710) (lf 1098983324385181746) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056383) (lf 765693304271880212) (lf 2056383) (lf 2056383))) (node (node (lf 86322065875085) (lf 136352529088632) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685107357) (lf 9150566961834990714964) (lf 12685107357) (lf 12685107357)) (node (lf 794719) (lf 972891874627551295) (lf 794719) (lf 794719)) (node (lf 3326251) (lf 9002812838871671652388) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 8560280135584721895466) (lf 13355786375)) (node (lf 127005875314855) (lf 85770228826140) (lf 127005875314855) (lf 127005875314855)) (node (lf 61028197556295) (lf 1044957718492545036) (lf 61028197556295) (lf 61028197556295)) (node (lf 1958095) (lf 9002812823478508863496) (lf 1958095) (lf 1958095))) (node (node (lf 13892706439) (lf 963877533110681628) (lf 8560235109484052758588) (lf 13892706439)) (node (lf 7449468967) (lf 837765192095219756) (lf 7449468967) (lf 7449468967)) (node (lf 64327672045651) (lf 1099000915631702052) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445145505848) (lf 8560090967907697573900) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1499287) (lf 1116999922186387510) (lf 1499287) (lf 1499287)) (node (lf 855784546461073558) (lf 9150539923744552026166) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272279) (lf 134155384815672) (lf 15101272279) (lf 15101272279)) (node (lf 17249018049) (lf 972858889278521364) (lf 17249018049) (lf 17249018049))) (node (node (lf 778273) (lf 783705503087034384) (lf 778273) (lf 778273)) (node (lf 96718788228421268288241696) (lf 630578720997998600) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 123709890961569) (lf 990907379560972370) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211577) (lf 8117459195324550135844) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 155655) (lf 3342661) (lf 1044926379994841126) (lf 155655)) (node (lf 8191210140627507527822) (lf 783705508321542160) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127007486173319) (lf 936853734980976648) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990819) (lf 1098999263142838335) (lf 1990819) (lf 1990819))) (node (node (lf 5033271307) (lf 3539321) (lf 8117540267814424346674) (lf 5033271307)) (node (lf 2751766537) (lf 8043735265026314502172) (lf 2751766537) (lf 2751766537)) (node (lf 53331750412305) (lf 1004413777510744084) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662515) (lf 8560181037701221892104) (lf 16443662515) (lf 16443662515))) (node (node (lf 936836693155217544) (lf 107213659013160) (lf 8560262136579375169606) (lf 936836693155217544)) (node (lf 4362412049) (lf 963875879145439276) (lf 4362412049) (lf 4362412049)) (node (lf 121510599237781) (lf 1044957720237375526) (lf 121510599237781) (lf 121510599237781)) (node (lf 16846315739) (lf 9002902897670079692812) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 963883583041880142) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 927847084676726848) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675210) (lf 945864786217418822) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3457297) (lf 7748569341049868779540) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597587) (lf 3162451) (lf 7748434245155675324458) (lf 1597587)) (node (lf 15100813457) (lf 8043708236831480463376) (lf 15100813457) (lf 15100813457)) (node (lf 729097) (lf 666609717040283660) (lf 729097) (lf 729097)) (node (lf 16577798375) (lf 666607515399782408) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740957921293) (lf 116561319460899) (lf 1098987168514752568) (lf 24740957921293)) (node (lf 127554691580040) (lf 963862685005742120) (lf 127554691580040) (lf 127554691580040)) (node (lf 50033483997203) (lf 1098959680724262932) (lf 50033483997203) (lf 50033483997203)) (node (lf 16443662549) (lf 7305577262904345001996) (lf 16443662549) (lf 16443662549))) (node (node (lf 14161436819) (lf 123151745122339) (lf 9003056054142271029322) (lf 14161436819)) (node (lf 133602945163411) (lf 1117010363385823276) (lf 133602945163411) (lf 133602945163411)) (node (lf 103367511432038939215052822) (lf 1004411580500721714) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1007711) (lf 7305649324896429572116) (lf 1007711) (lf 1007711))) (node (node (lf 51129237069837) (lf 1008923975214694486) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026781) (lf 9150548944137946316878) (lf 35738222026781) (lf 35738222026781)) (node (lf 12839492374438441861204) (lf 972888583004946506) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3195173) (lf 8560036937906308562980) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3490139) (lf 8117459198623085019178) (lf 10000375941)) (node (lf 11342749829) (lf 7084306414808068325404) (lf 11342749829) (lf 11342749829)) (node (lf 981897982089117834) (lf 909832137485139980) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712016041) (lf 747672308692598792) (lf 16712016041) (lf 16712016041))) (node (node (lf 3154255887) (lf 1008913528579162128) (lf 1098999263142838328) (lf 3154255887)) (node (lf 3020251149) (lf 7822257249148155150376) (lf 3020251149) (lf 3020251149)) (node (lf 133605092909203) (lf 936838888822538276) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577650871) (lf 7969741114352389636108) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286293) (lf 981891932828155950) (lf 9003002018643323879512) (lf 1286293)) (node (lf 134152365310100) (lf 864786794288775214) (lf 134152365310100) (lf 134152365310100)) (node (lf 6510288983) (lf 108864469516344) (lf 6510288983) (lf 6510288983)) (node (lf 1958111) (lf 8560054943508725055508) (lf 1958111) (lf 1958111))) (node (node (lf 103914386137229) (lf 7822122127965194256400) (lf 103914386137229) (lf 103914386137229)) (node (lf 532543) (lf 1117009264142909524) (lf 532543) (lf 532543)) (node (lf 1843423) (lf 990906273405468735) (lf 1843423) (lf 1843423)) (node (lf 3211569) (lf 945846087204667428) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 945853783786061874) (lf 13355901063)) (node (lf 6715398561535624495238) (lf 7084387479601361141788) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 100949364644900102929465358) (lf 738671709124853780) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 945830694041878536) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973581) (lf 1116999920441557020) (lf 9002983988851651575868) (lf 1140973581)) (node (lf 131403384971431) (lf 963865983540641836) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158293) (lf 860290894061338662) (lf 64327135158293) (lf 64327135158293)) (node (lf 141303956283625) (lf 936825693676175372) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282159239) (lf 954870335869190202) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 8265123229802647207990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711950553) (lf 936853738470637628) (lf 16711950553) (lf 16711950553)) (node (lf 3162371) (lf 7305757411287486660628) (lf 3162371) (lf 3162371))) (node (node (lf 188431) (lf 927820693310373904) (lf 188431) (lf 188431)) (node (lf 1630403) (lf 1004384089891045384) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005191840) (lf 1044950569250971730) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3391803) (lf 7969930278730879074340) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 8117459196424061763622) (lf 1138821)) (node (lf 6509830173) (lf 8264961079325340647440) (lf 6509830173) (lf 6509830173)) (node (lf 1035945575395639430) (lf 945830694914506760) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 860261) (lf 1099005865245966440) (lf 860261) (lf 860261))) (node (node (lf 11476770955) (lf 3391869) (lf 9003056040948131495986) (lf 11476770955)) (node (lf 57727112224777) (lf 8043744272225569259548) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448465) (lf 945860935041040404) (lf 14027448465) (lf 14027448465)) (node (lf 16846315699) (lf 8117504215927661133832) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 107214597963820) (lf 9003056051943247773766) (lf 5570207763)) (node (lf 1466419) (lf 105561438289964) (lf 1466419) (lf 1466419)) (node (lf 990910679573217428) (lf 860290894329774122) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 68727329235005) (lf 8117504218126684389388) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107389979) (lf 1117005968225271886) (lf 6107389979) (lf 6107389979)) (node (lf 103916399583387) (lf 8043744292016778559552) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956382669815962) (lf 1004421477447696454) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293461) (lf 9002947938064399990804) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409359877) (lf 3293523) (lf 846770192461004842) (lf 1409359877)) (node (lf 352291) (lf 8043735258429244735504) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 860278797688422412) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 7748299118475156291592) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887652997285959254020) (lf 107212047745040) (lf 972891874627551288) (lf 9887652997285959254020)) (node (lf 58827026571307) (lf 92367298592808) (lf 58827026571307) (lf 58827026571307)) (node (lf 12470404365078758055954) (lf 860285396368900132) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 8121147507) (lf 9002677717688710758412) (lf 8121147507) (lf 8121147507))) (node (node (lf 1243008891726479364) (lf 136352529055788) (lf 8117540284307098763344) (lf 1243008891726479364)) (node (lf 12685041813) (lf 1117015860944044076) (lf 12685041813) (lf 12685041813)) (node (lf 135804250415303) (lf 1004418177570586674) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105595) (lf 8560027921910960783380) (lf 2105595) (lf 2105595))) (node (node (lf 51129237020685) (lf 1008926174237950042) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570860061) (lf 981897976786665550) (lf 68723570860061) (lf 68723570860061)) (node (lf 14832853205) (lf 1044946177043005514) (lf 14832853205) (lf 14832853205)) (node (lf 3326245) (lf 7674611236765148987428) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3244381) (lf 8117504234619358806058) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 837755296490553372) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1810641) (lf 945832893937762316) (lf 1810641) (lf 1810641)) (node (lf 8255266859) (lf 7305676339897124077576) (lf 8255266859) (lf 8255266859))) (node (node (lf 5301985295) (lf 107212853051420) (lf 8560181066288524214332) (lf 5301985295)) (node (lf 4094009381) (lf 8265006128515753967656) (lf 4094009381) (lf 4094009381)) (node (lf 8929188018558074372242) (lf 972882533879054372) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 70926621122665) (lf 6936741460621285212172) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1745045) (lf 95668451377198) (lf 1745045) (lf 1745045)) (node (lf 31339772796967) (lf 7084387493895012302902) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526963769429) (lf 115461539381304) (lf 66526963769429) (lf 66526963769429)) (node (lf 8658067577) (lf 7748434233061047418900) (lf 8658067577) (lf 8658067577))) (node (node (lf 6936696433977169445004) (lf 756683905188560912) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1581247) (lf 9150593984532266614870) (lf 1581247) (lf 1581247)) (node (lf 1843297) (lf 1044949475577888848) (lf 1843297) (lf 1843297)) (node (lf 3227955) (lf 7453331372673524531236) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2751602697) (lf 3285391) (lf 7969840214434912895026) (lf 2751602697)) (node (lf 8486322024707295297670) (lf 837755300919853084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912858267791) (lf 1004393986301149204) (lf 114912858267791) (lf 114912858267791)) (node (lf 2105577) (lf 7305757404690416893960) (lf 2105577) (lf 2105577))) (node (node (lf 5435957257) (lf 783718705078321192) (lf 7674755370644922777670) (lf 5435957257)) (node (lf 1071961176664260750) (lf 864791188308672556) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5973385237) (lf 1004413778718703654) (lf 5973385237) (lf 5973385237)) (node (lf 9445854497302812360920) (lf 7305757406889440149516) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14563860629) (lf 1116999922454822970) (lf 14563860629) (lf 14563860629)) (node (lf 66524816023593) (lf 8265006138411358617658) (lf 66524816023593) (lf 66524816023593)) (node (lf 67626206978131) (lf 1004418178241675324) (lf 67626206978131) (lf 67626206978131)) (node (lf 3285391) (lf 8117414150532183326740) (lf 3285391) (lf 3285391))) (node (node (lf 1319055) (lf 1008885487811002384) (lf 1319055) (lf 1319055)) (node (lf 696325) (lf 860278797419986952) (lf 696325) (lf 696325)) (node (lf 876645) (lf 990910678095855704) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 9002956954059747770404) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3260747) (lf 9002947947960004640806) (lf 1138823)) (node (lf 1319069) (lf 7822284257551779889168) (lf 1319069) (lf 1319069)) (node (lf 860231) (lf 1004423672310235144) (lf 860231) (lf 860231)) (node (lf 827429) (lf 6272523563778688778248) (lf 827429) (lf 827429))) (node (node (lf 11476885643) (lf 3539325) (lf 1044938474622779448) (lf 11476885643)) (node (lf 57728185999369) (lf 981870488995971100) (lf 57728185999369) (lf 57728185999369)) (node (lf 1843409) (lf 972858889748545556) (lf 1843409) (lf 1843409)) (node (lf 68727597867123) (lf 8117540244724680163336) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10134659219) (lf 107215269134380) (lf 7969939306820854759498) (lf 10134659219)) (node (lf 11289920815357025861650) (lf 1117005965339246636) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1761367) (lf 972882534281707562) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227422780) (lf 9002956940865608237068) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14698127515) (lf 981901277938794580) (lf 14698127515) (lf 14698127515)) (node (lf 138001260044443) (lf 1008911877969543232) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555816989) (lf 1044943978019749958) (lf 53332555816989) (lf 53332555816989)) (node (lf 3473693) (lf 8117540251321749930004) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 7305757423382114566186) (lf 2483134469)) (node (lf 1400995) (lf 8265105194513416765456) (lf 1400995) (lf 1400995)) (node (lf 1486237360290619402) (lf 860285394758287372) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 9076870068535266164902) (lf 6272631650169745866760) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10537246859) (lf 878304191582781456) (lf 972892974139195448) (lf 10537246859)) (node (lf 90068884532266470469812234) (lf 7822203205952626606120) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410953392339) (lf 860290893927120932) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130803) (lf 7305649320498383061004) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182981046450943836164) (lf 878304193596047406) (lf 9003056057440805912656) (lf 10182981046450943836164)) (node (lf 16443138197) (lf 7822239238048180518958) (lf 16443138197) (lf 16443138197)) (node (lf 9076798002144061571270) (lf 1004423675128807474) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105535) (lf 7748380189865518874644) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280084) (lf 1117015863829921888) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570745373) (lf 8043744303011894837332) (lf 68723570745373) (lf 68723570745373)) (node (lf 15101304989) (lf 1099000918181838922) (lf 15101304989) (lf 15101304989)) (node (lf 3162411) (lf 8560054952304818077732) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 9002956957358282653738) (lf 4765048839)) (node (lf 100617059377319) (lf 963856087935975452) (lf 100617059377319) (lf 100617059377319)) (node (lf 120960239353996) (lf 990868890211549196) (lf 120960239353996) (lf 120960239353996)) (node (lf 7449960527) (lf 7674647250169005228040) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892722831) (lf 878304192388087836) (lf 7969930291925018607676) (lf 13892722831)) (node (lf 11068316684945203691532) (lf 8265069178910537269288) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5973385299) (lf 1044940127917113380) (lf 5973385299) (lf 5973385299)) (node (lf 66527500640313) (lf 8560054939110678544396) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1237015) (lf 954870335600754742) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855654) (lf 7896134305132256542774) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509781) (lf 127556167467064) (lf 123709622509781) (lf 123709622509781)) (node (lf 8658034753) (lf 891794094777892884) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117414155484147122316) (lf 8043537100045640073232) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1581121) (lf 105015306608690) (lf 1581121) (lf 1581121)) (node (lf 106390194929471084095537184) (lf 1098992666073096272) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3359031) (lf 8117414159328276348964) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11342520455) (lf 3309941) (lf 9002902918560800620594) (lf 11342520455)) (node (lf 22542605918217) (lf 8265006121918684200988) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125297862) (lf 81368088772628) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140753462165712) (lf 7969840191345168711688) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 88520417976457) (lf 864783498371137576) (lf 7969930297422576746566) (lf 88520417976457)) (node (lf 4362461229) (lf 1116992771199516716) (lf 4362461229) (lf 4362461229)) (node (lf 7852433429) (lf 945860936248999974) (lf 7852433429) (lf 7852433429)) (node (lf 1153058410315186392) (lf 7969840193544191967244) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14563844233) (lf 963877535526600768) (lf 14563844233) (lf 14563844233)) (node (lf 1405189058732695592) (lf 8265069188806141919290) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 104576584825608357357961242) (lf 1044940129527726140) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211529) (lf 7748524305053594992660) (lf 3211529) (lf 3211529))) (node (node (lf 1269903) (lf 6862972500923845558288) (lf 1269903) (lf 1269903)) (node (lf 6912860231) (lf 122604673761288) (lf 6912860231) (lf 6912860231)) (node (lf 942187) (lf 1044957723592818776) (lf 942187) (lf 942187)) (node (lf 3506497) (lf 8560280132286187012132) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 891803990382542886) (lf 155653)) (node (lf 1826967) (lf 8043564121643404345360) (lf 1826967) (lf 1826967)) (node (lf 12027736550504854511622) (lf 1004411577682149384) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1892547) (lf 1044956072647655516) (lf 1892547) (lf 1892547))) (node (node (lf 756683911430455428) (lf 3424633) (lf 7969939293626715226162) (lf 756683911430455428)) (node (lf 31338833174537) (lf 8265069172313467502620) (lf 31338833174537) (lf 31338833174537)) (node (lf 1712209) (lf 891794096455729172) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 7748524298456525225992) (lf 16577896691) (lf 16577896691))) (node (node (lf 936828446616682632) (lf 981891932425502760) (lf 8117513257211776352326) (lf 936828446616682632)) (node (lf 4362444841) (lf 102262903357484) (lf 4362444841) (lf 4362444841)) (node (lf 121510330785941) (lf 1004423674323501094) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615675) (lf 7969885229540465754124) (lf 8389615675) (lf 8389615675))) (node (node (lf 118757323341960) (lf 105564056027200) (lf 118757323341960) (lf 118757323341960)) (node (lf 67624059232299) (lf 1116994970491748410) (lf 67624059232299) (lf 67624059232299)) (node (lf 138003407855819) (lf 936857586962661446) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293453) (lf 7748542319452104507412) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3440975) (lf 9002983976757023670310) (lf 1335435)) (node (lf 1581217) (lf 864770301614358544) (lf 1581217) (lf 1581217)) (node (lf 860241) (lf 1098953083654496264) (lf 860241) (lf 860241)) (node (lf 7986798663) (lf 7969624018563054534664) (lf 7986798663) (lf 7986798663))) (node (node (lf 15944059559947) (lf 3473791) (lf 972886377069330488) (lf 15944059559947)) (node (lf 92919873962120) (lf 864783491727196200) (lf 92919873962120) (lf 92919873962120)) (node (lf 50033618231379) (lf 1044916484390510612) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172250566740) (lf 6051198665889813790732) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14161207443) (lf 117658683621420) (lf 9002983996548232970314) (lf 14161207443)) (node (lf 16308986035) (lf 1117009263874179116) (lf 16308986035) (lf 16308986035)) (node (lf 103367511432038939215151174) (lf 105015306289202) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1056879) (lf 9003056020057410568204) (lf 1056879) (lf 1056879))) (node (node (lf 14698373275) (lf 1117009268907638868) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 9150539936938691559502) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555767837) (lf 936859779543466058) (lf 53332555767837) (lf 53332555767837)) (node (lf 3490079) (lf 747687701855387684) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3277145) (lf 9002857878166480322602) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 1116971880747565072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893197963) (lf 891817738975625228) (lf 13893197963) (lf 13893197963)) (node (lf 16712016103) (lf 7748371176069194350600) (lf 16712016103) (lf 16712016103))) (node (node (lf 702640716170477700) (lf 963877532305375248) (lf 1044953867785797688) (lf 702640716170477700)) (node (lf 837765199679471754) (lf 7084369471799921393704) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133604958691475) (lf 909817291058266148) (lf 133604958691475) (lf 133604958691475)) (node (lf 16577880247) (lf 8560027917512914272268) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312403) (lf 954870335063883822) (lf 9003002015344788996178) (lf 10537312403)) (node (lf 103366039732372) (lf 8043645202929371578414) (lf 103366039732372) (lf 103366039732372)) (node (lf 1777753) (lf 1099000916571226162) (lf 1777753) (lf 1777753)) (node (lf 2023663) (lf 6936741465019331723284) (lf 2023663) (lf 2023663))) (node (node (lf 103914386186381) (lf 702640709660016656) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559197) (lf 981901275321548884) (lf 12953559197) (lf 12953559197)) (node (lf 778331) (lf 972891881539829840) (lf 778331) (lf 778331)) (node (lf 3391789) (lf 846766893926121508) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 9003001993354556440618) (lf 11208351879)) (node (lf 100617059360903) (lf 7084333436405832597532) (lf 100617059360903) (lf 100617059360903)) (node (lf 43435743043599) (lf 1098983321835044876) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958063) (lf 846751500763332616) (lf 1958063) (lf 1958063))) (node (node (lf 13892968591) (lf 981870486713819164) (lf 9002956967253887303740) (lf 13892968591)) (node (lf 61026049810471) (lf 864786790262095916) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995624981) (lf 860280998456541222) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955257345633878072) (lf 9002812825677532119052) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1761431) (lf 107214598537270) (lf 1761431) (lf 1761431)) (node (lf 1107989974220161190) (lf 954863184882860086) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711885015) (lf 1004411581171810364) (lf 16711885015) (lf 16711885015)) (node (lf 2105569) (lf 990873288056438804) (lf 2105569) (lf 2105569))) (node (node (lf 221207) (lf 819734300642869264) (lf 221207) (lf 221207)) (node (lf 106115624304800) (lf 1004379691844468744) (lf 106115624304800) (lf 106115624304800)) (node (lf 123709622460577) (lf 990907373118521426) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277113) (lf 8560181053094384680996) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 7305757421183091310630) (lf 155659)) (node (lf 1318945) (lf 7084369458605781860368) (lf 1318945) (lf 1318945)) (node (lf 1035945575865442498) (lf 936823495659749384) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1597603) (lf 1098999268176199772) (lf 1597603) (lf 1597603))) (node (node (lf 5033517067) (lf 3187075) (lf 8560262125584258891826) (lf 5033517067)) (node (lf 7046766629) (lf 8265096193911231774748) (lf 7046766629) (lf 7046766629)) (node (lf 6510223377) (lf 936853735786283028) (lf 6510223377) (lf 6510223377)) (node (lf 16577880275) (lf 9002902895471056437256) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 95668450738220) (lf 9002983994349209714758) (lf 1204243)) (node (lf 1369129474180087848) (lf 981890277923356716) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 134704738771093) (lf 1098983323579875366) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846315707) (lf 8560199054298754662412) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946378251) (lf 981897981551394894) (lf 1946378251) (lf 1946378251)) (node (lf 94905178124558541550665754) (lf 8043735284817523802176) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8191345281055680184474) (lf 1004418178912763974) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3178773) (lf 7969930269934786052116) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3195219) (lf 7969795174040592597034) (lf 7158066364012550996100)) (node (lf 15101075617) (lf 8265069165716397735952) (lf 15101075617) (lf 15101075617)) (node (lf 860169) (lf 1004384090159480844) (lf 860169) (lf 860169)) (node (lf 15638257863) (lf 6936642379230459625480) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887580933094851559428) (lf 878287698908119056) (lf 972888576092618808) (lf 9887580933094851559428)) (node (lf 127554691563656) (lf 981877083783659560) (lf 127554691563656) (lf 127554691563656)) (node (lf 63228026216531) (lf 1099000914557960212) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712114389) (lf 7674512144379207122956) (lf 16712114389) (lf 16712114389))) (node (node (lf 7748434236364146507923) (lf 123156241842220) (lf 7969939310119389642832) (lf 7748434236364146507923)) (node (lf 133603213598867) (lf 117656066375724) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441748167) (lf 1004413779524010034) (lf 119311441748167) (lf 119311441748167)) (node (lf 974959) (lf 7674584206371291693076) (lf 974959) (lf 974959))) (node (node (lf 18143888187405) (lf 1008923977362178134) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723839311931) (lf 963883578277150798) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839366271999406669852) (lf 972888576562495562) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3227941) (lf 765702100364902436) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3539291) (lf 8560181056392919564330) (lf 11074117765)) (node (lf 92370051022980) (lf 756690507627036700) (lf 92370051022980) (lf 92370051022980)) (node (lf 1712331) (lf 909804096918732812) (lf 1712331) (lf 1712331)) (node (lf 136355080093864) (lf 6936723444023752441864) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 5301739535) (lf 1116999919636250640) (lf 7674737350748855124028) (lf 5301739535)) (node (lf 33538124898341) (lf 7600923341861002149928) (lf 33538124898341) (lf 33538124898341)) (node (lf 133605361344659) (lf 1004417077119418404) (lf 133605361344659) (lf 133605361344659)) (node (lf 9150697582724241866934) (lf 8560036924712169029644) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14295474325) (lf 1008901984982138926) (lf 9003056061838852423768) (lf 14295474325)) (node (lf 1098981675118133396) (lf 8265069182209072152622) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 66526963769431) (lf 122608834625592) (lf 66526963769431) (lf 66526963769431)) (node (lf 1958079) (lf 9002776801278559600660) (lf 1958079) (lf 1958079))) (node (node (lf 121506572181645) (lf 8043483056850111528976) (lf 121506572181645) (lf 121506572181645)) (node (lf 516155) (lf 8265123247394833252438) (lf 516155) (lf 516155)) (node (lf 1827035) (lf 990906280049344592) (lf 1827035) (lf 1827035)) (node (lf 3244337) (lf 972867685371543588) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 972875381952938034) (lf 13356032135)) (node (lf 8486322024707362447522) (lf 7600896313666168111132) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100949364644900102929432590) (lf 1004392886789505044) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958121) (lf 972852292208754696) (lf 1958121) (lf 1958121))) (node (node (lf 1140957193) (lf 107212853706780) (lf 8560280145480326545468) (lf 1140957193)) (node (lf 131403384971407) (lf 1008901980485435436) (lf 131403384971407) (lf 131403384971407)) (node (lf 6241853525) (lf 891817740720455718) (lf 6241853525) (lf 6241853525)) (node (lf 141303956283609) (lf 972854491232010252) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14429642887) (lf 963877535123947578) (lf 14429642887) (lf 14429642887)) (node (lf 35737953558569) (lf 9150593966940080570422) (lf 35737953558569) (lf 35737953558569)) (node (lf 1117015867454570708) (lf 936852082962071612) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3187075) (lf 7453331363877431509012) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572614215221262) (lf 954842291477250064) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 860277697908342792) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005126304) (lf 1044957723190165586) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3506491) (lf 8560226089090658467876) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 7969930279830390702118) (lf 1204357)) (node (lf 4362346513) (lf 819734305340571664) (lf 4362346513) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 1004418174752014344) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258149) (lf 1099005860212703327) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3416479) (lf 936852081955274808) (lf 13624254603)) (node (lf 3825541129) (lf 8265105201110486532124) (lf 3825541129) (lf 3825541129)) (node (lf 15101206735) (lf 945837291984273428) (lf 15101206735) (lf 15101206735)) (node (lf 16309182643) (lf 8560226073697495678984) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422773267) (lf 102265520603180) (lf 8117504252211544850506) (lf 3422773267)) (node (lf 11289668611578869858322) (lf 954876376337989676) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1098997070630109332) (lf 936853737262678058) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 14020102025499227619420) (lf 8560226075896518934540) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10537361555) (lf 1117005970372755534) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393259) (lf 8265105220901695832128) (lf 138001394393259) (lf 138001394393259)) (node (lf 1810525) (lf 990900782491205702) (lf 1810525) (lf 1810525)) (node (lf 3326229) (lf 7969939277134040809492) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483101701) (lf 3342675) (lf 936842186350592042) (lf 2483101701)) (node (lf 417827) (lf 8265096187314162008080) (lf 417827) (lf 417827)) (node (lf 58829979639883) (lf 1004393985764278284) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781959) (lf 8559955857719852957704) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887652997286160605188) (lf 783715955024183312) (lf 990906273405468728) (lf 9887652997286160605188)) (node (lf 32438747488267) (lf 6862972514117985091624) (lf 32438747488267) (lf 32438747488267)) (node (lf 12470512451469814947858) (lf 1004400584444756004) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 8121147479) (lf 6272631652368769122316) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046450943836164) (lf 10939760684) (lf 8560262142076933308496) (lf 10182981046450943836164)) (node (lf 16443220147) (lf 123153624596524) (lf 16443220147) (lf 16443220147)) (node (lf 119311441649815) (lf 972882534818578482) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105591) (lf 9002749779680795328532) (lf 2105591) (lf 2105591))) (node (node (lf 51131384569877) (lf 1008926176385433690) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221912093) (lf 9150593980134220103758) (lf 35738221912093) (lf 35738221912093)) (node (lf 121510733455517) (lf 1044946171204460618) (lf 121510733455517) (lf 121510733455517)) (node (lf 3162407) (lf 7748398213060121411620) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3277149) (lf 8560226092389193351210) (lf 2617319431)) (node (lf 88859811120685952419553314) (lf 864776894657429532) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 14832771213) (lf 972882532268441612) (lf 14832771213) (lf 14832771213)) (node (lf 7181262891) (lf 7674611221371986198536) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731956875) (lf 783715955829489692) (lf 9002902924058358759484) (lf 9731956875)) (node (lf 3020201997) (lf 9150449844055423057960) (lf 3020201997) (lf 3020201997)) (node (lf 8929206032956583854226) (lf 990896932388569124) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528306077785) (lf 7305676342096147333132) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537312389) (lf 107214061666350) (lf 10537312389) (lf 10537312389)) (node (lf 31339772698647) (lf 7822257256844736544822) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120901717) (lf 118760074313784) (lf 8120901717) (lf 8120901717)) (node (lf 8658067553) (lf 8560090972305744085012) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117288054694580748428) (lf 6420223621556246741008) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564859) (lf 1008923972597448790) (lf 1564859) (lf 1564859)) (node (lf 53332555800657) (lf 1044949469739343952) (lf 53332555800657) (lf 53332555800657)) (node (lf 3277107) (lf 7674692301558441803812) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9740061023700435124228) (lf 3482023) (lf 8560136024794692288562) (lf 9740061023700435124228)) (node (lf 1384489) (lf 7600923335263932383260) (lf 1384489) (lf 1384489)) (node (lf 131405532717255) (lf 860280997248581652) (lf 131405532717255) (lf 131405532717255)) (node (lf 1908945) (lf 7453331357280361742344) (lf 1908945) (lf 1908945))) (node (node (lf 82209907356971112272592904) (lf 878297596123529256) (lf 7969903275824812474438) (lf 82209907356971112272592904)) (node (lf 1071961176664227982) (lf 927841584031383596) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852499029) (lf 936853736994242598) (lf 7852499029) (lf 7852499029)) (node (lf 1153058410315284712) (lf 7453331359479384997900) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14563860617) (lf 107214866972730) (lf 14563860617) (lf 14563860617)) (node (lf 1405158271937331240) (lf 9150449853951027707962) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 67626072694859) (lf 972882535489667132) (lf 67626072694859) (lf 67626072694859)) (node (lf 3318163) (lf 8560136008302017871892) (lf 3318163) (lf 3318163))) (node (node (lf 1564833) (lf 1116971880478507024) (lf 1564833) (lf 1564833)) (node (lf 178127595274244) (lf 1004393985495842824) (lf 178127595274244) (lf 178127595274244)) (node (lf 942181) (lf 990910671653404760) (lf 942181) (lf 942181)) (node (lf 3375425) (lf 8117540260117842952228) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 7969939287029645459494) (lf 1204359)) (node (lf 10805813393) (lf 7896071233846752313360) (lf 10805813393) (lf 10805813393)) (node (lf 581641) (lf 1044940126038065160) (lf 581641) (lf 581641)) (node (lf 1892455) (lf 630578718380752904) (lf 1892455) (lf 1892455))) (node (node (lf 13624369291) (lf 3359103) (lf 1098981670956531768) (lf 13624369291)) (node (lf 92919941079177) (lf 1008892086760243228) (lf 92919941079177) (lf 92919941079177)) (node (lf 15101206673) (lf 990896931314827284) (lf 15101206673) (lf 15101206673)) (node (lf 68727597867109) (lf 8560262102494514708488) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10403094675) (lf 113260637044780) (lf 8117513259410799607882) (lf 10403094675)) (node (lf 12550856883) (lf 113258019799084) (lf 12550856883) (lf 12550856883)) (node (lf 48934106587207) (lf 990896932791222314) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020088513050675216444) (lf 8117540246923703418892) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 12550627475) (lf 981901280086278228) (lf 12550627475) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 1116998269026631744) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718605909) (lf 1044943972181205062) (lf 68725718605909) (lf 68725718605909)) (node (lf 3490077) (lf 9002983966861419020308) (lf 3490077) (lf 3490077)))) (node (node (node (lf 106501) (lf 3473751) (lf 7674692304856976687146) (lf 106501)) (node (lf 1466531) (lf 8265123208911926280208) (lf 1466531) (lf 1466531)) (node (lf 1486246156383641610) (lf 801717705861644300) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1908841) (lf 738665109437841416) (lf 1908841) (lf 1908841))) (node (node (lf 86321394720901) (lf 864780748316999696) (lf 990907372917112888) (lf 86321394720901)) (node (lf 102816082649227) (lf 7895990182247599030312) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605092925651) (lf 846766896274964516) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712130791) (lf 7674584201973245181964) (lf 16712130791) (lf 16712130791))) (node (node (lf 1243039678521843716) (lf 864786790262095907) (lf 8117540285406610391122) (lf 1243039678521843716)) (node (lf 12684927125) (lf 7084387489496965791790) (lf 12684927125) (lf 12684927125)) (node (lf 8191327264458147414166) (lf 1044940128856637490) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056439) (lf 7969741118750436147220) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280076) (lf 1117015865977405536) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11658630518499585654812) (lf 8265105231896812109908) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 14832803997) (lf 945870283775557712) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 9002776810074652622884) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 8117540263416377835562) (lf 9597689991)) (node (lf 96218610196615) (lf 981870486713892892) (lf 96218610196615) (lf 96218610196615)) (node (lf 1695823) (lf 1004423672578670604) (lf 1695823) (lf 1695823)) (node (lf 7449927759) (lf 7748434226463977652232) (lf 7449927759) (lf 7449927759))) (node (node (lf 11745222795) (lf 878307490923020316) (lf 8117504244514963456060) (lf 11745222795)) (node (lf 1433647) (lf 8265105207707556298792) (lf 1433647) (lf 1433647)) (node (lf 64327403610195) (lf 1044925280483532836) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643749955258445950943320) (lf 6936777489418304241676) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5838921751) (lf 963877534855512118) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407855638) (lf 8265069186607118663734) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136903762043093) (lf 127550328922168) (lf 136903762043093) (lf 136903762043093)) (node (lf 8657838145) (lf 909808493555810324) (lf 8657838145) (lf 8657838145))) (node (node (lf 8117414157133615890572) (lf 8264898028930557345808) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4362575929) (lf 12818571320) (lf 4362575929) (lf 4362575929)) (node (lf 106390194929471084095471648) (lf 1099000918584492112) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3424567) (lf 8560136017098110894116) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9731907717) (lf 3342709) (lf 9002920932959310135346) (lf 9731907717)) (node (lf 57727112241189) (lf 9150449837458353291292) (lf 57727112241189) (lf 57727112241189)) (node (lf 8191291231262545068174) (lf 105013293023252) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1990771) (lf 8117414143935113560072) (lf 1990771) (lf 1990771))) (node (node (lf 114908697043081) (lf 878307491728326696) (lf 8117504250012521594950) (lf 114908697043081)) (node (lf 3154485265) (lf 864793387331960876) (lf 3154485265) (lf 3154485265)) (node (lf 121510599237843) (lf 972882534013272102) (lf 121510599237843) (lf 121510599237843)) (node (lf 1153058410180968664) (lf 8117414146134136815628) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 14563942537) (lf 981891934036115520) (lf 14563942537) (lf 14563942537)) (node (lf 1531963) (lf 8265096210403906191418) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357895706) (lf 1098983325056270396) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3293449) (lf 7969885233938512265236) (lf 3293449) (lf 3293449))) (node (node (lf 1564827) (lf 7084333429808762830864) (lf 1564827) (lf 1564827)) (node (lf 5302181895) (lf 860290892048072712) (lf 5302181895) (lf 5302181895)) (node (lf 876579) (lf 1098997064119550015) (lf 876579) (lf 876579)) (node (lf 3522881) (lf 9003056033251550101540) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286725) (lf 3260741) (lf 936839987327336486) (lf 286725)) (node (lf 1564815) (lf 8264925050528321617936) (lf 1564815) (lf 1564815)) (node (lf 127008023109831) (lf 909801897895477256) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892515) (lf 1044956066809110620) (lf 1892515) (lf 1892515))) (node (node (lf 1138699) (lf 3449251) (lf 8560235103986494619698) (lf 1138699)) (node (lf 57728185999399) (lf 9150512887853136592924) (lf 57728185999399) (lf 57728185999399)) (node (lf 6510223439) (lf 1004411578487455764) (lf 6510223439) (lf 6510223439)) (node (lf 16846332147) (lf 7969885227341442498568) (lf 16846332147) (lf 16846332147))) (node (node (lf 936836693155233932) (lf 1008913530189774888) (lf 9002956972751445442630) (lf 936836693155233932)) (node (lf 3020234769) (lf 927847081589604396) (lf 3020234769) (lf 3020234769)) (node (lf 134704470319253) (lf 1044940128051331110) (lf 134704470319253) (lf 134704470319253)) (node (lf 8255332443) (lf 8117459182130410602508) (lf 8255332443) (lf 8255332443))) (node (node (lf 118757994446984) (lf 107215269625920) (lf 118757994446984) (lf 118757994446984)) (node (lf 32439015923739) (lf 7896134310629814681664) (lf 32439015923739) (lf 32439015923739)) (node (lf 120410684874907) (lf 936857580520210502) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 7969903248337021779988) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3457359) (lf 8560280133385698639910) (lf 1597579)) (node (lf 1843361) (lf 7822347307946563190800) (lf 1843361) (lf 1843361)) (node (lf 663561) (lf 1099000913752653832) (lf 663561) (lf 663561)) (node (lf 6912794663) (lf 8117197971152999383048) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740152582155) (lf 3506559) (lf 990900775847247928) (lf 24740152582155)) (node (lf 127554691580068) (lf 927833887449907240) (lf 127554691580068) (lf 127554691580068)) (node (lf 47834460741651) (lf 1044957719029415956) (lf 47834460741651) (lf 47834460741651)) (node (lf 136905641320661) (lf 666609714423037964) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12013756563) (lf 117660831105068) (lf 8560280153176907939914) (lf 12013756563)) (node (lf 16308920467) (lf 116556554731564) (lf 16308920467) (lf 16308920467)) (node (lf 103366625961301253300994070) (lf 860290894866645042) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1056863) (lf 738671706507608084) (lf 1056863) (lf 1056863))) (node (node (lf 8043618171440365453450) (lf 116561319788628) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548349) (lf 8043744299713359953998) (lf 1548349) (lf 1548349)) (node (lf 68725987057693) (lf 945866978798223434) (lf 68725987057693) (lf 68725987057693)) (node (lf 3522847) (lf 7674593222366639472676) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 7674737340853250474026) (lf 10000343173)) (node (lf 10773348921001831055364) (lf 756690502258327580) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14698504331) (lf 891789698409218060) (lf 14698504331) (lf 14698504331)) (node (lf 15638257833) (lf 7969732104954111623176) (lf 15638257833) (lf 15638257833))) (node (node (lf 1171471) (lf 981891930814890000) (lf 1098997064119550008) (lf 1171471)) (node (lf 3020251173) (lf 7822239234749645635624) (lf 3020251173) (lf 3020251173)) (node (lf 133605361377491) (lf 1004413778584485924) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 6936723446222775697420) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525670547) (lf 963877534318641198) (lf 9003056058540317540434) (lf 117108525670547)) (node (lf 134153036513444) (lf 8265006131814288850990) (lf 134153036513444) (lf 134153036513444)) (node (lf 53332287348821) (lf 105015977410616) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023647) (lf 7305676346494193844244) (lf 2023647) (lf 2023647))) (node (node (lf 88521223348365) (lf 6420169578360718196752) (lf 88521223348365) (lf 88521223348365)) (node (lf 105565801365660) (lf 9150593983432754987092) (lf 105565801365660) (lf 105565801365660)) (node (lf 778327) (lf 972891875097378896) (lf 778327) (lf 778327)) (node (lf 3359023) (lf 891802890870915108) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 9003056036550084984874) (lf 13355835527)) (node (lf 127005875364007) (lf 7822239228152575868956) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556239) (lf 1098955282677751820) (lf 61028197556239) (lf 61028197556239)) (node (lf 16040911055) (lf 891787497708126216) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842263877932630150) (lf 981891931620196380) (lf 8117540273311982485564) (lf 7600842263877932630150)) (node (lf 91277957943849737030778894) (lf 927837185984806956) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7852433491) (lf 860285396503117862) (lf 7852433491) (lf 7852433491)) (node (lf 136905775554793) (lf 846753699786588172) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159251) (lf 878307492936286266) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220161174) (lf 8043744286519220420662) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272277) (lf 909830485197799484) (lf 15101272277) (lf 15101272277)) (node (lf 2105537) (lf 1044916484390191124) (lf 2105537) (lf 2105537))) (node (node (lf 221199) (lf 837748699420786704) (lf 221199) (lf 221199)) (node (lf 1153027620231151776) (lf 860268901815189512) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 9445746397716005191888) (lf 1004423677276291154) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3326265) (lf 9002902910864219226148) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 9518673074317735018500) (lf 3211591) (lf 7969840207837843128358) (lf 9518673074317735018500)) (node (lf 2214830097) (lf 7822239221555506102288) (lf 2214830097) (lf 2214830097)) (node (lf 963883583311200390) (lf 1004417075240370184) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 133056343589026) (lf 1098999263142862940) (lf 133056343589026) (lf 133056343589026))) (node (node (lf 9597722763) (lf 3219847) (lf 9002983983354093436978) (lf 9597722763)) (node (lf 31338833158153) (lf 9150539909450900865052) (lf 31338833158153) (lf 31338833158153)) (node (lf 15101206735) (lf 936830092729516052) (lf 15101206735) (lf 15101206735)) (node (lf 16577880243) (lf 7748569334452799012872) (lf 16577880243) (lf 16577880243))) (node (node (lf 1543675923) (lf 107214061027372) (lf 8560280150977884684358) (lf 1543675923)) (node (lf 1369119578441187344) (lf 1008911876090232876) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 134705007206549) (lf 860285396771553322) (lf 134705007206549) (lf 134705007206549)) (node (lf 16846119099) (lf 7748569336651822268428) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959660571) (lf 1008919577168183374) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550600218) (lf 8265096213702441074752) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675162) (lf 972886383981690950) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227925) (lf 8117504222524730900500) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1089541) (lf 3227987) (lf 8560090984400371990570) (lf 1089541)) (node (lf 303139) (lf 927820696397660176) (lf 303139) (lf 303139)) (node (lf 7047159889) (lf 860277698176778252) (lf 7047159889) (lf 7047159889)) (node (lf 15638257831) (lf 7305577260705321746440) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887652990688889487364) (lf 878294295977984016) (lf 1044946171204288568) (lf 9887652990688889487364)) (node (lf 1400875) (lf 1008898681950535720) (lf 1400875) (lf 1400875)) (node (lf 50033618214931) (lf 860278799299035172) (lf 50033618214931) (lf 50033618214931)) (node (lf 136355885498580) (lf 7969660049559096819724) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 1220629) (lf 123158389325868) (lf 8117513262709334491216) (lf 1220629)) (node (lf 8929061901273685835922) (lf 1008926169741606956) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415315) (lf 936846585403932722) (lf 135804250415315) (lf 135804250415315)) (node (lf 974943) (lf 7748371182666264117268) (lf 974943) (lf 974943))) (node (node (lf 51129505521677) (lf 1117010368419266646) (lf 51129505521677) (lf 51129505521677)) (node (lf 33539064438813) (lf 8265123242996786741326) (lf 33539064438813) (lf 33539064438813)) (node (lf 15101305051) (lf 990902975072010314) (lf 15101305051) (lf 15101305051)) (node (lf 3260709) (lf 6936741473815424745508) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074183301) (lf 3178845) (lf 9002902914162754109482) (lf 11074183301)) (node (lf 1368103) (lf 783712100156801052) (lf 1368103) (lf 1368103)) (node (lf 1810635) (lf 936825694683004940) (lf 1810635) (lf 1810635)) (node (lf 7449960523) (lf 8560036922513145774088) (lf 7449960523) (lf 7449960523))) (node (node (lf 5301723147) (lf 107212048400400) (lf 7969885255928744820796) (lf 5301723147)) (node (lf 24741897609229) (lf 7822284270745919422504) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929206034056162730178) (lf 945860936114782244) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2039929) (lf 9002758782482003574796) (lf 2039929) (lf 2039929))) (node (node (lf 1220741) (lf 1008913530592428078) (lf 9003056064037875679324) (lf 1220741)) (node (lf 134153036398740) (lf 8265105211006091182126) (lf 134153036398740) (lf 134153036398740)) (node (lf 8120901719) (lf 114355585286200) (lf 8120901719) (lf 8120901719)) (node (lf 9445859000902036996286) (lf 801722101290909716) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121508719730837) (lf 8264843985735028801552) (lf 121508719730837) (lf 121508719730837)) (node (lf 516151) (lf 9150566962934502342742) (lf 516151) (lf 516151)) (node (lf 1827031) (lf 990906273606893648) (lf 1827031) (lf 1827031)) (node (lf 3162419) (lf 1044925280483213348) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 1098976173398360114) (lf 7305658333200028598407)) (node (lf 8486285992611741450374) (lf 8264979100320919928860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912858300615) (lf 860278798225293332) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958097) (lf 1044909887320424456) (lf 1958097) (lf 1958097))) (node (node (lf 2214731789) (lf 92369915838504) (lf 9003002003250161090620) (lf 2214731789)) (node (lf 855780147877691534) (lf 1116988373152940076) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133264076821) (lf 1004411579695415334) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905641238745) (lf 990868890009927692) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14429905047) (lf 981891933633462330) (lf 14429905047) (lf 14429905047)) (node (lf 66524816023607) (lf 7600923351756606799930) (lf 66524816023607) (lf 66524816023607)) (node (lf 1794139) (lf 1004417078730031164) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 7674692292762348781588) (lf 3219847) (lf 3219847))) (node (node (lf 1319067) (lf 963849490866208784) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 738665112055087112) (lf 1728707) (lf 1728707)) (node (lf 9445746397715736690848) (lf 1098993770618060882) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3522875) (lf 7969939285930133831716) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 8117504232420335550502) (lf 1335429)) (node (lf 6509830161) (lf 7084387473004291375120) (lf 6509830161) (lf 6509830161)) (node (lf 663623) (lf 972852292678778888) (lf 663623) (lf 663623)) (node (lf 958565) (lf 1099005867393450088) (lf 958565) (lf 958565))) (node (node (lf 11476787339) (lf 3441021) (lf 972880879511109688) (lf 11476787339)) (node (lf 7046897705) (lf 963856090486456348) (lf 7046897705) (lf 7046897705)) (node (lf 123709085573265) (lf 1004418175557320724) (lf 123709085573265) (lf 123709085573265)) (node (lf 9224480056519836713138) (lf 9002947931467330224136) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5570256915) (lf 107214866432044) (lf 8560226109981379395658) (lf 5570256915)) (node (lf 11289920815357227327522) (lf 981897974504865836) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1098999269653364884) (lf 936842187357421610) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14020102025499227619388) (lf 9002947933666353479692) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10537361547) (lf 113262784905294) (lf 10537361547) (lf 10537361547)) (node (lf 102816351084699) (lf 963875881695756352) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555817045) (lf 990900776048754758) (lf 53332555817045) (lf 53332555817045)) (node (lf 3375389) (lf 8117513229723985657876) (lf 3375389) (lf 3375389)))) (node (node (node (lf 73733) (lf 3359063) (lf 972870983906426922) (lf 73733)) (node (lf 1351843) (lf 9150539902853831098384) (lf 1351843) (lf 1351843)) (node (lf 58829979607051) (lf 860280996711710732) (lf 58829979607051) (lf 58829979607051)) (node (lf 16577781927) (lf 9002677715489687502856) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321394720907) (lf 878297594512916496) (lf 1044949469739221048) (lf 86321394720907)) (node (lf 90067113590792198824411146) (lf 7084333443002902364200) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12470512453668838203410) (lf 105014366765092) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 8121147447) (lf 738667308461096972) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243039678521843730) (lf 13087244332) (lf 9002983999846767853648) (lf 1243039678521843730)) (node (lf 12013838485) (lf 136347764326444) (lf 12013838485) (lf 12013838485)) (node (lf 135804116164807) (lf 990896933328093234) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105583) (lf 747678905762365460) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569869) (lf 1117012567442522202) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311917) (lf 1008919574550937678) (lf 68723839311917) (lf 68723839311917)) (node (lf 14832853149) (lf 1044957722653294666) (lf 14832853149) (lf 14832853149)) (node (lf 3211559) (lf 7969759141945038684196) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 9002947950159027896362) (lf 4764803079)) (node (lf 88859811084653856798556166) (lf 927827290380140572) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1712269) (lf 972854491702034444) (lf 1712269) (lf 1712269)) (node (lf 13355992209000575352874) (lf 8560054936911655288840) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 9731956871) (lf 878297595318222876) (lf 7969903270327254335548) (lf 9731956871)) (node (lf 4094009357) (lf 864783495753891880) (lf 4094009357) (lf 4094009357)) (node (lf 8929206034056095482002) (lf 990882084351082532) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 7674611223571009454092) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 117108525670533) (lf 878304194132918326) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424767508503) (lf 7822284278442500816950) (lf 65424767508503) (lf 65424767508503)) (node (lf 8120967257) (lf 122610042732600) (lf 8120967257) (lf 8120967257)) (node (lf 8658067521) (lf 9002812830075578630164) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117414157133615939732) (lf 7084306408210998558736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564855) (lf 9150593986731289870426) (lf 1564855) (lf 1564855)) (node (lf 106390194929471084095537232) (lf 1044957723055947856) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3309875) (lf 7748479277853414228004) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9731907719) (lf 3178869) (lf 9002857882564526833714) (lf 9731907719)) (node (lf 2751782949) (lf 7822284264148849655836) (lf 2751782949) (lf 2751782949)) (node (lf 113813078204559) (lf 860285395295158292) (lf 113813078204559) (lf 113813078204559)) (node (lf 2105553) (lf 7674692286165279014920) (lf 2105553) (lf 2105553))) (node (node (lf 79724190736521) (lf 878301994170105896) (lf 8117477228414757322822) (lf 79724190736521)) (node (lf 8781505959233624260750) (lf 954863182198259756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241820693) (lf 936839988334166054) (lf 6241820693) (lf 6241820693)) (node (lf 1153058410315284696) (lf 7674692288364302270476) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10805747849) (lf 927848738507571264) (lf 10805747849) (lf 10805747849)) (node (lf 11511308769138242404392) (lf 864793391358541882) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 50033349713947) (lf 990895278490615868) (lf 50033349713947) (lf 50033349713947)) (node (lf 3350935) (lf 9002857866071852417044) (lf 3350935) (lf 3350935))) (node (node (lf 1826977) (lf 79173159059472) (lf 1826977) (lf 1826977)) (node (lf 1630279) (lf 1004400582565707784) (lf 1630279) (lf 1630279)) (node (lf 876647) (lf 1004423677678944344) (lf 876647) (lf 876647)) (node (lf 3408193) (lf 8560262117887677497380) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 9002956955159259398182) (lf 1335431)) (node (lf 12953329821) (lf 8043645186436697161744) (lf 12953329821) (lf 12953329821)) (node (lf 7047094343) (lf 1044909887320743944) (lf 7047094343) (lf 7047094343)) (node (lf 7047274567) (lf 6936606350433440595976) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624500363) (lf 3383707) (lf 909835981346619448) (lf 13624500363)) (node (lf 128104447402149) (lf 783718697226567720) (lf 128104447402149) (lf 128104447402149)) (node (lf 1712273) (lf 990873288258060308) (lf 1712273) (lf 1712273)) (node (lf 68727597867093) (lf 9002983960264349253640) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 113262784528428) (lf 9002956974950468698186) (lf 12013707411)) (node (lf 12282388627) (lf 963886874261880876) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254355) (lf 1044940128319766570) (lf 65426915254355) (lf 65426915254355)) (node (lf 14020102025498824769596) (lf 8560262104693537964044) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14698111123) (lf 1008922871206674467) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 7896161339924160348238) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398294557) (lf 1044957722384859206) (lf 51133398294557) (lf 51133398294557)) (node (lf 3522845) (lf 8560280123490093989908) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3490135) (lf 7969840210036866383914) (lf 2483200005)) (node (lf 1351717) (lf 9150566924451595370512) (lf 1351717) (lf 1351717)) (node (lf 1486246157188947978) (lf 105012756152332) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 8121032805) (lf 6936714436824497684488) (lf 8121032805) (lf 8121032805))) (node (node (lf 9731940485) (lf 878307490117713936) (lf 1044950569250865208) (lf 9731940485)) (node (lf 102266259726498) (lf 8264925063722461151272) (lf 102266259726498) (lf 102266259726498)) (node (lf 118211795902611) (lf 891817740586237988) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712130775) (lf 7748371178268217606156) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312403) (lf 864786796906020910) (lf 8560262143176444936274) (lf 10537312403)) (node (lf 16443220133) (lf 7600923345159537033262) (lf 16443220133) (lf 16443220133)) (node (lf 9076798002144061571222) (lf 1044932977064927282) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056431) (lf 8560036929110215540756) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663780156267462668) (lf 123156242071648) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559227) (lf 9150548947436481200212) (lf 12953559227) (lf 12953559227)) (node (lf 1008927827197329564) (lf 945870277333106768) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3244331) (lf 7748434241857140441124) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 8560262121186212380714) (lf 10134560903)) (node (lf 127005338443943) (lf 1008892084880769052) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535523139655) (lf 1044940126306500620) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449731119) (lf 7969795155348894924808) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892706443) (lf 927848736091652124) (lf 8560226102284798001212) (lf 13892706443)) (node (lf 3154468903) (lf 8265123222106065813544) (lf 3154468903) (lf 3154468903)) (node (lf 48933972369429) (lf 1098983323445657636) (lf 48933972369429) (lf 48933972369429)) (node (lf 113643749955258445950812216) (lf 7305712370893166362636) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1237139) (lf 981891933365026870) (lf 1237139) (lf 1237139)) (node (lf 93696104730989123407757334) (lf 8043735279319965663286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384981) (lf 127558314950712) (lf 14564384981) (lf 14564384981)) (node (lf 2105593) (lf 936830091722686484) (lf 2105593) (lf 2105593))) (node (node (lf 270363) (lf 9150341744470226436112) (lf 270363) (lf 270363)) (node (lf 4362543137) (lf 118760074371160) (lf 4362543137) (lf 4362543137)) (node (lf 106390194929471083827036192) (lf 972892981051457618) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3522871) (lf 7674737337554715590692) (lf 3522871) (lf 3522871)))) (node (node (node (lf 92918464454789) (lf 3252619) (lf 7969930286427460468786) (lf 92918464454789)) (node (lf 3825541159) (lf 864776898684125212) (lf 3825541159) (lf 3825541159)) (node (lf 8781650092566125297806) (lf 122605479067668) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7852679251) (lf 8560136001704948105224) (lf 7852679251) (lf 7852679251))) (node (node (lf 114909770817673) (lf 927848736896958504) (lf 8560226107782356140102) (lf 114909770817673)) (node (lf 4362461225) (lf 927843783054671916) (lf 4362461225) (lf 4362461225)) (node (lf 134704738771155) (lf 972868785353195558) (lf 134704738771155) (lf 134704738771155)) (node (lf 2056315) (lf 8560136003903971360780) (lf 2056315) (lf 2056315))) (node (node (lf 87970997764232) (lf 1008911880586788928) (lf 87970997764232) (lf 87970997764232)) (node (lf 33539064487979) (lf 8265105217603160948794) (lf 33539064487979) (lf 33539064487979)) (node (lf 121510733439179) (lf 1098981670956818492) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178765) (lf 8117459186528457113620) (lf 3178765) (lf 3178765))) (node (node (lf 1826971) (lf 7600842263873569800208) (lf 1826971) (lf 1826971)) (node (lf 6912925767) (lf 846751503112175624) (lf 6912925767) (lf 6912925767)) (node (lf 942115) (lf 1098997069152944216) (lf 942115) (lf 942115)) (node (lf 3547567) (lf 7969759143044550311974) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 972868784883171366) (lf 90119)) (node (lf 1826959) (lf 9150368766067990708240) (lf 1826959) (lf 1826959)) (node (lf 118211393151111) (lf 1004413776705437704) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990851) (lf 1044957723861254236) (lf 1990851) (lf 1990851))) (node (node (lf 2885787659) (lf 3506553) (lf 9002956961756329164850) (lf 2885787659)) (node (lf 3825541157) (lf 7896161312436369653788) (lf 3825541157) (lf 3825541157)) (node (lf 5436465169) (lf 909808494965243924) (lf 5436465169) (lf 5436465169)) (node (lf 16443662547) (lf 8117459179931387346952) (lf 16443662547) (lf 16443662547))) (node (node (lf 936836693155233928) (lf 1116999921246863400) (lf 8117540278809540624454) (lf 936836693155233928)) (node (lf 4362444817) (lf 954868679756480556) (lf 4362444817) (lf 4362444817)) (node (lf 134705007239381) (lf 1044926379995160614) (lf 134705007239381) (lf 134705007239381)) (node (lf 8255135803) (lf 8560181039900245147660) (lf 8255135803) (lf 8255135803))) (node (node (lf 118757994430600) (lf 954876383787122766) (lf 118757994430600) (lf 118757994430600)) (node (lf 67623924949035) (lf 8265069192104676802624) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407855771) (lf 1004417079401119814) (lf 138003407855771) (lf 138003407855771)) (node (lf 3408145) (lf 9002920916466635718676) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335443) (lf 3490127) (lf 7305712387385840779306) (lf 1335443)) (node (lf 12953329809) (lf 7896134284241535614992) (lf 12953329809) (lf 12953329809)) (node (lf 860249) (lf 860268902083624972) (lf 860249) (lf 860249)) (node (lf 16040927463) (lf 8559919828922833928200) (lf 16040927463) (lf 16040927463))) (node (node (lf 15944059559941) (lf 3539327) (lf 1044943972181000248) (lf 15944059559941)) (node (lf 1044928033423917192) (lf 954855485616783400) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 63228026200147) (lf 1098983322371915796) (lf 63228026200147) (lf 63228026200147)) (node (lf 16712114419) (lf 6936642381429482881036) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161240211) (lf 119859854393388) (lf 9003002010946742485066) (lf 14161240211)) (node (lf 133603213631667) (lf 1008923970718318636) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215151126) (lf 1004406082942500914) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007727) (lf 6936714443421567451156) (lf 1007727) (lf 1007727))) (node (node (lf 1286173) (lf 981902379597906006) (lf 1286173) (lf 1286173)) (node (lf 35738222026797) (lf 8265105228598277226574) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725718556701) (lf 1004418179181199434) (lf 68725718556701) (lf 68725718556701)) (node (lf 3178789) (lf 7969741127546529169444) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 7969885246033140170794) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 6420223628153316507676) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410416439435) (lf 1004411577950584844) (lf 120410416439435) (lf 120410416439435)) (node (lf 136904835915945) (lf 8560027915313891016712) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1140973575) (lf 1008895936393117712) (lf 1044956066809086008) (lf 1140973575)) (node (lf 4094009387) (lf 7084387486198430908456) (lf 4094009387) (lf 4094009387)) (node (lf 120410953375891) (lf 936853736860024868) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781943) (lf 7305658327697637818380) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537312389) (lf 981880387217866798) (lf 8560280160873489334360) (lf 10537312389)) (node (lf 134153036513428) (lf 9150449847353957941294) (lf 134153036513428) (lf 134153036513428)) (node (lf 5973401685) (lf 103360468844600) (lf 5973401685) (lf 5973401685)) (node (lf 2023615) (lf 7969759133148945661972) (lf 2023615) (lf 2023615))) (node (node (lf 103914654638221) (lf 7084252365015470014480) (lf 103914654638221) (lf 103914654638221)) (node (lf 1564735) (lf 1008922873085821012) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 1004421478118785104) (lf 778319) (lf 778319)) (node (lf 3457327) (lf 936838887815708708) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208417415) (lf 3260771) (lf 936846584397103154) (lf 11208417415)) (node (lf 127005338427527) (lf 8264961085922410414108) (lf 127005338427527) (lf 127005338427527)) (node (lf 100948774286038799349235726) (lf 860277698713649172) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040911023) (lf 936823494652919816) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 1008913529384468508) (lf 8560262131081817030716) (lf 1187857)) (node (lf 96218744414351) (lf 954858784151683116) (lf 96218744414351) (lf 96218744414351)) (node (lf 5704933397) (lf 105014500982822) (lf 5704933397) (lf 5704933397)) (node (lf 136905775456473) (lf 891789696731381772) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14429642899) (lf 927848738104918074) (lf 14429642899) (lf 14429642899)) (node (lf 1107989974220062870) (lf 8265105215404137693238) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711885013) (lf 1004413780195098684) (lf 16711885013) (lf 16711885013)) (node (lf 17248821441) (lf 1098959680723943444) (lf 17248821441) (lf 17248821441))) (node (node (lf 778267) (lf 864770297587662864) (lf 778267) (lf 778267)) (node (lf 140750441922720) (lf 666607518017028104) (lf 140750441922720) (lf 140750441922720)) (node (lf 8302034753247350751392) (lf 1044950575089516626) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3359035) (lf 7969903257133114802212) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 8560136018197622521894) (lf 1106053)) (node (lf 4362346525) (lf 8043600150440423374864) (lf 4362346525) (lf 4362346525)) (node (lf 1035941177349128326) (lf 945860934235734024) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7852597349) (lf 1099000919389798492) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403029131) (lf 3375485) (lf 9003001997752602951730) (lf 10403029131)) (node (lf 57728185999397) (lf 954848891231698972) (lf 57728185999397) (lf 57728185999397)) (node (lf 1712335) (lf 1004417076045676564) (lf 1712335) (lf 1712335)) (node (lf 16846315731) (lf 7969930263337716285448) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 100066497314860) (lf 9003002008747719229510) (lf 3422724115)) (node (lf 1369129474045837328) (lf 1116998268757737516) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 1098999269854716114) (lf 105014769418282) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 138004951417018) (lf 7969930265536739541004) (lf 138004951417018) (lf 138004951417018))) (node (node (lf 6107144219) (lf 1008919579315667022) (lf 6107144219) (lf 6107144219)) (node (lf 103916399648939) (lf 954868682440998976) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029609626) (lf 972886377539240006) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277077) (lf 8560226080294565445652) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3277139) (lf 9002812842170206535722) (lf 872488965)) (node (lf 319523) (lf 7896161305839299887120) (lf 319523) (lf 319523)) (node (lf 12101532535098593296392) (lf 738667311078342668) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 16040911047) (lf 7674512142180183867400) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887652997286160605194) (lf 89619861700624) (lf 945870276460675128) (lf 9887652997286160605194)) (node (lf 32438747504683) (lf 1116985074618040360) (lf 32438747504683) (lf 32438747504683)) (node (lf 12470512453668972429395) (lf 860280998322323492) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 2023543) (lf 8559955859918876213260) (lf 2023543) (lf 2023543))) (node (node (lf 46731190509587) (lf 136350381572140) (lf 9002956978249003581520) (lf 46731190509587)) (node (lf 12685041829) (lf 119855089664044) (lf 12685041829) (lf 12685041829)) (node (lf 119311441748119) (lf 1004417078058942514) (lf 119311441748119) (lf 119311441748119)) (node (lf 115457138689183988937637950) (lf 7969732111551181389844) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537050976269) (lf 117660831416406) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860077) (lf 9150566958536455831630) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890977949) (lf 1004423676739420234) (lf 123709890977949) (lf 123709890977949)) (node (lf 3309861) (lf 7305676355290286866468) (lf 3309861) (lf 3309861)))) (node (node (node (lf 738671712145571973) (lf 3195229) (lf 7969930282029413957674) (lf 738671712145571973)) (node (lf 30239724216359) (lf 819740897712635932) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663117) (lf 945860934504169484) (lf 1663117) (lf 1663117)) (node (lf 8255266891) (lf 6936741458422261956616) (lf 8255266891) (lf 8255266891))) (node (node (lf 5301723143) (lf 878294296783290396) (lf 8117459208518689669180) (lf 5301723143)) (node (lf 33538124898317) (lf 8043645199630836695080) (lf 33538124898317) (lf 33538124898317)) (node (lf 8043744303020015894674) (lf 1004418176631062564) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 66528440393833) (lf 765688906225369100) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14295408773) (lf 1116999921649516590) (lf 14295408773) (lf 14295408773)) (node (lf 1499191) (lf 8265123225404600696878) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 122609505796152) (lf 6510288981) (lf 6510288981)) (node (lf 2105473) (lf 7305712375291212873748) (lf 2105473) (lf 2105473))) (node (node (lf 121508719730829) (lf 702640715028725776) (lf 121508719730829) (lf 121508719730829)) (node (lf 516143) (lf 981902374833176662) (lf 516143) (lf 516143)) (node (lf 1827023) (lf 1004423677142073424) (lf 1827023) (lf 1827023)) (node (lf 3195187) (lf 7305757420083579682852) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1122313) (lf 3506539) (lf 7748479285549995622450) (lf 1122313)) (node (lf 8486322021408760414342) (lf 9150422815860589019164) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405666967751) (lf 747678908379611156) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040927441) (lf 1098953083654176776) (lf 16040927441) (lf 16040927441))) (node (node (lf 5435957261) (lf 107213658357800) (lf 9003056046445689634876) (lf 5435957261)) (node (lf 1071961176664260774) (lf 95665833492524) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7852466261) (lf 909832139229970470) (lf 7852466261) (lf 7852466261)) (node (lf 141303956185305) (lf 1044912086343680012) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10134659209) (lf 1008913531397734458) (lf 10134659209) (lf 10134659209)) (node (lf 66524279136297) (lf 7822284280641524072506) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398278219) (lf 945860937725395004) (lf 51133398278219) (lf 51133398278219)) (node (lf 3260675) (lf 7969840197942238478356) (lf 3260675) (lf 3260675))) (node (node (lf 1319063) (lf 981863889644126224) (lf 1319063) (lf 1319063)) (node (lf 827477) (lf 1004392885984198664) (lf 827477) (lf 827477)) (node (lf 843877) (lf 1098993765584724050) (lf 843877) (lf 843877)) (node (lf 3326269) (lf 8560235096289913225252) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 8560226090190170095654) (lf 1597573)) (node (lf 6510092321) (lf 7600923328666862616592) (lf 6510092321) (lf 6510092321)) (node (lf 729159) (lf 990866691188293640) (lf 729159) (lf 729159)) (node (lf 7852564517) (lf 6051162634893771505672) (lf 7852564517) (lf 7852564517))) (node (node (lf 13624270987) (lf 3506557) (lf 990895278289027128) (lf 13624270987)) (node (lf 7046766601) (lf 8265123215508996046876) (lf 7046766601) (lf 7046766601)) (node (lf 14027448465) (lf 972882532805312532) (lf 14027448465) (lf 14027448465)) (node (lf 2007157) (lf 9002956938666584981512) (lf 2007157) (lf 2007157))) (node (node (lf 5570453523) (lf 105564055535660) (lf 9002947967751213940810) (lf 5570453523)) (node (lf 11289920813158002606098) (lf 1008919572671741996) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1098999269854716052) (lf 945860936517435434) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 114852675792889672658288700) (lf 7969939272735994298380) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550643867) (lf 963886881576763476) (lf 12550643867) (lf 12550643867)) (node (lf 138001260109995) (lf 8265123235300205346880) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057755) (lf 1004423676470984774) (lf 68725987057755) (lf 68725987057755)) (node (lf 3391773) (lf 9002956945263654748180) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409392645) (lf 3408215) (lf 1044928579018096682) (lf 1409392645)) (node (lf 1368227) (lf 954842294161932304) (lf 1368227) (lf 1368227)) (node (lf 1486246157188972619) (lf 765688908842614796) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 15503777959) (lf 6125057697579801018376) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731940491) (lf 878301992559493136) (lf 1098992666072973368) (lf 9731940491)) (node (lf 90068884478223274941366282) (lf 7600842277067709333544) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12470512453668972421138) (lf 122606552809508) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 7986667575) (lf 6936714439023520940044) (lf 7986667575) (lf 7986667575))) (node (node (lf 1243039678052057092) (lf 878301994572759086) (lf 9003002014245277368400) (lf 1243039678052057092)) (node (lf 16443138213) (lf 7084369475098456277038) (lf 16443138213) (lf 16443138213)) (node (lf 118211661586583) (lf 990889780932476978) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105567) (lf 7305658332095684329492) (lf 2105567) (lf 2105567))) (node (node (lf 85837127537679366701088780) (lf 119859854671962) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 68723839311901) (lf 1117005965608026190) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101305045) (lf 1098989367538212938) (lf 15101305045) (lf 15101305045)) (node (lf 3326247) (lf 8117333094534983532580) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617368583) (lf 3375457) (lf 7969939289228668715050) (lf 2617368583)) (node (lf 88859811120682653817520134) (lf 954848888547016732) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1810573) (lf 990896930777956364) (lf 1810573) (lf 1810573)) (node (lf 1957999) (lf 7305712368694143107080) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 878301993364799516) (lf 8560199080687033729084) (lf 11745239183)) (node (lf 33538124849165) (lf 7822347321140702724136) (lf 33538124849165) (lf 33538124849165)) (node (lf 1744981) (lf 1004423674189283364) (lf 1744981) (lf 1744981)) (node (lf 66528305946681) (lf 7969759128750899150860) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14295474325) (lf 878307492667850806) (lf 14295474325) (lf 14295474325)) (node (lf 30239992635415) (lf 864791192335286326) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691900407449987498068) (lf 120959097602104) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 8658034785) (lf 846758097833099284) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414157133615939724) (lf 7600815242275805528080) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564847) (lf 1008926171620704346) (lf 1564847) (lf 1564847)) (node (lf 106389051217826615441096736) (lf 1098992666072973375) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3326259) (lf 7969840206738331500580) (lf 3326259) (lf 3326259)))) (node (node (node (lf 92918464454791) (lf 3277173) (lf 8560181060790966075442) (lf 92918464454791)) (node (lf 31338833174565) (lf 8043645193033766928412) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405532684431) (lf 1004400583371014164) (lf 131405532684431) (lf 131405532684431)) (node (lf 17248886993) (lf 7748479262460251439112) (lf 17248886993) (lf 17248886993))) (node (node (lf 114908697059465) (lf 878304193193394216) (lf 7748569368537659473990) (lf 114908697059465)) (node (lf 3154485289) (lf 1008906378532012076) (lf 3154485289) (lf 3154485289)) (node (lf 64327672045589) (lf 1004417077253636134) (lf 64327672045589) (lf 64327672045589)) (node (lf 1121531563521933528) (lf 7748479264659274694668) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14563942549) (lf 954870336271843392) (lf 14563942549) (lf 14563942549)) (node (lf 1405189058262908968) (lf 7896134307331279798330) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 104576584825608357357961290) (lf 1004423675799896124) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178761) (lf 7674737328758622568468) (lf 3178761) (lf 3178761))) (node (node (lf 1269911) (lf 6715398548333900709904) (lf 1269911) (lf 1269911)) (node (lf 5839118407) (lf 105012487716872) (lf 5839118407) (lf 5839118407)) (node (lf 942183) (lf 1044953867785855064) (lf 942183) (lf 942183)) (node (lf 3440961) (lf 9002983975657512042532) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 8117540261217354580006) (lf 1597575)) (node (lf 15100813469) (lf 8265006115321614434320) (lf 15100813469) (lf 15100813469)) (node (lf 5436399625) (lf 1044957718224109576) (lf 5436399625) (lf 5436399625)) (node (lf 7047274535) (lf 7305541231908302716936) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 936857579513495608) (lf 7453250302387237781643)) (node (lf 128104447402121) (lf 819747494782402600) (lf 128104447402121) (lf 128104447402121)) (node (lf 15101206673) (lf 1004423673115541524) (lf 15101206673) (lf 15101206673)) (node (lf 13724918087124272316500) (lf 8560280116893024223240) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14161191059) (lf 116559171977260) (lf 8117540281008563880010) (lf 14161191059)) (node (lf 16308953267) (lf 981901273039798316) (lf 16308953267) (lf 16308953267)) (node (lf 65426781003847) (lf 1044928579018416170) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056891) (lf 9002983962463372509196) (lf 1056891) (lf 1056891))) (node (node (lf 12550627467) (lf 1008922875703066708) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 8043735292514105196622) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605853) (lf 1098987168514957382) (lf 68725718605853) (lf 68725718605853)) (node (lf 3359007) (lf 9003001981259928535060) (lf 3359007) (lf 3359007)))) (node (node (node (lf 172037) (lf 3539287) (lf 8117414162626811232298) (lf 172037)) (node (lf 10773096719422698307588) (lf 981863891926204432) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12175328519692063694858) (lf 860290892316508172) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 8121032745) (lf 7305649318299359805448) (lf 8121032745) (lf 8121032745))) (node (node (lf 10537279629) (lf 927848735286345744) (lf 1098993765584617528) (lf 10537279629)) (node (lf 95668988559498) (lf 9150368779262130241576) (lf 95668988559498) (lf 95668988559498)) (node (lf 133605361361107) (lf 1004411579561197604) (lf 133605361361107) (lf 133605361361107)) (node (lf 16712130743) (lf 7969732107153134878732) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220755) (lf 878307492130979886) (lf 9002984000946279481426) (lf 1220755)) (node (lf 16443220117) (lf 7822284274044454305838) (lf 16443220117) (lf 16443220117)) (node (lf 9076798002144061472918) (lf 1044957721042681906) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056415) (lf 9002758786880050085908) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736230924) (lf 123158389555296) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 106115557187741) (lf 8265123246295321624660) (lf 106115557187741) (lf 106115557187741)) (node (lf 1826911) (lf 1004418179583852624) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 7969795170742057713700) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 9002983978956046925866) (lf 11208302727)) (node (lf 100616656707719) (lf 1116978477548273692) (lf 100616656707719) (lf 100616656707719)) (node (lf 61028331806795) (lf 1044912086343999500) (lf 61028331806795) (lf 61028331806795)) (node (lf 1958119) (lf 8560090965708674318344) (lf 1958119) (lf 1958119))) (node (node (lf 11745222791) (lf 954870333855924252) (lf 7969939299124273365052) (lf 11745222791)) (node (lf 3154436111) (lf 819750793317302316) (lf 3154436111) (lf 3154436111)) (node (lf 6241820755) (lf 1098968476817285156) (lf 6241820755) (lf 6241820755)) (node (lf 113643491687329514818043960) (lf 7969795157547918180364) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1237127) (lf 1008913531129298998) (lf 1237127) (lf 1237127)) (node (lf 100617327796375) (lf 8265096208204882935862) (lf 100617327796375) (lf 100617327796375)) (node (lf 136904298930391) (lf 134153237332024) (lf 136904298930391) (lf 136904298930391)) (node (lf 17249018081) (lf 945837291111645204) (lf 17249018081) (lf 17249018081))) (node (node (lf 270359) (lf 756683910557270032) (lf 270359) (lf 270359)) (node (lf 8657575993) (lf 120959097626716) (lf 8657575993) (lf 8657575993)) (node (lf 123709890961617) (lf 1004421478253002834) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178809) (lf 7969885242734605287460) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11342520453) (lf 3375481) (lf 8117504239017405317170) (lf 11342520453)) (node (lf 2751782921) (lf 7896134290838605381660) (lf 2751782921) (lf 2751782921)) (node (lf 8781650092566125265038) (lf 1004406080929234964) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 9002857859474782650376) (lf 7852679219) (lf 7852679219))) (node (node (lf 720655664502898824) (lf 954870334661230632) (lf 9002947965552190685254) (lf 720655664502898824)) (node (lf 3154452497) (lf 981886979388424236) (lf 3154452497) (lf 3154452497)) (node (lf 119311307530389) (lf 990896932522786854) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389615723) (lf 9002857861673805905932) (lf 8389615723) (lf 8389615723))) (node (node (lf 972865490509791368) (lf 1008913531800387648) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 33539064487963) (lf 8265123232001670463546) (lf 33539064487963) (lf 33539064487963)) (node (lf 138003542139091) (lf 909835982755938374) (lf 138003542139091) (lf 138003542139091)) (node (lf 3195149) (lf 8560181044298291658772) (lf 3195149) (lf 3195149))) (node (node (lf 1237135) (lf 7822203192758487072784) (lf 1237135) (lf 1237135)) (node (lf 5839052807) (lf 891817738707189768) (lf 5839052807) (lf 5839052807)) (node (lf 13060808272824844976162) (lf 1098997064119607384) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3178821) (lf 7748434242956652068902) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p33291 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe2a1c6c3cb071915e62e185788a47171429145278b8a149a292c5c50a4914a62e2852888cf171c233446b8b8e11aa2ecc5c10bb117562e085d48baf17042eb5235842e48d291fc29b245d48b614e922c87cf08ac1f351f3846e47ca8e8c5cd23a147e61f691f8a39b194c8e651bf844e46fa17ac0df05e946de34991b6a34b172c8d2517387ae45ca177c3d705dd12062e78480857f08e415f42bd84720af22c4c5cb0b1111261f5844888f7173c23d44798b9e11e223fc5cf08fd0d8e1ea836286cf0f541b3436987aa0da2266c3ed09990e8e1e983a2873b0f4c1ce439b87a60e6a137c23704dd09ae11b826a84e308dc13842c184720b0226ac3ed09a9133e1f684ce84d308dc134441187d210422a0c5cd0a8114fe2e6853e8a7b173429e436187aa0d821b2c3d506c90cb611d832c858708e4161441387d2104a207c3e9081d102e1f4840a881b0fa420644d387da134a29cc5cd0a7114ee2e6853a87c70f441f145e98b9217a28adc66122b516462e585908b1b172c2c6458b8b96162a2c7c5cb0b1d179e2e485e68bcb17242f245eb8b9217aa901c3e9247d47c61f691f0a3bf08e48ef460b8c16480a8bfc5cd22fd46361ea918ca497198c33c5249820e018c136479190aa1e4409b520782c6481c0bf483d90c220f23edc8850fb54816902869ea48f08840835205900e21e279ccf392409491611183e4a487472443c52418c6a18b4379523f80d618dc209523d81be036c015523b802e092a91cc603003e09b291bc3d50d7e05841b252358b821d6c2ec523389de139427c8f9289a30fb42684f3989ca13e479c523187ae035c8b9522f808e092a916c2350c5a092c007826ea457083c1d49229831a06e2913c1a101a60822912c7570b8a48742518845108e22744498857106e48948e14795831a171490e84a3108a211c44e88930f2a20dc0dc922583be149a911c7570aa2168c90492218422218c90fc1b90f3b1ff43ce521d83221c1c2518578a43708840be45dd8b82177290cc5cd0b9215aa90bc62d0c953b2679d900d035e3b2290ac65f0c19484e1ea816106c1484610885a3241f17043ab91c3241b1b6c905c85b1107221444152098b8208442d185d896e73e7c273914289a31a4c2684a7b87da144a537cb7314f629bc1d38a5ea40f17348ae91f30d8a14fa902cf3f09ce4072871cf7509ce438a268c12909a12dce5b98b0f07522c02901c603003e09ba1cfc3d3073d48060f681f702f91f063f887c0a3ff07d4101817ca3fb47b48fdc21903ee07528fcc11f09a547de8f791f2a3eb137c2758feca3e7017c13751f18b96173426651ef8c6a18c43a6431784660c5a8f6c21902f92dce1d683b316e547ae1f6811f09a147a61f684d08ef721543bd51e7844206128f2c16106cd478e1f4862b081d478611b862d04d50e861e983a0a3bf027416042f387ae0bca8eec3d1043a0f8a15ac231010e0ad28edc2ef23b3199c30651d78856106c88443e78ece0f9a8eac23506ca09c270dc0ef01e2386a8e9c73b0e621be28e8c1630a79473e1e986850d120e8a8e6c23101160ae2403c855100d472e0f681f703094606088803d09d246048bc8136a39321543c8519f8362461c8cf91c790121e4e3f88792a38b1804387515d8c6e457217ac7410e7a099c17a51c38aa217628e0c76704560f928dfc0d7020946f63aa83e0a377089c1f251b982121e2a3e6c3e90b9e1734209418781160ada084c88b0f99040e08481f10205060e0c181ef030d46de09484d486b70f341ad51b5805645841948364a367012c12551b18b9a458c015819304111f1644e87c4a35f21643cbc8930f2d46b60b18184849708d4125426d846e09b28aec23722b946ae1e8876107cd46a61e883e6a34f063c2bd447d8b9e038c23e51a58e1212fc2c651a38ff2217e430885ea343012408c802a83b7172c1e9870d0e9907660ec81ed03b5467e27c810f027146763098244a3371ea43bcc88d0ef11bee07d80828def1bec39986f6a33308b41658246a32f08640c0519581f642c20e2c0c3038207141045193838e03e4061519185ba40d28c7c4531dd54636364816d06c9462e21190c29027204c44587fea31305d40b78208a30f185401f84f907e54616338866b0e99460e0888138a303185c123517f8d9205b429e517d842207ac2ec879f113a215a8bdc13922f31eb43c7c8710f1d45de409888b0ef91b9637286e90e9945d60f881ef05e61d0c1b351738cc60bca8b8c091018517b62e485eca2df1b9c377874ca2d30cf41978f54800b001400191688233046c08c8208a2db1f34445887488fb19a423e42f187ae0bc28b5c5cf0cd212028b4c67f062d21b60b0817c8f6f173c23e47758eea1eda405c88b10251dae3b5880a8f73222c3dc482f82c608223f2c7750fc91dc63b8882e8edb1db443647d38ee21f4a406c76d1019459e40b887d10591ed63da888d0f9d206e3b987be8fa322343da42ed87ae0bb23b9c77310351eee3da888d0f751ece44587b28f7b1f4443e87bca2cb21743c4c8730f11458e0b3816b005545860b481650055457e0af815d00550f961e883e4a2bb01ac137515b8b96123c220847ca2b31f9c44e888e80fb01dc03e802aa2af08dc00f860304e1455620c842b084e3a12121c22d0485454e11b8601064e09c28a8c06300ce08228a7c21707c1) (ReplayFast.packedGroup 6 0x634381838aa5e308ac97853498ea6165c2ed421f843e17a29a3c215091617729a2c6b702b60d72956c3b9055e4ab29a1c5a5037549de2d283b124ed4d069a0829705123f329a0ce6d051638ea99fd16100560c741b2533d89fa15028d0c0910472468299dc59f0b3a2f1a92dc211031e166492d85d8a673441c20c9146a66f06cc0da8eaca66b433420c90e6a6671d949905331a65e2cbc2cc8a60a65f165c2d28a5aa65b0264160532ba1861064851532982da1502993c70124dd4c9635986dc8247049c0918208a64749ec0b0833103014c8611391a8a63f1cd48d4531d8786477298dc1970782074298cc3d3032e082298bc19707414c56385860c82ab052c0bf41458b7605540a2802aa62719a4071847ea5ef056c97b531181220afa987c2bf012a0244082530d81be098c17941418282053c015530b8086030a984c4b90a794bee33492faa60f1c0438c52e5a5ca06e242ec82510b905160c9814503a54c160b6853ea607058c29f53018bb247dc38b526f8ea649ba97fd23d05e54bf61f683eb0b154bee07182f2a5f3065c0ea519f8b7607dc0af815d24c605548cf52f78d6e0d6a97ac47d23be4932976c4450342163a94bc44125d9208e94b8822a5e7067410452f18ece17aa977c55d0a7d4bb6398873525d7163c974c1f90f6d4b9e93a81baa5cb1e6c3f55277831a1c0c93b81baa5c716b491352e1809245c296fc04901851dbe1e587e70ede0e2c0ac831106c94b760c78578a5b707e42c752d984b20bbc176874325b11dce23584690c3a1dcc21e52d983fe0d9a3dfd1c90f7d4b5e25c917ea5ab18dc0358410a49b038c92652d38f0a20228c0d18105454aa610f92a8a5730f4c95c52d1808a017401552cfa3ee1762966c1f9020d4b2e0b08180a303041c15580d50c8a09c430686c323014b2641c885aa58f211c42c52c5843601ec0158193027a0742961c1630a8146ee3b291baa36302ec8d852ab831a4aaa960c193032a00aa95fc19b04114aae1d892aaa57b211c41052bb8d821d3295cc70b073e1a36346874ca56f1fe442f85dc8ee71dcc3d152b5807602c2959c20d2562481e1d89206a56316943a985daa55f1cf41d052ad831a4aae381838ca5531d8c2f552a78cc6035c33c929d020d4a961698ed4905f173441752a38ec64792950c7650cf12046408885ca53f051c09e802aa53b0a7c8b9529b855e0e3294cd15b0882038406e858b098200aa94bc8390a514a562b091aca52703140f2925e82ab03040aa81d2a5230b04176528f8f622022946c081044249fc945c1ff02f94a2611285e8a50f034423552858e1a1642941c54925030fdc35b815b0a51481e38185a50ea6481a93fc08124fb088407f527b82c20d92195c70b065549e606a81068657066c19583a2a4ef1c6493ac79d113149ce02f826ca4e3198406c8105089e1eda937d2070bb549b6316826ca3cb087c8f2526b8cc2036433c879908fd49a60cc858ea4cf063c2cf857b8e0215ea932c7f1112d498e10c814b03a549860d1870d0b1d497e1c682ad05e1497606b82f0a4b746bc0dd525981ae493a92bd1a30bb51f0e114849b0bd51e1e3e18786a4ab0fdc217525380ba020a928c18f0e02128c2bc524f8cc60bc2926c66905e1489e2b285e8a44b18b48f947998c56192a3c4c7890f3148763b88804a4231c042bc520f83fe0612903c71923ef21dc42c43e787a20f9a8f2c5b90bd5476e40387a28f831f043d251c3843a46a202ec05b00ba08228dec223235146d60f5886aa34f198423f519f817200aa442c701110946768b880c301b60bb28ccc66305dd464e3f688628f2b16743ca41c5809207128c0c3d5236945f62e0917ca2eb08dc90351698d6648928a7c551241d229e1ea91e4914b0f5c8ed48a3846e47da450c5512421227e3ab91c2913b172c91348938b864872448c3c9237922361169180911700fc8cf41878ca6061a442c5c3234d21f60f9917490e7185c8cc4861845a467242ac04323251bee02186fa90930cec8b4431384660c4a11fc22d047d0ae611882b8856f08c415b45db8b82176a1aec3cd06b9095e117825684a708bc1294255845e0952128c22f04a10d661e6835887130f2c1c442e5879e0b92122c22d048909061168240848f08b4123431984660c6218ac23306291ff61e4914e87c30f241f0457b8b8615ea234c5c708d115de2e185768f431ff43d047fb8ffa1fea3f6c7fd0fd91f763fe87dc83d721840f5479b90c21e6a413c861104d1fc643088488fdf1fc43f747b18fe21ec23c2c7f10f091f5e3f887d68f0721543c1483190aa20c2412c8731049204643988108f8f21cc3e34839910a20e2407c885101d21de4498890908f224c42347e991261fa23e1c8930f85219e44e88668edf22743b74845913a211241ac89d1069207e44e881e8fcf22743f347d9913a1f62438c87110ed214e4388852908721c442147e390e21f8a428c87d10a1205e43e88168f9721f43e5478190fa1e02420c88d10811f8644687e08f9322343e44865911621923b4c88b0ed120a644588288e5f228c397489b914e1cba437c89f0e5d21ae452872e90d32284397486791361cba32ac86f0ca917fe43385fe90cb21942ff47a590d617fa3d1c8690bfd07ae3d181ea8f431e940f5479f8f4207aa3b7c79f03d500363b7800c8ed31da4006438b8796)) (q (ReplayFast.packedGroup 6 0xfca5ffc0890ade10f25b7ccbd1b322dbc9c68bff058a30d25ffc2d319792dbe60d8cbd17fe184c1238c1b197a2ffc3098b6f18620f541eb87af100e0fcc68584230832017c6c182710c02135c5b78c310e8207ec22584510b1e364c26f84f51b1247e46404db18516090a6cccbff16de30c4211841908aa360a68ec29110c133fe26b8c5d821e04da5ffcbff1837010465e4bffa7862dbc60d937104e62ffc6188d99197a08fc67f8c5d08aa10546e84cff97fe4e3468e8087197a00e49e1823d0f4e1ebc4058783100e02b405880ef1ba2112c2288cff1b62380c1f986530b3a10f29e1cbff197a0b149e34c1b97fe4f0c60d53c7a71a34729e2c0eb015934160bc8cd099b31df4405843a997b2ffc5b78c31278a341466c841919794f165b78bff18624f0c6858c1aa7872ffc5b78c310856106c6cc53c18d0e47a29dec111026d4ee624c85eaa76f357c19c8d2297ff4edc5ff4c09883610946c14bff87aa2dbc1eb91e1053e30c45ff84150ce630229dbcb6f1862106c21286731b054e9e020803517d54e8e088939387a60f549d6832d0d1237b29c7c10f022232c49d68ccc9a1710642158bfe9a0b0a6c9b84cff8c22186466c4cfb953a0c045514cf987a60f5408e832c99e7139c27c8ccd27663372674cc210daa2fda673c687023e14148f44ce5810e02b2656c3d307ae02741614c6d8ca610ea30bc617048930c61ea83d717e318dc035827096df2fc467f8c3118da2dbc65684f319f132b69c98cad008218646188c6d16de0fcc40488050f6221c41228247271e33a419f8ce71a160dc4672869e97e311446798c3118da10842128cfb02f22fc267ccd0b067e4e8c6734cef81124e9a618d3b9186213e46854c31a77230c427a8cfe99d714ac671c061082130c69de8c310f4e202c9dc84d707a60f5c2738cf90d0e4edc682841919d614ac26691e90ada15f40108cef0586338c9dfc08b0ca610f29ded3b909e233ea618cc31272632b401e8619048d30c69c98cad07a60f449c7938d19d2338c1668c312777073c1e253b9a72632b401e8b6f0c324ee43d78247060609129dcd393195a186401e9390a763073c9d4c3d307a20f129d3c7af0f0602c25b7cce7272632b45b78d05051e4e9c1e88aa316de4e4c15253a7a7264e9c6564b6fa72632b49d39393195a18649c98cad16de00f412387af23924ec409b8b6f2752342c9dbc4d709e2139c67d8cf9276b1bb49d9c6870d594ea69c98cad16de00f412387af100e461a672c67f275233929d8c111021e33e49d68ce4a75f00f409b53ad87a60f549d5c1290d260cb29d4c3d307aa19ec33e832d025233e25b7cc6d272632b45b793a7a71a0b146714b6fa74e2dbc19f8d0b272632b430b8ce7048e1eb43f193a9050e0de29d4d3a716de0cfc68583d127521a7458853a9867e342c9c98cad0c2e4e96123939f8f5e4e4640383f296df4e4c65683d307aa33a49c7939119ca0ce408e8ce71a160cb430b867b274a4e9c12387ad10e24e7c5b7869ea74f4e4c0208caca74b0f4c1ea811d065a1a4c67c833909ca342a5b7c71119fe0f4c1e886d70d3a33ec2848b6f0762052453a539f87a60f5408e832d0d2633e433d9393195a0ce4685861709ca1a829c8d39119d14e5e11f938301591ef6000800305721ef418c5391a71e0f4c1e8939115f54e3e9c98cad05964e3a9c9c3d307a24e4c025938119c64e7c12582a1274a4e5c636833506763394674837d058e2bea9d2d39f2726012c12582a119ce08040f983db19d20cec0be53a387b633a29d0d3a105f20c1c0408a06a7432bb4040830113e54e7e9c9939d8e961ce49cdc4550cf14e6651082fb168d4e5e0969395840207cc0be538187a60f5c9c05393a72630c49c682c919c54e4e9c99395272e30c419d8c6d006e0cf4685832f19ca339c9cc84f927154e5e19e8d0b0676339c10081f307aa0f445878af10daa0dbc682939715454e566189393067631b401b832f19ca043c19e8d0b0cfe1b349ca924327330cf430a8d0aa72f0a840be5395867a342c19d84f918d94e4e61883d303e607ec1e88ce927264e541a08c6d03a206bc5288a53075629829cacc3119d24e4c67381f303f60f449ca8c6d03a206bc1ed8a52a72b342c67387390e8e01349cb8d050de61b549ca539798624e4c673820503e60f4412582a117e203fc1ed80eb13cd4e561e983d1029229ba9c9c2cf271d4e461be938f99c64e361e983d705794e2e33f810f0f220db49214791862e1e443ea5243826e490c34f5389893a04129c3c08701614e161ed8378a7071e043d5538181220b0a8bcc03d026e45e4122537f82f20a8a9bec52b23d54dee340811709654de634f88710f594dde33f869ea6eb1a1c8fc537382a206029b8c3d507ae017c134536f89264d5a8d3c497234d4db61e5870310cd4a3e9478242a6d318042079368a6d708e411b82ee944f4dac2458485144d4dae51c8487174d4da62648540a6cf1d948de468d8d221a329b2c7030e314d8e192812b0d0e0d229b0c03d047d4d7e3b187c2a6bb08940b185e90e6614fa9adc6b30a9a1b6a9acc229093e4d5e3b185ec907707dc2c84825817e086c0eb4723819620ec41a882510ae11ac3919346a6ab088c1f1535383461c342c653018ea64c029a8c0d301aa00aa10fc75f043d4d3e0ca8193269b01ec03a802aa697) (ReplayFast.packedGroup 6 0x2d4c5aa8c2109ce13c427c93b11c16380c6f093b51be130869d88c9a96ab30845b7861f04f618640208c7b06a209143d387b316a930865b7827b0c32010427a82450f4e1ecc9d481cf16de187c6ab835116ab0b741294b53a7020f4c1e88c7309ea4eec68d4a6594ca4e046868d0f16de0f541eb83d106a22ce45aa82f915e929965328c7516de2d4c1a88c7a94cb186402083d307a230840878a6496a70f4c1ea83d716a62ce41578af4984318640208b6f1842348a5f5c11717d532d630c8cb18082091a633c619185b01049d24beb8d0212d25b5c7ab06852d861a8837696a31fec44447a586321f5c3d24ac584fe2faa561c3b7160500163d58005196929961e281a702721e3c40283f28f97185401f879110120fca3c8c10f1aa1001661680050f220f4c1e887cb18ce13d49dd8cd28f970f4c1e881c907891e463e58cb116de0d441e983d507a232e41a18a65199a0fb408f8ac30f2232ba561c04916de09341ea83d104720244015827d07b62b0c03c82a294cb2dbc1a88681022e0c5c3e787e104fa0f6c1ba47cb8d9a135c3e58cf318cd1f2e65883d307a21f2c66e84f319a6072c1e283448f974e046578b6f06a20f4c1ea83d1067e32e43c8c37d07b62d42002ccb116de0d4461680050be6185466e9381195e174c6338de7199a045c66045d3821e00fc3c840059962345c6338b6f06a230b40028117199a2b146f385d316c210945f545d38906337439c81f307aa1d1c28184ff19a617ac66886f50dae174c5b5400598ce2dbc1a88ded000a1f2c66e8e1114c91f2e5b783510cfe1f2a002cb6f06a24e9c5b08e1119ba19fc002810910ea1a7c36b8d049c23142c2108cd096c31ce41ea874714ca05e466e86f519a21b5c5b04ded98ce2dbc1a88c2d158b0f541eb83d1198e2b140a88dec958b2dbc12683d501f60a8c13e8151158929961e983d507a229926f6cb39141a0c045aa4de787a60f541e8850514cb2d545a9833f029232e41d48a649a2f345c6164dd18c5633aa68bccb1007e043c5b7835104fa345c0d3813927021e2c65787b302120b746ddc2530bee0c5a68bc12d07a60f443eac3c506851f2e18b93910fa91eae9d687ab1a2e30b466687cb19ba0ce41998c67196a32e42739381195e36ec5b783d307ae0f4416e83db1676298c1d88b489b7732e49c08caf03e607ec0ea8cb516de08040f983d707a20b741ed8b3f0a0e06023e5c7ab1a2e1f2c6164d5f901235463c981368f974eb466684e50cfa4e0465787cb1983115c2278cd31982022c329856f096a459c21e47cba70232bc9d68ccd09ca4e3c6338331196a1f2c65c4d17866e1eac6a88d171abe30f26ccc7b304a9357e1978c3f271a2b2461a4d17a71a4eb419a832f1abe31cc68b803f09f2364e0888d8d826e36263c78805230d357e5b783d307ae0f446af8d45058e0b746bdcae315c235be1d58aee9abf46cc5648b6f040207cc16e817d0d2e1ce43a383d707a20a843798d790daa4e845a34ac996de0f5c1e88ac89aa32dbc1eb83d119ba0cbc9c68d7b1abe3484564c2c715911eae30c87aa99d30fcc40487b1181f01045fb824490c3010460747ab80821eac43093ad16de33a413b8d51194232446b78ca709ca303a6b7d3ad19222dbc13b80410d1209143d7880707e6135c26c8d6f192d35465b78ce904ee010443093ad048a1ebc40391871aa2135c27884e71bce37b46ee86891adf1bb43564d5196de01046104d0b82164e8a674c7ab17ee33a267cd39f048533a663d8041275a3544618c4e7181d2fde13a8b6e97cb014c03947ab90c21eaa564c2dd07b62b8a3d5cb6f00821eac43d87b104ea09123d5c04106724eb45b787ab189e318c61e84e518411eae1988339275a0c445648bf717ca4e043d58c311a1e1b5c0bc8d18986330c46a286d702f235ca618c041273e21ca3e5cb6f07ae0f441ed82dd02a22cfa3d5c04116de4edc6bd8d2104ee0b2c12287ab0f960f6c16e830a97cb4eb419c8bf700822dbc5f28c2184ee303a5fbcbf71bda13640bc8dfc97ef13bc27281791bb92b26020833106724eb45fb824515921eb43f18be5184230c427293851add30c60208bf7048a1eb43f193851af530860208bf7181f4e7c1224be599f219ec18893b717ca1a7a5fbcb6f04ee09e45fb4ac98d9a0cc467c867b0c020ce411e93ad181e2dbc12683d31bce38446bc82a709ca1a84610815107562b22607cb6f049a08f46074c2187a205445664c0f8546192a5f2d3ad06224edc2728d5090c308f49d68b6f04f601045f2833919f219ec43087ad10e2342c618842b181e30846748d8389ca1a7a685cc4f18c6342c61e4c318846109c20c863b16de09341528c309a171394640c6d50d3d30c661880fb02f2370a618c045010601840bc8d8c97cb2dbc31d823d275a09341e983d5186232446138d0b09ca329c344832d0026006c2158c8117c9342e685842b17c9342e5b7863b047a09341e983d50086342c6538689065a006c640c4231902322a685d3ad192219f40208b6f04f621843d688710d3e1b5463d4c3180822dbc13d88610f5e201c8c38c30997b19ec34f4c3180822dbc13d88610f5e47249d68c31189e04442738136986301045b7827b10c208f49d68c312726004c00d8cbd0856303a65ec63b16de09342118dbb190303ec152808298631ebc4038c1b89ce))) (q (q (ReplayFast.packedGroup 6 0x346c0508da71b5e184401d84df07e61ffc4148459019a2fac3cf40cd890636bc68d8da709be00ec30883f30ffe17242e685cf0ae22a045dd8ba1133a12ac25680cd152a360430e840110ca1da432c808708d2209c32a4a958b9a173c2068061151f10ac6034a819b5e02840fa81fd0b2e166454788e3867e075a445cd1b014207d40fe85cb193e32240e98c950ade222c26f8a889117322464f8d1b192a15bc2e485cb11162efc2d28bc29117346c26f8c948f1b02ac3c68c9f1912222c26b8a8118d6184c01c939f11c52a06540882909ae080c0fa833718ee1f3464a84fd03012a06044877d0f4e238c635833d18fe06d495a48e38c2600e4123488b8f1a222c16a8c7e91170cf41698c6a8f9b15bc5f5479f867234aa3c6c50509ae02ac3c6834119ae333c662861100760fcc2b787ff10522fac19c8cb28f1b141426b80ab0c2600e43c683f30c2620243d88cb08f1b00e430982d7067e35dc6b88d670ade0fcc3ff882917d60ce469347818db6220c434400d8ee200321ffd20b0dc104ce41c879e820313fc68b40cf8b9a173c68640ab8156033c26b8a951b6a0ffc6fc84fd0a16141c6f58ca51c0e044401f856f02020fcc2f98c490969040606780ab07fe37e427e8deb0a16329401f811109ae357a055c0ab18c204cc08043ff9c164a8a099c593019e054470a84d70b9a172c6528515007e3632067c0ab18c217342e580cf1bd6133c8f8801b0c021f346ce8455082a3752080c4571c0d033e0558c6108ae381c54a8db50ade137c0558c610b92172c2e78bbf173e11546f040ab952a36d410185cd0e8a172c2e7888b0156381c0678d1b1bd615bc3c084df194a04040bc8d5d183e106c6ce92031a120d9c19c8b5d06a234fa080c5cb0b922efc08085491bf1033e01d8a951b6a02ac7038089020217342e584d7019e37ac1f691b70a0a13f469f8ca51bf208cc08781b102661e2c3b48e0b07fe3672067c0ab02a2381c54a8db50ade02840fe926309ae00ec04481010b9a172c2e78ca5036204444718a8102661e2c1fb8769019e36723c0c0a103ea07f42e5812d0362074c2b784e3151102ae6c98ca5020202ac28085071bd638446fc40ab806e2a546da80890b92172c2de8d5108a2069c6ea813b0f161e343c7880b0f02201405583f30be2121c21d4d938b92172c2868de69117222c7038d931bda05446c9ce150b9a172c652803709f2364c6c6c3ed236e34fc0878d8c9b27385465284f9006e364c6f5488b8076385444591831bd6054468b518382a22a546da856f1c2a13cc08087370b9217343a285cb177e15246fc86f30ad5222e65284f70362222c8c38d3f1012380c3c991831bd54a8e20b8d9ca37317242e58a8f178616645e3517b813a112254ac44b1baa105454a45218222147e01f8d8c88c7148428f846308c246d28b3c0190185384628d8d9d1c1717342e78429081a018460f40cf80a21032066c0cd019e1da2701c5cd0b96311a54acd9d0b9a172c2e7840d00321122543c04119f1289e1b28367063e081e130860c82032a1c54a84511baa289c6ea82070b9a07d42e7810100ea103420a8d9c952b115c543c5c90b9a172c7038a9517962a1c549859f17a52a1e54381fd1c052a5654381fd152a380e93180bf144e384254aca951c0d36ee6238514952b36ec2e685cb15292a1e5438e031c0e382c27a8ca49c2311546ea4e0b9a2e137c6f54e03950e35446528ded8b92172c6f3c1490b792a1e6f385cb0b9a2ee42e48bbb03ea07f47038599150e37b47018db50ade37ac68b845503a5380e2258ded8b9a17245dd85cf1bc22e726f3c5cd0b9e2e742e48bbb08a237862428dd4952b2f3c2cc8a949b7717342e585970b4a2a42513c5c90b9e17345134d57893a19e26a8c4f909ce385468d8dea9a6b0b7412a4d178b9a172c68b4be397c6318268dc68723e1345e08f84ce98e720240d98c72988f0fb48db4c33988e480c6194d0d80c210325f1c5cd0b9e1064623842b081a01845f14d058ea61c72679c597151133a638681a30741337624c92a299a708dc11a82a4999b17042d0869d113e482c36e4cc18eba1be2650c10f0cfe04dc8dc83189937048c27e91e899230dec1604c7b80b20952063c0c703d531d62fc84b498c70b5c6314c738f2604ca631c1af22f6091a62bc0890159313e0cc85909893354441947bd8d924ca2189c11706322ce412342418f7a17cc12087a70f72042418947bd862a1ef43e987ad047d310e90e83f2987b09d41214313862a0c4c2fc800b0571309e3d78807181d30861a88c3c981f01045b5c61907e52d561d886a085670acc00286190082135c6744b538c32303a59cc1090f4d1ed659c87a7048a17cc2f783170f6a094a59cc7b3021236ea532c20103e60602159cb6b000a1eac5b7820103e6010430c8a651872309c08782b3186a30f41a88277048a1e9c3d98109062e17dc33d868104ae313c02c8c4303020f4c1eb852b23d2008416142b3856630f45b783d507ae0d4416e8b388567043c30c804109ce13d427884f9189e315c6298c630d0e30f45b7835104ee09143d387b30212202c18b83130bf217dc12982570566014402c8c430a561034266845b0ada15f421f8c4894cb0f4c1e88a6516a631d427a93bb1a692d4e5328b5316aa308427a84f309be13ac6508ca719224ed464b4c2194ca) (ReplayFast.packedGroup 6 0x4f562db822aa7a7085c9d453d184224ea29e7c09105d94f361fb8528a797085c2aa92b6a79307fc07f51a3a46a468c3fe52b78eb64adc3fe53c38042030a9ddc12309a94ede0a8834ca75315541ffc3ff0bb94e9e12c88a681671ad437040af8166000405751dba3b6461a9d2c06123c54e8e1108104a743482c2ee5393832e0e7a9c8c0d705d94e3e2158fd301f638f29bacaa315620eac5504655811219529b4c1ed03f203fa9aec061081d4d2e33f810f06314d0e3348d5088df11bc6a8534195aa0ee4524533b821e304a3c8c79110114ca6433887f0db94c9e04c82be9937270c4f283b113e932060c9812a8cab08cc32a43138d020c4a471c8e31935306e3078c80859f021c1674be5807e306a141c28317c9318e01c8c62999b1d4466653058b2e4c9a391c4870e454bce1089342a33f07bc8cf52d3893a49c28b4c54b22d1228e9b888a28c4f189c30652b1807a0912954c03b07e54a8e2b39372a52b166499d525f844605f2928c59d24a1227e2e0889e9bbf0a7c6ef51b78eca46a269cc1691a71469e2b0935ca3070ec49a54e8589fe4df2711c211256138561129294830f08c40c347fd8eb61ff26d3c0471b4d32962468ca49c2304b43514e0f8a0a4dd2705c0d9234d381e82982dd202d380616882c5208137e60f681f9020937d616882c5207510b6216841d1fbd37b648d8485125523e647c82f905fa23b247cc8f905ee245a6f5c015002e4852616c61909ea30b26f2d341050e0a547234a898c2201045444de18d924c126efc6ed242d375631386290e9936e611687690f4e08fa5b0c27716c133362a88ccc9b6b16bc9544db1812202341784daf8bb621742354da78542092a51dc1990b1928a6514848b090e2eb2514ca3b090a28a20aac21902a936763a1873d0d2a48526bbc7091aed364e034840c9b1b109420a8e849b0307dc0f781d29aef066426285b50b19359e00d816726d135762dd85b509a53546317840e9a7f01941044d3984be0d9a695c293268134762438b869a2f345c07880ef1c45345e74780eb1e1d335e27984f91f393316662842519ad342620c84231fb9340e6818419082a44e2681d111084643fa678c61f04a9335e215841b21f933166628e9308323a02662c423082a3a2265ec5cf01b2082260fc54b183d32c62e085c517a132962d68441193f4a5c2f581ed03e2163c39e87b6845708ac3b385e899231a243564c8981220b0244ec221113a4d342e592f298eb1d848de4c618452127c0824c5b8d561bda624c219251a020405d80b522be05f2619c18903f2497a618c211037130ae10a84892691307e3ab9324982719fc18b4c0d905212ca603c111021e34c25fcc5cd0b961a1c26a4bf38eae496a5cfc29b01052a062b78c7517fd033620c80cd1501238e27e8d1a819b033c5cf8cbf0c262fcc6c3863b08aa114422588e31b2e033401b857109ea4e7a5cfc0cf173d2fce241846897c71ebc8e481309787072496f4bc1808209125cfd23f19d92e6e01e8c309707042454acc9106312a3e178827095130a3c1224a81885617342e78c0324062fca471c5cd0b9e30ca080c10101551a8e351845711c51a8e3518be291c71a8c4718a81185611546474a8186822a0419d80ab0e7e1cdc0fa81fd0e8a2f8c22a83351ada376c6a7839f07ca1bcc38886d517062cd41d38b9a9503316c22a8dce933b045c34087a491c7120c445c46901550b3e167879f836a02c23c6c5011a351bc60bc8c028d4702ac066844b08d115c601c861305a636c2066c0cd0e6e1d242288678895b0fcc96980b08957042418a4469885610642118d87019e3032066c0ab019a040620c8c85019e10ac5f440cd88d2033405585710202184401d84ab095a369c6dc84df0cfa0fcc3ff86a310ca08b41198cc5066a34aa351c5cd0b9e187c30e8cf124063602256c0ab0c221a8c21584ac8d4700ec26f8bff10260fca256c0ab0202304c06784191b1512ae2b880ab020212ac05586a3151e05e42b84401895a10043b446a388d203342b8803b0156184426f83f30ffe20a43e686a31a860cd467086f102f23092378c8090f6200ec68e46a38bf211a42b884df007602ac30883f3100a21c40bc869f0daa10ac5fc46558f9a045c00645718e8a033439b86f108d202ac32a85710daa1b4c6aa46558caa02aa2b8c5710cab109c7004571807618442e485cb09e60fcc40288710ae2143c5e08bc50b2e1a8a2b8c4f30c2217342e5811f197a1352234c0ab08d2379408084271be911a606684690942143c2b880aa8a37033c6cb44698076383c05586551a2e379433e84690c1e36bc04485cb09ca0fcc3ff882910ca146c5f58d39066a335c1698b1e8a37345c6f285cd0b9e146c2198b9c8cab08b41198cd7066a34e2234c5cd0b9e187c30e8d032406365a066c0ab0f1a346c44584691bca033426c8df50ae305e42158c18819b1e34055888b019a11a401d861101120fcc3ff85711a36379432a8117067234e232ac0ab0ed2195420c8d968a3712b43b486551b2e146c02a8df502f2306232ac0510b9a173c2064571845a0d0466b446988d2137c68d84eb1bbe12ae2158179182511a606680891a3611a42b7861100760fcc4048785095602c40d3859f237112ae1a082d3199d11a62e580a103ea07f423488e3151111a62e485cb177e069c2d291b8819b)) (q (ReplayFast.packedGroup 6 0x1d0c48b865f12321834a4785c10cae53e4a738b110d3a4ca2a7cc743122e197c48c860d291e294c10894e5162153de2628694a9eb2b7ca79c30113c5538e10a84890bb9247e3318b21290a2b9c2aa8b070cbe5264490891f0e86523c57a836d16a2538c5924b5182923122448c20f076e22445a894aea9e31a74a6053298ea22b8c57d8af1079e1c0c35a93289bcb197c3318de529e20c0448554f18cbe198c6f2921529df0c044865485a90a2a9a573cb0715ce0c044f55439a87227d2a70c73d06465382489c913122a4852292c3f70a4953b60f7853ca9d746cc1258047020553a632f9499242a4824468416986ca0d8c0b4826ca64f0e74993839ea9cf065c1e094d2a9cb538c66686b515e2508c5275485a90a2c1aa71cb072846295aa70d4d3073a067c15f54df83fe041aa6ec911121e4852a6dc1ff020953661f683eb0b12249a499c933126a1832a6bc49d0205520ea418b0ea9ab0c0452654d38e7a0e7c1d0823b06460afc0129214a8a7169ca2954d184e20a8aa67c18323da53360b1856a836f08843a5873d0e921cd48f7827100c6057c93f820902fa02840c4812d036d532e10d80d9017e53262488104a98f12fc2208588a98b065c1e0831b073d530e2dd81d8a41708dc11d83628dbf482c36f54c1a6da1c0c1d8888f0e2d52fe2e292510e02211c43754bda6a20822a5dc5a723060ec40c692e4a9733d847b185df1eb952de3cb81b8a96b199430654b3842e52ca352c6a50ace1bd2a59c75b06da152c2ee92f710b51b8e2ae86e2a9630c8c1cf54af8ea21a7436e54ada9461832a55c4bf147552a62db87c2a7b34f649ae8e14a94f056c9e652f791064bdc34b9324863f096418f8362a9271cd43a19492a94b245c48c860c82d714f429c816b081d528e1f683e90a71528611d949f87da1a4c306549d925e24c4306491b92362474306549b925624b43065499923e24843065497863e0d92059c36d016552562d68588a9271a9c37952f78d6e056c39e874310721f6c97b549182c2479aa47c31f24f55236193839ea91752245988549165152262aa854d164d521e20d8fe2a72308e411b9390a5ef149c97b84a106221a52390c54b0bba216c3ed8883268a0a0405946e38976474236fc6e30e421b7a6f2c8b1115e1832695cd2b1bc95146a288b4895732ae417b82f91599521617e8ae6a8935124556548393e60c045764cfb99f627c2a20d44105f62d12a40c569198151fe2a68822a8fb0fd440881630ac614faa3dc485167951e62428b04a8ef12749245475a5de2c22a39c19903a551c61d587030d3a1c5aa2cc5d128b2121417e8b04a8df1214565546da62251ae15f809524fd51a60728208a8cf08444e352ef82c64bbaa32c75727a1518e24185d4a8c312144f4545f812a0afaa0dd41b284a0b148294ac1a8be2b0417c82f715a92b065a483031581517e5778ab105fa2c42a2ed133083243e2a2dc59103ee1502a2ccae5090a2baaa2bc0d11047056c41154558e02063ca29c71724eb49d40dc5451968e1a7459f4ab9967e0c0c55c544f876a4f7255ecabd05ee513a55ecb4506062af2967d2cf26c9513e17c8ad090470fdc35b8822957f2afc18182f7168d2afe55f82f915a5513625087bca8972abc58782fd15d9512657582fd1619511e14582751c99510e85a8419213d405ea219016a88b121455250179fd609d480b5249a4e64922a21c28b05023e92a20ca1f287f0be4502543d960a50ee1808ae4a8732bbca1bc301162133ee586830115d527561c782bc93a71ad49b642ff85fe274c4ea830305ee27ea4eac9e705fa27824e9c2ff13a2274c17c89d485ff33ec182830905fe2b8a67dccfb060e0bec55a543586364632a19c42b20a534169678d04a863056c2935221a442176a8d7d1af0bb150be78986d51e2950b6a168eb5058a3b3aa16c2d305923eaaa15c7530b421762a14c5ad0bc9208e411846aa84f0b4416a8ebea84b34247f554238b4a0edc8d154218b6e17928d3c5ad234d507e63084570f85507612c82a4a837342416294198832411292bc75b24ae1ff28ebc1e908d545568eb91549c8339042158feaa82f1554a0ac48527b9504e02083f2a8230e54104540f824a0822a06c0d9011e024c65e93df08f51eee16e8c7b0f76061aa05c625080550260d1819b09a5501e0b683669b3336643d352278b6e489aa02c7352379500e2458757280308542aa85dd22cb45940794c7b8c4a31ea9ffc5150ad54ff6733841b213d4fee822841b1ca54fe63e487a904854fde10783b711211fd642387f4a7eb0c6c55052638b76498a057c039015e4e0e9c18242a5cf063c9739306837f31d452f41bd837a07740df53f386224bda911c18d24454f562b293d4a7e313e46335343a7ce01ac9a153ef871e0d229f6c06704dd4fae9f58e6d050239229f5c29704fe402271bc29304fa38da216cfe9085a3fd20e1c08f03854fa60d183a2a7cf01ac13653cf81b64f3a9f2d3e507c14f5e9eb8e40a7cb2d4437053e38d6a33328aad1551d354a460fc929105d94f8674584191d414f7e03485330821335e66b8fa0a2cf003c8b341c38386030a12ac7bb04a93f7620b8fdca7bb085c95b53db86660d929ecc56126054f5e20d8fdc90234f5c55247d9902217721aec87f11121f643fd835d03be0f82948c39101324a429ebc3f71551) (q (ReplayFast.packedGroup 6 0x53c3a182fb05f222f4a208a2311761834a478a0b036e2ba44e341b78d6a198450b80d10eae170432f88bb117a18341e786630e7a195c48d94e7142a0abc381872f10de1f1c3f482e507120e341a881dd03224f8c50e81b714312ba60a782fb05f2198450b80d10eae197c45d88bd0c1a288c1e786630e86260c5748a1522c637d450c51638b4a1d5c34e85512412216443b871c9beb1d5c371890f1436287469cc54b02b627a21a9c65f0cc21d0c11080811bea49ec1a987c51a720584a5091e302fa15040a8856a9beb197c33186610e8612740408221248e07fc06a91e702fa09c40a68151027e0aa415191e3046a15ac2a083ed26a137960f692cc989300a4013832b24292d467a48f4b0daa3d025a3cdf51fa60b1c7d84b298cc21d2c3a48743242a458c6b394bc960716c42c449838cbe0e941d683b9130a260c5ba94e10c192bb60f794da95d316941dc92ad15cb45649b24a0795ca281c1838b4695cb0bec17c8a20921f068c48749e98b32063c8be49338b4a46bc979492d804a030ca16491f842a4f8a48dc3af06522852487c5b123492176025917086530f0419446a5865e0aaa194c323272506de2d994aa829f1d0c0a7865f036e1924a4086a5029e06dc3249493029e06dc32487430e6a1be42b1854318ea197c33086630cae246c42e8329123e244c11080810f8a5372352d49329350ca632f8de5294906de32f814f0cc61cd43a18c75065206dc3529484836f198c0a78c750cc20bfc32f83291246512462482210cae1d0c2a7892d036e243c0b18563260624be9ae8184836f195c3a18aa3153a2a94a3e82170eb606da496c2210cbe1cd43a18161246e0d9c34492490cde1bca491c56926b1243e499890f29d20bf410b875b0d6e2b942ee92c9294d247e492892324292176486890b24290ca658194a4839712141fb81b790ba17720a7c6630cae1d0c0db81cb15da24bc4988661242a2c643718b29280a520ca25814f15f20ca49ac8b310a92244a194c5430aca244c598414f8102088490a874302c21f1493d817d0cde0ca40a79351248d072e0db87350396089491341cb836e50f44f481cb0cd6020448f490f960a1214487491f8cbe1984205866d1989072e32f8661036e50f43a181cb280a198c67d9445125a247a42ec85d250d247e3318ae90cc2195c5a8891ea88b122ca30543d8cbe19843a186e302c61574a51853f242a488e00e840e96a33794a5994f495d32c244f6830115d127a632f8661280a06dc33187432892072c624922316a227a493988a6a447197c0db86630e861b8c2ae94a31606245c90a4c49a8b251125a8c6631266197c3308657121e2c0ca5994e893d305843319405036e0bfc110815102f924ce5848aa905fa2ba2489c0d1090a208a3e2c16124f605f419a82aa8f2b05440c14353810252420e5c55529121b8ca4d41b78cc606dc11281cb125e24c41a994832896127c040924703fe05f409f814d26a1072e0db86630396150c9ac83e70aa62b9a0e5c65f036e0894331873d06a61f14489935f26b2127c040946d0ac2040c92381f903fe0354069817d025a04fc0e5814d0b5a24cc13882a3046a0cec9a883a1123224844688911122a249449386b507521e52499c65f0e86482ca47927b267e52644998311063624644688915041e52ea489c353036e197c33086630cae1d0c57393d9125a247ca7a836d12261a74a1c492d8e86482ca478de512324852495c4990bd9244e489891f960a279c243890e92271d64a7a86b50dba221c41e8913287a0c04a538ae8922727a4a5389ec921f2b8c5828b0928ae2bc23e2c1b7044a197c33086630e6a0bfca42864b26b2127c2b0930f0816331403d817904961f1468186ad1922181c304834319ba507c1e2832b26a11f1634e8ac086a70f9c0dbd40506a62cc4591854f0cc6512ca41865f293a24c449781b716a2297a0dbcb0f0eb6085c0408221126224bc3a185a3241221643cb948f036d0d4ea02891f0aa6501448f866306a624ac4968cfb161a51243e28b5114b91f163a1865f2936523c57b836d0d6a22445994353a80a247c33183530f8a0db41ed92230292244c488890f29ea3124a745223842e1d5c33187432446181c304948f149e53d4a7485a32412088404088590f2e06de0db82a9054619bc124924703fe4d44a72c13f02f9488e32f86630e863794a6e8b03044202040b0920b24f605f490a831b025a234491189148f8b198ca02891f06a6085c3e2814912265394303860929f23124a7a86b5199a50e2a7cc663042e53a435a8ccd158153960a494050cbe198c6f28b030102533aa66d4cd0305244e0a482190cbe198c3a18161291e05f46f2808116051f163318353042e1d5c3e294e5122553a656f82fd153d4ca611b823505452c0e581860d11f2242a581c90d05fa23ba489c65f126629842d191a3074a0ea4a708b028f8b1d0c0b0920b291e0d94a7492150636218c46889130ff60ea43fe43538eae170432f86610cae1d0c48b8919160a1834a478af10d6a4ca41b78aa306a6294ca73814918922bec4f394e310ae4db458843538e86245c32f89190c1a523c5788ae30cc22c140688b110d6a1d5c32b85c115c60f3c904885710ce1f1442d88390b461cf434e94c10e022bec585832303460e8c15682bf013a0b942c88353094213142938b08a653) (ReplayFast.packedGroup 6 0x21c1669396a7a3083c55953c9846a092401553a9a99a05f29c9c42328853e562728f94a5ef063c2cc8c3086b31ad41ac52f388363c1a5c0ce4f084a40ea513d20b144d081e905816d280e525c1034a6d97020eac1db8a6c97032e041d48a9aa59f1c0c0c69275a4ea1c628c9ce2323264aaa966c6e30aba52b2964c7570a964e8460f52778d3a15442d09300a44f3ba40758e66a3af016412b51cf82ae07624bec1572985231e463897d0602252a8d7c8c9129a0c044bf517da16a1b4c85b5165a16244d436a9132a2c7085c2ee514d85560a9403c8270a0bf45942ed47898f1203ca1ffc7570d66152c1ff505b8252134a737c41b1cdd41160a491eca06704b41a44e99876e2ace35a836d15653a3e02c940a9cf31d4c6d74deb842a37aa6fac75927a537ae3ab848b275136763ab848527a136361db8ab2945b12145164d1d9a3a287a624c73d0e86516a5b8c5a5259d2d1614d83668fb31f64217407d8476049403e4b438eb20f82594ca7916e20ec45cc44138c5e104a55dc0d908f52ace3ac93e480db03540364a1b9d32106c8834a0ba0b60b7480f4a09884e10a473e4a05a1ce10ac73c4a039b1a3a3c20d90f894033a3c215913293f708a42f649d38c5e102a4e2c1ef2791260e0f794de8f8f1f1c4c189ba8f8f15543e349838a9226b23e3c54d13551d263a5873d0e921cd43e3493ba29a1064887493388364432496c0430105247e047808d0411062e331818a913f3c7c164905e8fab276c24289d689370194207418b8316126c39a91bd05fd126e331849a8f871acc1fb91d70a51126e0c587d500f6092c03a814f09360be418183d904421cd455f86610cbe1d6455b8d510c9619b498787c301ea506c242941f15791f0e9878661156e171c47888f3242a053c39a86571bf20414069935116520cac55d8ab30d660fdc44f8485157a52a466e87c315822ae4523859329e1227e82282c91e011f56110818b093a041c06a865f0cc2192c6a88cc48937198c24d8735113e1f5407a941e8fab062c24d807b049601d444f8221029e198432f849f26b235443258df9261e15940bc83e7157e2ae466e8ac10d3a340c3568689239e1f5224dc89f0936246e22b935e8937126c081489f83161cd432f864b2642227c1258047236619b4081490f893a491a450c0990411227e0a786610cc6227c32f8221114212740838cc501aa103a450c65f0cc61984110814f26ba19b4987941a913f2af4a3782f706a51f1e8f782708ee7457ca72802a8dff0cbc1d1418b8e6a46f40a787430cc6197c0c586ff140e1dcc90587c705f2227a3e3c65f0e86482c331814f0f8e227e6f587c48f8f1d0c905865f029e0bec45e87c5a91e18323b9c7730cc61cd48de865f0cc2195c3e283c9060e0be46fa875913ee37ac4fe88b314021ad430685c70a9a056ca5392f7107e20d443487dd10fe0d6c99283110d2e36745048701295e280c25f89fe8f8b198c33086570f8a27ec59b8b3d1682121c065947e8f8b089433087350cae0f3c17d8a171416286c06886b50a9a208c24185ed0bd6288c2b28cdd0b5a1d4450c89c7297e28723b9c65f0cc21d0c9ec46ff831608943a5873d0e921d0c04086ff230a1f1237fc73d0e961d243a1818b093e0204331865f044a041c06a8271230a0aa21a9d47b168906de24289748317197c3318735237a053c3a18353140e06dc6f5818b291e482c306418b829e1cd48de866306a6281c0db8a05113e1f1c331865f029e1cd48de8deb0cde334c30694e1074a19ec24194e7140e1d5c33086570aaa243c48f8df513f62cf449d8b49166e298ca288b3f042a02a49a380cb0b4a1ad4499930111422fcc42b818b0dfe18f440f8772921f198ca7094e70cc21cd48de814f0e861b8c487891b1bea24b23e3c66329ce053c39a91bd036e28143e38663029e247c6fa8b4914c62cfc4c191628f8f198ca73814f0e6a46f46f5865f0cc21d0c3e3891b1bea24f430686e3121e24b248dc1510cc6539c0a78735237a37ac32f86610e86246c11c860d0dc6243c496830714122714500854b284524b63ab89fb167a2cdc5318b411686032c1e68d389237198ca73814f0e7a312449683a3033e4804985807f00f250b411a802a913f19b432b814f0e6a46f43318353140e06dc502889f13a6246a44fc7570b82247c6fa89fb16922cdc59d8b3f042a1ad49b685a110ae227a48fc91f060e085c819491f93f62d2459b891f167d274e10c8149029e1cd48de86631bd61d5c2e086610cae16ec81b83a513a637d44fd8b3d127a2d2459b8b3b233e1ad49b6818110ae150ca7149d3829e198c6f587570b82197c330873d0cae45f4183821707c228244fb89f913a61fca8bec9fb167a24f45a484890c1a42cca558597168540de10c814923fa075403f807903260654015823504760d0a6f5c93f060e22d2496c65f029e08ec191832f0c1a37ac49647c78cbe198c39a91bd029e1cf4a7094d3033e0afc1ce87c7047637d449f860c9237053c3318735237a246c5035033941227dc9f189fe92371cd48de83c50cc60af448d87c7042a0f744fd4a05940a0c1ca20491b8e6a46f41e28663057a053c3ab87c7123637d61838ae986da27da48dc9fb1692298c59d80a924ed1f1e0a7874b0e7a1d243a1918505ca0b1c397d033084640da172d093084642620dbc65f0cc6))))) (q (q (q (ReplayFast.packedGroup 6 0x2dec25c8b0296f71cf43a185590dde312439487250b82267c4d094b5098a162462785910d2a164c54581a306222dec8c183b10fce223c38c4c9f898a52d2624c6ef0b8a1704542cbbb0b8a170437784830ab2171c5d3847d169a170c5e5842313221edc23c80dd01c2104431585b124c22df41618d1f055e2c9a4c8c5c50b8226a42e38ba70b862f2c4d5873d296a12fc58146ef950a158465486ef0b5a170c2e28bcd0b6e2ee434e8bce8ddf1584a9685590906327c2b08ca90b8e17144c885c70b8a1bbc5d44baf8b8e170c5d74bdf88f21edc295840503f21c242c84bb7989211e2384c7090c192e8e33087b68ab3171c2e285592a6211045d18ba90b822e9c6548bab0d3a26425d1c5c50b82171c5d38a85890651fa4c8c56517391bbe34e8baa8ab354c422085c7090654f437785590abe2e8c5db89910b4e36d45424991aa7a171ca9884410dde157c4c88559174654bc2268ca90b7e2f7c2728de30ec65492377d52f2a7a54c4220844d1952171c2df85c1131a2ecc2ad86ef174254dc5ef95252a7f13946f1552587d65492a9bc5c70b8254c4220953d1766156c5d084f3195154962c184c52a4954bea9e9531088211342118ca92a6e54fc2e3855f2a5e2e8aa9bc42309ae12e4a9b8de8aa7f171c2e0952f174154f6a9885c10b8e11042b08ca9176a170422085c70d3a54ee2ae8ba0aa631134a9685612a6154e620a8d9aaa6f108c65495170ee2113c4028c5f0c2a4aa2a98c5c30b821134a9695312a6b15745df55318b82170c654953117aa54ce34e8bd6aa6311342b1952caa5f13cc702552d8b8617142e0848317961d8ca95c2250bd554a63a184730a81549e2128c1caa4b375430655238c522ec6360860c975f2ebc34e8bb0aa43042c8bc551f8096030aa8ece850c0233aaa8dc4f31be554668fc81b1103210fe42985aa8117171c2e1808b0ca610faa59c40b26ba30542958c10a3f3171c2e194b28a07140c8fc55178b86171433e84aeaa2b02440155513811a024c3db5511851e4ac2a59c089087132a6a598ca9007e10942118421082a308c7098dff1b3e18ac671852b1bde139ca868771100a0fcc30c8cdf0542158c325550f836216aaa86c5c30b8a0444258484d8872202c426550b823e00aaa84c5611749541e35e91d0a9671094611842102f237fa18bc681062d30f626f8c668f83186461e44ab8ac652ca120c27706a208fc12087a70bf212aa118c2310f81495e10b9256973f011c02f8b9eaa0b0f5435f874caa07198ca3d54ff80d653fa2f3c2250bcd5406321860ca2a3454413854fd9e06106478e5487a9fa10aca4354ff8c6e103aa7ece47083238faa7dc6c50a7d53e61c982c0a9eb198ca78d17329cb539417752e5831a4b9495554e98032036c13791728d171a3c345874ca9cf1b043a6868f0a810c2e169830aa7f34fe405654e581b60b029fcc7c90efd126e8f1862b093601ac8b9430ba7f20c2aa70c62d04dd45668ac838ca9bf126433c54dd8d0a1a0c3a654db841a0ee405481baa98f1c24a6354d38e02166c38941538286054c91e52f7873e04ac386870b099935561db92f69aa735546a98208a99b1aec35c860c8ecf1d848e1422984521d9c8d453a78d7e4e9aa61c4930cc252f63b18678888f111c24054bb83a6028415954b38d7a14faa56c6330e9939be73790a893a74b54179866913a552ae3af85690bd106560a3813d07ae48f41048195253d52a69b5802b247a017c1794cd79fe213e466b500984ea0a1c804401d802a007404154a58d5a0d227c7c14903b139de870842b1ced3dde7bb8f8e97c700f45f18244a933181c30493630055488e3029222a92f151c4d153cd8d6615349e654918c02126aa47c08300b6018423f5489882201943db548580c2020aa40c20d077202a497340cd819a02aaa3fc2250ad251f63af85eca8f719248cdc75d0cf12e6e30c8b9a827703ac169919b00e504d609d800302693dde20c8f76a8db0fa4a364ac794922b541d88ac6a8f308840a4934f03a1510ea219393082a429a141c031050545a62ca9168a80f1b0ca4b431f8d860c7a943c65d250d359e3608d66a7cf1b0ca4743298e160ca2371c6c10dc54d0e3649406a58b18dc9f344638b8e118a3d2c2330f494a6603a92c49ddf4bf494c4ee79dde106477346318c624d0aa37c1510a2d51b6317860ca1fb109c20b90fca8b7108c873545980c2354224ac49513f52e3620b8427084243f25c5d23309e213647cb4a75971a29d42cc8b8aa8a3105421190d084db017c13651458b52200e42888029fe345142738fa09e5b3cb47f88f329e5b139427c8f2ca89751e4586426b8c6209aa3e0c6530f82061a594caa3155e0db454f4a6d8a5604aa504ca6d165128165048a04a893085c1088a48a2232a8c9ee8aac9c4f13cc1f94e1f9c3e10647134fbb8856106c8884c6d811631b226ec4dd09da450a7d9cfbb09ca3ecaa1ed15f2435466e8cd823ea8673d9c2728f5ea85b0dc41b78af084f30a4413c900884db18c413650bf89f2139c85f4e31a85a38c42728e34a85b13e42738e969fe3139c7f8541f8cfa1a8255bc2f9156d502e4c18de5020e32f424d5405a58615aa85ace67085642d2729d4051caa108c7295405884a50ca9f2d3e51cfa108c73a53e58856109486e53d985d20afa9e9d15f0309416e349905aa72f) (ReplayFast.packedGroup 6 0x742df848323ca2a4411285ed0a862d9433094dc96cb1cb42e185c507a20f545b78bd917222d941a888909523170c2e28ca5152128ee342868714752d3600e85c50b82170c5e580270d9a135c03286ad0d0a1a1c220859103f2456a593c20508fd2b6e0d1870d073d009e01385c5003a17045a68a9319622f4c2d38adb164e0edc9228b92964f00740138cb10b8217145a68a9300ca2f4c2d389ab0d4e26a4a5a85c317961a5c39481e703c21c942418717112e1e6c22081bb0f6e03640778a3895b717142e0806517a61a5c39481e703c21c941d283330e2e48dc44b889916ce1e6c3fd81bb15b62e4c59394db266628e256dc0a103c21c942e285c107c203bc1b58a3915b6036493f4b4d804e170400e85c51962120c0a487671726327c1e08b2725ea0be45a64c9f8432170c2e085c5179606642da81d4804f32940134baf8c56338a013c01d0b8617142418bae803b135c03285bf0906009c0f881ff040a036400e8c9f1b1e17b42af866129ba1ab26c7c0650b8616fc2e089b313622f5433094dd19521bb430684051b1d32a635e853d09a6004c33084830dde20ec324948e993f009c26b82050b7e019433094dd17bb1b3435644738846549a00ec027040a16fc032847329ba0364241844108f20fa42028bdd0ac61af4377801d10752f7626b853f8d5a019223bc179194511ce01381ff00ca1d0c23b853f08e61bb46c744738e86009c0ff84770a82019434384d70d59009e239802688f71824356402789062f7464f80270f6e11ec2b085c30b8226c4a36402787d6327c2418bdd09ae32a4269852b004e52d423f4d8f884654e2654cbdd0ac2327c2e085c31362120c0b1952908fe101456e4c9f97ba327c03286870d12170c2df85c10ac2058ca9494dd07aa2dbc5ec8b6906a22f6a64fc48317452f760328473193e1d0c5ee868723a12f763a194a317ba52d264fc47300ca16fc24187b708fe093c2028add17bb170c2e08483150a26c256ec3eb0c1911ce2418661193d093ea6e86870d06080429e406589060194127847328521d8c23949918c0218142028990833b06740154473849e01942e385c50b8211cc5d3898d131e2b743628bdd0c192b7603285c10b8e11cc56e85c526062e9a5eec4c51b1d2b762e085c708e617145d3806515ba2f746548d8f8d8205aa56ec62b15b932a62e085c708e6263c4c6860c97bb1284210842529652646a5a847f03fe53ec306447380ca11cc463c421082a363a239c24f0882108456e848308fa264420284730a6a093c1f680650b7e17045ee86610f6e07c406c91b7118e1c248c2401d8eba19243a6801d0e11264612780650882264456e862b19c620ea4c8c4831b6911ce127844108e520ee2108425182911ce2e285c108e6093c0328ca9090626e441d859103f21edc3a1873513222eec34e86f5196120ee241824f189217142e08473135226ac2118ca90e7a1c2423c862b25d216c45dd4473849e019424185e5250a1d0c39e8473107614f2942c483049e4a140ff8c9ea50b120c03285e5049e14f439d8999193f11043db499983f211d42c845e58a7614e40ff874308fd093e6548065049e17942e185c117ae26645e3c1510a2526662e185c10b8a2f2c5df869d2a0e2f522f2c5c30b8a120c2f28999175f51fc5e649998b8a170c2f28bcf09060194654869d169e2ee22f2c24f00ca32a424185e513322ebc5d8c22526dd2666a3e86bd29d917962f280650906093c29e81ef26ad1796032824f09061ccc2f681ef0a760fa42f286c50d8216dc2e189990c192d3e2db85e695bb0194377c423084237da127c24f00ca120c3778a85844a17b2377c763049d15663ae8bd4849f171c2e185c1175a1bbc2e28bcb0ab214d420289b107da01942118ca90b7e183425d868f177e2a145d88bd50eba19243a6950515ba0f5c5b78b69049e2d3a5d8c5c30b8217145e584bb2a662efa542c4ef1bed1bbe2e185c1193d15662e085c30b8e2eb42e28bcb07da0194241855908fe1d0c98145598b82170c4d885c5179601940ff94fb176214fa032c5c70b8617142e084830ab21bbc0328bcb175a4a1424185590dde171c2e185c100ca2eb42e28bcb150a32a44de840725b61edc06e8bc72a4a139427c8c92aa4b170c2e089b113664a7a974c4e51bd1327e2e3866117592f1e2e185c1152e135c5eb85bd0b4e54fa4dec47908f61d0c0ff854080cb2f1c37785590b8a170403292e907da54945e989bd193d54962e285c1090611e42958bd2a5d301945e386ef0ab2170424189b9176e0fa496d89bd17bd26e62e285c117a501965e38a8509ae1bbc2ac848300ca26e42b586610f6e11e40fc80e10b22104439d87310c561bca4dcc55900ca120c65486ef150a2f1c34e85c1176e0fa496d89b917bd4b6e3308bc69373158c4dc40658906108c2ac86ef150a2f1c26b8065250b14ac6da4065890601946dac66108f101962e085c50ad6134491b8b6725aa01943158d3d1ab60d446834065882201948ad4d1f88f211ec39e92da989316242c5873d25d12f1e2e385c10dde17145d38ca9150a2ed434e856317652c0e0d19284950b1bbc2e285c1150a2c0c37785c10aba2f1a581c6ef0b86170462495350dde31242e385c12a76120c2ac86ef1892170458187b708f207e41f4852b17be162c5bdc5b1133d2c0e2ac8c490e7a)) (q (ReplayFast.packedGroup 6 0x2dbc117833f192e043c3b4805900ae2edc32992a9239a061c6368be5087a33949c3838705c6121c23592bd0e5909064398cd10f5634cc020861907a60f5c6b9824105ae0b3c12387af0f060b2c68c82c3010a02b407784511b850b2e16b82470f4e04243dc808706fa0ae418991cd0bf237746d483190d0e14042be810b09a5090666887ab1a6635cc0208b6f040208140f981fb07ae314c9888d1906fa0b2c1208d52859f37c46688873008218643a081fb05ae091c61e8c2d0f5e377464b87831c1e0b3c2c78cad1a3121ce6688dfd131a21ca5dbc44d1b5126363d58d331bfa010430c8b6f040208140f981fb271a346416682470f4e04246a9835104ee304c004898c96a713cc954487399a2010430c8c5310e635cc9d88df116a613cc9cf487387ae4c4468c87ab1a660104165887306fa1e9c3dc91cd089e36a23d5d3ad1bba2edc6fe84e50f5629941988d7305ae319a5dbd3ad1bba1eac30c86970672325c68584e70666318c6b94bb38b9a4aea5d4c6010c952e5e06b8b93843602fc9c44b918d1a0cb248dc0d7123631825c3c3b126c92e1633e811124852dfe30c92a896f70114a854ac5958a2dba5b4c1f7073d2d9e3b0924496cb1d5c69c4b5b8e1652c2135c26b23c219e2450c2c3012a22825acc57f09992d3e85f9432862f045c18b4b4d8892116223dc47b06892d2e26c84ef1e312b96308861522952a4685c84e71ec10e261d58ae5071128ee89a84e5225527ee3248cc0937b0f540b2940f13631afc1b249a9863a0d824cfd2c103a11ed601b81af016109463da87a700121ecc12849998dda192a4c8c65d28ad231e026824a8a3717342e7847288d311a44638c1888d311a405584190a3511a63398468931b0b7412a48c78b9a173c215841b015611cc6cb44698b9e373c2348415084a02ac6cb93a5183122263a98d04908f442c27291008bdf17bc7aa84e51ea117be27c84e7210d095604388470be217bc12a82b6908f090c41d87a70bea1ee415b483b9b32090a41bc2250301209696280e329fd200e2d2821126011d9e2cd88928e5b167496e4667908e20da2f2c3d70cce1d32032d2150cf1009e19f8180803b17142e185c7003a009c2f29509004e17942b080648ddf0ccc8c640658906009c2d686ef0bca0074032947f25e217142e38b85173a150c3968ba9044a33742f58bab14fe1ccc1db88910b4e2d646ba816127b51bbe2f28565004d11ce315840a833b06840ce40278b8a17042e3801d174e17942ae86ef0b8a17042e3801d174e1794298854329fe009c54180650e5a2e8423986ed1766229c9b38b5b170e22445da4473803a1bbc239935d0c020194356801d0b82171c2f285c50ac62e9a377c5e50b8200742e385c5174e0194377855d0ac61ab2377c5c10b8e17145d385c3175a1a1434386830a8207dc2c685070d4e50122f2c01d10761bbc9d288c6804f00742e385c30b822eb42da80268b7f058c10c817e804f009c032801d0b8e170c2e08bad0b7e2de42f283c103b117963868199067e0ce41cf45bf8b82171c00e80650b862eb40cc85bf067e075c412821d14562e1c5da83ab01de31022dfc21903a5140e40185aa89730cf419b839e85eb1c2456e858e804f019400e85c70b8617045d68a3b0332263c4c685c5174e02e4060860d162e113c934858b24c212e426382c10d5a00ac3b382f5170e0be45a5401d89060074281802700ca4a5c2d885598eba1ab2281c5590a0514fe2b28483169d140e28185c10b86007429f89b10b8a2f2c3999303080a4b3229fc5c10b8617145e5855d0a07140c36680270a7d15663b1801c8a07009c00e84830a0600742e185c10ab1140e2df87330ac2058c11285e70302140c8e845bf8b8617142e08bcb0ebe2f32013c01d0ec6009c0328687003a1ccc2e185c50b822f2c8e885c1004e170c00e80650b8a2f2c39681e10dd61d945cb8bd717aa150c2ae8bbf27ce2da4448836d152e52bc194888916fe1fec1d58b42804f0194343801d0e6a1cc4241844108f226643db401d80ca120c00e80270b7e17943428687133e26f44c889991745264603285c30b8226424cfc0650bca009c00e85c30b8211044c8c6a9177d17964d485bf004e007403285c1090617944fd89910a0e267ca5a844117bd264624185bf0bca27ec4d48027003a17045bd899093f70fb41f583e9176d26464c8860c8bcb26a42df8027003a01942e185c1090626cc5df89b10a02141c2f284050c1926a603285bf1522101401385c10b8626a44d8801d177e1aa44fd4a918b8600742e0802713522efc03286a9004e16fc4d485c3003a17045df89b11366019424194b508fe07fc30686c5267a53ea4fdc9b30c1926a62df8027003a01942e084830882312468f83ed0d0e12e4202899f28da1c2497545bf8b7e007401385c10b8a2eec4d489ab0b862f2c4fd94c70c1927ee2e185c10b8a2f2c22085c30b8217145e580650906312468f84fd0c561bba2dfc0270b8a170400e8bbb0b8616c45e54027804e16dc2df801d0b8617146528bb88b7f1584652802713f6120c2f685b703de039c03285bf0cc2093c65486ac93f7009c032848313f6141c54249fb803a170c241856113f632945184027890654aa00ec5c5004e00745a685c3194a2f3a013cb4d194a009a448c36d1121009e03284d7004e1b343568c91169a) (ReplayFast.packedGroup 6 0xfac0618458a1c3438426f90eaa3230544288516ba60a25ea2d7c5af2011450611294aaa17716d480446698cd242ea889c9650e022c0c4bd510392f6402446d50bf87ee4a0c2a48722a1770fa41f580e3090122d61f690bb09ca43222ebc5d706120bf445a45d7915a0c044794559a10e3cc42ac8a1b0bae181c85f91030d5a15ac89d5103a22644ec881814923f9440e00f8017220619240418179017e076289dc3ed219d440e88181790ded444e0a488d70dda440e1f483ed2226106488184e71ef9444e8a084e71f3942fe1f6855f217d442e1f483eb0cc21202867d13b09ca452285fc6070d5a0fa41f687bd005208640a481d5032e0cb41a34dc987da157a50dc3ed0a9e154c2a389bb0abe26aa46bc3ed2276139c7cc45d7a012175c4d9859b137d175e80485a10b2a26da2acd0871e62239c885908711ce3cc485f88ab091608542a783e907d60fb42eb88570ab244c46e49113225a43ec8b58db511b91566798908711ce153c1f483ed091e23742ac913b220e286c27383f71f3223840b7853a8ab33cc484388e7217e22ac10a854f0916175c42b860707d20fb446b90cf22061394273910f1efa15640bb83e5214a0f6c46d48d7891e23741f483eb07da10641fb88e10f7a235c33983cd228244948b5c8e70b820fa41f583ed07ee118447087bd0ac6235c47494050eae1ad439d88670b1215cc47250bf91ce153c1f48e0b11ba1214885849d217d456e39d9404a17f0fa489890fb083642fc0bc8e90a217168447550bf87da12747c684e72259421e3b18225277140260cc92fc9f1f3e3c45882f911693e3e18394ee9e63237c7c791dd12ee3cc47e6c30712413ea624784789e6302fc4604dfd81c645aa6d4c3a10e62470a6cbc219029207526a8c31b13611f164ac87bd132d05a635f8363248205a20c9c1930287050c0ea435380c2033c1a983d71a0a36bc79887c50eba1d346d48d51246207c404180451b2d363ea2493048f8b0d4c7988d051bfa36bc9b5806107d21f1406b92311b1e45723e2c3531e6234146d783e902c61f140f8817b22e614f431b915d231a1a4c9b5860c9ea3509c7eb4f318c662b349ae915d25f530ce1d5870318651f1668283531e624bec6d7915d080a4dac1f487c49e630d4c030840f29fe1804a7a80610106011c02283531b5e058c6828dfd030215743568f2fa7de0d32656ccad13b53c7e10c93189b5345745668d051bfa36bc9b58da89bfb4664412c82505e136a6412915d02da36a4160839706c937c652983091385377610c94729b9f123ca7f4dc3875649da6aecd5d03a536be96a92fb1a1936a603083e90022363ca424d9982c606026cbc1630ac606026c7c3d7044201ec6c7882e9aa34bec6a882f29b1f026499f4d3386be26c21a9c35319c74d9c17f4cb18d16134a3ccc7990cf12b3631986c919c52ae624e92a0956b44d427c8f8a86a7127411092711a0a34cc33c876325422ae41108cb1258a2b3455a8d8f06a60bdca254d8fa45e405a55acad1156a2b4c5658555090a404c16e930f209d2b36030840f0c02343468286790ec64a840bc852b0aba15646c78ad115a62b545668acb0d3a12147c884e7225d363e9178bd4957334cc55c8d051aeb127ca5e4ab9957234cc6828d569ae70eac9b24d398aaa18fc3ec4c9f8aba474255cc221196234e455c9223157f0364a644ab9a58a32c46998d390e660f6403d822107d219d40828aed01b2034c9a88d0d1ace35cc9178ac11aea47440bc855d17aa1ab464f8ab9169e16841ed8abe9aeb131c25e8c969ae708849628cb11a6634e433a810507d201840698aed1bf24a7c94c81d3074a164c1ec922f158216ec55fc3d917aa060464f8ab90a86085c444869d157d34e68d980f50e721ccc03d8221019e01841f4844f0f3e488c686840f02c620bc300891f00560464091812523a21574a524d3399621e6268fc275154d34662d2821124dd32c624e8cb09a1719746d74ab995722a9a658c75d1a0a19e49d280d90f3e08846584d058cc25162672c22125a533465bd81809963113c0824abf957e2aba656c30715a132a648f9468993f2af45564c1998320f921c4c7030711325e2de8b4c99230b9c95f82c094430ecc4e749dd9442277418189f286bf0d7ca0845858b02161422c4c639fae0b4c77c4c618b6e1442629cdb12615312610c819503012d2e5a58f1709ca3c7a616c33d0ded2f6611c806107d2010ca8a4bd597aa0a545ec4bd5985a2f547d44c2d84fa2f6260cc1f105e52f7e8c8900697b32f547d182811f992f56145900895bb1a1c56e4bcd979a2f3c7cd833b21d12f3e1a0833d1edd2f367fb8fd7067e3cba5e5cff522960cf48734bb99fea0cec8734bb78e661d0c33c4a6585820af404a82f2931b115c0ea48739d8606c479847aba38e04d2209c66108251e7e06c8661092e1eda2afc1630d7a158c29e4463879e118c94344958ebe157c24a472d82c24fb22bec46d29fd0e1e13791e100c60bc2189c29f244a48dc32542e388da103a167c6bf114d0b2e2cf92e6848f1984203847e848302243cf405794ca015c9c68d19067635cc100820503e607ec5648d5280af21cc1208057067e0aca02bc241271a346466882cd10e6015c6f88c2d067e325a02bccd104824e3468c82cd0c32010412387af100e1e0c3d3880b0f72021c43987ab1a66))) (q (q (ReplayFast.packedGroup 6 0x7c4bf80af010609cc41d83e907da1df48fa84df09e613d41f783f1220244fc7c98b69048610643d3913d0f660a7c80d80590c4a095c1a8833921051df600b801f12fe02bc041827307da1df44fd8fec8efb005c00f897f015e020c13983eb0efa27ec7f3477d8efa20ea4fdc619150d1df62b78bff07da4642057c83b12fe0fa41f583ed01ce02bc7f38fed1fbe47d420a8fe901f63afc01d8089015a1df43c2880b101227ec9544bff87d60fb44cd92fd201216244d281ed0e6217a48f240af907625fc30183e901022ffc057864b1c16471c61e83e907da44041438976815f25fc0408bff01ce0fa46188ca5250a1074309828f28ba03eca7e80af0b4e2422652cbff0c3201041f98287251d30c61f483ed2202442430c804109be0a3c67c4bff87d2428c99584150ce642c241dc97f07d20fac7f99107223e010420a84192262451c41d80e701f63c6c0448a0b815a1e0c3d78cb49077010430c83e9220e25fc00f8025002e020c139829f0486430480f87a700b2189441d87b305b6282c12b82c306a242241c7897921c92e2e63a80c896d30fb485c4b55a6aa03224fdc5f1011210ec5ff845d1fe627a62288fe8880319f4350882910160424119811717d60c649bd840116aa31b4972498587d60fb488c84e71f09095601c825493030cec0c1497f87d2280c339915492f70e941ed8b67019125e69aa83db019125de48083f711f925d618d836306c21cec5b449658d7e27ea4abc75f251124fe1f583ed09ca446248cc73b0e621bd246dc62523ad22f61f6923310fb3e6c273913e8a7f058412c921310fa05f419a82a28a3b106c78044db92c61ef44d740c9819226120dbc543171505a62478868819314fc4bf87530192236c6e488fb127e0f3c4f481b702d240244bd859709b625dc45e9103130249c44bc89190e26225c42f87f10bb617540ee851d0af1246626d897702d2032446d83ed0d2e488a45ec7530b820fb4435886710be223c2ea87130a861a5c28744db8a7e25fc06488db02d240244bd8597036e27a43a985c11b9223ec49f83cf117a21ac433885f0fe2223c2ed85d50e26077426d8578917b135c29f897f0192236c0b4900912f6165c0db87531b921abc45e85d510b221dc38c8559874a15620b4c9e90a7e25fc3a985c10192236c6e488fb127e0f3c1f685930b6a16ec4bd89771232478438989810d2e25d442b884510ce4734357875d11f61adc3b3895712ca0c6c379864902d125d62c98dc90a7e25fc3a989190e26032446d85bb12ee06dc27785d49233032446d85bb12ee164c0db89e90a7e25fc3a985c11b9223ec49f83cf112e223c42f88670baa1abc45ec5430a8a528c4bc41b78a7e25fc24181b710d30fa41f58db48fd30204081453f8192337446d40c99b9223ec49f83cf117a2604881875113d230c44bf80c90a7e21bc3f492ad123114fe2e185c712f632944ba40c9986225fc064897908c7058c95d40c98192077c7d488bd13021d444f488fb127e0f3c6e4910307da0fac4b28b0312f6170c4348839279903267d48dc907da0fac4b28b0312f6167c0c788bd13021d4488188fb127e0f3c4f485c310d61fc42bc857b104e226c618897f01921e848898979297e118c29f8976a227056495d4fa9986225fc8b589749b930fac1f68703222530c64f488bd13021d4488188fb127e0f3c1f583ed0b8208442d291dd0bb2215c42f886b26da444a4f4c8fb127e0fa41f586570cba3ea44ba48bd8192464c4bf8753186237244bd91dd24e225e447d893f079e27a40ad89570ace1afc45389fb2471032647d893f07d20fac06480d1117a25d4912c4911575372661885b125fa07b40fb92a29863464c4bf85a504221d4c1f583ed12ee48945818965031a0ec43818dc912f215142ec930110b21e5c27c8c30a44b25dc8c9897f07da25ec8e685a504221d4c2a29251258e17628c9c49928fd45ae1f483eb0cc2124c23c48fb91f64afc999898511b645ac1dc8918a2d74afc47d933311b6246c4bf821124b20ab44c283eb07da48948c98965160645aa912c8fb2666246c4bf8669036d481e912920711d54afe5cb88fba6ce23ea95ec3e907da17042e285c7131e26242b091cea5770fa41f685610a7515061f483ed135e46f4399854091ef23dc5818902a533257c3de89aaa52f1abc433528587da451c26f913c9157168c2ca88ab2012231293fc215260949c62ad91c6a4d30fb40ab8510a48b0f0c1f15207a40e26fa921c7310b11481e2cc89b69c47481c7115225a44a167c2d289b2a44b239c2cb88e4a3cb47942d385a51341479646f85a111cd23ee33188faa39f058c29d51c78d7a528a881c3e907da1ad435989570f7a25e247dc8bd0cd225d48e3897f091223ec10a83ed123226143a9910310b221dc8f288db201225ec2cb8701260e1c4c1d28697239e44b427289772447055c28a51cf91b611548e78558a3cb16948f251039c464d2488148fb8cd225d445e91c712fe122410a859308a224644c287530bb6216443b91e511b647844c0947b11f624628f2c2150ea6176c42c879707d60fb41dc94db290234640c4897b0dfa16428f0c5b50b7625ec4bb869d29a547761f685550a9226048e6c55f12f123ee45e830511f5471e45e91c3130a16b44bd8cdd11b6164c24c891929021d44a3f8980a387337424c8025002e) (ReplayFast.packedGroup 6 0x100414f83fc8563073c06383ed1fda0c5c3e787e106ed094606383e907da09447f682b11fbd094630c804104a22f022b9c0c707da3e9c80d8619062e2ce45e041cf80b2007c301834f06a215cc47d8307039e22b413792308ae7031c02c802522ae0afc7d382c51ff9073e1a881cf018e25fc1f683db0ae60a7c8118fa7203640345cd833f1e7515ce06383e906aa100602c802507da18641628bc10f4e1ea4084876d080244f482e81170d022a52200c02507d20fb420c86412202411c2fb811715290ff6483923711e9073e02c81cf07fa1004254d239060623ea200c3fd0cfe031c1f6861508020d4413b8fed062e1f5c43d8d828803031c1438fa687fb073c33f86970622031c1f689070dee0ff430a84011f4e406c5e084e526f110064bf860306250ff6188824d06a223d41f8c6bf06c50ac62008316839f09cc0e7867f018e25fc30a82b109ca1a7c43a887b02121ec418b835117823e9c14f8ff4856309cc063897f07d20fb48808fed227a010414f824520361e9c1a882538f66236a0e7c67f07d20fb40e784192201073e06383e909ca106460d8fdf10f61ec454440c792fe369c1f886f7095215cc0e785750daa031c19d82b107fa094a2bac1cf0ae612a41f8897f24760a6c1f6913f07fa408a0e7c573095225fc6d383f115ca48ec14d83e907da44f488490210c4a073a2b9c4a912fe369c1f886f70ae60cec19780c7211a1b5484545738ae612a44bf8da707e21bdc87390e920e21b5419a80c68ae725e4254c97f1b4e129e1f4932a894b23ec4a143f192fe369c1f4932b067a48ec139897f1b4e0fa415883f104a60d441fe8317221210063e787d111b5094e4bf805924760a6c012900d058e0f6c1298ffc87fb184430f81ce87e3016419e8337004a41c416383db04a640aa0e7c351039d0ac602c802507da437c16383db20ae094e47d82be839f08bc02c923b04e600941f48681062e1f3c3e987d10bfe236c12982b105b60afc82340c7917a29ec4d140af806e4e2a02cc0af24760fa41f5805921e602bc4bf82a10832448202cc0af12fe369c02c84a5018e02bc11e83ed039e201443883f107fa04b419d8bb9179a437c84a867d09ca306a1fec8bd14f624821f8c0c7094a01640e780c7007620243c2824101121ed405680b1041a201443887ff00b2129405783e907da0fc485c90a3218a13942008f61066a41aa0e7c1cf25510166057833d0d2e129406380890076028411e897f07d20fb419b834107fa2f3486f90cd20e204442738be504661ffc40481090ed21e4c18b805902720d3c764829b0c150ff60578341067a031c0508607126a4d5406483b711a207642dd83fd12411296057897f0c2212941508ae521860cf41f890e687fb0ff435640c7818e129691d80ae88770dac49b43fd87da2a441fe84e712f6437a1fec97b179d0e26301864a818f02bc4bf82a107d20e24057897f05420fa4a7e932b28ba0fc499a80af067a114ca3781cf124102be05780c707fa10ec8c790b088770fa420a90a2886b25fc00f801707d2020c8518eeb082a46521fec0c71f96031c1f590ab007625fc00f801701120ff4139808301ce282a1fec08907fa00ec11f87a70f5e1ecc3c180ad002e007c4bf80e70106031c1f4932b053e401c5438c7a87fb031c1f490a287f351741c4c415084644221aacfdf08323fd20e7c3e907da211c20c913d09ca452a063c3f1039e031c1aa85f3039e010414382430f4e1ebc3c188070be60fb41c490df0cfa1a04874907107e6139c19c8f6e871317cc1f9880b0bfa17e4057859307d20fb41c49101082a44ac2298f17011210ec21e80b1015a0fec0c787050af208343b4884b025e487a1c4c5f907d20fb433e84e7094e10f404484a508a60e2420a83f9108d0e2689a833f1f15073e1f58fe721aa1864020828704861ebc40383f3127e261419f9122818f031c5b083f1015e25fc00f83e906aa08b430c8041050e090c3d387af101621943c188070712073c8668ef9082a106431290d921ce403414f86fa839f0fa41f683f3039e1054880884709ce0fe619f8f7a839f10d420c83f90c420ff431183ed07e6135c21b856d0b8612940e784530b7a44ac6e0947f08c613942b98781135912961f68f171696139c19f8eac886b0fa4781845321f10e26057859307d20fb404480b1015a10f421d820d090e03a40c783f90cb611ac880882117ca52da1aac0af07d20d52063c0af07d2031c1aacfdf082a27a2063c0af018e0fa41f69101082a114489540c7818e045408b800b050e2e6c02085f104861eb43f1877d0f4e202c3298b6107e202bc2c983eb07da319c25284a90872171c41d83dd06aa2da435794a3134e2c0c4b58389135d0d561f483ed03de088411282190a76230c4d588e109164882063c287173602bc4bf83e9018e05d47bd841508a23e2a063c0410be20a1c12187a71052319c26b84e5015e1eb43f1878910760f743be8b6107e225fc3038b690d5e528c06383770d9a1acc356895b264643a2063c8290f1217ec35b8355096e26bc4808575086a534c0408769112e031c4614b698c9a193c2c9886f10d621dc42f8719246a2da449589be96d31d8c4df4b618e9e0f7c8de80c8950f0c0441dd36701911e262e285c3096d1df61e683c906e506f60de820d0f110fc61d2897887df1b345b040af802e)) (q (ReplayFast.packedGroup 6 0x73c31f85b311d608442ff837111f603244a98223094e15144ca81cb8cba072a2ffc2110d660fa41f58d9d1bd60ffc4ca88cd09062aea2d9c909126a4c742ff44a7921218fc00f8017119a020c6f5886d06de258a0acc0c7062e05443a98159043216cc2538901120e240c35987010b2e194c31288ee8ca7073c1f483eb0ca6215c2ea8483090a2aec47e4653903e151447e8977090a4a1c5cb88f28c4b1d4c2e081cf003e005c1f483eb010622b4436934711ea215c1e690bf10ce23f432b8307090203240ff925e894f16cc18b8151094e26b44da8597039e181c301931d019248d442d880f0c4a468c1da949c8c4b08640e7801f002e0fa41b5896110da01bc0418e0b13260a5410544a78c0618fc32584a706e217e2253c1a702a2135c98e84a7019114fe35a895a894f085c1f483ed288642f47b28483022204d46fa83ff0f161ac46064159818e056446788e9062e238441d863f042e0dc41ff8483090a21a446e415982b20e941db8b548417121492a415982a20c5c06381590416073c2d287530422176442b87e710b6220c91d853f0c4a240c25389b48c4b073c2d2875304221764311c85910ee4c1a29fc3ed0b621452253c1cf134e1acc31f86e106e20d241a680c906220ef48c1896c8417073c2d287530422176442d888307d60fb434b850726021bf43808589134e26d4481863f26b505662d28211039e0fb428986971111031e0a881cf0c060fb44dd89bf02b2239c105897f00b2144c1dc80c7094e0204482864b0c7e422c19990e6894f073c063805911ce009400b88c9018602a477c83331dbd082e0ac88e7062e26ac4df81510c0e180c29f84a7041514fe4dd86030c96241431f83e90a7e33142418623119201c474483f70801188e0e783eb04421e7c436898f12be182c4c89231129914fe482863f003e005c1f483eb01061e7c4c783f7214e0dc499980c88417056447389bb02a2073c30386030c46082c9b380c9041e2acc4af886d01021882105c623039e082c110822302f60324559895f0a7e46ba311c63b26ce0324303860307d2526c18388c90102127466243178aba0c5a310c8c9060e526a0acc9bf13761d440a883ed043216cc4d985c30e0216ec93485150b32157434b896f13560644310863f120a4d9c06483ab08024d9c064896f0bd2073c0ac86dd06da257c436808111920e2c180894c87170964a7a41598bd217f40e7888710fe20f43f38867279a529c1c5865d02b2257c188894d04b20d82310c9bf0ea226cc2e18701043216644b785e90bfa073c3c086db110221dc0b4898f0cba253447d83ab0e2916ce2d990088bf34c7406445e987d20fb435986b5253116661e092f88aeb17142e189a68a8b0fa41f5922489bb0c6c1a344db876248a2254c757039e0fa41f686dd183e0ff635a84da84570fa41f689370f7a251210fc4190db5073e1fe8543045612a40e785430aea08ac4ab89a10a8e087a115c22b0c42087a0e7c5d1039e1f1a21ac59904221d4ca2a41cf843e15142e885430952073a10fc5750a860fb410f9191132d08ae1f685430aea464210fc21f11c215d42a1860707d60fb426b854f135608ac11285e9019252ac3a78731041e26b42c489af0d5a269c1db85a70d3a1374a2a421f8a8617e43118575043e10d42a385430aea087c31181ce8bf3188c31085f88c4715d42a192688bf317e466e89aa8c431534a4b45f9932e15444d645758aea15242fc85750c42114421083e921f9188628c87c70c922414303860318ea526c2ffc303019117f61e483cf11f625322fdc9b3160625ba2fcc5750b6e151c2a69193134515d61fe85f9135615d44cb8553232626b22fcc5750a9e265a2bac5750a8612a22fbc151068515d62db87c68ae716ec47545118432074425ac1f7030112a61f686ab178d129e1dc949a886b286c4cb440182d2263a1fec543062d0e264b58b03134d0dde107818f03710c5e1f483ed239d073e2a489a0818f073c3668607062e031c2dd86ac818f031c1f483771fbe0fac7f381cf0d9a0c5c2c986970622181c356850d08a216dc1a18fe910d20e9422e8995131e2374108888886ef073c366831700b2181c01283ed0d5a143422b8375057e23ec16983031d5a2e6c78b4375858a0b4c76b431983fa1d3218bc0c7004a0fac1f683171fce3fb47f981170d0215bc8fa84b5106620b43eb881706324efc1bd82c11f690c5e18b8375067e0e241bb90e4862f073c366805907fa0cfc16883168563010430c82b0862f010430c83eb07da437c18b90d487fb181c1f685110d590dd61ba84f511ad0dde1f684df21bd073e1bb81cf018e0fb47e590b9218a186434084e50d3e21e443d88070f624aa4128827308690dde0e7837707fa0cfc84a43fd818e3f2c1c4c2d100b10dde0e783ed21721a0408b80c71f9618641f490a312fe009454883770d56129c1c48bc111fe1e9c14f87b31706401c5ef8c7a8713016418182f709490dde0e783e92656073c1f690b90d02045c0638fcb0c320164012838904e62f043d382c5170640d21bac3eb07da14447c28f931f3215bc26f8bfe862f4394158cc430f99073e06381cf05620a1c13e8fa68563073c13984a900b1094630c8bc0839f031c02c802507da073c12888fb06ea0afc3ef8109062e3fb4162905684a3073c188805912fe0be412885730562) (q (ReplayFast.packedGroup 6 0x1a743a8870324ee1c5c10a8217111e231447d936d0a8a252432e898a821b02bc0c480c707d20fb44d288eb021a1ef44d78cdd137e45a485d89b6821b02bc4758383070202bc475810d03120c5c06389a5079617043ab84a7136e16540c6885710ce136c4ca86690371136e32e895311f60e9c49a4381815e23ac85d8380894f02bc85d88ea870302bc4758381070733744df4381936e170c4b180af11d604340c48317018e26941e587570b2a063442b886310ce06e43fd88fb04530db43fe41b9894e254a0c6c757039e15cc2ea410d87d60fb437e8707189e26da057c607018e1ab41bd8189039e00a401283eb07da063405789a5021a08a44df87570422176442b885910c61e5c3fd84db0dfa1c1c4db859103ee195c47d80c905861c541968381037204b445e85410a3215aa1c0c3ed07060e0481784e520511c5605786570192062411489bf0422073c3ab80c7134a04342ec885710c61fec26d86fd07d60fb438389b70b2207b438a879d874a0f8a38ac0af0312031c4d2810d045226fc10881cf0eae176442c879707d20fb43de818d0c0e1ab40dc812d0ad622f232bc189015e08a44df8211039e1d5c06389a5021a176442b88630ff6136c37e83eb07da1c1c4db859103ee07b442c879707d20ea43fe922b06da04b44b181810f7a15aa26dc7e70eae170418b818d0796219c253895311f60ea43fe836d071a0dc44b182ad25b22422253c65d056d08a60c480af094e08a43ac883a894f0fac1f686fd0e0e52544db4229815e08a415bc169132908a60c480af018e269408683170e2a16b44db822912a623ec48d84a68453171c1e5865d10d61fc44498463135d04362c985a30e2a26fa057c1a7018e02bc2c9871523c902be3da80c7015e0844107820d1342032411488c0815f05a495e87b5018e261c29283b103121d44381818d07961f144a188fb015e195c32c82b70fda043494987a0856f06243a88899170d04361d8818d0f3a1fb40dd84db2556021c01b810d05920adc3df8136815f0ec43a88703031a0f2c44d94c10f3a1fec3f6869b0376136c9fb80af23051f1638183cb0cba21bc43b8b868f6b031c30386ad03121ed41d8869d07da438c0d3837b10760f641e247b58e0606243a883b10d3a1c5c44b879b025a48ac41d45258312031c1f483ed0a490ff61fe8f0c8efb19744338857090a17522fdc4a32861149635986b50f8906262fd89bb039e0fac1f68189160625c44e087530a4a16d4474821107622dc2292c5fb137606244e080c71346168430386ad07da0fac0e783e90b12456c89d418982d2264c2fd89bb018e268c0e78025136a16540c489c10ea61c0429288fb01921df45a6931112621ed444b885f2412538c47480bf11951ed62fd89bb0ea61c641d283b9075e23a44b881971b511df60b489930a4a23ec4a7865d079e26d44e087010bf626ec3a98189018e268c2ca81cf0c0e1ab489d85c107d20fb424185d5280a4a5c42b4525938217ec4dd80c7134626d42ca81cf0c4624c20c4c5fb1376031c4d189b50b2a05a44c981cf0c0e1ab44e085bd0e021df44658189185626b442d8857094620e4422857903c614923bec9c1018e17ec4dd89a30b2a073c498862301920f0c8dd46238ea60ed431192348ca70fb427c912e83130fa41f687bd12c21c042fd89bb018e268c2ca81691326232c6158857108a194c2bc8189032225c40a483c10432115c0e8465382d2264c2fd89bb1856215c1e687010ea6052406389a309ce031c4d181cf117a05a44c985fb137617041f483eb07da194ca0286af10ce11842728f868bf71c542d689b508c617ec4d64715a6be470a35bc4e5082a3e42329c3e909ca3e022fdc0c71346181c356849922d6264c1f483ed094617ec2ff83f709f244122ffc3e907d60fb47c18f8908ba3de22fdc49922d6264c3b183e907da08942f6817907ee43dc2128e8287fb139478a438b9d0e106474f436f8c7e0dbc6f541e990ae207c42d8839279a0fdc0f48466862f0fa41f686b307f905661f583ed10ce4db438085fa818f0fb40a880c70aca3182063c0c702b20e2c41d85ff0cd20c5c32985ff0cd20c5c18386ab119622fca0b836d116e1ac612c9213063653d2355c08101ae243a329c6690c0e0094301949d123a505c1b6891104b2484c18d82c125b10c5e10b8753062e05440e783a5076e0ed41d588d100b2249448e8915043212142cc85dd0a0e216c1a3883906364a0c48845ff82a217fa312c01f0c060884040886d29a117fe10b8753062e073c1f585ff124a24340e5891d0f3e3e3a2ffc3e9076a0be47c7894f04420204705886d128224dc1b694168717031c1c582170422032498e88ea871717fc475821907164914064438b8bfe23ac10c89c1062e26bc35980c70eae05640a881cf071615cc6fa85dd0c4a0db442d88cd12c6203c436806f24aa0c044ca866912a515ce241848510d226521c5c5ff11d60c5c4d789c1018e0fa431d85730d2e0e2c9c9848325910e2e10c89c102b20544312836d119a258c0b081810a0e0c042cc838b12a515ce2ff815107da15cc28a45ff862e26bc4e080c7039e0fa432985ff0c764e4c241936701924f741d989348ca705640a88625094e20ea312c9c10442020443689630b670db441d44a7919a0c1c49a415982b2270418b89af0d66031c3ab890902a2) (ReplayFast.packedGroup 6 0x6ec08a83ed07d600a44b98b03136e16540ee885b110612a42e883e90452258c3de81e884530db4064821f877a4d520f2c1890ba2045401483eb07da1a744b98b03136e16540f284e507da0fac0148973160606f408a81bb0c0e031c356912d0ca616f40a485fe83cb062408a869d07da0fac0148973160626dc2ca80c70ba2181c35683e9093a23340f487bd12c6079436a88b51bce2d3a0f4c1bd022a181c06386ad039e0fa41f689af0ad60fdc42341e5862e16cc6f541bd822a06240de869d056d06f60b481bd022a06ec0148189039e0fac1f6899512ce263c3a88b030b4207744c5885910ee534a0efc4a30a4e078c90841bd82d2126408a81bb0c0e031c356802903120fac1f6899512ce1a74581912f1316128c2318988822b031c08a8169130d04560dd80c707d6045424c83e9037a079487841bd8376062406389a50ea20fb41f5802912d22c0c4cd8701022a126411485c30a4a22a430386ad07d210cc0f4869b0d32087c87b856f21f616e446f81df0cb6197423288650456250c48d87ff11f623041f992a9076e00d40de41df818e08a41f683eb005225a4581899b0e02170c0c487510a4a073c435883d104e1f0c0ef421f818e07920f4c1cf07d243fc23084190f0107961fb81df88c6265a08ac1df0376073c0c480c7134a0fb41f5802912d22c0c4cd89a10b2e077442b881f108a15ec0f284670e0215dc08a85c30ea2149411488670cb6196442d88831152087c34d86990f4620c40f484b2843f062406389a50ea214940e7821e83bf031c4d081df11be073c0c481bb134a0fb41f5802912d22c0c4cd859703ba170c3a888570e02149411488670cba250c32d865910b221dc45486070d5a0fa42308465055e0e0c0c48751018e22a434d869910ca1ffc1f992a9006a50045cb88c0855f1c043a8871304571a6c34c91da83bf031c1f683eb005225a4581899b0b8606244d28751039e06ec4d0859703ba215c38085250452219c42c8797108a181c35681a7110a16f40ef422987920f3c25241df818e0fb41f5802912d22c0c4cd84330b2e22a40c483e90cb6118432e910f12861a6c34c88fb10ca35543ff9186837700a40c480c7039e0fac1f68483045225a44d28b030ea2266c0dd89a102d2261c0ef88df0b7a1164050925b077224820efc3ed07d62c0c4cd8597039e122446089210c4603241df91ba8377118c0638229134a120c66e88df037621a44c341bb818e00744cb83ed07d600a44b48b0313361c040c487510a4a073c1fb84871182246c4a183cf0cba21ac433879b107a1fcc29481df1076031c1f683eb005225a4581899b031e167c0c483b727ee0ddc0dd8371025a028494688fe8453181c06386ad055e08ac20a84e7039e0fa41f68229108d08ae1f482af0c0e031c356822a855f181c06386ad039e0fa41f684e509f2105421288471ef205e4741422b87da10548824229884a3e040bc8e8a843b0fac1f6911b09ca449a0eec7570ba907260e783eb222e449c2ef9122831b1ad41b686dc821b0fa41f6896b0f7a2552057cd7323ee48d2014c0af19ba00a2057c0af0c0e031c35688df021a062434e936701920dec1d583ed031a0f14871418d821a4d9c06483ab0312031c05788df0d3a181c356837b078a073c1f490e921a605e420d8e7e805300a40578189021a239c06388df0d3a47943a88703031a23441d792770e2e07748ac418d815e062408688e7018e237c1c688fb11aa0abc4684029821a031c10e9009005226844d9859b045500a610e9009021a02bc0c480c7039e00a4798899b0b2e06344ac838107860322014d009031204343a887030c0e031c356837b039e00a401283eb07da1a742d0838d16e6063447d832d0586423c831837d21da1c5c0e4889708b2217ca31421d8b26062408687510e060f2c06381cf0b6a063410e8525134225642e0838102d223ec4c3877d128508762c985b50452062408683e907da08ac10e86af258508761c688fb0b6a164c200821d129219740b4898a8803170434e87510e060f2c433888f0e2508760c8838d019208742c9870302d21e743b2869d0ea2073c93b8717042a225c42f87f10baa15ec22f9321117d0e3638182171b850e061d5836d234508ae08681890d3a1c0c30380c70d5a0fa42f489b30b86064411585790af605a44c7838108c2139c1c1c1491f010e063a887030796219c44794710bf108ae34e87510e06211444794710e2e03241d29354845306340868189039e08a411589ab0bd226cc4af85fb0cce1d9a115c10d03120634114869d0e06181c06386ad07da0e041d79277042e052406483c321c508a62ba8189021a1d4438183cb018e073c29289a11336265c4ac81690322261c11587f910d619744a188fb075608a20c6c189021a1d4438183cb018e073c1f483ed0f7a15d40c685251342266c4cb819102d2261c11587eb0ff221ac32e894311f60eac3fe8371071a23fc15692d88457217c41e87f10bb217542bd81df08ba14a20c6c3e907da1ef42ba8189021a1d443818607018e1ab41e583eb0d3a06344d585e913661d9c25187f1223a441443584610801063608681890d3a0fa41f687bd069e1d44381818d134e06441c083af24ee1c5c10b888f11f61f9c94d822a8703031c0e781b98ad601620c6c575021a06248b4818d075e249a0c6d1690d66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32c0e788b11192513c41d40258932120c06581cf0c0e180c183821329364adc22894230ab1007e00b80290372032c0e783e907da007c4a989632886009424189951322157c4d7402587d61e7c88581f1236e3e3c064401f926a007c065801707d6009485683ed217a0fa44db94430ade1144863402588320fa406583ed21420fac84e8017136e510c2b784512149007e47d802507d60fb458182c124b20c1c46640178052192400b81b902b2007c0de883a803f00a43ae801f0c0609bc0e783e907da382c918932101920bf449b894101ce253410b875b090a177442d88390abe4a0c4a240e7924600a200bc169002e007c07380830376032c1f48e65083219cc73641bb81960fa40dd8e6482b3007c0dc860304de23d40f188ad00520fb42af815918ea240448280c9217e077447e41e3a46223cc1f48e0b11fa197401481cf07da157c4918901122624120b4c01f0372180c1378029039e0fa41f6806f12fe157c2b481e311ea240448281691c1648c447e88f30cba244a0b4c8ad217e05a447e41e38372007c301826f04fe032c1f4841b200507761f586690f3e175a0ddc4151ccd06e601480cb039e007c0128017246e0b3c0b081b912fe259404192390442496406b82c1072a354a0dcc029059e06ec91c86690ace15a40b0883b07d20fb4065801f002e06e40f1808301ae35440ee8b4f0dda1274a2141dd972607720f1c1b900520b3c0dd92390cc6159c2b4875d0d7e058441d83d5240247b48ff874d0cd200a4065860707d20fb46a881dd169e1bb4a21870f08a24bf20eec0cb039e078a0dcc029059e06ec91c86690ace15a491b816110760fa406581cf02f207746a883391cde06e40f1c9a1130e237c4b483a9282906e627281b883bb05e40e4c161208906ee01492370d7e045419c8029246e1afc41d93a7022a0cdc3128f8e8373032c1f483ed2142106c73441598052073c00f8017124605620c4c2190292365c22981d0819700a45c581c9039e005c0c4801f0372020c4bf81bb0cd24af41ef83dd005225ec1f583ed061223f42af85690ace121c06589771202241447f8723217e177447a88570d7e207c235872b0e4e14a429181e309461dbc47b41c9831206e445681bd860622c20dcc1bb005206e424c9502837306ec0c480290c0e180ca81848308a218840dd866903120f7c1ee802912f6073c2ee885b107206e40de927100b20c1c45f88c3274e4a0c45b40598052073c2b38058837b3f3446041b9839e06f418388cd115606e20dec1cf0bba216443b89350b424c1438c86fd29b106ee0c48f8e837302bc98281e883130f7c1ee8029039e0fb40c485450372157c49181bb120223f448281cb11e506ee0c481b9247200a416782fd087506e648d80290312180c918860b0e5a496411080d707ae0fac1f681b9090604145c9845719122c0c699920708d106e601481890c0648c430592370e5a496411080d707ae25ec24e8105191234cc1c78d6c831300a404082210d56062415482ab22ae48dc19a886c831319240144159810615a44bf41158eba1924379410d8fc21ea2063c42b209500a608680c7137e126406383ed07d600a44b98b03136e04540ac89af094606f40dd83e907ee43da0acc0c7021a118c4df40c7822a00a40ac80c70b4e0adc0dc8159018e04542d38cdd11c9031e0dc8159022a062434e81bb0c0e031c35681e508c60aba0dcc1890c0e031c35681bb022a1a740ac859b0372126489b41b9831206f42e387510e02073c30380c70d5a06ec08a869d02b2166c11494d3111e07940e4846110ce1ad435981dd08a244d40dc846312b5056608a81890d3a1d4408681bd0b8e06ec30380c70d5a00a41f483eb07da25bc2fe85e9160626cc2cd94d30466223c0ac8461043a114488b42b787d60fb458185af11b107a61f583ed118a2c0c45c41dd839e181c06386ad037604540c4869d03ba08a40e481bd03ca11843a885c708c60abc380871703d2223c43386b30a7d0abe0de802907ee0fac1f6838883d307740e78607018e1ab40dd811503121a7411481c9037a079423087510b8e1c5c44781e910cd08a66fd8e090bbe375a0f4c463055d07960e783e907da211c88785df21fd077608a81890d3a1d4408681bd0b8e00a40e783eb07da25bc2fe85e9160626cc3808717112a223c4418159295e19744a688fb06da0dc44af89050636096490941b9874a04540c4869d037a06ec30380c70d5a0fa41f687bd0372470406483b7210e177c87f912f09ce1adc1fb814911c106e61f483ed0f7a031c2b5410d821a23ec1f483ed04521ef40e78189037604540f485a103ba216443b81e50eae1744063871d076a06e2119d10f08a243fa086c1890eae073c0dd811503d216840ee885b1106079430380c70d5a174411482b70db620ec1e4834f10be06f4014802507d60fb40868b03063608cc2de819707820afc1cd42338b8e0fa41f583ed221e450c893908f0c2218742308233133a193c435410d842e073c08681cb12710ade1f483ed0f7a0abe01481890d5e1acc4b5822b863649ea114c1cf031206ec08a81e90b42077442d8883005208a44aa86b50b6652ba114c1cf031206ec08a81e90b42077442d888304561ad411494ae84570fb41f58b03039e06240dd811503d216840ee885910ee07943ab94d312b907a60f28189039e) (ReplayFast.packedGroup 6 0x9cc08586cd1752135213bc0270b2607f428a851b04ee106c5f442779c0609dc087841b17e909de01384d70a3e106c61241fd84ee1bc43e38ddf0b261cfc39b81f503fa00fc0208c7d18e231ac19e82a12352075463f84b904fa0f6c56346f1807e00d45f44277804e146c26b87d30fa21bc430c941310c220243c982730f8e1bb401384fd09ae485c13b87dfa75e0ccc60346f18f8e009c27e84d7199e31ac08881370f1e201420a86f08fa31f1c01384fd09ae47fc6ef84150de220243c987b10fa2186412287a304ef31f413b8c708f47009c26b93af026a04443d147d1999e4ef463546f1804e135c1f986190ce6332a28dc7c70a36009c3e88cbf0de2142c3e9cda723fd1bc628d87d1197e009c26b85931b421bc428a8c851c061f2c69446f18c2a1f1c28d802709ae13fc6c586f107e62014438833b283e1c446b146f18a3600d437847d1804e135c30c88610f8e146c6a580270b26080c2e687450b9609dc1468ced1806377c0f4836502f236ea3e3c203004e07d49b947bf8f620942267c611007e0fca0b4cc2704a1009e01384cf0b92172c0b487bf0b2a166c54d47bf8b9617240b48a990b422a5a267d1b9004e17242e584cf19e62a2a267c5c90b9616942cf8bbe804f1f1c3df820303ea009c0a487bf0f8e0ccc68d833d034e1f0c0558101019a133c3e8861304f62f8a3e8c2030e8a0d942e485cb1966333c65b84e306a22d8c5ae859716bd1f1e0a482030b9217340fa85cb0f8e1f443e98101195615ac366817d1b4e31ac1a48c47192a19f430a920528251f4e3e987d1034e362409a47d38f8e1f440a482030e6e17242e681f50e8a1f4c3c78805007e15ac0be86f30faf369c5b58ce08fa71f440d381348fa3052427a84f319551f3e2a68bba899f17342e5810b099e301a3e6c67b0cfa19fc8f88d308f8f07d40a4820303011f1618382fb167d1f0e37692188f8316842ca8b2e8f7f164c0fe8d968f7b28c42d08a3e8f6b006404147a3836635c23d0c55124111bd635386f4863f507412c831f049205942dc870883bf225c3f888951072077a3cec3ab23451a9e35385588f3751ec324877da92615d23b9c3d10eca1a2a3b7c1c722e112ce08884e709650df6011837d05f60c043b7437d86fa22ba38ac59f0e290df69b3837c8edf4d9c48b472b882e3c1a393c1fb03e652ea034c0691a7d1c8e2bd81d28e3f19a40e9471d813a0afa38dd21722e51c5e10c920103a102ee070802a816b08640fb81d1016a02ec2b444dd8782137238ac18f24221fd49fb435d8eb202cc1b686b506b91ba631682370dd253742ac462f8c5e52b200bc01718911c2600b92fe8e0f005c5bd42f5802e0bd236ec0170e111ade00b9522833b005c0ce46ab802e267a032c01700c91a6e00b94a88d33005c8d84669802e4b02333c0172999054e00b8152832b005c0ca4657802e5402329c01727a5189e00b94788c4b005ca1e4621802e289a103c017040d183600b93c88c17005c3b94607802e40da301c017296917fe00b889c8bfb005c31345fb802e4d322fcc017269d17de00b93508bd3005c99f45d7802e4a7a0a0c0170281051600b81448bab005c8d045b9802e47622d9c017262916be00b919e8af7005c9684577802e46022bac017242915ce00b88a48adf005c8b04569802e457a015c0170055156600b860c8a8b151416292a48a8b3ec41648eba87e308ec11b83f08a8316345a643c38e7a19e218cc1fb063102be3aa80ae842308441e142b189be0ac229fc7551ae50dbe35a836e849f1734127452980821f0213cc279288d149e020823e8a4b1d6c8b145238d1e2d6226dcbf71589091e0708246895718545a944a98c2654420b2c1651351129e04894f8803b007464644a5803a302a251c01d1ba511ee00e8dcc88d7007467a4467803a34b2232c01d1a99118e00e8d1488c30074664445f803a313221dc01d1b4510ce00e8dbc880300746ec43ed803a36121f5c01d1b890fa600b82db004648f21efc3b1259d0f2e10a905e87871d4c5b843bf8b623bba1cac039272d072e2a481ca87131a1c4714279851a09e2059c759016500c60188ca081b303643db437d80460be417d88ba86ef0df41bb864919a50e0e00e8d6a86fb0df41c0c8f900450df65b38377847608d42fb847a862f058c25542338aa250aa011c023045308dc11c91988047008c4859367127a0c1c18188b311e212743f440238142008c1199367127a25443aa822911a60f1410780590596251a011c2331216008c11a8239055e0ade75b82c91f590abe16282d31da1008e011823392164d9c49e83b512a1008e01188d30453242c9b3893d017e0c1c4594023921608d40118239002a069c061845726be25444a585a51fb20b1481f41a382a20d2202cc1a300b101f600b80d907aa05b43648365197a01f40478104843b1c7438f871a83d318b414f91f283cb14ac96a41e3a6220e6a0eec66d0cea53720e7cacd114d06f635d8638836f48cc0db887c8377280c2148421082e3a020dcc0170e1654020b4c59d0b4e168c5eb41598cc2466a065cef521b606c47b640c98422083c1068a1e80b308ec11c870d074500a600b81ff01ba03846688184804b392c20d900a803f106c20c8e7c802f032c1f480172886007c24e9367019200a4012830700b100a624184990051039e24e947a8053)) (q (ReplayFast.packedGroup 6 0xddc021844f274a0184a8987b70186175c0fc81f113191d2644383db11264d549cc82c705a2039c65782d51d660ddc7dc82ab054a1b64021805f1f6a05ec0bc81730e6e030c17bc6691319039e44383db057e006404a8099057a22748dd879f05ee1924152874901cd1e7e38e889d0f3e46ec15e82bf0132025416882d52622221c0c5888b112e0a9476194ff1d72107424e8eba91170f6c17bcac107722e4c53182f71115227615f8099012a4e34449889d11470ddc32482ab113222863338cc08e930ddc39e8575291a1d2244ec89326aa0af415f8099012a4e3498882d5110e0f6c168818b2732225c1558ec311371b647a8889982f605cc0fa489786ee191433885c90ab1224e9aa82fe910f221c16882c705aa3eac9888eb4911f509c63146278cd207d22fcc21b06ee052405a91ed0bf2189c05080f5056607d2445ca4905f2291a444c49d29d5221e7e182c505a640c49888ee4910b1b74224488186fa21e4061487d87a60c8443dc737005521e62b491969097279c4f1836d13e5121e243884a90eb4c0ca45486f83f608149c6809e90d707cc102810490d319142ac485f82ba04aa243d445090e2c5a425d46113e1211e3a0858e907f3f1413a9002907b0b4c41f85f1107920fe0778039270620d241ec0ef0112336441a483b84760d2241ac03918ad20c604d80970d19209e45388258d861562411c30305ee2cf2410cfc704ea401240fc27d050e3e922c3c5870631200e167864b0c52229a3fec151068d1fd62458a2c8fe71b742c7439987320b0a3f8d17305fd1fb636e81008fd70f4c0dc81fc827304440d8803704ee1e2c09c431586a20c523eec4450b151f560cf87a5833600aa370ca090aaa29ba32dc7d5090e122c56c4659805e4f121bfd0fd28b90d6e227879e82271acc3ac882302664a041b6815b0cb6196441f88350fba1fec43f835b16864c94370867f02260dfc31e87a48fd307c494547e187aa05840fa419587ae058c10c8195105e05f403f86688fbf04fc0a683e88faf088406b81f48fa74c1c93292108b030aec0cf92af05e111be29a857f0b0207f4034846e8267171c1e6854d02b604cc940421d8d3a169c10e47d18aba4b5a033c06700c607d233ec67d096518c6318882525891d163a284df09e63e5a3a2cf951f3d17fe330848f0f6e11f4a2f435f8d5215620d2c62d03d219c42d985590d8607f207bc0fd01ee058491b81f50bfe1d141af85f9013206923b9c09903e91a0e38183b1100519de35686830d0a19bc33b81fc804f009c3b94069804e01a2374c0270dd118be013862e8e47009c39141dd804e07723e6c02719211f1e0138ca88f87009c65847a3804e3c7a00bc027002d0d7e013835e8f23009c8b7478d804e22823a6c0271721179601385e48e8b009c4de473f804e539a0cac02703291cde013891e8d17009c34546f1804e5372372c02722a11a8e01392528d3f009ca82468d804e46222eac0271ba9173e013868c8b9b009c98c45cb804e1752091c027024515ee013857a8b93009c95c405d804e01720e2c0270389148601391ee88d3009c4514209804e1b92101c02723090466013811883fb009c3a641f5804e0822080c0270d164eea066c38f06362a3a055c2bd0e3a4982013c0270906222c055802703ea173c9d28415084205e46c840ab8156009c0fa85cf02024e9420a8c84815700fc01381f50b9a172c2e78415084610846868d91015603346d084f9230e1f2c4048d290f26311c9de8d8a804f07f42e4869f0b9e17340fa8d0d004e11a439b8745020202ac01f841904064864379878d1b16139c0888d5f019d080e05585cf0b9a07d468684190b92040434f802708d2135c28384fb1b4214846c541fd83fa1724647802708d21a7c10184fb1b7e04440668ddb0ba713e428f42038b92323c34f81f5019a376c27c8615007e353c101874524321b345c28dbf1c0634bc1b287cd0ba607a41a88cf68b93172434fc69f1b8e173c2e681f51a1a364420c867301551a7e20b869f084e02aa34fc1f5004e11a42e793a508a2361a30bc05f053e49b2309c3b724ad17260bc81f48a3715245de44d58cfe0d4499d916d183507d60fa802708d217242e58de723fd09ee5ad855883fb009c2288468819f18445f240cd804e11a428387c2804f07f426a81fd0a36033405580cf04f6184c01384d7256245e43d7810b23922fe43ef87a28a3707f405580cf0c26009c26b851b051e218226ac4d50201146e0fe80ab019e184c01384d71ac20104a0988090f620a2c30b44d582a2009a0fac15123fd033e0fa81fd0156135401f86a3019d13560fe80ab03ea1354067cbef019e106465f44d583fa1a8c70880ab0c22009c26b83f310121e4c2c984d50a2a380c8ff80cf0a361064694451b99fe009a26ac1fd0d4602ac308802709ae0fcc4048793026a06cc19b8c5d067a349a0fac02703fa07d40a8810083eb07d4101806f025a05f213bc80b10522a020fec02702a2146c013859303fa145413b86f1007e380c01384d709aa350c3c887d689ab380c01384d70b9a172c30a9187100a21c43e5873f02161354300867b0d3e1b343258da704e62184659473f804e135c28f46f184061d14701836503d2009c26b8c7d195631dc638861506a21bc4a098da718d51bc633f85cd0b961ffc40287b3021221c446d8c130d3e) (ReplayFast.packedGroup 6 0x11f422ed4ff198909de13b8303060a0ada20fc66306ee493c2ac8c89032e17221f1c3770ab2198c92c8de50b923222168c1f103250b0e1da8a20856f271c1dc8a22855f198c6d880430d360f5c1bb8c890f9a066c2b7812103d20e7c398867884ef4d041d983b51495033e13b8673004a033c16a8ebb055e109470b42af804a033c16a8ebb04ee01dc1eb83770cc6226c97d93a5082a3ae213bc0cf05aa009476182c304ee009406782d51d8601dc21384191ea23ae46d781790a563a8c75e84e7022200fc22884cf18e63b0213bc025019e0b5476184231d75033e13b8673004a09dc03b80cf25f63f4c15782d11c790abe9d2864684ef009422e80251fb610647e7806100ee033c97d840d004a0abc2258fd11fb63adc30884271ea205e42958f271faa04442738be50ffe09dc2288fd8855f00941578fda819f009415b807707ae0ddc17480cf113638f433982d1804a10947e940cf804a3f6c34c80251fb618dc96a851908ba00941bb85590cf6109c7a8817919d63c9c7ea80cf243a12ca157c4231fa50096168807706ee0abc33183e31912024420f86710ce61e8c918917325f607e40f880df0b92225c2ac84950c56115c2f5802504ea196c41147a38ce619c40488c890cc60f5c1bb82e70c5a06942ac86f10b9e17240fb8de5038a0d2a20fc3e308aa107a3a4d0d1085639c220fc0770cc619e439882af07c6322420f917303f20e7c0f8809124620b4422b93e506ee010c98587490e11112610c882e883f01dc33186790e620abc1f182d127ca0b9c0488c8907ae0ddc021805f0056066c1cf81210f9a03e43d180c287c701dc33182af05a60b441bb8893246253d48b992fb1d8a0aec0fc81f104ea0f8c44386710ce6225c2e485590c5218ac0ed8449083e275c1838aca910f0abc03b889329ea45cc0fc8663110e19d42e482d105a63bf41eb837708a2112c2ac8efb1de610ac20c84271c3a3bc44478daf0c5e14ac1cb8ef705623b6a449c07711260b4416986731dea198c1eb83771136109470e489b8ce218b42ac85cf062521f643e8efc91270b441698efd110e0b4416984191b9e3bc2443c2d105a63bf416882d310fb108c77a4823a196106c73a414381223224985819708ae45cc02181f102860fa23cfc45527c91d2608e81d4855f0b4416282af00ee493422a8b470846380421284151c9e4e9481c449586ee4c2c2eb898c856f0adc16382d51d650d6e411835a858710ac70b41e3942e0be44fe40fd891e102a03ec66b057e299404c889680ef01f498880fd03c6040c33982c300ee03f422ece3d08563f6a07ec07d262201f40f182bf012a117403e82c3057e026404a80771972078c7ed8749054a1e7c07e81f50832109c7e784951ea11e7e03e82bd00ee0b0c7e98377083a3f3c31b92d517e21564193918c8e930b0c03b83530d3310647e742c380fa4c4416181e3020619cc03b82d3058617e670e842b1df90b0e03e93110585156e33588968587078c03e82bf012a0b0c22ec67327450b0e169807703c601f415f8019012a3bf416182a5057a026461f845d1dea03f40fa8419084e3bc444784958c6e4f7a22ec377083a3bc431b92d517e215648a9918c85870d4c20c8ef083c701f444981e305560a8c3168377057e006404c82bd0ab2454c385839e83c701f422e809105864c2c0cb81e30086224c1bb80790ad2086443e445da6aa01dc22e8cb9112601f444382bf012a026415e88a30316281c44b889b1fb5117603e931100ee01f416993551126221c61f82bf012a026415e88a30316281c44b8efd0db22264447441f9de63bc422e8ef486b72adc56540e78daa3bfa03ec07701ce12547d682c91d6e156c03e82ab054638f43398fd306b6107c7e7435b86b653fa03ec55b092a01dc7d682c91d6e03ec7e9807d082a22ac7e7407d892a01dc7d682c91d6e156c07d8fd301f2039c7ed82a50bf201f496a45f9883a3f3a03ed4ff00fa2fc22adc49500ee039c2ad82ab0bf238f22adc49500ee3eb41648eb70ab619ac3398fd30f3e191e20a8fce8ab7125403b8fad05923adc7ed842308aa3f4a24ac077058a1254323855b00ee0b14157849501f62d1c20a88ab2071156e03b82c5092a156c323ce4f0bf319cc2128b468ab7125403b82c5055e19ac3398b470f3e105481c449580ee0b1482082c5055e108c22a903a81cf01dc0738fad092a19cc7e98425082a38f41a98fce892b01dc1648eb711263f6c211938e81cf01dc16280e70ce62d1c21284151c9e0d4c81c40e780ee0b1415788932082108c215903b01f6393a03bc88706ee0b4416383db05aa039c7598749237617e445488a508aa191c6578fb1084a10542108e391f5e3ed407c80f5008601dc9d28dd1175e4f7c376940d197a156c24a86991f66115c0ce8a751f6d22a62fc82c705a2039c6578377031622a433888690b9e1bc41a248ab86b64e92454c5f90e920b1c16880e705aa3acc452cfb9055603ec2118fb08bf30b1c16880e7114a3ee43398fb10bf20d4c20a8fae8bf30b4416380e70e9246ec44383db1c720a4c2fc48a58e9246ec44383db052a17e62fc93408e930b1c16880e7195e224c3a486491f720aac152805f113a10642b192d51f5d2276324875d23a62594445c52104e11d2616a82c705a2039c759818b0e9219cc7d884151f5e1e7c2128e388f3f))) (q (q (ReplayFast.packedGroup 6 0x3b0a09cc3751d7e0b247da406587224cb2016c39103e9009601280652366092c9178011005a04e415f8673055e0194012802d0ce6092c09c8011057e48bc8d982c705aa38642128ed482a7208c21284151ce104e60328025005a092c026922f04ee19c4335824b009a0ddc90b922d0c5a1afc20f869f0fd60d1c36e86850e1d00b601280650496004491791b3005a0afc45882c705aa22b2016d3550cc60f5c0128065049601340168011001e48bc8d98153140a007c9f285f90cea0adc97d82ef14ca103c206844b0c5e14ac1cb8e7708a2064c7398e2b1cf6139c09c42b78c62457496a94350581054e012806504960134917815304ef1fa48b94153804a01944448663004a0194125804d245e46cc13b815303b21144226845c832710ac80790eb21ae41cc87080530ca906261eb85690fad01f60f881ff0fbe05f2032c02500ca0a746d381890cd619cc32282b700fa064c157c7a3170210941648ef48327064c012806526aa0a743358645056e0ddc15742b784920ddc8cc91730e1202543234193804a01940c48da70ce6040a0c4c02500ca0adc0c48673053a19ac32281930ce209241bb886908ae0f8c00c860701850f8e01280651b4e092430380c30f9a544c20781bb07c630245fd43e38b9e1bc41a3817102ee1f1a17bd093084a398a083c1f3040a041a15bc02500ca0a741bb81890cd64d543228193055f21a415b8329111d064e1248377279e46643238708831300940328da70ce60ddc05b818901aa491a0c4c2490442182a073c09501c901960c482f703260194157863d112622ac3978419084e1e7c1f1806126aa039c2b1848f0819039e3d58a0701ce0774247840d0aba1ab2397c2f700ca18f439747ab987e0b24688472f912621f421182c9207518f617b8025031201940c9824906ee0b1c16a8ed90c7a4d5420c84271da63b5c030817902f61aac15b463d893a0bdc163806505aa3b642118ed480cb00940c4829b05ee064c1bb938d0e3a0afc00c8099012a0af40678b5b12ea22ac9aa868d115e22cc03288991142281c36983370d5a135c24c84510c7a3bf4807909921d63dcc83990e703620d442aa8a668c7b18f439786d91df23dbc87292a903621eaa032c19326aa197c5ad802503120a6c1bb879b00ca1edc50387330e6218e425c840d105e05ec369c6d3116a43bc36b90e6916b1b5436c90e891670bdc0c982bf01320624455938d012a1a344579355056d22be10c81d0915702040c4472f884e42520c4c2f70326062445882bf013206240c982bd019e1cbc00f418985ee064c16382d5115a0afc04c88ab03264d5438e82bf012a0af45ad82b703120ddc2ba845d055122ae17b9369032622ac00f88af11631e8c2158892915f0af439780ce91570bdc16382d5115622b670c842b1db122ae17b819328d5224e77e82c920811e7e77882c920711cbe31b82a885ef1cbc0c98025047a4c44449879f0536115417b48a9882e109c86842f7912e018468282f70cf20084047808d2a261ccc3988739081e103445383a10d1a1804417832d02f60d1c34b88a921ba10845e548a9884e108c86c479f8e5e1e7a449c4550102224a44bd45121ba10648654893a7ca1cbe22a872e911f223c44982f9074e27e2397c8a9058e064c1bb931126aa1cbc3cd83db031619e439882b7262e225a454c45503264c4416380811ca52296a0c905291472fc496a82078d92081a063c8a3018e3942451c41908363952161c40d0a560b04190812a83270ddc01281430492064c97d82f305de1c240fc81f103fe025406f8a6505860c841cf873b0c7210343a4c7df14da06020c9c02504920a6c12d837703261d24927419384ba0ddc0c986e18eba1a9c2b7c6670de5064e1bb802504ba0b9c2ac825b058615bc8ef82590536064c0a183d70dc2009414d85ff29fe007a370c02123be117433a81dd0e9a0d1c0a4935505aa02648ef85ff093253fc37094fd113705c40bb81f48e9307c406d860a803f007c3a44699a85e3ba222ec7b708b9064e12483770286226c91882f30e12064c34c489b9b62092412e825b0586183492e82f10186064e0f884570325225e44788928da7426c84c86d32129224e50a83af1445223e18382fb16760ebc5a448878492182a34cc04b2339125634c8ef481cf039c16484948f9b023c06143e387c640f23d1ce4f0592387234cc0ef01d639d20a9c37703f207c40a981d08cb70c1c18280a9149115be2c0856f0c190ade15b830705f62d241dc8a628587191c30642b785860ada073c0e71df90abe15782c705aa3b3a323c2c10adf066c0674495a0821b54821441f849a2dbc2e7855887c70b2477c42af9dca0b2481841438316524c2dc40cf86ee09ea03bc01b0d3500960678077055e48c40a184550049050e9e782f70286016c176402580ee0abc97d80cf004a0f8c3318671233248c48b9849b183232240fc81f1112e4f5c22b85eb0cb60c0c1828d1d090a285a1f1c0250add0abe0678455055d07560fc81f103a90abe067807707c6017c3318db105ee496407c82ae85ef010c1bb80c30432175c17b43e3819e01dc24a862d0ce20f8c33880770cc60f5c31683770ab21bc42e780cf08ae36c4323841f018207c403181930055191e06780770cc636c496f834a84cf1564133802a8adf390421184251c8d12560678077089e) (ReplayFast.packedGroup 6 0x4192292cf0905924132260c4c10e5e223c16487cb2059130620c84c10f96409c1648edc89833d141648ea888d310640a1c143058a0b4c769445d9a12509420a8fe288870cbc1d1819f03361832216c19b03ea04841d1435f8daa381a17cc30705f62cf459b90bf16810b661738025074a0b6417c8ae927950b6601283a506bd089e16c85950859031e06380f3044e338a198d18d25a90c0e1c982bc8327064c16282d31db1031e1548303066219b433a824d16de089c1be80f3004a123ca7f80c7057e0af400c83930a4207f420e8270866303cc11382ab06fa1e6c0c586790e66092401282a90d4a0cc466243c38fea122c51484850b2e188c50b437587460f12198c24d16de01ac31b8bf10bd247548c681ff24060c1622187b686070aa4079845511463312173d441060e50fa113d4d7017e089ca6b40ff83e6081407f422785ce089c8d5818b15710b9e0799311004a12744c18de5055e0f141d1833124350abe39883c283b71954318411980d21042089c6b5112103ce9b38119233208f408c82af24b246645cf80f30cc601dc041804306a60dd433a8483058e150c01282e70026493c06d81f103f20b6c01183d7074a47cc23486350dfa22b422883030e4634641e281db02260c1c1828a48855f0464926919929fe03cc15791b3018f031c16482e8855f0464157919886ff10740fe4303995a0c0c1828a1e85d71a9c3794077803201da174ce1f08564bca173c2e706060c1451141898cc60b6c01183d70eba199c0fe411981e60b6c01183d7004a046419d824b245e003c00894f90cc6062433a81fd083a09dc290826e8313046401280f3245e0cec13b811901e6198c917818885cf2b5418389de82334d9c012806501e60b6c01183d7074a0464174835305ce45cc06b80db05d653e416088ad07820dfc2418451089619d42c782c703fa150c3338bd508ba277c4ed8d8f13b10dfe01282e722e6036c160838f05d603cc45682e906a6046416d80230cf21ccc3ae86390ab21f7c16383490d0e1aa4a0242e785d20b9c07983530232009403283d711320b1a174c37f05d211446958119004a01941eb82e7091e53fca4382c705a6226c2fc861910c213d479084191e0908f616d802304ca08f222ec3070cb62b4c5688acf17e62922174c2e906ff01f48b942e981e6198c0c4c2e7031108f69f385588313331422e915d25aa50d48ef4119804a019416d8023012232241e086630232010c0c48c5282331154227847d02320094644838f01e60d24662827722ba1bbc9014119804a32241e0838f0122019407982db00460f5c96f80d722e60ba433c8733047a215408c857a847b260c1b2915d1989050e75c82c91f5d03ce11e866301e6493c06d807f0d36466412e814303fe07e416d80230fbe4d8c2ac431f89ea1d12161c74509f22dca11ec0f300fa493a079d36701e501de0078076832b2ecc362855881e7009416d80230ede065414d8663008e1c24010917303fe07c4062801b252248c497d88b1047a01bc139833b065e0cf418f812b03020b0c07942d9946e286451988b3289d03ce2a1810b055a008c01283a50f7a299445683c1116a156431c87330a5a19e42b5848308a2135c26080f302260c1c45c8a7924fe29da089c9cb139a273c4e385970c4503ce06480f305b2044c01f851f026e24ec3c581b10f663c2463d8ecc85b329045219305147903ce05482d90f0e03ca089c0c906be0dfc51c8a11022628aa1bfc525279621641b6879714263554507435f944628749828a1e832b22ec3b7866305b6008c0128065032a01e403f87bd054a0974173835f0346033493183c4858f0b1c45f82d30e55065616d8023054a097437083d7004a01943b782a505ce1a3412e807f11761ef403c866305b6008c456855911820aec04e83c50bfe08640ca81d329fe15ac228837f08420b1a460c56929311cae213872a917f109c20b8fe2917b3abc20c8ea8917702043b7d3670edd04ce4e48a19146a28345188a25145e083c0c7813291732e645ab8b8f1712157485f8b94916f498c9d448b391662862411ce3101e203ac1fe476f8cc60aac01288ad05b6008c19d82a904ba15640c1833d00ca22c433183d70ede19d4228868b10464ffa3b7c2db00460cec3f482a904ba156412d8183067a092419780651162198c33c92470e661cc43b7869503ca4c4c45a860d05760f140ca92630ad522d66b384c30ad522ce51a836d141922c616d80230cce0cf408a47bd99120f048b845958f7a16542cb8a36915f168493748ad8ec6537a455c68b0a29050e16d80230536050c17748938dba53da447c7cb1dc121f627384f91e31209609191e890470b9c12d832f06760b6c011819502c60f1409582bb0c191dbe16d80231b621dbc30547ab8d1604aa3d1c4f509f243223cfc4f31ec5195632a872f9e920b247574685978a2f242d28a8c8cab2d4436a82c91d61191e7a382c91d5918f681a82c91dd518c675282c91e81181e317840e8bf317e4719841b1efd17e621584191c5910b65a78cd70daa2dca20ec6c710490e4616d802307ae0aec1c8856903e90f8e36e819d0b1d0dd62a28375058a0b4c2118ed886eb34240c94355885a0b4c78e8f03083a3c3a16acf0108323c4a163d4fd05a60d52157d24d29fe0aba15bce4508563fd2157d487058a031a0c9cfb90592)) (q (ReplayFast.packedGroup 6 0x369c0be410781560bfc988809300ba00940e38107178605c439b4107804a0174055931105fe071c322809306fa041c6d3804300f205cc0e1873729321562083c0ab00ba19cc338802508ae4c4417f81c70bd6191432480930cd60df4900886d0fd20d5415193a9105e0cf428b8106838f1914335867106fa07b40e381db0ab20f142e783a28327129c8cc4093a6ce017433580ab004a024c17f8db11786088c0c942c58b9e1eaa0c9c5ff0e35024e02e866b01560094305805d0c8a192433980ab004a115c2f3866b06fa4c441738193058a2f0c024833b01250b1602e86490ce602ac01284570bce064c17393110c8a19ac1be85770a5a0044049c0190126544c16283e30785089e14e804b0f7a4662111c66307ae36c45e1862304461654113924e8c47198c305cdb1178615da2ffc1f103fe037c496817e8b2b037c49687e88aef220402181828a770b04a7a862d29d1088e1eb822305dd14b66d3898086ab4804436835484ef0a7419d82768a4b1d5c90693468a3f16d46ee40cd869203341e245178aba1b2c17cc6f111550b6610c9201116d03260c581fd0156281c012832f24261b2c345837501560b9c38e82bf0b220064208848105f20b6410b80c9138d064e055819284371d8c112892a83b7191439d81a581f20f12083c1db0a2902f61aa82a2815702f402e802501560f5c06b93912462198c33991bf020604140d2821b078902ae05e805d0ce6040c083835329d62bb401282210156031a25ec4bd0a7513062ac832b0bed02f699980bc87031fac1e240bd820e0e0405e80b7093a130409f85fb0bee491a260c107016e02fc05e88890702028401282210ad213040c080f50bf60acc44c819b0789144e2e78348898302f405b86248203040428a44698b660e8a1adc4f11f3d0d5631686e4820f020408394d6860f0534305410780ba088401286730ce24a9c11080811306041c39b924726521fa419d80490aed0b1e378868b0a250b1682782c51fd1089e253809127b21e42111c4a70f21078e18d83c483b71fb40fe41438c5653ea07cc3d30b6607f2079c4151fbd031e0a184150a89017601280f3018e01740ed804301f20bfc0e183d104461a8a07cc1db018e017422b80fb01f20d4c705935f03c64c7c95041e380ba031c91781db01e64c441a9835b157a1214a0d41db80ba03cc0ed8ce2805b00b43c641db83b60174063922f06a60b1a0edc22100ba031c917835301e600940b9846901570afc032938d01a607d202ec623018e02ac012845701e601740ed818b03c64d9c50384550bce0b9c2aa83f900f2010c1be82a517e253fc96a917f2a261c1c44041e3804a03cc0638623015601740ed818b0086113c22b81c3067a0cec9b38a071102115415785e72a26163c1738555078645920edcc2d03c5017631180c70156010c227802503860df407981db0316017422a86790e661ce403c817302f60a943e3873708f217a45f8405d804a03cc06386230156076c0c58043089e4c440e180a100de0a6c19e833b26ce0cbc50388ad08aa0b9c157867907461ccc39c83c506c6069c0e380b900ba1834085815d10be22643e380c508b611e4a01852b0ad6135c1138307026a1e2c405851f20ca31b489443079e923d9479e83071ea5089e2118227216e40648409055060f0d4416e89f6844f1b5428f8f5c83b70df422a879a8327281c2aa82e681574d9c0ed818b032602aa0edc1db0156150c06380f303c70a9402f86a483b74d9c01280ab0a8630b40c581938c4603cc5038555115a0b9a055c19300ae188c1be80f3004a02ac09c871d06060afc04a88a10316076c1aa87b70591076e07980c70cea07f41638acd0c5e4532055c1930c4603cc012833d185a062c05592a10cf2281c3b181db05ce1c742ff9165091612140f140ab804a031c1978193185a0cec19e829b01e602ac1f3931d077a0af444f863d0c8e076c22884f90a2e1a1429640ab818e19d42418025065e064c616818b06760cf414d80570c4603cc50380792426076c18182bf004222b4228848f05ce51bc05586070f86089c8e782f883b7227c2ca863c8327031c079802503b60c1c26086790e720bec2a284230325130606380f3004a1d2c68282fb08d10c1e06381db004a03cc35382fb08d2123c164d4ff0549076e079862303b6031c1be879b031619e439c802505f6188c0638025008e0cf40ed837d0f36062c95080f3140e19e43b182e7065e05ec03c8733055e0cec22183c50cd21c7c931844d0b6a15ac28c82c90a561a542ac840507861a64183867c859303cc17384792886340c1e1942f0daa0b2482943078592414c36a905483b74d9c06380470cda120c012833b0c460df4079872f00f205ec4568451091e1c7c1e283d303b60beea2f80651131076e012862306fa031c023807902f61c7c1e280f305ce0a6c1979213140e0cf41d281db1a1a157429584430c621bf4113830705f608545a488af167d076e0ed852509f21302397c025067a188c1be87238cce0452377d07d22662ad48589013226a13547c546a7a71a0b4a33ecf5d215e42dc8c3921d0cf91a961528cc10e8e2272169c2d3058a0b2400242d3995e0b4c61a465b88860f1232ad3ab0a2918c638693e88c470204063446988d2064a2cac6d520ba0b2478e452da03e451c26a90888a4b149420c8f230592) (q (ReplayFast.packedGroup 6 0x5ac0e58317155105ae8f193a524f1046e20c90c6820b0014012849d01fd040e0129333000a2a8c2429423154a532c52240ff8eba19e43be8cd311d902fe0ca81fc80cf09345b7805f1bca019a05bc24d16de492493682af0a4101b610b855527c6508c5598aa7148a0e9428e402387620842002c273000a02dc011862d0e5a02fa011c00504e602dc03693330046009407a8803093503d602c8e3b04fe3e8a05fc49d049a2dbc1108de50325008e1108273004602dc32180bf0cc619bc92440bf800a09cc01180b70c861cb48f380bf24b2035c0b5927c817f02dc321802304e60884a3b40b7800a09cc0368d2a80470014139802309b646cc07f4023893a008a036d1b3016d016613a8289050e3922011c02518ea008c02c864304420014081898328161cdc90d806d060d02de4e2824b009a486a03ad48b094e1cec0ca400580f601d41108273000a02dc30b94e124b2035c08387e0816f09cc0029371046e01ec03a80b702c202fc07a925901ae1f5c04c83af058103d624e80b7000a08dc139803102c2088403a807b26e203d43f093a3024a21ea07ac27324e61b1c11b80d30bd102fe1398005044201d403d9371016e05840c08237006204742fb802b0fc21cdc24e8df8816f09cc002826d1aea088403a80f5016e4ccc012826f093602fc31a8173094e0a5a05bc273000a09b49b8807b0bce190c30b872d016d03d696994fe817f09cc9b8807b00ea09a405bd259020e1f5a002c05900ea001405b91e32666369c01280bf093620fc20a849d020902fe139880300b102de13983531c15016624e8576800b00940a7849d0009008e01182fd122d00162f38da700b2028405b8b6f04ea001205bc22125a6179c02c80b7017e03d46d3864318ea248c3ae807b044200940828ded0bca199c2b485fb0b9e0e040fa811b0685041640f882080b3179c9188221020a034c15f875d0c86088408280d3157e37e4576886b1b4e31d403d805902f21bb441d82d280b308840c0813f029217dc02c83768bcf1d746ab45e59bda15622cace6b05123f2a29dc025029e19e2135c75d046e09ac92c866324960b6429d457784e615da14bc273242e430c14b828b1cd648fc7e54577a9d62f522a2c3b115f50f8e1f1854f0aa62cc2296c3a91585147605f897c89831d643aa8b34897b053409f802a894f150c43a449ba85a2c3c1b58af8875f0f4c1d742919f96430c1488e6a87870f0c55142018cd208021fccb6f0a410f8e591855516410f0e5568ab1284629121dcd32f0f822c921dac59b16590ebe3ea8898874707ec42343758342067c387416d8d9205b490594070ab10d5637886ac86632e341fc43158e7e53ec2ac4303807e3a8a17dc42123150b9e362863882cf059c25e426d8cc609b216cc6670fd50b4e33385590bf607f4348868f02550166069947f04420f1426092a300b2325a13bd0b5044710942118e6c84031f541e241db8c021ab20c9c7d7249103ce28e8e2081a3108407940c98192034453483af14f905ae373875d04721fac64441399fea0a64722413384420c1c90d410781320b0415f819b0cc61a6a068c3a7076a29c2064c3b307720eb45ba40c7a9f609c2055c235110d024e03e82f0804b4d9c012405d82d607fc3db4053883a0d92018c41d24f5009601280c9067600c4049805d0ce602ac029924d0936031a029c67300a653e41c9809d078a073422c40ab819200c405587df249d02ae02e8031019202ac3ef929c815700c401280c906760a8c12d8025019200c4055837d029204fc0a6802b05760f12064c03100ba19ac33880ab06fa009406880c9249e46640ff80df0c5a485ca70841f13610346012805d0062034432283d70cd619c4055820081a3369c13b40c987ae19ac338805329f20e4c00894f1049618b490b86e9083e0d22029c3d70ce206242ea864a8063024c055802505fe00c419d86a7004a0cec02e8645012619ac338867301560df40298545018e108409c817905462fc420f833080a70194a2f83030e3a156444d868d0f6e2ecc20581ba8063024c02e8031271a0b4c6d393948063017405582ff012619ac338837d004a00c408385cf0de20d2433886731b4e48043f48053044a17ac0fa815d02be113404f860c80a719c433585cf1b4e4804324866b0ce20b640c940358dfe0f12018c1db0a86017405582ff0c8a1924049866b0ce219cc1be802505f6019415f82bd28be2754181871d0ab200641bd80f90f6e2ecc33d86f10d161b0c8f18b0304e20a8c1e084590b2603242b280d1006a52e47378b4f20ce00c4733403580ba02ac17f864904e6024c3398223104638c479c803500a601cc3bb8109062a17ba068c0ab044e088c70d8133144a03444ff4227884a38c2111c0ab0f8a22ca064c0ab05ce0f0c06441db804a017429680930ce6076c09c84210a89076e02e80ab05fe191433586710ce60df401282bf13aa0c0c2ac801917661bc420881bb1b4e0d220c9c1db06e9041e05582ff020e0172049c05d0ce2009404982230c5218b40c94223804a02ac02e8093044e088c325419383261792113c0250156017404982270c8a19ac6d88bc307ae19c4100c37d0ab2071e2e786f10691041e1be886881274d9c049402787a2009c37885148127024c05080ab00ba009417f810716de09340e3833b26fd071e10081f30566) (ReplayFast.packedGroup 6 0x279c4f989e313ca27d41e787590d6a02cc1ae870310fe0b8443341538816060c2a1920126ce00140a983a5065e484c01289e713e6270c9e889e282a7102c002802513ce270c17b83a9019e2792080c5f7009617a43229367000a0df43358671089e054c19d833d065e070c3de84570fd24e5408041538bee012c00286710cd6126c2f4864507c6052496f81c525c21f3422b840f011a54ac012848702a606ec9fd8ac9113517fe571836d15bd126e2fb804b0bd219149b3800506fa19ac338844f093648043f4939507c60cf419787bd08ae0406234952b0fe60f1410c844902024ea224dc0050292071422b840f2a56009424d43e38ce219ac9ca83e306b517a62fb9367000a231c2f445fb883a229a2fbc2a326ce00142fb813f029a0bf417f45f785464d9c00285e98fd21fc22f3caf516460db458345698ad247b22f2c0950ee5172e3788f2e8b93004c9e145b9882a109471f402da8be00b22cdc0c1017215a22cac14b0b5e05f20b8c1710e6e4b7a290c52109ca3a3420a8e828a43148474a45818ae61bca070c0e10821148620a8e8a899b38bc74a87cb1cb1103ea8f91672a26103a24dc48727f911ce53285c903f2067c8b982be886b1e8c3cf8f6687c7173c378834687bf1424283834c82871d8c24c942081ff050c2ac86b701fd0d9e34584cc85fb198c18e4267a42e200a07ad48908e50166002837d00b2099c450405980b2009413383e71c2a472c0c180f5044a06143f08bb11b26231c6958aa3155e2a7c1b6852084cf099c02c428789362ca2086c379021a0912133c67302350356a7f836680b3060c096805901aa4d9c13386f70d2e0a1c0128aad15461d6c10b8ab1029229141db85a5086a0f7c555833915b62a82133c00500b200945578aad07c6291413383a50f2a2a9c17e885910ee087455843e38292060a133c02500b22abc9b38aa3155a23b407a8183025a472c5228151154e168c17e88590f2e053409f922b15422d6c17f87f1060e099a143c33f0ded0716330800525be123ca8940d5838a00141be80d4838b07149b380f5000a493c17f41c5830603d402c8005038a192c33986290c564c0c0128286838b08e40248091270215a40e24287955a2abc55489d10a96345a07ac1f1241d01660c180f50b3603d40c188c700b208dc06a41198c56046207ac183118e03d4012815107c503d62ca82870526165202cc0f500b238da205ce1b244d0d9e9a1840b1b2618cc1b34291940210942118e9a82730a4409c828f0b010e1e316838686c710741b1459b8dee0d046954591831e49d22c0c28d1d3515ce35d85728aef1af46604287850e39122b9c6b905a50e761ce839f05761e922a4c42128b50c7e331800506fa0b4c20e82650c7106762448b04824306742c840d78242035a161c31f058514ee3a387390de51486290932a8a5310547bf425585ba0952290c427082e429a1bfc3d506fd147686d8f11035e3e3228dcf1b035e3e6226dd24d23be37f20f1c34d03c60d22181c03b0605129e26f913e893f01b4a04839a893b16e417944978b4e0f7a129c2530ffd12161a9833087f3061c40d93be879b00140a792a105fd0f263ae87ea83bf166c0ef402983e200a2105c54904150efe114855884ab0b3412a43af86ee1aaa019c28900650e0613f83be86b709fc434418d8eb2063218ed36b0e110c561148572861f0094187430d804a0c32036c70b00d90c2e0d087dc860f036c2c042fd8eae1e82169c27f0ab10a5e012852884ff00141be426d849a0fe2135c7571a7109a60cd92f6827700e41854033806604ea131c3cd16c908861d892e48423482c2f441cb89fa4eca0a7c025029d06565838aa7061227aa0b5c4eb02d5064e6748c4682d713bc1ad41339eba13e485b411b8ec62a12082c0110f69040e7ee8fe881ff1a2c29e40f78236429206bc12503e90356321875d0cce1bd2069c7cf178902de3ae86f2816b04fc0c0408182c64c0c3a3831480f70c841cd406d86460e72033c6550695014e2a785550a35001624e8081000a009455880252666001455183c911da1d540338aad093e4d6448d8763124615942b0806d0a862a749358aaf154e2aa40b08aa50a761a742e286b30cba18ec3c080530e064fd2033c49d004a00149998aa30eaa02d40338aaf02c20f54476822100a60c7418d8aa1071a2a9c0a8817d00f617ec2fb87372745019e0b083d5004a4ccc0028aa3042e23b4110875d059e48dc0338497154a53fc18b8aa903962a7492c80d704c61f5c07b927d0b964802033c067016e198c132841e816b1274036c005004a4ccc551806d153e0db455780ff04d648c46728193153901b624e806d010302049948221248e034c06a83070fd101b6002802500da2ab424f8005004a2ac40828aaf00da2ab49ac8565154e1a742b08763016a49ac40884731a9242a40a7835480db00940028ab1020a2abc9998aa3016a18ec2aa821702060ffc9ee806d15520eac54f9435154102d605a808119a60aa424e8221248e260c03380d3026502d624e8005004a23b46728aa5055e0414557933315460884558853b0e721d8c5568555282e508c1d283ab148a2a840a480b5262e065c98d87d72621041624e8025000a04143248923155a08846728aa502d6121418b8811213d064e0129333000a19245518923155a085c3ad8221154a))))) (q (q (q (ReplayFast.packedGroup 6 0x4de308841907e6202440087930eda04dc3208f810daa3d620efc31d03360bcc0ff81f1003608a41ce80cf0ab61cec31c8749065506fe12d825d0b3e1562049c04b2366198c6d880052a3e115c0df829b04ba0b4c1948c89012506fea78831d05e60f04168414396360fdc5954115822a295c1888a5d0286464c52f4143822a295c1888a5d0ec6154c24c811b2a5629842b085930b5a1a7452c8a5b0d661c040ef8616822b06fc52f811502860f620dfc005037e13a408a864918b506fe0df835927aa29721acc6cb06b1045600289c30a86159452e848b02290f6652e86d706b3155408a43118ba21b5c2a78115800a270c08a8a4d26ce0c045294115822a4d9c52941158d6200144e1821514c2197443187fb10b221dc42d88830fb60f641eb8a4f14c200144e18215029e13a408a8a5f06da1ad40c68ccd16861a5c52b83a507561ff49db8a5106220c841248359049a0c7208ac00507b213a453087530ba215cc324875d14c2053c0fe81150df21bf434b85670db61c4a358d36714a600144e18309148a1ac4a6a46db8b46295a36bca5d0d97122c00289c28d8f1d5c3a98b34860701041814083800a020a171c62b05c51afe0a7849505fd1aee26f8c0e85471a7436f942a849f192402985430435034e335867106b61bc45b7824d0d12192433986b905461aa41a1817900ae093c542805380a6034a35cc29d054201b2121c039048519de37686768d33009424340138026006c041466995be53cc57840e580b60392274c02509d1146e0fc866889d337c452244a7894e4cdc28d44a79ede3be40d890e48767129c27443ad80420c8416043a78d320eb453583a714e50eb61d683b316d914be29788248a8b151458842578c3e095a355c4c7238902d60ae80b48d4f154c08946a588a20f0a317c62f08211a8e21484271c8d09a61908268873302641cc8318817b02f415545a38d46168c2d08a608d472ccc2d38a5c87734a541dc8b2c8d332c1452a83a915f91a461b68b048cdf19bc8aa468f8aba3662342d3530581160699885808cdf0094a45466983fe04ac05d465d8ea6177232acb0b1622499c52946478e2a2cb2131c263138518f601294828c6b1d7420943f186fa00ac1f880c2815f27d44f389f1015e2792318c02515cd098e4f189ef13e227b413189f28827104c33c419d833a2c32312c9e513e2279c4fa838d13e5188e5778a4d15c2008c575439187221252310c5c10b8a171c5d3460b8c1617ea239c73308e5185e3a887128c1309345b786750cda18243a644f78d6a085c666449f89ee127a305c103006118261308102816f199c05b43f18cd204aa175c3f105d516e62dc93d6893b08a424e42398472156228bc7330a2d107e30488c085b31d7416c40278eca009a175c6bf05d5040e11d841e81a3034408145258aaa14922cfc323073916065998b2d0b3e2972207c40f0b0114762fb81b503663a92065c0cb0a3917de7ab909703623b9227bc0f101de3892079c73301e5138e8b2917d0dae1b6489c44e1842a519a20ec41d0c410816102874b0f6d129e27184f709c23e2201ec4a7006e00f475d44a79e5600e475540cb894e032a2f4cf3b2046223480d44e989c644b42748f8c89c73e4489784e3226d165645493348a53108c294458182d23fa2182c02b01760c122a3c49b17e114f6892841921e9136620c8e568657274c06f80e308190bb618a832b05d9133628093b2894f06cc0da8eaa85db0fa4176449f9e2203ac748449ba49a53fc18a949105d912561f482f085230a44213842108523a4a05dc0dd01750b9e30182e688e71cd431c405380a6154c2a38bd085cf1014173440fa26213cc89a43c3878613cc27584a68817058c29e81938e66064a1f1cce920b6127a1e1d0cf09de13648a142f78332162a0c9c73b0e8602fa033c34b0a2a064c03340f38e761d0c3a380be81a7014c069406d85ee00141e1806d26ce0f1482281ff07c501b61e1806d05ee00141be877d16ce0aa407943c380da0bdc3ae8581000a01b417b840b027e05341e1837d0efa0d04153831d05fd102e3f4806d07860bdc00283e385521fc21e7c00506fa1df48cd43c3877a2d9a1aecfbb27c10bde0368649000a0df402c86e70cd64d9c1e480f3a9e20bfa036c06d0292060c0369395043248043f4882f01e502ce00c82c080db0bdc24c806d05524d9c002837d06ba17ec059435d855201642a193eb004a0f0a17bc06d05524d9c5db8277114e02ca113cd770ab1070e3ab93a10eae1b6a0ddc1630e7d054e9d5870d20b504065868b3106da2bda059c025050d01b633981010bd217dc9b380050166052419a833b242600940c581bb1096054c1ed8a530ce20d6c5888473076201b457d41bb800a102c17b89e713860edc4fa40b3830648043f4939501661124079c219000a0df466e85950ad502ce31d85f70bd2191408080b30fd245cc9ca920103064d9c0dd833d065e484c0c58671000a0094425837d078a03e40e186b708fe1564345835d0aca179c1138e3101d603ca1aec0250ad6121c26b80f301d613320e1c00506fa11a407c871d0a6203d20ddc63b0bee17a43228101016648049b3800506fa209c012884b02a60f6c5298b110762033c57d4153892a03bc0788e1c81671fa48b981830a864d9c00284650816054c10c81c926361c5c1d2802513c2) (ReplayFast.packedGroup 6 0x150c339800506fa009408a83b900fa02bc243849f249a01fc0bc802b01a613240b8c2c30c61046633986712a55031e8c68103268501f63358671000a0df403e80c70c86182a063c0c704ce01f2063c07d1b9619ac3388645018e484c068c5cf06b5031e081829f04be46347488411083643ea03ec0d10c8a19aca3d80c7216600946e58671008a00148de884b0232071410d81e9245a01f424f83bf249e05c42e5421b814e0bbc9bf85cb04710716012884b1b9601541808af1038a40541a882dd20fe41442e7823882330014012866b28f619c48de884b0c8a046415e805520a20b7480a81c583d209c48b3849e823319aca7881e900fa127c644924e81a342cc012866b008a00141be9367050e0bfc37383c90231031e06880c721660094335800526ce0a1c17f8057023302cca7840d19b9619c406390b3004a19ac002837d28f6191498e85590d161bc42e7814907660d242f382a10b5e4112063c0d1000a0df431685fa809309640a4817102924b7c08c822503de023402487cd04b21a3402c833510ba0d0410d829d0dee031c0e292030cdd031e8b385c9231a031c0a78494818f2fc4063421b82924b7c04680490f9a0964346806c823304640a492df011a01243e682590d1a46b410d885d0b92053c24a805922ce01b444e86b90cdd04660a492df00921f3404687e104b21a348d6805910ba126c5f88119055109663a587392736093e0228b6f049a05e4036421f96de09349bf41b79666164459641a38f820ed45994197807612b20c9c763249506060c182a10ded056610c8181000a0df42cd851080af086402b814903024c6c002837d0b350306002837d0af6194a02bc219000a0df40a480570325017606083f080af065c02b800506fa198402e8158832f0f040a481ff0ace158c0cb821903a203040d1826907d1068e10c8149032e074405c800501ca1fa20c9c5cd0b364c6a02bc1490432015c229931a80bb1b9c1e4405784321662029c00519c50116339811b008a1ae4029804500ae19cc338866b000a0df41ad868b0346064c02e8538834719ac3388057008a0d6c37885cf0d16014c0db86450ce603d46da81a3000a093c0128487147627ac57a8b21163a42fc589409181221162029c04500ae19ac338800506fa19142ac868b0de219241398673089a0f0c287821f0816014a10fc02513d62c84245840e836f011432280d18ce219ac002837d0c1502060f881ff0301011602b86730ce219ac07f873b043e016404084d7008a0b1c169862b01a200946334081800a015c07f86710cd60df404086570de22462040c673000a0164009821f00ae03fc39d86710cd60df490b8ba90f320d5404091e900a603440128045036e347c2f44045800a0414009837d008a05d42bd93670d360e6435f40538236014a10fcda700b103fe338800506fa080c2ea86670c9502cea7080b3070d015e1eb83d1045219cc33881f30bda015c1eb83d1000a1924031c0250c7a155467d405d8c5603d402e80fe80630a345cd402f805e39840188425210100be031802e81570014a424063806242042108062805f00bc1a44031806240040178fc104ea009414b89fb0f5e1e0c22a844b08a23b8c055908f01d613ac27a8e61211a05e47aa4031806242440178fc105160094293841920f218dc3d78807043e109c03182d0843f00c41769090806300c4771821f1cc203ac0178fc10512009429387af0f0602ac2129081083641e403582e281573b8c01780ab1f81087e31683128063087c20d907900d618b42088031005e46342a3809120663d540028bc2806300bc018834a843f39840c4c29f02ef017c041c043010500c602480311cc20a7c02f808282e305dc0b8413d800a04f42e44171800a05c2055c83520f5018e0bc908c805f00bc77191b30d72424422a8423210100c62128455210100be012802f046a00c2017d36703121d74002802f046a018c39182fe80c7053c17782f1247e49040f880db00c602ac1374189800a00bc817906d050e212c0758e610536400416e80a700ab17fc31e402fa0da00940c4824904b202140108099012a0bf415e821f000a09cc83682351a8200bc7308da7212202dc31e88990db24232017d06d046a00bc07580ad0efe1de43e4830f07b641d4424828300e6400402a803117e241e217ec27305b60bf414d8e61005e03ac9fc830c84b30b0415f906d004a06241248235000a029c14d825d04b2096c14e8e610ab216cc37080eb0b3e0ef44254189846a092c4638011068e0afc16094f9077a0624018828685db10ac73042d19eaa133c27885ef0832423467590788577026c44c424384863a842138e9c848710a4215914a8453001417f41df827a320201cc03919de090a09bc045030104ae0ec84a702290406002804705425212053d4f5014e011c03640a78cc60bb415d824b25f6024c1eb831d05e6066c1d681ff03be0cec1e0812b014e0b4c265868b09861d8c33a8c96814f0c7417683ad03360bcc0ff824b03be0cec0958393077a0f0419e8229083a07c406282bb04e64bec049861b0c8a22b415480a70cf211cc0808b4d192e13ec05a4101898e3432053c06f115a12840c4801b021608a41eb848308a2112c33a860724c202fc1b384d7004a045413181010d8e4cc41e580a7127604dc2e98f9c82032ccc58681010c8d)) (q (ReplayFast.packedGroup 6 0xf4401e8d111a8a0b7402a8adf0a760d4419b8d24807b003420c84270c7600f4241802516de0f4c0f981fb07ae0f442288499091e112c0eb83a319f6188c1d38c9b0b020854a1c82df05c239e2006c00d03024f1a006cb6f07a60f5c1e8802505ba35ec006814102b900360c7814116de0f4c0f981fb07ae0f4415980250142074408a82dd04522b8457183a9001a35e20c7c141004a2dbc1e983d707a20b745708ae31ade093c6bc415d82ba35e20a0c14103030f5c1e880190451059603c807f005505761eb83d10d7208a20a6cb6f184230e20a0c14116de050e12683d707a20a941144141804a2dbc1ea83d707a23564002832f1a760d44334410f821e04c208cc7f906ae07aa089c52b2781044627c90e281f313e40b584f52291032e06580f5804a0452078c045114103be1e9842c81d700143f840dd82ba077a06cc0dd088d01ee0cd807a81a7085c00284e081a3006433c40c7844a4b8a05fc5e5057d02f6298832a815f14742fb8eed035e3d8a016d38d005902ae1548058812b00940ca409188463dca03ec6190c223faa039c4bd0699019e23e866501b211e431583cd00ce1edc2028633081218dc302863508264a84157876300e60aa40128cfb00c618f406e81ff03e207e4062806f168a011ca1c860d016a12f42b5838100fa196c22181450142500c4f78597015d01f60fc80c5074201f42dd81d480fb009467d863d06b2188c131802306022bea039c62b079a18dc15240678cca1c74a2f87b680bb4bec31b9312809f013c71a80671f2219cc2158fa0809f013c0398f80809f013c0338f90809f0d4c6e7804f00ba0a92039c04f08323e82033c425084638d40278fa080bb48bc9b380791ece00145cf8f3f009e3e84653805d00ce183403982dd1e96026404a88991f361b640c0863c80e73d9c79f802515c60f6c7ba8849065e0d449098ade80cf3d9c0028b9f1e7e00940108165057e3d2c16e8ae315be0f6c1a888491ee901760028051973e029a027c04f1e660a843398f91008e02ac028404f809e19cc7c8835300a1013e3398f91009e4e94028c4151f01013e14f8f3f052e1e9c3dc802525f6013c75893111e960b740c3844f1f0d013e14f845b1e7e0a5c3d7880704e619cc7c8883d1f0e108420a8c0f1f363e046e8844d058500f639c803c80830a94136914c807b1d2c33c403390e63fe200cc03308ae0062019c6b9008a003410f866b0ce203441ad86490cd619c400c8045001a14241aa86b9068a00141be80450ce219ac322864900320034226868b0a120d540e680330ad6013c2de40338032003402281cd0c9219ac338850906aa1ae4322867304e600141be85e1007a0f9c2d9837f017e03d49bf8179027e053401987df072100ce4458051004a18c42dc8041047e1ebc3bd8521006601cc07883fc809f1b04449403d87ce0f12006c6b9009e0d6c00c844d0cd619cc338800506fa00343db820503f207fc16280ba801b006435c80450a8619243398005001a16dc66e803d07a20f5c1ea83d3056600941e2811500ba18c431e80ef13ea278c08989e680bb322c0d78d68801b0d6c00c86b9008a1924322866b0ce619c41398005001a014401e8b6f271a0acc0128487198e0954689403d8ce219ac35c81c706b500361be800d0056359c2b585070a2607ec20f400da3c61134006856b10de06ea006c5b10b761a6401e802509f6141c2c985430c76045400683a507bd0036042800d166a2ccc4fa8b2f0d8e08545f980eb0fb2050c3608c9e801b19ec1be800d165a008c57f87d506463cbc234400d831e1c0468c8b31125227c458b8751041a1c643e981b70596225408880eb101e495421784b307f60032013c02503b2121c0658114803301140138019000a0df43398021002219ac18291e306b6046432486450ce209cc35c80670d160c2c048849500ba01f439d940526fe0be2048d17b012101f61398119004e1ae403386490c8a19ac3388045000a0df41bf80bf040615ac9bf851680cf00141be867300420064008866b060a1d049768025000a19cc243807d198e068c0b4405d8c1609c2013c0bd02321924322866b0ce619c4022800506fa0d6c013856b02c61adc02e9167048e116464b888503d1009e1ad80bd0d720544354866b0ce2009c17c851507aa0f4c9c684bb078a019a05ec66b0ce20d6c05e8157028102f608c86490c8a19ac3398671008a00141be856b0d7208640b182270d6e017407c800f003601e412382c1092a2d34a6781c104b2031c05e405d800a0df432285590cd619c406980a10d72017496f82b3038d0176002837d0ab2175c393868b0b9e0172069c0d3000a0df432285590cd619c435c82190bae074c0fd81c682831ae439382f881a7034c0a081c4809f01fc0274141800a0df432285590c9219ac0228141034a1d1c3618516834b19c48de86450cd600141be81a4838b034c002837d0c8a0464324866b0ce201142b591bd0d6e0692069c00506fa19142ac81190c9219ac338804501a61b740e2856b0d6e07a626283190b190716338800506fa19ac32286dd06fe156402284bf234a1a140fc81fb249e0be444586b926fd034e06986450ce219ac3398045000a0df42ac8b4d0282157417c8411164d034e002837d0c8a156408c80450c9219ac338856b0d6e03e416086710232192402291bd0ad6) (q (ReplayFast.packedGroup 6 0x128c07e8501089a1ab421d86cd0dda47e41f5881909e20a3a07ec2710946000413484330482170c2e0847b09ea06c413185ab10a62014607846101fa4ecc27e83ea84e309a421982410b861704308821f08f613d40d885032551087e00085012766109c20c842b07d60fb425286eb00c214ac291821e84d30904273950d105a205c428826882830504022826f8ce219ac376820884d3170c2e091f908761134a87847a84cf33540038cc284c700042e185c50b821b3437683eb09da16ac2ab8841109d07162fe81c484ab0cfc1c142418482095212fc681022e1e2212acc5504be000412a8c290a16117c1138c5f08a2316426f8c510d0e3a14131425f84be0954614800119ce14ac622817908362f8212fc00104aa30a42e18c5104be1ffc4148beb067230ea12fc00104aa30a46078341185d095622f80010b8e170c12a84d7007e112c625824118aa13f4628950d105a1dc440b8805086e17c41f9425588be000412a825f044e317a12fc25f04c71064622425f84be10ac5f0425f88be09541318c590b8a170427a84cf0ffe20a4a868c510a5634342468bba84ab3154120c2410ce6117a120c42718bd03f62148417094a04041f640b1820200145cf8d951a0202162e385c51d1d001e04485c70b862134045400184e209a40588615000209b427284f3000e11ec12a8de3010a03f46ca40858836099a003c085000e114400e400784d200041388451004a09bc0bc84a4800309c41348085048202c422f8c29000213cc2288c588003117c2e0800118b2177c28480251641000622f85c70b86171400087ff0ed6202c4148439086e545c00385f518a2100c07e8c44800318542e385c3181e0fcc6178001067610e462088190e22214c12f427184d20904058827105061854144826d18aa109c149428989de546a141c0b1048209a4228827188be0fac30a84ef04d909a60428271048202c4625843b190e09a42288dac84d313cc1418d7f083630140bc8268850713cc25587ff1052545c6d2843b01fa36ac213827d8ce636ca07ece850a56180407e408584e2090405885c30b820a0c042827d09f20a2213ec0b1048209c4042828b0c1e09f2045c5c30b82543a042c2830b8e170c2e08c4b09f211448c38c590ffe2014084880b10a6022c21c85ab186e02140d982c118820dec1c7934b18750a2e141828b052719cc62f428f9086155a145c4f90b861704145828988a2461c6d6828910090a2e30a826c851306c421f428388be10ec30a827d89f209b213ac5c30b823014a8c8c1684e30904058844b08be09f425182750b86170425584f304e2202440287110f62214c1c185ab0362007419d857108c109f62e185c1089a011400c847b01fe009425584f30ffe201441488532a2e16ac21981b10b06007427f8b1e84eb113423d42718b86170425584f3228909be04491f922ee1962136d1f910264aa2134c61500760fcc3ff880b23f236ac20b8d7e84cf05e460b426388a2117a12cc25917da0a6466d4259851e0a3460e42418162090412c425f8b8617042d442598b86170422a844f08ae118c21d847b011613cc40c880b10a61ffc2d49187181e1c4400e846106760e0a12ac4f309f23272120c02508aa4c442e385c3089e11f458a8c8908ae4982058c4010162308c21582548163100412c80b119be09046db845108aa383463291f910161ffc5bf86bb09d604646f7951d1bfd0906225840081630094200845108aa112c7068c651b6e022401d91f9103a1e140588241036235f419d804e84b3367c200841904ab19cc709423f812e08fa0f9c56123a24c0c112875f228207cca3f424f800a0df403f807902f901a6034840c826f058c10c817d026e46b20c5c18b01a1091e123870681a7034c8a7419d833a279a107d2d50551061e1668186841b0454107820d13cd09362268ba2818311d40fd400d801a0302123c00d106108fe00682ba847300342f240ff801a03fa113c00d0ced087e006862e843700342974209801a0d52102c00d081506ee00681ba81af003406b4075801a01d2101c00d05f107f6006889a83f7003444c41f5801a11220f9c00d08dd07ae006889c80d3003403441dd801a07720f4c00d0f19077e006868a83af003441741cd801a1a32091c00d0245071e006857a838b003410441b7801a07f20cac00d03e9046627a81188207539424e4053859e040c130826500a5040e91b82cf0eba00141be93e70aea040a064c0c903290696184800513e9068e0a48510832b04542968544831f00340ba857a83031d94068417d801a0864313415d8b4a184a0a6c00d0a560e220a1c14317aa011c139824a8287050c0a68e4d04fa4faa0a6c29527d5050e14993ea8283141c022411989e6013a048c119012211447b64119812204647b64091884a024420a8e2b00320d4c7b44119a10e053c7b880250ce6123c22a844b1ee63a9c0ec8f6b0c2210642c085a325523da42b692610ffe53fc4058a65277e3d0a05fc00d017d03b603c817c807b01e403f87d4801b00f4006863b273900f69c6803d001a2dbc31d8142807b0014006863b16de0f5c1e8803d074a0cf4197853b0c7a03b416e8d0f0daa3482076c3d707a218f40128b6f07a60f1c1ea8ae315c22b7c4f080550eb2053407480ed1a1e2f6c69183e1070a046201ec025001a18ec5b783d507ae) (ReplayFast.packedGroup 6 0x18a4075919929e207fc1cb8369050e0114012806d245e05e40638fc70266319a09cc0c9033e09ea070cba31b6a019c07041278032485a08fc1ed09690466241802506a60bfc9898486822f4dd4888411380321bda07ec00506fa123c18240fb840606ec2b540f98ec60342063c0191bbe001408280c726ce03fca7c80f8818f1bb41378ddf0a16369c5d480c681f3466411440c7900600140098343065a031c18a839701fd031e9aa82288183185471340b1849e4112047c45d17c63dda045d1fd23f607541274001800246d2042cb0d03862c3a037c179055500c610c81d31b0207e41279200803b360410c817f03a607e4127400793e20c24556400382d603e408c8f988003023c060800700060004315801b80322662001c00301620fb2003c003000e00746cd4007800e00742514007800e023c07e801b000e01bc06380010b8e022c07d801d1c0a356c6f482590062137c651850b010a36cc236857d054e2b5a042c0071ab600c465180010562021207dc007018e03ea00dc007018e006c07dc42b19b5006e04780c7000e01bc00d813903ca09e200dc007003610ac6ad401b800e023c000801b01fa036627e81128037001c047812904a21eb421587e31bee34f40f2801b07de341a00dc00109fa14ac089801b03b6104200ec42b000f001c00e845508c90076063808f0006000400e8c15180212945f682590116305c12887af100e303c35d84d709ea30445f3868726f9007600e808f01830364003401d81f6031c001800101620fb42308179003a12a43d38829028e10cc27e8ceb0a56044c68681270182019a07dc0c7011e000c0038df71b36128c60e8cdb0116018407d80430c325214702817906fa02341398ca3005613d4a9040fd885637da06cc45507d5031e003814f004a024c000833d0b8200149aa88ad19f5023e04780b1084e128a047c5430089000e001800708aa105c1f540038162000a046c08d011e07ea001c001000610cc27e8419276a128a045c453000d000e20b80070006137c04583eb08a637ca045c00309be139c045825f1056203406c408b800e000404580c708a6045a063c001067234da045c007003a114c64e4085867234f2001c0030ffe1dac414841b010a1064a86808a8007170c2e280c7096212bc00185f307e5022e04580d98832021400080d908ee377c0bc8c6e81b3106c06c40c790562034042841b0832022c06380d981621292063c419105620340428001016211ac6ef84a281631154003408b800e305467e81891bed001e0e280c703ce03f400384f109d63272003c24103ce03648fc880b0ffe2054406881910a603f4063808b181e105c214800718d2320c0808be6800f001c13380b104e9036607e854303ce031c12085c30b8236b464380d9036216ac4298805099e303c20b84291b66330c6bf810104e903f60f380c701fa09042e185c1023e36b464381b109ea16ac4298805099e09f208fc1e701fa09048fc881910a6061408f8673011709041368611018e38140458ca2823f03f408f85e303ce031c00084d7031e327426f8c930332328c2158be708320534641419981fa089c000418f89ae079c07e800109ea139c6f1818f044e38120c7c0fd023e178c0f380010856305c20c8d95029b14ac68684710299061606382411be6326427a808a828f139ca8640d9818e0364643411f800a047c07e82410b8e17042478a83145602a458b411f81fa123c2e185c10b8e2eb4063851e81b313c46d540c7800207140638185031e1a1c0f991eb03c203f4248837d028e0d042e08451067e1ab430192610d7a03640fc81a10b0e12043b0840714121c1c12a40d98002063c0c281c501fa114493081e109220df43438603067e031c0f991eb028e0d0408f85c105ea163c2028731090203640f881c707ca07da0a3c11f0332051a0f0c1f3030a031c0e2812d0b8e17045d08bb503ce49845bc81e102922a0a0f0c1e10e4a125a0a3c1f5028e02ea0c7c12d038a031c0c281f3031e00040f385890e621cf42af820883ef282412a41e788a203f20c7cb0300021a5c39481e703c21c942e285c117762df40fb89b90b6a063a0fbcb030b8217145be80010d2e1ca40f381e10e4a0bdc5e9818f831e2a4a0f9c185018e071407e80010a1a141428585890b161cec0fb9309091e18820c2c0c70b8617042e38bad091e03f2063c0010b8e170c2e2822504c6031c7078ba50ac2058c8e791d10d8a24ba063c001038a031c1318225043e1a1c8f5856102c607cc0ed818526ba469a10fc001038a031c131812d0b5a2c0c66e8589043e1cec2b091d0818f14342829243018d098e24680fc83e71af40f94255848235946a38cbb17fa47e414687bf1039087e00086970e52171c0f381e10e4a17145ce8a7f1756063c5bb41c5889603f20c7c3b128a5045e19c846681fb03f408b843281fb03f40c7825506ee000400e850d0d0e383c10f93b30afe0714251411781fa09541c18001003a0ce423382410b86171408b8681096e20cc3d8834108c20b5c65a425580020cfc00e418f81fa00740008255031e11ec07e801d048200042e185c1036a16ac4298805181e0d04230418f81fa0074000833f08f6137c21984eb07d603f400e80010d0e3a141f6811f1c1e0ddc22c84450b0a106c0c784a481fb000413484330d0e09042e285c104e2)))) (q (q (ReplayFast.packedGroup 6 0x5440a484bd022a0834183809903fa04e43698b3516462c042d38220801f0054008800f097901ce05d802b0f6e026c0ca4071800a27ba02ec1d90195015e08487b306a20a14609800904ad0136023804d0305014e00c82aa803b007402b8045218610646e790a2803b001c00e804f808a0a9200ec05708aa015c2288eeb00a639ac01280470496430402781150292007202bd0b1008a0bea029c42b008a430a027c1b1036a000419d9094806f13449a193aa804700dc0118131014602a46dc4023845a00dc3c5878f0ed21eb405293608027159c2b191e88003004c7ae80011c5210ac011401b867a013a009c013084a38a200bc019000d004e0128013082a09cc1a98f588003005c012801b04e6004c000401b86a63d6420a86731eb9005e7b2801708323d6200bc35304e63d9421180019eba114422a844b1eb600047928025002d000600d8001004719cc7b24001804a08d422a8ea508963d6c044803b08a23d8c63c861107e6065c3ff8809100a02bc0d681a90f0a21c419e80ad000e013c074829b065e3cd47a6822f0c3e19fc9bb88650d421b44367864d0c9e1694000836306ae126457b401b804a114422a8435067a07640578114802f3a940448f630c32149c4fd80390f4e1ea426b84eb09be10d42ce880b0eda3d847af843d044e4ecc2fa8f650d9a1902009c421084610547b08f651eb218ac0808dd100363c945a789fa800f4d9c0028013000e09fc0784013802602542b380068027017401280130206153c009805d000e009400b8ab10b421d6c10b84830bba216443b875b004a14fc5508057022a0edc9838aab08961144930401780261d6c10b805d0906177443187fb000e009406383090b42005c02989e2802f0dac9fb879d022a015c4f24013800e0174241802516222a8c4f380eb161a1d4c10a85a10bb6216c41c87db0a9e01c40098af1002e18ec14a828102864d148ae83171611005e24180250fb20fd418b848f16124a045824013804a279c55180710a9e08543a9805d090616842ed8857108a1d7413f814f0d3e1bf4009863b0c8606e43ec86dd15f60fd45858767032215e4a268b0880271d7417f814304ca0baa003c05d004a001c0998025000e2c3c00b8b110d3a279c55182150aa2168400981150d062bec0118287052a08ac35780d280474f8c666802315e1004e01280071622005c10c8025161e279c10a85510ba21a7455184d700ba120c17f814f029201cc14380df052a4c340e492cb010a0d4c35794050106004c28f84d280e700944f38215154618fc0394007802e00940598aaf15621a7401289d1042603ac0038551071a08cc550885b10b2220c43b818d153e08ac357873b199a53141ed821d022903ae24c805c816702cc1b880c7002e0094075814701fe13dc00340ff804a3374353811481d70174012810301660dc418480c7002e00942e882170c4a3334011c6af0455005e01180ff002e0dc40594017804a008c04a80eb02c203fc0a88117000e0f7406f814f05fe4c34260805d090609fc5588119022a08648f68017010604142a1931b0bba2a8442b87e71866051208cc02513a20bfc02e848325662a84a1a831b2426049c195831e822f159441b40ff81d6008c04a805d0906009407f8aaf1562045c08c8114822f0094558814115522744109805d090633740a580070a964b2408b869709b905060b080250aba1f448bf8de102822aaa07fc0eb02c2008c04a80250166031c18480ff13da15743e8917f1bc227bc0a0c4a106a61c540aa811481ff0c2402e8483004a0504003821702ba152c964811527ba1a5c0ab80fe82831acc0128cdd022a083431f854d1b1903ae0128023098201742418287028e03ac0a080b3018e0c244f6814d000e337408a820d0c7e153474c414d842e1c820a0c0eb0046051c01282870982025402e848313a22abc5588aa90426056c0a0811519ba052c003854b259217749ee869710b60e943ed93f3068d050602e8483004a05749fb80070fee124c41c93cd154903ae01282870046025402e8483028204540758119156103ae02e802501d6040a0a3c025153e0c244f141418296086434740eb8aba1b8c02e848305fe053c01280c702ba04540a582190b7e45d41a9807701d6473c0b386fb03f23572011c095004a2c3c5888751004600944f38cdd161a08540a58aa300ba120c17f80710c7e09ac1b7855507ea2bc42ee885b101e220c0a08b0926b6082c34b8b0509ba136a0a0c6c925dd008e012805d004604ce24c8b0c804700944f38aa300e201742418025022a2c441068b0f13ce2a8c04a863f04d60dbc2aa83f515e204cc0b080df02a2008c57d831b045605041b086af173e149434b81e282830bfc13f806d04ca1562099d46507fe1abca3a411982ba040e24c800681ff0e941d5834706362792063c025034a2c42059c02513ba0c2458740738aa20a8a02ec2ff016601740638025090e1d8c03940b38166031c17f80250c96064c08c82d30446037e9f3828680e7053c33c80b3018e0bfc13f80251752485c07f810301d64bec8cc8393060e07c406f84870bd60504036922f00e502ce17f827f029e02cc8cd40c7818e053c8cd8bb705fe00940998287047a229a099c27706a6510a063c27f029e001417f80c701670b64a7880530165031e00282ff029e009432580ff242e) (ReplayFast.packedGroup 6 0x4e00282af097200d2007c029008a0aa468282a5001a0014053800306fa03cc10280130cea06dc0ef837d0ab208140d1844b004e05941ba809f01020d04007402780f61aaa009c045054a00a4002837d040a15dc001800d0552018405393550236004c01384cd006b009431e848709c5009e1be8459048e009a014c0450552018400282a5014e000c2068029006e004a014c045009a0aa2009c045001a068c0239355014602d403d813f03e203245d1844d0a920172001c003006a01140414003806a0114001801325aa00a45db91d08027013c001c03500aa34140c08061008a001419d923f014e01a45db8081023e000c68680370026196a02ac035008a0a4201ac045006a0154026820e80ab00d402c804d891e343201ac035009a373c001c00323a1013636286c105a500d61a98058800700d40228005054a0cec19e80a726ce1144001946f0c6100d600380450a6a00d4202865f198200140c0804f06760cf405380f9065e009403184870ddd00d60228537006a01649178054806b0114002837d009e0cec15780ab26ce01e4026811f0102029c9ae817d006e00d2014c00506fa18dc03594ff0cc2123c0c08029174604dc56e8053048e0332034c73d0e620342033c089264d01561528006809704440484041800e0064015403f800e053c9508bb728f6229c02a403d9de2106477e4031829200c2007c113000a4d5401e8335001d00f69aa8005068a369c01f800506fa00f41cd403f81921b4c31e40378e3a517c5d1402f8c02098404a401d8292086404d871700fe0eba009c21903ae01a45d18195089a113c6c0400b9e1210647914009807e1e4c098810b0012002c09a84e709f2043c3d887850eea04b413982510032012c00e8013005e00dc7f88f2d0536407430f8d3520b2009427384f9008244145ec92b510f9010627c812d08323fc201bc4f909ae134429580371ff610647f2403789ae1a4c020823b053600dc197805b07c5004e00e804b003209cc01f87930262042c004813509ce043c3f7877500ce0a6c19b806f0d0e004c0e5406fa10a3ffc83480250c3e33c469a82db20520cf483783db07760dec15e40678f6209cc12880670f2604d427384d7007e043c7de8fc90d121f9435683330d9a4e147ea4067803a1e4c09a803f0262042c26b868701b24f0418b86ac80b705ec11c8164803b1ec413982510f2604d4278803f021e04b43f287ef09ce13e4033806f1f7e3fb400e805b069e0dcc1ed83331fad016e01293ab0666016a037c27309ae01bc19b908280df00743438337067a41c41ed8bdd06f1019e0178ff7004a0cbc0ac8114809700643d8827304a200fc3c9813509e213e40878067048601bc038842b009501c619b908a80cf00643d8827304a200fc3c98131021604d4273810f00ce01c4a4380d91c8610ac7f740718f2604d401f810f02620064033810b09ce0cdc03880d900ee136472f4077883610ac83b40719cb610ac842406789ce13e426b812d005e019c7f8842b1d2d019e268852b06b9016e1bd8fd707b60eea025c3371cb9010e22c809703e207e423a80690a561502016c0250bcd00ae1988cc52886001c03f8005005a4c4c330847f00b605e46da823f0862012c0158543176e530c8cd8679004a021431e874f08821134018820d0b02176442b88450caa0db41088668805b001c139804b000a0df41988cc5005a0b6c331819300ee05e40129443090e0144033807d08ba0a9403f813b04ba0f6c44b820103f6036c20f82d280730df40b9817b00fe01e40f487d501ce07ea016c00704e600ac0028331198a00940bc814f008603e40d3848702e605ec03f8079049e019c1d780e5005a08fc22e807d007201c2021ccc506620014047817900860094025808d090e019c08a820d010a06bc0d888a5112e021c1e2837b005a117465a87a70f72022c15a943713e9023ea2f82bf013207ea046c007029e03e2045d26f1c46194415c4071a22a1064878406780560b5202fcaf30d222c62025c00718ea1d940c540438a523dda015ccc5066200140bc808d0086030c0d3837d001a01c40338007054a017c015810b009501c61988005198a023402180c319ba00942278db5090d019e1398177202d00b6662833102f605cca21923f000a0cf46818051065e00b41e7936706c201541af863c809701f404740498c3a187c808400d88aa053c052804b000a028495082af0cf2466c049874f0ec64c4400685c922ce030c3e6803508ae028c1d092ed0192009431e8085022a160487590db212e02a436c925b00e100368d9800506fa012c02480930172115c227859b0ad2003404580b1065e039428d8db500ce33aa054c08509120094a1d819c814b00648d940a38cc203f204dc15f01d9025630282e6808307fc020401b8676006a044c237037d01560128054810b009467d4083890a0a42037c6a3056d01060f7821a802b06f42b1840c801b02e443c8219038204f400640118e5653f2007c00700a60044003805300320a9402f814f001e0ddc33a813f00de05bc0ba807329fe0cc2008c00700320a9402f817902a2053c00380d10022006415281eb0c6208241a2811d0c120c6c02081530d4900463ef8011000e053c1bb82f105e6096c25e805301320732008c0070032053c012812d06ee0d04053825d04b602dc3ef82f1055a)) (q (ReplayFast.packedGroup 5 0x3df480890490062184402482dd022a0fe411881ab035e12643828aef24de2baa004c025083240943dd906080030014006805100161144225845502f2001c3398003001200940008ee7036200c408a4009a47e09cc33980030062004c0048015036203d200acf0b1e0e3b2c76c80250f75002e01c80068013000c3398273247e00c400984f50c22002c0d892a900122022005c41909ea48fc7638025022a06cc01e833d065e002c26a8edc8027009408a88bd036a024400d832f00263d4c7bf8f3d007603041a882528027183c27992a908321ffc7a780571e6d003600180070032004c155800d05d200942288031022a00540d881b50bf20cec00f4015871610ac4994013800e00640018cc4801f0104001c00f29fe01b400794ff000600141be93a500c2001c0bc945926ba34342958013004200340288249115a00549b381db004e00740b88451089a16f40348120804f003c9ae8013000653fc9d2945900c20014010801503b64d9c0288d0d0a5605e4013845102e1009e0028003001e008402893a5000e53fc030936704920df410081fb01ca08fc062935d0026516400a81db115a0034686852b0a3205e406a83f50cf211643a785930d32001433e8025007e0214425805f042a342a010c00f000e4e941644013801e4d740018d0d0a5618cc64f400f8006003c003848f002618dc9ef92d5000a0df41038bf10a8e038c97a802100b5004e24780070032004c1524021833607ea009c6610006003c0038019000a01841be80472986466c157817b02e601cc009852b024615ac27d8003001a010a009c013001e4bec0238003000e0064002806102e619841be817b00e6008415f81cf055e466ca61818102f2146c06e8ba301de0934227865b019201741728025010a122c4254013801e011c0018007000a01840b9866106fa05ec03981cf02f2035c23a81250252198400c919b066e2edc0c0832f064200340e880c905ca012c0168c9f01c1003e00780190552003c00992d500d618dc00c8661000a0df4013848f055e09241698305040e0c945f8806725e9009e009800f00064b5429881e50c6e006424782d3055e05b45f88547065e4bd403284b90d29004e029800f801e4b14036400f800602f419592fb0a6610148ae8365091e4bd419382d28007001c00192d50051000e00180d5008a00141be802f22fe527c8c640038006003c31b92d529fe2fc42a380e3091e2e8c97a809d091e01145db82af23a200141be82d3294213241cf81652395003e0019355008a001415282a9008e029c0068d05005215dc0b1800f14ca517c08380bf039a033c11284050026114401280630255) (q (ReplayFast.packedGroup 3 0xc499c81150b0206d493083c50b29000600680010ce6001c152845102f2002c12e80250011002e33a866d0ce6000c002837d09320b4c0ee856f01f5002600284510896001c22a81790016002413986730006126401881150b46004c4fd84191d7206c47944013822a168c4fd803280130c0c339800304e614f40188115001210647908f9d1ff241840b48619048a0e5409787a70046202c1fd8c6c8013000c33980f70cea19b48868fe11e0a3df48248611095205a41ca87a727e2135c3dc910f0412061c366830102190006002800d08a2112c003827308aa05e4339800300a248fc00580010a7a0094004910d1e0a) (ReplayFast.packedGroup 1 0x2e0004241800300550006000848f001d00060018041000211440018673000e009433a866d000a0df4225849908aa4d9c07880750022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33291 : (runProg 6 (evenMask 217) (s33291,get4 s33291 0) p33291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h34 h36 h76 h88 h90 h92 h100 h102 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u98 := (R u34 Z1712 34)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R u120 (R u118 (R u102 Z2782 102) 118) 120)
  have u114 := (R u120 (R u118 (R u102 Z2791 102) 118) 120)
  have u126 := (R u120 (R u118 (R u102 Z2793 102) 118) 120)
  have u86 := (R u120 (R u118 (R u102 Z2795 102) 118) 120)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s33291 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,Z7331,(R u1 Z4 1)⟩,⟨(R u79 Z752 79),Z4807,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1783,Z5995,Z1783,Z1783⟩,⟨(R u113 Z2531 113),Z6688,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3859,Z7617,(R u76 Z184 76)⟩,⟨(R u24 Z977 24),Z5167,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2029,Z6134,Z2029,Z2029⟩,⟨(R u49 Z2932 49),Z6849,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z401,Z4232,Z7782,Z401⟩,⟨(R u24 Z1190 24),(R Z5361 u86 86),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2168,Z6279,Z2168,Z2168⟩,⟨(R u63 Z3127 63),Z7002,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4548,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1454,(R Z5704 u126 126),Z1454,Z1454⟩,⟨Z2328,Z6572,Z2328,Z2328⟩,⟨Z3375,Z7144,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3682,Z7389,(R u65 Z28 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4857,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u36 (R u34 Z1829 34) 36),Z6026,(R u36 (R u34 Z1829 34) 36),(R u36 (R u34 Z1829 34) 36)⟩,⟨(R u49 Z2606 49),Z6724,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨Z247,Z3883,(R Z7654 u92 92),Z247⟩,⟨Z1012,(R Z5196 u86 86),Z1012,Z1012⟩,⟨Z2083,Z6158,Z2083,Z2083⟩,⟨(R Z2990 u26 26),Z6882,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4288 u86 86),Z7809,(R u65 Z446 65)⟩,⟨(R u90 Z1267 90),(R Z5399 u86 86),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2204,Z6346,Z2204,Z2204⟩,⟨(R u63 Z3233 63),Z7031,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4660,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1497,Z5819,Z1497,Z1497⟩,⟨Z2360,Z6600,Z2360,Z2360⟩,⟨Z3463,Z7171,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3726,Z7441,(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z886 u26 26),Z4899,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u102 Z1899 102),Z6059,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2669 u56 56),Z6757,(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R u102 Z291 102),Z4024,(R Z7678 u92 92),(R u102 Z291 102)⟩,⟨(R (R Z1074 u86 86) u117 117),(R Z5221 u126 126),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨Z2116,Z6202,Z2116,Z2116⟩,⟨(R u127 Z3056 127),Z6913,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z489 76),Z4340,Z7837,(R u76 Z489 76)⟩,⟨(R u90 Z1334 90),Z5458,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2241,Z6446,Z2241,Z2241⟩,⟨(R u127 Z3256 127),(R Z7070 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z702,(R Z4732 u126 126),Z702,Z702⟩,⟨(R u90 Z1532 90),Z5845,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6633,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3525,Z7226,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z7483,(R u65 Z118 65)⟩,⟨Z952,(R (R Z5087 u86 86) u126 126),Z952,Z952⟩,⟨Z1989,Z6092,Z1989,Z1989⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6817,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4168,Z7720,(R u79 Z344 79)⟩,⟨(R u24 Z1136 24),(R Z5315 u86 86),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2142,Z6232,Z2142,Z2142⟩,⟨Z3096,Z6968,Z3096,Z3096⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4464,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1388 u92 92),Z5636,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u76 Z2275 76),(R Z6492 u92 92),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3297 127),(R Z7113 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4784 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1629,Z5955,Z1629,Z1629⟩,⟨Z2493,Z6658,Z2493,Z2493⟩,⟨Z3582,Z7261,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3641,(R Z7340 u92 92),(R u1 Z9 1)⟩,⟨(R u79 Z757 79),(R Z4812 u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1810,Z6002,Z1810,Z1810⟩,⟨(R u113 Z2538 113),Z6697,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3864,Z7623,(R u1 Z201 1)⟩,⟨(R u24 Z982 24),Z5173,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2039,Z6140,Z2039,Z2039⟩,⟨(R u113 Z2947 113),Z6853,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4252 u126 126),Z7788,(R Z405 u88 88)⟩,⟨(R u24 Z1199 24),(R Z5367 u86 86),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2175,Z6284,Z2175,Z2175⟩,⟨(R u127 Z3162 127),Z7008,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,Z4628,Z618,Z618⟩,⟨Z1469,(R Z5731 u126 126),Z1469,Z1469⟩,⟨Z2342,Z6578,Z2342,Z2342⟩,⟨Z3395,Z7152,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3697,Z7417,(R u65 Z32 65)⟩,⟨(R u79 Z793 79),Z4878,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u36 (R u34 Z1833 34) 36),Z6031,(R u36 (R u34 Z1833 34) 36),(R u36 (R u34 Z1833 34) 36)⟩,⟨(R u113 Z2622 113),(R Z6736 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z261,Z3946,(R Z7659 u92 92),Z261⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5202 u86 86),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2090,Z6167,Z2090,Z2090⟩,⟨(R u90 Z3001 90),Z6892,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4297 u86 86),Z7816,(R u65 Z452 65)⟩,⟨Z1277,(R Z5406 u86 86),Z1277,Z1277⟩,⟨Z2214,Z6416,Z2214,Z2214⟩,⟨(R u63 Z3239 63),Z7044,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z680,Z4678,Z680,Z680⟩,⟨Z1503,Z5826,Z1503,Z1503⟩,⟨(R Z2369 u38 38),Z6610,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3489,Z7185,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3739,Z7457,(R u65 Z66 65)⟩,⟨(R u90 Z904 90),Z5062,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R Z1923 u117 117),Z6070,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 Z2691 120),(R Z6767 u92 92),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨(R u15 Z308 15),Z4036,(R Z7684 u92 92),(R u15 Z308 15)⟩,⟨(R u24 Z1079 24),Z5251,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2125,Z6207,Z2125,Z2125⟩,⟨(R u127 Z3063 127),Z6927,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4352,Z7845,(R u90 (R u76 Z497 76) 90)⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z5463 u126 126),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨(R u36 Z2247 36),(R Z6458 u92 92),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3260 127),Z7079,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z714,Z4761,Z714,Z714⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5852 u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6637,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3546,(R Z7232 u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,(R Z7572 u92 92),(R u65 Z129 65)⟩,⟨Z964,Z5127,Z964,Z964⟩,⟨Z2001,Z6103,Z2001,Z2001⟩,⟨(R u127 Z2852 127),(R Z6823 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u24 Z356 24),Z4184,Z7726,(R u24 Z356 24)⟩,⟨Z1168,(R Z5321 u86 86),Z1168,Z1168⟩,⟨Z2146,Z6250,Z2146,Z2146⟩,⟨Z3108,(R Z6975 u92 92),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z555 79),Z4488,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1393,Z5643,Z1393,Z1393⟩,⟨(R u76 Z2287 76),Z6506,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3317,Z7119,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z735 15),(R Z4791 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5960,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2503,Z6663,Z2503,Z2503⟩,⟨Z3591,Z7273,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,Z7366,(R u65 Z20 65)⟩,⟨(R u15 Z762 15),Z4834,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1815 u100 100),Z6007,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 (R u34 Z2544 34) 49),Z6706,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3874,Z7631,(R u65 Z226 65)⟩,⟨Z986,Z5178,Z986,Z986⟩,⟨(R u102 Z2060 102),Z6146,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2956 113),Z6865,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4264 u86 86),Z7795,(R u1 Z415 1)⟩,⟨Z1235,(R (R Z5372 u86 86) u126 126),Z1235,Z1235⟩,⟨(R Z2184 u98 98),Z6306,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3196,Z7018,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z634 15),Z4642,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1481,Z5738,Z1481,Z1481⟩,⟨Z2347,Z6584,Z2347,Z2347⟩,⟨Z3418,Z7157,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3704,(R Z7423 u92 92),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4884,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,Z6038,Z1871,Z1871⟩,⟨(R u113 Z2633 113),Z6742,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z272 u38 38),(R Z3988 u86 86),(R Z7668 u92 92),(R Z272 u38 38)⟩,⟨Z1027,(R (R Z5207 u86 86) u126 126),Z1027,Z1027⟩,⟨(R Z2105 u33 33),Z6182,(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u63 Z3019 63),Z6900,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4308 u86 86),Z7823,(R (R Z480 u12 12) u26 26)⟩,⟨(R u90 Z1320 90),(R Z5413 u86 86),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2223,Z6428,Z2223,Z2223⟩,⟨(R u127 Z3248 127),Z7050,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z689,Z4694,Z689,Z689⟩,⟨Z1510,(R Z5831 u126 126),Z1510,Z1510⟩,⟨(R u102 Z2379 102),Z6618,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3496,Z7195,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3745,Z7470,Z88⟩,⟨Z938,(R Z5076 u86 86),Z938,Z938⟩,⟨(R u118 (R u102 Z1964 102) 118),Z6079,(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨(R u49 Z2718 49),Z6784,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4128 u86 86),Z7702,(R u15 Z320 15)⟩,⟨(R u24 Z1087 24),Z5264,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2133,Z6214,Z2133,Z2133⟩,⟨Z3082,Z6935,Z3082,Z3082⟩⟩,⟨⟨(R u90 (R u76 Z501 76) 90),(R Z4366 u126 126),(R u90 (R u76 Z501 76) 90),(R u90 (R u76 Z501 76) 90)⟩,⟨Z1343,Z5587,Z1343,Z1343⟩,⟨Z2254,(R Z6470 u92 92),Z2254,Z2254⟩,⟨(R u63 Z3265 63),Z7101,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z718,(R Z4768 u86 86),Z718,Z718⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5858,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2454,Z6642,Z2454,Z2454⟩,⟨Z3557,Z7240,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3823,Z7583,(R u36 Z160 36)⟩,⟨Z969,(R Z5137 u126 126),Z969,Z969⟩,⟨Z2010,Z6108,Z2010,Z2010⟩,⟨(R u120 (R u118 Z2896 118) 120),Z6830,(R u120 (R u118 Z2896 118) 120),(R u120 (R u118 Z2896 118) 120)⟩⟩,⟨⟨(R u24 Z372 24),Z4194,Z7769,(R u24 Z372 24)⟩,⟨(R Z1179 u88 88),(R Z5341 u86 86),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u34 Z2151 34),Z6264,(R u34 Z2151 34),(R u34 Z2151 34)⟩,⟨Z3118,Z6983,Z3118,Z3118⟩⟩,⟨⟨(R u76 Z595 76),Z4508,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1412,Z5659,Z1412,Z1412⟩,⟨Z2301,Z6512,Z2301,Z2301⟩,⟨Z3324,Z7124,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z744 79),(R Z4795 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 (R u34 Z1727 34) 36),Z5966,(R u36 (R u34 Z1727 34) 36),(R u36 (R u34 Z1727 34) 36)⟩,⟨(R u49 Z2510 49),Z6674,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3613,Z7282,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3666,Z7382,(R u65 Z24 65)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4852,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u36 (R u34 Z1821 34) 36),Z6016,(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z6716,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3879,(R Z7640 u92 92),(R u65 Z237 65)⟩,⟨Z990,(R Z5186 u126 126),Z990,Z990⟩,⟨(R u120 (R u102 Z2070 102) 120),Z6151,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨Z2966,Z6874,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z434 65),(R Z4272 u86 86),Z7803,(R u65 Z434 65)⟩,⟨(R Z1260 u26 26),(R Z5395 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2189,Z6330,Z2189,Z2189⟩,⟨(R Z3201 u54 54),Z7026,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z648 79),Z4654,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1493,(R Z5749 u126 126),Z1493,Z1493⟩,⟨Z2352,Z6590,Z2352,Z2352⟩,⟨Z3455,Z7163,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,Z7435,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4890,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1893 u33 33) u38 38),Z6050,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2645,Z6749,Z2645,Z2645⟩⟩,⟨⟨(R u102 Z282 102),Z4004,(R Z7673 u92 92),(R u102 Z282 102)⟩,⟨Z1048,Z5215,Z1048,Z1048⟩,⟨Z2110,Z6190,Z2110,Z2110⟩,⟨(R u127 Z3045 127),Z6908,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4324,Z7831,(R Z484 u26 26)⟩,⟨(R u90 Z1324 90),Z5436,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2236,Z6436,Z2236,Z2236⟩,⟨(R u127 Z3252 127),Z7062,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z694,Z4714,Z694,Z694⟩,⟨Z1520,Z5838,Z1520,Z1520⟩,⟨(R u102 Z2389 102),Z6628,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3517,Z7199,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,Z7478,(R u1 Z104 1)⟩,⟨Z948,(R Z5082 u86 86),Z948,Z948⟩,⟨(R u102 (R Z1972 u98 98) 102),Z6087,(R u102 (R Z1972 u98 98) 102),(R u102 (R Z1972 u98 98) 102)⟩,⟨(R u63 Z2820 63),Z6811,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4144,Z7713,(R u79 Z335 79)⟩,⟨(R Z1101 u54 54),Z5288,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u34 Z2138 34),Z6222,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z3091,Z6943,Z3091,Z3091⟩⟩,⟨⟨Z512,Z4444,Z512,Z512⟩,⟨Z1363,Z5626,Z1363,Z1363⟩,⟨Z2269,(R Z6482 u92 92),Z2269,Z2269⟩,⟨(R u63 Z3271 63),(R Z7109 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z722,Z4779,Z722,Z722⟩,⟨Z1606,Z5903,Z1606,Z1606⟩,⟨Z2477,Z6651,Z2477,Z2477⟩,⟨Z3572,Z7244,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3848,Z7604,(R u76 Z175 76)⟩,⟨Z973,Z5144,Z973,Z973⟩,⟨Z2024,(R Z6121 u92 92),Z2024,Z2024⟩,⟨(R u120 (R Z2910 u88 88) 120),Z6834,(R u120 (R Z2910 u88 88) 120),(R u120 (R Z2910 u88 88) 120)⟩⟩,⟨⟨Z390,Z4210,Z7777,Z390⟩,⟨(R u24 Z1184 24),(R Z5350 u86 86),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u34 Z2156 34),Z6270,(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R Z3122 u92 92),Z6987,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u76 Z606 76),Z4532,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5683,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2318,Z6522,Z2318,Z2318⟩,⟨Z3352,Z7139,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z748 79),Z4801,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1771 36),(R Z5984 u92 92),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2518 49),Z6680,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3618,Z7287,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R Z7334 u92 92),(R u1 Z5 1)⟩,⟨(R u79 Z753 79),Z4808,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1791 u33 33),Z5996,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u113 Z2532 113),Z6690,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3860,Z7618,(R Z190 u100 100)⟩,⟨Z978,Z5168,Z978,Z978⟩,⟨Z2030,Z6135,Z2030,Z2030⟩,⟨(R u113 Z2940 113),Z6850,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4236,Z7783,(R Z402 u88 88)⟩,⟨(R u24 Z1193 24),(R (R Z5362 u86 86) u126 126),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2169,Z6280,Z2169,Z2169⟩,⟨(R u63 Z3128 63),Z7004,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),(R Z4550 u126 126),(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨Z1456,(R Z5707 u126 126),Z1456,Z1456⟩,⟨Z2338,Z6574,Z2338,Z2338⟩,⟨Z3378,Z7146,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3683,Z7391,(R u65 Z29 65)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z4858 u126 126),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u36 (R u34 Z1830 34) 36),Z6027,(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,⟨(R u49 Z2608 49),Z6726,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨Z249,Z3884,(R Z7655 u92 92),Z249⟩,⟨(R (R Z1017 u88 88) u92 92),(R Z5197 u86 86),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2084,Z6159,Z2084,Z2084⟩,⟨(R Z2991 u26 26),Z6884,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4290 u86 86),Z7811,(R u65 Z447 65)⟩,⟨(R u90 Z1268 90),(R Z5401 u86 86),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2210,(R Z6402 u92 92),Z2210,Z2210⟩,⟨(R u63 Z3234 63),Z7035,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4668,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1499,Z5821,Z1499,Z1499⟩,⟨Z2361,Z6603,Z2361,Z2361⟩,⟨Z3465,(R Z7176 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3729,Z7443,(R u65 Z62 65)⟩,⟨Z887,(R Z4903 u126 126),Z887,Z887⟩,⟨(R u102 Z1901 102),Z6066,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u120 Z2678 120),Z6758,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R Z294 u86 86),Z4028,(R Z7679 u92 92),(R Z294 u86 86)⟩,⟨(R Z1075 u117 117),Z5236,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2119,Z6203,Z2119,Z2119⟩,⟨(R u127 Z3057 127),Z6914,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4344,Z7839,(R u90 Z491 90)⟩,⟨(R (R u90 Z1335 90) u92 92),Z5459,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2242,Z6448,Z2242,Z2242⟩,⟨(R u127 Z3257 127),Z7071,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z705,(R Z4752 u86 86),Z705,Z705⟩,⟨(R u90 Z1538 90),(R Z5846 u126 126),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6634,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3528,(R Z7227 u92 92),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,Z7485,(R u65 Z126 65)⟩,⟨Z960,Z5091,Z960,Z960⟩,⟨Z1990,Z6098,Z1990,Z1990⟩,⟨(R u127 (R u120 Z2841 120) 127),(R Z6818 u92 92),(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4169,Z7722,(R u79 Z346 79)⟩,⟨Z1142,(R Z5316 u86 86),Z1142,Z1142⟩,⟨Z2143,Z6234,Z2143,Z2143⟩,⟨Z3097,Z6970,Z3097,Z3097⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4468 u126 126),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1389 u92 92),(R Z5637 u126 126),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u76 Z2278 76),Z6500,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 (R u120 Z3298 120) 127),(R Z7114 u92 92),(R u127 (R u120 Z3298 120) 127),(R u127 (R u120 Z3298 120) 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4786 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1653 u88 88) u92 92),Z5956,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2498,Z6659,Z2498,Z2498⟩,⟨Z3585,Z7262,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,Z7344,(R u1 Z12 1)⟩,⟨Z758,Z4827,Z758,Z758⟩,⟨(R Z1812 u100 100),Z6003,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2539 113),Z6698,(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3866,Z7624,(R u1 Z213 1)⟩,⟨(R u24 Z983 24),Z5174,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R u36 Z2048 36),Z6142,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u113 Z2952 113),Z6855,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z406,(R Z4254 u86 86),Z7790,Z406⟩,⟨(R (R u24 Z1204 24) u56 56),(R Z5368 u86 86),(R (R u24 Z1204 24) u56 56),(R (R u24 Z1204 24) u56 56)⟩,⟨Z2178,Z6290,Z2178,Z2178⟩,⟨(R u127 Z3163 127),Z7013,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4632,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1470,Z5733,Z1470,Z1470⟩,⟨Z2343,Z6580,Z2343,Z2343⟩,⟨Z3412,Z7153,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3699,Z7418,(R u65 Z34 65)⟩,⟨(R u79 Z794 79),Z4879,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u36 (R u34 Z1834 34) 36),Z6032,(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,⟨(R u113 Z2623 113),Z6737,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3980,(R Z7662 u92 92),(R Z269 u38 38)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z5203 u86 86),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2095,Z6168,Z2095,Z2095⟩,⟨(R u90 Z3007 90),Z6894,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z455,(R Z4298 u86 86),Z7818,Z455⟩,⟨Z1280,(R (R Z5407 u86 86) u126 126),Z1280,Z1280⟩,⟨Z2217,Z6420,Z2217,Z2217⟩,⟨(R u63 Z3241 63),Z7046,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z682,Z4680,Z682,Z682⟩,⟨Z1504,(R Z5827 u126 126),Z1504,Z1504⟩,⟨(R Z2370 u38 38),Z6611,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3491,(R Z7190 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3741,Z7458,(R u65 Z67 65)⟩,⟨(R (R Z913 u86 86) u114 114),(R Z5072 u126 126),(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,⟨(R u118 (R u102 Z1953 102) 118),Z6071,(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R (R Z2697 u100 100) u114 114),Z6768,(R (R Z2697 u100 100) u114 114),(R (R Z2697 u100 100) u114 114)⟩⟩,⟨⟨(R u15 Z309 15),Z4044,Z7698,(R u15 Z309 15)⟩,⟨Z1081,Z5260,Z1081,Z1081⟩,⟨Z2128,Z6208,Z2128,Z2128⟩,⟨Z3068,Z6929,Z3068,Z3068⟩⟩,⟨⟨(R u76 Z498 76),Z4354,Z7847,(R u76 Z498 76)⟩,⟨(R u90 Z1339 90),Z5484,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2248,(R Z6460 u92 92),Z2248,Z2248⟩,⟨(R u127 Z3261 127),Z7081,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z715,Z4763,Z715,Z715⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5853,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6638,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3547,(R Z7233 u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R Z7573 u92 92),(R u65 Z130 65)⟩,⟨Z965,Z5130,Z965,Z965⟩,⟨Z2002,Z6104,Z2002,Z2002⟩,⟨(R u120 (R u118 Z2886 118) 120),(R Z6824 u92 92),(R u120 (R u118 Z2886 118) 120),(R u120 (R u118 Z2886 118) 120)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4188 u126 126),Z7727,(R u24 Z365 24)⟩,⟨Z1171,(R Z5323 u86 86),Z1171,Z1171⟩,⟨(R u34 Z2147 34),Z6258,(R u34 Z2147 34),(R u34 Z2147 34)⟩,⟨Z3109,(R Z6977 u92 92),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z556 79),Z4492,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1399,Z5648,Z1399,Z1399⟩,⟨(R Z2289 u100 100),Z6507,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3318,Z7120,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z741 15),(R Z4792 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5962,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2504,Z6664,Z2504,Z2504⟩,⟨Z3595,Z7275,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,Z7378,(R u65 Z21 65)⟩,⟨(R u15 Z766 15),(R Z4837 u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1817,Z6008,Z1817,Z1817⟩,⟨(R u49 Z2545 49),Z6707,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3875,(R Z7636 u92 92),(R u65 Z227 65)⟩,⟨(R u24 Z987 24),Z5179,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u120 Z2064 120),Z6147,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u113 Z2958 113),Z6866,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4266 u86 86),Z7799,(R u1 Z423 1)⟩,⟨(R Z1256 u26 26),(R Z5390 u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2186 u98 98),Z6322,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z3198 u54 54),Z7019,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z645 79),Z4644,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1482,Z5739,Z1482,Z1482⟩,⟨Z2348,Z6586,Z2348,Z2348⟩,⟨Z3420,Z7158,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3706,(R Z7427 u92 92),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4885,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1885,Z6040,Z1885,Z1885⟩,⟨(R u113 Z2634 113),Z6745,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3990,(R Z7669 u92 92),(R Z273 u38 38)⟩,⟨Z1037,Z5210,Z1037,Z1037⟩,⟨(R Z2107 u33 33),Z6184,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u63 Z3024 63),Z6902,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4310 u86 86) u126 126),Z7824,(R Z481 u12 12)⟩,⟨(R u90 Z1321 90),(R (R Z5414 u86 86) u126 126),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2224,Z6430,Z2224,Z2224⟩,⟨(R u127 Z3249 127),Z7052,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z690,Z4696,Z690,Z690⟩,⟨Z1514,Z5833,Z1514,Z1514⟩,⟨Z2381,Z6619,Z2381,Z2381⟩,⟨Z3498,Z7196,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3746,Z7471,(R u1 Z91 1)⟩,⟨Z939,(R Z5077 u86 86),Z939,Z939⟩,⟨(R u102 Z1965 102),Z6082,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u49 Z2719 49),Z6786,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4130,Z7704,(R u79 Z328 79)⟩,⟨(R u24 Z1088 24),Z5266,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2134,Z6218,Z2134,Z2134⟩,⟨Z3085,Z6937,Z3085,Z3085⟩⟩,⟨⟨(R u90 Z502 90),(R Z4368 u126 126),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1349,Z5591,Z1349,Z1349⟩,⟨(R u36 Z2256 36),(R Z6474 u92 92),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3267 63),Z7104,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z719,Z4769,Z719,Z719⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5859 u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2465,Z6643,Z2465,Z2465⟩,⟨Z3559,Z7241,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3830,Z7585,(R Z162 u12 12)⟩,⟨Z970,Z5140,Z970,Z970⟩,⟨Z2015,Z6110,Z2015,Z2015⟩,⟨(R u120 (R u118 Z2897 118) 120),Z6831,(R u120 (R u118 Z2897 118) 120),(R u120 (R u118 Z2897 118) 120)⟩⟩,⟨⟨Z375,Z4196,Z7771,Z375⟩,⟨(R Z1180 u88 88),(R Z5344 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u34 Z2153 34),Z6266,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R Z3119 u92 92),Z6984,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4512 u126 126),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R (R Z1415 u12 12) u26 26),Z5661,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨Z2312,Z6514,Z2312,Z2312⟩,⟨Z3326,Z7125,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z745 79),(R Z4797 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z5968,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u49 Z2511 49),Z6675,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3614,Z7283,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,Z7383,(R u65 Z25 65)⟩,⟨(R u79 Z786 79),Z4853,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 (R u34 Z1822 34) 36),Z6018,(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,⟨Z2594,(R Z6719 u92 92),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z238 65),Z3880,(R Z7642 u92 92),(R u65 Z238 65)⟩,⟨Z999,(R Z5189 u126 126),Z999,Z999⟩,⟨(R u102 Z2071 102),Z6154,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2976,Z6875,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z437 65),(R Z4282 u86 86),Z7804,(R u65 Z437 65)⟩,⟨(R u90 Z1262 90),(R (R Z5396 u86 86) u126 126),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2191,Z6334,Z2191,Z2191⟩,⟨(R Z3202 u54 54),Z7027,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z656 79),Z4656,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1494,(R Z5752 u126 126),Z1494,Z1494⟩,⟨Z2354,Z6591,Z2354,Z2354⟩,⟨Z3456,Z7166,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3721,Z7437,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4894,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6051,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2647,(R Z6752 u92 92),Z2647,Z2647⟩⟩,⟨⟨Z284,Z4006,(R Z7674 u92 92),Z284⟩,⟨Z1063,Z5216,Z1063,Z1063⟩,⟨Z2112,Z6191,Z2112,Z2112⟩,⟨(R u127 Z3049 127),Z6910,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z4325,Z7833,(R (R Z485 u12 12) u26 26)⟩,⟨(R u90 Z1331 90),Z5443,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2237,Z6438,Z2237,Z2237⟩,⟨(R u127 Z3253 127),Z7063,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z695,Z4716,Z695,Z695⟩,⟨(R Z1521 u26 26),Z5839,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u102 Z2392 102),Z6630,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3519,Z7201,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,Z7479,(R u65 Z115 65)⟩,⟨Z949,(R Z5083 u86 86),Z949,Z949⟩,⟨Z1977,Z6088,Z1977,Z1977⟩,⟨(R u63 Z2823 63),Z6812,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4148,Z7714,(R u79 Z340 79)⟩,⟨Z1129,Z5299,Z1129,Z1129⟩,⟨Z2139,Z6223,Z2139,Z2139⟩,⟨Z3092,Z6960,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z531 15),Z4448,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1364,Z5628,Z1364,Z1364⟩,⟨Z2271,(R Z6483 u92 92),Z2271,Z2271⟩,⟨(R u63 Z3274 63),(R Z7110 u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z723,Z4780,Z723,Z723⟩,⟨(R u24 Z1617 24),(R Z5907 u92 92),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2478,Z6652,Z2478,Z2478⟩,⟨Z3575,Z7245,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3849,Z7611,(R u76 Z178 76)⟩,⟨Z974,Z5146,Z974,Z974⟩,⟨Z2025,(R Z6122 u92 92),Z2025,Z2025⟩,⟨Z2912,Z6835,Z2912,Z2912⟩⟩,⟨⟨Z392,Z4212,Z7778,Z392⟩,⟨(R u24 Z1185 24),(R Z5352 u86 86),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2163,Z6274,Z2163,Z2163⟩,⟨(R Z3123 u92 92),Z6988,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u76 Z609 76),Z4536,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1447,Z5689,Z1447,Z1447⟩,⟨Z2319,Z6530,Z2319,Z2319⟩,⟨Z3357,Z7140,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z749 79),Z4802,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1772 36),Z5986,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2520 49),Z6685,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3619,Z7291,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3637,(R Z7336 u92 92),(R u1 Z6 1)⟩,⟨(R u79 Z754 79),Z4809,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1808,Z5999,Z1808,Z1808⟩,⟨(R u113 Z2533 113),Z6691,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨Z194,Z3861,Z7620,Z194⟩,⟨Z979,Z5170,Z979,Z979⟩,⟨(R u36 Z2035 36),Z6136,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u113 Z2943 113),Z6851,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z403 u88 88),Z4240,Z7786,(R Z403 u88 88)⟩,⟨(R u24 Z1194 24),(R Z5365 u86 86),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2172,Z6282,Z2172,Z2172⟩,⟨(R u63 Z3136 63),Z7005,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R Z4552 u126 126),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨Z1464,Z5726,Z1464,Z1464⟩,⟨Z2339,Z6575,Z2339,Z2339⟩,⟨Z3380,Z7147,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,Z7392,(R u65 Z30 65)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4876,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u36 (R u34 Z1831 34) 36),Z6028,(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,⟨(R u49 Z2610 49),Z6727,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z250,Z3885,(R Z7656 u92 92),Z250⟩,⟨(R (R Z1018 u88 88) u92 92),(R Z5200 u86 86),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2087,Z6160,Z2087,Z2087⟩,⟨Z2994,(R Z6889 u92 92),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z449 65),(R Z4292 u86 86),Z7812,(R u65 Z449 65)⟩,⟨(R u90 Z1271 90),(R (R Z5402 u86 86) u126 126),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2211,Z6406,Z2211,Z2211⟩,⟨(R u63 Z3235 63),(R Z7041 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z669,(R Z4672 u126 126),Z669,Z669⟩,⟨Z1500,Z5823,Z1500,Z1500⟩,⟨Z2364,Z6607,Z2364,Z2364⟩,⟨Z3467,Z7181,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,Z7454,(R u65 Z63 65)⟩,⟨(R Z888 u26 26),(R Z5057 u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1906 102),Z6067,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u120 Z2680 120),Z6759,(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨Z300,Z4032,(R Z7681 u92 92),Z300⟩,⟨(R u24 Z1077 24),Z5240,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2121,Z6204,Z2121,Z2121⟩,⟨(R u127 Z3061 127),Z6921,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z492,Z4348,Z7841,Z492⟩,⟨(R (R u90 Z1336 90) u92 92),Z5460,(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2243,(R Z6450 u92 92),Z2243,Z2243⟩,⟨(R u127 Z3258 127),Z7073,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z708,Z4753,Z708,Z708⟩,⟨(R (R Z1550 u86 86) u126 126),Z5848,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6635,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3536,(R Z7229 u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,Z7487,(R u65 Z127 65)⟩,⟨Z961,Z5120,Z961,Z961⟩,⟨Z1993,Z6099,Z1993,Z1993⟩,⟨(R u127 Z2849 127),(R Z6820 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z349,Z4172,Z7723,Z349⟩,⟨Z1155,(R Z5319 u86 86),Z1155,Z1155⟩,⟨(R u34 Z2144 34),Z6242,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z3099,(R Z6971 u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z550 79),Z4472,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1390 u92 92),Z5638,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u76 Z2281 76),Z6503,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u127 (R u120 Z3299 120) 127),(R Z7115 u92 92),(R u127 (R u120 Z3299 120) 127),(R u127 (R u120 Z3299 120) 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4787 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1656 u88 88),Z5958,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2501,Z6660,Z2501,Z2501⟩,⟨Z3587,Z7264,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3644,Z7348,(R (R u1 Z18 1) u33 33)⟩,⟨(R u15 Z760 15),Z4831,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1813 u100 100),Z6004,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R u113 Z2540 113) u114 114) u117 117),Z6699,(R (R (R u113 Z2540 113) u114 114) u117 117),(R (R (R u113 Z2540 113) u114 114) u117 117)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,Z7626,(R u65 Z221 65)⟩,⟨Z984,Z5176,Z984,Z984⟩,⟨(R u102 Z2058 102),Z6143,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u113 Z2953 113),Z6863,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4256 u86 86),Z7791,(R u1 Z408 1)⟩,⟨(R (R u24 Z1205 24) u56 56),(R Z5369 u86 86),(R (R u24 Z1205 24) u56 56),(R (R u24 Z1205 24) u56 56)⟩,⟨Z2181,Z6298,Z2181,Z2181⟩,⟨(R u127 Z3166 127),Z7016,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4634,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1471,Z5734,Z1471,Z1471⟩,⟨Z2344,Z6582,Z2344,Z2344⟩,⟨Z3415,Z7154,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z35,Z3701,Z7420,Z35⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4882 u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1835 36),Z6034,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2624 113),Z6739,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3984,(R Z7664 u92 92),(R Z270 u38 38)⟩,⟨Z1023,(R Z5204 u86 86),Z1023,Z1023⟩,⟨Z2096,Z6170,Z2096,Z2096⟩,⟨(R (R Z3012 u114 114) u126 126),Z6896,(R (R Z3012 u114 114) u126 126),(R (R Z3012 u114 114) u126 126)⟩⟩,⟨⟨Z459,(R Z4300 u86 86),Z7819,Z459⟩,⟨Z1287,(R Z5408 u86 86),Z1287,Z1287⟩,⟨Z2218,Z6423,Z2218,Z2218⟩,⟨(R u63 Z3242 63),Z7047,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z686,Z4688,Z686,Z686⟩,⟨Z1508,Z5828,Z1508,Z1508⟩,⟨(R u102 Z2376 102),Z6615,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3493,Z7191,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3742,Z7460,(R u65 Z69 65)⟩,⟨Z917,(R Z5073 u86 86),Z917,Z917⟩,⟨(R u118 (R u102 Z1958 102) 118),Z6075,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨(R u49 Z2712 49),Z6776,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4048 u126 126),Z7700,(R u15 Z315 15)⟩,⟨Z1082,Z5261,Z1082,Z1082⟩,⟨Z2130,Z6210,Z2130,Z2130⟩,⟨Z3071,Z6931,Z3071,Z3071⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4356,Z7850,(R u90 (R u76 Z499 76) 90)⟩,⟨(R (R u90 Z1340 90) u92 92),Z5495,(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R u36 Z2250 36),(R Z6467 u92 92),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3263 127),(R Z7095 u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z716,Z4764,Z716,Z716⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5855,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6639,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3553,(R Z7235 u92 92),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z139,Z3794,(R Z7577 u92 92),Z139⟩,⟨Z966,Z5134,Z966,Z966⟩,⟨Z2004,Z6106,Z2004,Z2004⟩,⟨(R u120 (R u118 Z2888 118) 120),(R Z6826 u92 92),(R u120 (R u118 Z2888 118) 120),(R u120 (R u118 Z2888 118) 120)⟩⟩,⟨⟨(R u24 Z367 24),(R Z4190 u86 86),Z7729,(R u24 Z367 24)⟩,⟨(R Z1176 u88 88),(R Z5325 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2149,Z6260,Z2149,Z2149⟩,⟨Z3111,(R Z6978 u92 92),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z557 79),Z4496,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1401,Z5655,Z1401,Z1401⟩,⟨Z2295,Z6508,Z2295,Z2295⟩,⟨Z3320,Z7121,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z742 79),(R Z4793 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5963,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2505,Z6670,Z2505,Z2505⟩,⟨Z3596,Z7278,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,Z7379,(R u65 Z22 65)⟩,⟨(R u15 Z767 15),Z4838,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 (R u34 Z1819 34) 36),Z6011,(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z6708,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3876,(R Z7638 u92 92),(R u65 Z232 65)⟩,⟨(R u24 Z988 24),(R Z5182 u126 126),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2065,Z6148,Z2065,Z2065⟩,⟨Z2961,Z6868,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z424 1),(R Z4268 u86 86),Z7800,(R u1 Z424 1)⟩,⟨(R Z1257 u26 26),(R Z5392 u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2187 u98 98),Z6323,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z3199 u54 54),Z7021,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4648 u126 126),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1490,(R Z5742 u126 126),Z1490,Z1490⟩,⟨Z2349,Z6587,Z2349,Z2349⟩,⟨Z3451,Z7159,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3716,(R Z7429 u92 92),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4887,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1891,Z6042,Z1891,Z1891⟩,⟨(R u113 Z2635 113),Z6747,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z275,Z3992,(R Z7670 u92 92),Z275⟩,⟨Z1044,Z5211,Z1044,Z1044⟩,⟨(R Z2108 u33 33),(R Z6186 u92 92),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u63 Z3025 63),(R Z6905 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R (R Z4312 u86 86) u126 126),Z7826,(R (R Z482 u12 12) u26 26)⟩,⟨(R u90 Z1322 90),(R (R Z5417 u86 86) u126 126),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2229,Z6434,Z2229,Z2229⟩,⟨(R u127 Z3250 127),(R Z7056 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z691,Z4704,Z691,Z691⟩,⟨Z1515,(R Z5834 u126 126),Z1515,Z1515⟩,⟨(R u102 Z2383 102),Z6620,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3500,Z7197,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,Z7473,(R u1 Z92 1)⟩,⟨Z940,(R Z5080 u86 86),Z940,Z940⟩,⟨(R u118 (R u102 Z1966 102) 118),Z6083,(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,⟨(R Z2724 u54 54),Z6790,(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨(R u79 Z331 79),Z4132,Z7707,(R u79 Z331 79)⟩,⟨(R u24 Z1090 24),(R Z5267 u126 126),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2135,Z6219,Z2135,Z2135⟩,⟨Z3086,Z6939,Z3086,Z3086⟩⟩,⟨⟨Z503,Z4424,Z503,Z503⟩,⟨Z1351,Z5601,Z1351,Z1351⟩,⟨(R u36 Z2259 36),(R Z6476 u92 92),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u63 Z3268 63),Z7106,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z720,Z4773,Z720,Z720⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5864,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2475,Z6644,Z2475,Z2475⟩,⟨Z3560,Z7242,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3842,Z7587,(R u76 Z172 76)⟩,⟨(R u24 Z971 24),Z5141,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2016,Z6118,Z2016,Z2016⟩,⟨(R u120 (R u118 Z2899 118) 120),Z6832,(R u120 (R u118 Z2899 118) 120),(R u120 (R u118 Z2899 118) 120)⟩⟩,⟨⟨Z380,Z4204,Z7772,Z380⟩,⟨Z1181,(R Z5345 u86 86),Z1181,Z1181⟩,⟨(R u34 Z2154 34),Z6267,(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨(R Z3120 u92 92),Z6985,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u76 Z602 76),Z4524,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R Z1416 u26 26),(R Z5662 u126 126),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2313,Z6519,Z2313,Z2313⟩,⟨Z3328,Z7127,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4798 u86 86) u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1765,Z5980,Z1765,Z1765⟩,⟨(R u49 Z2514 49),Z6676,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3615,Z7284,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,Z7387,(R u65 Z26 65)⟩,⟨(R u79 Z787 79),Z4854,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1824 36),Z6019,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2597 49),Z6720,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R Z7652 u92 92),(R u65 Z239 65)⟩,⟨Z1000,(R Z5193 u86 86),Z1000,Z1000⟩,⟨(R u120 (R u102 Z2072 102) 120),Z6155,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨Z2977,Z6877,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z440 65),(R Z4284 u86 86),Z7807,(R u65 Z440 65)⟩,⟨(R u90 Z1264 90),(R Z5397 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2192,Z6338,Z2192,Z2192⟩,⟨(R Z3203 u54 54),Z7028,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z657 79),Z4657,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1495,Z5817,Z1495,Z1495⟩,⟨Z2355,Z6592,Z2355,Z2355⟩,⟨Z3458,Z7167,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,Z7439,(R u1 Z43 1)⟩,⟨Z864,Z4896,Z864,Z864⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6054 u92 92),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R u36 Z2661 36),Z6753,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u102 Z286 102),Z4008,(R Z7675 u92 92),(R u102 Z286 102)⟩,⟨(R (R Z1071 u86 86) u117 117),Z5218,(R (R Z1071 u86 86) u117 117),(R (R Z1071 u86 86) u117 117)⟩,⟨Z2113,Z6198,Z2113,Z2113⟩,⟨(R u127 Z3050 127),Z6911,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4326,Z7834,(R u76 Z486 76)⟩,⟨(R u90 Z1332 90),Z5456,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2238,Z6439,Z2238,Z2238⟩,⟨(R u127 Z3254 127),Z7065,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z696,(R Z4718 u126 126),Z696,Z696⟩,⟨(R u90 Z1527 90),Z5841,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2397 u126 126),Z6631,(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨Z3521,Z7221,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,Z7480,(R u65 Z116 65)⟩,⟨Z950,(R Z5084 u86 86),Z950,Z950⟩,⟨Z1978,Z6090,Z1978,Z1978⟩,⟨(R u63 Z2826 63),Z6813,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4160,Z7715,(R u79 Z341 79)⟩,⟨(R u24 Z1130 24),Z5303,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2140,Z6230,Z2140,Z2140⟩,⟨Z3094,Z6962,Z3094,Z3094⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4452,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1366,Z5633,Z1366,Z1366⟩,⟨(R u76 Z2272 76),(R Z6484 u92 92),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u127 (R u120 Z3295 120) 127),(R Z7111 u92 92),(R u127 (R u120 Z3295 120) 127),(R u127 (R u120 Z3295 120) 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4782,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u24 Z1623 24),Z5935,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2479,Z6654,Z2479,Z2479⟩,⟨Z3579,Z7258,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z179,Z3854,Z7613,Z179⟩,⟨(R u24 Z975 24),(R Z5147 u126 126),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2027,(R Z6124 u92 92),Z2027,Z2027⟩,⟨(R u49 Z2920 49),Z6836,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z397,Z4224,Z7779,Z397⟩,⟨(R u24 Z1187 24),(R Z5355 u86 86),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2165,Z6275,Z2165,Z2165⟩,⟨Z3124,Z6989,Z3124,Z3124⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4538,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨Z1452,Z5694,Z1452,Z1452⟩,⟨Z2326,Z6531,Z2326,Z2326⟩,⟨Z3372,Z7141,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z750 79),Z4805,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1773 36),Z5987,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u49 Z2522 49),Z6686,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3620,Z7302,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R Z7338 u92 92),(R u1 Z8 1)⟩,⟨(R u79 Z755 79),Z4811,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1809,Z6000,Z1809,Z1809⟩,⟨(R u113 Z2537 113),Z6692,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3863,Z7622,(R u1 Z200 1)⟩,⟨(R u24 Z981 24),Z5172,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R u36 Z2037 36),Z6139,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u113 Z2946 113),Z6852,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z404 u88 88),Z4248,Z7787,(R Z404 u88 88)⟩,⟨(R u24 Z1196 24),(R Z5366 u86 86),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2174,Z6283,Z2174,Z2174⟩,⟨(R u63 Z3140 63),Z7006,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z4624,(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨Z1465,Z5728,Z1465,Z1465⟩,⟨Z2340,Z6576,Z2340,Z2340⟩,⟨Z3393,Z7151,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3686,Z7414,(R u65 Z31 65)⟩,⟨(R u79 Z792 79),Z4877,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u36 (R u34 Z1832 34) 36),Z6030,(R u36 (R u34 Z1832 34) 36),(R u36 (R u34 Z1832 34) 36)⟩,⟨(R u113 Z2621 113),Z6728,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z258,Z3886,(R Z7657 u92 92),Z258⟩,⟨(R Z1020 u92 92),(R Z5201 u86 86),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2089,Z6166,Z2089,Z2089⟩,⟨(R u90 Z2995 90),Z6890,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4296 u86 86),Z7814,(R u65 Z450 65)⟩,⟨Z1274,(R Z5404 u86 86),Z1274,Z1274⟩,⟨Z2212,Z6408,Z2212,Z2212⟩,⟨(R u63 Z3238 63),Z7042,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z671,Z4676,Z671,Z671⟩,⟨Z1502,Z5824,Z1502,Z1502⟩,⟨Z2367,Z6608,Z2367,Z2367⟩,⟨Z3488,Z7183,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,Z7456,(R u65 Z64 65)⟩,⟨(R Z889 u26 26),Z5058,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1912,Z6068,Z1912,Z1912⟩,⟨Z2682,Z6761,Z2682,Z2682⟩⟩,⟨⟨(R u15 Z305 15),Z4034,(R Z7682 u92 92),(R u15 Z305 15)⟩,⟨(R u24 Z1078 24),Z5247,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2122,Z6206,Z2122,Z2122⟩,⟨(R u127 Z3062 127),Z6923,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4350,Z7843,(R u76 Z496 76)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5462,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u36 Z2244 36),(R Z6451 u92 92),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3259 127),Z7077,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z711,Z4757,Z711,Z711⟩,⟨Z1553,(R Z5849 u126 126),Z1553,Z1553⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6636,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3540,(R Z7231 u92 92),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,(R Z7571 u92 92),(R u65 Z128 65)⟩,⟨Z962,Z5123,Z962,Z962⟩,⟨Z1999,Z6102,Z1999,Z1999⟩,⟨(R u127 Z2850 127),(R Z6822 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z353,Z4176,Z7724,Z353⟩,⟨Z1167,(R Z5320 u86 86),Z1167,Z1167⟩,⟨(R u34 Z2145 34),(R Z6246 u92 92),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3105,(R Z6973 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z551 79),Z4484,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1392 u92 92),Z5639,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u76 Z2284 76),Z6504,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u127 Z3300 127),(R Z7117 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4788 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5959,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2502,Z6662,Z2502,Z2502⟩,⟨Z3589,Z7267,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,Z7350,(R u65 Z19 65)⟩,⟨(R u15 Z761 15),Z4833,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1814 u100 100),Z6006,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2543 49),Z6700,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3873,Z7629,(R u65 Z225 65)⟩,⟨Z985,(R Z5177 u126 126),Z985,Z985⟩,⟨(R u120 (R u102 Z2059 102) 120),Z6144,(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨(R u113 Z2955 113),Z6864,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4262 u86 86),Z7793,(R u1 Z414 1)⟩,⟨(R (R u24 Z1208 24) u56 56),(R Z5371 u86 86),(R (R u24 Z1208 24) u56 56),(R (R u24 Z1208 24) u56 56)⟩,⟨(R Z2183 u98 98),(R Z6302 u92 92),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R (R Z3175 u117 117) u126 126),Z7017,(R (R Z3175 u117 117) u126 126),(R (R Z3175 u117 117) u126 126)⟩⟩,⟨⟨(R u15 Z622 15),Z4636,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1478,(R Z5737 u126 126),Z1478,Z1478⟩,⟨Z2345,Z6583,Z2345,Z2345⟩,⟨Z3417,Z7155,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3703,Z7422,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4883,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1843 36),Z6035,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R u113 Z2632 113),Z6741,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z271 u38 38),(R Z3986 u86 86),(R Z7667 u92 92),(R Z271 u38 38)⟩,⟨Z1025,(R Z5206 u86 86),Z1025,Z1025⟩,⟨(R Z2104 u33 33),Z6174,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3018,Z6898,Z3018,Z3018⟩⟩,⟨⟨Z466,(R Z4306 u86 86),Z7822,Z466⟩,⟨(R u90 Z1319 90),(R (R Z5411 u86 86) u126 126),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2219,Z6424,Z2219,Z2219⟩,⟨(R u63 Z3247 63),Z7048,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z688,(R Z4692 u126 126),Z688,Z688⟩,⟨Z1509,Z5830,Z1509,Z1509⟩,⟨Z2378,Z6616,Z2378,Z2378⟩,⟨Z3495,Z7193,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3743,Z7469,(R Z87 u98 98)⟩,⟨Z922,(R Z5075 u86 86),Z922,Z922⟩,⟨(R u118 (R u102 Z1960 102) 118),Z6078,(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,⟨(R u49 Z2717 49),Z6782,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u15 Z318 15),Z4124,Z7701,(R u15 Z318 15)⟩,⟨Z1084,Z5263,Z1084,Z1084⟩,⟨Z2131,Z6212,Z2131,Z2131⟩,⟨Z3073,(R Z6934 u92 92),Z3073,Z3073⟩⟩,⟨⟨(R u76 Z500 76),Z4364,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1341,Z5499,Z1341,Z1341⟩,⟨(R u36 Z2253 36),(R Z6468 u92 92),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3264,Z7098,Z3264,Z3264⟩⟩,⟨⟨Z717,(R Z4767 u126 126),Z717,Z717⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5856 u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6640,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3555,Z7239,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z141,Z3808,Z7582,Z141⟩,⟨Z967,Z5136,Z967,Z967⟩,⟨Z2009,Z6107,Z2009,Z2009⟩,⟨(R u120 Z2891 120),(R Z6828 u92 92),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4192 u86 86),Z7731,(R u24 Z369 24)⟩,⟨(R Z1177 u88 88),(R (R Z5326 u86 86) u126 126),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u34 Z2150 34),Z6262,(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z3114,(R Z6979 u92 92),Z3114,Z3114⟩⟩,⟨⟨(R u76 Z593 76),Z4500,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1403,Z5656,Z1403,Z1403⟩,⟨Z2300,Z6510,Z2300,Z2300⟩,⟨Z3323,Z7123,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z743 79),(R Z4794 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 (R u34 Z1726 34) 36),Z5964,(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨(R u49 Z2509 49),Z6671,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3604,Z7280,Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,Z7380,(R u65 Z23 65)⟩,⟨(R u15 Z768 15),Z4851,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 (R u34 Z1820 34) 36),Z6015,(R u36 (R u34 Z1820 34) 36),(R u36 (R u34 Z1820 34) 36)⟩,⟨(R u49 Z2550 49),Z6714,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3878,(R Z7639 u92 92),(R u65 Z233 65)⟩,⟨(R u24 Z989 24),Z5183,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R u120 Z2066 120),Z6150,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨Z2965,Z6873,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z426 1),(R Z4270 u86 86),Z7802,(R u1 Z426 1)⟩,⟨(R Z1259 u26 26),(R Z5393 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2188 u98 98),Z6326,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3200,Z7022,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z647 79),Z4652,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1491,Z5743,Z1491,Z1491⟩,⟨Z2351,Z6588,Z2351,Z2351⟩,⟨Z3452,Z7162,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3718,(R Z7431 u92 92),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4888 u126 126),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1892 u33 33) u38 38),Z6043,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u113 Z2636 113),Z6748,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u102 Z277 102),Z4000,(R Z7672 u92 92),(R u102 Z277 102)⟩,⟨Z1046,Z5214,Z1046,Z1046⟩,⟨(R Z2109 u33 33),(R Z6188 u92 92),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u63 Z3037 63),Z6906,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z4320,Z7829,(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 Z1323 90),Z5432,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2230,Z6435,Z2230,Z2230⟩,⟨(R u127 Z3251 127),Z7059,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z693,(R Z4708 u126 126),Z693,Z693⟩,⟨Z1516,(R Z5837 u126 126),Z1516,Z1516⟩,⟨(R u102 Z2385 102),Z6627,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨Z3506,Z7198,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3758,Z7474,(R u1 Z100 1)⟩,⟨Z941,(R Z5081 u86 86),Z941,Z941⟩,⟨(R u118 (R u102 Z1970 102) 118),Z6086,(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,⟨Z2806,Z6809,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z334 79),Z4140,Z7709,(R u79 Z334 79)⟩,⟨Z1093,Z5285,Z1093,Z1093⟩,⟨Z2136,Z6220,Z2136,Z2136⟩,⟨Z3087,Z6941,Z3087,Z3087⟩⟩,⟨⟨(R u90 Z504 90),Z4428,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1355,(R Z5607 u126 126),Z1355,Z1355⟩,⟨(R Z2265 u12 12),(R Z6478 u92 92),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u63 Z3270 63),(R Z7107 u92 92),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z721,Z4776,Z721,Z721⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5865 u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2476,Z6649,Z2476,Z2476⟩,⟨Z3561,Z7243,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z173,Z3847,Z7602,Z173⟩,⟨Z972,Z5143,Z972,Z972⟩,⟨Z2022,Z6120,Z2022,Z2022⟩,⟨(R u120 Z2902 120),Z6833,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z386,Z4208,Z7776,Z386⟩,⟨(R u24 Z1183 24),(R Z5348 u86 86),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2155,Z6268,Z2155,Z2155⟩,⟨(R Z3121 u92 92),Z6986,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u76 Z604 76),Z4528,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5681,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2316,Z6520,Z2316,Z2316⟩,⟨Z3351,Z7138,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z747 79),Z4800,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1770 36),(R Z5982 u92 92),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2515 49),Z6679,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3616,Z7286,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,Z7388,(R u65 Z27 65)⟩,⟨(R u79 Z788 79),Z4855,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u36 Z1825 36),Z6020,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2598 49),Z6722,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z244,Z3882,(R Z7653 u92 92),Z244⟩,⟨Z1006,(R Z5195 u86 86),Z1006,Z1006⟩,⟨(R u120 Z2076 120),Z6156,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R Z2989 u26 26),Z6878,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4286 u86 86),Z7808,(R u65 Z441 65)⟩,⟨(R u90 Z1265 90),(R Z5398 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2203,Z6339,Z2203,Z2203⟩,⟨(R u63 Z3232 63),Z7030,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4658,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1496,Z5818,Z1496,Z1496⟩,⟨Z2358,Z6599,Z2358,Z2358⟩,⟨Z3460,Z7169,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3724,Z7440,(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z885 u26 26),(R Z4897 u126 126),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1897 u33 33),Z6058,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u36 Z2667 36),Z6755,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u102 Z288 102),Z4020,(R Z7677 u92 92),(R u102 Z288 102)⟩,⟨(R (R Z1072 u86 86) u117 117),Z5220,(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨Z2115,Z6200,Z2115,Z2115⟩,⟨(R u127 Z3051 127),Z6912,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z4328,Z7836,(R u90 (R u76 Z488 76) 90)⟩,⟨(R u90 Z1333 90),Z5457,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2240,Z6440,Z2240,Z2240⟩,⟨(R u127 Z3255 127),Z7067,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z697,(R Z4720 u126 126),Z697,Z697⟩,⟨Z1529,Z5843,Z1529,Z1529⟩,⟨Z2401,Z6632,Z2401,Z2401⟩,⟨Z3524,Z7222,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,Z7482,(R u65 Z117 65)⟩,⟨Z951,(R Z5086 u86 86),Z951,Z951⟩,⟨Z1980,Z6091,Z1980,Z1980⟩,⟨(R u127 (R u120 Z2837 120) 127),Z6815,(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4164,Z7718,(R u79 Z343 79)⟩,⟨(R u24 Z1135 24),(R Z5314 u86 86),(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R u34 Z2141 34),Z6231,(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z3095,Z6966,Z3095,Z3095⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4456,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1381,Z5634,Z1381,Z1381⟩,⟨Z2274,(R Z6490 u92 92),Z2274,Z2274⟩,⟨(R u127 Z3296 127),(R Z7112 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4783 u126 126),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u24 Z1624 24),Z5939,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2491,Z6656,Z2491,Z2491⟩,⟨Z3581,Z7260,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3858,Z7614,(R u76 Z181 76)⟩,⟨(R u24 Z976 24),Z5166,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2028,Z6128,Z2028,Z2028⟩,⟨(R u49 Z2921 49),Z6838,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z400 u88 88),Z4228,Z7781,(R Z400 u88 88)⟩,⟨(R u24 Z1188 24),(R Z5358 u86 86),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2166,Z6278,Z2166,Z2166⟩,⟨(R u63 Z3126 63),Z6991,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 Z613 76),Z4540,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1453,Z5698,Z1453,Z1453⟩,⟨Z2327,Z6571,Z2327,Z2327⟩,⟨Z3373,Z7142,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z751 79),Z4806,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1774 36),Z5994,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 (R Z2524 u33 33) 49),Z6687,(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3632,Z7326,Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33291 ok33291)
