import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s34086 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539279) (lf 8117513239619590307878) (lf 57349)) (node (lf 30239724216359) (lf 105560633008192) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832722061) (lf 9298122878036193493036) (lf 14832722061) (lf 14832722061)) (node (lf 16577880243) (lf 14764728412) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033271307) (lf 3506559) (lf 134154915053656) (lf 5033271307)) (node (lf 1351104630041640972) (lf 837764092583575568) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 103367511432038939215151126) (lf 981886979791339578) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641238713) (lf 990900776048754758) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 237589) (lf 107212853477404) (lf 237589) (lf 237589)) (node (lf 9076653869361651826838) (lf 9150359765465805717532) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450662432) (lf 882780300131205128) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105535) (lf 7748515291257270468616) (lf 2105535) (lf 2105535))) (node (node (lf 10478164982626875818004) (lf 837765192095219747) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1441222253865320480) (lf 837761897184313384) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15638257833) (lf 1062930883168428052) (lf 15638257833) (lf 15638257833)) (node (lf 3227941) (lf 9002983966861419020308) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335443) (lf 3318163) (lf 9002839863767970807850) (lf 1335443)) (node (lf 1384489) (lf 138551552344142) (lf 1384489) (lf 1384489)) (node (lf 6107619411) (lf 8043618181331607306286) (lf 6107619411) (lf 6107619411)) (node (lf 139104933028083) (lf 891810589130145842) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 24740957921293) (lf 94568939094032) (lf 8707836078174203740210) (lf 24740957921293)) (node (lf 1071961176664260774) (lf 963870381587218448) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8120967257) (lf 9150548936441364922432) (lf 8120967257) (lf 8120967257)) (node (lf 8255332411) (lf 990907373118521426) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429642887) (lf 864783491928686632) (lf 14429642887) (lf 14429642887)) (node (lf 12416639145) (lf 864776895597117468) (lf 12416639145) (lf 12416639145)) (node (lf 1925283) (lf 666609717040283660) (lf 1925283) (lf 1925283)) (node (lf 8658067521) (lf 115458116829196) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117288054694580748428) (lf 95668451278894) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1613957) (lf 963862686750916648) (lf 1613957) (lf 1613957)) (node (lf 15906726059) (lf 122609640030244) (lf 15906726059) (lf 15906726059)) (node (lf 3457327) (lf 14093533220) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221601413) (lf 3244397) (lf 107764488110136) (lf 13221601413)) (node (lf 128105521160329) (lf 136352529055840) (lf 128105521160329) (lf 128105521160329)) (node (lf 6241853523) (lf 9298140893534214635566) (lf 6241853523) (lf 6241853523)) (node (lf 7986667575) (lf 891813887665029176) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154255887) (lf 119859854393360) (lf 8707908139066776682552) (lf 3154255887)) (node (lf 1089973376418857106) (lf 1135012667535654928) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 120410684874907) (lf 7516979278) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227619420) (lf 1099008066416705644) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14564139169) (lf 1135014319756378152) (lf 14564139169) (lf 14564139169)) (node (lf 12550758555) (lf 1134992876326617116) (lf 12550758555) (lf 12550758555)) (node (lf 16443580645) (lf 909804096918732812) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 972858889278357524) (lf 3285391) (lf 3285391))) (node (node (lf 1269911) (lf 100066497790006) (lf 1269911) (lf 1269911)) (node (lf 1630345) (lf 7895990184446622285868) (lf 1630345) (lf 1630345)) (node (lf 139104127639725) (lf 1004418176765280294) (lf 139104127639725) (lf 139104127639725)) (node (lf 3522875) (lf 990899676335603748) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355901063) (lf 3473785) (lf 115462009143366) (lf 13355901063)) (node (lf 96218878664843) (lf 85769423388688) (lf 96218878664843) (lf 96218878664843)) (node (lf 7852499013) (lf 981884780768084022) (lf 7852499013) (lf 7852499013)) (node (lf 66528305946681) (lf 1004413780731969604) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3422724115) (lf 783712100156727324) (lf 8117513257211776352326) (lf 3422724115)) (node (lf 1499191) (lf 7084306414808068325404) (lf 1499191) (lf 1499191)) (node (lf 8389369885) (lf 138546787516512) (lf 8389369885) (lf 8389369885)) (node (lf 1056891) (lf 91268592222216) (lf 1056891) (lf 1056891))) (node (node (lf 10537361555) (lf 963877534184423468) (lf 10537361555) (lf 10537361555)) (node (lf 138551351525548) (lf 7084333443002902364200) (lf 138551351525548) (lf 138551351525548)) (node (lf 15638257831) (lf 14966489108) (lf 15638257831) (lf 15638257831)) (node (lf 3408145) (lf 7748434233061047418900) (lf 3408145) (lf 3408145))) (node (node (lf 6510092321) (lf 1135009371618508858) (lf 6510092321) (lf 6510092321)) (node (lf 50033081278475) (lf 9150422824656682041388) (lf 50033081278475) (lf 50033081278475)) (node (lf 13577380161132323242088) (lf 13154902084) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3211591) (lf 108862791794726) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293523) (lf 107763548586026) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 1116998268757762112) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1941725) (lf 1116987273641721900) (lf 1941725) (lf 1941725)) (node (lf 9224480056519836713138) (lf 15839256684) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403029131) (lf 107213926793251) (lf 129757942218856) (lf 10403029131)) (node (lf 15906218125) (lf 94564442800144) (lf 15906218125) (lf 15906218125)) (node (lf 119311441748119) (lf 1116994970223247418) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812360920) (lf 1098987173548294214) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1237015) (lf 1134996726765027356) (lf 1237015) (lf 1237015)) (node (lf 3825655849) (lf 783712102304301084) (lf 3825655849) (lf 3825655849)) (node (lf 106994141370981130044981282) (lf 945860934235734024) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056383) (lf 81373255860236) (lf 2056383) (lf 2056383))) (node (node (lf 86322065875085) (lf 864786790262095907) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 7896071247040891846696) (lf 1597507) (lf 1597507)) (node (lf 16712016041) (lf 122606955348004) (lf 16712016041) (lf 16712016041)) (node (lf 3227943) (lf 801731996492808228) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 8707836073776157229098) (lf 1409359877)) (node (lf 31338833174537) (lf 117660831318102) (lf 31338833174537) (lf 31338833174537)) (node (lf 6107586579) (lf 9297996778346138517550) (lf 6107586579) (lf 6107586579)) (node (lf 138555110105330) (lf 972875382422962226) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 9887652997286160605188) (lf 100066497314832) (lf 7969876246530466807864) (lf 9887652997286160605188)) (node (lf 3959873587) (lf 864793387331960848) (lf 3959873587) (lf 3959873587)) (node (lf 16711885015) (lf 9150566950839874437184) (lf 16711885015) (lf 16711885015)) (node (lf 16980599003) (lf 1062972121699680338) (lf 16980599003) (lf 16980599003))) (node (node (lf 14563860629) (lf 963862690173468712) (lf 14563860629) (lf 14563860629)) (node (lf 136902151184553) (lf 864776897878818844) (lf 136902151184553) (lf 136902151184553)) (node (lf 1876069) (lf 860280996711710732) (lf 1876069) (lf 1876069)) (node (lf 8657969249) (lf 129751768203276) (lf 8657969249) (lf 8657969249))) (node (node (lf 778273) (lf 1135002771930857507) (lf 778273) (lf 778273)) (node (lf 12027736546106338197510) (lf 981877085260431400) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250155) (lf 122610311200804) (lf 16846250155) (lf 16846250155)) (node (lf 3391797) (lf 15838576676) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1543577607) (lf 3375473) (lf 120958627840056) (lf 1543577607)) (node (lf 1044936279962468488) (lf 138549404860528) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6241804357) (lf 1116988373153480750) (lf 6241804357) (lf 6241804357)) (node (lf 16712130743) (lf 972882535221231672) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301985295) (lf 13087146000) (lf 7748542345840383574084) (lf 5301985295)) (node (lf 3422855189) (lf 119853210615824) (lf 3422855189) (lf 3422855189)) (node (lf 9224371956933029609626) (lf 9150566962934502342742) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245789) (lf 7231754255613330292744) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 972878685320429716) (lf 819749701120606252) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9224227823600260169882) (lf 6420241649148895789096) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547845) (lf 1004421473555382284) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 93468420816916) (lf 3350935) (lf 3350935))) (node (node (lf 1237135) (lf 1135014320695902262) (lf 1237135) (lf 1237135)) (node (lf 1908933) (lf 9297942734051098345516) (lf 1908933) (lf 1908933)) (node (lf 16980484269) (lf 1099000915765919782) (lf 16980484269) (lf 16980484269)) (node (lf 3440961) (lf 972892974139195428) (lf 3440961) (lf 3440961)))) (node (node (node (lf 22541129293831) (lf 3219847) (lf 134153707094086) (lf 22541129293831)) (node (lf 102816082649227) (lf 783718697226534928) (lf 102816082649227) (lf 102816082649227)) (node (lf 12544308438262711205956) (lf 1135007169977778230) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 113643749955258445950812216) (lf 1004421477313478724) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10403094675) (lf 878301993364799516) (lf 9002983996548232970314) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 756690505747988508) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353181) (lf 630578720997998600) (lf 16980353181) (lf 16980353181)) (node (lf 1007735) (lf 97865662087176) (lf 1007735) (lf 1007735))) (node (node (lf 12550627475) (lf 94568939520044) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 9297942731852075089960) (lf 532543) (lf 532543)) (node (lf 16577781927) (lf 860288693830090772) (lf 16577781927) (lf 16577781927)) (node (lf 3522833) (lf 7748461254658811691028) (lf 3522833) (lf 3522833))) (node (node (lf 1335331) (lf 105558351306816) (lf 1335331) (lf 1335331)) (node (lf 12175328519691862294538) (lf 8043645201829859950636) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657395039200706664) (lf 14966898758) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3342663) (lf 127554489745446) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 118758665027626) (lf 1335429)) (node (lf 100616656707719) (lf 117660831105102) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906414733) (lf 9298276000423524368428) (lf 15906414733) (lf 15906414733)) (node (lf 8389566579) (lf 16375513183) (lf 8389566579) (lf 8389566579))) (node (node (lf 13624270987) (lf 117660831105059) (lf 8117396152626348228658) (lf 13624270987)) (node (lf 11142328850567594852390) (lf 837765192095219728) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8191327264458147414166) (lf 981890277923471424) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302006923448) (lf 972888576562495562) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 5838921751) (lf 774711499381112872) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136297) (lf 9150368772665060474908) (lf 66524279136297) (lf 66524279136297)) (node (lf 1876163) (lf 990896930509520904) (lf 1876163) (lf 1876163)) (node (lf 1958111) (lf 1044912086343516172) (lf 1958111) (lf 1958111))) (node (node (lf 88521223348365) (lf 95668451000366) (lf 88521223348365) (lf 88521223348365)) (node (lf 680003) (lf 9150449844055423057960) (lf 680003) (lf 680003)) (node (lf 8255283307) (lf 122607492284452) (lf 8255283307) (lf 8255283307)) (node (lf 3522857) (lf 1098969576328445988) (lf 3522857) (lf 3522857)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 107764085456946) (lf 2483134469)) (node (lf 57728185999397) (lf 119859854442586) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410953375891) (lf 864786793483468846) (lf 120410953375891) (lf 120410953375891)) (node (lf 2023543) (lf 1004423675128807474) (lf 2023543) (lf 2023543))) (node (node (lf 95118293049477) (lf 105557411520528) (lf 7969939296925250109496) (lf 95118293049477)) (node (lf 63225878437907) (lf 1116994970222805008) (lf 63225878437907) (lf 63225878437907)) (node (lf 67626206978123) (lf 1135012667535917120) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250203) (lf 1062968266563772504) (lf 16846250203) (lf 16846250203))) (node (node (lf 10805747849) (lf 92365419733032) (lf 10805747849) (lf 10805747849)) (node (lf 1531963) (lf 1116978477548552220) (lf 1531963) (lf 1531963)) (node (lf 7047258149) (lf 1004400582834143244) (lf 7047258149) (lf 7047258149)) (node (lf 17249050817) (lf 8117540246923703418892) (lf 17249050817) (lf 17249050817))) (node (node (lf 516111) (lf 864791194952532022) (lf 516111) (lf 516111)) (node (lf 14430036103) (lf 1134999473396383784) (lf 14430036103) (lf 14430036103)) (node (lf 68727060930667) (lf 134153237332004) (lf 68727060930667) (lf 68727060930667)) (node (lf 3473719) (lf 990889780730806308) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 108864805060676) (lf 4765048839)) (node (lf 32438747504683) (lf 774704900767711248) (lf 32438747504683) (lf 32438747504683)) (node (lf 5570600981) (lf 837769593765707830) (lf 5570600981) (lf 5570600981)) (node (lf 16577781943) (lf 1004423675531460664) (lf 16577781943) (lf 16577781943))) (node (node (lf 9346855575561) (lf 756690501989851164) (lf 8560235113882099269700) (lf 9346855575561)) (node (lf 7852204069) (lf 138546787385360) (lf 7852204069) (lf 7852204069)) (node (lf 68725987057755) (lf 1117010363386036310) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050869) (lf 81372987424776) (lf 17249050869) (lf 17249050869))) (node (node (lf 1269787) (lf 837764093187670060) (lf 1269787) (lf 1269787)) (node (lf 12550774941) (lf 774711500119310376) (lf 12550774941) (lf 12550774941)) (node (lf 7047274567) (lf 1062954524816015372) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 108861583835156) (lf 3293449) (lf 3293449))) (node (node (lf 1826959) (lf 107214866595898) (lf 1826959) (lf 1826959)) (node (lf 15637979273) (lf 819749696624312364) (lf 15637979273) (lf 15637979273)) (node (lf 7584211047) (lf 882798991828877354) (lf 7584211047) (lf 7584211047)) (node (lf 3547567) (lf 1098997064119549988) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188972292462395396) (lf 3441021) (lf 118761349382226) (lf 1188972292462395396)) (node (lf 8633859947400709554314) (lf 92364211552272) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1761367) (lf 7896071256936496496698) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 1062957271447494724) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161207443) (lf 864776894858919964) (lf 8560280157574954451026) (lf 14161207443)) (node (lf 135802102669491) (lf 6420241642551826022428) (lf 135802102669491) (lf 135802102669491)) (node (lf 778327) (lf 122604673597448) (lf 778327) (lf 778327)) (node (lf 974959) (lf 118756383326216) (lf 974959) (lf 974959))) (node (node (lf 14698373275) (lf 1116987273641295907) (lf 14698373275) (lf 14698373275)) (node (lf 1581247) (lf 819747497601056808) (lf 1581247) (lf 1581247)) (node (lf 66528037642343) (lf 909808494965243924) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490077) (lf 8117450179329202356244) (lf 3490077) (lf 3490077))) (node (node (lf 1368227) (lf 981890282822516800) (lf 1368227) (lf 1368227)) (node (lf 15772246155) (lf 9298023798844391161900) (lf 15772246155) (lf 15772246155)) (node (lf 7986896947) (lf 14094426194) (lf 7986896947) (lf 7986896947)) (node (lf 3260747) (lf 7231952430489609371686) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1597575) (lf 3359067) (lf 134151828045866) (lf 1597575)) (node (lf 8486322024707362447522) (lf 10939662414) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12322920488879339946054) (lf 9150404811357684154414) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8121131109) (lf 882810542271004722) (lf 8121131109) (lf 8121131109))) (node (node (lf 7453250302387237781643) (lf 89620666875920) (lf 8117450195821876772914) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 1116988373152940048) (lf 131403384971431) (lf 131403384971431)) (node (lf 1777753) (lf 1135012667535769664) (lf 1777753) (lf 1777753)) (node (lf 8389615723) (lf 1044946171204460618) (lf 8389615723) (lf 8389615723))) (node (node (lf 1761431) (lf 837761900606865448) (lf 1761431) (lf 1761431)) (node (lf 66524816023593) (lf 819740901605031964) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892547) (lf 1062954524547579912) (lf 1892547) (lf 1892547)) (node (lf 2105473) (lf 101164465455116) (lf 2105473) (lf 2105473))) (node (node (lf 10537312397) (lf 95663954444323) (lf 10537312397) (lf 10537312397)) (node (lf 1728707) (lf 92366493564968) (lf 1728707) (lf 1728707)) (node (lf 7181262891) (lf 122608700391460) (lf 7181262891) (lf 7181262891)) (node (lf 3391789) (lf 12348489764) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 120958225186866) (lf 4630814725)) (node (lf 10920940896786378440712) (lf 1135026963804553306) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 981902380672499858) (lf 1116988373153202222) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147447) (lf 1099000916571226162) (lf 8121147447) (lf 8121147447))) (node (node (lf 774704907278172292) (lf 10939383824) (lf 8560262128882793775160) (lf 774704907278172292)) (node (lf 133603213598867) (lf 981890277923356688) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825608357357961242) (lf 981902372551442510) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 1062970465587028060) (lf 2072701) (lf 2072701))) (node (node (lf 14563844233) (lf 1116985077504344104) (lf 14563844233) (lf 14563844233)) (node (lf 11585104751532957843482) (lf 9150566931048665137180) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7852564549) (lf 882782499154460684) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 9932406804) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 963877534855512118) (lf 1319063) (lf 1319063)) (node (lf 15637995717) (lf 6715398563727063498796) (lf 15637995717) (lf 15637995717)) (node (lf 13429788193594314407980) (lf 1004400584578973734) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3391803) (lf 1044936275599491108) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355786375) (lf 3375481) (lf 127556503011396) (lf 13355786375)) (node (lf 90068884532267570048622626) (lf 864776894657298448) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 6241853461) (lf 9150449851752004452406) (lf 6241853461) (lf 6241853461)) (node (lf 66528440295513) (lf 891820491177246788) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1224996691971784716) (lf 774704900767768604) (lf 8560280149878373056580) (lf 1224996691971784716)) (node (lf 1387172460663029796) (lf 6346436651858344083484) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 68725718605853) (lf 1135026961187078234) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549869) (lf 9127100424) (lf 16980549869) (lf 16980549869))) (node (node (lf 6107144219) (lf 878307491996762156) (lf 6107144219) (lf 6107144219)) (node (lf 16980123821) (lf 774711502401011752) (lf 16980123821) (lf 16980123821)) (node (lf 6912794663) (lf 105013292859412) (lf 6912794663) (lf 6912794663)) (node (lf 3244301) (lf 127553281785876) (lf 3244301) (lf 3244301))) (node (node (lf 4362346525) (lf 107214866743354) (lf 4362346525) (lf 4362346525)) (node (lf 15638143113) (lf 7084387488397454164012) (lf 15638143113) (lf 15638143113)) (node (lf 16040943791) (lf 12819251250) (lf 16040943791) (lf 16040943791)) (node (lf 3260741) (lf 1099008059235991588) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122437) (lf 3383707) (lf 134154512400466) (lf 1122437)) (node (lf 24741897609229) (lf 1116985074618007568) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106488855) (lf 9150449853951027707962) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956283625) (lf 909835982755938374) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 7748434236364146507923) (lf 963877533110681628) (lf 8707908156658962727000) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 7895981168451274506268) (lf 135801968418983) (lf 135801968418983)) (node (lf 12987084341976450695256) (lf 14966390792) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105595) (lf 134149546344456) (lf 2105595) (lf 2105595))) (node (node (lf 51129237069837) (lf 1135001672419401772) (lf 51129237069837) (lf 51129237069837)) (node (lf 1581121) (lf 7084387486198430908456) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 1004421474092253204) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490079) (lf 8560235087493820203028) (lf 3490079) (lf 3490079))) (node (node (lf 2751766533) (lf 105559559266368) (lf 2751766533) (lf 2751766533)) (node (lf 1941707) (lf 8043744281021662281772) (lf 1941707) (lf 1941707)) (node (lf 16846332147) (lf 14497079384) (lf 16846332147) (lf 16846332147)) (node (lf 3408207) (lf 7305793449980110340134) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 90117) (lf 3195219) (lf 8560262118987189125158) (lf 90117)) (node (lf 30239724199943) (lf 107215269527616) (lf 30239724199943) (lf 30239724199943)) (node (lf 1810629) (lf 981879283209945132) (lf 1810629) (lf 1810629)) (node (lf 16846315731) (lf 14967079004) (lf 16846315731) (lf 16846315731))) (node (node (lf 2885902347) (lf 3539327) (lf 127558113624156) (lf 2885902347)) (node (lf 11611234445) (lf 864785690750451728) (lf 11611234445) (lf 11611234445)) (node (lf 103367511432038939215052822) (lf 102262098362426) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905641107641) (lf 1004423676470984774) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10537312403) (lf 89620667564060) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 9297933718055750565916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 1004410478170505224) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 9002893888271801679880) (lf 2056439) (lf 2056439))) (node (node (lf 10478164982626875817996) (lf 837765199141748782) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12953526433) (lf 9150422822457658785832) (lf 12953526433) (lf 12953526433)) (node (lf 16712016101) (lf 1098983322371915796) (lf 16712016101) (lf 16712016101)) (node (lf 3309861) (lf 9003001981259928535060) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3375457) (lf 7969876238833885413418) (lf 1597587)) (node (lf 31338833174565) (lf 981902379597906006) (lf 31338833174565) (lf 31338833174565)) (node (lf 7718232147) (lf 837765194645454894) (lf 7718232147) (lf 7718232147)) (node (lf 139104933028069) (lf 1004411580500721714) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9887652990688889487364) (lf 107213926793232) (lf 9002983983354093436978) (lf 9887652990688889487364)) (node (lf 1071961176664260750) (lf 100062001020944) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1549304248956297302) (lf 9298122889031309770816) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8255135803) (lf 1004423677276291154) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 878307491728326696) (lf 14429905047) (lf 14429905047)) (node (lf 136901614297257) (lf 7896071240443822080028) (lf 136901614297257) (lf 136901614297257)) (node (lf 1990851) (lf 76972189581324) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 118756651761676) (lf 8658034801) (lf 8658034801))) (node (node (lf 270363) (lf 107214061568046) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 9150548923247225389096) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 118753631862820) (lf 16040943819) (lf 16040943819)) (node (lf 3506479) (lf 14496235556) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13221666949) (lf 3309933) (lf 111063023042616) (lf 13221666949)) (node (lf 101166412513416) (lf 138549404860512) (lf 101166412513416) (lf 101166412513416)) (node (lf 5973368901) (lf 95665028595758) (lf 5973368901) (lf 5973368901)) (node (lf 16712130803) (lf 1004411580903374904) (lf 16712130803) (lf 16712130803))) (node (node (lf 5301739535) (lf 10939531280) (lf 9003074058645175894072) (lf 5301739535)) (node (lf 3825623077) (lf 6443089936) (lf 3825623077) (lf 3825623077)) (node (lf 9224371956933029675210) (lf 136347495694414) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227553884) (lf 5460866824533992112136) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14564139145) (lf 783720896249823267) (lf 14564139145) (lf 14564139145)) (node (lf 16845856939) (lf 1116978477548830748) (lf 16845856939) (lf 16845856939)) (node (lf 15638241477) (lf 945832893937762316) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 1044916484390027284) (lf 3293443) (lf 3293443))) (node (node (lf 1269903) (lf 107214598438966) (lf 1269903) (lf 1269903)) (node (lf 15638143175) (lf 8043564137036567134252) (lf 15638143175) (lf 15638143175)) (node (lf 15906726061) (lf 1004421475300212774) (lf 15906726061) (lf 15906726061)) (node (lf 3350935) (lf 1044942872669356068) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 118760544075846) (lf 13356032135)) (node (lf 129204361732267) (lf 1116978477548142608) (lf 129204361732267) (lf 129204361732267)) (node (lf 6241689621) (lf 9298140897932261146678) (lf 6241689621) (lf 6241689621)) (node (lf 66527500640313) (lf 945863680263340100) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3422740499) (lf 783715955829489692) (lf 9002956972751445442630) (lf 3422740499)) (node (lf 31339772796951) (lf 756690504540028956) (lf 31339772796951) (lf 31339772796951)) (node (lf 16980353243) (lf 1135043453861691488) (lf 16980353243) (lf 16980353243)) (node (lf 1056887) (lf 6789149491433807593480) (lf 1056887) (lf 1056887))) (node (node (lf 10537361547) (lf 981879287706239020) (lf 10537361547) (lf 10537361547)) (node (lf 138551351525532) (lf 783718699374067752) (lf 138551351525532) (lf 138551351525532)) (node (lf 16040911047) (lf 860285395295158292) (lf 16040911047) (lf 16040911047)) (node (lf 3440913) (lf 7969795161945964691476) (lf 3440913) (lf 3440913))) (node (node (lf 1319069) (lf 1135014320964337722) (lf 1319069) (lf 1319069)) (node (lf 12175328519692063694914) (lf 9297996777246626889772) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1657386792662171752) (lf 13154115652) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3227975) (lf 115459861659686) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 108863060230186) (lf 1106053)) (node (lf 100617059377319) (lf 1116999922857476160) (lf 100617059377319) (lf 100617059377319)) (node (lf 1810573) (lf 1135001672419639340) (lf 1810573) (lf 1810573)) (node (lf 2007157) (lf 15838576735) (lf 2007157) (lf 2007157))) (node (node (lf 11476770955) (lf 107214866432035) (lf 134155988795496) (lf 11476770955)) (node (lf 129753983303820) (lf 94565516541968) (lf 129753983303820) (lf 129753983303820)) (node (lf 135804116164807) (lf 1135009369001164858) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812360888) (lf 1099000917913403462) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3691175955) (lf 1135014318951071772) (lf 3691175955) (lf 3691175955)) (node (lf 8120639543) (lf 7895990175650529263644) (lf 8120639543) (lf 8120639543)) (node (lf 1892581) (lf 1004418174752014344) (lf 1892581) (lf 1892581)) (node (lf 2023663) (lf 7748299120674179547148) (lf 2023663) (lf 2023663))) (node (node (lf 10537361557) (lf 864786796906020910) (lf 10537361557) (lf 10537361557)) (node (lf 565315) (lf 8043645199630836695080) (lf 565315) (lf 565315)) (node (lf 1117020816129425576) (lf 1564708) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309863) (lf 828753594659684388) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 9002983978956046925866) (lf 2483101701)) (node (lf 57728185999399) (lf 1117010368419266646) (lf 57728185999399) (lf 57728185999399)) (node (lf 63227757748243) (lf 864786791201767470) (lf 63227757748243) (lf 63227757748243)) (node (lf 136355885498596) (lf 1004421476105519154) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 95118293049483) (lf 107214597963792) (lf 8117450199120411656248) (lf 95118293049483)) (node (lf 7717969971) (lf 963872580610506768) (lf 7717969971) (lf 7717969971)) (node (lf 2040025) (lf 9298140903429819285568) (lf 2040025) (lf 2040025)) (node (lf 16980598971) (lf 1099000918718709842) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416376969) (lf 963877533915988008) (lf 12416376969) (lf 12416376969)) (node (lf 16711688377) (lf 9150449837458353291292) (lf 16711688377) (lf 16711688377)) (node (lf 7315726437) (lf 1004396184787566604) (lf 7315726437) (lf 7315726437)) (node (lf 8657969217) (lf 134149814779916) (lf 8657969217) (lf 8657969217))) (node (node (lf 221207) (lf 1135002774548742190) (lf 221207) (lf 221207)) (node (lf 12027736550504384708614) (lf 9298140890235679752232) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772246187) (lf 127550328922148) (lf 15772246187) (lf 15772246187)) (node (lf 3424565) (lf 16375513124) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617319431) (lf 3408241) (lf 127555697705016) (lf 2617319431)) (node (lf 1044936279962468488) (lf 138551552344176) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7852499027) (lf 1135002771931398190) (lf 7852499027) (lf 7852499027)) (node (lf 16577880279) (lf 972878680957845560) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222795) (lf 136352529055760) (lf 7969903274725300846660) (lf 11745222795)) (node (lf 7852154917) (lf 1135026961187029008) (lf 7852154917) (lf 7852154917)) (node (lf 9224371956382669815962) (lf 9298140915524447191126) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599029) (lf 7453115184498247565320) (lf 16980599029) (lf 16980599029))) (node (node (lf 972878684649324680) (lf 878301994438541356) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953542829) (lf 6715389554328785485864) (lf 12953542829) (lf 12953542829)) (node (lf 1099008067021611204) (lf 990868890211549196) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3178761) (lf 97866467393556) (lf 3178761) (lf 3178761))) (node (node (lf 1564823) (lf 864793393975787578) (lf 1564823) (lf 1564823)) (node (lf 1613961) (lf 7084369473998944649260) (lf 1613961) (lf 1613961)) (node (lf 1135037413930598572) (lf 12819185706) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3473729) (lf 990907372917112868) (lf 3473729) (lf 3473729)))) (node (node (node (lf 22541129293829) (lf 3375485) (lf 118760812511306) (lf 22541129293829)) (node (lf 129204361715851) (lf 819747494782369808) (lf 129204361715851) (lf 129204361715851)) (node (lf 12544308438262711205908) (lf 1116992771199991862) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 113643491687329514818043960) (lf 990899676537126980) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12013707411) (lf 837759151358033948) (lf 8117540285406610391122) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 756690506821730332) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553297944732) (lf 1004379691844468744) (lf 138553297944732) (lf 138553297944732)) (node (lf 1007727) (lf 101164197019656) (lf 1007727) (lf 1007727))) (node (node (lf 14698111123) (lf 107213927219244) (lf 14698111123) (lf 14698111123)) (node (lf 516155) (lf 6863008542915004121128) (lf 516155) (lf 516155)) (node (lf 15503777959) (lf 882786897200971796) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 9002839851673342902292) (lf 3375389) (lf 3375389))) (node (node (lf 303139) (lf 107215269249088) (lf 303139) (lf 303139)) (node (lf 99740291233317385788735498) (lf 864785692898099244) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990771) (lf 13557555274) (lf 1990771) (lf 1990771)) (node (lf 3162443) (lf 129753513033766) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 120957688315946) (lf 1597573)) (node (lf 100617059360903) (lf 119859854393422) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062970471896088716) (lf 7084369475098456277038) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8389566579) (lf 16376389748) (lf 8389566579) (lf 8389566579))) (node (node (lf 11476885643) (lf 13087014947) (lf 8707691962986127622194) (lf 11476885643)) (node (lf 11142328850567594852366) (lf 864786790262095888) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061571222) (lf 105559559356480) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854496202495295672) (lf 1004421477716131914) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1237139) (lf 878296496611885096) (lf 1237139) (lf 1237139)) (node (lf 4362543145) (lf 9297942725255005323292) (lf 4362543145) (lf 4362543145)) (node (lf 1876131) (lf 990866691188293640) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 1062926485121433612) (lf 1958079) (lf 1958079))) (node (node (lf 10805813397) (lf 107214061289518) (lf 10805813397) (lf 10805813397)) (node (lf 1614019) (lf 9298023796645367906344) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 105015708942372) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 11408850980) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3309923) (lf 111062620389426) (lf 4630618117)) (node (lf 57727112224777) (lf 119857707090010) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605092909203) (lf 9150449847353957941294) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147507) (lf 1044940128856637490) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537246853) (lf 105564055535632) (lf 8117513249515194957880) (lf 10537246853)) (node (lf 102816619585683) (lf 1135009369000722448) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398212635) (lf 1116998268758130752) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250171) (lf 1062972122102333528) (lf 16846250171) (lf 16846250171))) (node (node (lf 12416458901) (lf 107213658783784) (lf 12416458901) (lf 12416458901)) (node (lf 67623924883483) (lf 9298122869240100470812) (lf 67623924883483) (lf 67623924883483)) (node (lf 7852630117) (lf 860288693293219852) (lf 7852630117) (lf 7852630117)) (node (lf 17249018049) (lf 8560262104693537964044) (lf 17249018049) (lf 17249018049))) (node (node (lf 778255) (lf 878307492667850806) (lf 778255) (lf 778255)) (node (lf 1035945575395639430) (lf 1116985074618597416) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930661) (lf 134155384815652) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506487) (lf 1044932977064558628) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9597689991) (lf 3506545) (lf 115461874925636) (lf 9597689991)) (node (lf 32438747488267) (lf 783712100156669968) (lf 32438747488267) (lf 32438747488267)) (node (lf 7852417045) (lf 8043645207327418089526) (lf 7852417045) (lf 7852417045)) (node (lf 16577650871) (lf 1062972119954849848) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143082815497) (lf 756694358065217564) (lf 9002956971651933814852) (lf 18143082815497)) (node (lf 7852204053) (lf 136347495825424) (lf 7852204053) (lf 7852204053)) (node (lf 53332555816989) (lf 1135024762163953750) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050861) (lf 7231790284410349322248) (lf 17249050861) (lf 17249050861))) (node (node (lf 1946378259) (lf 878304193461829676) (lf 1946378259) (lf 1946378259)) (node (lf 16980074669) (lf 7895981175048344272936) (lf 16980074669) (lf 16980074669)) (node (lf 7047274535) (lf 1062926485121916940) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 115458653700116) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627507527822) (lf 963877535123947578) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1908953) (lf 819749697698054188) (lf 1908953) (lf 1908953)) (node (lf 7584211023) (lf 891817740988891178) (lf 7584211023) (lf 7584211023)) (node (lf 3178821) (lf 1098999263142838308) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11342520455) (lf 3506557) (lf 120960372670546) (lf 11342520455)) (node (lf 8633913990596238000266) (lf 963862685005709328) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48934106587207) (lf 8043645209526441345082) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554777) (lf 1062972120760156228) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12013756563) (lf 878307490923020316) (lf 9003002015344788996178) (lf 12013756563)) (node (lf 101717107859607) (lf 6715389547731715719196) (lf 101717107859607) (lf 101717107859607)) (node (lf 778319) (lf 1004393985495842824) (lf 778319) (lf 778319)) (node (lf 974943) (lf 120955406614536) (lf 974943) (lf 974943))) (node (node (lf 8043618171440365453450) (lf 1116987276527599660) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564859) (lf 819747498674798632) (lf 1564859) (lf 1564859)) (node (lf 62129454243881) (lf 945837291984273428) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522845) (lf 9002893894868871446548) (lf 3522845) (lf 3522845))) (node (node (lf 1400995) (lf 981891934036115520) (lf 1400995) (lf 1400995)) (node (lf 1053962173196812426) (lf 981879282807193644) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255332435) (lf 14093639762) (lf 8255332435) (lf 8255332435)) (node (lf 3293515) (lf 7969822193439333613606) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204363) (lf 3391835) (lf 6789203553321033809962) (lf 1204363)) (node (lf 8486285992611741450374) (lf 13087146062) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12322920488879339945998) (lf 9297978763947629002798) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 991349) (lf 882803389875388466) (lf 991349) (lf 991349))) (node (node (lf 1155085) (lf 107212852920336) (lf 7969903264829696196658) (lf 1155085)) (node (lf 131403384971407) (lf 1135002771930857488) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510288983) (lf 8043744292016778559552) (lf 6510288983) (lf 6510288983)) (node (lf 8389615707) (lf 1062960569982378058) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159251) (lf 878304193193394216) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719529) (lf 7084387479601361141788) (lf 106115288719529) (lf 106115288719529)) (node (lf 1892515) (lf 1062924286098661384) (lf 1892515) (lf 1892515)) (node (lf 8658067577) (lf 107761535320076) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506572181645) (lf 95668451147822) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 1134999473396236328) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 108858027065380) (lf 16040960235) (lf 16040960235)) (node (lf 3359023) (lf 13153894436) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9463472261) (lf 3309929) (lf 127555295051826) (lf 9463472261)) (node (lf 101716168335497) (lf 1135026965952036954) (lf 101716168335497) (lf 101716168335497)) (node (lf 1089988771729391762) (lf 963865984212058158) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896983) (lf 882810542673657912) (lf 7986896983) (lf 7986896983))) (node (node (lf 1171471) (lf 13086867472) (lf 8707836081472738623544) (lf 1171471)) (node (lf 837769598262853778) (lf 105559559241744) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357895706) (lf 117654187327566) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732019293) (lf 1099000919389798492) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14564139157) (lf 1134999473395925027) (lf 14564139157) (lf 14564139157)) (node (lf 12550824107) (lf 9298140883638609985564) (lf 12550824107) (lf 12550824107)) (node (lf 7852564517) (lf 1004410478438940684) (lf 7852564517) (lf 7852564517)) (node (lf 3195139) (lf 801722100888141844) (lf 3195139) (lf 3195139))) (node (node (lf 1319055) (lf 981891933365026870) (lf 1319055) (lf 1319055)) (node (lf 13356277897) (lf 6862972516317008347180) (lf 13356277897) (lf 13356277897)) (node (lf 13429788191944845590572) (lf 1004403883113906214) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3440955) (lf 1098979471933243428) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208351879) (lf 3408249) (lf 129755526299716) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 85767141687312) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7852466245) (lf 100062001217590) (lf 7852466245) (lf 7852466245)) (node (lf 66528440295481) (lf 891820484734795844) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1224996691971784712) (lf 774708756574732316) (lf 9003002007648207601732) (lf 1224996691971784712)) (node (lf 1387172460663029780) (lf 6420223628153316507676) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 8389402717) (lf 1135026961187209306) (lf 8389402717) (lf 8389402717)) (node (lf 16980549853) (lf 828737101985251336) (lf 16980549853) (lf 16980549853))) (node (node (lf 3959644179) (lf 94568939372588) (lf 3959644179) (lf 3959644179)) (node (lf 16980123805) (lf 9150359772062875484200) (lf 16980123805) (lf 16980123805)) (node (lf 16040927463) (lf 122605478903828) (lf 16040927463) (lf 16040927463)) (node (lf 3293453) (lf 129752305074196) (lf 3293453) (lf 3293453))) (node (node (lf 6509830173) (lf 102265521045562) (lf 6509830173) (lf 6509830173)) (node (lf 1044953874094915720) (lf 7896044227642150830124) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16040911023) (lf 14966734898) (lf 16040911023) (lf 16040911023)) (node (lf 3293509) (lf 97867675353126) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1384585) (lf 3408255) (lf 120960775323736) (lf 1384585)) (node (lf 59926403964965) (lf 1134999473395925008) (lf 59926403964965) (lf 59926403964965)) (node (lf 65426781003847) (lf 102261024473146) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956283609) (lf 1004418178912763974) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1220629) (lf 981874339434151964) (lf 9003074076237361938520) (lf 1220629)) (node (lf 7010591510958326464662) (lf 8043555121041219354652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12986944728738600517664) (lf 860285394489851912) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105591) (lf 7231925392399170682888) (lf 2105591) (lf 2105591))) (node (node (lf 51129237020685) (lf 1135014320024813612) (lf 51129237020685) (lf 51129237020685)) (node (lf 1441187619047669792) (lf 7896044225443127574568) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 13282196222757368004648) (lf 990873288258060308) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522847) (lf 8707809040083765051412) (lf 3522847) (lf 3522847))) (node (node (lf 6778331173) (lf 107215269396544) (lf 6778331173) (lf 6778331173)) (node (lf 1663117) (lf 963864884700430380) (lf 1663117) (lf 1663117)) (node (lf 16443662547) (lf 14496292952) (lf 16443662547) (lf 16443662547)) (node (lf 3440975) (lf 7748515307749944885286) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 548869) (lf 3227987) (lf 97867943788586) (lf 548869)) (node (lf 56628540203047) (lf 1116998268757737507) (lf 56628540203047) (lf 56628540203047)) (node (lf 1941701) (lf 9298140892434703007788) (lf 1941701) (lf 1941701)) (node (lf 16846315699) (lf 15570821224) (lf 16846315699) (lf 16846315699))) (node (node (lf 5033517067) (lf 107212852977692) (lf 129757136912476) (lf 5033517067)) (node (lf 15906218155) (lf 94563234840592) (lf 15906218155) (lf 15906218155)) (node (lf 119311441748167) (lf 1116994970223116346) (lf 119311441748167) (lf 119311441748167)) (node (lf 141303956185273) (lf 1044943972181205062) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10537312389) (lf 107212853608476) (lf 10537312389) (lf 10537312389)) (node (lf 1515577) (lf 6862972507520915324956) (lf 1515577) (lf 1515577)) (node (lf 876645) (lf 1004411577682149384) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 8117513223126915891208) (lf 2056431) (lf 2056431))) (node (node (lf 10478164980977407000588) (lf 837765192699297838) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17248559289) (lf 9297996775047603634216) (lf 17248559289) (lf 17248559289)) (node (lf 136904835899561) (lf 1099000914557960212) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326245) (lf 9003056024455457079316) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 8117513241818613563434) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 117660831187030) (lf 22542605918217) (lf 22542605918217)) (node (lf 5839151123) (lf 837765195719196718) (lf 5839151123) (lf 5839151123)) (node (lf 1135043461982863588) (lf 945860937054306354) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9887652997286160605194) (lf 95668450738192) (lf 9003056040948131495986) (lf 9887652997286160605194)) (node (lf 1071961176664227982) (lf 100063074762768) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16711885015) (lf 981890278326222912) (lf 16711885015) (lf 16711885015)) (node (lf 16980599027) (lf 1044950569250971730) (lf 16980599027) (lf 16980599027))) (node (node (lf 10134659209) (lf 92369916117032) (lf 10134659209) (lf 10134659209)) (node (lf 16711622839) (lf 8043645193033766928412) (lf 16711622839) (lf 16711622839)) (node (lf 1990819) (lf 122604942032908) (lf 1990819) (lf 1990819)) (node (lf 8658034785) (lf 120955675049996) (lf 8658034785) (lf 8658034785))) (node (node (lf 270359) (lf 1116988376039227438) (lf 270359) (lf 270359)) (node (lf 12027736550504854511682) (lf 9298122875837170237480) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943787) (lf 122610042732580) (lf 16040943787) (lf 16040943787)) (node (lf 3522863) (lf 14764703780) (lf 3522863) (lf 3522863)))) (node (node (node (lf 882786900221427845) (lf 3342701) (lf 115461069619256) (lf 882786900221427845)) (node (lf 127555698237606) (lf 138551552344160) (lf 127555698237606) (lf 127555698237606)) (node (lf 7852466259) (lf 1116988373153349678) (lf 7852466259) (lf 7852466259)) (node (lf 16712130791) (lf 1004413779926663224) (lf 16712130791) (lf 16712130791))) (node (node (lf 3154239499) (lf 13087014928) (lf 7748524331441874059332) (lf 3154239499)) (node (lf 3825623061) (lf 138546787237904) (lf 3825623061) (lf 3825623061)) (node (lf 8191345281055680184474) (lf 138546787385422) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025498824900700) (lf 630578717038575624) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 828750302433935496) (lf 783720904101576748) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 16845856923) (lf 1134992876326748188) (lf 16845856923) (lf 16845856923)) (node (lf 16443613413) (lf 1004418175020449804) (lf 16443613413) (lf 16443613413)) (node (lf 3318163) (lf 1098959680723779604) (lf 3318163) (lf 3318163))) (node (node (lf 1564827) (lf 1116999922186387510) (lf 1564827) (lf 1564827)) (node (lf 15637995657) (lf 783720899605282860) (lf 15637995657) (lf 15637995657)) (node (lf 16980484325) (lf 1004423674323501094) (lf 16980484325) (lf 16980484325)) (node (lf 3375425) (lf 1062957271447273508) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7305658333200028598407) (lf 3539321) (lf 120959567364166) (lf 7305658333200028598407)) (node (lf 102815948431499) (lf 1134992876326060048) (lf 102815948431499) (lf 102815948431499)) (node (lf 7852498965) (lf 100063075106870) (lf 7852498965) (lf 7852498965)) (node (lf 113643749955258445950943320) (lf 1004418178778546244) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 5570453523) (lf 878297595318222876) (lf 8117513259410799607882) (lf 5570453523)) (node (lf 65424633258023) (lf 7895963154052764991516) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832853149) (lf 1135043453861691504) (lf 14832853149) (lf 14832853149)) (node (lf 1056879) (lf 8560036922513145774088) (lf 1056879) (lf 1056879))) (node (node (lf 12550643867) (lf 981879282807103532) (lf 12550643867) (lf 12550643867)) (node (lf 138550948757660) (lf 7895990182247599030312) (lf 138550948757660) (lf 138550948757660)) (node (lf 16040911015) (lf 801722103908155412) (lf 16040911015) (lf 16040911015)) (node (lf 3457297) (lf 8560090972305744085012) (lf 3457297) (lf 3457297))) (node (node (lf 12953329821) (lf 105558351282211) (lf 12953329821) (lf 12953329821)) (node (lf 12175256455500754599946) (lf 864785691690139692) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1657395039200723052) (lf 14966882372) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3260743) (lf 118758396592166) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138821) (lf 3424597) (lf 111062083518506) (lf 1138821)) (node (lf 96218610196615) (lf 1135012670153392192) (lf 96218610196615) (lf 96218610196615)) (node (lf 1941645) (lf 1116987273641852972) (lf 1941645) (lf 1941645)) (node (lf 8121131123) (lf 15839518828) (lf 8121131123) (lf 8121131123))) (node (node (lf 13624254603) (lf 107215269134371) (lf 134156257230956) (lf 13624254603)) (node (lf 1433647) (lf 1116987273641295888) (lf 1433647) (lf 1433647)) (node (lf 135804116164759) (lf 9298276008120105762874) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854497302812229816) (lf 945866978798223434) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 5838659603) (lf 774711497837576227) (lf 5838659603) (lf 5838659603)) (node (lf 35737953558569) (lf 783712103512260636) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925349) (lf 972852292678778888) (lf 1925349) (lf 1925349)) (node (lf 2023647) (lf 9395535884) (lf 2023647) (lf 2023647))) (node (node (lf 10537361549) (lf 864786790463569966) (lf 10537361549) (lf 10537361549)) (node (lf 581699) (lf 864783493874843688) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 1826852) (lf 1925227) (lf 1925227)) (node (lf 3326247) (lf 972868784883023908) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 9003001993354556440618) (lf 4630585349)) (node (lf 57727112241161) (lf 1135024766928781398) (lf 57727112241161) (lf 57727112241161)) (node (lf 102158438020456222074355730) (lf 7896071250339426730030) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 138554908754148) (lf 990896933328093234) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10537246859) (lf 102265520603152) (lf 9002893914660080746552) (lf 10537246859)) (node (lf 3959840787) (lf 102261024309264) (lf 3959840787) (lf 3959840787)) (node (lf 1794139) (lf 105560633245760) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 990910671653404760) (lf 16846315739) (lf 16846315739))) (node (node (lf 14563860617) (lf 981891932425502760) (lf 14563860617) (lf 14563860617)) (node (lf 16711622825) (lf 9298023790048298139676) (lf 16711622825) (lf 16711622825)) (node (lf 7852597349) (lf 12818939916) (lf 7852597349) (lf 7852597349)) (node (lf 8657838145) (lf 7969822179145682452492) (lf 8657838145) (lf 8657838145))) (node (node (lf 221199) (lf 1135002771931029550) (lf 221199) (lf 221199)) (node (lf 98531217821735768159698950) (lf 92366493712424) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444023324234301610) (lf 129749620613156) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359031) (lf 828760191729549348) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764803079) (lf 3441009) (lf 129754720993336) (lf 4764803079)) (node (lf 127555698237576) (lf 1135043458626453624) (lf 127555698237576) (lf 127555698237576)) (node (lf 6241804309) (lf 9298276001523035996206) (lf 6241804309) (lf 6241804309)) (node (lf 16577880247) (lf 1004421476508172344) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222791) (lf 138549404860432) (lf 7969939303522319876164) (lf 11745222791)) (node (lf 7852154901) (lf 7516979216) (lf 7852154901) (lf 7852154901)) (node (lf 1810525) (lf 1117010363385905238) (lf 1810525) (lf 1810525)) (node (lf 16980599021) (lf 8707493781512778776584) (lf 16980599021) (lf 16980599021))) (node (node (lf 972878685320429704) (lf 837764092583575587) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953542813) (lf 6862963506918730334248) (lf 12953542813) (lf 12953542813)) (node (lf 1892455) (lf 1004423672578670604) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 101165002326036) (lf 3211529) (lf 3211529))) (node (node (lf 1826967) (lf 878307492936286266) (lf 1826967) (lf 1826967)) (node (lf 15638143173) (lf 819749695416352812) (lf 15638143173) (lf 15638143173)) (node (lf 1957999) (lf 11409285162) (lf 1957999) (lf 1957999)) (node (lf 3506497) (lf 990910671452045348) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1188959098322862084) (lf 3391869) (lf 120959835799626) (lf 1188959098322862084)) (node (lf 6862972516324592599178) (lf 837761893560287248) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12544308438262308438036) (lf 1135007169977909302) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 113643749955258445145505848) (lf 1004423676336767044) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161191059) (lf 878304192388087836) (lf 8560262143176444936274) (lf 14161191059)) (node (lf 101717107957927) (lf 9150341751067296202780) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 666607518017028104) (lf 794719) (lf 794719)) (node (lf 1007711) (lf 107761266884616) (lf 1007711) (lf 1007711))) (node (node (lf 12550627467) (lf 94568939651116) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 7084369471799921393704) (lf 516151) (lf 516151)) (node (lf 9076870068535266164902) (lf 891794096455729172) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 7748515297854340235284) (lf 3391773) (lf 3391773))) (node (node (lf 319523) (lf 963875884313002048) (lf 319523) (lf 319523)) (node (lf 15772377291) (lf 864785693971841068) (lf 15772377291) (lf 15772377291)) (node (lf 7986913395) (lf 13556768842) (lf 7986913395) (lf 7986913395)) (node (lf 3195211) (lf 134151559610406) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1138823) (lf 3178841) (lf 127554758180906) (lf 1138823)) (node (lf 127005875364007) (lf 10939531342) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556295) (lf 819750796135940142) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389599349) (lf 860288695843356722) (lf 8389599349) (lf 8389599349))) (node (node (lf 13624369291) (lf 10939531331) (lf 9002839868166017318962) (lf 13624369291)) (node (lf 11142328850567594819598) (lf 95663954444304) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9076798002144061472918) (lf 105560633098304) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056315) (lf 990902975072010314) (lf 2056315) (lf 2056315))) (node (node (lf 1237127) (lf 783718705078321192) (lf 1237127) (lf 1237127)) (node (lf 8120705081) (lf 7084369465202851627036) (lf 8120705081) (lf 8120705081)) (node (lf 1925351) (lf 1004423672310235144) (lf 1925351) (lf 1925351)) (node (lf 1827007) (lf 93467883945996) (lf 1827007) (lf 1827007))) (node (node (lf 10805813389) (lf 963877534318641198) (lf 10805813389) (lf 10805813389)) (node (lf 1630403) (lf 963862685006020648) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 107764957872164) (lf 7315742763) (lf 7315742763)) (node (lf 3309867) (lf 945849385739436068) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483200005) (lf 3342691) (lf 115460666966066) (lf 2483200005)) (node (lf 57728185999369) (lf 119859854573658) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605361344659) (lf 9298023799943902789678) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147495) (lf 1062972119552196658) (lf 8121147495) (lf 8121147495))) (node (node (lf 11610988677) (lf 105557613084688) (lf 9002956965054864048184) (lf 11610988677)) (node (lf 133603213631667) (lf 105558351282192) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626072694859) (lf 1135012667536048192) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846119099) (lf 1099000919121363032) (lf 16846119099) (lf 16846119099))) (node (node (lf 14563942549) (lf 92369916395560) (lf 14563942549) (lf 14563942549)) (node (lf 11584834533905444192282) (lf 981870487116922908) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 7315693637) (lf 828739303625916428) (lf 7315693637) (lf 7315693637)) (node (lf 141304157634752) (lf 9002983962463372509196) (lf 141304157634752) (lf 141304157634752))) (node (node (lf 86441664369572614215221262) (lf 107214598160438) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630405) (lf 1134999473396514856) (lf 1630405) (lf 1630405)) (node (lf 68727060930605) (lf 12819152934) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522871) (lf 972878680487821348) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10134560903) (lf 3539313) (lf 118760409858116) (lf 10134560903)) (node (lf 58827831894059) (lf 819740897712504848) (lf 58827831894059) (lf 58827831894059)) (node (lf 6241853509) (lf 864791190456238134) (lf 6241853509) (lf 6241853509)) (node (lf 9150697582724241866934) (lf 1098983324787834936) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035172900632860393480) (lf 756690503801831452) (lf 8117540277710028996676) (lf 10035172900632860393480)) (node (lf 7852040213) (lf 138546787516432) (lf 7852040213) (lf 7852040213)) (node (lf 8389369947) (lf 119854284406874) (lf 8389369947) (lf 8389369947)) (node (lf 17249050845) (lf 7748299118475156291592) (lf 17249050845) (lf 17249050845))) (node (node (lf 1946378251) (lf 864785690750451747) (lf 1946378251) (lf 1946378251)) (node (lf 16980074653) (lf 8043555127638289121320) (lf 16980074653) (lf 16980074653)) (node (lf 7986798663) (lf 1062972117002059788) (lf 7986798663) (lf 7986798663)) (node (lf 3178765) (lf 118757188632596) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 981891933633462330) (lf 1318945) (lf 1318945)) (node (lf 1777801) (lf 9150404810258172526636) (lf 1777801) (lf 1777801)) (node (lf 7584210991) (lf 1004421475568648234) (lf 7584210991) (lf 7584210991)) (node (lf 3195205) (lf 1062977062656868388) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122439) (lf 3539325) (lf 127557442535506) (lf 1122439)) (node (lf 8633913991695749628042) (lf 92365419511824) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 65426915254355) (lf 864793389479493690) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775554745) (lf 1098986074036666436) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161240211) (lf 89620667285532) (lf 8707854113463434182744) (lf 14161240211)) (node (lf 135802102669479) (lf 7084324429206577840156) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827035) (lf 860280996443275272) (lf 1827035) (lf 1827035)) (node (lf 909407) (lf 127552476479496) (lf 909407) (lf 909407))) (node (node (lf 1286173) (lf 1116999921515298860) (lf 1286173) (lf 1286173)) (node (lf 1564855) (lf 9150404808059149271080) (lf 1564855) (lf 1564855)) (node (lf 66528037642341) (lf 1004418175557320724) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359007) (lf 7969939277134040809492) (lf 3359007) (lf 3359007))) (node (node (lf 1466531) (lf 105559559241763) (lf 1466531) (lf 1466531)) (node (lf 1663173) (lf 94564443078700) (lf 1663173) (lf 1663173)) (node (lf 7718199347) (lf 14966997074) (lf 7718199347) (lf 7718199347)) (node (lf 3342667) (lf 8560118003799113007142) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335435) (lf 3490139) (lf 8117369126630537445418) (lf 1335435)) (node (lf 8486322021408760414342) (lf 136352529055822) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12322920488879339913230) (lf 7084387489496965791790) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8389566565) (lf 1004410480989077554) (lf 8389566565) (lf 8389566565))) (node (node (lf 15944059559947) (lf 92369915805712) (lf 7969939293626715226162) (lf 15944059559947)) (node (lf 131403384938639) (lf 837769590141796368) (lf 131403384938639) (lf 131403384938639)) (node (lf 8120901719) (lf 963875879816708160) (lf 8120901719) (lf 8120901719)) (node (lf 8389615675) (lf 972892974609006674) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642899) (lf 864783491727163427) (lf 14429642899) (lf 14429642899)) (node (lf 12953526455) (lf 837755299040804892) (lf 12953526455) (lf 12953526455)) (node (lf 1990891) (lf 1098983321566609416) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 108861046964236) (lf 8658067569) (lf 8658067569))) (node (node (lf 14832345237) (lf 95663954616366) (lf 14832345237) (lf 14832345237)) (node (lf 1459221259480481796) (lf 8043744278822639026216) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846266603) (lf 122608834625572) (lf 16846266603) (lf 16846266603)) (node (lf 3408175) (lf 13288128548) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10000343173) (lf 3178861) (lf 129754318340146) (lf 10000343173)) (node (lf 128105521160359) (lf 10939662432) (lf 128105521160359) (lf 128105521160359)) (node (lf 1089990970752647314) (lf 963865985285799982) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986896951) (lf 882806688410271800) (lf 7986896951) (lf 7986896951))) (node (node (lf 1140973579) (lf 117660831105040) (lf 9002983986652628320312) (lf 1140973579)) (node (lf 1089973376620322978) (lf 105560632983568) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 121510733439179) (lf 119853210615886) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 1062977062656868447) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12416458889) (lf 1134999476013858856) (lf 12416458889) (lf 12416458889)) (node (lf 12550824091) (lf 85769423945756) (lf 12550824091) (lf 12550824091)) (node (lf 6778560549) (lf 891789698409218060) (lf 6778560549) (lf 6778560549)) (node (lf 3219847) (lf 882786895388770324) (lf 3219847) (lf 3219847))) (node (node (lf 1564833) (lf 100066497658934) (lf 1564833) (lf 1564833)) (node (lf 1777863) (lf 7084333445201925619756) (lf 1777863) (lf 1777863)) (node (lf 13429788193594314358828) (lf 1004410480183771174) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3473723) (lf 945863679390810148) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355835527) (lf 3424633) (lf 134153572876356) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 981870486713761808) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5973254165) (lf 963870383332311094) (lf 5973254165) (lf 5973254165)) (node (lf 66528306077785) (lf 1004411581708681284) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1224996691971768328) (lf 774704902311346204) (lf 8707908145663846449220) (lf 1224996691971768328)) (node (lf 1387172460260261908) (lf 6715371533333206204444) (lf 1387172460260261908) (lf 1387172460260261908)) (node (lf 6510321693) (lf 9298276025712291807322) (lf 6510321693) (lf 6510321693)) (node (lf 16980484317) (lf 882780298319003656) (lf 16980484317) (lf 16980484317))) (node (node (lf 6107127827) (lf 107213927071788) (lf 6107127827) (lf 6107127827)) (node (lf 16979959965) (lf 9297933724652820332584) (lf 16979959965) (lf 16979959965)) (node (lf 16577798375) (lf 1004393986301149204) (lf 16577798375) (lf 16577798375)) (node (lf 3326221) (lf 134150351650836) (lf 3326221) (lf 3326221))) (node (node (lf 4362346513) (lf 107214866874426) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 837764095133827116) (lf 1663051) (lf 1663051)) (node (lf 131407344877742) (lf 12819300408) (lf 131407344877742) (lf 131407344877742)) (node (lf 3342661) (lf 101166210285606) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1138699) (lf 3441023) (lf 127557845188696) (lf 1138699)) (node (lf 59926403964941) (lf 783720896249823248) (lf 59926403964941) (lf 59926403964941)) (node (lf 65426780905495) (lf 963872582355566650) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303956283577) (lf 972886377539240006) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1946329107) (lf 981891931620196380) (lf 9003056064037875679324) (lf 1946329107)) (node (lf 9076653869361651925158) (lf 774704904257503260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106390194929471084095537184) (lf 860288693024784392) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105583) (lf 7231952413996934955016) (lf 2105583) (lf 2105583))) (node (node (lf 10477894764999764770828) (lf 819750800632234030) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1441222253865320504) (lf 8043618178033072422952) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16712016103) (lf 1044916484390510612) (lf 16712016103) (lf 16712016103)) (node (lf 3178789) (lf 9002956945263654748180) (lf 3178789) (lf 3178789))) (node (node (lf 88255274378863047984037892) (lf 105560632983587) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624713357) (lf 963864885774172204) (lf 13624713357) (lf 13624713357)) (node (lf 16443662515) (lf 14967046232) (lf 16443662515) (lf 16443662515)) (node (lf 3457359) (lf 9002893904764476096550) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 90119) (lf 3277139) (lf 101166478721066) (lf 90119)) (node (lf 88859811084653856798556166) (lf 1116998271643877440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613965) (lf 94565516967980) (lf 1613965) (lf 1613965)) (node (lf 16309182643) (lf 15571083368) (lf 16309182643) (lf 16309182643))) (node (node (lf 9597722763) (lf 92369916026920) (lf 134155183489116) (lf 9597722763)) (node (lf 130303739125901) (lf 963864884028997648) (lf 130303739125901) (lf 130303739125901)) (node (lf 135804250415315) (lf 1135009369001033786) (lf 135804250415315) (lf 135804250415315)) (node (lf 136904835801273) (lf 1062958370959122502) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85771907383428) (lf 1116999920441557020) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362543159) (lf 7084333436405832597532) (lf 4362543159) (lf 4362543159)) (node (lf 942115) (lf 909801897895477256) (lf 942115) (lf 942115)) (node (lf 2056415) (lf 666609713080860684) (lf 2056415) (lf 2056415))) (node (node (lf 10478164982626875768844) (lf 878304193596047406) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1153027620231119008) (lf 864783492666884136) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638241449) (lf 122606686879780) (lf 15638241449) (lf 15638241449)) (node (lf 3162407) (lf 11140382756) (lf 3162407) (lf 3162407)))) (node (node (node (lf 872488965) (lf 3440993) (lf 8117540263416377835562) (lf 872488965)) (node (lf 57727112241189) (lf 117658683834454) (lf 57727112241189) (lf 57727112241189)) (node (lf 7718264915) (lf 9150422825756193669166) (lf 7718264915) (lf 7718264915)) (node (lf 1135043461982863588) (lf 1004418177570586674) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9887652997285959254020) (lf 107214061027344) (lf 7748515317645549535288) (lf 9887652997285959254020)) (node (lf 1466419) (lf 1135007169977434128) (lf 1466419) (lf 1466419)) (node (lf 1777879) (lf 981890279399964736) (lf 1777879) (lf 1777879)) (node (lf 16980599019) (lf 1062964968028889170) (lf 16980599019) (lf 16980599019))) (node (node (lf 12416376981) (lf 107213658636328) (lf 12416376981) (lf 12416376981)) (node (lf 12953526441) (lf 864776896805077020) (lf 12953526441) (lf 12953526441)) (node (lf 8929278100447367282850) (lf 1004393985764278284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034753) (lf 127552744914956) (lf 8658034753) (lf 8658034753))) (node (node (lf 270351) (lf 1116999921649516590) (lf 270351) (lf 270351)) (node (lf 12027664488512300269574) (lf 981877084186689576) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250187) (lf 120952655151140) (lf 16846250187) (lf 16846250187)) (node (lf 3375413) (lf 15570108452) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1105927) (lf 3285391) (lf 118759604551736) (lf 1105927)) (node (lf 127554691580040) (lf 136352529055856) (lf 127554691580040) (lf 127554691580040)) (node (lf 5973368853) (lf 1135002771931267118) (lf 5973368853) (lf 5973368853)) (node (lf 16712130775) (lf 1004418177973239864) (lf 16712130775) (lf 16712130775))) (node (node (lf 5301723147) (lf 10939662352) (lf 9002902928456405270596) (lf 5301723147)) (node (lf 7852204083) (lf 117654187327504) (lf 7852204083) (lf 7852204083)) (node (lf 9224371956933029675162) (lf 981902372954128470) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245805) (lf 76974940848136) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 972865490509791368) (lf 783720897659125804) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 138001260109979) (lf 9298275991627431346204) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906676933) (lf 972854491702034444) (lf 15906676933) (lf 15906676933)) (node (lf 3326211) (lf 91269397528596) (lf 3326211) (lf 3326211))) (node (node (lf 1826971) (lf 1135007172595253302) (lf 1826971) (lf 1826971)) (node (lf 1777861) (lf 9150368781461153497132) (lf 1777861) (lf 1777861)) (node (lf 15906676909) (lf 1044926379995160614) (lf 15906676909) (lf 15906676909)) (node (lf 3408193) (lf 1098986069003108388) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122313) (lf 3187075) (lf 129755660517446) (lf 1122313)) (node (lf 129205167038635) (lf 774711497837576208) (lf 129205167038635) (lf 129205167038635)) (node (lf 7852302357) (lf 1116992771199860790) (lf 7852302357) (lf 7852302357)) (node (lf 113643749955258445950943288) (lf 972885278027612228) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10134659219) (lf 819744752848519196) (lf 9002956974950468698186) (lf 10134659219)) (node (lf 65424633159703) (lf 8043537106642709839900) (lf 65424633159703) (lf 65424633159703)) (node (lf 139103053766813) (lf 860264503768612872) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 93467615510536) (lf 1056863) (lf 1056863))) (node (node (lf 14698127515) (lf 981891932693938220) (lf 14698127515) (lf 14698127515)) (node (lf 138551351410844) (lf 783718700582027304) (lf 138551351410844) (lf 138551351410844)) (node (lf 16577781959) (lf 1004400583371014164) (lf 16577781959) (lf 16577781959)) (node (lf 3490065) (lf 7231952420594004721684) (lf 3490065) (lf 3490065))) (node (node (lf 1581217) (lf 105564055650368) (lf 1581217) (lf 1581217)) (node (lf 12175328513094792527882) (lf 7896071249239915102252) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657395039200723048) (lf 13289119814) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3293511) (lf 120957419880486) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 115460130095146) (lf 1204357)) (node (lf 127005338443943) (lf 1135014321366990912) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832672909) (lf 1135001672419770412) (lf 14832672909) (lf 14832672909)) (node (lf 8121131123) (lf 16376127604) (lf 8121131123) (lf 8121131123))) (node (node (lf 11476787339) (lf 10939383875) (lf 7969822200036403380274) (lf 11476787339)) (node (lf 11142112669538808283150) (lf 1135001672419213328) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 9076798002144061571270) (lf 963875879145553984) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9187586568371679461560) (lf 1004418179181199434) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5838659591) (lf 774711505823563816) (lf 5838659591) (lf 5838659591)) (node (lf 66524816023607) (lf 783712104586002460) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990885) (lf 1004421473286946824) (lf 1990885) (lf 1990885)) (node (lf 2023615) (lf 882782497342259212) (lf 2023615) (lf 2023615))) (node (node (lf 14832345243) (lf 878307492130979886) (lf 14832345243) (lf 14832345243)) (node (lf 614467) (lf 864783494948585512) (lf 614467) (lf 614467)) (node (lf 7449976939) (lf 105015306240036) (lf 7449976939) (lf 7449976939)) (node (lf 3424553) (lf 1044926379994693668) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 101167015591986) (lf 1409392645)) (node (lf 31338833158153) (lf 119857706958938) (lf 31338833158153) (lf 31338833158153)) (node (lf 133605361377491) (lf 864786792409727022) (lf 133605361377491) (lf 133605361377491)) (node (lf 138555110105316) (lf 990889780932476978) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 11610988683) (lf 107214866432016) (lf 7969903268128231079992) (lf 11610988683)) (node (lf 7718002739) (lf 102262098051088) (lf 7718002739) (lf 7718002739)) (node (lf 51133398278219) (lf 1116998268757999680) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 1004423677678944344) (lf 16846315707) (lf 16846315707))) (node (node (lf 14564139159) (lf 92365419511843) (lf 14564139159) (lf 14564139159)) (node (lf 1116998273120780456) (lf 85768350056476) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 7047258181) (lf 14966423564) (lf 7047258181) (lf 7047258181)) (node (lf 17249050873) (lf 9002839847275296391180) (lf 17249050873) (lf 17249050873))) (node (node (lf 778267) (lf 878304194132918326) (lf 778267) (lf 778267)) (node (lf 15503909063) (lf 1116985074618466344) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 129757338239012) (lf 1941613) (lf 1941613)) (node (lf 3424567) (lf 972875381952888868) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617434119) (lf 3457393) (lf 134152767569976) (lf 2617434119)) (node (lf 1400875) (lf 756690501989793808) (lf 1400875) (lf 1400875)) (node (lf 7852417093) (lf 837769592691966006) (lf 7852417093) (lf 7852417093)) (node (lf 16577781975) (lf 990893079467360312) (lf 16577781975) (lf 16577781975))) (node (node (lf 95667109314694) (lf 138551552344080) (lf 8117513256112264724548) (lf 95667109314694)) (node (lf 3825508373) (lf 136347495694352) (lf 3825508373) (lf 3825508373)) (node (lf 6510321755) (lf 1135024762163822678) (lf 6510321755) (lf 6510321755)) (node (lf 16980599005) (lf 666607514057605128) (lf 16980599005) (lf 16980599005))) (node (node (lf 972878685320413320) (lf 837764099630121004) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 16980123835) (lf 7084324435803647606824) (lf 16980123835) (lf 16980123835)) (node (lf 7986815079) (lf 1044912086343999500) (lf 7986815079) (lf 7986815079)) (node (lf 3227913) (lf 107762072190996) (lf 3227913) (lf 3227913))) (node (node (lf 1564815) (lf 102265520767034) (lf 1564815) (lf 1564815)) (node (lf 14564237449) (lf 8043600165833586163756) (lf 14564237449) (lf 14564237449)) (node (lf 7584211051) (lf 860288695306485802) (lf 7584211051) (lf 7584211051)) (node (lf 3522881) (lf 1044953867785797668) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740061023700435124228) (lf 3416479) (lf 134153975529546) (lf 9740061023700435124228)) (node (lf 8633913991695816810658) (lf 864783491727163408) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12544308438262711091220) (lf 864793388271534138) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 113643749955257345633878072) (lf 1044942872669577284) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12013723795) (lf 864780749122306076) (lf 9002984000946279481426) (lf 12013723795)) (node (lf 101717107957911) (lf 9297915703657241051164) (lf 101717107957911) (lf 101717107957911)) (node (lf 778331) (lf 105012487553032) (lf 778331) (lf 778331)) (node (lf 1007679) (lf 115457848393736) (lf 1007679) (lf 1007679))) (node (node (lf 14698111115) (lf 107213927350316) (lf 14698111115) (lf 14698111115)) (node (lf 516143) (lf 7896026211044618059816) (lf 516143) (lf 516143)) (node (lf 1908841) (lf 1004411578487455764) (lf 1908841) (lf 1908841)) (node (lf 3473693) (lf 7969876226739257507860) (lf 3473693) (lf 3473693))) (node (node (lf 352291) (lf 963877535526600768) (lf 352291) (lf 352291)) (node (lf 14698504331) (lf 9150449846254446313516) (lf 14698504331) (lf 14698504331)) (node (lf 7986896979) (lf 14966931530) (lf 7986896979) (lf 7986896979)) (node (lf 3244363) (lf 9002812839971183280166) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204359) (lf 3277145) (lf 129753781469226) (lf 1204359)) (node (lf 6715398561535624495238) (lf 13087014990) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 43435743043599) (lf 819750797209681966) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389599349) (lf 1004403883919212594) (lf 8389599349) (lf 8389599349))) (node (node (lf 13624500363) (lf 136352529055779) (lf 7305793456577180106802) (lf 13624500363)) (node (lf 96218744414351) (lf 95665028186128) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 1116998268757852224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615731) (lf 1004423676739420234) (lf 8389615731) (lf 8389615731))) (node (node (lf 1499287) (lf 819747502097350696) (lf 1499287) (lf 1499287)) (node (lf 8120639529) (lf 819740900531290140) (lf 8120639529) (lf 8120639529)) (node (lf 1990887) (lf 1044909887320743944) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 97865930522636) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14832378013) (lf 981891932828155950) (lf 14832378013) (lf 14832378013)) (node (lf 1663171) (lf 92365419823144) (lf 1663171) (lf 1663171)) (node (lf 8255266891) (lf 107758515421220) (lf 8255266891) (lf 8255266891)) (node (lf 3326251) (lf 11945787428) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 118759201898546) (lf 4630683653)) (node (lf 10920940896786378440740) (lf 1117012567442522202) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1089990970954113218) (lf 95663954706478) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147479) (lf 1098983324385181746) (lf 8121147479) (lf 8121147479))) (node (node (lf 11611119757) (lf 107215269134352) (lf 8117540271112959230008) (lf 11611119757)) (node (lf 133602945163411) (lf 963875879145439248) (lf 133602945163411) (lf 133602945163411)) (node (lf 104575551798932480008470554) (lf 9298276011418640646208) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9298289549712696230074) (lf 1044956066809110620) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12416360585) (lf 107213658914856) (lf 12416360585) (lf 12416360585)) (node (lf 11585104751532957909018) (lf 981870488190664732) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7315693605) (lf 1004403881369075724) (lf 7315693605) (lf 7315693605)) (node (lf 3162371) (lf 8707908114877520871436) (lf 3162371) (lf 3162371))) (node (node (lf 1319067) (lf 963870386754863158) (lf 1319067) (lf 1319067)) (node (lf 14564253893) (lf 9298275998224501112872) (lf 14564253893) (lf 14564253893)) (node (lf 13429734148749317144620) (lf 14966636582) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3359035) (lf 990893079265738788) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 120959433146436) (lf 11208302727)) (node (lf 90067113590792198824411146) (lf 837755296490422288) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7852499033) (lf 864791191529979958) (lf 7852499033) (lf 7852499033)) (node (lf 2039929) (lf 1099000916973879352) (lf 2039929) (lf 2039929))) (node (node (lf 1224988445433233416) (lf 878294296783290396) (lf 9002983993249698086980) (lf 1224988445433233416)) (node (lf 1387139474911428628) (lf 1135043453861691408) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 6241869853) (lf 1117012562409160794) (lf 6241869853) (lf 6241869853)) (node (lf 139104664527069) (lf 747672307484622856) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3959660571) (lf 864785690951942188) (lf 3959660571) (lf 3959660571)) (node (lf 12953428125) (lf 774711501327269928) (lf 12953428125) (lf 12953428125)) (node (lf 7986798631) (lf 1099000914021089292) (lf 7986798631) (lf 7986798631)) (node (lf 3195149) (lf 120956211920916) (lf 3195149) (lf 3195149))) (node (node (lf 2214830097) (lf 102265520914490) (lf 2214830097) (lf 2214830097)) (node (lf 1908873) (lf 9297978762848117375020) (lf 1908873) (lf 1908873)) (node (lf 7449731119) (lf 1099000916034355242) (lf 7449731119) (lf 7449731119)) (node (lf 3227973) (lf 1099005860212703268) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11342520453) (lf 3359103) (lf 129756465823826) (lf 11342520453)) (node (lf 1417261) (lf 92366493253648) (lf 1417261) (lf 1417261)) (node (lf 65426915254343) (lf 864793390553235514) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775456441) (lf 1099000917779185732) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161436819) (lf 107212853329948) (lf 9003002018643323879512) (lf 14161436819)) (node (lf 100617327796375) (lf 774704903049543708) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827031) (lf 12818907144) (lf 1827031) (lf 1827031)) (node (lf 115457138689183988937637950) (lf 129751499767816) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15944730714125) (lf 1135001672419213347) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564847) (lf 9297978760649094119464) (lf 1564847) (lf 1564847)) (node (lf 62129454227497) (lf 972858889748545556) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473695) (lf 8117513229723985657876) (lf 3473695) (lf 3473695))) (node (node (lf 3020234789) (lf 105564055797824) (lf 3020234789) (lf 3020234789)) (node (lf 1810635) (lf 1116987273641574444) (lf 1810635) (lf 1810635)) (node (lf 16577896691) (lf 14496235583) (lf 16577896691) (lf 16577896691)) (node (lf 3359055) (lf 9002839861568947552294) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597579) (lf 3539291) (lf 7969822195638356869162) (lf 1597579)) (node (lf 8486322024707295297670) (lf 138549404860494) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728595) (lf 837765193437495342) (lf 1728595) (lf 1728595)) (node (lf 1024117) (lf 891817741525762098) (lf 1024117) (lf 1024117))) (node (node (lf 15944059559941) (lf 107213658325008) (lf 8117540267814424346674) (lf 15944059559941)) (node (lf 855780147877691534) (lf 864791188308672528) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 66526963769431) (lf 963875880890449984) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255332443) (lf 1004421478253002834) (lf 8255332443) (lf 8255332443))) (node (node (lf 12282159239) (lf 864783498371137576) (lf 12282159239) (lf 12282159239)) (node (lf 136902151184567) (lf 837755300114546716) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925315) (lf 1099000913752653832) (lf 1925315) (lf 1925315)) (node (lf 8658067553) (lf 111060070252556) (lf 8658067553) (lf 8658067553))) (node (node (lf 14832345229) (lf 107214061436974) (lf 14832345229) (lf 14832345229)) (node (lf 1876165) (lf 963862685677174824) (lf 1876165) (lf 1876165)) (node (lf 15906726091) (lf 111057050353700) (lf 15906726091) (lf 15906726091)) (node (lf 3440943) (lf 13556596772) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10000375941) (lf 3195245) (lf 134152364916786) (lf 10000375941)) (node (lf 128104447402121) (lf 13087146080) (lf 128104447402121) (lf 128104447402121)) (node (lf 8929206034056095482002) (lf 981880382721572910) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986798647) (lf 1004410481391730744) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140973575) (lf 119857706909712) (lf 9003002001051137835064) (lf 1140973575)) (node (lf 1089971177395601554) (lf 1116998268757737488) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003407855819) (lf 1135026961187029070) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227619436) (lf 1099005865245966440) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14563942537) (lf 1134999473396146216) (lf 14563942537) (lf 14563942537)) (node (lf 16845856947) (lf 1116978477548699676) (lf 16845856947) (lf 16845856947)) (node (lf 15906709733) (lf 1004411577950584844) (lf 15906709733) (lf 15906709733)) (node (lf 3227907) (lf 945837291111481364) (lf 3227907) (lf 3227907))) (node (node (lf 1826977) (lf 107214598307894) (lf 1826977) (lf 1826977)) (node (lf 1908935) (lf 783720898397323308) (lf 1908935) (lf 1908935)) (node (lf 16980484331) (lf 1004411579695415334) (lf 16980484331) (lf 16980484331)) (node (lf 3506491) (lf 972885277557686308) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 111063962566726) (lf 11208417415)) (node (lf 102816082665643) (lf 85768349646864) (lf 102816082665643) (lf 102816082665643)) (node (lf 7852466197) (lf 9150548930943806783542) (lf 7852466197) (lf 7852466197)) (node (lf 66528306077753) (lf 909834883244310596) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1543675923) (lf 878296495806578716) (lf 9003074065242245660740) (lf 1543675923)) (node (lf 1387172460662915092) (lf 6862945485923151052828) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 68725987057693) (lf 136347495825504) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345131228) (lf 1044909887320260616) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6107389979) (lf 963864889196724268) (lf 6107389979) (lf 6107389979)) (node (lf 105565599924380) (lf 6862972514117985091624) (lf 105565599924380) (lf 105565599924380)) (node (lf 15638257863) (lf 12819005460) (lf 15638257863) (lf 15638257863)) (node (lf 3375377) (lf 7231925398996240449556) (lf 3375377) (lf 3375377))) (node (node (lf 6509830161) (lf 1116999922454822970) (lf 6509830161) (lf 6509830161)) (node (lf 58829979639883) (lf 837764096207568940) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856946281) (lf 14966784056) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162439) (lf 107763280150566) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2885787659) (lf 3473791) (lf 129756868477016) (lf 2885787659)) (node (lf 59926403915789) (lf 819749693805658128) (lf 59926403915789) (lf 59926403915789)) (node (lf 103367511432038939215151174) (lf 9298122885732774887482) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905641238745) (lf 1004421477447696454) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1946329093) (lf 89620667432988) (lf 9003074085033454960744) (lf 1946329093)) (node (lf 9076653869361651925142) (lf 774704905331245084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450695200) (lf 882810539452432392) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105567) (lf 8560117987306438590472) (lf 2105567) (lf 2105567))) (node (node (lf 85837127537679366701088780) (lf 878301994572759086) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705568800) (lf 837761896110571560) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 136904835915945) (lf 1062954525352886292) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195173) (lf 8117540251321749930004) (lf 3195173) (lf 3195173))) (node (node (lf 1368103) (lf 105564055928896) (lf 1368103) (lf 1368103)) (node (lf 15906611403) (lf 9150548925446248644652) (lf 15906611403) (lf 15906611403)) (node (lf 16577880275) (lf 14765514844) (lf 16577880275) (lf 16577880275)) (node (lf 3490127) (lf 7748524314949199642662) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p34086 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1312264c4f5099148e61ca9238a4670c94919522b894e48aa8f7c39923dd47960f991e4a2ab13dc8aa517f83ea45fa8aec37522b916f60f885bca4a71504313525180b6086a151c217043a1594151524fa23608742b083daa49b062c0e9524b81da3c7c8e991a6a49315042c592478a2e189a3c7c85f0f1d491608c9207028d490e3d98813905a204a3d7c85f0f5d490602d81d2a47f016c91b821aa47b15a42b0868a8d27015c349523b8e2e0a740e9523980c615ac1d95237819a032c01252358a32006410d523386ea192408b82fea46313b439684fca45f48bc222845f08b63db2917d22f08a6113c7b7522f9eea119c866443b873210ea916c4dd240148ae08c9208a4530764913c1570301489622990cea4471c94278921d0842206440d887910de208c40791c1034a1202910c72509421374909921f83b620bc0c087738fa21dca900c1e1240148760af86a3084212e290dc4a1093a3272280c4ed0a014866250849d173d485e1ba811705f54856413885d90be2172909c4ed03b6137427e52118ac2162a907cf7321ae111c869520d9f06436c22890f2a4171bec38186de8877181c21d520989ee193c1d78494a40f13dc88d91f10c9e1252902cd851d56114473b5203a0ba3d742289078887703dc21d520189da1cb427e9187222d47fe0ac8421096d47f60db81c1028947ee2ca807f0a12096c41a87978f861e5a8fcc1bf039a05128fbc0ed087947d68fa844908823efa8facfc908aa3ef28f9cda91b4211046d251f180ae08728f7c4f509ee10da8f6c5690aca1c5a8f5c1e3028947a61cc80ed0875479e1cc843aa28b1544026857b00e220ee41d875190421d423cdc1f10ac208623a4d1450f3517c6060829485cb155c2f882e50a1208243a48834a3cb16ac04b8272a3c71c6c30b86c0854b0ddc15251e18a5e15ea8efc2a123bb176c2ec8526a3b707bc03f825ca3b30ecc1ed51d78e061be434851d58e3a1b028e9c119092547461b985f90bfa0d2289ac38f0b3244d48e651cf836e07040a351cd83de021412e47db90421f6a8e5c1b7038205328e4c5450db2189a8e3c6db0c51471628a85170d6d446e2b5911aa38704040c051c1894213f28dfc5d506de030414951bd90da21bc425438186d207841c051bb8baa16d42f251b98e420dfa8dbc4ed0e5213fa8dac38b0a6a0e728d9d1930e5e1c5a8d8c39509ee0eca8d7c6770d0a1c5a8d6c08504b5437e8d6853b0a6e437a8d6cfc50a663f1a0a7cf9b044a3f7a0a5c14b0372053a8d5c0f7087d0ba61b682e880db00b41ce806d0e9b1d343ea510186d244028d4c02d0739469e1ca805d076546963e291a390f21e6a8d0cf39044a3d1a8cfc825233b21bc3b6519b83ce466608c814ca32f179c8cad1450fed464e35386a50a4d46462d185dc843707c410d511b83e2446a1c3c371070d463e2a086810b1546360ac84baa31717542f3518989da078488084ff230f1f34415c82d1055461601f8f1f0049460e08b81e7063a05328c0c6a302be0cda8bfc60701ee0afa8bec5f70a4e1914315516d8a1245b42dd517b8ab201441d55179844a441c03788698efe1d36434874ca2ef03ac8bac03f0332041a349c06307b51a3e34986fb0d1d45ce4208780a2e308cc883516f8e721f4a8b6c83d10ce20c28b5c5930b6d45a60f18148a2cf02e40c4819103a545961a081d2a2c70e742dd91618fae210642b8840a2b7065405c4793a2b61e4a8afc2cb21794576329812305fd1fae3f5915b90ce1f4a0fec03303de09e429e81fca2b304c409281d2a2af181435a82c0a2ab194c0918492a2a7076c0da84fd0eea21e44115151814e453e3f588670ea9453633886790e2d452e0dd81b9054a1c2c18051498d52131a2dec561047a0bcc02f821c8b7316f428285b8a27f04cc89dc12703a544e62c985baa263149c2ee85f90e2d3c7e07480e703a500160028f1f080e00b4206905a9e3f44ec20280271e51001678f8004a21b0ddc1514f1f880e44e23c6c1f522191d263a4878c8fcf20843f34005818644ec8988027000a000c00083f5076a3c7c89f8f1ca25744ac3c951478dee179c43b914590f221223efc8670fd51ce639c87dea2871f7c4338836a283219c3c9513f8b260f9c2a883a9227b1f843f651378b2a44da403c11903a51d063a08806907315ec39ec73d10711f8639e87e0a27700b40138f1a900b1fbc42b8804a27300b40158f9aa26f20f42dd513587ce44ce3a28794a26300b401580271e1e0f24788512f8b7644b63f5912b90ce20f23f9c71d0bcd0a7e1bb829e8e8b1d143f9478790ce1e1a894c5530af5449e0768106a24b20a43b2c8510ec9448e08e81210049046e08f811b0049448608a81130049447e3548167098d447606080daa237018c10e51198f6e21e4435511786d20e0280bc0eb057d18be38086fd04c20a8a314c62f0a1e18a25bad017062a0c1c1898b74a02f405c62c83091721405e185831716d93c5678a827f202d44567868fa904fa3e4a889c1f1052e09b2888c27f1e55443e887844108aa429a887d0a9089242c2886c0eb0bfa0afa885c1e32213045c0a6510783d607f2882c05b00be074a664ccc9094212746634cc999ae126c6645103807e041a783c44308aa3dda761d1031d86009c0158f069d87440c76780311d85440e014802f006a3b12880c1e106fd) (ReplayFast.packedGroup 6 0x179298cc5490c554c2e2ea80c110021fdc3b487a510924c2a98bc5d50182208c41491a30eca213c985d1bf26160362422c75d10894c5697a9254a627192c38b53118bae106a987c6010e2d4c362eb8292a61709f42f253098af64c1e39e877ea60b1f344158500a6071d143bc53018182175492252ff8bee18aa97ec721222d4bee06080d8a5f3137c97bc71f09fd4bd6414884f0eca208c8d180c10baa462c2f8822d01b54bce34e8338a5e31684137480789ee201a977d1170d864bb642387c6a5d7041408180248eaf029c2bd873d0ead4ba694085e4a5cf16bc20952e58e52499c92a52dd81424b72971c29f054a176413952e18f0a1f7296fd1250a014b76060825101b246fc96dd1a30ebd4b660e48144a5af098c2d652d581921072969c4df25954b4635a84caa59f079c1938386a59b054c0c052cb83b6028492a9291105206b43b280d8a59319040888482a58f045c17f52878ba64a1a962c0c12587445c94a80d885731abc0b482b906914b062ea929b257f21542f252bd90321daa95dc171099121d63b98874a573057c3518338a56f060c93680d8a56b09d414552b3849e0a2a958c1bb0392051a957c11706014ab602b821aa557499c27f52a98ac2086a953d295222d4a960b384c8a547174c20d52a18d3612ea94fd1730b754a460ed9290a4ff1a7443c85d504a221248d187b724fe0a4a94ec8530bcd1b960b886b5099117a638584948bc717a437285e2a537076494cc72b222d4a5e061911701b64a563b387cca5271cb488b5291a4aa4a3e8cf8182a51b20ac3d152898e5a4a2488b528b8296045c1975289a30e13fa943c0c308354a1694085e6a507213c2f348558f9e2152940d2750a0149fe0d68338a4fb056434d927b884212e293cc5d30bcd49de27f92759056214a939c7f70ebd49c62eb8294a4df036c91fd23f0bcd49b63b2876ea4d71a6c25c51bda37a1b0a934c1c90299499e3619265908e2092931d25524c3449406d525f845a3e9a92ec39d24b71f6c3bc47978f2e1dea0f2c1e5070d014e029805503a549663a18778a4af14fc2c5524f83ce0e1a925c1b51069491606c85e5247f1da442a523b8a7e4842911c0c301b548767cd85391f55483e38f84df09f9481e2278f4ea3ff213c2f251fb8f8220ba8efc0f70c0e0b028e0c00b002e041a8ddc6c10a661b0a8dcc377249546b61bb923aa2cf00fc8b351a983de47ea8a9c4ed22a5458e1c59162854707c4151518d83e2493a8c4c1f1248945e631b922285cb07b4172515b86ee477a036c38b00d9452e0159178a26b07c491f488383e2481a440d22f241d21fe27791fe90fb1c948e048798e3a46ea437c369231121b6277921c90cf021489a45f186de17c242fc3692371215e1c591a890a316648d6482d89de4632410c1bd2295207601d915a85270dbc149425983de096212ec1ef04b9096e0f7825a87d70e3c1f547d183ba447227fc4ed09fd0e961c683a487570e341d542eb86da0baa104c1ed0411081e0f68206852b0dbc14a428f86de0a3a1f3c38f07cd0a461b7829084af07bc12b437f86d20dfa1bec36906f90dee1b4837a873b0e2c1ce43a7871a0e9a1d4c38d07510eb61c683ac885b0e4421644b789de12da25dc4ef0975106e279841a8eeb1f443ba47cf8fa21f3a3e0c7d10f811ed63e887b48f4b1f443d247918fa21e423b4c7d10ed106d641681b48ee320b43b847ff905a1ffa3e1c82d10391d9e416876680131f0c00447858f861e123aec7c30eb91d4e3e187528e8720843a1475b90421d6a404c8211011213e428884e8ffb21443fe47a190a21e82406c85f10191eae42f87aa9023217c408484790de21b240dc86f1035202e437880a8f7321bc3dc47a990de1ea23ccc86f0f3120c643c88308e8f21e43a3481990f220623fbc8790fed1ede43c87b68f5b21e43d64817908e205a3f7c8570fdd1d6642b87588a13219c284473790ce1cda37bc87f0ded21ee44186f690ef21ec37b483591021bda419c87d0ded20c643b86f68a1320c4284477b906a14223bcc8330a1106d63bc81b48eef1ddc0da47758ef606d23a3c775036900263a380088e871d0c004473f8e7e002239dc73b00111cde39b80088edb076c27684ff104a21bc3b68157030221b434e86c1104621e43db82cd066d0cd61b58334866f0dac19b433986d60ce225cc4ef097111fe278847e890313c4240448389e2120a20cc4f308311076279841c87cb0e3c1f243e9871e0fa21f1c38f07c513f627684fc89f313b427c44fb89da13ea783c45d1e0d48c60f09230a29313d48a451f183e247c28e9c4f723a547de1cc91f6a4ab077c8db51018e5a44028e6c599239946ae30391aaa2af07d48ab518186d646028bdc38d22f5447e273911e85430ddc150426d83e609b2138c1f304e109be0f9826e898713d426143f3872e0fca80bc1f5202d0bf61ba82fc86030dd4180430386ea0c0a21bc399086d0d261b98348843b07c410e421983e2086210fc1f1043d09ce0f98272a227023c88942bb83ea0aea15fc1f5057d10fe1cc843e88730e6421c421783e2085a24bc4f7092d125627b8494892713dc24942fb86ea0bea17fc37505fd18be065862e857b07d415e42c183ea0b0213ac1f304e90ece1ca83b2887b0e6421e448f89ee123a248c4f70921132e27a84ca898f13d426344c589ea)) (q (ReplayFast.packedGroup 6 0x35a2699cd8b005600c401c8db505860b2c6738d33080e33fa699ccfb1b6a1c041ba870f06ee015c719821f1c7639542858517079e1a443154ce799ce38cc69953e981020f9a73acd8b00560e7270accfb1c09363e05388452271358e3ca875b27f933ee6da837506ee1e6c11e8cfb1ac6364c6c78d589ac733ec6da837506ee1e6c11e8d629ad336d413b8e251bc238246e5841104f234b26b1d4251ac635a41648e149ac70b3c6b14e198bf6479a67dcd8b19f60b441ba8db506ee1e6c11e8ddc9a3b072c0de814c99f70dd46da83770f3608fc0de823d03964fcc67d8db506ea0ddc3cd823d1b2a38ec73a878d0586386267dcdb506ea0ddc3cd823d047e362c9f48cfd1a3a1e341618cfaa7d3362c29e83751b6a0ddc3cd823f27d2158410f8047044238b29f4c039005a33ba6b1c2c3284a358a6c7c2c5284a363a75fd3f9220d3a263f387788f2f16643cb91cc9c6f08d4016941c8f271e4c1ce4e2586e60dd41bb826f282209b23a4d3e30e9217c26e7c51d0c4d1b5ea1286d71b2a3864a1482c31cea38ec2a286d91c6d1b5e36b8d8a9b0717ec8f446d786e60dc401c942d0dae0b241618e251b06151436c836104ee0a1414491070f061d6c1b9837106c209dc1b181751c6e373c9fe8d329c6f0dd41bb862d0c52145c19682189c6708ec9f34d839c4a00e4a0a8e891b0639549f4823b1a3a0134716d41d073938961ba8377044208649f3850b0a2e387c75f82331a39387e36c862c8daf5094a0a8e371c3e38cc36b822104664f9c67d46d79c4a00e436b91069c4b0dcc1b8827727d91b5e2a2877f0e7a4fc432b862b0c5217ec36b8e25089238b29f4c37506e24fa2a16d42528570b2c6ec54299b2a0b2c70c5427809a01c2a12c37306ea0ddc15e82bb0a2e005c10f4e1f86e60dd470f94011d111c2638483730e260dd41bb8277284614542d6821f002a09b2a11c37306ee09dc13d826f1b9550863c187db10ad35fe0158d51809a50720fec37306e2441c0fe82c904ee3544a018d7ea83f16ac04b8274a83b1f743a9807090d321a4883541b8a5a19748a2541989e603240da54178bea1422a0ac37506ee504e2b58063043d504628a8015043d4eb604093ad014d503e2a883a4a81b02142cc83e8a81702040535409879a051a959c09b2565501e3d2887aa80b0dcc1bb93f6a5e30dcc1bb92f0a80706641af54018bfa0af29ffc845014d4ff603f80a6a7f717ec99753f98f061f6c1ce419b8336440a9fbc08b04d94fd62a8804d07554fce1e6814ca7e315448f053ef86e60dc42dd80a70d7205d41b153e9a7d20cba9f6c6d906c14fae2fd91f6a7d31c04387868b02761a229f3c37506ee4f9602b8216a7c717542f253e186d61a7441853df8e564b0e0ee92c2a5c34b8488353dd83e607c4150530f8c0a4c3a9edc69d0d854d16012923726894d3e2b7934f07b54c460649310a7b304640a353d789a21a6c38f81db26c24be29bbc1df01864ddc28053d582e21ad426353638e3e4d8a9e9d29506fd4f460ab869d066d4f3e38f84d109fd4f360ef9320a797190408882eaa77b0ca49de53c989be060a9e3c7af0f754f163dc8876a7871e143bd53c1845e3e9a9dfd2650d894ef63998386a7773bac82582331f31461604581f323094a3e94784fca77318e417553b79e4e09fc7d353b59e3209fc7cc50c1a76a430433090fea76b197433190c290c718dc07a88631056204c28081a5090149e62bc9278a7673e8c83f827f1e454ec60918496a75f1a6c95540f58c6e19a2078c0f501e2074a9d6c4d907d14eae34d84d523a94ea61b9816503a54e9e6e593a584f2362a9d1c3bb0772091a9adc11126b54e8612892b8a527078412886a302be4a4c9cfc339273b1ee43e35337a66e0e729cdc5a104e14e668d28292a72f078494953958bfa18aa9c9c1dd237e1cac8d187c506fd4e460ac84d723854c6e418931aa62b075c39484dd26294e3e06181d7271b4be49c5d12501b14e260888641036a1ecc17447778eee03629c3c03b01714de69bc816b05754e160258208a7070a7c0e48302a6f345fc9bc82bca70316a4139537f8d361b0a9bec2cb1df14dee381864d0ca647a426353798c0a131a8abc70322ae0bfa9b4c4db26d14dde20d87fd8ffa20a29bac0b706c14dce17d864d05814dc61549180a6df0aa419b536d81d60aea9b5c12309294da68ea926524a94d9e08c8494a6cb136c8ff536389fa4d8693286c08f6b0ba43da887a9873030c0608c38a5571c7c955535f855240f29aec399072e13129adc64105d14d661f7935782de13229aac71d03ae16d49a9c0a124894d46088864124954d3e03380daa4e749cc06d534d86360e1c9a5c6fb0dfa4cf29a4c87503054b963b887bea3ff16d438f925525ca20a437591fea68f00fc05c476d89be1db29a2c26122194d0e15382fea683056425c5303883a106c2a8930307d14cfe1fb84caa67b082c15281c906014cee0ad8336a6731f741ce52cd84ba012c3a1879481fb03f496653378af61cf43ea53358b664512125c1ff0ade092a999c03d00a60092998d26509f94cbe2a0862aa65b045c0a4532b83c24a22994c50d0a3a18aa95dc27104da16ac95d53279022209a992c81b10494c8e3b887cca643030c06c52f382ae4bca98fc16102c600923bbc7650eed4c760ff83008ff3206c3fc531b9092) (ReplayFast.packedGroup 6 0x361c16482cf1b8251d46dd4d5d8aa2154c6ae8dc128fa15342a985511d0636fc8d880170ade1c247218d609d07154427b92391bd137161618d869b73005c15f4d5d9aba126403381cd037e36e407d81469b7315bc2a9855128d535762a885531b8a36e4a3c85510aa63574a3d8d149b8313dca394d5d8aa2154c6e28db902763574a3f8e8323de11446e04db98aa2154c0e684f70e1a36eca408d1523f235846c382c31a4e48e4180878d1b7147e603380fb23f151fe2a88553076e51fc6dd8d27059e361a693c5510aa615bc3848d611a4e361c16191771c4552061688d86a8ff51e41db85510aa651ec68a86830a9218ac2fe8e2328fb0b246c3547b85aa361aa3cc13b1ac151de6df94758476015c9c254739c4648e46dc4dc189ee370491c8e7a9a0b13dc682923919e551ae6b080eb0e12390e8ba8d269b7713dc72192391b75349e27b8d26a8cf08ec8f84d8789ee361aa2bc08b04e1387e2a28e1ea2971c242068d2e8fd31d4c3f44e0d89ea02341f94def857e0d223c0c781168933e600d81068e131c246b04cdb8096452a384c70928d60fd41fb94668f03336c2698ce08e131c246b08d8d1a7e00c470385311bde383413f8cf90b2602043c04cf999ce45c41188cf9026e377a69fc4f51a7d4c2698491068f0313d43c187810eb6210405385bb02ea515a8b8c53122e151c62989106a8b3067427a94589b3b16841394d878aa615446c392391b3951be0f0872d06fe461c918546d8db618b2384c7091ac1359ea368d669abb13dc2a985511aba48e46b7546d8596356a384c7091c0651b41e3943728de110422b8eaaa8df3ad42258e9ea8db380c3848de5286e11242308eaaa8d750dc6fa5467a672380aa32c0c303be4b7e96f80da9d0713dc2a985511b7a48e472e4e7f896612c49254dc589ee370c91c8e7e9a2b13dc6e492391d151d3e14285ca8e13026c70391ef0e121d3c1c7808128ca3a8c736852f0066104ca3384431d5e0f5468a839d0fa61f743ef878528d60fa421384290a121cdc2a88dc51d0551ae2a2858d1b5208cc88382770db2172aa34c33b28b9371627b92391b8a0f040258d14a8cf07ac6d454659d2e4ce62248de49d2f47bc6fa4e8f8066029c3ae93389cc316842e5474fa3de3a3c74b84491cc11c268f78e07080a0f1c1e583b50e123a3c74984411d2d1c268f78e030e1211046fe47099d52342c73d852b004e0134a32874f0fde1c223a7c74f00e11c263ac8708a8cb08cc6d0470990821c2267ac0eb05811c2604085930e120fa467a946384fe368267ac08119e94fb62fe93eca8c34854336405980b246c28a8d15107d1458e29a9162a8bf025c2d583f2a8bb03aca2dc5fd0581516636d84eaa8af1ae42755455802a02e2a29c33b06c1514619d835ea61b0324986544f895618a2a26c1db2897510427f544989ee13d42678ccaa73303242eb9398a88f1cac2e981dd288b4a0c1bf54438e524954a20d2750bcd50fe3ac873ea78b1a8c9e29370a87b1cac1be5283a5061f2aa1dc753284d50e62218d45286f13dc27a9434a3df17ec8f7543581da10e2a19c399235534fe36e819d09d5349e69f92391a4d1b1638f86c4a5df1c8434d92eea863079c1958386a85f13b426d861510fa4854334542d86420c02a14c663045615ea103c051040d50962b09384a8470cec17682baa82b1aa426154118a2e08729fcc2710a2a086a9f9d307220d4fc604080a2a7df050409781d2a7db0cec16053e781020f9a9d8c551275b01341d443e78b260f9a9d3c59504fa476a9c2c2ed04394b862a99384a2e715442bd4ec985da0afa73ac653276139660408593225e0f9a72ac03100563b2225ec4bd23ed38ee0a38241029138ce34191c69c2b15042fd867f0c5537ae36d83629ba715143164db58a7a00e41ce4cff8ea233fa6d8c5950b75365634186289aff1c9c334837f1ad31f3c4324d598e4e0dfa67dccfb1b2a0dcc1ba936d057a35642fe84671b6134ce1b98375280134a600d82ba9a330dcc1ba936c99ff012c0384cfb86e60dd49b68d5f06e60dd416a82bd0bfa383a673c27f220d1c2604084af07d107f60fe8dd9284a36d236bd1730b6d07f60fe84070dae38546c58db5044208cc68c46d79c2a1b5c6998d8b0a62441c3be87830f021f7c3ad88410e121b5c0fe8d331b1638542988d2d07ea100c6f58ce71bfd33d605384d92271339e89c859327591c26704840503f91b5e0fe839b1b1636d467387091a5107f60fe86d71a5a339e6da82771c4a4e9a36bcd331b1638542988db5282a1b5c11991070f061d443ed8e75284e396236bc1fd1a66362c70a85311b6a0dcc1ba837719f6441c36b82210462085c10c93e719ce005428a8cff04ea0e7467a87dd0fae165403f875d10824fba67dcd331b16385429887830fb60e746f041fd9bc207f46998d8b1c2a14c467d823325c239d267dc1fd1a66362c70a85311b6a33ec88382211a334f9c67b4cfb9b16385429893f88daf362c70a853119f636d488382210dae4f9c68c41fd9b1636d41ba837703fa015c10f85152846362c70a853119f636d436b8e0883fb34cc6f08db504ee38946c58e150a620e740fe8cf504f6103468c41fd8fba1e146da82771c4a34cc6c58e150a6233eca0a82331afe374c36b827b03f934a66da82771c4a362c694827b1ad11c2620883fd0e12))) (q (q (ReplayFast.packedGroup 6 0x3a5c7a154bfa5c6074aa5ed14123b50eb62ac83aca97705c40b4843ca923048c180537f8a92104a75fc0391d7d081e2ac8206a69303cca48418782b24d249bf4185830a068c0c354b982ae48860809220a96f2d6c0ab9220a96b36a431454b3865618a2a58c4df25f2467c0c354af8e3e1db2a56d239234e0a7aa55c6fd259d52a6000839ca94f0c4462b54a5971e0c3c5b954a380be0872a50c12b03a51f9e04487e6a93f477c181549d89c61b7aa4dc17106915266031821aa913017ca44549786fe35a433654958c7246c2971c1c325c60a7aa49c17102ce0d92a48c33d0581523e30582d8a91b1c6c30b8668a8ab002ca2a439f873e152aa40d48117aa0c1c5f74f89859a3e22a45c7510f291f9e0c680b88f171e2c3f3917aa9130bcc10e5487805a458a982c1e1260952160148edca5c70d0404992e2a9070d04139548186160c545e5547f869e0b02982c72d260a440287dc65f21f5518600d80b88f1351842804759841650823a6c7590f1102a631c866c814b02a400180a480df00b4037874d10ad51f690a8500a8f70a642ee54798c3e186c608547781de0afaa3ac59322c536e61768db9270951ce14c826ea8d7058407c53378a5e4cda3cbc38f0f2d4d169ee9344a71313c49c44863893e218a8d4c27d23513a8e0ee8ea29a9b133c6a6546980660e728d8c71b23614ebe26893ae8e9317543a45449a76e42229e4c1db27914b0639592c0a58b07749625179893e45e284bc55b212d38c60ef8e3099e3134c6784ce78062339aa1cc4db289150c629a9138a8330dbca0c542d83ba4bea944c1df251149f626b927c90ff135c43f487d89da21f212dc27d04b5084608f8210a2e300ac8b852e1845a4b82a10c1172859395601c8e54a5fb076497e52f983b64be2428c1ef10a1447e27a911ea82f0d841b381650691500e297885684b701fc2ca825aa7834b8c136536b833a041a921cf1f020d4816329936aa3c3156c2ae8716a3631284a1751ab8c720ba28a5c4ff0ffa1072863c167098d42960e081b90341168e2d183f2a12f166c29f852682431c4c38584f7024212547c2c05d03a5084610883009ecb019c9dd8eaf846a4f02751c37b234a17c274bce97214a0b547b24e9785960b247c24e93a18e0b2c84b4e6d83fa089467b4e53a3da441410e4e51a61e0b02722c1110c820c1c154848124864d6a675c49f19d5390e21084d71eed38fe15482da9c6303049c5925490df1cb44374e1d8b6a1c742f24e178186174c20e4e0d811609ca6e2c6fd0e0a1b7a6dfc72f0d1136a639994309b0f174ca214d2b888e117c22e8d2b1ced33c60ac8cf09a9b126c436932509f534160ef93ce99e3076c0c14ceb8e4a03d23c2c82f0f9e44022c6c2d5059a364211dcceb0b1a47bc3c2823b1a923a7c201856f0e121134757423b99e21e142c6856f047603ec38484031a9908ee2c684031ac233ac2c68cf1073636ec11d8da899e311043c2858d23de33ac2b78d450e120f2c6df4785880e16366758d05071a01642b78cf10a5e37143848d61229650dc6c387851a9236947598e9f1c5607ac01c85f524ba16342c98e0d1d251e162b78dc51ac21c2467894391b0e15bc6e28d61286e33ac682914b19e214bc1c683a300b20f6c1fd8e311c3a07ac01c839d0fa61f743ea87850e7a04dc71f8e430462391c7228e171ca6164ca0b4e4380b213dc90c91e09c7f1bfc0df8221220e0e1c13b94029c631c1c0e383491bab06640458283268d361e6758cf10ade37148a58d6128ba36dc3c682ed286e361c6ea84431c8d37562b78ceb19e237146b0914b286e36dc3c682ed28ba361c6ea8e1d888636826eac6630a5e016401c8231266d361e2978da51d66393401c8231073a1f743c2910704f60cec6ea4d55863a0522678cceb1a0a0e8c2b78cf107b534ae8f78e6499e333c411d8d9899e333ac7348d051ac23664a1b8e6508e634141d1856f07b639a437f84f70e1a15bc09b86911c7e198c118807b174533ae67583c71bc933ae70e8d871c6233c41ea8cea99e314bc2b7802d1b8a1c246b0914b1a4a3554a109107058609ec69894691a5533ae2b78ceb19e20b3c3844e319c3a08c47184e1d9c3a377a718cd871a4a15bc6e287089b0f3a5c6c38e1d827637146b04d879b8a11246b0803f1c3a516472882c31b0e38c270ed4591b5108ee38a81d105aa0b3c1648e1d1b92395c71c80570476349e17693850a2e349a70ec2c9059e0f2c6de8e3f1c3a08ec2fe871103a2015c1768217057a0cec8864dc59a0a37148d88e4323de0b3c7518e651c7e39b422381431cd13a8e8f7845d08c6114474f8ea31c66391a736d1ef006a14c47328d03089a08cc8a28e6d0cae471a721d1b11b8a390c16a8e769c8746c46e280fb09ee13d42339205073246ac72151b19b8a46c46cc84671b6546c68d891f9a3de36828d8cdc51d7711446cc4dc588060f1c6e24e839b66390e1648e389b8b37148f78e431d76117c7574e4388ca116475a4dc59b8a37a622c844d1d3d371675184471d5d370620383da9b7f03ec6ddc1cd037e051a6c3c1991abb03ac0834d059a0a37a2693c2bd06760a8a682c4f7247236da02cc54d0aa615446ae8d0500b2361c6b08d271b82371409b8dba9a4f15342a985511aba341402c8d871b7e349c6dd4dbf80b251da6c3c5530aa23574682854d1b7e) (ReplayFast.packedGroup 6 0x172a174c7c90f8a1ebc3db955b05d1527e091920522aa5264a4f55af822e0c0a11dc23b1c0d4afe39592bf06f95136394944cab4b0e54ad252078532481aad6c7290e3e32d2ad5c4dd099e2c9266accd519c2136459e55a989ba133c59b55a7974e2ec426c8ae895cf137457354698a6a51a28bcc4cf22f14a662d292989fab14f47ea55858b5e5612a9cc7232a714b562eb92d4a8e71694a394ce78a6e339a273c6a909cd52463299490a93315aca4c4e7f89de39fa8ecd56723b154beab3952eab035604a6150b99fd2088c7d34ff3a1723ed41138ff2a007089c7ee4f8da00608c41158f8ca0073f3c1119002ab4b158c29351158e4a13f2330d5730cc2198c8454f15a22a43fc78a82791e51568eac9845b08ba3d72ad0c55b0bb95676440922f08ba110c7be558f9f4641f41138fe4a40f015cace5203ab1e481c901559fab3e3d742308f4eab3f1194231905c96fb05640ab8b7c9f733ee4186831918cd51ee2b28218a4ef1ca493b85e4a5331594a3d528583c24a1287fd11504f63c527fad0891dee08cc7d44f6b9ed64a627dcccaf062231527c7c1e103b62b827c5cb4f260a2d5a7b5c8552ae93da6223845921e53d9e22f8457088a3dda77fcf0d1e7205ec7d24ae7899e2b9a772cf671ed6113c7b44ee1845e3b82771c40f0dbd3b7e29d908c9db714c487f4ed79f163b8c76f8ed704563b6a771cee30462088c7724ee39dc63bfa7c5cf8b046a08a41178f8e9f173fd47c5822d1f713fd611982251fe93f5629a852f1fa9437629885370a7a4372acec56504353b8e1138ee2a43b487429d853d20b9566eacd846708a242d2acdd0ad08a6429aaccc27b1e91565e808827b20fd565684084671ea9564e82e905508be3d3aac6d25f1dea563476c525fab26497c7c35593846608947f455919dea08c476c558fa406114c2339052ab1b08cc1138ee09dcf3bdc76c827b1dcd562e7788fe5044a3e8aac4cef11f4608cc83e544b8e52512a806c5932019561e890814c9fc301340258fe0aa87181caa14ed3806a3b4aac2c53521bd560e8408fa305a2411a80acfa7202a09ec8445009a01209ec7cd500b9f3a09ec80555818e525102941c72b25064a6a389c7130e2255fe0788438aafb3ddc2278f70aaf71cac1bf5579a0aa55de75f8fa2aaeb1cac2f25207a40e3d4a93ad2750bc555ce823907d0cbe4202ab8c72925d155be0f0956d8e5a14048c39396aad71dc40be556990aa4a62ab3c39507260f6aab2c69b02b2136425c51fba5f247ec979556383ae1334a7e52e5a3024b949c855618f5638fa39dc73d0e7550be392942eaabf185ca3ec725093e51f4675555d8382072404c9120aa7b0a2c38987110b4a09d4a9e808f03a546ae8d5955b83560cdaaacc33b0515555e03d8242aaab185425084db26c5499693291e2aaa735a4a465551a3be39d2104c05104111db63948c270eda3132aa7c0c3018230daaa6c6170e36077418a885f2a9735a407a55498d3631caaa3c4d1164955160f08500aa33211c35e52418e261c44a8c9241043d1e263928637093e1e22aa1c0f7087930661838c189d7f14f475f43ad80a20eb2aa0c71f2295525e0ec949690d321a40384aa18c6e2a82a9fc59322d94cc626f93308f7b213c3de553d812654daa9dc5fd057d54e639287271959525e3939496aa33017ca8c55378b4a09d2a9ac4d7194954b6285952caa672cb42698caa8f531ea43e3553183e60a2aa97d1d90ac60f6aa96c50d0bb954ae29a806eaa331c4c38287110dfa5462a94c089010e074aa93c041017152fe389871105320a6ca5f51658e261c44a8794d522c95496005800d019d548e079833d057554862d28270aa3f0aa49ad551d8126074aa60d2752981546e2539366aa3347b410f54b183b652c2a8bc4a7233153c631b94f0aa2b070c1a449cb83e607d44f8949b13954f162b793c4aa270aa419a551182b206d28a9c4d302b2454a7d9c4df1f664f2288cd11926e1543e2d2826ea70707cc0f881f52705543610093caaa171ffc3e6550983b20dfaa83c4a723a554160ef8500aa07128426e9501862a51baa7fc5170a3a177208fc2ff05fa047c10d487589c221d2a7ec157238553ee3db9370a9f3166c2e554f783e207d417e54f58b4a515a335d2150cd553ce1de9154a9e34f8434e886b0d81487e395921ea9d31bf4385858929d153be1cc8395091d4d360fa83990c0e149a18dc31b269a082c41054ed92e625d4293496b92d225ac29354eb8dfa1c2c08c84a90d1217ec24940a9861e02a27d7c2cd1f5d1b8e351815f097119be2fd862a8cd719bc371866aa9d30cb42558690a9cf059c0d054e580f60932a71c0cf03a5535e30b872529ad53860ed8a58a9bf138c26454d9855218e416c94df0f4e06aca6c54df85b21e9c3d487b710b60cdc3708666a9bb187ca6dc10108d553663d691aaa9af13e4413882510ba211c33486e923c5532624a94c9091d5356047827090eb1b0443a8180a6634cc49ed44e789ce4a92a1fd43f014d534e3928500a9a3048c18146c5a6621b12a67c7250c2e4efaa66c11109014efe26f93bf25f14f160338246a43f0db49e24fd7a43e13fa7d9d19f09f93d0e3928bb29d2f3a5c7a18fd7059a0b547d954cb8e3e136c27e54c9823a10f2a63c4c9098605ac8f354c5908e216aa61c7290a01530639484f89e87)) (q (ReplayFast.packedGroup 6 0x139427f92771b0e23cc41188250b6615cc9c791fb27c2211c8d485ed23a95a3eb47961513e55a3eb478a03116e27ac1c9839513f65a541ed856f099e361ab4ac4ab1416133c2bc8d86ad1f280c45b89eb0186019cb478a0f13f658544f9969383be036c3b28829099e4952b0ac39707321aa4b0a569189ca5a0ab47c067140627ac682cd0513f55a364e6869b25a227ca682c0c303be036c3b2882924aa341497c84cd13e65a0c479568ba1d6435422790f6ad1302dc2095687892e2892b42c25125b55a0e0b3935ca5b74f3496d930ca73b4e748c05681a8b6477c0799148a65b0c9499653a983c64ea2ad3c31d070d539e0f194e695cf2b9cad354938e2e12fc301c60308794716a498345238959fea0f8412acfb0c7490b567ba2b20682b3ccadf15de1e9c56e567797ba1e9c5e8567583b6134c7eb52ab89be076c95556738b520d0c13a459b8b36167438b54e3aa52538a7b1c54526253d067c08f4105963d8ab38c5c70b86149ab37c6fb070d59b63978690acd74e041c287169f93138c8a44fbf9f7e3f242288f40acd30474b3150dd8d221cbc3164fd58bf610f27e2c70b0dfa1a427e1d0dd1faa3f142958fc2a1f7188431185269f9f3f3c32f8fd0a1f343ec87c56318e6658c2641c7a71905599e0f195cb029142b6250849b1745429e8538445215959967b984571ee1598e3238492acbb1684b2e5661806e0e72219c395075e047424984330a4d597e1469498acbb3674137808f0549596e08c86470952124ab2cc69f2579595e0ac9640acab076c26984fe850f16841438e0ca9a7077ca695653822e528aa68c65329a1594681f82c91eb9358e6b193a6ac9f079cadc564d8d660d229e3c2a926e24f1c9ad54298aa650a2b25c04b2c9510ae02683910e721cdc21593f4ac9708a403856498a9218b2b22c4ab260d544606181d906d213ccabd94470f9a5444b2255e18c925782b23c49d0cd959163e5884f0f9a1ffc3b3872b03ba578c2e980c30a56106c06c8593014202742dd912d07d1590e26e886ea54f077405092a68307055c0c15551aaa24572b20c1db09a646dc99284b8ac07143428e862ca62717ec316524d89ee4c4a31fc7b709be1a740ab92f327c24f6c8dd93c90c7a18fc8d4433582ae0cd20d3cf1f020e04a492640dd807a580a06bc0d7034e0372aebc7230f921f2c42e884f2bae19b20e5c1bd0396051ab1fc4fd08de202e4058824ac7b030c9ef5273818649cc70b44bb89fe4c9425d539fa536055c9cf41878b6a061ab1dc2cd1f5509b6ada9256823f09b4137801b023d58e628585170c5949d693a9254aa3b09b4047951cac6f0c648805635840203042ea85f125b6036ab19c223044a3baa770cee11fb958c618f86490d2158be2ea962d8e525104aef559b8e524c5caef52dd83ae4b72772d59b1dc9047e28a851d0582047ab15c57f0b0a149ab14c5150a1a162ab13c5190a22162ab12c51b0a26162a983c07b02951b5e29b86d719cd46ae0f7807f0e6d216623993f48d8b1c7c36247ad8a6208cc8b8930722e51e9e18582a90c721a7438d86170f5a1e9c42c886b1c7e523422c86c08f5b1eb43db91aaaac355843dd562389be076c9b15187abbe461cabd534189aa21b295ec4d72681206e26b9391257a21b2407c81b101d58861bb85db0e2d4a3e0ed928eac3f17ec8e9561d807a041ab0bc4e30c5105be0b79616ac370464b0cc1e3028d585e0b58024a5a305c4968561589c6130a356c6ad0d62149ab09c55d0c96149a001c4f309de000ab08c4611d59583e40b84a2ac1b1f84a07560b806658143f5839c87d713cc27780850b320faab04c4f309de13b465e40038fc61ce43f787d307ca000c1ce560589e613bcb02560789e613bc2c983e2a81f13cc278940eac0b02041f2560381da00920adc04d074d020e8a0808304ba056c39b43e98b260fa271bc04b1c6d58062e984dd28994c9e25495d28907530c9938482abff137c94455fd86ea192438b5105a20a087aafdc64f09294e061a19380abf34c3c15e55f78c3e186c52646038c0617fc38b55f58c961c5c3018496abe7158410e52e585524b92a62d4c523c557c62fc85f70e2d57be34091c6aa970774393954b06fd57b60eb80a1030557ae3558348abd31a6c26a86bca6a7075c9a952718e3e136c30f869d26c213e2726c0c924e139267268e4903a5579e2eb82010be1579632286430a4d578e2e985e4a7a707749e950bda16242f422790a8abc30c9495753d3a7a6036aaeec57d2bb9532635486a50e0612946df862329920ebc8c955df8e525412aeec5832325576e39786deabb31c8ca8288271052217442786652baf1bc42f355d58c4236faae9c647092942e6840908708aa4172801d003217208c41158f86aba3159c38b55c78c36571aae7d1cf0341573688f86a91b061b7aae5c10502060ddc91b81d302c64baaae4d3dd004a48dc02b82a4ab8f187c5db55c583ba3daaae1c3970726104aae0c321221556fe0ee9116a80f13cc1b785d7280e0a52adec5cb082556ee9e980d8ab73045c0a24dcf8a8a373c2e555a38bf610daacac5d51061564ead195952b254a9e95380dc81ab07749e980d4ab3f567c82b908708ce3d5aadbc46320a556d628585150b95400e82590031f3156ce83a905908a23d62ad8d05720e611447ab418783ae02840c3555b8b3a) (q (ReplayFast.packedGroup 6 0x254c4b0c1d70a46008c6d482c112c225bc4e289c9135e1c6c4bac69d124525be0f3831d022e59bc17f496180460e5c1cc815102b2055c4ea89af09960c7408b915692a725841a5839707320db44a9815102b2055c4ea89e313a2132c6d4869513be1c6c31c91e310d620c42e989dc92c313b42798a1692a70d2c0eb8953105e21946d48961021204444b789131b521e9c97c8a4092df0e541cc89e313be274c1858639291a1264248496186da1d1c3b591c292a70db41a581d70eea04444a9891292bb1c2c15049539b524b9c4e987a71455244e9738a2c919f17840eb85230a22147c28c83950732233c4ae897b09e6030c489831b12960db44b592f91046254c3a3810902224b3c4b086fb092d254e1cb839902b2055c4b392d112a5244e2f088cf12f6133429185110a3e14644b5891312ba030c0eb8393072a4be4414876512de361c2bc934f095625d2467c5e1014205d400f80130172075c26685110a3e172c4678f290b6a288406180d90eca20a492a8a44919f028450d8a4b271e28fa0c3ca3f148a28c438e8186911317b423e88cf0bc21cc496786b9099a0d3c87884e3111225bc51a8a1b01424f349368cf0911313b40eb83890e524b2c92a888912ba259c4a989131046030c2e98d8702b21a8c1b5883124ee15dc2b987f92c8217bca9f50f183ae148c288851f0a3225ac50b89d90142030c0ab92b6a1b31cc492748cf86b217b2455c9bf1cea28922f0c8c5119217846d488ca8c7f22ac73a88bc8bc34364457836b0e5213342f0889b03b622ec27f8825108e467441588230ba613cc146838921e2227c18d88ab0c7e18e4467883509c61a8c46050d98bc2436444d50f18af2513286cc399072e4b4446081592441228e39284f9093e4b9c45e45e189d2144400f851f06ae0d3445185cb04e6067c78a447d8bda11f46d488bb1192174c2798393072e232c39190d90ade589c18d88ab21fa43c41b686391062208c42488c500f617842d792e7064e4b3c0a58413117a472c3988199093e4d74467969b09f1436646588c9117643642bc889f06364464878c8c50932232c39184f311560db42e9863921fa20c441190f109f1446603d9566a1fb0e5c1cc869509862304351869b115e0d3c46750f1a232231286cc8c50a4614441c98399223243c486c844f0c5643f288cc4dd099e1dbe44d9683118111f62f6876f08f925064a08a410e52291a4a0c7230e4a28fa3b7c3570a22147c1ad85cb0a460e4c1cb862d0ede066420948f782760f6a3b7c3932b3d11f62f6801f002611f404d80b9069623dc88c92910ede0d647e98da912813f4e7e98a449283589c4a08a4b149a15e4841476fad361dba948c2832d0d1dbe0eb876f030627649c789d08edf075c3b7919d0eca209497c9321142d44661a5809b22324a449e4835913c54f2697c8825233a4f24678969ca5230c6c0ab94af2d32134c67892910ed61edc9b889c2ad330e5c1cc835914764b3c37c84c2a2330c6c0eb834b013627644df8359148a5a640c1876b0f6e0aa49e848f7803e004c23e80b911ee0d2c18d88e911da44641ac87a7121523de23e809b11ee24142e988d712021ca49e6876710a6179c2bc91199b52241a23ed5c3223211f448588f70b5e24142e9871d0bca214c415890103be5a5c27f447d83ae4464ae185af0a22147c2e5834b050a5a1cb4f96a308f95a1e1cb839926ba130c0e18705221911f60eb83950732285c52289d909e6030c2e9871d06d6055c2f2885310921ffc0da93e11c2e0424318847d2d0d5a8eb518a21275e284ab51c5d324ee137c7e9c4d314753ec67e98fb1058e3eda88cd1192b861724b50852300461b64a3f96a32d4e259c26b96a9a072421c1658fa4ad4f0284b52cf2b1e2e0b2c78656a3872e0e6446f88d711fa07dc7d28f9f095e3e82b50c39707325052b4ec9d502a24d72adec5d32ae144661c9839708264464288851f2b79446688c834b2d3a2414b4fc9dd149652bc51f569d8b92570a88cc31b07260e5c88c84132d3a172448589c903ae36a41938a4d0616291403d92e7049a28b42b78788ad3b144428f95c32b7b172c9edc731259d4466288851f07260e5c35c95bd07260e5c1cc84130b5e5a6488c935d0986070c3828285221944661a5871d06365a740eb969f146227644df911927b55a7e27f8825108e4f6c9d789d4ad3b240447e81df275d5a661a59698ad375a6c26c84df14615a6e48084d111f95a6618d9699120223b447484d10f4e23f4483935d036e4ef2b4cc4d909be28c44ec89bf26ba1e9c0db93bd14815a5e27084db12015a5639b874b00e11fe695187f910595a4e08c8490ad1f1294682c64729dd26ce1ca83990c7218dc4d98e7513dd27aeb4189f29247040430f88748bdb17b450189eb116e341403389232d1e16242559566ad1f27ec39481df0ba622341c48a0b25ce27bc31b849f0a024ddc4138823105220443fb87651c2e4f340268081004e01c43a584258e6e04342128480a5cf0e541cc91d58232129c2484d0593d6280c45b91d51a0a283a8eac8b7140627ac4fd961513e6030cb4945ed916e5a3c5078a0313d6030c1468393072a27ec0ef85ed13e64f3c26896951052361c3b2934e8bdb077c2e98393072e17b4b4188f3271e137c04d92e724ed17b61cc839725a2273434e81df0e3a174c2798389099a) (ReplayFast.packedGroup 6 0x229e4d182a711920b2416589eb13de229c36d891a93df01bc4f781371f0127ae46482c9134627cc4f583930732443c85b49f387260e647b78f7508923dfa4f5c13700dd268e16188c8925b13c4277842c9237148c288892c920b36a435e48219f46148c01185110a3e14641cb891b10420d541ae835b09ce13a4160896b12ce1af44d182c3099e51ba410c5230a2218b40378821026e241248dc523004614440098107123624b631689049237004c0118107120a585403785230046144400f8393072e1b6436d862b08264e1c1a982c1246636a4682806f0032146403d83d7043a563c48d89331f1e24b46a6892a9043148c0118393072e27ac16882c3214643a486b82c11b6a0cc419d87d3104240aa4f5c52300460e4c1cb89ef21520b046da833106761f4c8a089ea93df457c84749eba15e473480f49cd864a0afa4e1c0230026041a4acc06f073225624d1c3970732427c84e84af2135256685881371ee92326011839300260e648fa8fbf020e06747e648a78046004c9b54821a2824732037c393072a0f6c0378ef11f46088400c8519045e08948238fe510424e1481b48218a32463c25ac2cb210102a62e98a1c80df0e541c983db139a16242b78399128201bc51f88c9148e54140ef882710ba12d405489c31cea28a418a8788896b0e541c983db119216244a08a1b147e5414414876510461fdc8d1847d13464c441c983991de2415483893cd261a166425a907f0812112483d44b58a6a09f42db916110ad01be1ca839307b627342c489410ade01bc25a847d114e264c4ac899e896b0e544e690631de201341c9905507b616244a0856f104212d445d88c52a56174c0f095709043287452085d3250912d60378395139a418c778804d072641541ed856f1042285c25a830f288d208601695d90a7238b225aca17133e26fca23820b060a2084884406f872a27348318ef1009a0e4c82a83db0b1225042b785d50bce213442e84b5119601bc4f585390cc912d62b785d50bce21248d1839720d60e648388dfb1bee148c288851f0a3258bc8df8a4113de25ac12889d925a228c425a91470c6218dca778a2493df0e4c82a82772aed27ae318863729de22f24e6c39507260f6c2b78933113e24dc4c7892693671c0c37c868c931f1ca44acd5df0ba65102104c559041124161c98399245e435c479cf8108a243ba45bc9c91cea28b23b7c4cd09be13443b7488d813620b62d790fe8d7b27ec35e8a0f111a5a844f9882d013611f4501898f116e03040ef8e3101b2134c3af88f3234602dc8df895904a22732446c82d0136280c45b847d131e133471889fa905b27ec50188b708fa263c4d984cd1c621af4507882d09c627ca416c8b708fa280c0ef898f0baa133493b89050e52495498b86bd288614ac72c8823234617c42a991bf0b2a2064507888d071213a48b688f30d3e20b24e6c355139926ce50186bd141e5a84ae189f30b5e133c4d94905916e077c501872908fa263c2ea80c10d7a283c4468389099a49dc92a94432296208c41493170a5615448d187f710321d948df92a301b601fc2cc802722da16ec27484e3107a23cc4f9842b2cb1235e24c959c8d7b235c47989ef09ca27cc4f589fb0e3e22dc0ef84ff10521d9441187b7234611f44c780c10d7a282c29984ed11ae24141b78389140617542da85b11c624bd48df80db106217c4013804b05ca46046b149ef8d7a27bc4f5c9fb11ae23cc26684d113d5282e4fd871f120a22dc0ef936109fd27be2d789fb0e3e11f44c795c3013622dc060896183be4e2c27f46bd93f6235c4798a0b2d0627cc26889610e3e13b4482847d131e0dbc4f78835106220ac3e1886b09fe13e435e81a3088a12e24f7c9fb11ae23cc505968313e6134438f89050c6227bc93384f8941727ec38f8905099a282c30f86bc941713344b089fb0e3e13b4482847d131e0dbc439886b105620c427c863113df126424d94ef13dd26ce23e898f0baa22dc4bac1df24ed235e46b89fa8d8713343614905872e0e6434e968c91af258446b8a0b0e3626cc23e898f06de0e5c1cc84ed03b6137c48284fd104620ac41a93e12d19258623e898f0baa280a482c49f25ce27ba46bc9fb03b61c7c1cb839911ae4b444e688df82ae25d246bc9fb13e62224b4789ee9113137c0ed871f093649f499284fc8c4f23b448587a711d117b619d896e8bc35a6c7e9890a88fb17b423e88890bc2189c27485110a4618b41c98399033a480a313c52305c2008c15f80190a32237c10e88d70612189c8018fdd1f320f5cb194627920a235c6d489072c4e189c2bc958d0db604dc74b46279216235c48285230a22241cb1386270af2185c84548df864e133400f851f00262584485834f06b21b7413988df12f702e478a496192020e640f38387277a1bec483830b29ae126424f91d311f1178644485ed0bc211f24a5c0c30ba615e493745e18bc225844a5897a99e3172c78a4a4b85ea08724a5c5110a3e0d5c2e585230046007c28f819f069a09cc1608f1512de252a4bdc523004623a44bd89dd86962716160896e92f7241448584cd11be47fc48049618e620d6c47481e72b4d233e467835b120d233e291802306b623a4a3f9232911317b423e8889119d254e2c49566919f233c1a585e112a6030c51089d11b5225843d38a1c92a7233c1a585e1099a))))) (q (q (q (ReplayFast.packedGroup 6 0x24ac0548637104e2174392881108fe19942a88823103212040d584b90d3e12dc2cb880d071211ac23480370a5e0e743e985090202221230ec625148a18940d283970732187426a8f2c8c6b0e5c1cc8a028c3b02a430a871b0c4a187427981a512560e5c1cc89d91f0222ac9688a310d361b04438886b10ba33aca4685d7133e0c5423e4625925602a431284db082a20bc3e7882710ba57dc0d2839707323c0435e86350c7e26bc96889bb27ae0d34474463f8c720c2ca464635925602a431284db082a20bc3e78f010d7a148c0118397073218d496889c48c6b24ac054862509b6105441787cf1e021af423e8829109e209442388232bee1c9430e84f30d821ba437586ef0d36261c4ee8a3510f2259a312d5f70a46144431281a5015224ac1ca83970732278c9688a3b099e1054413885d116e0c2c18a89c90d7a39d4516834d084213ac879461d8152187430a8a208c3b0694054892b072e0e6451089d1142e1c6c96884ed09b61054509882710462094415869b1022217440c88472bd218744da86370c4f108424081ab24d5187638d892b06da18e433288350bbe286a20ac72509f1069631a861d034a0cc4054852300461054480863f0d7a0b044b78626882b196cb4184148cb7139420ad2e7082918fe34e81e12aa9105620a8635015224ac31f8a25115628c44df8497101e4d0220ac395073239d451180a90c6a1c6c34e85230a220694312836b072e185432d8a25115628c49a084210f86439c8718835082a285a32dc395073239d431fc63f0c6a1a74054955503be22f231fc635015245e434e955503be230231ac1a50c3a242cb4881a5148a069451d80a922f2244a30ec5230a22069431283930732480c0ba89c28a9f13c4a7841a5ac2a06921c0c393072e1724b4441a58152069451f8a3522f24b9c51441a592820694518892b070223f40ed84dd2426109e412919d29f90e064dc892b2a8a20bc3e78380834b25041b580a912560e541cc84ef0d46109c4558df7106220d43e288130f86153c4df8e75144a108495e8481120206941ad86bd062a55ea2a7c4ef128237dc05488ab106a204c495849709774b9c512449788425332213c941084e1a8c277836b015245e4267863f0c72125c41888231145125e2e988ba884f057c351836b03be3534054892b2bbe208c40c81df09de1ae426784bb0972109c24b88910a9e18e441885d31421153e49595df1052213c41181df0712187441885e5288618d42c985750cb645b48c38f0508fa25fa24bc92b2bbe20bc41181df072a0e642a7861d106218c424b81090eea030c4da461d8ba626d22a7c92b2bbe208c0ef86391062174c2ea899308fa0c3c8c34417a28645ca054c907148213b444b892b0712291c4a080a90c3a208c41491a30fee1d9442789df1062105c4d388cb03be46fc9f180c12c5e4bd42ca80db0a56153c2bd8a1d106e4b5439c85090c764fd220bca41148e02a420b8a370c3a208c3fb88290eca213c41787cf08fa287446581e1099e55ecaba93cd0186385ca2180db0a56009c11a914493bf105c51b8a41099e24ac4ef92010d79277e20b8a370d46277c34d834f1499241e1b4836f08fa269a30eca41082e28dc2678941125613e220bc4172d22241a20bca412c2a293426d8399072e4b444ef869d095a291c0548941112e24ac1c48393072a076c9098157104620949b193311f661edc3fb919d0c3a18442da85b125e6489c410807f08a6119c1e990d12192431450e841726053dc680e82cb20593c1e8038f9904f64132782c1df2b353c0618a910093bb148c01189dc99d70e5c1cc883127c21a6c79645e1a00e3e6413c8f18830f178429185110a3e14644b588c5030e24024cbc1df24c1261e1cb839910624f8434d898725a2265a515c6fb255d22ae1ca83990c6e18e44554a2389e213bc51149b5872a0e644da8e75142118fe1ca83990c7d26560ae926a916f1c944958395073219a46758639116d25fe1ca839912fe39d44ca49fb925627bc41049f3aa322092495c49913f624aa4dcc35b0d7924ae515892b1e022912495ca2b13e624ac480802300265a8451884d713713c06495802300265a5c4dc4a2b893628aa682c3092a1928ae512892b11f2008c00984dd1373041c4f9839307323c1c7b88447219d24ae24c8a2b13e634144a98a252d06288c2678f01137224ac1848f05065621bc35e4f0593e60e4c1cc90b3088642aa780c9531256578491a847d062621ba682c9f32d0634144f9849907260e6424d8a310842254c4998f01064a578491a847d0626443c8594f01926627cc00c8519073226fc10e83091e0242cc7e59001026e08947824f0189320e4c1cc845523ea443c7fd8137044a3c02682c9f32d060e4c1cc849b1e0e28c42108f6d08b2433a515cd051455426e2e98f6a9a0b126c682506b843a0a92815c27720233e6475f90409fbb429c22d84432169254e03d89529fa7116c8294fbf865a59127c7c72127a53e061b4836f08fa267a796ca3125a22762794c28b069609d272cc72b0bcd37de2e98a16945728ac2508a249a0b12745204a0f82b259d2505c2251dd1280e4e992d1144527ee1ca83992d2527ce011839300260e644f9936b11ad27ce291851128d9268e4d18fa293df565c7d149eb92024a9c46249a3a02209e4791491b838e1c5a464c27f1e59) (ReplayFast.packedGroup 6 0x4e5c3e687ff08360f7426794df117d224604d93cc911715b40f893dd0e16225c44588b303be2244182807b29d2091c503856f077e1e249b389ec9117222c2b6489783e20f541e98246910b15b446393dd0dfa221496789fe910b15b44428a1885c71a740f0836d09da055c97c84df104621bc3db874705c60cda449c35911a652bc49e489183e2555a445d4ab27b9221606181df03e207cc9ee829f0e16173438281c303924e0c4e08881060a555a440c72d06d2440443793050f9a133424c87ff083a106c1d183dd092a13245138a330c82044473f487f83ea07c40f993dd053e1c14a8a89da90431284a654813abd60d7a407c0c327a51dbe19596248ce7137c995465b8cb628bc26b88fe8cb7137426788fa8b2f077484d456d9342196c2b6898b0ce60dec3e5884f0b2e16bc4c886bd8ba655d22cbc597128a1af4377c1f31e291af64cd856d13162294339865b06f61f343b3809b279a264233dcf5b1f520b2481e46738ada262c0f0899a8ccb0b240be46358b5e54c22cbc5970c69196e2b6898b03e20c5418389a52bc225f231ac9ab0ada262c452899b0c4b136c944461d8a4a144c31645978ada262c4d0835d11c607641a9898313364a6c3e68771035515b60fa81f10ada59f44be456d9b52165c2b689830a4a07d40f989a50c3a0aa43d3830b212a406c7d689ab23920d64849827b1289166615485988c3b0c1419389a10ada260c4d287a7135624542cb85790c3a53622ccc1f5061207dc7d645978b2e26ac39881e7070e165c4d5856d13060c74193897d122a0aa42cc861d83ee0d644a2459983ea3e5a2cbcda90c2e26922b6c34f135607d41a688e30a4a008428980110c5a041c080861f2ca23d12011c1710045148e39693d28a3f0acc1a445198ba60062288c6730cf61c5a25dcfa3088e3e8224bc5530a62089c2bd44818a7a14bc7d3447d8e161bf434443998c8a15b21cbd22f1102235c47943898b2a521a1c0c45b088a433a0c3c45708aa1104869406f89ae138426e8cd880db076c0ec81d71575008e0fa81f30d6a0d2200fc1d903ae22ca00cc72b2889004e1c4892b0a46008c288801f0a3e0e0413b806d002611f435e8271092e3ed480f88a704f6423c1cb947f0b95004e009882f0f9e00641c4943c80db004c41787cf00320e24036832b287a1af2009c06d0732596c1c082770046144428f8013030e05d4240806f0b9658545128a31020e04042048e4280df061c240838102ea09dc00c892b003e147c24b806f13f6019c138847d0e5627aa240c0191256076ca614397871201b449585230046229c85d89cd2141061e1c08397003216d41c48481030e37dc95f448180320e5c38e892b2bbe1dbc27c4397872e0e24036892b148a4c144824397871224ac240839711ca11f49828900872f12041c4892b072e139c1ad86bd260a0d54036852300460b0491983992cb6288c00c8df7133e289451889d9137e11f4320921e89030e0400c838912560e5c24086bd0e564c141be87c50f6e2404273835514624e844ec4481870209dc00f851f051a09c41c4806d0cae148c011832b119e0d6c1a7947f11da0944154901a830f0e0413b8186872b07dc7d143819256125c4104019872a00642408519043a24dc1c0806d09560f5c495958e896f0a0c9c04497895601b2240c06d064a0e2449584ab208d0e06036892b070111a6320849683571374a7e41878d7a11f41cb839903564b44234834d030d11fe11d868a87130e241cac06d0956254a1c4c06d125612ac03780670712227c499893703be1ca40d28926871324ac03684ab00de3e8c11883d720f90e06255806e8357148c288851f0a322764462899f12d628fc96e927f12020d6c52241a581864b7a0bfc5890499043eb198ee081531c7c27e406d8c3a58540d280a91256007c28f8395072e0e6403684e9070205fc44589d913aa22bc1c482730e4a133c0ef92e721ca4384812887d13a6166441388230c6e204440c8481035612e434f810e8727186c18a954a82ff18741aa806d8c3a5854036817f099e137447e417f9202135c518406d815201b40bf84bb118a06944ec861d015224ac1a786bd07260c1430d954a872718740d289d9069e1af40548523004614441c98013073218ac08383151dc905fe495872510fa484c0ef889a80db05fc0368389084202a430e9615146224aca808469869e1af20bfc1a525ce18d497388bd11f2056425b81010976077c05487251052213c412919d10461fdc413880d0c3a1ae4495846f02fe027c0508a291422030c2e985e528ea4a8a1c4c61d2c2a06944ea842125ce274a087c61b10ba2034054892b071211a2036c0a900da209c97388f90c36043a036c8231032209c42e880d10221874b0a80a912560e2431b847f00da224c4808a3110fe4af42cb86e10d3e12dc234c66508d611a42a8852f006e497225bc61b015101b6054861d2c2a01b447e861b104e043e406892b29b501b605487251256209c4088637090206ac41188190046004c1cc84b70972165c34f86250cb6119c036865f021e0f4c0838f78821f24ac1cc806f07ae43b2036c467015218644958827102218dc240810f08fe2174b23855112b2187435c838907320f544e18f771daa1024205802d00da500c7bd8f0b0fa6458c28480a111091a8e0168e2c8cb70e641c990528c4b)) (q (ReplayFast.packedGroup 6 0x249e00995e4924b004cae5491f8026561a48dc0132ab924660099096922f004c9a2491580264baa489c0132309242e00991dc920f004c9994905802644d2480c01322b523f600991b291f7004c8be48f98026464a479c0132261046e009811a91db004c89048d78026448a012c0130049149e00985268c3b07c4ac690030c3a235c09b8f38919f40ec165908a8c3b03ec30e81f5119e3a5c11388e9ac763e5a30ec1f12b1a400c30e86db026e050cac788d711cb3e9422c8f3891af07c4801958d026e239446b81f5044e239e164903a91cb07d40f888e39fb63e1c1648f4691af3ce41138f5891a70d4c1ae88ea919f07d40f888cf1f220b247f748cf83ea07c416a8f88919715e4aeb48c58c3e136c36048c1838a246a44dc1db113522f60ee837e8357076c0d5438188ae0e0245dc5d51cb122de0f09186912352fc448451f82d2147a457c72d2a8922ae7368d8a91531aa4a6f48a7863a593a452c1dd2af5190e32195d491471cb4ad644b7811612da44fc013051a0b8c91b489d83b63f5a44dc71f2661225e18594d88cc30c1433048918b4a4592446c315292d222e38f93be8f2f07bc3cb488586da4e22431c72510c51ef622f8f688acb1594920476f83b24e42087c10f1f0e3e641148ed88ddf08041548fda8adb07d40f894d112be25a429285130a42146c24f856c8c6b4e5c8d28294867318d426f83388c6b23ec26888fe8673136451743378d2a1a6c34e89ca85cb0cdc17283388adb5784a7642e584aa0b92171c2e30ada18d44fb8a3d03ea00740f881f300224f7414f870b0e0a070c9c18349137a275c377840d0ede25a405c835b148616d49af476f85c615b49ee870503e607c414f81c30c6a27dc37783fb0816132451781f50692275c3859383137a0d641ab8a4311fe136415490388ddf0b8c0fa81f303e215b414f81c327ba1c141a489d70e164e0c4de876f12d21bbc1548f168edf0b8c0fa81f303e215b414f81c327ba1c141a489d70e164e0c4de863513ee28f450a835906ae54c452188ff0b5e1c7415495e30f7a4f42377c2e3118618d44fb85130a4207cc13b8f150142172c32dc35b11fd18d62b682e3142a07cc31a93dd1186173451e81dd2c7a22347b5463585c628544b488c303ba28f42e9963d1ed6166604d863485c7221432d889d03be0b8c2cc956d123d196e17186ef0cb61dbc2b7956f05c622cc4f3898f13fd1dbe0f8958d05c61bbc32d81f100ce0f547c693051166279c0ef81a50e5227fa32dc1f10cb60f541eb832b1f1a3fca32dc65b07a63bc47d181f1044a3f92377c8852c4a1bbc17181f503e21dbc48f8939260a0c141879217122d1dbe0f8876f2b1922062bc85e68edf1bbc17181f100ce0f547c693051166279c50381df2a720692377c2e3110a07c4b1285990cb60f54ac74599910a220448782e3110a249444e89350ba6077caef872925d220a42d7876511221bba186c1f503e2485a171c88509da07c4171830d03be16644f3891f018627fc39485d311161dbc03383c11296488c503875f0eca578443f87f7105226c44f692a324aa0db4088864107ba13343a388311cfe054434a84c913e1222eb1283bf10fe126c4f6487f82324c9a3b7c88505c6166448f865b83e256322ccc8850b3224d432d856d12da07d49ee887f0e164e0c4e081f705523e5a32dc56d10fe0d5c4818359295e29222ccc56d061a077c44281f103e61ca444585990ede026c205840d07f6225c44d889f27ba0a7c38280bb0386036426487651052196c92a476f8b32222c18687290ada077c44281f103e6225c44d953127ba0a7c2d785cd01761794429876701b61dbc92f489b92b61dbc0f8925f12960cac4b948978ada07c40f993dd053e1bf40dd83868b33144c29082770ada16642e5830d0e52077c00e81f103e6004478a809b0172102c1fd834d27ba0a7c38585cd0e0a02ec9c19245254a03642da875f13c228e4a7d89c691271ca42e9923f279916661ad859904ee00740f9801112f51666445830d0e52077c24c88850b320d6c47a84dd2595166620285af0186174caf1935310a61d9c3ff92231c2e019c1d183db2c4a0d6c1959183069e239c2cc88ea91170c343948885124a030c2e98881121e222c44985af26a60d6c4694893921e007400886ef06b602e2445c90f26ca24f2440c885069624641ab8892861b0b8c45988c7061a2284289852103e6220467882e311660c3445088810dde1ca42b688b90ba616bc2f2885310560fe418681f106b61b3444c9655117e4b8ca6f488185c622cc18688a1110a227400e8011017210341ad88cd03ee3ea42da88c6861b0d2c456835706b22264a5788cc85c71cb40f088850ada07c40f993dd053e1c2c2e687050176070c0e49383272e1f343e58767109e0b8c96180db0136019c4458a19126a27041868880911707c40f985e71ed615bc2d790ff2b1a54c448742e38ada4f74385938303e607c414f81c301761c142e688b905c6231a442c88b03c22214394856d03e207cc9ee829f0b9a02ec44b92c3272e3dac04d87cd0f9616bc78a8767109e54c44ad9223278a179a44bc56d27ba1c140f981f1053e070c385938301761734445888511720b8e45481f503e60d2445681e1112e233417188991136227c45085b51ed5227e05b9530913716bc20483f9275e132445f4897a656) (q (ReplayFast.packedGroup 6 0x5f44a4408583be1ca41718051260203042ea85e510a61d9c06d80271092468c3ff927709be4ebcab8874909da09dc1ab88d30aae4f8470b817d08ee0822028c0510b6a16bc17184df1c62026c060896b00ce1754a21856f03be1ca497c92f503e254c448740518b6a0b8c2ea80c10e52155c2cc929d05c603042ea81df0b321e8c14a91bf0b6216cc2da872909da07c42b7805110021da406d80d900ce08b4025865b048e221a028c2e3018217542cc87a3052a46fc2d885b30b6a1ca4276836f03d24a1c70b838f010a0144319822d0cb64f34718875f09a21aec41893030c7a18ec104463385c61e8c8df9287010a0e3c06085d5052a154c2b785b10b661ca4276836f03d225ac26886bb0c3a503498188350fda18cc41c465b8f7e0b8c1b781e9004e08b46b193fd0d3a1d5441a808305c916662d885b503be20ac3b387ff279e036c06c8027250e02048a8455791ea279c1ab895a809f16cc2da85d503be030439484ed06de1f343e2882b0ece468caef84ff01b603648df82950d76009c116807f0aa6013c418455585c603fc2ea801d01821ca4276836f2bfe57149ef932b2ade4e5c31a85b50b661aec3e687c50f9620c43b391a3109e155c3e891bf1176009c116807f009f19643ab401d85c603fc2ea88c30182013c00e89f7148657149ef85af0b6a026ca988968803b013c00e80ff05c6290c47f8357069a263c4b4404f803a196c46180ff003a0b8c06085d503e627dc47f95c527be0d742d7809b1e2a25a200fc2e306ae0d344c888a0803b230c07f801d003e075c17180c1009e03643af91a3237e0b8c4b4825113ad013e0508968803f013c1ac80ff13ee0b8c06085d5003d013e0eb80ff003a013c50f89cf0e3a237a027ca4309e6075c17185d506de07d40f8871d13ae055c34e8895009e026ca9885af0e92578c98d88530c62506408482e7060626f2011cf5d1e960b2c79c401fab8a16649ef401d81fe007c19b801d06960d4c4758a0d0e5656fc3e687710edd00764b480ff003e0cdc0eb82e30046028497d8761233a00749c88a38803b00740ba8011017207d40f98664866f05d4171801d03e600444668353069e02e445088b3105a4b0200fc0ff0e3a008c19882e30baa007c19b80c103ae4d54463833982b21a6c49143378e3a0b8c45f88a10d3613642da91bd10f1007e07f871d00460cc417185d506de09dc1a5801f066e22e445f88b309e603240ac869b09b24bbc88b87f90b661f343e287c30ffe468c418926b25aa4c342aa8796866f008c0ba83390e3a008c198888f13e20cdc0ac89228f2f17bc3cb488f85c6030438e85d503d257149ef95bf0b62027404f87cd0f8a1dc43b387ff234603f43e891bf052a012c8ed87950e860e3470b888e91d7008c1a98a3891a723ac46980230696242447783392655240e8ce95ec918f253c01189628feb008c45f84d302b20d2c1a988b3119a1cb443793d705a659d23cec2e306aa0d7427388ad11424a4c45f430d83e207d4a6889ed061a127c1928a0682fb4c4496a930d2bce5034a1d87f481ff03fc48182e3143228f40be8a490e3e231c4ff8357069a25b44ed869d04a24c343ce88471189231e51e8a1902fa292439fc4db265505f6171835b06aa0d744ff89db12da4e5c128939881ff231c51e8a1901fe29240be89ff055b1374995417d85c60d641a7896d13b60284b4240ffa71e137c050932b12da27fc1a594af13b5013e0ab81d709e60b8c060836f03d203643bb875f0ec2468c3db87f7233a4c3472693d12622060c0be8253009e0ab426c80ff0e7e1fbca064665abd6054478686651e2d243e123890e932349fc456498fa4fe275a4c5c5d50031261e476814693071504316497f9ba61a2429f85ca92fb01847c249298b0615f429346bf8e3a185c18a86bf25da50f23c2c0a1258513f626e84db15ca13f45d245ff926a06822d5c0970b5609c227ec4fd173a0d6c5c48b9f099e4caa27ecb9f14e60d6c5c4872d09d213f4adf87cd0ece539c04d93cd172913f61ad8b890bfe1cbc5cf81e109fa13342678b9d2b9a16bc5ca909b174113f61ad8b890bfe2e7c0f0872d0e5e040c08281e30f0a13a4701892909fa20bc3e79101060a0c1c5b783752bc2192491e868d120a069a494c35b17122e7c0f0872d0e5e126427f882f0f9e440418283070d1a19245b745ff89d22e8c30d8103020a078c3c2835b125217fc197813b024e0dd45cf921921ee3ad42678b9d02ce447c354937b26b2074c21d802500b60c0a2ffc35b17120c5430d8785217e17fc88f8b9d099e2e7a2ffc35b17120c5430d878523d210ec2ff8355258e42545bd82a916dd1e165cf878506b62e244be830716de48cc1aa945c92fb360c88f8b9d0f0a0d6c5c4860b01f644043e487ab05b60a9c1aa923316f625f45b7478586b62e240f08d83223e2e745d19219099e0c543c2911492fb55849b8497b83be55524b9c34903a60a5c928496b83be498a4b3c5410bf61a04315495f891e481432582be87533a241d44345868a0d8a404c8091085256638586fd0d151e2e24d956e84131e2c1044029805201c24a9c5632ba1252e18a955310bd004e0099666928b004c87d4941802659c206ec01301b924f6009962a8d5b004c35649398026584a0b7c01302dd24de00995c8926b004c98f493380265772495c0132991) (ReplayFast.packedGroup 6 0x39da18fc19908f60c7c1f8943909360f4c6fe447b899a163218fd437033203ec18f835507e21c246a284410896352409d847f1a6d0fc6a1b8199019213341f8844108960f4c6a48eb50db23acc13f91f287e350dc0cc80c91a8a0f4c74f84571d561b64a318ea8863f50dc0cc80fb063e189c6a2870908f6391c1f88eab08ae118474f83cd1cc90fc6a1b89831b4217f41618e26863f50dc0cc80fb019213d426a861f07e20d3464086330c6a175c18f832926da31845d382a903ee3642319d43708fe18cc755844108923ad41e68e768c6750dc266862928ba19fc8f982c31c4e1104715447f81f61c246928d570586517469843f189ea13545178199019209dc0e881cd0dfe071c3868361194a18cc1828307062a0c4c6308cd7174e0bfc180821106760ad40ff891501320fc449e847e8c67135430f943701f618d42eb863308821d5a319c0fb027635243a48eb48baf07440e681bf038e391c69b8e5708821c2433f8e48819318cc06484d50bae13340df81c70342026c05b8a8917ea302c1ad8beb2c7a301a319c5d7286e1c441ae86331be91c46a1b80c909aa175c3138df488f711ec09d8e9e88f713dc667849d08ae338c3408eaa8193175c26681cd09ee06fc0e3870d09ea32f46638c03016e0d441ab835d034232046528cd9286e1a74390861f0e220c14183831318c22e9c17f83010eb251740ff8c3f1d563454064847b280d1c4627a8cd90c3e50dc07d86350e22110472387579a8a3aac3a4c6810e111c4607d81d1039a06fc0e387111a6e392472b867f0e111c4627a8c81064a04ec9b68c61055238aa31ac4f709ea33243148e5702763ad22ebc4f509b6133c31a85d70e2230141ab8caa8e230d741ad8be88c6b13dc27a8ccb06ba2fe22ebc49b099e1c441ae930509ea2fcc386830706262f3c5aa94210eb207fc5e180c90bae18d2388c49b099e136c27a9305115e0c1418988231756468c388830718c51c4627a8cbf0e2207343868301267a07fc7268c408ccb078424f86371295196e34086288c77136c2678c048c6713dc27a8bfb0842300a313c4f709ea333c2108cd88c3b136c5654599a86e399474f8da10a7a00e41ce813b07860f643ee8e471cf6342c3a9804d045e01c22c6c1bf038e068469780fb0e1115b675582d51b41155e2aa8d671b0915562c68e828a4b12849094521864a1924af086910ac24ab410d814b22164702289c61f0967138436044b190e61f0c43888110c4d12be32094cc88f316fc2e2892688ef024c09e94a087574fd411a8416823b257c08e8490809f1f2c427871d0baa57fc9f1804f0bcd0cde0a8869506910c36050938c85cf4f0c67342098d5252720f4c75527f905f68278f99059640ba07fc1df01b1021639485e680a33b649be8ee8803f0b2c802401d85c603fc2ea801d003e014406081a5010a57149ef93970c6a1f343e287cb0ece468c42787d1237e22ec013804b0b2a09f40be41a583be030439485d510021fdc98587a50ed221248df829501b603649f185e70096009c2ca817d8a5608b42dd88430ea201c2042c0ff003e01440be801d03be0b8c39484ed0baa4a1c70b8085066e069493b9571096212cc18641a585c611e41ef83e1071e03040f481a524aa25ac7188d871046009c026852b0aa220642dd916d107a1a7c041842b09710696171847903be134c25884b3034a4f3410487651052530a0d2c38f03be0b8c060872909da17541b782e72c5e530c0d2852b10464bd4013804d23461edc4188d6305ca0a52173c3a30e5213b417185d506de07d40f884990756179c8a38853109218c423b9419234604241738294875715bc29585510c3a44e441e8843107e1ce43ad873d27fa15ec000849f075511e61f081df01821ca42ea91bf25b61e8c8d1882b0ece2124b2a80db27c6179c013852b1b1d0cde256801d00a2077c07f872909da0b8c292802103e63c1498b84ff096212cc2578209061a09fc13e843d1f290c3624c83a305c617541b781f503e21d242f2931b10a618c423b941902120b9e1738303092a26da104c1df05c6030439484ed0baa0dbc9e688930eee1d7c2b78479234620c430e829505ce0822042c05101fe007c0be9287003a0b8c06087290baa02143d18853237e0a549f185e70aa615bc295940d04a21fb4782873d0c3a12842bd42519b6244b4a06417d85c6287c4f3835906b60d3c4ad88f525ba273a042c1df05c603043b380d9010a287c4f3835906b6256c05088f4810b077c060876701b2036c394882b2bbe4a1c70b8081093603042ea80851092468c8df8295281a44f48bd40858baa4f8c2f383e9227a4fd2028c01f003a0b8c45c88cd00a222cc1ad8359069e226445088ad04a24c343d187710355014600f88cd1172007417180ff0baa4cac9cb81e11ed61f343e287cb0ffe468c4279311261a22ec1ee852b0f3a226419b84d3115a503412887df226d007e07f801d00a21cfc17188b3003e226497c8829109e21e445087f5295e22b2028c0ff003a1ca417185d50182077c2aa80510bca55c498093af10a621243b387ff2346036c013817d010a088430e8da92c4905f617189e7061a05f44d84085803a077c07f872905c615540289301018217542f288530ece036c013884923461ffc04d927709be4ebcab886b90a2614840f980850b963c5417185570ada)))) (q (q (ReplayFast.packedGroup 6 0x164492474f80b254a238bc0592be11c5602c91048e230164afe470d80b2490a384c05922b11c1e02c8e528dff01648f0463580b24c3a319c059122503c602c80f08bd70164483405380b2014a2ebc0592371163602c91ac8abf01648b3455580b247b227bc059235d11fe02c88fc88f701648a643c380b244fa1ddc05911e50ee602c913a8723016478f423f80b21c5a0e9c05903a508ae757959083a3078c8528148839b1b641b341c780ae08fc95441bf8a1e162a064c5170c55016611580c90276363402c82d51ac1016602c8e128193032470181cd037e071c0a3819d01f6074402c839107720eec075819b020e002c23d845b1d160f0c6ab447b9a7639741e1c55f0e110eee0e884f707750ee60648e03033a03ec1e18043081e041c0758d311c460ee438443918192380c0e381d109ee11ec201839088f713dc02c876087230e8c1ed8391077701641e18e39088a389a1c8c0c91c0607340df8147033a34fc11580eb0336041c005855700b20f0c1c8847f088639ca1c8c3bb072235142218d3a8777372422d8dbc87230e446818e650ab21fa42cc43919b6a08ec3e982250e72175a0e8c1c704560f0c0648e031c5636940e88d79033a03ac69f819b020e3acc6a4800b008609fc38485570b19071e11581371ac20f5c03d80590dfe1c3434481c70722074602c8eb505aa36920e3c0590aaa08ac38a81d10442071c6db80571a4d01668f7870700b20eec75d8da0877701640648e030db60f0c2a4862d0bfa364202cc3bb00b2032470186db28b208ac71983c30a9218b42fe86351c550eee0648e03045638cc23d8706847709fc75f40598e22379411580c91c0638cc2f58e070476089c29880590db651648f783c3238e15241dd86570c5a15ec2fe88371c4e38ac31987390b311c460648e03045638cc6fe839b1a561c1a2b6c5450ad91c1e0648e0328b2358231ac4991b7517ae2a0822b0d020f0c9ca8dda8ab300ac025822500e1155e11e942489ef107c8f794370aad08ae1158dde89eb006c13943c387860b246c6447b9bca11746fe43c39ac2363416580c91c065164709439189ee09f690c90ad175d08ae13e83910786381c115823a87870c141e1847b0c6a126418281cd037e05241e1c75707230e441e184f5007a03ac064936b1c0513d61c883c301d609f40648e0309ea067408380430ed113d6168822f1a3d09f60648e0304fa0e44a1b83c301d613d46d08db3033a041c021875889eb09f41c883c301d60b440648e03033a34fc0cd81071d82355c021827f1d7e39da1e1c7070e2238e213ec27d060a08ec1e1875708f50f0e18281cd037e1d5c0a4427d84fa032470183910db647bc6b082cf058a36846c885fd0c5a152475d4391872236cc1698d5a87230b3c1688d8484fb0c1438681cd03fe0c040f680c91c061bfc27a94370eae1c1c3a7827d0d160f0c1e6876f05a23aac71c8e8b1cee0e44075936d0ab214f40ce8d3f057e0cec2758ec10bd6375c35c859504f645b23b7c7570ed350dc6d08db30eb3113c6cc427d8192380c3a783050e1a07340ff83010eae1c1c27a81390eb23644075936d03360cec0ce8d3f1a4a36242758daf06a60d3c13e94808eb30c1438681cd03fe0c040648e0305a238e468f80eb26da012c0158d3f03360cc419d80711d82355c6eb874b22824e9a3a7c7570e9e1d5c38394370eb21d866d084451b651d6618280c91c0607340df82d11c7203ac0ce8107007a05323abc0c928b2380a3a7ceb505a236923a4c6930439157e27b855e8e230b446c84707858e0b0c6d9455f8abe0eca133c28b04ce0d8a31acda5059e35e2319cd6f0592388a2ebcd0f19e6342c2ccc47322f516367348dc31a1e089475f456d8b421b643a7455789ea13dc2ab94330ada35d223fc4f709ea38d4a198ea887e3299452e84d114bd071e70382271b1903260e383c9038e0324220844d0e120f1c2038d48838f4ce4064c0c923de071c732846308aa35d474f813b1c8e04e468585991c0e08ec18fce372805071e06491ef038e0f2420387091a89071e06491ef078e37a2064c6ff0e0e133406481c70dbd032606484f500de0c7c26784d516810c7e27a806f1676136c59a41c787e2071ca1b831f08ca358218fcd8508c60c7a1f8c44b08920c7e2028e76838f3aac23084051cc90326064847f089a47e41f840c988fe0c7c06484f709ea11640e384db09aa331c56482cf03ee2e9c2c68ca52a9a3efc66b458d88fe11342eb41c788fe116422684cd038e06fc18f81a1013603242c686330c6a32c416781f70bae2ec231ac1cd09ee1c3427a835506b631d46528c9d059e0b240fb9181171a1eec40884690c6a3152319c459089a073427b870d09ea18cc5688ac706aa0b3c0fb8aad14ea3914551863586420bfca198e468c67077431980c301b21d943e582cf06f518ce27a8cbd198a0d5416782c918f64e741bd462780925a522c6c47f08b213d4267858d15960d6c167930515711636267847f08b213d42c68cbf06b60b3c9828c908b1b13340e381bf063e068404d80c30b1a133c23f844d08ca032427b84f5059e07dc3198c9b1716218c654832d0c4d18ce23f844d09ea0d6c5d585d7864e175c1f846279cae175e8f78e468b1b1cb4961447f863e358223dc1cd037e0f640a243f1899a071c0df831f034235842328463080e) (ReplayFast.packedGroup 6 0x9fc36b4dd78ca6527a6e5c1e32b9d37267a68f9905aa413a100c2011d45370e5ba8f069b7b3e6c82d827f1e3536ee79c8f5b04fe3c22524c4551491273e6dd89cf2cc936ee86a90d708ca3dba6dbcf4f1f360b248184a4988b629226d9cf991e9a0b248174dafa0ba3e6c16a8f4e82370bfca7b811a987f30fc0f882fa9b4b0a2caac82749407113450190d29b4347a42654d9986a609d26c9c0f303a536460fe82231b1505b600d816d1bdd2c765b88bb1175e1e9c5bf4b1796822c5c3d38b1c9b1f4c8c0c24d8d988e305462287a71845362638d86170ccd361623e832e9af3235c2494d758c6e591a6b7cef31fce08947d24433804210ca4ffd20d13fe489444c49f38e3e27cc27f4d67862a2d6a6b1c30716950f1643f811909520f140a64d618c8e59b2327c64f047d23a607d88e89ab7249c51c86c7047d355e18b831317dd354619f82bc9a9322cc10d4d459e72089c7a34d3f97a208045e24d3b8e4a186c33585249a6f1c5c9974d31a60a302267ed1a31c9933be6778c09093a2fea677c4a109362ffa409c81306cd08a60fe8cfd0452088c6774cfd83fa33f41128d929a5f4f5421d8a309a5707fc10c855583fa1552601c4d51805349e7f8822d1df934960e080990235347e21d83969a2b0b548454d0f857e505a685c68b028636fa681c4dd09b62bba115c22b27751d863b095fb0a4d10d621a914884f33cac7d58279203133ce7cd905d059640c2678c37303a533ae0a78eec9677133c59d406180c204641d94cd98a16491a59bcb37123d332e476802507220522664c5a904dd32fe6968e0904fe362a464d0bb11923ed2641d00920b532062ae865498cb09dc9788dcb274a34b2631c52f0a56416a630c0371e71310629b8ede987f273417f4c05939a4b1a049c09329052fe619d82bd0a3a38325f9c9cd0605291e0f383712306472c5234bcf89ca539a492ca47048509b6492826c978709f44f746b38d661abc4944925924a495a5d1c6ff231d2e565bf869d17612cde01f814a958f158445989a694bb1c8c3364a4d8e4a1c6c6704a4b8a7214f4ac28fd893bf0d2435789de9493273c7c14a478ac21c52522c15918e5290e14c82428f031e0426f84d1166d290638586fd0d1928fe35786b3127928f66e2847e94771abc1a44a338e0628ca51cc9270d1128de26f9546946b1b642a2859b0b9528b62d48a2c946716b44e64a318d6a526a41fc733107d28be2e285bf139928b61a1826e86530ca41264a299e66197c79a4a2799be320c6324a25864e0932511c01b019d288638b862b0a16195250fc8b3042d28762aa87149437100490549d98d9e276250cce250376286221bd4c7086d2866a6a85150e29285e4e6823e9427129cb0d489587062252508c72f0e21283608b82970605281e2aa821c823b45fc08e4a0388c622624ffc89908ce48324fdd4ad07b516762ce86af0a4d193e926864f0a4d254e4a98cae93ef18e44f8c30b285d23ae7a088eb1f5e3f424f6c51d04e527ae0ef897b0dd246c24f3c4d51949278e26784db19551876267861c92b325144ac43ab8cbe0eaa4f0c2b90692277e359852693bb079c386437786ee20048d349dba18243e2078c0f123cd276636a823e93af0f1c20949d583c606824e9cb4709b62cfa4e8c46708ca43524e7c45d08be116486d49cd8ca2193429349cb851a0b8c1bb8269068223b40e949c98d5a271e0b784c8938b1c5c31549c38cea19f411f47e983c61fa24cdc28d05c60a5c134899a9383597415049bf81f2227a4dec23f069218d432a49bb86820d7a4dcc6cd0da608fa4dbc08f019d26d6493868a936304a409a81d2935f15a452549ab933e172a4d3c21d126a046c0e949a58e061be43454633805a3544a01405f81164d1c045855f0322017c31949a183c6201a4cfc92708fd266e47687a4932704f4095874e932304f409581d292330c84a094477811e11da09fd4ff123104b6096813f03a5263e49a81d2921f03ac01248e9921e23a24bec549262525ce4b98f130a563c424b9c5310a6e3cda4b6c72f11f323e436f49698ba64a0a4b1c2cf05a63eaa4afc8ed22d1256e28e82bc92a70c2c62a494f9f564444846494b950629fc1878a8c929305bc26349258d9a1bfa489c3410515243e16a96509213402c83349079f4a404c13d908491ff4ed482648fd84ee3c5447e91e4812b0254048870891fb4f54a2f45a78b4e0fca47ac6ad099123ce354817291df3e8c7aa82c9206d23ae7a082d50592428a469c16d02d20092466c61f0942136c87b48c783764b62461c375022e074a290c3250c9212ac397966d0d1a15f42c18589128a11fc2ec8520917f0cec8ef48b9a94a0c64a5348b380be016c0e9460781ee181c76448af8a5a44a2456c70d0312074a450c4952ba64bfa44cc89911423df42308f6c914311242258f72913355f47c1489586e20bd4179879d111f024c0e948878d3a588a43ccfab211608cc77c4863865a052a421c2992a6d20fe32384a50d2120e61e083d50929016602c8972905b01644be480180b2254a23bc05908ed144602c85108ff30164afc47f580b2538a3f4c0592cf5166e02c859a8f770164a49460380b2180a3d2c05927511e7602c966a8027016400941a780b2069a3cbc05927dd1dde02c951c8edf0164b10476980b255fa3b0c0592be91d6602c8e508eaf)) (q (ReplayFast.packedGroup 6 0x2b645a789f114cd1e164ed814b012e3c2c02f80fb2396157c5ba88c303aa28a45d78b9115da29e439693970f0a02843e681ad2ad528a65148b9d2892198c9d94a2993de198c80a49f189ba4a222afc8ff0abe3c1a4edc09700be460c8cd81e7070e1cc44ed8b5716b62d6456c8b4b16a627c453349db93b618a433049f1893e577c41387af13e22d741a78b4d0616547a4f8c63903b627c24edcbaf15da2ecc53c92d3176d23264648a2913b5370e4e58364978701841ed4b9d9e16157c0a54a3383ce247a449d0f51f9a09fc798426da216268411441bd82324814afd821c812f025c0de814b1a3a09b46d4801d112628cc0f18105029a2cde1fc891a946700740e68a41146616fc1b348938a7e168473089270e5e1a342cd86ff128909b62068097837a36a404b856f00be09b478a8b5716b2299c5a88b4f0e52077c2e995690bcd09b600e826d03c602b459b426d80be06f46d4809b012e15bc5ce889313de101c2058c8308aa241a04bc3c904da078c0f9814b020a247c04b8f0b0abe0674209488d97862d5a136c14b1e16157c0de826d00be36a444691e528be0f241fb93d51b0637f2446c56f079222325e1c49b16a522365ce8bc32766104c266888c97873d045cecbad15d22e344b4c969172d29c65d08ae51dfa2e724c5c1f31dc92236446849b17424b2c572488d94ee29c4b008a4e84db06f41df887e837b017c7b781bd2476495c915855d255e08a613e8b75208d06f61368f6f029615bc02f81bd221608a478a8f6d111908a62b7809b04522f0c5ab889396b2299c4498b50845345dc8ae41bd9ede09b42b78f0b00be08a47b9919903aa06f40f1945505460a7c6e18b5b169e2d2c5ac8b49061e262a7b9cdc316ae2d6c5a78b4b16a60c3c24f904684db3dcc978826c9ee73dbc0a5856f1e16017c2af822922163db47b9888d96ae2d6c5a78b5315b2127c31b888c9ee709f49d94f6d877e4812114cf6f00be3db4915858b0a8608a45ad8b4f16960c3c8084f6d9ede15bc02f822916ae2d6c5a78b4b16a6299c0ee8f6c8abf07cc01f808b280a23b42af4f6f80be079c8cd83870e6206fc13e92532b053db618787889e8b2d6c1858b4a9e6f2dc41858bae9e1706ec93448cd919a2d72032c3b100c93bf63948a0e80bf08ac785810f0ac2594c0a681e300be005c0058107029508a65ba88fe80bf043c2b09653029a078c11481f11e8a57cc954805f2466160c79b8efd14813cde324856103e211fc1b3405f821e4aa4af985612ca605340dd814b2476017c886870b258e45dc78a8f6e80bf043c2b0858b0a823cdc91d95f32ca605340dd814b00be3db47b7c3bf240a33ba7b6cdbd08b6253a7b4c31706122f527a2c22b03ce053408a91832be6043a785cf0b208d3d065ac8b512c022b6279bc543242128a67e7827f14513cd64e682fc9e673bdc76c827f1d8d3cb649485a50b5211ea78fd5b523b13c4ea5184949e230a9c8ae4f0b9de208bc7d14efd8bfa242a772c6790ce211fc38b89829dc3062c4594edf89b22b22247d1552236123c248856929453b562ea95709d830b1c7cb4ebb81de0b0275ac2bf22fe59a266fd57b06fe54e466f4b3b80de136c59d4eb3a8fa2f9a757c76724453a0e9ea8e82949329244e74df58a3a37d2755ccb509a2329a754d54f27a5364e6c98fc09d3f12949024d93a1b60b2c84c4a338a7e15f44d54a038baa174c584433d85de0cf40e94197832e063c0e9416f82de132a4f0d17f004509b6b14853f04da1b4c2e5416982d227820cac195031a074a4ffc70b146503be0778d928e031c3c3808690913327fc44c84651405166e2a2859b0d8e172a71cc53126111b2671c828a8b4f1b2435485a708253a5e365862c9d173d3c2248f5299e354ec2fe80f381e603bc67882bc859b3d3482782cd205d3a2619d8f149d07431c1b14d158a8a3452345c72f0d1539fe36c8f629cf717241458353283d39de16782c51f2d39ce0df932e9cdb3afc6db4e69a08e41046e4c45d1e99258e4b18dc89ccb28e43168d1fa9fe1c5a475cd1f11d539762ca8f929cb33f54b3142b7856e0c0a72bc2ed0045394e2d385a30e2137be6f7803700663c224b1c9631e720b447ae4e51892e14c49f94e49a40610ec01147618ec23e9a723c76f29121632722c6cb1c49390e3888a069c73097c1b144b59f4612d481b4e379f3e40cc165906e9c6b55641604e338b5216944e14e2baab2516a713c2271e8e0b247ed4d15ac06172a3b0cd151eb1008e47480228bd317a43b049b58e5e26d250bc375142d194632892ac9c4b1c0c37c86889c47100c83d41bf8a2e06fa709c44921dd38268278f4d08ce4102703c4092b3d380e7a38fdf08a23f8a5d5c4df175537f685c8dfd20aa118483d4d5b8e5e356a6fec45b08ae415a25dc4bb1e7137de63289b89beb143c2e54de99bd24162330c6612ae6412c32e904e9bdf3c6c0178f4e9bd33f7c1138f9a91cf3d644738fa69bcb2144899940c948f071c523405f9c4a017a290c3750a41364627094dc872712741c944b189aa12c2462c71f11891d5e0f1875693a3117c4e84bf985062fe250cc297143124ae499892a920300744804d519b223772302c6051aa129363918a4c9bbf076c90745258e4a14922aac1ff0aa91e7627893508a0f0dc43ce442b8a0e10aa041c1ef0105376e39192788daf) (q (ReplayFast.packedGroup 6 0x1e409e85ff00f6171c2e1833f10fe2924475433f803a172439a832f142e0d8c19f80229f1b04dc0584f7985e20cfc11f4f0384c22b226abd5c71aad3bee1a582bc9caf11147e94d6f878202c21a2c36306e60d124dec3850e690d160e98345047d24e678182cb1df5156e7d58fed044a3be21ffc93926cd02c6206855b07fe36a405885c9137a48ec92b840919b209dc91589df2b163de46b749df84fa55e24dec32707fd156e1e980b087ff02c41e983ff01621a047e043ff87fe172405892491f810ffe2e480b10cb602c42c4801d050a156c6fe81e307fe06747c6455b864202c42e4823d050a170c2ad836306e6170c39a801d050a14fc4ef95230c0a45fc37f864f0bba26f24efca3109d637f22adc01d0a7e0a8414f855b0386072406692b10eae0d8c4ef934d0812061a556cde11d7e362a538ce572b19226eb3c8aec816302c4193831d07060e141ac83711136563488d83db027652cc01195230c0a1c1a44dc0b1064e0c74195835906ae0d2c13b85af060a2c747c2889b2af210242508aad1181226e24c8a7111353ed6375927694e32c745388bb724e22e0a538cb1d03be1404413885d2b8e19a431c8a70959f2b7c577927115d12b2644f829e89b313646714aad976e2ebc26f8aec89ab2b4426a8ac893a7274c26e84e119c52a8e5678ad115461e9c55647138e4a19a2304c7130c11288e8e0870d1446041a7d9ced105923ba27d6d06320fa1eb477849e193c2480a7c1d05320ba112c82b4ecfab621134adb4323805a00dc767420f848e0c8ca0940b1850a083a055c0ab0162078c48a8986841f103410749199232091a703c9cd1c25083e703820f0d063db270fd1e9286a145c47a4e079c0e04ec1074dff9d7e33ca6c9cebf20a1355e7d58ebf20b923064608dfe8e9b4b84013874d27f926fe14f81c3039226fa15bc95d056d1676349821e885f55e46ff8455068f1104829420f841e01148e785c9003a0d1c1b1959323a2387a1a3c1e31b960ffc7c1420f868e0c841238fad068e091c0ff81fd0b9200741968321024e0c14107820d0eae00741b185c70b3a25042e186290e6a16bc8ec84090c9e10bc926917f0b9a355c843861f1b26186c22d8cb728de338a6abc06f1676279c52f95c516790d1e2e4801d026609dc7d983251f6a3b84ac695791f8e06746fe867d1aae0d1c6f04fc7a3823f04b1c8f632cb647627e0c4091bf93b860ff821703fa3b827dac3db2236171c1508901053e1bf438294eb06ed3b8677091c09f67172420486291bf93ebe44f910c9f5b504c1ed4dff9f4a3afc82b48c19f4a420c1198ef2868f11546ff42b792020a7c0e482b7113d0bbe17782f1068e23040e94f958746385a7c8c2170f361a4a7c6c0451f053e2650195709f0b293438f872919c90e061c0823e9f07246c0a34e658c7235fa709d5af065d2d8e2ea85d316c515562ea92be870315542ee434783a60d1c75d41878702061c70984611cc9384e0c38e1321ad3e06b2d9155065d193e08c84930df6193a1c0d68b0702436c22190f29efb15e42f14f7b82ce13124f3c9e719612cd65a084d516693de622a84571f8e3c0c1128ffc8c9f1c0c385864e9eef1a4c10b4f73a02e0afc08981469edf077c97a4f6d8b9218a27b4c7030e161c3c32740f381e60afa732c44b2199355e2e485c70b86399262fcd5718bd23ce48a91ea919b23342db46ab8432155435588f29e8b142c28a851719ea3012479c1ff03fa086410b8a1f0aaa005400b88f289971ab42654f41833a482a716c02d009638b2798d2af16e93c7e2708ae89e272b0426f8a58861b077c1864efda09a41047cc823b1e31359e04789b098bf359c5a7430f97d630241878bd0860f317c1838ca09dcb20b40e9808f0049254e4a98307062a319a730c8ed23d5363e26e946e911f023c4474d5b801e5182692cf691e89335e05980ad11d92e760948b718e9e4d1a3acc0eb0eb129ce8208f991e0e3afa538cb6b24e22dda514c6cb0a2128462d58412913729d45278a7b113629b24edca83260a2a22466d161073923260e48d2491271aac1af4785969e55bc5ab44d989b2335a27ecfdd21791236203828a84db481478941cd975e0c545c640f18aaa352204bc48d01e1017e27e809700be1a3c2a28fc51a3a073400e85bf1ab5073627e809700be3454347405f80be07345ad8785169e2d5c533826d2a062b62136c05f039a2d6c3c28b4f1a3a3c2c8e589a107262d4a0e6c7851a3a3c2c02f91cb04da13f40e686d90f0a025c02f8661175e2bb45c889f114f117a608c864f0bd21c2cb0f95a4839b1e1468e8f0b00be472c136878509fa025c02f814b01f6224c0e6866091272ebc5768a7917222edc05084df1b1e4e5a3c2cda90f0a0d6c314805f233609f4ac1478583ce1e1439883868f0b079c0a68115233613f404b8d1d1e16052c78f855f80861c3227ecd1d1e16017c0a591cb0f0a442c4d08893033213f45ab8b4f0f162d4a27ec55f276629c424d8a73171213f494448938f0a0d6c0a58f0b1a3a472c4d0910b012e017c0cc819d069a36a4314827d163a224c4668b5a9127232444984db176d1e163c28da90296025c34791d71f8a3c2c02f91cb06be0d9cb368a110db6191c3c68d832bd645245ce8a2901f6157c9d989db14e32dc41838b8c93b7126c538478593b6017c3c28a2996ae) (ReplayFast.packedGroup 6 0x155c17680eb2a46002c4598193020d3f9e2b0918e9fcb5624abc466b8c2a19aca654fdd847e0bc43fc4869805621a2139c1f311da09ca6b3c105020607cc01289351acd09ce1398271113e1e927ecc3c901613eb681d8ee904663e5a78fc3c701613b8e20280b09d9322cc4d74ac785ea2b1a2d4c5a904e127fe4ff8302882310447714acfab562b3a2b1c563232134c66988bee85730a0c15c42518a560942739c5952019347e33f8e728773062c1dc4679a492260c33c8d1e860f254c250830692730cec07746e99d7e24e2328c6e90ccd0bee17d8651258d28e62a58a38833703b40cd4e7ba1ba1a3a70fc4a116ad26f636a89bc9a7f485452e45c98b9239ec2094d0381020fa2492c9250499310662084dd09b62c0a525ca4b21bd32ee0f880630049310660584e115f92886510823e9127224c36f4bc386260c245e540c98a1603225bec6b516f92eae26e889c96fb4cfc9ea4acfaa6a2c9a563d299047d0cfe19f828a8b371c0c37c859a954331047d4852b1f4d1ac69ea91e504e61ac4261495baab2256c6d24a378c722a824efcc650eed26fe69f8b5692832ae455d84d11581249e5aa8b5709a22d7248dca372a6512062408f9b0a62416208ed205023923ae7688ec91df1171eb3b8c088b871974475455d8d36329207cc01d004a03e405c40b181621b6404c8df51ba602c605884ab1f81147e230844920f10dde1bb82a487ff548c01140b1813202c41ddc6d91b9d02c67e083bb08121b6405843bb8812026409d8dcf2b3d02c609d959e8133172404c80b10b12539404c832d01610a261619030816318a414489bf013201ec12683bf0a7e02c48e58405003a170c1fc840907fe387c0c34289816202644df9306816302641ea8f6d078e02c20dec4ed09e213cc65d40998b9206f41eb809883a32b2409f4099837a147c2be83c903a214fc4df8289050a00742e183f908122504493855d0296472c7858d1d013237f433c91d107760d8c14f81e3020a2b1a2aecda90a3f06f40e8853f137e495c91d81bf1f8e15748e492af02962b3c5ba901702f9074625581bd137e14fc1ec8fc7079a09dc7d68d56837b172428f89bf037a171c255868f1f8a01e403a8289050a09dc00e83cb07820fe420481d1073225042fd842e83a3007448d868f1f8a475c6d481d08a3f06f42e38075137e12ac8eb8fc520061a3c6d4807905120a1400e83f9123607460e89639043507460098faf06c6147c7ec41bd837a171c1e582770c52355a0dec5c700ea0f541e089bf200606f44ef83cb00f20a24142801d07f2102448d8b7d06a2004c4d081d096fb0d8c372862912c650d40c349df8b8e0f541e5807900ea26fc1448285003a0d5c1a581e7070e1c6437c89df07f2102448d89c7029203ec5be8d5d12dd2df658e889b16fa283c5d5889c93bf079c1c386fd003a400c1fc8409123605244d0891701da18a40c349a1a55a3d149f245c78b922f0c4df82850b8e12ac7858fc5221a12ac0a5868f23ae472c20283db293257843c6834906c6078c0a6963900c1193e6818f1f1761171e4df822b17863f7468e8f0b23960a1413b801d0b86171c20289df24562684327894106c64d3451d4fdd84ee513c1e38d569787079c6d489bf06b208ac567944f19b210145e14acf86ae26fc1ac834b1b52079ca8b8277159e10144ef4acf8932102456795c7210e340c2708bb09fb30dcc151821d038606ec0e485170692405c0a44fd780ea261a7e8c68124911dbe4a289270edd3eb666c92569e7f110c79f4da19f5a3e8a227d073089e421a6b7d1c1043d34ee2558434997f0a5c4db4a498aa615447fc84431ffd10d62c4868e81f324d407c416989322922010c02102d105ae0b584349393016c4e44c6598ca32fa50cc1c31431342e2d28fd0921f07d448742e58dd20b92563c1f1158d269e0f889a699bb1ab46d04a218df6288202cc37300b10ea61c683a8915b00fc456479d86da1e7259dc4a11a752ce63978d0a93bb0dc44ee4b3596762cd24e6c5cf0ba21422464cd6f0a1e47a226cc4d9167e2d1c2688b3885ff273417f44d989b2137c2698cdc85ff232417f4fd395ea2bf457f88b714a1381e7038fec9fa30a6ca6a4fcf864256e27e5c90b22193da637d8f68860f126c1834fc7845648440874f8d83be53825e1cbc302993db61ea83d3049903be07782ba9e8f1bac95f4ec985aa3b62433d01310ce41b2703cf4705aa3e1a6f8c3b5078e4812229d0731eae114c8434de79efe43dc22990ea8f5b1eb48414d6fa86a059c70f49c9852e085a15cc2b906c526fe202833e89ab187426a48eb9f4e0b2c81d47ad9de63e943d690648b3307f46f385991be10cfe05883d7067d1826703832e8bb73b2428b9384868b064c0c58052867f0cfc2ed832b1ed90cfe19f85c9068a176ca7f8dd28bb702c420481431bf90d162e3833f016200742e485db121604dc03a807b00f20d142fd85fd0c12087414289be8c130c943144345867e171c058801d121604f403a807b1ade1c2ca8d85db0286102403c83f913920d1423e8285056e0cba1a2c5db0e0a1c2c14e93850c110cfe0588143016200742e48409081a3e3419f8f6d0cfa19d4095813d00ea01e419585ff068a1c5c6e94345839e0d1219fcf8d0b920cfc1b88da9063a26f41a587f900450cfe7c680b1003a35bc20680750812)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28ecb2480f884d3023c42240f982ca0bbc1a4870506560d44196837303c612ac0e3932d01e604ac3d283551f0603e478a8a31147602ec0298067060a195c1be801b0196396450f843f078209a425d8e032b660a8c1138f2086fb01e400e802515ea568c44182a1019d03e633e867501e60d4417781e3038e04ac3d2816506e6014c01d808701f2211451888392b450bbe19680f30956078c0e3932d065645fc7c0835106760f2c05883c102561e941aa80bb00ce0c1413482a320e23d4c22e905285470a8c82a8c8308e630045438f8f17cd0a8e22884431ea909a6307905081e703cc25581c72c320454958832d03c64cb40b283732b1a0a8c50f899b07424632079c4ab038e0d44b0c8113022a4ac4195832d060a078c9968373003a09a423e82ef1ee6176c07985170a3a143c321871913560a943428b4f14ce2d745ac8b571692013c1be4685803a335c27a42ef85de09a625581c703c64cb4b0c81132a7609a419584ab038e0d4419681e3265a5864089867d022a586c958816506e61a14383834305451a161aa830506e63f045a58b4f16a6299c5ae8b590c820774278872106f61f1434285cd0e0a20c434d8b551c321394741468593860a9434a959516910bbe0e3802284d312ac0e39619003a1a14177826911da25fc1d0804492ff12ac0e396190d5f007466b468584ee0d5425581c72c32059400e83491476593438186f912fe335c78a42ef86aa071c011963906e638cc13b8a2d0bba270a0e3c4ab02ca0dcc0f1801d0cae040c08281c7026e0cb419281270f4a227c50f82ef011e3b94ae9868506a253542d5939b0a2a143428e8e3319ba405c1aa8199033a1abc4a793b3124f115cb54488d81024ffa342c1c7024e1e9417781050206227c1b98351011e342c2d484f685df078c0e3832d064a0dcc0b281050206049c3d2889f143e007419581370956195c1aa835103320674177891500ba574c6978685202e343cb2687030df225fc78a8a3f0d5f56344934685833a34bc1a8819906aa05941b9801d0cae145c28e850f23a228ec342958d08fa249c4d584f48d0b1abc1b994ff09ed0bbe0e38325033a041408181270f4a227c196832b06a206641aa81e306e6059450f813709560244372888d1f020bbc3428a3f147653fc31a4a3f803a1acc687488da3ee550c51d42efab1a0c1417784050fd33c5433cc88d1f150bbe0588412838f041408184ab02ca0dcc0f1801d033a247c00a8ff90e120bbc04a80870cf257849198649056a071c73d868f0a921514209467986e605947fc8709033a078c2558103020a247c0438351069a007404a801505de1fa41aa8ff307a23fec4d98a3f0cf13fee1b9801d02da505c28b851d0a1e17f452089ab08253fe63f481e306e605942558103020a247c885835100be16247f9c68f23ae47440b647e983c60dcc0b284ab0206041448f819d0116023c134826511861fa47f9491f803a17ac48f4ff3924a017a7edccf10691249e49387ac9fa702cc07c40f38c6a03ca7e0c36d06d22f2a113c031044e39427dec1bb039205227c1c5452ab653e44e18dce973b04d45ce4f3f8a6236e6119804d10d1233629a88cc96070664099812716e12c0645995f295ff08fc288932911f52bf6a2f841295f74ca431588fb0bf635e257cd49129325542353c6a725ad2bde94691be95eb040ca354af38e4e199a578c04b044a21a247cc5150a1a4ca447c49a59c1a2bc249ec6df134a1a9c352893c95e3024c0d0451fa7d647dc35286de889f3e0c28f844e934b269436f4845a702342c11f44c9a7fa21146d84491892a124437d87030992180a56cd1e7030d29462a385451f810bbe092875681e70bbc0794a0b8a1e142c6dc48dd849a017a46dc8db08ba3cfa46dcfbd088e3cf246cd17f27aa4de23a6cf9714163f6a319c15924f5183e7a8845120c1036611a8632814f2bf452881df01b2128424d8b0115f221fc1d18af70186029c5818c412a82174c57f40a78c8e029c46d872f125608fc1b8837306bd036657f8ff31602036457a83151fa5036630793db01b1183e06c86b91fe62c0452881df298620a442788dd11b22b647be85792b0257642e785d10a6714cc307916c81b33fcc5808a5103be530c41787cf16063fe457986171e022bd406c831b15b215e4aec40d994a2077ca618ff910521d9441191a315e22bec2ea91bf018258bc2f8874d01b13fe65818ff3160229440ef89f69fe729440ef94c3105e1f3c3948da914a256fc57a4afba23a2bc2344c6290d962882053cafd0d122bdc52880c303be3fcc05380d88d132bfc7fc8b010dfa1c2c46d84ab0d221a24182832b15ea2bf47e9886f093613342678c4115f22bec321862324560d7c48591910dc93fe6528856f0b9a1c2c57e81df2b02126c57c83bf2a35109639492811bb5029e25081df1fe6488c06187250b9a534c9bb88230fee10741d1804d29a6209c4088081004e1c2c46e88d92a362be431b80a7084a1d527f9c0c30b9a1c2c3af87650fee20a420e94d30746127ca8d8af8886b10d402f4ff186a24ad27a1cff10e523d0a7f8cbad0e462eba27acf151d1213d415d49ed85760af400d89ec84bb165412e48bbaad222ea42ac8bb10aa4e5a15cc2b906cd3fbe145826506c53f9e45486e506c93f967f381371fc93f9e09b95790442562c7f38df9096a) (ReplayFast.packedGroup 6 0x1fa679c8f511eb23b441b88db88d07071444782748cf32d3c4378b5684df42047d184b505aa405c7aa416d82da12ac6df416d838a1cbc51f801d0c46188457a8305065a1a0c1958b430e0a242c695879302da38cc137952129ea17a402a800d0036041c51a86db0cf24ecc08984591b7505b60e28af506560cb451f872f16861c143118621003a242c69587930d060c145a9805502da28d43f495eb038252ec24986791e2a18cc9c391ce8fd30c1400e953b22fe003c6ad8d790fd12d4e57a832d147e1cbc5a187050c46188400e890b1a561e4c2e68ee3147e5004195832d060a1ae41af817516a63c54319807c96a72d3c5338b5916922d345a592bf0e564e4c96282a906e63e5a5a1c1c515ea1a0c72289c29607003467c4af5895659b2556c03d1ab9292600e8520947f36a400e8a3f00aa14841b34a3f803a14841b04a3b80aa0d82516c4ab029528a60e28ba30d963f424f3c00d13cd263e0e281e3131d279e00d8f0293c746ac0f449d1801e0acc08d49cb838a16943658a2908f638cc46e49ab8dbe1aa428f47938f26563480181432b1e11741e58de893371b6c1b3825f1bd51e4eac69003026e35147ac4599894e10ea29ec7a7168514c632e8f5c899314d43c9885086eb11847ae4373806214dc26443718a6e14c484441fd8a7a3ea20e5c0c101fd07164d581c513c6383a0e2cd8b0396071463289d11a5a00c44e58e0528e21df439c83731bba266c0fe81ff06ea0dc42a4813b0cde0cbc6fc93a30b31278e6c58d19285527460fe89cb1c0a07146968657044d272e1e4899a86e70dcc1ba89d11bb250044e88dd91a32272c6af49d18586362a4e5c2d31c1d271604c828a9337266c4d5cd5f135634cc70782d51b1526ae6ec82c91b15266e0e581c518ca2ab24c5c59511991a4637f8690890b121470c497f8e565422457c22d115d1ef624f91148bff17fc3de8465089a43ba49cc9cf13a205a423190f691cb0bcc50f42958baa0a52440c7231101238e16f82dd060a4d0a328c6e10ca122b69058dbe84d3071445641cf839e09a2319c1c51605135e26b86328e1f1c3c76440978372025a2d4c5a92575236e02d8cbe9157087428b81f10a163f2c10b488383c23e32422d10119bd20ee1108fc6841f083c126478183e63b9239dc5491389169e36385a68e0f37dc78a470193c6279a37bc1c516e11ade28d8f44812f072404b46a78a82262a350c823234620bc1b78775052a042498e469586da1c6c31c86f68d0b2c7424f8b6f174a1e9c5bd4029907600a2321c043224d0a3e8d1828e8c77366414545ff8f7a379a2ded4291076592a24bc2350cc6451223ec53115e10e86161903e871f07145ce43478f02335217ec4df1dbd0bbe91c82fc8243009441688d702421242158c2b1068e4152158c44908aa41c214fc5d90d4d07162038cfb038a362ca158e0e839722ac09b8d50838b07f40e281cb05620bbc6c58e051bba33dc14f8657092e20ec2ac42ef856204dc6ee42b1839607141ba8371060a0ac409c870116e90ac60e283051a3a0dd41b884ab16e9072e0e582b10d020f5c68e42b183960f5c0e28d1d053f0dd43c681fd03fe1c3c1b88e128397347c0e2c1cb06ea1e34a0281c506e2066440941cb880e09dc0fe8de11b1614f40e5813b1bf21154221807b15e234240cd8d10839707f40ff955682273e94792827f210903e631d8c03181503ce35082b12675038608e843a81570074055407d80c203cc0f184ab265a3efc33e80f906ba11f42de92b12c32586c08a811300fa007414f82a504c254bc1d0802480fb0bbc25585bd039601547df81e3265a03cc030867d01f20d7423e8099280209dc32b958d051638cca0f8ff100fa238c76181ed0bfe3e9c79c8f971f523e7c76c855301c214ac1c7804b0e7615ea2ffc8e70a62089c5788ec68b7b0bbc07c827701e6195c2de81fd1b1634b41138e048b7b007403c807505de078c2ff8061025603e41ae809900aa065c2de89c32a7a183e14d828a8b7b17e4b0184e50d6d11f623e963923e111f60ff81fd2236078c8e783db0e0e17e4b24443f8a5645120cbc1e3003a01e403a812b032e17fa1bec2c91e2d0bbe05b80f885470a8c231845d20f50a8e7aa84551ead03e60308fbf065601540f184ab265a5004079801d11ce23bc1b08e450db61b64321862311ca03e416481c788b240e207cc67d1abe3d2c7ad89c3121634aca878e271e9209ec5a582a916990186255814b1f7e078c0a48115079601e40898119039203cc3478fc5265a03e413b891719e23ddc80195792022386403040f981e612ac347805503c605246d486af038d03ce25580f301f1071e85286db06c103e625583d703c603e49968055039603bc01140f989560f5c958405583c612ac0e3805501f20f5c0a340f980aa071c25582a3029603e40f1932d06e6007435984f7029616f40e4837303c6008c7b98939053e53fa151c1c701f204ac4b140f980aa071c25580f38d020f5c0a5405586a20152030c8db059e0b0c7af84431ec101560f184ab038e4cb4079868f23ae05240e480f9022604640a580551f8a05941b986570d5e0d5419d96032c72386415189cb0e2a400c03088e711de0f2c6f78db714924cda151c00d00ee41ac13840f982ca3f6a079c1c705de008c1a882ef01e604ac3d2835502ca0dcc33a867d04d2)) (q (ReplayFast.packedGroup 6 0x158c94c828d1c16096c6e644bf89e613b42778cbd036606f409188a101da12fc8ae86530f76270c3688628914353cc73a412387ee06cc3c6945d0dea22842fe91e927d6129c091920903ea1bb427981af03521b9c27683ed19822b0c4968945198a248c08287ea925b13b4279802f0366182c37981af035218a4661834f19260c5445281050f9a35fc3f5877108aa470a450d3d52c111bd6a2e8d5d06aa0154314452d88ae00bc0198d1e8a23166ca7c85111b9d00be296802f0dea13cc27784ed179e32f237acd6b09e613b40808b2e805f14b437a802f099a42940d983b5078e06f42a488a0805f14b420186f502ea115c6bd8da7005e10141fa8eb91d2a09fcb028815a29e502a37ac45708061bd43f5817b1c011fae27984ed165d1bd637a83f51ae258143f687e102b60ed46b646f58dea0f2c67646f588060f2c6898459078e3432296c4570fca14b22fac099082514b60d984f309de13b42968e5b078e0fd42018cbd037a1b94902945d18f6316c1548e208a73056c1eb8d008a5b378c1fa83c9079612f43f187ef2c0a37b225ed40f02b6345a22bc4571a7210146a983f5076a0f246a08d3d1a9e14b4b0344578a72115c22a8d4a88af14e42fa88150fbe115c2218d4288af115c69081b30bf612f46a096070812354a2fac1b308ae348429c84f109da128c22186571a86585c9f540e58bea039449645399a8e115c6908539027233a229ccd4707a6353ca0187d30e72056c1de8d3c88af1bd429c84571a961fac69e8d1b08c634e268dc4f3079633a420283f52762354c6a087e30fde581a3f5c3bd0deb115c6a584591a8d115e22b84031a71115e01b845d1a8e115c29cc3d31a9d115e297840907ee354c3f58d4083671bd429c81b31c22100c1e38d4b08ae351a37ac4070a73384429c86f51cd6115c2328e671ad6365c168813b1c7920deb038e5e8deb14e470884610dea34b46d382d10276393a1f5c08d01160faa29cc1b31c22102c69c84671a4206cc708845b1a8e348c0d98e1102760b4469a452dac1a1fb21d6c8bf1c350eae27984f1075906ce1d581b3078e378a0d9c3ab0366384429c8eb11ce20ed41e483cb1d0e3af468d940f0a5a197439c883722e608cc6d64539875613cc27885391a66378c1e483cb1d0a345c02683a70fc61fbc9f383f51d3134ce1da83bf1cdd14e61d585390fcb0ed46f145399c220eac6fd85391cb6384422b84031d0114e66fd865d09e213b4a07960f0fc90eae29c83aa9a3f347c8da45399a66384429c960b036634dc74d846107ee3ae269bc5392c1600cc8da87d30e72503c73c83f708c23a021d5cd33006606cc1d583d307aa3a1475e8d17236a45bc0ad43ab9c2214e4b0583aa9a67384429c960b077a38441d5c45b1a5a0fdc74841b39c2210141d585390b5e0fe420481b32c16118474a43ab881a13cc2788d3907560f5c1df8d011cb601341d387e30fde0fe4b028e5e87d737441f58e5e87570eac7338e111cde197427984ed01621a3c66143ab9c2213c41e983bd07aa39bc72d8d010a5a0eac78f8e3c9a5b116cb084d1fa2de503a37ac46108ce35ea0d9c6f509e606a40d986e709da2b0c9228cc082b713cc278815a8fd70e743f596068f6b1fdc40c841d0dd612e2155c2ab0d2e1ed268ec69d2a9134661e48efc9a2326bc7234d0fa5165862684c00b002a3f5a67dc8a52a16385a67cc1dd2b7533de00e889f04c233da4c7c01d020a04944c74077803a01dc039898e99ef23b40e94cdf812a03724cfc56f0f252526012843112910196109806492b325644cf4a079166281a66ac5b524ed25fe14a91a512fd300ea8d8cee973b0cec5bd44538a6e4a7c883444b88a62e747a9844b1eb917fe60185ff1ece3d72665c2d5211932fe8958db098cb029c0ec81d71505300e2ff8de71eba112c7ba4ba385da18125cec453089a119483c48e58e3a248a0e2c1c511c91a460e28690932307144c84121838a048248fc1c5123d065e0e28196932707144c94095838a02521a2c1c50689223e0e2888e8d1307143444aff838a2bfa248c1c509212c060e28b0096f707147ee433d838a0cf2563c1c5158d2dc60e28d66877307141dc4a21838a28822afc1c50abd28f60e28a3c924b071449240ef838a03ba5b7c1c51ef12d560e28d48870307141c04a23838a288a3acc1c50eb12d4e0e28d368f0307143c04097838a025a39dc1c50e7503c60e280f08bd307142f44b43838a3aea353c1c50d4d166e0e2859a832b07140ca4b35838a390a4dcc1c513712bd60e28cca93b307144ec49b1838a26c2096c1c5025928760e28a1c940f071450349c3838a270a50fc1c5143d267e0e2899e9167071445949a7838a269a416c1c5105920060e2880088ef071423b4511838a14423fcc1c50ff11fd60e287f48f7707143dd4603838a180a0d3c1c5034d1e5e0e287968eef07143bb4769838a1da23a7c1c50e9d1c5e0e287168e2b071438a470d838a1c32403c1c5100d1c260e287088dff071437f4635838a18d22f5c1c50bd5014e0e2805289ef071427b447f838a11fa23dc1c508f50f0e0e283c2872307141c8423f838a08fa0e9c1c503a510061e583c700bd07ce0e281f31e5905be275840102dd01be0378b348307137c0ed92f9233e060a51ac04d0d450dd6231837494234fdc508416b80364ca4315816b07e5) (q (ReplayFast.packedGroup 6 0x24cc345419182420d540ce8dc50eb205f208fc9b100bd0336090819d2416062c0c9835503320d7400e835b1e2a23fc8f280cd0e5e1a2c34683cd082503365ba81171186047c066875683130f44a04417b82f63c1a0c0d1df089505ee9638b7482d3008c176896282b7078c1ff81a0824722cc10e412186aa04848ef8022824313a422540f79d9e3a2cad840e580be162446e4089a17e3edc165909080bb078c8f588c702321da2017c169139e24e41ba8f7e8007049c099826880030004017808900ba000404480031cfa039407b813b1ad903de000808907f2118c74040e580020224017817b000202247208d9b01ca0b3c6b640e581ee03b48ba802e8113000c01787e501120ef407240f7889237ca044c00301120ef46d140898112000c07b83bd1c9503de001802f036603dc24282cf058635dc8bb8e2881ef03b407b82cf05863592044c7e5000600bc1de808901cb3a7422481a88113000c01781b3011235dc01f8d8301da066c88181190266062400e874f07f60482044c00307c600ba001c00308ba0004017808900b902360f393d8811306f400181b3078234cc68084471cc602242a28e711b2e0ebc0468dd105920eb2044c1bd01120f62046c27b22e102260d98003088e398c2fd84f109da1fc440b84a30cae18aa001c02f000606bc001802f01120644046801b220600ba046c02f032206dc01f801d07f2039401280ed011a0ff40ad40e582460ed409181b3011a17ec1d891e88113000c091802f003a02240728189105a2452072c003003a00bc01f8499011223b409181b30dee09dc1fc83b51b2e02341fd83d9081a17ec8f493eb01da397c3ef8e71024220f429b84bf22710236017803f1cc60f643f8874101ca357470d4089805e06cc043808d0112230c403878d1b06060420783eb1cc60ba470d418189e613bc27884c51971056e262960882470004017805d880e396a001c003024600bc076805d02b60644881405d805e0074076803f0002021c012805d08aa05ee2058e8082b700bc0ad81c104d1056e0d985fb100e47a2091c02f0816048a001c02f088611542058ea0800300040ad80030979056e000817b03020e8c0d984f309e20e6c0ad8ea51afa17ec8f4920500060eac1d383a51b8e011c2a6807b0439056ea07800382b605ec017840b07f6000a1cdc15b02f600bc1cd83e388c606a21cdc45d02b700040de8e6f07da503a000c1bd00020f643f687e10735000601783fb081605ec00080038006056c74840038fc61fbc27984ef000614141f1415b88aa3a52000c02f07f613cc27784f102b60e9c1d280070002140c1ce87d30fbe0f941eb8d06875f1df43ef83d882f706040bd802f075e0fec74643af830205ec0de8e63005e0ebc2068ea6875f13cc27885352c0e000c3ef83a70fa652a20bdc1bd02f60ebc680815b07db1f8c3f783d9805e10341fd88371ce10ebe0bd81bd005e10341fd8e711cbe581c3f687e1281e0f64737417b82f614bc1d7940e82f705ec39c87d31b6a36ac70a81b2875f00bc39c80030fa636d41fd8d9e837b101c0174181805e101c0c0802f07da06f422683ae87f3102c01743ed87da0604733841f074600bc20583f901ca200c3f0815b07aa34021fcc1b309de13c42768e1b0f1a517473a93d5198d0fb60c0802f0882101c1d7c40b1cd50e6ea0785391cdd06f601781af880e35aa0c0c443005e11240c081a988163ab20c0c44908a2060407288030fc205ea0c0c18102b61ce43e99403005e102c0d98eb71c5e150433f9394830306a40178139030106a6017840b1a2506062058d7a82f70f541e984bc8247117422a8d7a805f13bc27684f3197a00bc27181810dda13cc0d781a90dce13b409187ea805f00bc0c0845709e613b459780a1158500be017818109e613b45978bf50dda13cc0d781a90dce13b41ac812392463312017c4f309da2fd40c0812308ae13cc27681bd07f22cbc6608c93073600bc6c0817b1d7100be27984ed198a06045978457005e00cc37691630b2a4e7c1a98c7a873713cc2768181165e06cc30586ed0dce4bf43e38847096506f6017839b0be9060627684f309de32f4091818107ee0fe40de802f03660ebc1f68d7b089211546b98d77086212146b6852d07a635f21f6c4ed09e613bc65e81bd005e06cc231845d08a23a847568431090a3a041e9852d1d6d0ebe091802f1b02118c75c418189de13b42798cbd02ce00bc1cd81b309ce13942628f630825048e1f681b30302048c017839b09e613b466283af09da13ccb0486ed035e06a437384e512462cba25fc4ed09e606cc30586ed035e06a4373816710ea2cba1f6c1b303025824091802f0736138c1d7ce7f082506060919609005e0e6c0d98181282a130c20985f91ba50606b0484e50fd6582427184cd01f606cc30586ed09e606bc0d486e709da06043b888730d823312174c80501c9048e25f84ed09e6048c62d84ef197a0fb41f78a15037a115c0d986f30dda06bc0d486e707620ebc5618915165e02844918bf5198a0d4c1ac894518f6324c4a982a905d2211225fc4ed09e613bc65e83ed07de28540de802f073606cc253969301da13049b38f690a820f6c09885ea824706f409184a72409048e1fc81bd0246534445081b30bf613bc27684f3197a0fb450a8457005e00cc2b585270a520e743e99141097e) (ReplayFast.packedGroup 6 0x45c46185490e9e03dc70c8017019d06be0d78e128607045cadc820187aa0522058c05d034a02c40f1820103a605843d2945b06ba0c0c0de835b00e60eb44488f15032236cc36d81671faa03dc0cb83c7239d0c0e0f1805d0bee069405882010f4a2d0c039835b06ba0eb40e981630db60c0c00583b11e2a06446d986750c5615240cb804487631c2c38186fb134a4f0459a93288607017436d870b034a02c40f1820103a6058c0b087a5075a0d741818f15134a1ddc994893713950c0e02e86db03c617dc0d280b104021e945a1807306b60d740e9816102ce3f540c88db30cea0946315854901ed08060e186db034106961ae8073075e041408181e300ba066437a81a506aa03ec1d6807306ba0174305835b0da21b2c0de818b035e17344488ac906063c540c8825104022ef45ec86ef179508061008a89137e3a8c5e24201a2021f243d582db05be0ec41548bbb04022a021d8d1010f8a468c3968bcd14fe2ee440782250be109460c88b57169e2d2c5a691010f5238fa0d2c10500ba06641aa835d00e60ebc08181e3075a0d6c35c86fb0e061c2c047818b03a602ec44f80f10eee1e4c78a8a6716ae2d3c5ac8b4916a2064433c8855099e2d8c0d285552726094420d43af824e0494094805e875b1b6402e43ab8cea1a040b643a79a2203c2039c05d0db201ca155cafd1e29000600082aa874b000434a439b80021a821c0c00124950dd6000931a868b00048a342e980024f82143c001106506d600081b484e700043a3426f80021dd2135c00110f509a600088768423000441a41d1800220c20dec6d10d9608fa0c0c1991e2904860cc93b281631b6c8524073837a0604385805d024202c40c686cb0da2078c00e807300f6091c66b858c80e70c842b2824700e604ac3fa41bd816206641e981e3003a335c71d418180ba1b2c368808f03c602c40c6805d06ba048436887170d9608fc0c081d30e9e0d541909401033206f403d92b1048e121c4598fd2837b01743688321065a1a220c0c32d064204ac08c8c810caa15a4123415b82b631847cd415b807200d47a7412181620664090807b118d048609f80b189d202c40f1805d29ce06840b08fd5028e0f1c07b40b183c60174081810501620cb499480c902420ee444f85dc82430d7408181050162049c02e832d2652033409d813706423ebc36880c916a61cec2ce8246819b078c4478272816301741aa81e306ba1b44365818b01623c54066808f2a1e22440928a42819b091412691130e1102c602e86cb0da202c4385808f29c902c60c5805d0d961b4408286f503c60d7400e835b258e08fc03d8221049a24942a085d90ede520468c408f88f62d4a02ec35d09d2048404783550332007405880cd02b63714905805d06b608840d48efd14221c1ca40808f016203340cc81a90826064c0c581810122230a0d4c3c9079609320c0c0b1019a0174047920b0302007448a411b921e046a0c0c19303160d141088924811f017406680b1003a555c2df86d30316064c3668381145e287202ec35d06aa13a406680b1003a023c6e2805d03020a8202ec0b1019a13a41aa808f23ca139c0d481bd00f601720dec0b1019a13a41aa808f23ca06a40d981e3134a09ac44c801d008201ec73041a98332062c0818105113e1c2420983c90499023e04781a9011e078c00e870b0dfa1c1409081990316040c0828ac9166e16320d9c1e3034242940e1807723f906a606680b1003a27040c0d10d041a0724065807b11e5023e0f184e90b424794143808f0126139c0d0880713621da4202818682b71cbc49e40cd83020334058832109d2056a0a3d0a503c6051c0d081c300ed06061aa81a9033e03340c041a9819a008a09fc01d19ae065208fc04b28390336058801d1dc63d0409d811f019a36fa08fc13b1dc6062c0c9835506ba3d040cc80b10642040c0828127077204dc44f8777023e3c541e4824712321c549b3851719de09ba08fc13b09d237f2066c5850afe19dc0ce8a3c8163033408f80b1080a033208fc11f06b60d7409f819198be28fc5e18d63169d04fe066813f06aa1b4c090819d2092413c230904102fa010c075875919ea227ca7f413f8242066c1ae812103c604140d3805f068a263a08fc35d024204fc0c581910e12047a0c8c355024203340cc813f06ba023c2f081030321023e0478d9c83230d540c88121019a1b4c3ac89b90d9a062c0c9813f003a0d6c082889f01e2485c23c8b74832304fc090835b06aa064c0c5819103a6045c9b6817d0dfa1c2c5ba89b10d190646090818b0326066438286fd0e1604fc066835d003a0d6c0e48d0b035e17841808b75020604140e8868a827f03341ae8121003a0d6c0c8870b0dfa1c141aa81990326062c0d481c91a1606bc081810502762b244d1813f1b7e1e4c1978dd704f906be2c680f0835304840cdc1930771064606689b9003a0d6c0c88479065d06464dc801d145d03361ae8121033203341aa819303223c541dc8103020a049c44f89de83230484066819d06ba062c0c98355060a0d6c0c8832f1186040c082813b113e375c67790810c3634c20c8d20b0e5e26ac22783c9078e36fa066c12103320d741ad86b902ea0d5406681910e5e317c7cc904f209a3c64018853b06e6401c8f29043111a44e20c8c0cd02420674905835d003a0d6c36f819118be)))) (q (q (ReplayFast.packedGroup 6 0x3c7159217097d039601f819501320a2c1a9800f001a1b6c36a817d1c6a039415d860110864aba0cac0990086087c314921d007e09dc01e800f001a002c133813b024e04cc7f2819519e609d418f8327231a116c06e431f8516139c1b142758516460c1b186c9068226dc4614195aab2065418e82ba84cf18a4145827702fa556471a81950576147428781e7070e09d441d934b1aad05f60be83a11d823eaa10fc03f051609dc01e8043001636a41b186c9032a099c1a089b724660f0c18f8217043e1604126431f821e3bf4276831f05133afc144431f9f0e3e6c76c831f1f4d13b61df857d2b421a9c90e83a100c9139e3648341136e074a10ac50b0a2a085479a42f385e60a5c0e944c59c6a14746d244c3a33a06aa25fc01116ea04141b184bd8e5e1b2c259c6230edd124ea928a2287570eac72a8edd004e3c3a244c50b0a2e191473d44378bf610da1ffc89306cd02261ff808880a70054005881d0fce014a243c40307b51216393872317d911fe34e936e88f70b24768447982d2381a230c5fd008a18b222bc5490cdd11565059210889b0d64314443dab3e47dc227443b80ea01e44694431910601b4593441b858640f220bcfa9059640f21f1c62907c50ffe18283a11f6107260e481b90c5201042af43fd8e4e19b443287cf11790c8e1fa83da806f00e41914035806e00d4a4243f9a14a47aa1f8c7270e4233921d0c2d107410fb637f880107b50fae9a68c3e87cb105c42c43e38c3e3d721ecc63103a10f4651d8366879b128433543c58c0a548c50343b98cea06f4310862312150ec610c8a1f238a34aa1d6c2190f250eae019802d00723b1217ed08d0cbe4222177d15d0766159c17742f9808218a20bfc07b02fd0bc624f95de82df079c19583c5107d03767d58ef915e23fb2065c0eb2845004e159805703ce007409b803d0026067417881c301960a5c44f83871aba03b437c873106920d940b789c48197015c009819d026e049410b8aad05f5004e02b8139026e049400e80cb00260d344d040cb826e049402b8aad01960bec10b40cb955a015c01e8139026e079c00e80cb01ba2bd40e1896f070e47c437c87312c72131c03796a881972ab4092805703ce223c065896f11550bde1a686b685e300f44ee42e383ce045c6aa42c1898e4524b1c86ac857f3d7481f82c505990ace0f383870e6236a4314896284a32edc1858b76849353040424201980e55bc5f641f585463d3c22c9054835f091c70941a5a19621448114087810e000a0cac3632ab20d9a0c6c2a9207d05ee846827b203105ae0158ed2828b20242db412d87e20bf456584d315a1039631a8e34816301343518dbd10d101967cd8ed900bb28d47ce40458bfa039436d86d9265e04b40588045008205ac02e814502f60afc46c806482f72ab4385817b255e0bdc9838149240e079c78a8c5f1cd105ee1768793063a0d7c74495790642065202ec0b102d61c2c02085fd01ca4cbc09680450db20f6c46e817b0f26091c0c69451028a017478a81959c3e2d6a0c6c5fd01ca4cbc02280b111ba05ac385812d07b605ec123918328020d3c197417b85da181c91c9477092505ae2fe80e5265e04b405880450da21b2c0de816b07b623741788b9d16f61e341a7832f12324ac4886416b8db217f4072932f0da206f402081f50db623e4064812d016201143658aad028a01ec0b5940122fe288427a874906760d3c7c08c5f0f2629ca0b5c653087603da072c12d0db61b4436580e50e221e348bf80f681cb011405880e50e1605b2072c68107ae0392096c6d902f502c636c817b06a61b6cb4086d9028a2bf414540658036168c20940458db2019400793ed028a05ec05885fd26921b443658117025a06eca92818d02d604ec0a18044831b0be42c6412d936204b402240b18db217f415f800f00cb05ec0a285fd0db6104c0c6850d00ca0afc46c801b07e501960c6854102f6051436d841309321b440588353069e01945b781bd05f20f541248ed71d121e12032c6db028a05ec209818d01620acc19d80411aba17f49a486cb03ea0f54a96889f032a45249ac8d2f129212240324195aa8603da058c6db0da217f416096810161063636d814502f6104c2fe86d10d9607d40c682bf11b2006c2d18afe831b17f40c6417b8bfa05ec15e8549031b07d4290862a82f70cec2a486cb03ea05ec0de88fb07ea16b20bdc5fd06a61524385862b079205b20a2c17b008205141a98d5b220617f436d80f7087a0fec372417b808205141a98d5b0bfa0afc2a48a3f0c5505ae4ae8300828b101c36d91df28ba03da097cebf1f5102c600d83f31ca614340b54097a24a577a039c28d05c6242a02ec05f060a56244f78f8a808306941ae805d008217f41aa940123be28fc2748250808302c41ae805d003a0d5404b80411c1a145428685a508fe4ca2020c097016206940f183ad00e60d7402e801d06b61b44365819f031a04bc020807d19ae02b40ca81af12be0f3c463412f828a36cc0978db6828b0c140c88c8302f60a8c33f816c825f0eac151812f035d025e02e8355016206941ae80971c1a01f499440978e161c0c05883ad00ba00741d880970a920ff42d688fa812f02c40cf805d0bee06940f180f7012e08040a243b1816206340cf805d0bee1c2c0d281e300e60d741ad83ab0e1e0cbc31582a129a2) (ReplayFast.packedGroup 6 0x3e62728ca481eb00e40f180411962187c08181a129ce05840b28ca50e02347463a80f501f20c9465791e310e61f0c43686e3193a107c73a8899076e17fa07ac3050c520c9407a8c54820701040f1818f020618a4b1c95ef064a0cb45c681230f2503d66528fd501e9040e0208cb10c3e00e47ae88e9008232c430f8103064231541968caf0f4e31d41a88beb020b0cec13c410389ca0104658861f060a32940818c55065e015463a82a9278e40fc64e95432cb5040e0208cb1194a1a6c5c684cd0c3e0c141928caf23c621c443587ab0f6e040c153918105b231d40fb835117d5040e0208cb10c3e00e44748f5c81f33154a91818c81eb596c9e38c9c819b010465840b18f26198413a4091893e03d490a87bc808f0074684403980720d5c0488039008e040c08281e3019a03e40908099016104860e1889f120a1adc50f40b181f200e406680b7008e040c08281e30516062c0d380b1123d03e601c8099007203340cd88db01b903360668039013203760cc828a819b00e4081810503c603340c58cf6819b03e40ce8199031600e414280470082033413b8103020a078c1e48793024204ec093888f0f02131455081370f260374ae38657084e3682090c1050792040c0f18121078e247a090c04703c600544478b71022e0464347822881f306740cc8039050a0104066809104ee078cb01897d0c521a0c2558657024a049c1e483b5021e1eb46d084411dde3f8c83a8f211f42009c72840cd812259fa058ccf7111e045c50f409186a200e6023810303c600741d7809100720104058816500aa1e94314834d019a060444788db0bd6043c13a861b0332253a066c62928f2064482740b18122011c1d78103020a078c0c581d3113e1ddc0c08103008e0ebc01c810503c6062c0e9889f00820d8405880f9033206743bb809102ea0334090862928f240848618ff7217e3cbc7dd89bf09b60dca090c0411b520d8207cd373255d03360818105008e0ebc0f1818b03a6227c01c804106c202c46d481e51456349201cc19d008204dc0488047075e040c08281e3019a0cac18e94b300720104090818128f2421c7d5908d0a6e03e40b38a1f01b904861a68776819b04ec0488047075e040c08281e30316074c44f82f70302048406687811a161ddc2d588db0a2a143402a84910b161e4c13e42f785ee011c0818105075e078c0c581d3113e010409b813b01220c041979479210e3eac846908101f214dc677937b01ba526424a4301808228ea17bc041147618a2048c091008206746fa8d150b96151c5288267894e47a422740b18316011c0f18ee105ee2d52048c405031614740ce801d0a2a167c28688f50082580c21e4047803a040c08280b10336227c0c58199033a049c09b813b065a011c0f18041048e0d7c13388b311b6145cafd891523d202447bd8ee30c520a2c78a8cef01f251e487b40e581ca0c02058c07b008e0932032c1e103be2afa023c589008218a403d822103c600741e483bf07de049c7ec8a4b087224540238199016201943518f328873021c4478f1500c90fbe1f7807b07a657040f191cb12490fbe08283c90b120104314807b07a6040c0f1801d0966472c48f9517033a061c21c83ef119112ce08181050073227c0cd402d805a00e476c41c58e5e12ca078c70f01e107060e081c4897f191434842158a3608521f8c72b07e105ae01c816a885f006c4e8429f8b820a7a213c60b124d0fb6538822a874f04dc4d043a182e22df21afc91904990bee1bc884481e3391c07842d3822e0bea163c2c705a63cea18fc1f10a2e087428e85fd18090c3635583b085df2a341858a7e84eb2ebc13a8bb285630c3497c81ad1206209213ac31f176e0bbc57682b104ea2d6a158c31f176e0ac45c1869d05de2bb40ab871f03b6248a158c2ef063e0d2c158431f863e0d7c1a98b5a86bf0bbc57684dd17660bbc57692cb14f10c7e1778aed03b613745c18bb314f2109c92a42ef97660bbc53c84db063e47fc5ad431f86ae2e44020873f176d0bbe0208bb685632edc5c88aed175e57fc53c4289833e236213ac1db09be16d466a86eb2555099e0f195c10e29087e0459526835f0d84020835e832b37248234173856241cc83d844320ad039690b864d19e9033e06783151831033e609830b186500467d5908d20ba3cac43c823a801b0414006400f8e9a0b2c2ad400d807e00f40218011001e0034005819501ca04ec06781731bf901960588ebf00c905ce04c828b15fa1aa42e4826306a60d6413b8e2b0da20ee41f6817323b238645148221085d02c67cd8eed20b6414429b80b082e71b442f4854111820f6c0b9848b056105ce0de8843035d033e021803f032a039409d803d0d9e1b5436d813306a609dc008800f001a002c2718fe502e60f0c10f936d019e088436d921d01320a2c13b88db048e0efc6ff8064819f02641458359065e033c131860f09ee28e210fc4e30db6487436a86cf013209dc19083a701ba033c30786031cad039601f819501320a2c1a98277007a010c008800f001a002c07285c915fa098c354821f1086099c71584bd0da2023c0648481049a08ac815821d05de0a240324267807e026414583530086482c13392c7117e113a133d36d02f9087e04c803f06a60d6401e80430486043c77e821f2416576c798421f807a090c01f828b04c6)) (q (ReplayFast.packedGroup 6 0xf2c1da83c904ee3b8c201865709c736843f484590f591316262802309c20cac03e82d90cea05b41b344e1895613841e5814a89c3138402180610e19138625583cb1e1513161d78403098a12ac99684e122fe17fa270d32d19e1131625584c4828b14ec0a244c587964ac2259c039096304cc511426592b60a2c1328d2889232ca463b8c5725ca329a242c40b0dc9051e2668499016e051a237c1570369111e31c8210887b111c2228f5c887318549d5442d9f6a27ca215c0411655109e7a386be87df1cac2428bee87c7010c37a438d8b2615441c6852b0a1201341c687df0e6e10ac4ca83e88777093413a43af808604821c0c6c906cd0dce006890e86ab4a1c3fe9254866f03044b541b3807206ca180c25f146102c634780b085ef127c78242d98cb61b6c1e98967079205ca169caf31ad2356214ec1dd03c22a22136ceb317dd07c6acc8f3883b307740ec8a60830f030c2e99197254500d601a8f3c805f143429f82d3047a282c01792a9002a18ec11e92a900b6000c011402f85a608f41ac81f10a1e1434494832f0a8600bc14c829d067e000c0b4402f87a60b4c11e835903e2143c2868929065e0bd44ec85430ac20efc1368ad9030e03b401742d386a6143c0be8cf512c50b361538336858f1acc8eb42bf911e0a2a158c03923d50a8e37086eb0bcd0a260de8362850b00e432142819e7208cc7ac4279949e29d426f8a7a845304cc386421598aa190464e42138d720f8a0e2c6c70389067603d819c840304640b241f58072372a0f2c1ff133d069e01c8a1283430a8c0fa9056828f00e40a3419d8072218a0cdc58901320eea0c7c0392c3906367688ee905923b620b7c16f15d6063c0cd818d171d066e0b78aeb175a29dc1a68b810d3a25ec13a832b00c106360b78aeb175a010439f8bb482df29dc0eb818d04ea05bc5c08bad09ba21f4261882482df063413a861b020205bc5d0849d14ee075c5d68f4309ba21f4a808827104a2e3c406884708d60d3c20f8421176a2ea40d08512831b06340b78ba1175a126c53b819b176a1c7c444861f033a2ea4b11841f03434b4437583dd26ee2e620cdc18d02de2e845d6849b09ba0d3c0d3418d82de2e845d6849b09ba2e04080818d1b522e3a0b7ca7703ae2eb426e819b176a06840b7827510fa54044128b8f233a53f41a78b8082df29dc0eb8bad09ba066c5da81a102de13740d3d201171d06865d68a77003a128413a816f12561cbc323887f17322e3c11f83a301861cb42e6914a83372eb438f84dd023229dc0eb819b04ea21fc1d18b990186452c97c86eb104a211c462419d9bbe202c6c8419b8c3e040426e8a7703ae27ac43e955509420c2c41388250d321b145b987ab233a194c47186d70309018601c80608333137c158418f80822ed20c6d229233e48c20c5c5d30e524dda0c0c993270d059601c961880fb00e403e416382ae1a741c041618d0a09d20a2c5371db504fe252868e824303ac01c8106820b467c9134103980e040c5fe849b0402040c5fe8105014e301c24d834d06b62f7c9388c0e820b04146078a8b03ae040c5fe8c0709ba126c27d8825233a0484a7e834f17bd04860818bfd180e126c1004105980e4be44128847104e203438f810317fa126c2708a8b0202187c289888b296211bc34c809f1199040e6038103014e137409081051b523032082c101020a137429284a10c36209c406846b083e541a082c6310ca6191c5e98c0d0a4a1284413885d0616186c38941038082303c26d8c0f0206029c5458471027e30342508104827f05bc090d32b17d9041638f81df0a022094423919d104e203428981010c3e364407e86c5141e1a5c34c963f085a14d40a241039516077c081830510de2fb4195831d181a52545e9410383c600e408c84a7029103e611a822d05d503d616682bf05a20b1a066c5f1259a0a4a059c7f71f2902b60568b8d00f603d405980cd05062faa066c041196202cc12781e3015a2e3401c8fcf18aa03e465780f50136041431f80cd10b6211c08140cd995e32c430a8c550c7e18a442d8f5d0f320332082c49927b2486a066c281059240fc27288d8816703e465781e3015a2e3401c8fcf18aa18e407a80b3118e4ac41828499019a0d54658948d10b6211c08182891461040e6588ca50e021a6c8f140cd815a2e3401c81e31f9e315407c8caf18ea1e9c06640b3827e03d2056c10301f232bc07a8041015a0f4c6588beb195a10342bc85b5211102b60208cb102062fac07c8caf01ea00e40f1801d195a10342bc85b5015a02cc84483d7130d040e05b80f481f303d402a804126e903d601c8103103e1f0407a805518ea03e45e78ca481f346049b882a72466315207ac103103e1f0407a803903c603e40d094e70366070c0b2816323fa329463a918126e20a9c62a921705a608541098079134d03e66578103103221ac26684e91962478c34d80f88207033408184cd020a015463a80f910da1b8c64e841f2cb5041608184e5195e040c26680f5194a1a6c8f1887110ba048463a81052436327431b84b0820b0d445f586b90c5232bc30f80f50072078c08c8149093218fc62a810522b9048634d91e310d61edc3d3886d230231547888c9c8207187c35c80f50072078c0d094e7036605440b28ca50e0234745c684b918ea21b420f8c9d2cb632bc3148317217d) (q (ReplayFast.packedGroup 6 0x97228fc5cf12e914460b68d3a8a1f0284aed85051c8904c60988ceb2b16116c2ad44e3ac5a530c3788d3e896702ec06c444f8de200621dcc20916490abe157916c82db05b416c83d3089e052c0b682d9089e0f4c1dc805f0ce206f4310862300e61cbc36586ff2322028436d804123820034044853b09650ee62c4816d89561b6c22780a10a1e0ee432b85110cea05b413b83b509c5144622783b90295143e1dc86db03410ee62878675077205b2259c51f02e50ee61dc800d0965143e36d80890c4212ac6b091e902e5113e1ea844f0a1e0f5c7e2450f8db604dc0d08493827a0e02227c493089e1b2c4e144938e5e1414047444f8db618846b083cb02e647a40d041c5838a2ae2048c7250121111e0dd8492886714d421944318cba22ba1cbc0390a410706253859c833b12ac0ce402f8a8200ba0dcc1b903810e3e01c838e823f08b408f4361aac62aea000c63d00010c7e01c8d0e832f04dc0cb42418a1e0c7a0c4c1e303ea139401c92b12c361da4201839681df03bc01c82d90956078c0bdc3812b2503be16c803900460b640f1803901de045c190818907ae00e46878599240503be0508041065e090411e817b0e6a078c1b09479016e0d4414580ef04c90d868bf804105b2028401c827706c23a240cf844a82f70b6477c908d1fda3eac29b8af122222fe40bd440d8d5e0592204c039029510161b68446812f025c07f403780da00da133c4d3259500de4418037086107162108ab6836f3f3ca40419ba3e2472c09140d9932e577a050c099033602846fa840501b21024133959e81b3151428840a1836e07147718405089e066c2d7840d07a60f541de80d901422b3456185d321b201b47b58aba81b33b8c78c8f1b1e4e3b1c06c8f1c836f071402085af14be2cf40db8b270b2e2cba0e2c567036e01040cd8499038a55bc59441c583360f4c0208567036e220c2df84990b5e56f47c48b2114b6071445b83151661159e206844f03361b7424c84dd245a3c9405081db1dc612642d790d9157a56f455a444f8132113c0cd849902062a2402080a70b5e076cade8a84889f010404c80a70206066c24c8ee30b5e113caef8829109e10141ea83bd0bc61b7426e8ef32092415c06c9064889f0264081819b0956302439184a717f6126477185af080a1b742df85c517ea578c42688110db2113c20f8599095e149c5e8419b8132102420281731bfa06849f5859b033600f403a85670a75066e771805f033623722aac00d0241071677185c5038a15522d5cda907a113862d584e08b6f17e474b45ad802e0eca018cfab1e564234673803104761e0c82e8751076a0f2c83494271df116a632891e28b4b05041c042bb829602241ed429b85760af400b941081df03bc14d87f88b472a6c2d0c04114a5167e0b7911726561f343e587670ffe213c2d0859f09b629ea2d0c4db1735167eab784992656133403385d3279a4a1c35e809b004e167c0fa8aee8b3f02042688e1d102a0fa20eac16f03aa293c5748ae315c2228c94b41d58b3e2e4c53d8b9b03aa4a6a2cfc59f14de2e1c5c680c309be25aa2cfd29b0ce61f345cb8eaf14e909be1b780c104dd162e00689170036046a1cac3170af222043788d8882d70e544328aa702d62b5c56884a10b1516760f3832700f646622c5c7250c72186c33445858b9e45b21cacaa702d61f3c1ca8ac122022b421cac77315a20e541ab834b14ca06ac559439595a22a9c0b58ad7072a12642c2944f0c36413a2c2c639064e29ec56a857914ba21844278ddb15890e5654784a1208e0c9c1ca8a7a82d70c2c56b403783ba297a01ac03702d600d2298cf590a623d522c0c15b025e36dc75f8e5d22c504be097905a8aff2aa463b8e1718dd14f658c8b450a7a2c7a163cfe100e1007600e82c68ad3007451941c5803a071221dc01d0875159e00e8cde877300741dc4565803a2fca2b1c01d15f5155600e89b48a8f00744ff453f803a25b229dc01d138d0bfe00e82fe874f00741d34539803a182229ac01d1ed1132e00e84ca8a5f00742f4452d803a285a294c01d19b9149e00e8c048a4300744af451b803a24a2286c01d130d142e00e89348a0b00744994503803a23ea27bc01d11d913d600e88d6804b0074012446f86d611ba279d1c70825063e076818e89e30e2c92d946889df0c4c18a827489db185431b849d1afd13a693292f689cf17bc2f981d0871b0e343aa44e18dca16a46649356806700cc29a808107d2502c9f8916b28621a6c0eb815911c912f62a49394891329bc9958a74886b152423043f99c2e4a0c04f9334858300e41fc42278072539a0ead295244506de77190d882630b640874089850a596c021838103c602246ae9233026204d409981e7036e075420183c909120fd420383b50a92007414282c12382195c0d4805f043a09dc76b816f086a256414f87ad1b4212f4567844111763c847d082271fc512f65b08b670f162d9221ac2770a92007414282c100de1eb2044c381026204d409981e3036e100c00e868f136610d42a1857d013225b40218285098e01bc6ae80888703100c2708ee30656131409d83c9097a3894aed8039080e010c7718381144512f627084c50072101c1da83c9027604dc021832b1dc6152433e870d0646288c25e862d0e2e183c1b344bd8cea00740b6829f0979131627084c50956) (ReplayFast.packedGroup 6 0x10c09d82d9026e288c2a4840306460e0431486b90c5617dc2fc855f050a074c771805b038608fc01381cf20fa41d42209082839f073c7d18fa108823e9211fcef10da2300c307823e839f14ac1198db908a6164c82f41c385b23b8c7938f0d12e63b1c6dc8f1c81e303c416c813711ed03c601c81c3001a0bf409d82c702e600e458182c71dc604ec16c85c92652074c0e1800d1fca33bc20983f30b4e029c09b81270266122c26083c32a4a073c11087930da203c20e7c0fb0da2073c022858d0692091c5a694b716ad0b1e16381c285fb52cc1b342c7801a00e48e3816d1b520d9a0e1c03902662c0c09d8ee30e1a041c0e180ed14460bf431486db058d0bf6099816d0cea58e42eb42c7882618a49948fc907e509c66c98f9c83a700e477181d3026e3cca0e9cee31e2a0b64a24827700ce049c17e86fb0e061c2c33a81330e76471c44783ab1b7a500c3ee8753265209c4049841303a60a5c47e8793058e122c1bb42fd824e04cc77182771e2a223c44881bd0a0e0d9a17ac5491e1a11841be42d585aa086a15bc3cb056d0bce1e782b7878e1a3c14dc661045f08ac1dd4229869e1cc418e87f8843708bc10d896304520a6c0a1887885373b8c02d8fab20ba08ec795840b2b3d08be1e98229ab26086e1e489631dc6101c10d40298aa6012c014857a843700c41e5887882d355641074141876a41a205ac16900460cbc1c283c4805f3b8c35c827705060d741ac80af016a00bc0b686db008a0b64994832f09ee05042b287930a92160488180ed03fb04ec0b9414186ba00bc36886cb02da03241ac80af016a13dc19782f5028201141418ee30d7209dc02d840701cd050688191c101d204cc2c6821a81cf056c6db91630b2a3e4c7a482c9200900be0738ee3073e039c2a1802f03fa0504ac941fd805e02d4057829a805f039c141835d06b202d477186b904ee440c09b812101da04ec7c0802f073e150c7f2854303fa160c007827c805f00bc1cf40e786ba08a4073822f22064704074813302760c944d78b011b7d08be1a980e7041e008a073c2831dc6039c150840b1b89039e771835d04520adc11791032382039c07481330fe90ade397840f08223714287853f077a14141cc422f864a2782114c35305060d6405780b509ee08a411791df065e0d7415b84b10816112a14dc3d307ae1432117c32f1dc6384c50d854684530d6405a80af242208a4a4c822f026e04ec6e0422f82d20cba114d211065e0bd40ff8479026e04cc09d84cb1b81083e176829a83fb016c76c8f9b025f0e247c9405b81963ea4228805b1dee00f409d904d0586048481e40cba0fe032c82d805b07963bda065c05b1dee1144221818f20ed018e61f830680b7083c031907f019641340fe805b00ce3fd417e822920ce0edc7d48451025e0e3c20d42298196413402d82fd1f520dc40338ff5009a1474065904d1f5211441f1841a841f018c83f806700b63ea40158ff52112083c8338551266e0f1c82d420f80c60ef483f406380ce016c065824d209a3ea41b8802b1fea422422884990b7a198c24b88dd1fd609d48338063223652647e286490b15032e117907f00b64224107908d0cba11440658fa906e2019c7fa828520ee0f94114420f819608bc83f81fd00b6019c7fa845105e609dc1078f1485e7032c02d8fa906e242246dc8229876a419a107c20f05e6091c50c8229011218a2114c043008208a2179c549011218a498c832f265209f439886a50a5d083e14291550642022413e40cb83fa016c7d4802b00ce3fd4228905b025e36d413b8f150fba1d4ca1390670196423420b8feb06520d0421882f32932083c22491c721090bce1a0813305e5112626684511e2a09dc27093eb089241da218ca1907850ca67d4802b00b6416c6da87dd0ea6019c7fa942720ce105c7f580630ad607f409780cb211a3c5413b91e5035e444ca398895043a0ca4279441780b6019c7fa852921110e3e744945c81973ea482d8db50faa1cf40fe805b00ce3fd40978f15045e41fc8448451082e10c4065422f827611420fec05b00ce3fd40fe840708a204bc13b838e83fb016c0338ff508a2101c09782770a42237202dc3c9077e419c0fe822f209a11447d482d9211a08947f584170aae0bb402d9523078508be1178fa88a4309dc31944518b9a11448448fa90bba3d6a228c5e120b63d6c2e6867b0a42181c22890768a433d6c2ec85e118c6416cb3087dd0ea614822f0cfa91eb60b5484684350cf5177616c8cca8bb33d6c2ee907f028617622eecf5b0796117482d45d9a09a0b3c7d445cd9f523d6c167904c83fb416c02681fd0d45032e0658fea8a53012c631851d8d46416a265c56b0bae32ea1f5c4cb0a5214741f545cba86a47dc325951a8b9305b445645c582ae29120cac1950acd170605f80da8b7f0a0ca2b44ed973e2e3413a84ed176116be090817c84db2fc430b826c8a1f05b428745a9815a2c9a2cec32d0a21166e1138036890b0fec2424599815e3fba2b3d04107963baa2a2c71b0af2151437886eb298a199a2a2c71b0bce2134425885d108e16a229dd223288e3cfc67d45358092012c9dc45219dee3ea42ac8fea8a1305b434741e98b120cb415d4083810607a40a9c0c102a5097602580f282a7055c0a980cc8217042cb4a40f38b2a01fc01380712d2a1d2c8a0850901e6))))) (q (q (q (ReplayFast.packedGroup 6 0x327c31b82ab165232b455e81df196a46c401c81e3060a0c0c45c42ab996654e465680df09ba2af425094d3104e217440681df062e040430d947d08d619a464f841f0c62541a0e7c5e3062e179c1ca86f10b9e1744299866682cb174c70b91950fe501ce2c1851b00e64b5a06fc16517190346068827301be189a0b2c16500362d3a0b2c16f14de077c0b2891d1242073c1a8835315c22e4ca6784df0b6613a434b8b8702a60d520e7cb7902de29bc0b281cf00822e4c34e861726d1073e5bc816529722b820b2cb8d02ca2e2413a8a6f02de12ac0e18305064a2db40e78ae100aa2de4a8f87b31056126caef41cf970e05945c482750956070c1928b6d02220db45c680a102de29bc0ef87290186073c5c9872f02522e2c24d915282cb2e3413a887f074612a408c8a6f02de1ca40ef8b870186174c939914b00ce13340b2850f0c9d09fe57b95de84f7329c64f8d4d18ed084e0808212848b186c6bf404dad2a01240268482845f4ca48e3812126fe0bfa10fcc49189630943d38c1683e3097c69741c9862a22da0cfc6170a89066631b849d291906562ea87a310a617c42f381ff0ade0912079c57501e5054e2d881530e521dec3bc87530e8a06549c78961017a0f9a0cad2551052213c3b288230fee077c04f93e91c2e376ca13922282f701a42e041538ae21744a26415189ba183432f92750b0a513209cc639062215e452e41358b221a6c34f916c825305b4104411380f61022041c8a5288e33ec2a8804d0a561f143db80f280ff17c4025807f004e020a07bc0631dd503c625580cd80fa078c01c817a81172afc65984ad195e022c65b80f11656066426f80cd051a03dc63c91fb1bca0d5464b40f7819a022c65b8abf195e03c4595819917de0c04080821323822c0c1b940cd811632dc55f8cb3195e03c459592f91052213c412919d1046468c0cc84df0e5201945048a051866175406083371c620a4c9f18027013a165407b833101fa033207bccb3186617540458cb7157e32bc0788b2b25f2208c8d184df066e281450481991c62009c04e8829109e1ca49f180c1052616540a985b3052a012c98a87b718f20b9417440f1811632dc55f8cb3195e139426d92551052213c64b85d31c3a2fbc05b8226811710ac6578cb30e52022c0a880b982022eaa045ccb3195e2afc45483dd192e13741aa406380ce0f540ca8567208e110c0c7904480a7006c081404380722752012cebf0037009407880a11b76006c4a782fd08ca100c089401b808618a40508025003603c46dd86db0226118c1e38dbc8087018c012c407003603c4012803b894e3922012c407003603c420580f7094e102c01284b707f610da012c0a1080e320c078805b03e2118c20589068037010c20382770086028402d81290076014c05c801b004a022c64180f113de11740f8401b80360e5c6ad40b9808609dc094803b01e204ac09e874f0172067c20381a0825309dc02180a100b604a4078814b026a0b6480a852b13de3b9c09c8c8310ae1f4c39c840d239e0fec2058fe7120e51546ad8fd504f6216448491cf00de143c02280c9076602344094139880e010a09ac043080e03c4ac941298086103413b821f01e2102c0d040f184ee03c401c8b03268d03c6050804307a6010c09c8129026a3c54447813b11fe018c02d8277276e08bc32f9517129e360c8e383c70555018e255804384ee03c405085ab008607246de404380c6253c78a93b300b603c413b827f03ce0f249db82b70cba0c9c18e838504ea1e4c05a89c9076200e40218dc284ff018c78a80f104ee0d9ca298039004506a605080411b521cbc20183fe81e309fc0d4806301e2008a13fc1a901420b146de8063129e4ecc02d828501e25a9413f84451f4106a605082c5035236f2162c0a10393018c4a7845b276503c60508f15008209dc7449451063a27b2031c30704ee028403180f1039216ac18380a100c603c431481c99b761b6c22c811280c709dc18380a111fe0b141c7803906460d9c0b682c70a92010c0e493291606158c03142c784ee028478a82c5064606bc1a1803913760d9c36d816d058e063c9fd88dc86474364a5a42c7898e2bf2162c307014223fc6dd814b058e0c8c02d827705890b1e6dd88ff00b609dc19482c5835e3a2416282c6865343646d4807b24910c8e6d4805b029623fc9db807b0cc609d40098792860f4ecc2b689a285fb36ec2338dbc858f3e5c13f8f16835309dc0d4840084f73e8413d900e85571ac4155425d8a6a170211fc7c50f6e1f343b387d1285a03cc96041fd84ba0a520eacee30c663c5463280a7020615bc18281d50a32590c5fa41d582062facb008be483a7279c13088aa838705bc03081c303a607542878509099a15bc24492891b0e2e1a0eac0610c9e070c5c980612656074e0b78b8d15d22ec4284856f12d1070e030816f0e3a1ae40e18ae115d200dc2cf81d48387018401b816f0cae070c3398a6f170e073e97c8829109e1d9426f871d0ba6030c9c78d872296488caf1809f087d070e03080370d72195c0b78a75171a4a6c0e187cd0ba658f42cb87ff07f207520e1cae30ce62e5a0ddc359289d03b65c68b9f2a9629d2043c0f102760b6409b8dc101e2000c0dd803f010e04ec07685490702158c06491a681db03c401c910301da07f420580f181e20ed401c813301e2) (ReplayFast.packedGroup 6 0x3c942018f1a81fb018400d8a83016e037c0328001114605d40398ac100122ae44a084f910461fdc40c80e1156a0f84414884f003a3a3c07e926b038a129479140fd82be0d4455440e1a54206b49518ab480c301cc00095df10521d94032801b00c2026c05b93cd17c9018607080bb00c2065c09a40e181b2019c09a408b871a502a039c0090002228c0328abd03be3254a32806700aa069c13d401d8aee16cc2f140098002006c004801d01c201cc5418a5909ca02dc26d8f2480e701cc000801d0012019c0458b29012e030c590408b81160192070c01d00e6019c0328b2d011704fc255840c803b0024000801d196a2b0404b80c3193100760008009003a137c4518961035a4a3a00ec08b0001002603980011146002400e806d01fa000406f8009029200746ef88230fee468c03988a300ca0554a578c31192a31dc255930d25aa1ad40b883a1049e0e8c070834882ab037c0008ddf09be01b497a8c2b02ba361a0a4c8a3196a2b0461a8f6f2bbd0076039800901360004451801d14b213942cd80fd957a2a4c2ea800101be1404ac08823045a33f455a401d80ca01cc0048027095a000406f801b003a03c4594401d9146077c28092f5029230aa004c00111460554039801d004e12b400d80091652052459040098002228c0aa803700e600742808825233a037c034806509560a3401380a1003602740b189fd1402040c65a94af09be31dc12f80fd00121d0c3ee879504ae40a4813946907ee100c0d2416382aa007404e8073006e009c25680011146037c00d81631932174c9bb95bd2c5a164c6818577225d058e00088a3006e1404414884f104a211c8ce807301be007403484df02ba58b41518d870ba227944f496230b9e46ec07e861324b1057600084df00ca12ac03380df0ade08d41199047064a057488d899e82bb121c7e6401d806e000406f801b157a2a0c52c8f13156a174cade801d28990556039809b00ce04fa0a4c1df0ba64ddcade88151a0504fe0328135895601f40c440738002228c09a9465192a00040398135027e577c414876501ae026c2728226827f228ca328b20826b01cc00d8a8314b202f60b380b709ca010a039c00100e62b04045cddf1052213c00d8a83157a01b445180df01162ad42e995bd010a007655e8573158216cc1468ddf104e1eac45a801d15520c04153861f02020b7411882da803b47ec443801d0305022e414884f1046468c55e80df15262ad48c581e51c9901ce00088a328ca3264036800101be228ca3284df0a0220a43b280db035a213c64a889d01160a8cb11846700e5022e26f850110521d9406d946513ca32544f480d7013e02f40bd8825233a15dc039839d0fa603f439b407389be187c080963e803b18448d440018b5201b400d8beb195a2aec03280a11926030c255800119621cbc0b6850f06a631d41b5815706c21dac3fb82731c2e042410483a3264e329440d8c9c8003019425585a900362fac06f8135003a31541848000803b04d404585a9192601b400d8beb1576019406f8649027e4abc08b9239003a15bc11a82310d1e488c30587630f560404471401d8c924abc0ff92c7054e32b438e85d300da2aec05081870fe60f7442988490ece468c3db92231c9a4f440338c2f18ea0aec00e82b500e504fe3248c9d195a1c7464985d31576018c82392af145a472c08b9239057615bc2c1857d030e05943f983dd08e6214c1f587c32aca329209ac08b0b52324c0368cad1576019406f81351d3e45741d182a702ca385c939856f046a08cc3fd813f0f56523a09ac4710116019455d8cad1926195c06f8c55061203dc03190470946205c43f8a2d0fb20e8c88d808902ca500c693408b995a324c2d4801b17d62aec03280df060a0c94000887f0746446c4cf8164800331541b68abb195a1c7464980c30ba601b44fc89f5193a08540888163000231d404581350f661ec43d787ff036a213c143815902aa578c2f386990b664c0a09ac11106da32b438e8c930ba634149ad80f9185e0a9c1a283010ab9022e088836d1576324c0618cad0ba6488cb1a87630ebe30bc3d7827303a2097c166935a80cb019465795390292037c2bc8abb0116126490d8c931bb62134429885d0ffe385c1d192052a363ee4318861b0ccd022e032814901be32bc0458c9d2a7215e46498ddb109a2174163408b80ca32bc55d814901be129c045884d10a621743ff813918aa48147ca8c928117019465780df0292376c64940658292037c00d8249011628145048abf00ca32a4267925510461fdc17285770ae60b1417e8ca1192e1084267925510521d940bd884f104620643949223279a0d54af1806b010204d426b84b902ba50fa17ecabf094e48147ca8c96858b037c0a482490e522afc0458ca9099e495417285730aee20a442788230fee209c4088a09140a006c62c836d058a328408c84a7192e174c70b83a3092a578c09a83d885cb2afc0458ca9099e361c64b42c5893611a2124c2c50492136c26e8ac100822962124c149156a174c25080df0af20922163c3171ae90b160a480df0036077c2bc84a12bbe1094b1695d91052173c2e886150c3218344278f7d13d227948b642ab8ade0e8c0338486829332cc6568abd05562ca416282c7196a00e40f184a70232052418289ea858f0aac0208b28858b0aac59480411966)) (q (ReplayFast.packedGroup 6 0xa2c06f8127111d049605081b9057e3ca207ec0ed019a36a40838359063a04c40f380fd0f26101c05a821702761a4a07ec0ed019a36a418e80f1020e02cc03385bf06960d6409883570142016c00d83c9037e1e6c15e855b029e36343a681250596185c09740f18a2a58a41d640b3820e03341ab834b06b203f407681e71b5202cc09283171dd60c74098821f1df215e430b8ef51626306c0b589a9135a30a40df82a901e23dcc774412598921db458840b3819a36a41a5835901da04fc15983a7024a02cc3c9924902f904fe0668da906b203b418e813702624f9406f81bf0f2504c616c8cd9075903f606683590696033407680fd188a363418b831d01ed041e00d80ed01fa2f1c00d810702062f145df84a10849041e53e81df178903f66d480cc81e3075c24c801b09c658b4aec85d10c3218540a840cd819a000454a81dd0262041c39580ed09560c4c1bf87c90f5e03c41928c15027e1e4c1e482d901f904fe0ff9499279621fc61d40f181ba018c11540cd8262000407680cd062603c4b218a52819b04c4083800101da0c4c45b964310de126426684db0a1e03345894131820e00040768131027e2a6461c806101da000409f8a99116e590c29184991622019c18f413f83c215e418c84a1079a22dc6c785a28263000408380ed152a31142bc8319288e30da083c00101da2a5c62181dd020e3124b1b87cd105620842928c4b00822c3a083c4ab0002310c05080cd161e19cc625872f025256a499540fdab2604dc09840ed96ce03f4534816f03be1ca40838adb09ba13fc412919d01da06ac1a58b5e826b411c02e8f4c820f0d5c07640fd80020ab456d80410e7e2da2076c01b169103762c480dd1b520f5403180e583860c4c00040dd945a16241e9805f001a16bc2c483d301ba07cc20491c11b52070c120810e81bb16241e9805f001a028414580dd02da260c0838da905710386189806281bf3bec01140c7949a0fc47c28cae81870514883400984ea002427793050c3603b205ccc2f188a0e4c61d40b381ca4db202ec3d5027602cc1e9801b045601741e383bd04e23afc79f8eec80bb0f4c09d822b1db20f1c1de848100ba3e6a059c3d507a6006c7d3813b04560f1c75f905880fb113c169406d9812077c546406b8c52413a032c04100360be4a3c8039043501862778001800201ac032800900c201f4059806d099e495441188190fee126c0ef88a301722c8c19c8ca28173596c43f841f0746385c64c9565164101b6000806b00ca0024030807d0166133c92a882310321fdc24d805500da1b8c07040b3895a077c4518eab0936327cb2d887f083e0e8c64a84ff0186208c41487b50eca05649118b2900ce069a03ec00100d6077c03088a300121264032807d196a136c24d8c9f10fe0e8c64a84ff0186550441288290dd6211c3b2922300ce08042898b2880fb006c000800900c201f4059806b03be228c03284db093613fc41187f701fa01940f183810072002424c84e5034102ce5f880bd195501f6000806b03be0184451800900ca01f459684dd093613fc651882310fe02cc64c407d800201ac030800900ca037c00d807310461fdc24d80fd00fa2c840638b2280fb126c0398825233a208c3fb807d0172038207ecc911936031e0638e168173126c26d80731052213c00e8765104a467441187f7104e20340ef88a325ea126407e965b10fe107c1d18e1713ca02e437582a30d321a5c30f81010bca15cc23684f1030903f60ef8c8f17ce30b49118e172c020aac0f8407d89b6077c03e40e18afe31c4063c3a310fd02e630f936880fb1a74913845f26d101ce26d925480d70024000806b09362ada035c065000201ac0308ac11146037c00d887f156a0e8c55e85d309b62ae454188b1116a02f401b8a59236e49dca25914b104616cc2d88573035a031c3fb841907d21d143bc8697124501ae0358a5900c22b0434d800109a2002424c806500e61efc02a803903c62aa49969371153d01ce55e882b0f8646dc0d184b900db00e403e843c80d700040308ac100da4f3c41187f70d36228c55e9657083e20ac26880090932037c55a85d3289a01ac55b848f133d01ae2398475083a06c410840618002006c0208061150629641a98aa902ae01a455e406180ca01040b6872f0002028400d806100d60824653406b82da1cbc05083b90e5205b4397820917d20d4c2e280b880c30194020816d00121264000801b00c2040c053850f0e52283c07d84032b25018625680372b560d4c256806124aa208c41287b7233a4e44070406186a6292424840098012010401b80010036018455e8a8314b2530c1a9882509862aa2034c729017101860048041006e0004030801b01be01cc03484d309f620948ce939080d312b459480a711e2577c06c809706a6208c0358069163656ac3db88190dc64ae421489e281c32c6c9b88a49162901ce0048001008201840618c9516421ca40808a0e80c301940048041006e05b439780010142037c00d8209194e2c945f48c910e52577c97a83531492062c4118c730b8a314c6f287b72a25002603080010012246c03284eb095641ea030c0090002228c06f801b00e601845608ab9128213e441188290fee2064427801d01c22ad42e983df010a15cc07e8a83016e206445888b502ea0d44554836b0dc6139c3bd875d014a) (q (ReplayFast.packedGroup 6 0x1de0f380cd1f9d01ce9678719064e0654415807280ab0d5c13b800502de0d6403e808100ee293c57788d511a22b746d4827500aa0d2c56f40558c72077c2ea80c10e520dbc34e82e9074a0d141ba826b0ebe1e842ba85710f82072c02a80da80ef0d64040807d000a36a40ed816f0e5217541ab827500ee0d5c041816f0baa09dc060808509be4be4a5789751c620cdc41185b1013e012c03891a30e9652f4149408582de03040f681db0e5217541b7893f16ee18e41028203010a208c41491a30f6e07443b2884f05260a8c0e580db01e64f8a042c16f0c9e4952041c1db02de175404180c10be21e7c3d191a30f5e20ac3b388492bbe4be40e580db010a198c32c893f12762ddc04e809f05d60974085408382de1ca42ea807794f609e4535863900ee208c174834b14d9020618e807d000a05bc2ea835703ce36a44b7838704ea0d2c15386fb15f24abc0ff8081149e2b942f8928d05e102060b785d503b6020453d8b85174a03040ab839b05e102060ed816f0baa137c03b882323461edc2f893d114d901f6002816f0baa0d5c1b78ae917621c7403e831d1b5225bc13a834b054e2dfc5ca8af927a22e7c3dc863704d101f61a58da9163901de8db816e80d303042ea925528860cdc411852b0ae2468c3db805583fa46fa002c00500d2015407880771866022c1ae8353160e52e40404077800a015405980ed065a01dc2888c3480ef01a40028055152630c407886b9019e0d4458392f910461fdc05980ed065a1624255807b05760e8c70b8c2a80ab36a403480bf00a901a606f8005185e0d2c034400581fa001402acc4500ee022a002c107000a0c541bc803700aa1cac00d836901662a544ce8999161a22943e487cd0f8a1eac3b38083188e185c03e8c371d5258f429d809d013e034416f407d835a185c18a88a50f8e211c3e487ab0e56109c03e8cf90b6216cc2b8817902ee478c16f869705cd020e00d8bc501060d4c0404049914a1f343b387c90f561f141b4963d2a2214ec04e809f01a2012416b80e32d29020e35c831500aa2a5445287c50f6e1f343ff8767000a2c341bc8999133a00dc00d80b3186e165cb1e92871c2e488ca2380830b2615442ba82af0669001607e80050082022c623400581fa0de405980ed000a2a5403d81a7017103f607f80fd152903fe07e80550e5656fc3e687ff016603b403d84ab03d20e8c70b8c3681fb02cc0768589014203f4944956f099a136c26e84990b92067458940fd816603b439f859d1535015602a8c4b188602cc07680fd161e540c2ce8c4881fb01540208c4a80ab1ae407e86b9188601543398b0e81fb022c621405580aa310c067c0fd00d230d407f80cf162503fe4f88a9a81fb033c034808101fa1894a578b0681fb0204a578a52819f022c059819d01d901a66d48081003601a404580cf1789022e07e808a819f02cc076808100364b3c38c835700d2311c54a8b0d03ae237a034c35b06b2029c5e2810302ae01a2040cc250102309c5488c23017e033c60e4081810203fc614408181421cbc094808100822c12040cc231522049c04083591775049e60e8a9113e2308a07fcc231b521cfc60e408b800a313203bc077011630cc02089f1162103f605f8077000a30d462580cf8942072205fc005011602fc1ab8b13069652e461440bf8116001400d8bc881171cc405992cf01d902066128267184101de0028a99153601dc54995030b4101de00d835914f900160028077003629f203bc0051532020454980771e021f344158820810301dc38f835714a60d2c46f8a9080ef076c0f08a5306ae2a4a002c081000a022c1ab80768117001404080b301da30cc03b9289028e55ba03bc01b178d0016002808103be02cc0768039011602fc09381252bbe20bc3e7807701fa033c6ac40fd816603b403b812713ee304a078c01b177901de01c81e3022e01dcadc40bf8116077c05980ed060a185ca3e80bf185a01ec0d340bf8c2e077c38f83691ab222dc437842700fa1f1435d865901f9022e05980ed1862199403d81a718790016040835700a602cc0768327024e0d5c0ef871f011603c4aef95712b7a209c41288290dd620444238765109e178c097809b01fe035c05f8067000a01c4158874b0232006c39c8bb917824ec4964412f8d8606ca093c0b301da1264089412581763ef4463849900ce0362078c0b301da022c1ab834d0b6a2eec3d38bb8811700e408b88a705c6019c03b8499096502060788b11024a2c3c47081df024e208c41487f710321d94427812f0c2a136c21685b51612488c9e68e17250e009c040808a825f1c7c50185e6824f2c3c05980ed05e207045854125960e041e250956e81fb177c0e840f181e203f43398c3081fb03c4aff8c33131a137c4c481df299e13a42d9869702a60d5461540f181fa4b4ca5780f103be137c2748697299e16cca578107130226140a98355183d041e96981df09be13a434b94cf0b660d2c4a3894302a60d545df40fd89be077c6248617016603b40e0807b187a024418580fd182d03c65e3834b184d02ce11080b281bf006c5e240cd80ba460a059c0cd01da041c059806706b2037c0788f6481fb460c02e88a681e303346d480ed079249244b1805d021e460c7c840df820e03341ac8da903ce03b418e813101e203f40928793037e0c740f380a11e52) (ReplayFast.packedGroup 6 0x8e42b7807506ce1ae402280e680eb015c4d78137027a01b405a8b3906cd01a60f3822100ce36a40348231133e03dc09b831d00ea02d2034c3d71b521e4c0348137063a1d8403ac0c928cd01a611080490f2601a403a80791b5207dc0f380a100ce4364159838701ee00e437d82d11a4a0d9408d908b0bda0254117406983ce02841ab834b051601a415983a72c3a0a5c1c8404f87ae1e4a024c04900ce03dc11083d70f26013c0c08053808204f409b806d1b520c74029406d80820f44032404f8442012403380f707ae1e4c0278069827a04dc6d4831d06b2014ea338cd90169013e1108049016e102c000806701ee04dc02587cd0ece0f2c0ad83cb1dc60f54065812b027a01d400d809b00ce00bc141836308760fec24280d70fea04b4146901320ae1324836404b86f650f40ec404984420f5c11882231fd20c1418980130001010e0268043000a05bc00082750e5601240258061009e014c45b88bd17621f1c05e884708722e9a029ca7528de02f430e404f80c2078c01c809904ea00040b78499063e011c033807900c6142c4c880bb009e128453a404f8e564e4c95980d48097013c13a84a1008600dc027804d0132016c13a800102de006c002804b14e9013e02180010092013c53a81dd0036014c25381cd09d9014eabc864f1c45013eab780008093010c026801b000a0104027809904ea01242508041006e016c000816f009724bc4988ae901821cac45d95bf0cc614ac2b8939312fe4f4c025823e8093030402080370d7205bc000872b2ade24bc4988ae9172e0d4c0e68b7f27a6055c024404f84ea000453a9503149d0136021801b009a0104053804f0002299c4f88b56809f01342ce804d009e014c00d849919de01ec0348c03023a1bec381870b0c96008c98c808f07b501a603d806880a7006c03d805300d30efc1af405399de12640508c0323aa1bec38585cb050a08245a983da809f010c029801b07de01ec02680a100b601040538037000a013c190806900da01ac5418315151901b6002801b00a60104053832100d22fac18a8c0880d30fbc82384a700ba01a45448beb18122fec31b954b07fa182c2b782f31c1101a60358d8f1505013e02780c100da0c1403f88b7012e34c44ab895509ba01a203fcbeb18122f4431c824480db03041f7806b17d630241878bd112fe18e412583fc809f2a0c544894b1b1d0136021805300360014026804f00d901ae03595de80e70a7445b8c0b18122f4430a8e64809f01ec0d381e3033a00e40db804f17e22a3c6058c111802127c45b404f834e013c5418a89151a1994543404f818e069c03881a72b7e1f24027885d181206645fd4071815a2fbc0ef826c80db010c1b3406b90560652026c053003600140008a6703ba2d740c8885f009e2d5a021c00500aa010c0b7801b16ae24344888a671b5209d40358b5d09b60132035cda904ea006c1a78041169a52e40534043a7b6010a026c5d512ea01a471840439b52015402980550086013400d834d014e30240e0807b064e33bc03b8bd10616040409a404d80aa010c19881c1064e0014026801b00d6126408980a709be01b4546849f150d01b62ea80c112ea0cdc71892550b62009c41191a3052a0a4c02591db291601c2035c331000a015403580c103be577c04b827f01b23b54411859523b6009c8d1879519fe0a52035c06b069a017410980a680d701ec193918305de411a026c1c100360cc46008c11151e127c06081df2c5e025c13f8ed50a56165465f91da808700142ea81c100aa0dbc0358729008601b400d8c0112ee30444bc8a8f0c6e127c06081df05e2025c13f80d91046094c01381d1009a0ccc086827280db32345f18ab305ee31fa021c00500aa01ac39485d503820dbc021801b129a2f6c4a88a8117c2127c17880c103be025c31b88231daa074435d80688087001400d807300f607041938083014e00e415891fd00da1334357804280db33bc34e87290baa01fc0ef806d14fe1014415841480ff0ac408487290baa02a4411882f23460ba404280c1012e09fc19b826f013607bc12a807f02be0b042728964810b28dc54640838e520c9c26f815701064c1c07d889c81071264a3c888680e701ec19381e7022e3f3c8c182b101f6126400d80a71882377c0ed810480d7175403d81c1064e01ac08b82b1003631046058c0917ba2fec30a871d0a9d01ae035801b0b8d01ae00d8c0a80ab00141ab80551b520d2c0e0807b06b201dc0398aa3018201f42ea806b1682333c6348ce3190e075c042406b86b236a41a5807b00ee2a8c967871903820d5c0358c8518ce2cfc666869d02ae075c3ce406b9b520d2c1ac807b00ee2a8c9678719064e0d5c30b8b1703ae237c627830b00d501f65138ce080e701ec03b835903820d2c6d4835700e6076c03e80810182020c6728c8b19a631b4042c15705520c2c442408383b6020c6448cd118d6055c23f811108de1efa041c4df03b6185c0418c7d18a20c2c04840838c2e1e9c443849f18b902065698aa515aa1e9c557407d86ae36a41a581e706b201cc03d8077259e1c640e0832700fa05ac0ed94af15622aac54e830b2abd01f60ed836f01820654415876724aa577c0e5849902f2053408481b480e701ec03b92cf0e320704193853d00fa01cc0ca8b47166620ac178407d82d6298c52a87a714ad)))) (q (q (ReplayFast.packedGroup 6 0x102c1a3886680070084b14800107e202bc04d8087060a006c005828d00060fcc05d8e73081633e412c84d51ee100ce8c58004802f005c1958032801f002c024800e8067005c018805d010e0044005804900a208cc01a834b06ae0d64b5281f9079233cc0fd839d0fae210402d8305003625bc019808100fa16e429e88cd01a652bc26f859109d23222019c1f9001601240288233006a0f2467981fb073a1f7402d801b2d4a1f5c420875d0fa61f7c036806907ee00cc71b406d83f2002c0248051046600d41e48cf303f60e743eb884100b6006c03684cd07ee067ca188e3680db002c0248051046600d41e48dfc80d3002c4e996a8802f0a2c1278031010e002cb52801103f201240288233006a0f2467981fb073a1f5c42087dd0eba0894182801b00420004034835104be012c00287c5002e0a3a034c0210002021c01a805b060a006c07783630d7216e42dd80370b1e0062018c011005701a416c800b009200fc7d6823308f5004600880750022006c0058e6c8023101c008808700ba008404482750792002c25a85c300610046024801100d2100c2a4802b03ea01b41ac94b480db0a2c131826104be008400586c902da1b2c368832f0a72210c296402b8a920a2c1318021001616946ca81bb0a7216dc3688ac700d900460248ec30516093c1e48021060a002c002837108060fd401581f511de004400083591b5225bc1a5808d02c1004600d91070f061d6c3be87df004205bc2ea80492726012c3e291a305260a449868017018a336c008402b8806275a010c0490042093411083c9004b0094005903105864102010c021044200ac03ac08700af006c0058dfe8043008401fc00b00460b64473402b80420f240158087006b002c467402b8792008400588e680430c9c024856f048e006c110800b00ea01e401a808700ae1ba431980af007e375401c856f1dc6021c2a5801b001600ac8b887830ea21f6ca0194271d261a4c2b583b319760fec09984f501d2008421987f5053e0d8a02bc035010e01e477182210016015c02d403580f2006c1108034811f500c6db4079880e01e404782cb010e3b8c1108030811f01e4142808700ea002c81f9037088a40d203cc075011e002c2018078811f0b24045c56f1dc6006c02483b50fd101e681b81c71e9501d611083c70036017401ac049006a51c43c187db001636dca018fb280d3008c005c06900160f2403a8da9097a0ada03ac00b086a002c1d7806900ea0e0c1c2801b00160f2402488eb0ec245c43c1831d0ea20f142ac8e0680eb01a400583c900922892034c00b080e002c21a800b07920adc00583af00f201a400d800b07920124475876105aa11f411985311c0e09d403a81a907a101e677180690036002c1e4804900ba01b476183ed01861df43c382e100160f2402488eb0ec24b8423c4069801601e421a840700d101e61d7800a80d3002c1e48049049a091c1768ee30442006c76180c30efa450403c800b0792012412682470c0e0bb4771955900d22e8c132828b05322dec19689bd0bfd01a600d800b079201241268ee304423b0c061877d2282091c176806900f306bc022833100b60b547a493a71e1101a617695231dc60994034828a80db16941974045867627b200bc0c1018a028a008cecd07ce3b2a005c017007201b403c8017008a4db419d90170c02548c8bf878d0036028407580490116002c01f800d011e176c1508091069e36a40df94790021024602e81d51b09023e02e851700920c9c8e981d513f5022e44f83c280db005c01c801700ba01240368079002e01149b6833b22fe1e3400d805d0092022c785910d0dfa2904967948109f9022e03c80490486083400b804526da02841a583530b320dca03cc0170072005c02280792a46111c1e14079802e0114a9190170f1a0174024808b124a064c03c408b8a2e0864058808381ba06fa03cc017008a405c28b80491ade090a022c017007201e402282ed002e021c02e80a1009215548c181af28a20ad40ea854b120101e600b8039008a005c02e80490266460c03c81af088e0cf203cc555002d0116022801700ba0124036c55500bd011602483210486082c110801702420034026401780da0114314806d01060b6403c85fd00920c94a9d86051d6a005ca9789c2810701e404140858a82037490840838092052a03cc06d008a513a036d5930092258c00d8daf11d60b5475f828123420884343845480d30a5c3cb405388ae05b44be40498796012409b805280af33cc11d96a480a70f54029806701ee0b0c024818f206240dc22190348093014c00d80491cd9014e029803d0241014e00d80491d7e0f54050805b0a6e006c024815b220e564c02b877d0f0e01a49ca807b0086282c14683c100a501a616c90590bfa006c29b8049220e1dfc39e8657064a45cc71c953b1d6a41442a685ac80af006c0248ebf00ad01666d982c3059e3d2a02bc0670ace0b3c7a74053a0a2081c7ef40498092088403480e100010126027804900a601b4034813d025608849038057135e04dc0a18075004601640de8197139228349968cd9255901d6771816880b33b8c0118289037a244c1a1805913863362029c057044201b423b806927f2014c14b89bb132101b609b8ee3060a0884034800100360f2c0248067067e040c02d806d287a1f243c7804f03fe) (ReplayFast.packedGroup 6 0x20e0028a66810300145ae406f800a2a3a031c005180101860028a8880b300146054055800a2f5a029c0051821012e0028be0808f00145ff4043800a2a3201dc00512e100ce0028bd4806300145ab401f800a2f4200ac00517b9004e0028c08801b0b641e48ee30025001e0028103151a2fbc67d8bf6800b00141eb800d000a001c06e844d002900360198007048600c400a8033001a01740038005259e024c00f8568806700c402e8015000e001404180332306405a019c00702f90056002800701ba0f2400a83d327f6471c0b94015802a00141e4805d0101009622d8074802b001400380dd004a161c0189395002a0122018c00712c50096002800701ba01840244007800e017400282d907920202009ca4b00f201447168024800f001416c83c90076001416c83c92b2500160188039000e36a4002803300c6001c0f3835900f60e1c1a586fb00261e4c95782751e6e094444d830b295e2daa019c031026e0016003803306560934018805d0066001c399832b23ae12fcb18803100ba001c0f3819b000900ce019824d0066010c002c03100ba001c0f38f0b2306053408a800d0f2615a402a8004808700cc018805d000e079c1ac91cb2306048c66c829a8067001c1938031001a021c003831d06b247044ee80330f26571c01a40338062017404c918d13921232018c0310566001a018c007064e001c1a5832b06b218a410d80232b8e083c3c9402f83ce011c958808d0085005673b8068800f001c2558015009200bc03d80e4805f12ac115824d0385005600a8007005b02242558094802b001c2558fbf0002005451680e10385005600384ab00d201d400a80298926117403c4015800e0264228807d0a5612ac03483251f7e195c028802122360f6c262840303c60164287806f0052023c46c8033080e23a400a828b0122270a014c4070145008603e879300520092003c007060a5394030400b9da23d3c51a8f50800f0124003800b005a0ef41e38020805b01ec110803903c6011c0558ec300fa01d4028806908ba00bc03c400b8092001c0058039078e010403c806908ce513c01a400b8092001c01c80a5063d001e005807b0442026400383bd078e3f0c00c402181323f0c03d8221003301440108a3500f1001e00580070132016c03d8277050600c41fd84070032370403c8097005a1322003c00b01320a2c03d822104ee016c03e802b00ea01442958027005e0f6c03c80970d46001c22d8e8f006a021c04f8002805f01d41da8021283600d4043805280170024025800b0816019c04d8001005e0fc41b1843b090a264405d80d5025a0162005c03700020a0c017840b001e0fc41b1837f090a1f243e5885d109e026413b805b00f200c402c838b005a07bc4c58ae700161362025c04b0013129c02e800900d1012e0258137014b0f2c03a807908ba01a2025c00f00960256043808180ea01e422d803480970f6c04c828b065e0eac02d807d005601e4028806928d2118c08f805908f20094b2f809e801f0cbc0008df1009601d404087c901f60a143d5803f088a003a040c32f00ea09f41f6805380a60252021d52f231a02043c9804280ab0a3402a4043851a010a026c28d009900160e9800481471b24002400380063bfa04fc99b000902767d78004812f0a341af4095800612ea049c28d148d02461469672811f0a34a3d408b86360012042c003112d0206152800480fb000c7d3407980063e6a03ac0031f4501b6001823680d3000c79c405980063e9202bc0031f2d01460018ed88093000c7cc403f80060b7a01ac0031f5500ce14682168063000c7c9402b80063c32012c0031f0d00860018f9c803f18bc002401980063e7a00bd10d000900461058004801f000c7d04009800200dc17d8499260a00240808b3d11962cfa005c579039d000e05080030042002c024800f0456043c042817c801f003c0018024801f000c00783c9056e152404484070042010c024800300ba3c2c01c805f001a03ec005828b04c2098c4ee85630a4e2dd413e8134801f000c005805880070084001801b0022040c02d801700560f242b78087060a002c31981f92d4a003c67994690fa61f748a0875d0062006400083850706008400580391b5225bcb14830d16020a34049825b003e406200cd2830032077405240318792002c679804900a251a43e98739071614dc00d81eb0ba6173c2e889cd22c64eb430983bf20d100ae043800b00923eb41658878802f004404380170792015a00bc011010e015c00880870042022413a801b00ba016c29b800b009200d402884b50b8636e40a040118022006c0058049007e06348b88783080e1f6c04740118056006c0248ec30006016c29b91070f061f6c005803f031a008ca018db707ea15240088da9078e0ed49948503180623ba008c00b0042008c00d80491d8614dc88387830ea2063401f94270efa1f7c5338103060a00040458cfb05920bd49f390328007004401880870016012402d8051046600d40078017016e000c2b0800b004225bc0194003804200bc14180b700160c14000836300960cc451887c50f96468c4278087001601240288233006a003c05b8069064a000a034c561004200ce8e0821c8007008400080b7010e07e4005804900a208cc01a83c919e607ec1ce87d32282089400d83f1000600140198e4d07f6)) (q (ReplayFast.packedGroup 5 0xc40098579001a0164005c6170016021c01a400d801e000400d8005006236a4009857900120c7400f834f002a186c042400b8d72185c10d924900f9002600d8001001e001c00281e71b5243641c3805f0df61bf403382b3007200f40248099015a002c006809509be17b421783370139001e007801b000200146d48499002e0c7400e95df104e217400380090082026402e80368033026c10d40078002006c00b801d07a60c740a184991b5201f425383bd078e001c00c401d8002003c00d8005002e0c74182805d093236a40188013003e15e409c88650f2201b40ff861b0f260b6410d4017800201741594005803600046d492cf0e62001400b8075003a014c24f81c100c50076007800100364b3c002801700ea007401c809901f61c641938da909be22740d6896b00ce466c047401d80020c9c98340178002006c1938da90026004400f830b00910046000807b00ed00160078001259e1cc437e8719064e126402e801100d604940458017000a513c07a40118002006c02e8da900b2004c30b944f0435003e00d80a2801b014c18b80808017004c18b80308013028c029808102720152003c0a32bbe20a4427801d03be1d940bd88270f5e204439485790ae600ec019804709b6044425792c90c8203e42119465075216c428f4001800e006c048804900020f2416c8079006a009400380010036024402482d90792129c02e8e488003001c00d80a300020244054957b0f921eac024800b001a019404c800900ea003c03c810108b600fa004c00700360034032809100110036003800b00a2006c04880491dc6016c03e852b0cae0c9400680690956008488d83db0806143c055400d800e006c048802d0091002e003801b0122012409b80690016019408080988017001c00d8091009204dc0348143005201d2003c221002201ec006800b002201ec196801b00ea001c0d3808e800f002c0088305065a01ec03a807d00a2006c1108045014a021c0158035004e1974a0d8006808b006c04c8037820201a2008c01b044201ec0bf8049048602240268010801b08f4006400b80363db419684a706420c1424c80a30126002c020807300e1002e7b681430442006c196805d078e0ef418284990126025c19080a3014200dc04c807f09c60404631800a8033120400c4005800a0112026c005009902b6002836480cb0014032407f800a01fa038c00500e101ce0028072815700141e840a9800a0a72053c00503010296002863281470014081409f800a0bba04dc00528f1026600280a6812f00146984095800a3492049c00513b50246002819080bf001402f408f800a33ba044c0052901) (q (ReplayFast.packedGroup 3 0x10c00280830af20c5c003800b00de010459d8098800f000400d8003000a020c6d48043062e0122002c0010036000c6d483270022027c0244003800236a4004831d0006021c01a8005069e4db402b861b003600cc154804a800b000400d80030012021c01a8da90135000e00d8001000a001c0048305063a00340ef8013002a010404c8da9002e0b6436d8003014e101c0174017803600040038075000a0024182831d001a077c00980151b52008c0478229023202343858838802b003c00d800103ce36a402980810af21e24031808d2312013a009c0010d7236a4a59801b0d720062006c001001e006c00480051b52) (ReplayFast.packedGroup 0 0x30036000400780611b52)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34086 : (runProg 6 (evenMask 217) (s34086,get4 s34086 0) p34086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3910 := (m.poolC true [21] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h42 h76 h82 h88 h90 h94 h100 h102 h104 h106
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u104 (R u102 (R u100 Z2057 100) 102) 104)
  have u112 := (R u104 (R u102 (R u100 Z2067 100) 102) 104)
  have u120 := (R u104 (R u102 (R u100 Z2068 100) 102) 104)
  have u72 := (R u104 (R u102 (R u100 Z2069 100) 102) 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34086 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3688,Z7384,(R u1 Z3 1)⟩,⟨Z922,(R Z4543 u120 120),Z922,Z922⟩,⟨(R u102 Z1959 102),Z5407,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2953 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3885,(R (R Z7560 u24 24) u88 88),(R u1 Z201 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z4787 u72 72),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2212,(R Z5698 u112 112),Z2212,Z2212⟩,⟨Z3112,Z6587,Z3112,Z3112⟩⟩,⟨⟨(R u42 (R u26 Z478 26) 42),(R Z4176 u112 112),(R u42 (R u26 Z478 26) 42),(R u42 (R u26 Z478 26) 42)⟩,⟨Z1392,Z5086,Z1392,Z1392⟩,⟨(R Z2479 u40 40),Z5991,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3252 127),Z6842,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4321,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5255 u120 120),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u100 Z2683 100),Z6163,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3491,Z7166,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,Z7433,(R u65 Z31 65)⟩,⟨Z970,(R Z4648 u103 103),Z970,Z970⟩,⟨(R u42 Z2084 42),Z5449,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z2992,Z6415,Z2992,Z2992⟩⟩,⟨⟨Z261,(R Z3986 u72 72),Z7625,Z261⟩,⟨(R Z1177 u88 88),(R Z4832 u72 72),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u42 Z2254 42),Z5741,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u63 Z3137 63),Z6659,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4211,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u76 Z1428 76),(R Z5140 u103 103),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u113 Z2536 113),Z6031,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3268 63),(R (R Z6953 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z719,(R Z4358 u120 120),Z719,Z719⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5300 u120 120),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u113 Z2733 113),(R Z6212 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3540,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R (R Z7502 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z1016,(R Z4716 u112 112),Z1016,Z1016⟩,⟨(R u42 Z2137 42),Z5502,(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u63 Z3037 63),Z6459,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4032 u72 72),Z7685,(R u15 Z308 15)⟩,⟨(R Z1286 u90 90),(R Z4858 u72 72),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2339,(R (R (R Z5832 u103 103) u112 112) u120 120),Z2339,Z2339⟩,⟨(R Z3200 u30 30),Z6712,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u76 Z610 76),Z4252,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u94 Z1481 94),(R Z5189 u112 112),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2569 113),Z6071,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,(R Z7048 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z747 79),(R Z4458 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5321,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2788,Z6272,Z2788,Z2788⟩,⟨Z3596,(R Z7253 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3862,(R (R Z7533 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1052,(R (R Z4765 u72 72) u120 120),Z1052,Z1052⟩,⟨(R u42 Z2153 42),(R Z5643 u112 112),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3087,Z6540,Z3087,Z3087⟩⟩,⟨⟨(R u1 Z414 1),Z4129,Z7783,(R u1 Z414 1)⟩,⟨Z1341,Z5062,Z1341,Z1341⟩,⟨(R u42 Z2367 42),(R (R Z5870 u112 112) u120 120),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3232 63),(R (R Z6765 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4292,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u94 (R Z1548 u90 90) 94),Z5211,(R u94 (R Z1548 u90 90) 94),(R u94 (R Z1548 u90 90) 94)⟩,⟨(R u113 Z2624 113),(R (R Z6116 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3393,Z7101,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z768 15),Z4510,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1886,Z5361,Z1886,Z1886⟩,⟨(R Z2880 u40 40),(R (R Z6362 u24 24) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3644,(R (R Z7311 u24 24) u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3704,(R (R Z7401 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z941,Z4547,Z941,Z941⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5413 u112 112),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2961,(R (R Z6394 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z225 65),Z3910,(R (R Z7564 u24 24) u88 88),(R u65 Z225 65)⟩,⟨(R u94 Z1122 94),(R (R Z4795 u72 72) u112 112),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2219,(R Z5705 u120 120),Z2219,Z2219⟩,⟨Z3118,Z6598,Z3118,Z3118⟩⟩,⟨⟨Z512,Z4186,Z512,Z512⟩,⟨(R u26 Z1396 26),(R Z5094 u103 103),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u49 Z2524 49),Z6006,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3256 127),(R (R Z6887 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z702,Z4325,Z702,Z702⟩,⟨Z1659,Z5262,Z1659,Z1659⟩,⟨(R u100 Z2693 100),(R Z6176 u82 82),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3501,(R Z7175 u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,Z7481,(R u1 Z37 1)⟩,⟨Z978,(R Z4684 u120 120),Z978,Z978⟩,⟨(R u42 Z2090 42),Z5453,(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R (R Z3014 u90 90) u106 106),Z6431,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R Z273 u38 38),(R Z3998 u72 72),Z7647,(R Z273 u38 38)⟩,⟨(R u26 Z1236 26),(R Z4838 u72 72),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u76 Z2278 76),Z5745,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3153 127),Z6668,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4230,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1438,(R Z5145 u120 120),Z1438,Z1438⟩,⟨Z2541,Z6042,Z2541,Z2541⟩,⟨(R u63 Z3272 63),(R (R Z6957 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4365,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1788 u36 36),(R Z5304 u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2744 113),(R Z6220 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3564,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3826,(R (R Z7508 u24 24) u88 88),(R u1 Z90 1)⟩,⟨(R Z1020 u82 82),(R Z4726 u120 120),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u42 Z2141 42),(R Z5506 u120 120),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3051 127),Z6474,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4040 u72 72) u120 120),Z7742,(R u15 Z320 15)⟩,⟨(R u26 Z1296 26),(R (R Z4894 u72 72) u112 112),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2345,Z5855,Z2345,Z2345⟩,⟨Z3209,Z6721,Z3209,Z3209⟩⟩,⟨⟨(R u76 Z614 76),Z4262,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1499,Z5193,Z1499,Z1499⟩,⟨(R u113 Z2575 113),Z6084,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3328,(R (R Z7068 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z751 79),Z4468,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5326,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u102 Z2799 102),Z6292,(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3616,(R Z7278 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z147,Z3868,(R (R Z7538 u24 24) u88 88),Z147⟩,⟨Z1063,(R Z4769 u72 72),Z1063,Z1063⟩,⟨(R u42 Z2157 42),(R Z5649 u112 112),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨Z3094,Z6552,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z437 65),Z4140,Z7811,(R u65 Z437 65)⟩,⟨Z1364,(R Z5069 u112 112),Z1364,Z1364⟩,⟨(R u102 Z2394 102),Z5955,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3237 63),(R (R Z6793 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4298 u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5221,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2635 113),Z6122,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3399,Z7112,Z3399,Z3399⟩⟩,⟨⟨Z811,(R Z4523 u103 103),Z811,Z811⟩,⟨(R Z1896 u38 38),Z5368,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6368 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3651,(R (R Z7317 u24 24) u88 88),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R (R Z7406 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z951,(R Z4628 u103 103),Z951,Z951⟩,⟨(R u102 Z1969 102),Z5417,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u42 Z2971 42),(R (R Z6399 u24 24) u88 88),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u65 Z233 65),Z3950,Z7574,(R u65 Z233 65)⟩,⟨(R Z1151 u24 24),(R Z4801 u72 72),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2237,(R Z5727 u103 103),Z2237,Z2237⟩,⟨Z3122,Z6611,Z3122,Z3122⟩⟩,⟨⟨(R u15 Z531 15),Z4191,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1403,Z5100,Z1403,Z1403⟩,⟨(R u113 Z2528 113),Z6014,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3260 127),(R Z6914 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z708,(R Z4338 u103 103),Z708,Z708⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5266,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2705 49),(R Z6184 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3515,(R Z7187 u82 82),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R (R Z7491 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z985,(R Z4696 u112 112),Z985,Z985⟩,⟨Z2122,(R Z5461 u120 120),Z2122,Z2122⟩,⟨Z3018,Z6436,Z3018,Z3018⟩⟩,⟨⟨Z290,(R Z4005 u72 72),Z7673,Z290⟩,⟨Z1254,(R Z4847 u72 72),Z1254,Z1254⟩,⟨Z2303,(R Z5749 u112 112),Z2303,Z2303⟩,⟨(R u127 Z3164 127),Z6683,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4239 u112 112),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1447,(R Z5170 u103 103),Z1447,Z1447⟩,⟨(R u49 Z2545 49),Z6052,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3294 127),Z7027,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4426,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u100 Z1800 100),(R Z5309 u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2755,(R Z6230 u82 82),Z2755,Z2755⟩,⟨Z3577,(R Z7223 u82 82),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,(R (R Z7522 u24 24) u88 88),(R u1 Z104 1)⟩,⟨Z1025,(R Z4752 u72 72),Z1025,Z1025⟩,⟨(R u42 Z2145 42),(R Z5595 u120 120),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3062 127),Z6480,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z354,Z4121,Z7756,Z354⟩,⟨(R u26 Z1303 26),(R (R Z4900 u72 72) u112 112),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2351,(R Z5860 u120 120),Z2351,Z2351⟩,⟨(R u94 Z3216 94),(R (R Z6734 u24 24) u88 88),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨Z618,Z4267,Z618,Z618⟩,⟨(R u94 Z1534 94),(R Z5200 u103 103),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u49 Z2597 49),Z6094,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3357,(R (R Z7086 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z755 79),(R Z4484 u103 103),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1860 100),(R Z5348 u112 112),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u63 Z2811 63),Z6311,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3620,(R Z7286 u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3876,(R (R Z7552 u24 24) u88 88),(R (R Z165 u12 12) u36 36)⟩,⟨Z1072,(R (R Z4776 u72 72) u103 103),Z1072,Z1072⟩,⟨Z2189,Z5657,Z2189,Z2189⟩,⟨Z3099,Z6563,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z447 65),Z4147,Z7837,(R u65 Z447 65)⟩,⟨Z1371,Z5073,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5964 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),(R (R Z6801 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4305,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5243 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2652,Z6139,Z2652,Z2652⟩,⟨Z3456,Z7133,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4534,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1907 102),Z5372,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u49 Z2927 49),(R (R Z6378 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3666,Z7333,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3733,(R (R Z7410 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z965,(R (R Z4638 u103 103) u120 120),Z965,Z965⟩,⟨(R Z1998 u40 40),Z5441,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u42 Z2979 42),Z6410,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨Z244,(R Z3978 u72 72),Z7593,Z244⟩,⟨Z1168,(R Z4811 u72 72),Z1168,Z1168⟩,⟨Z2242,(R Z5731 u103 103),Z2242,Z2242⟩,⟨(R u63 Z3126 63),Z6619,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4206,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1412,(R Z5124 u120 120),Z1412,Z1412⟩,⟨(R u113 Z2532 113),Z6022,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3264,(R (R Z6947 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u94 Z714 94),(R Z4353 u112 112),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5289 u103 103) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2719 49),(R Z6196 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3528,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R (R Z7497 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R Z995 u24 24),Z4706,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2131 u106 106),(R Z5486 u103 103),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3025 63),Z6448,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4018 u72 72) u103 103),Z7679,(R Z294 u72 72)⟩,⟨Z1280,(R Z4854 u72 72),Z1280,Z1280⟩,⟨Z2318,(R Z5823 u103 103),Z2318,Z2318⟩,⟨Z3177,Z6695,Z3177,Z3177⟩⟩,⟨⟨(R u76 Z606 76),Z4246,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R Z1471 u30 30),Z5185,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2549 49),Z6063,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3318,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z743 79),Z4448,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1847 100),Z5314,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2777 u38 38),Z6244,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3591,(R Z7235 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R (R Z7528 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z1045,(R Z4757 u72 72),Z1045,Z1045⟩,⟨(R u42 Z2149 42),Z5606,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨Z3079,Z6534,Z3079,Z3079⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4125,Z7763,(R (R Z377 u24 24) u40 40)⟩,⟨(R (R u26 Z1310 26) u30 30),Z5057,(R (R u26 Z1310 26) u30 30),(R (R u26 Z1310 26) u30 30)⟩,⟨Z2358,(R Z5865 u112 112),Z2358,Z2358⟩,⟨(R u94 Z3221 94),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z622 15),Z4272,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1541 94),(R Z5205 u120 120),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u49 Z2610 49),(R Z6102 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3375,(R (R Z7092 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z761 15),(R Z4500 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1864 100),Z5352,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u127 Z2847 127),(R (R Z6350 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3637,(R Z7292 u82 82),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3881,(R (R Z7556 u24 24) u88 88),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1082,(R Z4782 u72 72),Z1082,Z1082⟩,⟨Z2198,Z5661,Z2198,Z2198⟩,⟨Z3108,Z6571,Z3108,Z3108⟩⟩,⟨⟨Z455,Z4168,Z7846,Z455⟩,⟨Z1382,Z5082,Z1382,Z1382⟩,⟨(R Z2475 u40 40),(R (R Z5976 u24 24) u88 88),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3248 127),(R (R Z6805 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z680,Z4311,Z680,Z680⟩,⟨Z1606,Z5247,Z1606,Z1606⟩,⟨Z2665,Z6152,Z2665,Z2665⟩,⟨Z3465,Z7160,Z3465,Z3465⟩⟩,⟨⟨(R u26 Z878 26),(R Z4539 u112 112),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5403,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2943 113),(R (R Z6382 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3682,Z7353,Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3699,Z7389,(R u1 Z4 1)⟩,⟨Z934,(R Z4544 u120 120),Z934,Z934⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5408 u112 112),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2955 113),(R (R Z6388 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3886,(R (R Z7561 u24 24) u88 88),(R u1 Z211 1)⟩,⟨(R u94 Z1110 94),(R Z4788 u72 72),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2214,(R (R Z5702 u112 112) u120 120),Z2214,Z2214⟩,⟨Z3113,Z6588,Z3113,Z3113⟩⟩,⟨⟨(R u76 Z486 76),(R Z4178 u120 120),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1393,Z5087,Z1393,Z1393⟩,⟨(R u49 Z2509 49),Z5992,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),Z6847,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4322,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u94 Z1644 94),Z5256,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u100 Z2687 100),Z6166,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3495,Z7169,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,Z7448,(R u65 Z32 65)⟩,⟨Z972,Z4676,Z972,Z972⟩,⟨(R u42 Z2086 42),(R Z5450 u112 112),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z3002,Z6416,Z3002,Z3002⟩⟩,⟨⟨(R Z270 u38 38),(R Z3988 u72 72),Z7626,(R Z270 u38 38)⟩,⟨(R Z1179 u88 88),(R (R Z4834 u72 72) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2267 u12 12) u36 36),Z5742,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u63 Z3140 63),Z6660,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4212,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1429,Z5142,Z1429,Z1429⟩,⟨(R u113 Z2537 113),(R Z6035 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),(R (R Z6954 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4360 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,Z5301,Z1765,Z1765⟩,⟨(R u113 Z2738 113),(R Z6215 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3542,(R (R (R Z7210 u24 24) u82 82) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R (R Z7504 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4718 u112 112),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u42 Z2138 42),(R (R Z5503 u112 112) u120 120),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3045 127),Z6460,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4034 u72 72) u112 112),Z7687,(R u15 Z309 15)⟩,⟨(R u26 Z1290 26),(R (R (R Z4879 u72 72) u103 103) u112 112),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2342,(R (R Z5833 u103 103) u112 112),Z2342,Z2342⟩,⟨(R Z3201 u30 30),Z6713,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u76 Z611 76),Z4253,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u94 Z1482 94),(R Z5190 u120 120),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2570 113),Z6079,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3325,(R Z7050 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z748 79),(R Z4460 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1852 100),Z5322,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u102 Z2789 102),Z6276,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3613,(R Z7254 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,(R (R Z7534 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1053,(R Z4766 u72 72),Z1053,Z1053⟩,⟨(R u42 Z2154 42),Z5646,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3091,Z6547,Z3091,Z3091⟩⟩,⟨⟨(R u1 Z420 1),Z4130,Z7786,(R u1 Z420 1)⟩,⟨Z1344,(R Z5065 u103 103),Z1344,Z1344⟩,⟨(R u102 Z2382 102),(R Z5871 u112 112),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3233 63),Z6767,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4294,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),(R Z5214 u103 103),(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2632 113),Z6118,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3394,Z7102,Z3394,Z3394⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4512,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1892 u38 38),Z5362,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6363 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3645,(R (R Z7314 u24 24) u88 88),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R (R Z7402 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z948,Z4548,Z948,Z948⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5414 u112 112),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2965,(R (R Z6395 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z226 65),Z3926,(R (R Z7565 u24 24) u88 88),(R u65 Z226 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4796 u72 72) u120 120),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2229,(R Z5706 u120 120),Z2229,Z2229⟩,⟨Z3119,Z6600,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z524 15),Z4188,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u26 Z1398 26),Z5096,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u113 Z2525 113),Z6008,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3257 127),Z6895,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4326,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5263,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2695 u120 120),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3505,(R Z7176 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,Z7482,(R u1 Z38 1)⟩,⟨Z979,Z4688,Z979,Z979⟩,⟨Z2099,(R Z5456 u103 103),Z2099,Z2099⟩,⟨(R (R Z3015 u90 90) u106 106),Z6432,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z281,(R Z4000 u72 72),Z7648,Z281⟩,⟨(R u26 Z1239 26),(R Z4843 u72 72),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z5746,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u127 Z3154 127),Z6672,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4232,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u76 Z1439 76),Z5146,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u49 Z2542 49),Z6044,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3273 63),(R (R Z6958 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4366,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1789 u36 36),Z5306,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2745 113),(R Z6223 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3566,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3827,(R (R Z7509 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R Z1021 u88 88),(R Z4728 u120 120),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u42 Z2142 42),(R Z5507 u120 120),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3056 127),Z6475,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4044 u72 72),Z7743,(R u79 Z340 79)⟩,⟨(R u26 Z1297 26),(R Z4897 u72 72),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2347,Z5856,Z2347,Z2347⟩,⟨(R u94 Z3210 94),Z6723,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u76 Z615 76),Z4264,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u94 Z1528 94),Z5195,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R Z2593 u82 82),Z6087,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3351,(R (R Z7082 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z752 79),Z4470,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5341,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R Z2801 u120 120),(R (R Z6294 u24 24) u88 88),(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3617,(R Z7279 u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z153,Z3873,(R (R Z7541 u24 24) u88 88),Z153⟩,⟨Z1065,(R Z4771 u72 72),Z1065,Z1065⟩,⟨(R u42 Z2159 42),(R Z5650 u120 120),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z3095,Z6555,Z3095,Z3095⟩⟩,⟨⟨(R u65 Z440 65),Z4142,Z7833,(R u65 Z440 65)⟩,⟨Z1366,(R Z5070 u120 120),Z1366,Z1366⟩,⟨(R (R Z2397 u106 106) u112 112),Z5956,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3238 63),(R (R Z6794 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4300 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5235,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2636 113),Z6131,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3451,Z7117,Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4524 u103 103),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,(R Z5369 u112 112),Z1897,Z1897⟩,⟨Z2912,(R (R Z6370 u24 24) u88 88),Z2912,Z2912⟩,⟨Z3661,(R (R Z7318 u24 24) u88 88),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R (R Z7407 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z960,(R Z4632 u103 103),Z960,Z960⟩,⟨(R u102 Z1975 102),Z5432,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u26 Z2972 26),(R (R Z6400 u24 24) u88 88),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3958 u112 112),Z7576,(R u65 Z237 65)⟩,⟨(R Z1153 u24 24),(R Z4802 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2238,(R (R Z5728 u103 103) u112 112),Z2238,Z2238⟩,⟨Z3123,Z6612,Z3123,Z3123⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4192,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u26 Z1405 26),Z5101,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u113 Z2529 113),Z6015,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),(R Z6915 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4340 u103 103),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5267,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6186 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3517,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R (R Z7493 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z986,(R Z4698 u120 120),Z986,Z986⟩,⟨Z2125,Z5462,Z2125,Z2125⟩,⟨(R u63 Z3019 63),Z6438,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4006 u72 72),Z7674,(R u102 Z291 102)⟩,⟨Z1273,(R Z4848 u72 72),Z1273,Z1273⟩,⟨Z2304,(R Z5750 u120 120),Z2304,Z2304⟩,⟨(R u127 Z3165 127),Z6684,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4240 u112 112),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1467,Z5182,Z1467,Z1467⟩,⟨(R u49 Z2546 49),Z6054,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3297 127),Z7028,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4428,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1817 u103 103),(R Z5310 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2764,(R Z6232 u82 82),Z2764,Z2764⟩,⟨Z3578,(R Z7224 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3831,(R (R Z7525 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z1037,(R Z4753 u72 72),Z1037,Z1037⟩,⟨(R u42 Z2146 42),Z5603,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3063 127),Z6488,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z364,Z4122,Z7758,Z364⟩,⟨(R u26 Z1304 26),(R (R Z4901 u72 72) u120 120),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2352,(R Z5861 u120 120),Z2352,Z2352⟩,⟨(R u94 Z3218 94),Z6738,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z619 15),Z4268,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u94 Z1535 94),Z5202,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u49 Z2598 49),Z6095,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3359,(R (R Z7089 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z757 79),Z4492,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5349 u120 120),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u63 Z2814 63),Z6314,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3632,(R Z7289 u82 82),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3878,(R (R Z7553 u24 24) u88 88),(R u76 Z175 76)⟩,⟨Z1074,(R Z4778 u72 72),Z1074,Z1074⟩,⟨Z2191,Z5658,Z2191,Z2191⟩,⟨Z3100,Z6564,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z449 65),Z4148,Z7839,(R u65 Z449 65)⟩,⟨Z1375,Z5075,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5968,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3242 63),(R (R Z6802 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z669,Z4306,Z669,Z669⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5244 u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2654,Z6147,Z2654,Z2654⟩,⟨Z3458,Z7136,Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4536,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1923 u103 103),(R Z5392 u103 103),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u49 Z2929 49),(R (R Z6379 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3668,Z7338,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3735,Z7411,(R u65 Z28 65)⟩,⟨Z966,(R (R Z4640 u103 103) u120 120),Z966,Z966⟩,⟨(R Z2001 u40 40),Z5442,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u42 (R u26 Z2981 26) 42),Z6411,(R u42 (R u26 Z2981 26) 42),(R u42 (R u26 Z2981 26) 42)⟩⟩,⟨⟨Z247,(R Z3980 u72 72),Z7607,Z247⟩,⟨Z1171,(R Z4812 u72 72),Z1171,Z1171⟩,⟨(R u42 Z2243 42),Z5738,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3127 63),Z6623,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4208,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1425,Z5127,Z1425,Z1425⟩,⟨(R u113 Z2533 113),Z6023,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3265 63),(R (R Z6949 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z715,(R Z4354 u112 112),Z715,Z715⟩,⟨Z1712,(R Z5291 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2727 113),(R Z6199 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3536,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R (R Z7498 u24 24) u88 88),(R u65 Z62 65)⟩,⟨Z1004,Z4708,Z1004,Z1004⟩,⟨(R Z2133 u106 106),(R Z5495 u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3030 63),Z6454,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z300,(R (R Z4020 u72 72) u103 103),Z7680,Z300⟩,⟨(R Z1282 u90 90),(R (R Z4855 u72 72) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2319,(R (R Z5824 u103 103) u112 112),Z2319,Z2319⟩,⟨Z3185,Z6700,Z3185,Z3185⟩⟩,⟨⟨(R u76 Z607 76),Z4249,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u94 Z1478 94),Z5186,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u49 Z2550 49),Z6064,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3319,(R Z7040 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z744 79),Z4452,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1848 100),Z5315,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2778 u38 38),Z6248,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3593,(R Z7237 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,(R (R Z7529 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1046,(R (R Z4760 u72 72) u103 103),Z1046,Z1046⟩,⟨(R u42 Z2150 42),(R (R Z5628 u103 103) u112 112),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3080,Z6535,Z3080,Z3080⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4126,Z7765,(R (R Z378 u24 24) u40 40)⟩,⟨(R (R u26 Z1311 26) u30 30),Z5058,(R (R u26 Z1311 26) u30 30),(R (R u26 Z1311 26) u30 30)⟩,⟨(R u42 Z2360 42),(R Z5867 u120 120),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u94 Z3222 94),(R Z6752 u82 82),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4282 u103 103),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u94 Z1542 94),Z5206,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2621 113),(R Z6104 u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3378,(R (R Z7093 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z762 15),(R Z4502 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1868 100),Z5357,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u127 Z2850 127),(R (R Z6352 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3639,(R (R Z7307 u24 24) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3882,(R (R Z7557 u24 24) u88 88),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1083,(R Z4783 u72 72),Z1083,Z1083⟩,⟨Z2203,(R (R Z5683 u103 103) u112 112),Z2203,Z2203⟩,⟨Z3109,Z6580,Z3109,Z3109⟩⟩,⟨⟨Z459,Z4170,Z7848,Z459⟩,⟨Z1388,Z5083,Z1388,Z1388⟩,⟨(R Z2476 u40 40),Z5978,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3249 127),Z6808,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z689,Z4312,Z689,Z689⟩,⟨(R (R Z1627 u24 24) u30 30),Z5252,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R Z2671 u36 36),Z6155,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3467,Z7161,Z3467,Z3467⟩⟩,⟨⟨(R u26 Z879 26),(R Z4540 u112 112),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5404 u112 112),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2946 113),(R (R Z6383 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3683,Z7356,Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3701,(R (R Z7398 u24 24) u88 88),(R u1 Z7 1)⟩,⟨Z935,Z4545,Z935,Z935⟩,⟨(R u104 (R u102 Z1962 102) 104),Z5411,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2956 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3902,(R (R Z7562 u24 24) u88 88),(R u1 Z213 1)⟩,⟨(R u94 Z1111 94),(R (R Z4791 u72 72) u103 103),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2217,(R Z5703 u112 112),Z2217,Z2217⟩,⟨Z3115,Z6591,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z496 76),(R Z4180 u120 120),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1394,Z5090,Z1394,Z1394⟩,⟨(R u49 Z2510 49),Z5996,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),Z6870,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4323,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u94 Z1645 94),Z5257,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨Z2688,Z6168,Z2688,Z2688⟩,⟨Z3496,Z7171,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,Z7475,(R u65 Z34 65)⟩,⟨Z973,(R Z4680 u112 112),Z973,Z973⟩,⟨(R u42 Z2087 42),(R Z5451 u120 120),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R Z3012 u106 106),Z6426,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z271 u38 38),(R Z3990 u72 72),Z7631,(R Z271 u38 38)⟩,⟨(R Z1180 u88 88),(R (R Z4835 u72 72) u120 120),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u100 Z2276 100),(R Z5743 u112 112),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u127 Z3151 127),Z6663,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4222 u103 103),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1430 76),Z5143,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u113 Z2538 113),(R Z6036 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3270 63),(R (R Z6955 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4362,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1786 u36 36),Z5302,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2739 113),(R Z6216 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3543,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3817,(R (R Z7506 u24 24) u88 88),(R Z87 u82 82)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4720 u112 112),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u42 Z2139 42),(R Z5504 u112 112),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 Z3049 127),Z6464,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4036 u72 72) u112 112),Z7735,(R u15 Z314 15)⟩,⟨(R u26 Z1291 26),(R (R Z4882 u72 72) u103 103),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2343,(R (R Z5834 u103 103) u112 112),Z2343,Z2343⟩,⟨(R Z3203 u30 30),(R Z6714 u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u76 Z612 76),Z4254,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u94 Z1483 94),(R Z5191 u120 120),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2572 113),Z6080,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3326,(R Z7052 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z749 79),Z4464,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1854 100),(R Z5323 u112 112),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u102 Z2796 102),Z6280,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3614,(R Z7255 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z139,Z3864,(R (R Z7535 u24 24) u88 88),Z139⟩,⟨Z1057,(R Z4767 u72 72),Z1057,Z1057⟩,⟨(R u42 Z2155 42),(R (R Z5647 u112 112) u120 120),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3092,Z6548,Z3092,Z3092⟩⟩,⟨⟨(R u1 Z426 1),Z4132,Z7804,(R u1 Z426 1)⟩,⟨Z1356,Z5067,Z1356,Z1356⟩,⟨(R u102 Z2383 102),(R Z5872 u120 120),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3234 63),Z6776,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4295,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u94 (R Z1551 u90 90) 94),Z5216,(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u113 Z2633 113),Z6119,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3395,Z7104,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z787 79),(R Z4521 u103 103),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1893 u38 38),(R Z5365 u103 103),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6364 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3647,(R (R Z7315 u24 24) u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3710,(R (R Z7403 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z949,Z4550,Z949,Z949⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5415 u120 120),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u42 Z2968 42),(R (R Z6396 u24 24) u88 88),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u65 Z227 65),Z3930,(R (R Z7566 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1129,(R Z4797 u72 72),Z1129,Z1129⟩,⟨Z2231,Z5707,Z2231,Z2231⟩,⟨Z3120,Z6607,Z3120,Z3120⟩⟩,⟨⟨(R u15 Z525 15),Z4189,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1399,(R Z5098 u112 112),Z1399,Z1399⟩,⟨(R u113 Z2526 113),Z6011,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3258 127),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4327,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5264 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2700,Z2700⟩,⟨Z3506,(R Z7183 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,Z7485,(R u1 Z39 1)⟩,⟨Z980,Z4692,Z980,Z980⟩,⟨Z2109,Z5458,Z2109,Z2109⟩,⟨(R (R Z3016 u90 90) u106 106),Z6434,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4002 u72 72),Z7651,(R u102 Z282 102)⟩,⟨(R u26 Z1241 26),(R (R Z4845 u72 72) u112 112),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2295,(R (R Z5747 u112 112) u120 120),Z2295,Z2295⟩,⟨(R u127 Z3162 127),Z6675,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4236,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u76 Z1440 76),Z5147,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u49 Z2543 49),(R (R Z6046 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3274 63),Z6977,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4367,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1791,(R (R Z5307 u112 112) u120 120),Z1791,Z1791⟩,⟨Z2750,(R Z6227 u82 82),Z2750,Z2750⟩,⟨Z3572,(R Z7215 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3828,(R (R Z7510 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4732,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u42 Z2143 42),Z5508,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3057 127),Z6476,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4046 u72 72),Z7754,(R u79 Z343 79)⟩,⟨(R u26 Z1298 26),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2348,(R Z5858 u112 112),Z2348,Z2348⟩,⟨(R u94 Z3212 94),Z6729,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u76 Z616 76),Z4265,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u94 Z1529 94),Z5196,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2594,Z6088,Z2594,Z2594⟩,⟨Z3352,(R (R Z7083 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z753 79),Z4472,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1858 100),(R Z5344 u103 103),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2806,(R (R Z6295 u24 24) u88 88),Z2806,Z2806⟩,⟨Z3618,(R Z7283 u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3874,(R (R Z7542 u24 24) u88 88),(R (R Z163 u12 12) u36 36)⟩,⟨Z1070,(R Z4772 u72 72),Z1070,Z1070⟩,⟨(R u42 Z2161 42),(R Z5651 u120 120),(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨Z3096,Z6556,Z3096,Z3096⟩⟩,⟨⟨(R u65 Z441 65),Z4144,Z7834,(R u65 Z441 65)⟩,⟨Z1369,Z5071,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5959,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3239 63),(R (R Z6796 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4302 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5236,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2645,Z6135,Z2645,Z2645⟩,⟨Z3452,Z7131,Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4530,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1905 102),(R Z5370 u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2914 49),(R (R Z6371 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3663,(R (R Z7319 u24 24) u88 88),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3725,(R (R Z7408 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z961,(R (R Z4634 u103 103) u112 112),Z961,Z961⟩,⟨Z1989,(R Z5439 u112 112),Z1989,Z1989⟩,⟨(R u42 Z2977 42),Z6402,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3959 u112 112),Z7577,(R u65 Z238 65)⟩,⟨(R Z1154 u24 24),(R (R Z4809 u72 72) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2240,(R (R Z5729 u103 103) u120 120),Z2240,Z2240⟩,⟨Z3124,Z6615,Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4194,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u26 Z1407 26),Z5116,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u113 Z2530 113),Z6016,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3262 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u94 Z711 94),Z4348,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5286 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6194 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3524,(R Z7196 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R (R Z7495 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z990,(R Z4700 u120 120),Z990,Z990⟩,⟨Z2128,Z5463,Z2128,Z2128⟩,⟨(R u63 Z3023 63),Z6444,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4007 u72 72),Z7677,(R u102 Z292 102)⟩,⟨Z1274,(R (R Z4851 u72 72) u103 103),Z1274,Z1274⟩,⟨Z2312,(R Z5751 u120 120),Z2312,Z2312⟩,⟨(R u127 Z3166 127),Z6688,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4242 u120 120),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R Z1468 u30 30),(R Z5183 u112 112),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u49 Z2547 49),Z6055,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R (R Z3316 u112 112) u120 120),Z7030,(R (R Z3316 u112 112) u120 120),(R (R Z3316 u112 112) u120 120)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4440 u103 103),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5311 u120 120),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2768,(R (R Z6238 u24 24) u88 88),Z2768,Z2768⟩,⟨Z3579,(R Z7233 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3832,(R (R Z7526 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z1038,(R Z4755 u72 72),Z1038,Z1038⟩,⟨(R u42 Z2147 42),(R Z5604 u112 112),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3068,Z6490,Z3068,Z3068⟩⟩,⟨⟨(R Z375 u40 40),Z4123,Z7759,(R Z375 u40 40)⟩,⟨(R u26 Z1308 26),(R (R Z4902 u72 72) u120 120),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u42 Z2354 42),(R (R Z5863 u112 112) u120 120),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u94 Z3219 94),Z6742,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z620 15),Z4269,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u94 Z1536 94),Z5203,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2608 49),Z6096,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3372,(R (R Z7090 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z758,Z4496,Z758,Z758⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5350,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u63 Z2815 63),Z6332,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3633,(R Z7290 u82 82),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3879,(R (R Z7554 u24 24) u88 88),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1075,(R (R Z4780 u72 72) u112 112),Z1075,Z1075⟩,⟨Z2192,(R Z5659 u112 112),Z2192,Z2192⟩,⟨Z3101,Z6566,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z450 65),(R Z4158 u103 103),Z7844,(R u65 Z450 65)⟩,⟨Z1376,Z5077,Z1376,Z1376⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5970,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3244 63),(R (R Z6803 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z671,Z4308,Z671,Z671⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5245,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2658,Z6148,Z2658,Z2658⟩,⟨Z3460,Z7158,Z3460,Z3460⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4537 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z5393 u103 103) u112 112),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u49 Z2932 49),(R (R Z6380 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3670,Z7340,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3739,Z7419,(R u65 Z29 65)⟩,⟨Z967,(R Z4644 u103 103),Z967,Z967⟩,⟨(R Z2002 u40 40),Z5443,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u42 Z2982 42),Z6412,(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨Z249,(R Z3982 u72 72),Z7618,Z249⟩,⟨Z1174,(R Z4826 u72 72),Z1174,Z1174⟩,⟨(R u42 Z2245 42),(R Z5739 u112 112),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3128 63),Z6655,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4209,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u76 Z1426 76),(R Z5134 u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2534 113),Z6026,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),(R (R Z6950 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4355 u112 112),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5298,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2731 113),(R Z6200 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3538,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3810,(R (R Z7499 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z1005,(R (R Z4710 u112 112) u120 120),Z1005,Z1005⟩,⟨(R Z2134 u106 106),(R Z5496 u120 120),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3031 63),Z6455,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4028 u72 72),Z7681,(R u15 Z302 15)⟩,⟨(R Z1283 u90 90),(R (R Z4856 u72 72) u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2326,(R (R Z5828 u103 103) u112 112),Z2326,Z2326⟩,⟨Z3198,Z6703,Z3198,Z3198⟩⟩,⟨⟨(R u76 Z608 76),Z4250,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u94 Z1479 94),(R (R Z5187 u112 112) u120 120),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2551 49),Z6067,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3320,(R Z7043 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z745 79),(R Z4454 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u100 Z1849 100) 104),Z5316,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R Z2779 u38 38),Z6256,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3594,(R Z7251 u82 82),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R (R Z7530 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1048,(R Z4763 u72 72),Z1048,Z1048⟩,⟨(R u42 Z2151 42),(R Z5640 u120 120),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3085,Z6536,Z3085,Z3085⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4127,Z7766,(R (R Z379 u24 24) u40 40)⟩,⟨(R (R u26 Z1313 26) u30 30),Z5060,(R (R u26 Z1313 26) u30 30),(R (R u26 Z1313 26) u30 30)⟩,⟨(R u42 Z2361 42),Z5868,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u94 Z3223 94),(R Z6754 u82 82),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4284 u103 103),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u94 Z1546 94),Z5207,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2622 113),Z6108,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3380,(R (R Z7094 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z766 15),(R Z4504 u120 120),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,(R Z5359 u112 112),Z1871,Z1871⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z6354 u24 24) u88 88),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,⟨Z3641,(R (R Z7308 u24 24) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z194,Z3883,(R (R Z7558 u24 24) u88 88),Z194⟩,⟨Z1086,(R Z4784 u72 72),Z1086,Z1086⟩,⟨Z2209,(R Z5695 u120 120),Z2209,Z2209⟩,⟨Z3110,Z6583,Z3110,Z3110⟩⟩,⟨⟨(R u26 Z465 26),Z4172,Z7850,(R u26 Z465 26)⟩,⟨Z1389,(R Z5084 u112 112),Z1389,Z1389⟩,⟨Z2477,Z5982,Z2477,Z2477⟩,⟨(R u127 Z3250 127),Z6819,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4318,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5253,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u100 Z2681 100),Z6159,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3488,Z7162,Z3488,Z3488⟩⟩,⟨⟨Z887,(R Z4541 u120 120),Z887,Z887⟩,⟨(R u102 Z1957 102),(R Z5405 u120 120),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2947 113),(R (R Z6384 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3684,Z7361,Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3703,(R (R Z7399 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z940,Z4546,Z940,Z940⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R Z5412 u112 112) u120 120),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2958 113),(R (R Z6392 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3907,(R (R Z7563 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1112,(R Z4793 u72 72),Z1112,Z1112⟩,⟨Z2218,(R Z5704 u112 112),Z2218,Z2218⟩,⟨Z3117,Z6595,Z3117,Z3117⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4184,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u26 Z1395 26),Z5091,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u49 Z2522 49),Z5999,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3255 127),(R Z6884 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4324,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R Z1657 u88 88),(R Z5260 u103 103),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u100 Z2689 100),(R Z6172 u82 82),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3498,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,Z7479,(R u1 Z36 1)⟩,⟨Z974,(R Z4682 u120 120),Z974,Z974⟩,⟨(R u42 Z2089 42),Z5452,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R Z3013 u90 90),Z6428,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z272 u38 38),(R Z3992 u72 72),Z7646,(R Z272 u38 38)⟩,⟨Z1235,(R Z4837 u72 72),Z1235,Z1235⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z5744 u120 120),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u127 Z3152 127),Z6667,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4224 u103 103),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u76 Z1437 76),(R Z5144 u112 112),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u113 Z2540 113),Z6040,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3271 63),(R (R Z6956 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4364,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1787 u36 36),(R Z5303 u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6219 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3563,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z88,Z3823,(R (R Z7507 u24 24) u88 88),Z88⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4724 u120 120),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u42 Z2140 42),(R Z5505 u112 112),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3050 127),Z6472,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4038 u72 72) u120 120),Z7740,(R u15 Z315 15)⟩,⟨(R u26 Z1292 26),(R (R Z4890 u72 72) u112 112),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2344,(R Z5853 u112 112),Z2344,Z2344⟩,⟨Z3208,(R (R Z6717 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u76 Z613 76),Z4255,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1492,Z5192,Z1492,Z1492⟩,⟨(R u113 Z2573 113),Z6083,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3327,(R (R Z7054 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z750 79),Z4466,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5325,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u102 Z2798 102),Z6283,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3615,(R Z7256 u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z141,Z3866,(R (R Z7537 u24 24) u88 88),Z141⟩,⟨Z1058,(R Z4768 u72 72),Z1058,Z1058⟩,⟨(R u42 Z2156 42),(R Z5648 u112 112),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3093,Z6551,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z434 65),Z4138,Z7807,(R u65 Z434 65)⟩,⟨Z1361,Z5068,Z1361,Z1361⟩,⟨Z2384,Z5954,Z2384,Z2384⟩,⟨(R u63 Z3235 63),(R (R Z6779 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4296,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u94 (R Z1552 u90 90) 94),(R Z5218 u112 112),(R u94 (R Z1552 u90 90) 94),(R u94 (R Z1552 u90 90) 94)⟩,⟨(R u113 Z2634 113),Z6120,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3397,Z7108,Z3397,Z3397⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4522 u103 103),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1894 u38 38),Z5367,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6366 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3649,(R (R Z7316 u24 24) u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R (R Z7405 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z950,Z4552,Z950,Z950⟩,⟨(R u102 Z1968 102),(R Z5416 u120 120),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u26 Z2969 26),(R (R Z6398 u24 24) u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3943 u103 103),Z7573,(R u65 Z232 65)⟩,⟨(R Z1150 u24 24),(R Z4798 u72 72),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2236,(R Z5726 u103 103),Z2236,Z2236⟩,⟨Z3121,Z6608,Z3121,Z3121⟩⟩,⟨⟨(R u15 Z530 15),Z4190,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1401,(R Z5099 u120 120),Z1401,Z1401⟩,⟨(R u113 Z2527 113),Z6012,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3259 127),(R Z6907 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4328,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5265 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2701 49),(R Z6182 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3510,(R Z7185 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R (R Z7489 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z984,(R Z4694 u112 112),Z984,Z984⟩,⟨Z2121,(R Z5460 u112 112),Z2121,Z2121⟩,⟨(R (R Z3017 u90 90) u106 106),Z6435,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4004 u72 72),Z7662,(R u102 Z283 102)⟩,⟨(R u26 Z1242 26),(R (R Z4846 u72 72) u120 120),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2300,(R Z5748 u112 112),Z2300,Z2300⟩,⟨(R u127 Z3163 127),Z6676,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4237 u112 112),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R Z1442 u90 90),(R (R Z5168 u103 103) u112 112),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2544 49),(R (R Z6048 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3291 127),Z6981,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4424,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1799 100),(R Z5308 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2753,(R Z6228 u82 82),Z2753,Z2753⟩,⟨Z3575,(R Z7222 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3829,(R (R Z7511 u24 24) u88 88),(R u1 Z102 1)⟩,⟨Z1023,(R Z4751 u72 72),Z1023,Z1023⟩,⟨(R u42 Z2144 42),(R Z5594 u112 112),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3061 127),Z6479,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4048 u72 72),Z7755,(R (R Z349 u72 72) u103 103)⟩,⟨(R u26 Z1302 26),(R (R Z4899 u72 72) u112 112),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u42 Z2349 42),(R Z5859 u112 112),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u94 Z3213 94),(R Z6731 u82 82),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u76 Z617 76),Z4266,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u94 Z1530 94),Z5197,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2596 49),Z6091,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3353,(R (R Z7085 u24 24) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z754 79),(R Z4482 u103 103),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1859 100),Z5347,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u63 Z2808 63),Z6302,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3619,(R Z7284 u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3875,(R (R Z7545 u24 24) u88 88),(R Z164 u36 36)⟩,⟨Z1071,(R Z4773 u72 72),Z1071,Z1071⟩,⟨(R u42 Z2162 42),(R Z5655 u103 103),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨Z3097,Z6559,Z3097,Z3097⟩⟩,⟨⟨(R u65 Z446 65),Z4146,Z7836,(R u65 Z446 65)⟩,⟨Z1370,Z5072,Z1370,Z1370⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5962 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3240 63),(R (R Z6800 u24 24) u88 88),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4304 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5241,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2647,Z6136,Z2647,Z2647⟩,⟨Z3455,Z7132,Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4532,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1906 102),Z5371,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2926 49),(R (R Z6372 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3665,Z7331,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3729,(R (R Z7409 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z964,(R (R Z4636 u103 103) u112 112),Z964,Z964⟩,⟨Z1990,(R Z5440 u120 120),Z1990,Z1990⟩,⟨(R u26 Z2978 26),Z6404,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u65 Z239 65),Z3966,Z7588,(R u65 Z239 65)⟩,⟨Z1167,(R (R Z4810 u72 72) u120 120),Z1167,Z1167⟩,⟨Z2241,(R Z5730 u103 103),Z2241,Z2241⟩,⟨(R u63 Z3125 63),Z6616,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4202,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u26 Z1409 26),(R Z5123 u112 112),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R u113 Z2531 113),Z6019,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),(R (R Z6946 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u94 Z713 94),Z4352,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5288 u103 103) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2717 49),(R Z6195 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3525,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R (R Z7496 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R Z992 u24 24),Z4704,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z2130 u106 106),(R (R Z5484 u103 103) u112 112),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3024 63),Z6446,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4008 u72 72),Z7678,(R u102 Z293 102)⟩,⟨Z1277,(R Z4853 u72 72),Z1277,Z1277⟩,⟨Z2317,Z5752,Z2317,Z2317⟩,⟨Z3175,Z6691,Z3175,Z3175⟩⟩,⟨⟨(R u76 Z605 76),(R Z4244 u120 120),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1470 u30 30),(R Z5184 u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2548 49),Z6056,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3317,Z7034,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z742 79),Z4446,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1846 100),Z5312,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2776 u38 38),(R (R Z6240 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3589,(R Z7234 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R (R Z7527 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z1044,(R Z4756 u72 72),Z1044,Z1044⟩,⟨(R u42 Z2148 42),(R Z5605 u120 120),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3071,Z6492,Z3071,Z3071⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4124,Z7762,(R (R Z376 u24 24) u40 40)⟩,⟨(R (R u26 Z1309 26) u30 30),(R Z4903 u72 72),(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨(R u42 Z2355 42),(R Z5864 u112 112),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3220,(R Z6748 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z621 15),Z4271,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1540 94),(R Z5204 u112 112),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u49 Z2609 49),Z6100,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3373,(R (R Z7091 u24 24) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z760 15),(R Z4498 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5351,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u63 Z2826 63),Z6348,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3635,(R Z7291 u82 82),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3880,(R (R Z7555 u24 24) u88 88),(R u76 Z181 76)⟩,⟨Z1076,(R (R Z4781 u72 72) u120 120),Z1076,Z1076⟩,⟨Z2197,(R Z5660 u120 120),Z2197,Z2197⟩,⟨Z3106,Z6568,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z452 65),(R Z4160 u103 103),Z7845,(R u65 Z452 65)⟩,⟨Z1381,(R Z5080 u103 103),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5974 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3247 63),(R (R Z6804 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z676,Z4309,Z676,Z676⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5246,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2660,Z6151,Z2660,Z2660⟩,⟨Z3464,Z7159,Z3464,Z3464⟩⟩,⟨⟨(R u26 Z875 26),(R Z4538 u112 112),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5395 u103 103),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2940 113),(R (R Z6381 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3680,Z7342,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3741,Z7429,(R u65 Z30 65)⟩,⟨Z969,(R Z4646 u103 103),Z969,Z969⟩,⟨Z2083,(R Z5446 u103 103),Z2083,Z2083⟩,⟨(R u42 (R u26 Z2984 26) 42),Z6414,(R u42 (R u26 Z2984 26) 42),(R u42 (R u26 Z2984 26) 42)⟩⟩,⟨⟨Z258,(R Z3984 u72 72),Z7623,Z258⟩,⟨(R Z1176 u88 88),(R Z4827 u72 72),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2248,(R Z5740 u120 120),Z2248,Z2248⟩,⟨(R u63 Z3136 63),Z6656,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4210,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1427,(R Z5135 u120 120),Z1427,Z1427⟩,⟨(R u113 Z2535 113),Z6028,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3267 63),(R (R Z6951 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4356 u112 112),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5299 u112 112),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u113 Z2732 113),(R Z6203 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3539,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R (R Z7500 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z1006,(R (R Z4712 u112 112) u120 120),Z1006,Z1006⟩,⟨Z2135,(R Z5499 u112 112),Z2135,Z2135⟩,⟨(R u63 Z3036 63),Z6456,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4030 u72 72),Z7684,(R u15 Z305 15)⟩,⟨(R Z1285 u90 90),(R Z4857 u72 72),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2338,(R Z5831 u103 103),Z2338,Z2338⟩,⟨(R Z3199 u30 30),Z6706,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u76 Z609 76),Z4251,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u94 Z1480 94),(R Z5188 u112 112),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2568 113),Z6068,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3321,(R Z7047 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z746 79),(R Z4456 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5319 u103 103),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u102 Z2787 102),Z6260,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3595,(R Z7252 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R (R Z7531 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1051,(R (R Z4764 u72 72) u112 112),Z1051,Z1051⟩,⟨(R u42 Z2152 42),Z5641,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3086,Z6539,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z408 1),Z4128,Z7768,(R u1 Z408 1)⟩,⟨(R (R u26 Z1314 26) u30 30),Z5061,(R (R u26 Z1314 26) u30 30),(R (R u26 Z1314 26) u30 30)⟩,⟨Z2364,(R (R Z5869 u112 112) u120 120),Z2364,Z2364⟩,⟨Z3224,(R Z6761 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z634 15),Z4290,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R Z1547 u90 90) 94),Z5210,(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R u113 Z2623 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3392,Z7097,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z767 15),Z4508,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1885,(R Z5360 u120 120),Z1885,Z1885⟩,⟨Z2860,(R (R Z6356 u24 24) u88 88),Z2860,Z2860⟩,⟨Z3642,(R (R Z7310 u24 24) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3884,(R (R Z7559 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1095,(R Z4786 u72 72),Z1095,Z1095⟩,⟨Z2210,Z5697,Z2210,Z2210⟩,⟨Z3111,Z6584,Z3111,Z3111⟩⟩,⟨⟨(R u26 Z476 26),(R Z4174 u112 112),Z7852,(R u26 Z476 26)⟩,⟨Z1390,(R Z5085 u120 120),Z1390,Z1390⟩,⟨(R Z2478 u40 40),Z5990,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3251 127),Z6826,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z693,Z4320,Z693,Z693⟩,⟨(R Z1629 u30 30),(R Z5254 u112 112),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2682,Z6162,Z2682,Z2682⟩,⟨Z3489,Z7163,Z3489,Z3489⟩⟩,⟨⟨Z917,(R Z4542 u120 120),Z917,Z917⟩,⟨(R u102 Z1958 102),Z5406,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2952 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3686,Z7364,Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34086 ok34086)
